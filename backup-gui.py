#!/usr/bin/env python3
"""
Batch Backup — a desktop window for copying a folder to a backup folder in
alphabetical batches (default 5 files), pausing between batches.

* Copies only. Nothing in the source folder is moved, changed or deleted.
* Resumable: finished files are recorded in <backup>/.backup-logs/done.list,
  the same file batch-backup.sh uses, so the two can be mixed.
* A file is only given up on if NO data moves for the "stall timeout"; big
  files that keep copying are never cut off. Interrupted big files resume.
* Watches the source drive's I/O error counter (no root needed) and stops if
  it rises, so a faulting drive isn't hammered.

Run:  python3 backup-gui.py        (needs: sudo apt install python3-tk rsync)
Run it as your normal user, not with sudo.
"""

import json
import os
import queue
import shutil
import stat
import subprocess
import sys
import threading
import time
from datetime import datetime

try:
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox
    from tkinter.scrolledtext import ScrolledText
except ImportError:
    print("Tkinter is missing. Install it with:  sudo apt install python3-tk")
    sys.exit(1)

APP_NAME = "Batch Backup"
CONFIG_PATH = os.path.expanduser("~/.config/batch-backup-gui.json")
LOG_DIRNAME = ".backup-logs"


# --------------------------------------------------------------------------- helpers
def human(n):
    n = float(n or 0)
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if abs(n) < 1024 or unit == "TB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024


def fmt_dur(sec):
    sec = int(max(0, sec))
    h, rem = divmod(sec, 3600)
    m, s = divmod(rem, 60)
    return f"{h}h {m:02d}m" if h else (f"{m}m {s:02d}s" if m else f"{s}s")


def run(cmd, timeout=10):
    try:
        return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout).stdout.strip()
    except Exception:
        return ""


def counter_for(disk):
    c = f"/sys/block/{disk}/device/ioerr_cnt"
    return c if os.access(c, os.R_OK) else None


def disk_of(path):
    """Which physical drive a folder lives on, e.g. 'sda'. Returns (disk, reason-if-not-found)."""
    part = run(["findmnt", "-no", "SOURCE", "--target", path])
    if not part.startswith("/dev/"):
        return None, f"the folder isn't on a local drive ({part or 'unknown'})"
    disk = run(["lsblk", "-no", "PKNAME", part]).splitlines()
    disk = disk[0].strip() if disk and disk[0].strip() else os.path.basename(part)
    return disk, None


def find_drive(path, chosen=None):
    """Return (disk, counter path or None, reason the watch is off or None)."""
    if chosen:
        disk, why = chosen, None
    else:
        disk, why = disk_of(path)
        if not disk:
            return None, None, why
    counter = counter_for(disk)
    if counter:
        return disk, counter, None
    if disk.startswith("nvme"):
        return disk, None, f"{disk} is an NVMe drive, which has no kernel error counter"
    if disk.startswith(("dm-", "md", "loop")):
        return disk, None, f"{disk} is a virtual/RAID/encrypted device with no error counter — pick the physical drive"
    return disk, None, f"{disk} has no readable error counter"


def describe_disk(disk):
    """'sda (3.6T sata, WD-External-HDD)' — size, connection and labels only, no serials/IDs."""
    info = run(["lsblk", "-dnro", "SIZE,TRAN", f"/dev/{disk}"]).split()
    labels = [l.replace("\\x20", " ") for l in run(["lsblk", "-nro", "LABEL", f"/dev/{disk}"]).splitlines() if l.strip()]
    parts = [" ".join(info)] if info else []
    parts += labels[:2]
    return f"{disk} ({', '.join(parts)})" if parts else disk


def list_watchable_drives():
    """Drives that can be watched: [(name, 'sda — 3.6T sata — WD-External-HDD')]. No serials or IDs."""
    out = []
    for line in run(["lsblk", "-dnro", "NAME,SIZE,TRAN,TYPE"]).splitlines():
        f = line.split()
        if len(f) < 4 or f[3] != "disk" or not counter_for(f[0]):
            continue
        labels = [l for l in run(["lsblk", "-nro", "LABEL", f"/dev/{f[0]}"]).splitlines() if l.strip()]
        lab = (" — " + ", ".join(l.replace("\\x20", " ") for l in labels[:2])) if labels else ""
        out.append((f[0], f"{f[0]} — {f[1]} {f[2]}{lab}"))
    return out


def read_counter(path):
    try:
        with open(path) as f:
            return int(f.read().strip(), 16)
    except Exception:
        return None


def folder_responds(path, timeout=20):
    """A faulting drive often makes the folder hang rather than error."""
    try:
        return subprocess.run(["ls", "-A", path], stdout=subprocess.DEVNULL,
                              stderr=subprocess.DEVNULL, timeout=timeout).returncode == 0
    except subprocess.TimeoutExpired:
        return False


# --------------------------------------------------------------------------- engine
class BackupEngine(threading.Thread):
    """Does the copying in the background and reports to the window through a queue."""

    def __init__(self, src, dest, opts, q):
        super().__init__(daemon=True)
        self.src, self.dest, self.o, self.q = src, dest, opts, q
        self.stop_event = threading.Event()
        self.pause_event = threading.Event()
        self.proc = None
        self.copied = self.failed = self.skipped = 0
        self.bytes_done = 0
        self.todo_bytes = 0
        self.failed_files = []
        self.stop_reason = None

    # -- messaging
    def post(self, kind, **kw):
        self.q.put((kind, kw))

    def log(self, msg, level="info"):
        line = f"[{datetime.now():%H:%M:%S}] {msg}"
        try:
            self.logfile.write(line + "\n")
            self.logfile.flush()
        except Exception:
            pass
        self.post("log", text=line, level=level)

    # -- controls
    def stop(self):
        self.stop_event.set()
        self.pause_event.clear()
        p = self.proc
        if p and p.poll() is None:
            try:
                p.terminate()
            except Exception:
                pass

    def _wait_if_paused(self):
        if self.pause_event.is_set():
            self.post("state", text="Paused")
            self.log("Paused.")
            while self.pause_event.is_set() and not self.stop_event.is_set():
                time.sleep(0.2)
            if not self.stop_event.is_set():
                self.log("Resumed.")
                self.post("state", text="Copying")

    # -- main
    def run(self):
        self.start_time = time.time()
        try:
            self._run()
        except Exception as e:
            self.stop_reason = f"Unexpected error: {e}"
            try:
                self.log(self.stop_reason, "error")
            except Exception:
                pass
        finally:
            self._finish()

    def _run(self):
        logdir = os.path.join(self.dest, LOG_DIRNAME)
        os.makedirs(logdir, exist_ok=True)
        self.done_path = os.path.join(logdir, "done.list")
        self.failed_path = os.path.join(logdir, "failed.list")
        self.logfile = open(os.path.join(logdir, f"gui-run-{datetime.now():%Y-%m-%d_%H%M%S}.log"), "a")
        self.log(f"Source: {self.src}")
        self.log(f"Backup: {self.dest}")

        # 1. scan
        self.post("state", text="Scanning files…")
        files = []
        def onerror(err):
            self.log(f"Can't read folder: {err.filename}", "warn")
        for root, dirs, names in os.walk(self.src, onerror=onerror):
            if self.stop_event.is_set():
                return
            dirs.sort(key=os.fsencode)
            for n in names:
                full = os.path.join(root, n)
                try:
                    st = os.lstat(full)
                except OSError as e:
                    self.log(f"Can't read: {full} ({e.strerror})", "warn")
                    continue
                if stat.S_ISREG(st.st_mode):
                    files.append((os.path.relpath(full, self.src), st.st_size))
            if len(files) % 2000 < len(names):
                self.post("scan", count=len(files))
        files.sort(key=lambda f: os.fsencode(f[0]))   # plain alphabetical (byte) order
        self.post("scan", count=len(files))

        # 2. work out what still needs copying
        done = set()
        if os.path.exists(self.done_path):
            with open(self.done_path, encoding="utf-8", errors="surrogateescape") as f:
                done = {line.rstrip("\n") for line in f if line.strip()}
        todo = []
        with open(self.done_path, "a", encoding="utf-8", errors="surrogateescape") as donef:
            for rel, size in files:
                if rel in done:
                    self.skipped += 1
                    continue
                try:
                    if os.path.getsize(os.path.join(self.dest, rel)) == size:
                        donef.write(rel + "\n")          # already there from an earlier copy
                        self.skipped += 1
                        continue
                except OSError:
                    pass
                todo.append((rel, size))
        self.todo = todo
        self.todo_bytes = sum(s for _, s in todo)
        bs = self.o["batch_size"]
        nb = (len(todo) + bs - 1) // bs
        free = shutil.disk_usage(self.dest).free
        self.post("plan", found=len(files), skipped=self.skipped, todo=len(todo),
                  todo_bytes=self.todo_bytes, batches=nb, free=free)
        self.log(f"Files found: {len(files)} · already backed up: {self.skipped} · "
                 f"to copy: {len(todo)} ({human(self.todo_bytes)}) in {nb} batches")
        self.log(f"Free space on backup drive: {human(free)}")
        if self.todo_bytes > free:
            self.stop_reason = (f"Not enough space on the backup drive: need {human(self.todo_bytes)}, "
                                f"have {human(free)}.")
            self.log(self.stop_reason, "error")
            return
        if not todo:
            self.log("Everything is already backed up.", "ok")
            return

        # 3. drive watch — the source and backup drives, or the one you picked
        self.watch = []
        targets = ([("watched", self.src, self.o["watch_disk"])] if self.o.get("watch_disk")
                   else [("source", self.src, None), ("backup", self.dest, None)])
        for role, path, chosen in targets:
            disk, counter, why = find_drive(path, chosen)
            existing = next((w for w in self.watch if disk and w["disk"] == disk), None)
            if existing:                                   # both folders on the same drive
                existing["role"] = "source & backup"
                continue
            desc = describe_disk(disk) if disk else "drive"
            base = read_counter(counter) if counter else None
            if counter and base is not None:
                self.watch.append({"role": role, "disk": disk, "desc": desc, "counter": counter,
                                   "base": base, "start": base, "now": base, "rising": False})
                note = "  ← already above 0 before this backup started" if base else ""
                self.log(f"Watching {role} drive {desc}: errors since boot = {base}{note}",
                         "warn" if base else "info")
            else:
                self.log(f"Not watching {role} drive {desc}: {why or 'no error counter'}.", "warn")
        self.base_errors = None
        self._post_drives("no watchable drive found — pick one under 'Drive to watch'")

        # 4. batches
        self.post("state", text="Copying")
        for b in range(nb):
            if self.stop_event.is_set():
                return
            batch = todo[b * bs:(b + 1) * bs]
            upcoming = todo[(b + 1) * bs:(b + 2) * bs]
            self.post("batch", number=b + 1, total=nb, files=batch, upcoming=upcoming)
            self.log(f"── Batch {b + 1}/{nb} ──")

            if not folder_responds(self.src):
                self.stop_reason = "The source folder stopped responding — the drive may have faulted."
                self.log(self.stop_reason, "error")
                return

            for i, (rel, size) in enumerate(batch):
                self._wait_if_paused()
                if self.stop_event.is_set():
                    return
                self.post("file_start", index=i, rel=rel, size=size)
                ok, why = self._copy_with_retries(rel, size)
                if self.stop_event.is_set() and not ok:
                    self.post("file_status", index=i, status="stopped")
                    return
                if ok:
                    self.copied += 1
                    self.bytes_done += size
                    with open(self.done_path, "a", encoding="utf-8", errors="surrogateescape") as f:
                        f.write(rel + "\n")
                    self.post("file_status", index=i, status="ok")
                else:
                    self.failed += 1
                    self.failed_files.append(rel)
                    self.post("file_status", index=i, status="failed")
                    if why == "source-dead":
                        self.stop_reason = "The source drive stopped responding."
                        self.log(self.stop_reason, "error")
                        return
                self.post("progress", copied=self.copied, failed=self.failed, bytes_done=self.bytes_done)
                if self._check_drives(rel):          # checked after every file
                    return

            if b + 1 < nb:
                for s in range(self.o["pause"], 0, -1):
                    if self.stop_event.is_set():
                        return
                    self._wait_if_paused()
                    self.post("state", text=f"Next batch in {s}s")
                    time.sleep(1)
                self.post("state", text="Copying")

    def _post_drives(self, why=None):
        self.post("drive", drives=[dict(w) for w in self.watch], why=why)

    def _check_drives(self, rel):
        """Check every watched drive after each file. Returns True if the backup should stop."""
        stop = False
        for w in self.watch:
            now = read_counter(w["counter"])
            if now is None:
                continue
            w["now"] = now
            if now > w["base"]:
                w["rising"] = True
                self.log(f"{w['role'].capitalize()} drive {w['desc']}: errors rose {w['base']} → {now} "
                         f"(+{now - w['base']}) while copying: {rel}", "error")
                if self.o["stop_on_errors"] and not stop:
                    stop = True
                    self.stop_reason = (f"The {w['role']} drive {w['desc']} reported {now - w['base']} new "
                                        f"error(s) while copying:\n{rel}\n\nStopped to protect it. "
                                        f"Power-cycle that drive, then press Start to continue.")
                    self.log(self.stop_reason.replace("\n", " "), "error")
                w["base"] = now
        self._post_drives()
        return stop

    def _copy_with_retries(self, rel, size):
        for attempt in range(self.o["retries"] + 1):
            if self.stop_event.is_set():
                return False, "stopped"
            if attempt:
                self.log(f"Retry {attempt}/{self.o['retries']}: {rel}", "warn")
                time.sleep(5)
            t0 = time.time()
            rc, err = self._rsync(rel)
            try:
                dsize = os.path.getsize(os.path.join(self.dest, rel))
            except OSError:
                dsize = -1
            if rc == 0 and dsize == size:
                secs = max(time.time() - t0, 0.001)
                self.log(f"✓ {rel}  ({human(size)}, {human(size / secs)}/s)", "ok")
                return True, None
            if self.stop_event.is_set():
                return False, "stopped"
            reason = {30: "stalled — no data moved for the stall timeout", 23: "read error",
                      11: "file I/O error", 24: "file vanished"}.get(rc, f"rsync code {rc}")
            self.log(f"✗ {rel}: {reason}{(' — ' + err) if err else ''}", "error")
            if not folder_responds(self.src):
                return False, "source-dead"
        return False, "failed"

    def _rsync(self, rel):
        src = os.path.join(self.src, rel)
        dst = os.path.join(self.dest, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        cmd = []
        if shutil.which("ionice"):
            cmd += ["ionice", "-c2", "-n7"]
        if shutil.which("nice"):
            cmd += ["nice", "-n10"]
        cmd += ["rsync", "-a", f"--timeout={self.o['stall_timeout']}", "--partial-dir=.rsync-partial",
                "--info=progress2", "--", src, dst]
        self.proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        errors = []

        def read_err():
            for line in self.proc.stderr:
                errors.append(line.decode(errors="replace").strip())
        t = threading.Thread(target=read_err, daemon=True)
        t.start()

        buf, last = b"", 0.0
        fd = self.proc.stdout.fileno()
        while True:
            chunk = os.read(fd, 4096)
            if not chunk:
                break
            buf += chunk
            *parts, buf = buf.replace(b"\r", b"\n").split(b"\n")
            for p in parts:
                fields = p.decode(errors="replace").split()
                if len(fields) >= 3 and fields[1].endswith("%"):
                    now = time.time()
                    if now - last > 0.25:
                        last = now
                        try:
                            done_b = int(fields[0].replace(",", ""))
                        except ValueError:
                            done_b = 0
                        self.post("file_progress", pct=int(fields[1].rstrip("%") or 0),
                                  speed=fields[2], bytes=done_b)
        rc = self.proc.wait()
        t.join(timeout=2)
        self.proc = None
        err = next((e for e in errors if e and not e.startswith("rsync error")), "")
        return rc, err[:200]

    def _finish(self):
        secs = time.time() - getattr(self, "start_time", time.time())
        try:
            if self.failed_files:
                with open(self.failed_path, "w", encoding="utf-8", errors="surrogateescape") as f:
                    f.write("\n".join(self.failed_files) + "\n")
            elif hasattr(self, "failed_path") and os.path.exists(self.failed_path) and not self.stop_reason:
                os.remove(self.failed_path)
        except Exception:
            pass
        if self.stop_event.is_set() and not self.stop_reason:
            self.stop_reason = "Stopped by you. Press Start to continue where it left off."
        try:
            self.log(f"Summary: copied {self.copied}, already done {self.skipped}, failed {self.failed}, "
                     f"{human(self.bytes_done)} in {fmt_dur(secs)}", "ok" if not self.failed else "warn")
            self.logfile.close()
        except Exception:
            pass
        self.post("finished", copied=self.copied, skipped=self.skipped, failed=self.failed,
                  bytes=self.bytes_done, secs=secs, reason=self.stop_reason,
                  failed_list=getattr(self, "failed_path", ""))


# --------------------------------------------------------------------------- window
class App(tk.Tk):
    STATUS_ICON = {"wait": "○", "copy": "▶", "ok": "✓", "failed": "✗", "stopped": "■"}

    def __init__(self):
        super().__init__()
        self.title(APP_NAME)
        self.geometry("900x840")
        self.minsize(760, 700)
        self.q = queue.Queue()
        self.engine = None
        self.batch_files = []
        self.cur_file_size = 0
        self.speed_samples = []
        self._style()
        self._build()
        self._load_config()
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        self.after(100, self._poll)

    def _style(self):
        s = ttk.Style(self)
        if "clam" in s.theme_names():
            s.theme_use("clam")
        s.configure("Title.TLabel", font=("TkDefaultFont", 11, "bold"))
        s.configure("Big.TLabel", font=("TkDefaultFont", 10, "bold"))
        s.configure("Good.TLabel", foreground="#1a7f37")
        s.configure("Bad.TLabel", foreground="#c62828")
        s.configure("Muted.TLabel", foreground="#666666")
        s.configure("Accent.TButton", font=("TkDefaultFont", 10, "bold"))
        s.configure("green.Horizontal.TProgressbar", troughcolor="#e6e6e6", background="#2e7d32")
        s.configure("blue.Horizontal.TProgressbar", troughcolor="#e6e6e6", background="#1565c0")

    def _build(self):
        pad = {"padx": 10, "pady": 4}
        root = ttk.Frame(self, padding=10)
        root.pack(fill="both", expand=True)

        # Folders
        f = ttk.LabelFrame(root, text=" Folders ", padding=8)
        f.pack(fill="x")
        self.src_var, self.dst_var = tk.StringVar(), tk.StringVar()
        for row, (label, var, title) in enumerate((
                ("Where would you like to back up from?", self.src_var, "Choose the folder to back up"),
                ("To where would you like those files to be copied?", self.dst_var, "Choose where the copies go"))):
            ttk.Label(f, text=label).grid(row=row * 2, column=0, columnspan=2, sticky="w")
            e = ttk.Entry(f, textvariable=var)
            e.grid(row=row * 2 + 1, column=0, sticky="ew", pady=(0, 6))
            b = ttk.Button(f, text="Browse…", command=lambda v=var, t=title: self._browse(v, t))
            b.grid(row=row * 2 + 1, column=1, padx=(6, 0), pady=(0, 6))
            setattr(self, f"_folder_widgets_{row}", (e, b))
        f.columnconfigure(0, weight=1)

        # Options
        o = ttk.LabelFrame(root, text=" Options ", padding=8)
        o.pack(fill="x", pady=(8, 0))
        self.opt = {
            "batch_size": tk.IntVar(value=5), "pause": tk.IntVar(value=10),
            "stall_timeout": tk.IntVar(value=60), "retries": tk.IntVar(value=2),
        }
        self.stop_on_errors = tk.BooleanVar(value=True)
        specs = (("Files per batch", "batch_size", 1, 100), ("Pause between batches (s)", "pause", 0, 600),
                 ("Stall timeout (s)", "stall_timeout", 10, 3600), ("Retries", "retries", 0, 10))
        self.option_widgets = []
        for col, (label, key, lo, hi) in enumerate(specs):
            ttk.Label(o, text=label).grid(row=0, column=col, sticky="w", padx=(0, 14))
            sp = ttk.Spinbox(o, from_=lo, to=hi, textvariable=self.opt[key], width=7)
            sp.grid(row=1, column=col, sticky="w", padx=(0, 14))
            self.option_widgets.append(sp)
        cb = ttk.Checkbutton(o, text="Stop if the drive reports errors", variable=self.stop_on_errors)
        cb.grid(row=1, column=4, sticky="w")
        self.option_widgets.append(cb)
        ttk.Label(o, text="Drive to watch for errors").grid(row=3, column=0, columnspan=2, sticky="w", pady=(8, 0))
        self.AUTO = "Auto — watch both the source and backup drives"
        self.watch_var = tk.StringVar(value=self.AUTO)
        self.watch_box = ttk.Combobox(o, textvariable=self.watch_var, state="readonly", width=48,
                                      postcommand=self._refresh_drives)
        self.watch_box.grid(row=4, column=0, columnspan=4, sticky="w")
        self.option_widgets.append(self.watch_box)
        self._refresh_drives()
        ttk.Label(o, text="Stall timeout only triggers when no data moves — large files that keep copying are fine.",
                  style="Muted.TLabel").grid(row=2, column=0, columnspan=5, sticky="w", pady=(6, 0))

        # Buttons
        bar = ttk.Frame(root)
        bar.pack(fill="x", pady=8)
        self.start_btn = ttk.Button(bar, text="▶  Start backup", style="Accent.TButton", command=self._start)
        self.pause_btn = ttk.Button(bar, text="⏸  Pause", command=self._toggle_pause, state="disabled")
        self.stop_btn = ttk.Button(bar, text="■  Stop", command=self._stop, state="disabled")
        self.open_btn = ttk.Button(bar, text="Open backup folder", command=self._open_dest)
        for w in (self.start_btn, self.pause_btn, self.stop_btn):
            w.pack(side="left", padx=(0, 6))
        self.open_btn.pack(side="right")
        self.state_lbl = ttk.Label(bar, text="Ready", style="Big.TLabel")
        self.state_lbl.pack(side="left", padx=12)

        # Progress
        p = ttk.LabelFrame(root, text=" Progress ", padding=8)
        p.pack(fill="x")
        self.overall_lbl = ttk.Label(p, text="Overall: —")
        self.overall_lbl.grid(row=0, column=0, sticky="w")
        self.eta_lbl = ttk.Label(p, text="", style="Muted.TLabel")
        self.eta_lbl.grid(row=0, column=1, sticky="e")
        self.overall_bar = ttk.Progressbar(p, style="green.Horizontal.TProgressbar", maximum=1000)
        self.overall_bar.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(2, 8))
        self.file_lbl = ttk.Label(p, text="Current file: —")
        self.file_lbl.grid(row=2, column=0, sticky="w")
        self.speed_lbl = ttk.Label(p, text="", style="Muted.TLabel")
        self.speed_lbl.grid(row=2, column=1, sticky="e")
        self.file_bar = ttk.Progressbar(p, style="blue.Horizontal.TProgressbar", maximum=100)
        self.file_bar.grid(row=3, column=0, columnspan=2, sticky="ew", pady=(2, 6))
        self.drive_lbl = ttk.Label(p, text="Drive watch: starts with the backup", style="Muted.TLabel")
        self.drive_lbl.grid(row=4, column=0, columnspan=2, sticky="w")
        p.columnconfigure(0, weight=1)

        # Batch lists
        lists = ttk.Frame(root)
        lists.pack(fill="both", expand=False, pady=(8, 0))
        self.now_frame = ttk.LabelFrame(lists, text=" Now copying ", padding=6)
        self.next_frame = ttk.LabelFrame(lists, text=" Up next ", padding=6)
        self.now_frame.pack(side="left", fill="both", expand=True, padx=(0, 4))
        self.next_frame.pack(side="left", fill="both", expand=True, padx=(4, 0))
        self.now_list = tk.Listbox(self.now_frame, height=5, activestyle="none", borderwidth=0,
                                   highlightthickness=0, font=("TkFixedFont", 9))
        self.next_list = tk.Listbox(self.next_frame, height=5, activestyle="none", borderwidth=0,
                                    highlightthickness=0, font=("TkFixedFont", 9), fg="#555555")
        self.now_list.pack(fill="both", expand=True)
        self.next_list.pack(fill="both", expand=True)

        # Log (fills whatever height is left, never less than ~6 lines)
        lg = ttk.LabelFrame(root, text=" Log ", padding=6)
        lg.pack(fill="both", expand=True, pady=(8, 0))
        root.update_idletasks()
        self.log_box = ScrolledText(lg, height=6, wrap="none", font=("TkFixedFont", 9),
                                    state="disabled", borderwidth=0)
        self.log_box.pack(fill="both", expand=True)
        for tag, color in (("ok", "#1a7f37"), ("warn", "#b26a00"), ("error", "#c62828"), ("info", "#222222")):
            self.log_box.tag_configure(tag, foreground=color)

    # -- config
    def _load_config(self):
        try:
            with open(CONFIG_PATH) as f:
                c = json.load(f)
            self.src_var.set(c.get("src", ""))
            self.dst_var.set(c.get("dest", ""))
            for k, v in self.opt.items():
                if k in c:
                    v.set(int(c[k]))
            self.stop_on_errors.set(bool(c.get("stop_on_errors", True)))
            wd = c.get("watch_disk")
            for _, label in list_watchable_drives():
                if wd and label.startswith(wd + " "):
                    self.watch_var.set(label)
        except Exception:
            pass

    def _save_config(self, opts):
        try:
            os.makedirs(os.path.dirname(CONFIG_PATH), exist_ok=True)
            with open(CONFIG_PATH, "w") as f:
                json.dump({"src": self.src_var.get(), "dest": self.dst_var.get(), **opts}, f, indent=2)
        except Exception:
            pass

    # -- actions
    def _refresh_drives(self):
        self.watch_box["values"] = [self.AUTO] + [label for _, label in list_watchable_drives()]

    def _browse(self, var, title):
        start = var.get() if os.path.isdir(var.get()) else os.path.expanduser("~")
        d = filedialog.askdirectory(title=title, initialdir=start, mustexist=False)
        if d:
            var.set(d)

    def _clean(self, p):
        p = p.strip().strip("'\"")
        if p.endswith("$") and not os.path.exists(p):
            p = p[:-1]
        return os.path.abspath(os.path.expanduser(p)) if p else ""

    def _validate(self):
        src, dst = self._clean(self.src_var.get()), self._clean(self.dst_var.get())
        if not src or not os.path.isdir(src):
            return self._err("Please choose a folder to back up from that exists.")
        if not os.access(src, os.R_OK | os.X_OK):
            return self._err(f"Can't read the folder:\n{src}")
        if not dst:
            return self._err("Please choose where the copies should go.")
        if not os.path.isdir(dst):
            if not messagebox.askyesno(APP_NAME, f"This folder doesn't exist:\n{dst}\n\nCreate it?"):
                return None
            try:
                os.makedirs(dst)
            except OSError as e:
                return self._err(f"Couldn't create it: {e.strerror}")
        src_r, dst_r = os.path.realpath(src), os.path.realpath(dst)
        if src_r == dst_r:
            return self._err("The two folders are the same.")
        if (dst_r + os.sep).startswith(src_r + os.sep):
            return self._err("The backup folder can't be inside the folder you're backing up —\n"
                             "it would end up copying its own backups.")
        if (src_r + os.sep).startswith(dst_r + os.sep):
            return self._err("The folder you're backing up can't be inside the backup folder.")
        if not os.access(dst, os.W_OK):
            return self._err(f"You don't have permission to write to:\n{dst}")
        if not shutil.which("rsync"):
            return self._err("rsync isn't installed.\nInstall it with:  sudo apt install rsync")
        self.src_var.set(src)
        self.dst_var.set(dst)
        return src_r, dst_r

    def _err(self, msg):
        messagebox.showerror(APP_NAME, msg)
        return None

    def _start(self):
        paths = self._validate()
        if not paths:
            return
        try:
            opts = {k: int(v.get()) for k, v in self.opt.items()}
        except (tk.TclError, ValueError):
            self._err("Options must be whole numbers.")
            return
        opts["batch_size"] = max(1, opts["batch_size"])
        opts["stall_timeout"] = max(10, opts["stall_timeout"])
        opts["stop_on_errors"] = self.stop_on_errors.get()
        choice = self.watch_var.get()
        opts["watch_disk"] = None if choice == self.AUTO else choice.split(" — ")[0].strip()
        self._save_config(opts)
        self._reset_display()
        self._set_running(True)
        self.engine = BackupEngine(paths[0], paths[1], opts, self.q)
        self.engine.start()

    def _toggle_pause(self):
        if not self.engine:
            return
        if self.engine.pause_event.is_set():
            self.engine.pause_event.clear()
            self.pause_btn.config(text="⏸  Pause")
        else:
            self.engine.pause_event.set()
            self.pause_btn.config(text="▶  Resume")
            self.state_lbl.config(text="Pausing after this file…")

    def _stop(self):
        if self.engine and messagebox.askyesno(APP_NAME, "Stop the backup?\n\n"
                                               "Everything copied so far is kept, and pressing Start "
                                               "later continues where it left off."):
            self.state_lbl.config(text="Stopping…")
            self.engine.stop()

    def _open_dest(self):
        d = self._clean(self.dst_var.get())
        if os.path.isdir(d):
            subprocess.Popen(["xdg-open", d], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        else:
            self._err("Choose a backup folder first.")

    def _on_close(self):
        if self.engine and self.engine.is_alive():
            if not messagebox.askyesno(APP_NAME, "A backup is running. Stop it and close?\n\n"
                                       "Progress is saved — you can continue later."):
                return
            self.engine.stop()
            self.engine.join(timeout=5)
        self.destroy()

    # -- display
    def _set_running(self, running):
        st = "disabled" if running else "normal"
        for row in (0, 1):
            for w in getattr(self, f"_folder_widgets_{row}"):
                w.config(state=st)
        for w in self.option_widgets:
            w.config(state=("readonly" if (w is self.watch_box and not running) else st))
        self.start_btn.config(state=st)
        self.pause_btn.config(state="normal" if running else "disabled", text="⏸  Pause")
        self.stop_btn.config(state="normal" if running else "disabled")

    def _reset_display(self):
        self.log_box.config(state="normal")
        self.log_box.delete("1.0", "end")
        self.log_box.config(state="disabled")
        self.now_list.delete(0, "end")
        self.next_list.delete(0, "end")
        self.overall_bar["value"] = 0
        self.file_bar["value"] = 0
        self.overall_lbl.config(text="Overall: —")
        self.file_lbl.config(text="Current file: —")
        self.eta_lbl.config(text="")
        self.speed_lbl.config(text="")
        self.plan = {"todo": 0, "todo_bytes": 0}
        self.copied = self.failed = 0
        self.bytes_done = 0
        self.cur_file_bytes = 0
        self.run_start = time.time()

    def _render_batch(self):
        self.now_list.delete(0, "end")
        for i, (rel, size, status) in enumerate(self.batch_files):
            self.now_list.insert("end", f" {self.STATUS_ICON[status]}  {rel}   ({human(size)})")
            color = {"ok": "#1a7f37", "failed": "#c62828", "copy": "#1565c0",
                     "stopped": "#888888"}.get(status, "#222222")
            self.now_list.itemconfig(i, foreground=color)

    def _update_overall(self):
        tb = self.plan.get("todo_bytes", 0) or 0
        done_b = self.bytes_done + self.cur_file_bytes
        frac = (done_b / tb) if tb else 0
        self.overall_bar["value"] = min(1000, frac * 1000)
        self.overall_lbl.config(
            text=f"Overall: {self.copied + self.failed} of {self.plan.get('todo', 0)} files  ·  "
                 f"{human(done_b)} of {human(tb)}  ({frac * 100:.1f}%)"
                 + (f"  ·  {self.failed} failed" if self.failed else ""))
        elapsed = time.time() - self.run_start
        if done_b > 0 and elapsed > 5 and tb:
            rate = done_b / elapsed
            self.eta_lbl.config(text=f"about {fmt_dur((tb - done_b) / rate)} left  ·  avg {human(rate)}/s")

    def _append_log(self, text, level):
        self.log_box.config(state="normal")
        self.log_box.insert("end", text + "\n", level)
        if int(self.log_box.index("end-1c").split(".")[0]) > 5000:
            self.log_box.delete("1.0", "1000.0")
        self.log_box.see("end")
        self.log_box.config(state="disabled")

    def _poll(self):
        try:
            while True:
                kind, m = self.q.get_nowait()
                self._handle(kind, m)
        except queue.Empty:
            pass
        self.after(100, self._poll)

    def _handle(self, kind, m):
        if kind == "log":
            self._append_log(m["text"], m["level"])
        elif kind == "state":
            if not (self.engine and self.engine.pause_event.is_set() and m["text"] != "Paused"):
                self.state_lbl.config(text=m["text"])
        elif kind == "scan":
            self.state_lbl.config(text=f"Scanning… {m['count']:,} files found")
        elif kind == "plan":
            self.plan = m
            self._update_overall()
        elif kind == "drive":
            if not m["drives"]:
                self.drive_lbl.config(text=f"Drive watch: off — {m.get('why') or 'no drive found'}",
                                      style="Muted.TLabel")
            else:
                lines = []
                for d in m["drives"]:
                    run_new = d["now"] - d["start"]
                    lines.append(f"{d['role'].capitalize()}: {d['desc']} · errors since boot {d['now']}"
                                 f" · this backup +{run_new}" + ("  — ERRORS RISING" if d["rising"] else "  — OK"))
                bad = any(d["rising"] for d in m["drives"])
                self.drive_lbl.config(text="Drive watch:  " + "\n                      ".join(lines),
                                      style="Bad.TLabel" if bad else "Good.TLabel")
        elif kind == "batch":
            self.now_frame.config(text=f" Now copying — batch {m['number']} of {m['total']} ")
            self.batch_files = [[rel, size, "wait"] for rel, size in m["files"]]
            self._render_batch()
            self.next_list.delete(0, "end")
            for rel, size in m["upcoming"]:
                self.next_list.insert("end", f" ○  {rel}   ({human(size)})")
            if not m["upcoming"]:
                self.next_list.insert("end", " (this is the last batch)")
        elif kind == "file_start":
            self.batch_files[m["index"]][2] = "copy"
            self._render_batch()
            self.cur_file_size = m["size"]
            self.cur_file_bytes = 0
            self.file_lbl.config(text=f"Current file: {m['rel']}")
            self.file_bar["value"] = 0
            self.speed_lbl.config(text="")
        elif kind == "file_progress":
            self.file_bar["value"] = m["pct"]
            self.cur_file_bytes = min(m["bytes"], self.cur_file_size)
            self.speed_lbl.config(text=f"{m['pct']}%  ·  {m['speed']}  ·  {human(self.cur_file_size)}")
            self._update_overall()
        elif kind == "file_status":
            self.batch_files[m["index"]][2] = m["status"]
            self._render_batch()
            self.cur_file_bytes = 0
            if m["status"] == "ok":
                self.file_bar["value"] = 100
        elif kind == "progress":
            self.copied, self.failed, self.bytes_done = m["copied"], m["failed"], m["bytes_done"]
            self._update_overall()
        elif kind == "finished":
            self._finished(m)

    def _finished(self, m):
        self._set_running(False)
        self.file_lbl.config(text="Current file: —")
        self.speed_lbl.config(text="")
        self.engine = None
        summary = (f"Copied: {m['copied']} files ({human(m['bytes'])})\n"
                   f"Already backed up: {m['skipped']}\n"
                   f"Failed: {m['failed']}\n"
                   f"Time: {fmt_dur(m['secs'])}")
        if m["reason"]:
            self.state_lbl.config(text="Stopped")
            messagebox.showwarning(APP_NAME, f"{m['reason']}\n\n{summary}")
        elif m["failed"]:
            self.state_lbl.config(text=f"Done — {m['failed']} failed")
            messagebox.showwarning(APP_NAME, f"Finished, but some files couldn't be copied.\n\n{summary}\n\n"
                                   f"They're listed in:\n{m['failed_list']}\nPress Start again to retry them.")
        else:
            self.state_lbl.config(text="Done ✓")
            self.overall_bar["value"] = 1000
            messagebox.showinfo(APP_NAME, f"Backup complete — no errors.\n\n{summary}")


if __name__ == "__main__":
    if os.geteuid() == 0 and os.environ.get("SUDO_USER"):
        print("Please run this without sudo — it doesn't need root, and windows opened as root "
              "often fail to show.\n   python3 " + sys.argv[0])
        sys.exit(1)
    App().mainloop()
