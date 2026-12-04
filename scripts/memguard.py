#!/usr/bin/env python3
"""Memory guard for Veil runs.

Veil's build script caps each `lean` process, but the compiled model checker
is a separate binary that it does not watch, and a model check that outgrows
the machine can exhaust memory. This sums the RSS of every `lean` process and
model-checker binary working in one Veil workspace and kills them all above a
cap.

  memguard.py [--mem-gib N] WORKSPACE -- COMMAND...

Exit status: the command's, or 2 if the cap was hit.
"""

import argparse
import os
import signal
import subprocess
import sys
import threading
import time


def physical_gib():
    """Physical memory in GiB, on Linux (/proc/meminfo) or macOS (sysctl)."""
    try:
        for line in open("/proc/meminfo"):
            if line.startswith("MemTotal:"):
                return int(line.split()[1]) / 2**20
    except OSError:
        pass
    try:
        return int(subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True)) / 2**30
    except (OSError, subprocess.CalledProcessError, ValueError):
        return 16.0


def default_veil_src():
    """The Unveil skill's pinned Veil workspace for this machine."""
    import pathlib
    import platform
    machine = platform.machine().lower()
    arch = "aarch64" if machine in ("arm64", "aarch64") else machine
    os_name = "darwin" if sys.platform == "darwin" else "linux"
    return pathlib.Path.home() / f".cache/unveil/skill/7277d7f05700-{arch}-{os_name}"


class Watchdog(threading.Thread):
    """Sums the RSS of every lean process and model-checker binary working in
    target/veil, records the peak, and kills them all above the cap."""

    def __init__(self, cap_gib, workspace):
        super().__init__(daemon=True)
        self.ws = str(workspace)
        self.cap_kib = int(cap_gib * 2**20)
        self.peak_kib = 0
        self.tripped = False
        self.stop = threading.Event()

    def ours(self):
        out = subprocess.run(["ps", "-eo", "pid=,rss=,args="], capture_output=True, text=True).stdout
        procs = []
        for line in out.splitlines():
            parts = line.split(None, 2)
            if len(parts) < 3:
                continue
            pid, rss, cmd = parts
            if self.ws not in cmd:
                continue
            exe = cmd.split()[0]
            if exe.endswith("/lean") or "model_checker_builds" in exe:
                procs.append((int(pid), int(rss)))
        return procs

    def run(self):
        while not self.stop.wait(1.0):
            procs = self.ours()
            total = sum(r for _, r in procs)
            self.peak_kib = max(self.peak_kib, total)
            if total > self.cap_kib:
                self.tripped = True
                for pid, _ in procs:
                    try:
                        os.kill(pid, signal.SIGKILL)
                    except OSError:
                        pass



def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--mem-gib", type=float, default=round(physical_gib() * 0.4, 1))
    p.add_argument("workspace")
    p.add_argument("command", nargs=argparse.REMAINDER)
    a = p.parse_args()
    cmd = a.command[1:] if a.command[:1] == ["--"] else a.command
    dog = Watchdog(a.mem_gib, os.path.abspath(a.workspace))
    dog.start()
    started = time.time()
    rc = subprocess.run(cmd, env=dict(os.environ, UNVEIL_MEM_CAP_GIB=str(a.mem_gib))).returncode
    dog.stop.set()
    print(f"memguard: {time.time() - started:.0f} s, peak memory {dog.peak_kib / 2**20:.1f} GiB "
          f"(cap {a.mem_gib} GiB)")
    if dog.tripped:
        print(f"memguard: STOPPED at the {a.mem_gib} GiB cap; this needs a bigger machine "
              f"(raise --mem-gib / VEIL_MEM_GIB there)")
        sys.exit(2)
    sys.exit(rc)


if __name__ == "__main__":
    main()
