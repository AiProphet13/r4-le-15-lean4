"""Have the Lean kernel check R4Le15.lean. Needs Lean 4.36.0-rc1 and a built Mathlib for that toolchain
(set R4_LAKE_PACKAGES and R4_LEAN, see README.md; nothing is written there). Takes about 2 to 4 minutes and 4 GB of memory.
usage: py -3.12 check.py [another.lean]"""
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.environ.get("R4_LAKE_PACKAGES", "")   # the .lake/packages folder of a Lake project with a built Mathlib
LEAN = os.environ.get("R4_LEAN", "")            # full path of lean.exe (toolchain 4.36.0-rc1)
if not BASE or not LEAN:
    sys.exit("check.py: set the environment variables R4_LAKE_PACKAGES (the .lake/packages folder of a Lake project "
             "with a built Mathlib) and R4_LEAN (the full path of lean.exe) before running. See README.md, How to run.")
WANT = "'PrimeAtta.R4_le_15' depends on axioms: [propext, Classical.choice, Quot.sound]"

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
env = dict(os.environ)
env["LEAN_PATH"] = ";".join(p for p in (os.path.join(BASE, n, ".lake", "build", "lib", "lean")
                                        for n in sorted(os.listdir(BASE))) if os.path.isdir(p))
name = sys.argv[1] if len(sys.argv) > 1 else "R4Le15.lean"
print("Lean is checking %s ..." % name, flush=True)
start = time.time()
try:
    run = subprocess.run([LEAN, os.path.join(HERE, name)], env=env, capture_output=True, text=True, encoding="utf-8",
                         errors="replace", creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0), timeout=3600)
except subprocess.TimeoutExpired:
    print("NOT ACCEPTED (still running after an hour, stopped)")
    sys.exit(1)
out = (run.stdout + run.stderr).strip()
# accepted only if Lean exits cleanly, reports no error, and the theorem rests on the three standard axioms alone
ok = run.returncode == 0 and "error" not in out and WANT in out
print(WANT if ok else out)
print("%s  (exit %d, %.0f seconds)" % ("CHECKED BY THE LEAN KERNEL" if ok else "NOT ACCEPTED", run.returncode,
                                      time.time() - start))
sys.exit(0 if ok else 1)
