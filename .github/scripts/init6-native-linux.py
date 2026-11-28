import ctypes
import json
import os
from pathlib import Path
import re
import select
import shutil
import subprocess
import sys
import time

TARGETS = ("OmegaInit.Data.Nat.Lemmas", "OmegaInit.Grind.Module.Envelope")
ROOT = Path.cwd()
sys.path.insert(0, str(ROOT / "src/OmegaChecks"))
import portable
import strict_lake

scratch = ROOT / ".lake" / "init6-native-linux"
scratch.mkdir(parents=True)
workspace = scratch / "workspace"
workspace.mkdir()
build = workspace / "build"
descriptor = strict_lake.isolated_config().read_text()
descriptor = re.sub(r"(?ms)^\[\[require\]\]\n.*?(?=^\[\[|\Z)", "", descriptor, count=1)
descriptor = re.sub(r"(?m)^buildDir = .*", "buildDir = " + json.dumps(str(build)), descriptor)
(workspace / "lakefile.toml").write_text(descriptor)
lake = ["lake", "-d", workspace, "--no-cache", "build"]
_, graph = portable.import_graph("lean")
needs = [target.split(":", 1)[0].removeprefix("+") for target in strict_lake.INIT_NEEDS]
modules = set(portable.closure(graph, [*TARGETS, *needs]))
external = {dep for name in modules for dep in graph[name] if dep not in graph}
assert all(portable.root(dep) in {"Init", "Lean", "Std"} for dep in external), external
native_bin = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
group = Path("/sys/fs/cgroup")
candidate = group / next(line.split("::", 1)[1].lstrip("/")
                         for line in Path("/proc/self/cgroup").read_text().splitlines() if "::" in line)
if (candidate / "memory.events").is_file():
    group = candidate


def snapshot(label):
    files = ("memory.current", "memory.peak", "memory.max", "memory.swap.current", "memory.events", "memory.events.local")
    report = {name: (group / name).read_text().strip() for name in files if (group / name).is_file()}
    print(json.dumps({"event": label, "time_ns": time.time_ns(), "cgroup": str(group), **report}), flush=True)


def observe(process, label):
    events = group / "memory.events"
    if not events.is_file():
        return process.wait()
    libc = ctypes.CDLL(None, use_errno=True)
    event_fd = libc.inotify_init1(os.O_CLOEXEC)
    if event_fd < 0:
        raise OSError(ctypes.get_errno(), "inotify_init1")
    try:
        if libc.inotify_add_watch(event_fd, os.fsencode(events), 0x2) < 0:
            raise OSError(ctypes.get_errno(), "watch cgroup memory.events")
        child_fd = os.pidfd_open(process.pid)
        try:
            while True:
                ready, _, _ = select.select((child_fd, event_fd), (), ())
                if event_fd in ready:
                    os.read(event_fd, 4096)
                    snapshot(label + ":memory-event")
                if child_fd in ready:
                    return process.wait()
        finally:
            os.close(child_fd)
    finally:
        os.close(event_fd)


def build_stage(label, targets, *, show=True):
    log = scratch / (label + ".log")
    start = time.monotonic()
    snapshot(label + ":before")
    os.environ["OMEGA_PROBE_STAGE"] = label
    with log.open("w") as stream:
        with subprocess.Popen([*lake, *targets], stdin=subprocess.DEVNULL, stdout=stream,
                              stderr=subprocess.STDOUT, start_new_session=True) as process:
            code = observe(process, label) if show else process.wait()
    snapshot(label + ":after")
    tail = "\n".join(log.read_text(errors="replace").splitlines()[-15:])
    elapsed = time.monotonic() - start
    print(json.dumps({"stage": label, "returncode": code, "elapsed_seconds": round(elapsed, 3),
                      "tail": tail if show or code else tail.splitlines()[-1:]}), flush=True)
    return code


print(json.dumps({"arch": os.uname().machine, "kernel": os.uname().release,
                  "candidate": os.environ["OMEGA_PROBE_CANDIDATE"],
                  "diagnostic_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                  "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
                  "graph_modules": len(modules)}), flush=True)
support = portable.closure(graph, needs)
prerequisites = [name for name in portable.closure(graph, TARGETS) if name not in {*TARGETS, *support}]
for i, names in enumerate((support, prerequisites)):
    for j in range(0, len(names), 16):
        if build_stage(f"warm-{i}-{j}", ["+" + name for name in names[j:j + 16]], show=False):
            sys.exit(1)
    if i == 0 and build_stage("warm-init-plugin", strict_lake.INIT_NEEDS, show=False):
        sys.exit(1)

# Lean stays in its installed bin directory. Its temporary wrapper observes the
# two named compiler children with wait4 and a cgroup snapshot at exit.
export_log = scratch / "lean-events.jsonl"
wrapper = r'''#!/usr/bin/env python3
import json, os, signal, sys, time
from pathlib import Path

real = str(Path(__file__).with_name("lean-probe-real"))
source = next((arg for arg in sys.argv[1:]
               if arg.endswith(("/OmegaInit/Data/Nat/Lemmas.lean", "/OmegaInit/Grind/Module/Envelope.lean"))), None)
if source is None:
    os.execv(real, [real, *sys.argv[1:]])

def report(event, **data):
    group = Path(os.environ["OMEGA_PROBE_CGROUP"])
    result = {"event": event, "stage": os.environ["OMEGA_PROBE_STAGE"], "time_ns": time.time_ns(),
              "source": source, "pid": child, **data}
    for name in ("memory.current", "memory.peak", "memory.events"):
        path = group / name
        if path.is_file():
            result[name] = path.read_text().strip()
    status = Path(f"/proc/{child}/status")
    try:
        result["rss"] = [line for line in status.read_text().splitlines() if line.startswith(("VmRSS:", "VmHWM:"))]
    except (FileNotFoundError, ProcessLookupError):
        pass
    record = json.dumps(result) + "\n"
    with open(os.environ["OMEGA_PROBE_RESULT"], "a") as out:
        out.write(record)
    with open(os.environ["OMEGA_PROBE_STDOUT"], "w") as out:
        out.write(record)

child = os.fork()
if child == 0:
    os.execv(real, [real, *sys.argv[1:]])

def terminate(sig, _frame):
    report("lean-signal", signal=sig)
    try:
        os.kill(child, sig)
    except ProcessLookupError:
        pass

signal.signal(signal.SIGTERM, terminate)
signal.signal(signal.SIGINT, terminate)
report("lean-start")
_, status, usage = os.wait4(child, 0)
code = os.waitstatus_to_exitcode(status)
report("lean-exit", code=code, max_rss_kib=usage.ru_maxrss, cpu_seconds=usage.ru_utime + usage.ru_stime)
sys.exit(code if code >= 0 else 128 - code)
'''
lean = native_bin / "lean"
real = native_bin / "lean-probe-real"
os.environ["OMEGA_PROBE_CGROUP"] = str(group)
os.environ["OMEGA_PROBE_RESULT"] = str(export_log)
os.environ["OMEGA_PROBE_STDOUT"] = f"/proc/{os.getpid()}/fd/1"


def evidence(stage, targets):
    for target in targets:
        relative = Path(*target.split("."))
        library = build / "lib" / "lean" / relative
        names = sorted(file.name for file in library.parent.glob(library.name + ".*"))
        print(json.dumps({"stage": stage, "target": target, "outputs": names}), flush=True)


lean.rename(real)
try:
    lean.write_text(wrapper)
    lean.chmod(0o755)
    envelope = build_stage(TARGETS[1], ["+" + TARGETS[1]])
    evidence("envelope", TARGETS[1:])
    nat = build_stage(TARGETS[0], ["+" + TARGETS[0]])
    evidence("nat", TARGETS[:1])
    if envelope or nat:
        sys.exit(1)
    for target in TARGETS:
        relative = Path(*target.split("."))
        for directory in (build / "lib" / "lean", build / "ir"):
            prefix = directory / relative
            for file in prefix.parent.glob(prefix.name + ".*"):
                destination = scratch / "singletons" / file.relative_to(build)
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.move(file, destination)
    pair = build_stage("pair", ["+" + target for target in TARGETS])
    evidence("pair", TARGETS)
    print(json.dumps({"envelope": envelope, "nat": nat, "pair": pair}), flush=True)
    sys.exit(bool(pair))
finally:
    real.replace(lean)
