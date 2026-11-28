"""Build eligible targets with the strict foundations. Other Lake commands inspect the raw overlay."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[2]
MATHLIB = ROOT / "checks/mathlib"
MATHLIB_LAKE = ("lake", "-d", MATHLIB)
MATHLIB_BUILD = MATHLIB / ".lake/build"
BUILD = ".lake/build/omega-strict"
COMMON_SRC = ROOT / ".lake/omega-common-src"


def foundation_config(source_dir, build_dir, label):
    source = (ROOT / "checks/mathlib/lakefile.toml").read_text()
    # The overlays use the reference workspace's pinned packages and test targets.
    expected = tomllib.loads(source)
    package = tomllib.loads((ROOT / "lakefile.toml").read_text())["name"]
    source = source.replace(f'name = {json.dumps(expected["name"])}\n', f'name = {json.dumps(package)}\n', 1)
    expected["name"] = package
    expected["buildDir"] = str(ROOT / build_dir)
    expected["preferReleaseBuild"] = False
    roots = {"OmegaInit", "OmegaMathlib"}
    libraries = [lib for lib in expected["lean_lib"] if lib["name"] in roots]
    if {lib["name"] for lib in libraries} != roots:
        raise ValueError("missing strict foundation library")
    source = f'buildDir = {json.dumps(expected["buildDir"])}\n' + source
    release = "preferReleaseBuild = "
    official_release = [line for line in source.splitlines(keepends=True) if line.startswith(release)]
    if official_release:
        source = source.replace(official_release[0], release + "false\n", 1)
    else:
        source = release + "false\n" + source
    for lib in libraries:
        reference = lib["srcDir"]
        lib["srcDir"] = str(ROOT / source_dir)
        header = f'name = "{lib["name"]}"\nsrcDir = '
        source = source.replace(header + json.dumps(reference), header + json.dumps(lib["srcDir"]))
    if source_dir == "strict":
        # The elaborator is a build input. The compiled prelude has no Lean imports.
        omega_init = next(lib for lib in libraries if lib["name"] == "OmegaInit")
        # Build the shared library once before independent module facets load it.
        omega_init["needs"] = ["OmegaChecks.InitCompiler:shared"]
        omega_init["plugins"] = ["OmegaChecks.InitCompiler:shared"]
        source = source.replace('name = "OmegaInit"\n', 'name = "OmegaInit"\n'
                                'needs = ["OmegaChecks.InitCompiler:shared"]\nplugins = ["OmegaChecks.InitCompiler:shared"]\n')
    if tomllib.loads(source) != expected:
        raise ValueError("unexpected strict Lake configuration")
    return write_config(f"omega-{label}.toml", source)


def strict_config():
    return foundation_config("strict", BUILD, "strict")


def write_config(name, source):
    config = ROOT / ".lake" / name
    config.parent.mkdir(exist_ok=True)
    if not config.exists() or config.read_text() != source:
        with tempfile.NamedTemporaryFile(mode="w", dir=config.parent, delete=False) as f:
            f.write(source)
        os.replace(f.name, config)
    return config


def lake_layout(strict, common_dir=None):
    if common_dir is not None:
        build_dir = ".lake/build/omega-common"
        config = foundation_config(str(common_dir), build_dir, "common")
    elif strict:
        build_dir = BUILD
        config = strict_config()
    else:
        build_dir = MATHLIB_BUILD
        config = None
    command = [*MATHLIB_LAKE, "-f", config] if config else list(MATHLIB_LAKE)
    return command, ROOT / build_dir / "lib/lean"


def strict_build(args):
    # Resolve Lake's own module paths and library globs, including package-qualified
    # targets. Other commands continue to expose the raw overlay for inspection.
    from check import library_mathlib_only, terminal_modules
    from portable import closure, import_graph, root
    from scope import module_path

    overlay = strict_config()
    lake = [*MATHLIB_LAKE, "-f", overlay]
    config = tomllib.loads(overlay.read_text())
    package = config["name"]
    libraries = {lib["name"] for lib in config["lean_lib"]}
    executables = {exe["name"]: exe["root"] for exe in config["lean_exe"]}
    selections = {}
    options = []
    remaining = iter(args)
    for arg in remaining:
        if arg.startswith("-"):
            options.append(arg)
            if arg in {"-o", "--package", "-K"}:
                value = next(remaining, None)
                if value is None:
                    return subprocess.call([*lake, "build", *args], cwd=ROOT)
                options.append(value)
        else:
            selections[arg] = set()
    # File targets passed to this root entry point keep their original spelling
    # relative to the caller, even though Lake's workspace is nested.
    selections = {str(ROOT / target) if target.partition(":")[0].endswith(".lean") else target: names
                  for target, names in selections.items()}
    if not selections:
        selections.update((target, set()) for target in config["defaultTargets"])
    for target in list(selections):
        if target in {"@", "@/", package, f"@{package}", f"@{package}/"}:
            del selections[target]
            selections.update((name, set()) for name in config["defaultTargets"])
    for target in selections:
        base = target.partition(":")[0]
        name = base.rsplit("/", 1)[-1]
        if name in libraries:
            result = subprocess.check_output([*lake, "--json", "query", base + ":modules"], cwd=ROOT, text=True)
            selections[target].update(json.loads(result))
        elif name in executables:
            selections[target].add(executables[name])
        else:
            query = subprocess.run([*lake, "query", base + ":lean"], cwd=ROOT, text=True, capture_output=True)
            if query.returncode == 0:
                source = (ROOT / query.stdout.strip()).resolve()
                if source.is_relative_to(ROOT) and (name := module_path(str(source.relative_to(ROOT)))):
                    selections[target].add(name)
    all_roots = set().union(*selections.values())
    _, graph = import_graph("lean")
    skipped = library_mathlib_only(graph, all_roots & graph.keys())
    if not skipped:
        file_targets = {arg: str(ROOT / arg) for arg in args if arg.partition(":")[0].endswith(".lean")}
        return subprocess.call([*lake, "build", *(file_targets.get(arg, arg) for arg in args)], cwd=ROOT)
    targets = []
    eligible = set()
    skipped_facets = []
    for target, names in selections.items():
        if names.isdisjoint(skipped):
            targets.append(target)
        else:
            if ":" in target:
                skipped_facets.append(target)
            eligible.update(name for name in closure(graph, names & graph.keys())
                            if name not in skipped and root(name) != "OmegaBuild")
    if skipped_facets:
        # Have Lake validate explicit facets on the official side even when all
        # their strict jobs are skipped. --no-build exits 3 for an unbuilt facet.
        reference = tomllib.loads((MATHLIB / "lakefile.toml").read_text())["name"]
        qualified = [target.replace(f"@{package}/", f"@{reference}/", 1) if target.startswith(f"@{package}/")
                     else target for target in skipped_facets]
        result = subprocess.run([*MATHLIB_LAKE, "--no-build", "build", *qualified],
                                cwd=ROOT, capture_output=True, text=True)
        if result.returncode not in (0, 3):
            sys.stderr.write(result.stdout + result.stderr)
            return result.returncode
    targets.extend("+" + name for name in terminal_modules(graph, eligible))
    return subprocess.call([*lake, "build", *options, *targets], cwd=ROOT) if targets else 0


if __name__ == "__main__":
    args = sys.argv[1:]
    if "build" in args and not {"-h", "--help"}.intersection(args):
        index = args.index("build")
        if all(option.startswith("-") for option in args[:index]):
            sys.exit(strict_build([*args[:index], *args[index + 1:]]))
    sys.exit(subprocess.call([*MATHLIB_LAKE, "-f", strict_config(), *args], cwd=ROOT))
