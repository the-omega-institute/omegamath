"""Build and audit the isolated foundations and expose their ordinary Lean import view."""
import hashlib
import json
import os
import re
from pathlib import Path
import shlex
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
INIT_PLUGIN = "OmegaChecks.InitCompiler:shared"
INIT_NEEDS = [INIT_PLUGIN, "+OmegaChecks.InitPort.Alternatives:olean"]
ISOLATED_BATCH_SIZE = 16
# Avoid extra Lake startups when the import closure fits in four batches.
ISOLATED_PREPARE_THRESHOLD = 4 * ISOLATED_BATCH_SIZE


def byte_seed_object():
    source = ROOT / "src/OmegaChecks/InitPort/byte_seed.c"
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    digest = hashlib.sha256(str(prefix).encode())
    for path in [source, source.with_name("strict_byte_array.h"), source.with_name("strict_nat.h"),
                 prefix / "include/lean/lean.h", ROOT / "lean-toolchain"]:
        digest.update(path.read_bytes())
    folder = ROOT / BUILD / "native"
    folder.mkdir(parents=True, exist_ok=True)
    target = folder / ("byte_seed-" + digest.hexdigest() + ".o")
    if not target.is_file():
        with tempfile.TemporaryDirectory(dir=folder) as tmp:
            obj = Path(tmp) / "byte_seed.o"
            subprocess.run(["leanc", "-fPIC", "-DLEAN_EXPORTING", "-c", source, "-o", obj], cwd=ROOT, check=True)
            os.replace(obj, target)
    return target


def foundation_config(source_dir, build_dir, label):
    comparison = ROOT / "checks/mathlib"
    source = (comparison / "lakefile.toml").read_text()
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
    # Lake resolves relative srcDir values against the package using this
    # descriptor, including when another workspace selects it via --packages.
    for target in [*expected["lean_lib"], *expected["lean_exe"]]:
        original = target["srcDir"]
        base = ROOT / source_dir if source_dir is not None and target in libraries else comparison / original
        target["srcDir"] = str(base.resolve())
        name = re.escape(json.dumps(target["name"]))
        src_dir = re.escape(json.dumps(original))
        field = rf"^(name = {name}\n(?:[^\[\n][^\n]*\n)*?srcDir = ){src_dir}$"
        source = re.sub(field, lambda match: match[1] + json.dumps(target["srcDir"]), source, flags=re.MULTILINE)
    if source_dir == "strict":
        expected["moreLinkArgs"] = [*expected.get("moreLinkArgs", []), str(byte_seed_object())]
        source = "moreLinkArgs = " + json.dumps(expected["moreLinkArgs"]) + "\n" + source
        # The elaborator is a build input. The compiled prelude has no Lean imports.
        omega_init = next(lib for lib in libraries if lib["name"] == "OmegaInit")
        # The plugin loads alternative proof modules on demand during elaboration.
        omega_init["needs"] = INIT_NEEDS
        omega_init["plugins"] = [INIT_PLUGIN]
        source = source.replace('name = "OmegaInit"\n', 'name = "OmegaInit"\n'
                                'needs = ' + json.dumps(omega_init["needs"]) + '\n' +
                                'plugins = ' + json.dumps(omega_init["plugins"]) + '\n')
    if tomllib.loads(source) != expected:
        raise ValueError(f"unexpected {label} Lake configuration")
    return write_config(f"omega-{label}.toml", source)


def reference_config():
    """Return the pinned Mathlib comparison descriptor for use by any package."""
    return foundation_config(None, "checks/mathlib/.lake/build", "reference")


def isolated_config():
    return foundation_config("strict", BUILD, "isolated")


def strict_config():
    """Ordinary `lake env` consumers share the pinned host's physical declarations."""
    from hosted import cached_view

    base = ROOT / BUILD / "lib/lean"
    kernel = isolated_config()
    view = cached_view(base)
    raw = kernel.read_text()
    return write_config("omega-strict.toml", "leanLibDir = " + json.dumps(str(view)) + "\n" + raw)


def write_config(name, source):
    config = ROOT / ".lake" / name
    config.parent.mkdir(exist_ok=True)
    if not config.exists() or config.read_text() != source:
        with tempfile.NamedTemporaryFile(mode="w", dir=config.parent, delete=False) as f:
            f.write(source)
        os.replace(f.name, config)
    return config


def lake_layout(strict, common_dir=None, *, hosted=None):
    label = "common" if common_dir else "strict"
    build_dir = ".lake/build/omega-common" if common_dir else BUILD if strict else MATHLIB_BUILD
    overlay = (foundation_config(str(common_dir), build_dir, label) if common_dir else
               isolated_config() if strict else reference_config())
    if hosted:
        hosted_lib, hosted_key = hosted
        label = "witness-" + hashlib.sha256(str(hosted_lib).encode()).hexdigest()
        build_dir = str(hosted_lib.parent / "witness-build")
        base = foundation_config("strict", build_dir, label).read_text()
        overlay = hosted_config("leanLibDir = " + json.dumps(str(hosted_lib)) + "\n" + base, hosted_key)
    command = [*MATHLIB_LAKE, "-f", overlay]
    library = hosted_lib if hosted else ROOT / build_dir / "lib/lean"
    return command, library

def host_modules(graph, requested, *, require_omega=False):
    """Find consumers of official imports, optionally requiring an Omega foundation as well."""
    from portable import closure, root

    with_omega = set()
    with_host = set()
    for name in closure(graph, requested):
        deps = graph[name]
        if root(name) == "OmegaInit" or deps & with_omega:
            with_omega.add(name)
        if deps & with_host or any(dep not in graph for dep in deps):
            with_host.add(name)
    selected = with_host & with_omega if require_omega else with_host
    return {name for name in selected if root(name) not in {"OmegaInit", "OmegaMathlib", "OmegaMath"}}


def run_profile(command):
    print("Running " + shlex.join(map(str, command)), flush=True)
    return subprocess.run(command, cwd=ROOT)


def isolated_preparation(graph, targets):
    from portable import closure, root

    modules = closure(graph, [target.removeprefix("+") for target in targets])
    if len(modules) <= ISOLATED_PREPARE_THRESHOLD:
        return
    support = []
    if any(root(name) == "OmegaInit" for name in modules):
        # Lake loads these configured targets before any OmegaInit module.
        needs = [target.split(":", 1)[0].removeprefix("+") for target in INIT_NEEDS]
        support = closure(graph, needs)
    support_names = set(support)
    remaining = [name for name in modules if name not in support_names]
    for group, needs in ((support, INIT_NEEDS if support else ()), (remaining, ())):
        # Each prefix is dependency-closed in the parsed graph. Lake still
        # validates its own traces and resolves all facets of the final targets.
        for start in range(0, len(group), ISOLATED_BATCH_SIZE):
            yield ["+" + name for name in group[start:start + ISOLATED_BATCH_SIZE]]
        if needs:
            yield needs


def build_isolated(lake, graph, targets, *, prepare):
    if prepare:
        for batch in isolated_preparation(graph, targets):
            result = run_profile([*lake, *batch])
            if result.returncode:
                return result
    return run_profile([*lake, *targets])


def build_profiles(graph, selections, options=(), original=None, *, prepare=False):
    from portable import closure, root
    from check import terminal_modules

    foundations = {"OmegaInit", "OmegaMathlib", "OmegaMath"}
    requested = set().union(*selections.values()).intersection(graph)
    mixed = host_modules(graph, requested, require_omega=True)
    lake = [*MATHLIB_LAKE, "-f", isolated_config(), "build"]
    if not requested & mixed:
        targets = original if original is not None else [*options, *selections]
        return build_isolated(lake, graph, targets, prepare=prepare)
    hosted = [target for target, names in selections.items() if names & mixed]
    independent = [target for target in selections if target not in hosted]
    required = {name for name in closure(graph, requested & mixed) if root(name) in foundations}
    independent.extend("+" + name for name in terminal_modules(graph, required))
    if independent:
        result = build_isolated(lake, graph, [*options, *independent], prepare=prepare)
        if result.returncode:
            return result
    # The isolated foundation is an input library to this build. Lake resolves
    # the real witness targets and their facets; it cannot rebuild the foundation
    # into the ordinary import view as a side effect of compiling a mixed file.
    # Lake treats these prebuilt modules as external. Bind its compilation trace
    # to the isolated basis bytes used for this particular witness build.
    from hosted import foundation_files, fingerprint
    base = ROOT / BUILD / "lib/lean"
    files = sorted(path for foundation in foundations for path in foundation_files(base, foundation))
    key = fingerprint(base, files)
    profile = hosted_config(strict_config().read_text(), key)
    return run_profile([*MATHLIB_LAKE, "-f", profile, "build", *options, *hosted])


def hosted_config(config, key):
    foundations = {"OmegaInit", "OmegaMathlib", "OmegaMath"}
    expected = tomllib.loads(config)
    expected["lean_lib"] = [lib for lib in expected["lean_lib"] if lib["name"] not in foundations]
    pattern = r'^\[\[lean_lib\]\]\nname = "(?:OmegaInit|OmegaMathlib|OmegaMath)"\n.*?(?=^\[\[|\Z)'
    config = re.sub(pattern, "", config, flags=re.MULTILINE | re.DOTALL)
    expected["moreLeanArgs"] = ["-Dweak.omegaHostedBasis=" + key]
    config = "moreLeanArgs = " + json.dumps(expected["moreLeanArgs"]) + "\n" + config
    if tomllib.loads(config) != expected:
        raise ValueError("unexpected hosted witness configuration")
    return write_config("omega-hosted-" + hashlib.sha256(config.encode()).hexdigest() + ".toml", config)


def strict_build(args):
    # Resolve Lake's own module paths and library globs, including package-qualified
    # targets. Other commands continue to expose the raw overlay for inspection.
    from check import library_mathlib_only, terminal_modules
    from portable import closure, import_graph, root
    from scope import module_path

    overlay = isolated_config()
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
        original = [str(ROOT / arg) if arg.partition(":")[0].endswith(".lean") else arg for arg in args]
        return build_profiles(graph, selections, options, original=original).returncode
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
    chosen = {target: selections.get(target, {target.removeprefix("+")}) for target in targets}
    return build_profiles(graph, chosen, options).returncode if chosen else 0


def shell_status(returncode):
    return 128 - returncode if returncode < 0 else returncode


if __name__ == "__main__":
    args = sys.argv[1:]
    if "build" in args and not {"-h", "--help"}.intersection(args):
        index = args.index("build")
        if all(option.startswith("-") for option in args[:index]):
            ret = strict_build([*args[:index], *args[index + 1:]])
            if ret == 0:
                strict_config()
            sys.exit(shell_status(ret))
    config = strict_config() if "env" in args else isolated_config()
    sys.exit(shell_status(subprocess.call([*MATHLIB_LAKE, "-f", config, *args], cwd=ROOT)))
