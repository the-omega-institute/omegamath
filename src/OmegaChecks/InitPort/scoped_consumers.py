"""Measure which imports expose a common complete type for slice and envelope propositions."""
from bisect import bisect_right
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess
import tempfile

import finite_consumers
import public_clients

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SLICE_MODULES = {"Init.Data.Array.Sort.Lemmas", "Init.Data.Slice.Array.Lemmas", "Init.Data.Slice.List.Lemmas",
                 "Init.Data.Slice.InternalLemmas", "Init.Data.Slice.Lemmas"}
MODULES = SLICE_MODULES | {"Init.Grind.Module.Envelope"}


def scopes(checks):
    result = {}
    for owner, name, mode in checks:
        valid_modes = {"ordinary", "all"}
        if owner in {"Init.Data.Slice.Array.Lemmas", "Init.Data.Array.Sort.Lemmas"}:
            valid_modes.add("with-collect")
        if owner not in MODULES or mode not in valid_modes or (owner, name) in result:
            raise ValueError(f"invalid module-body conversion certificate at {owner}/{name}")
        result[owner, name] = mode
    return result


def candidates(rows):
    found = set()
    for row in rows:
        owner = row["module"]
        gap = row.get("originalTypeGap") or ""
        if not row["matchingNameAndModule"] or row.get("originalTypeChecked") is not False or row["kind"] != "theorem":
            continue
        if ((owner in SLICE_MODULES and "The upstream public interface hides" in gap) or
                (owner == "Init.Grind.Module.Envelope" and "Public reduction of the pinned statement" in gap)):
            found.add((owner, row["name"]))
    return found


def _reject_ordinary(library, client, names, strict):
    env = dict(os.environ, LEAN_PATH=str(library)) if strict else os.environ
    result = subprocess.run(["lean", "--json", client], env=env, cwd=ROOT, capture_output=True, text=True)
    sections = [i for i, line in enumerate(client.read_text().splitlines(), 1) if line == "section"]
    errors = [row for line in result.stdout.splitlines() if (row := json.loads(line))["severity"] == "error"]
    rejected = {bisect_right(sections, row["pos"]["line"]) - 1 for row in errors}
    if not result.returncode or len(sections) != len(names) or rejected != set(range(len(names))):
        raise ValueError(f"ordinary import did not reject every corresponding client in {client.name}")


def certificates(product, rows):
    selected = candidates(rows)
    patterns = {(row["module"], row["name"]) for row in rows if row["matchingNameAndModule"] and
                row.get("originalTypeChecked") is False and row["kind"] == "theorem" and
                "The exported upstream model has no visible body." in (row.get("originalTypeGap") or "")}
    if not selected and not patterns:
        return []
    grouped = defaultdict(list)
    for owner, name in sorted(finite_consumers.sites(selected | patterns)):
        grouped[owner].append(name)
    library = product / "lib"
    with tempfile.TemporaryDirectory(dir=product) as temp:
        for owner, names in grouped.items():
            directory = Path(temp) / owner
            directory.mkdir()
            (directory / "sites.txt").write_text("\n".join(names) + "\n")
            matcher_names = [name for name in names if (owner, name) in patterns]
            if matcher_names:
                clients = directory / "PatternTransport"
                clients.mkdir()
                (clients / "sites.txt").write_text("\n".join(matcher_names) + "\n")
                (clients / "Official.lean").write_text((HERE / "consumers/PatternTransport.lean").read_text() + "\n")
                for variant in ("OfficialChanged", "Strict", "StrictChanged", "StrictPinned"):
                    module = owner.replace("Init.", "OmegaInit.", 1) if variant.startswith("Strict") else owner
                    (clients / (variant + ".lean")).write_text(
                        f"module\nprelude\nimport {module}\nset_option linter.unusedVariables false\n")
        result = subprocess.run([*public_clients.REFERENCE_LAKE, "env", "lean", "--run", HERE / "ScopedConsumerCheck.lean", library, temp],
                                cwd=ROOT, capture_output=True, text=True)
        if result.returncode:
            raise ValueError(result.stderr + result.stdout)
        checks = sorted(json.loads(line) for line in result.stdout.splitlines())
        certified = scopes(checks)
        if not certified.keys() <= selected:
            raise ValueError("module-body evidence for a declaration outside the selected modules")
        by_import = defaultdict(set)
        for (owner, name), mode in certified.items():
            by_import[owner, mode].add(name)
        for owner in grouped:
            matcher_clients = Path(temp) / owner / "PatternTransport"
            if matcher_clients.is_dir():
                names = {name for module, name in patterns if module == owner}
                public_clients.check(library, matcher_clients, names, "Changed")
                _reject_ordinary(library, matcher_clients / "StrictPinned.lean", names, True)
            cases = Path(temp) / owner / "SliceTransportCases"
            if cases.is_file():
                client = cases.with_name("SliceTransport.lean")
                client.write_text((HERE / "consumers/SliceTransport.lean").read_text() + "\n" + cases.read_text())
                subprocess.run(["lean", client], cwd=ROOT, check=True)
        for (owner, mode), names in by_import.items():
            directory = Path(temp) / owner / mode
            public_clients.check(library, directory, names, "Changed")
            _reject_ordinary(library, directory / "OfficialOrdinary.lean", names, False)
            if mode != "ordinary":
                _reject_ordinary(library, directory / "StrictOrdinary.lean", names, True)
        examples = {
            "SubarrayMergeSort.lean": {("Init.Data.Array.Sort.Lemmas", "Subarray.toList_mergeSort")},
            "SubarrayIndex.lean": {("Init.Data.Slice.Array.Lemmas", "Subarray.getElem_toList"),
                                   ("Init.Data.Slice.Array.Lemmas", "Subarray.getElem_eq_getElem_toList")},
        }
        for filename, required in examples.items():
            if required <= certified.keys():
                source = (HERE / "consumers" / filename).read_text()
                path = Path(temp) / filename
                for strict in (False, True):
                    path.write_text(source if strict else source.replace("import OmegaInit.", "import Init."))
                    env = dict(os.environ, LEAN_PATH=str(library)) if strict else os.environ
                    subprocess.run(["lean", path], cwd=ROOT, env=env, check=True)
    return checks
