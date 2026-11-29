"""Regression fixtures for affected Omega targets."""
from itertools import permutations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import scope
import portable
import check
from check import library_backend_candidates


class ScopeTests(unittest.TestCase):
    graph = {
        "OmegaInit.Core": set(),
        "OmegaMathlib.Fib": {"OmegaInit.Core"},
        "OmegaMath.Independent": {"OmegaInit.Core"},
        "OmegaMath.Direct": {"OmegaMathlib.Fib"},
        "OmegaMath.Downstream": {"OmegaMath.Direct"},
        "OmegaMath.Observation": {"OmegaMath.Downstream"},
        "OmegaMath.IndependentUse": {"OmegaMath.Independent"},
        "OmegaMath.Ordinary": set(),
        "OmegaChecks.Portable.Common": {"OmegaMathlib.Fib"},
    }
    official = {"OmegaInit.Core": set(), "OmegaMathlib.Fib": {"OmegaInit.Core", "Mathlib.Fib"}}

    def test_dependency_closure_order_is_stable_across_input_orders(self):
        for order in permutations(("B", "C", "D")):
            graph = {name: set() for name in order}
            graph["A"] = set(order)
            self.assertEqual(portable.closure(graph, ["A"]), ["B", "C", "D", "A"])

    def test_port_selects_direct_and_transitive_consumers_and_common(self):
        plan = scope.plan(self.graph, self.official, {"OmegaMathlib.Fib"}, set(), [])
        self.assertEqual(plan["library"], ["OmegaChecks.Portable.Common", "OmegaMath.Direct",
                                           "OmegaMath.Downstream", "OmegaMath.Observation", "OmegaMathlib.Fib"])
        self.assertEqual(plan["consumers"], ["OmegaChecks.Portable.Common", "OmegaMath.Direct",
                                             "OmegaMath.Downstream", "OmegaMath.Observation"])
        self.assertEqual(plan["common"], ["OmegaChecks.Portable.Common", "OmegaMathlib.Fib"])
        self.assertEqual(set(scope.cache_targets(plan)), set(plan["library"] + plan["consumers"]) |
                         {scope.AUDIT, scope.CERTIFICATE} | scope.IMPORTER_INPUTS)

    def test_project_and_shared_inputs_select_their_dependents(self):
        for changed, shared, expected in [
            ({"OmegaMath.Direct"}, [], ["OmegaMath.Direct", "OmegaMath.Downstream", "OmegaMath.Observation"]),
            ({"OmegaInit.Core"}, [], sorted({"OmegaMath.Direct", "OmegaMath.Downstream", "OmegaMath.Independent",
                                            "OmegaChecks.Portable.Common", "OmegaMath.IndependentUse",
                                            "OmegaMath.Observation"})),
            ({"OmegaMath.Ordinary"}, [], ["OmegaMath.Ordinary"]),
            (set(), ["lean-toolchain"], sorted({"OmegaMath.Direct", "OmegaMath.Downstream", "OmegaMath.Independent",
                                               "OmegaChecks.Portable.Common", "OmegaMath.IndependentUse",
                                               "OmegaMath.Observation", "OmegaMath.Ordinary"})),
        ]:
            with self.subTest(changed=changed, shared=shared):
                plan = scope.plan(self.graph, self.official, changed, set(), shared)
                self.assertEqual(plan["consumers"], expected)
                self.assertEqual(plan["shared"], shared)

    def test_ordinary_importer_runs_when_either_input_is_affected(self):
        graph = dict(self.graph, OmegaMath=set())
        for name in scope.IMPORTER_INPUTS | {"OmegaMath.Direct"}:
            with self.subTest(name=name):
                plan = scope.plan(graph, self.official, {name}, set(), [])
                self.assertEqual(scope.importer_affected(plan), name in scope.IMPORTER_INPUTS)
                self.assertEqual(scope.IMPORTER_INPUTS <= set(scope.cache_targets(plan)),
                                 name in scope.IMPORTER_INPUTS)

    def test_official_import_edge_affects_port_and_its_clients(self):
        official = dict(self.official, **{"OmegaMathlib.Fib": {"OmegaMath.Ordinary"}})
        plan = scope.plan(self.graph, official, {"OmegaMath.Ordinary"}, set(), [])
        self.assertIn("OmegaMath.Direct", plan["consumers"])

    def test_backend_command_inputs_and_ordinary_marked_module_reach_scope(self):
        for path in ("src/OmegaBuild/Commands.lean", "src/OmegaBuild/Plan.lean"):
            name = scope.module_path(path)
            self.assertIn(name, scope.CHECK_INPUTS)
            plan = scope.plan({**self.graph, name: set()}, self.official, {name}, set(), [])
            self.assertEqual(plan["shared"], [name])
            self.assertNotIn(name, plan["library"])
        graph = {**self.graph, "OmegaBuild.Commands": set(),
                 "OmegaMath.Markable": {"OmegaBuild.Commands"}, "OmegaMath.Inherited": {"OmegaMath.Markable"}}
        result = scope.plan(graph, self.official, {"OmegaMath.Markable"}, set(), [])
        self.assertEqual(result["consumers"], ["OmegaMath.Inherited", "OmegaMath.Markable"])

    def test_strict_witnesses_are_resolved_officially_only_if_they_can_use_a_marker(self):
        graph = {"OmegaBuild.Commands": set(), "OmegaMath.Base": set(),
                 "OmegaMath.Optional": {"OmegaBuild.Commands"},
                 "OmegaChecks.Mixed": {"OmegaMath.Base"},
                 "OmegaChecks.Optional": {"OmegaMath.Optional"},
                 "OmegaMath.Marked": {"OmegaBuild.Commands"},
                 "OmegaMath.Umbrella": {"OmegaMath.Marked"}, "OmegaChecks.UmbrellaWitness": {"OmegaMath.Umbrella"}}
        self.assertEqual(library_backend_candidates(graph, graph),
                         ["OmegaMath.Optional", "OmegaChecks.Optional", "OmegaMath.Marked", "OmegaMath.Umbrella", "OmegaChecks.UmbrellaWitness"])

    def test_full_and_incremental_probes_schedule_only_eligible_strict_roots(self):
        graph = {"OmegaMath.Base": set(), "OmegaChecks.Marked": {"OmegaMath.Base"},
                 "OmegaChecks.Inherited": {"OmegaChecks.Marked"}, "OmegaChecks.Sibling": {"OmegaMath.Base"}}
        skipped = {"OmegaChecks.Marked": ["OmegaChecks.Marked"],
                   "OmegaChecks.Inherited": ["OmegaChecks.Inherited", "OmegaChecks.Marked"]}
        with patch.object(check, "library_graph", return_value=graph), \
             patch.object(check, "library_mathlib_only", return_value=skipped):
            for entry in (check.check_library, check.check_incremental):
                with self.subTest(entry=entry), patch.object(check, "build", side_effect=StopIteration) as build:
                    # Stop at the first build request, before probes modify files or run the auditor.
                    with self.assertRaises(StopIteration):
                        entry()
                    build.assert_called_once_with(["OmegaChecks.Sibling"])

    def test_affected_product_client_uses_generated_imports_and_preserves_other_targets(self):
        client = "OmegaChecks.InitPort.consumers.SubarrayMergeSort"
        graph = {client: {"OmegaInit.Data.Array.Sort.Lemmas", "OmegaInit.Data.Slice.Array.Lemmas"},
                 "OmegaChecks.Other": set()}
        with patch.object(check, "library_graph", return_value=graph), \
             patch.object(check, "check_generated_clients") as generated, \
             patch.object(check, "build") as seed, \
             patch.object(check, "library_mathlib_only", return_value=set()):
            check.check_library([client, "OmegaChecks.Other"])
            generated.assert_called_once_with([client], graph)
            seed.assert_called_once_with(["OmegaChecks.Other"])
            seed.reset_mock()
            check.check_library([client])
            seed.assert_not_called()

    def test_current_builds_backend_programs_officially_and_tests_mixed_selections(self):
        graph = {"OmegaBuild.Commands": set(), "OmegaBuild.Plan": {"OmegaBuild.Commands"},
                 "OmegaChecks.Witness": set()}
        with patch.object(check, "library_graph", return_value=graph), \
             patch.object(check, "run") as official, patch.object(check, "build") as strict:
            check.check_library(["OmegaBuild.Commands", "OmegaBuild.Plan"])
            official.assert_called_once_with("lake", "build", "+OmegaBuild.Plan")
            strict.assert_not_called()
            check.check_library(["OmegaBuild.Commands", "OmegaBuild.Plan", "OmegaChecks.Witness"])
            strict.assert_called_once_with(["OmegaChecks.Witness"])
            with self.assertRaisesRegex(ValueError, "unknown Omega module"):
                check.check_library(["OmegaBuild.Typo"])

    def test_deletions_preserve_errors_for_surviving_imports_and_required_inputs(self):
        for missing in ({"OmegaMath.Direct"}, {scope.CERTIFICATE}):
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, "still required"):
                scope.plan(self.graph, self.official, missing, missing, [])
        with self.assertRaisesRegex(ValueError, "module trees differ"):
            scope.plan(self.graph, {"OmegaInit.Core": set()}, set(), set(), [])
        removed = {"OmegaMath.Removed"}
        plan = scope.plan(self.graph, self.official, removed, removed, [])
        self.assertEqual(scope.cache_targets(plan), [])
        self.assertEqual(scope.report_file(plan), "")

    def test_empty_unrelated_and_missing_changed_manifests(self):
        with TemporaryDirectory() as temporary:
            paths = Path(temporary) / "changed"
            with self.assertRaises(FileNotFoundError):
                scope.discover(paths)
            for content in (b"", b"README.md\0", b"other/External.lean\0"):
                paths.write_bytes(content)
                plan = scope.discover(paths)
                self.assertEqual(scope.cache_targets(plan), [])
                self.assertEqual(scope.report_file(plan), "")
            paths.write_bytes(b"src/OmegaMath/Unterminated.lean")
            with self.assertRaisesRegex(ValueError, "NUL-separated"):
                scope.discover(paths)

    def test_discovery_reads_strict_reference_and_product_foundations(self):
        with TemporaryDirectory() as temporary:
            project = Path(temporary)
            strict = project / "strict/OmegaInit/Core.lean"
            official = project / "src/OmegaInit/Core.lean"
            strict_fib = project / "strict/OmegaMathlib/Data/Nat/Fib/Basic.lean"
            official_fib = project / "checks/mathlib/src/OmegaMathlib/Data/Nat/Fib/Basic.lean"
            product_fib = project / "src/OmegaMathlib/Data/Nat/Fib/Basic.lean"
            consumer = project / "src/OmegaMath/Use.lean"
            for path in (strict, official, strict_fib, official_fib, product_fib, consumer):
                path.parent.mkdir(parents=True)
                path.touch()
            paths = project / "changed"
            paths.write_bytes(b"strict/OmegaInit/Core.lean\0Other/Host.lean\0")

            def read(args, *, cwd, text, input=None):
                self.assertEqual(cwd, project)
                self.assertTrue(text)
                if args == ("git", "ls-files", "-co", "--exclude-standard", "-z", "--",
                            *portable.STRICT_SOURCES, *portable.LIBRARY_SOURCES):
                    return "strict/OmegaInit/Core.lean\0" + str(strict_fib.relative_to(project)) + "\0src/OmegaMath/Use.lean\0"
                if args == ("git", "ls-files", "-co", "--exclude-standard", "-z", "--", *portable.FOUNDATION_SOURCES):
                    return "src/OmegaInit/Core.lean\0" + str(official_fib.relative_to(project)) + "\0"
                if args == ("git", "ls-files", "-co", "--exclude-standard", "-z", "--", *portable.PRODUCT_FOUNDATION_SOURCES):
                    return str(product_fib.relative_to(project)) + "\0"
                self.assertEqual(args, ("lean", "--deps-json", "--stdin"))
                definitions = {strict: [], consumer: ["OmegaInit.Core"], official: ["Init.Core"],
                               strict_fib: [], official_fib: ["Mathlib.Data.Nat.Fib.Basic"],
                               product_fib: ["OmegaInit.Core"]}
                self.assertIn(input.splitlines(), [[str(strict), str(consumer), str(strict_fib)],
                                                  [str(official), str(official_fib)], [str(product_fib)]])
                return json.dumps({"imports": [{"errors": [], "result": {
                    "imports": [{"module": name} for name in definitions[Path(file)]]
                }} for file in input.splitlines()]})

            with patch.object(scope, "ROOT", project), patch.object(portable, "ROOT", project), \
                 patch.object(subprocess, "check_output", side_effect=read) as process:
                plan = scope.discover(paths)
            self.assertEqual(process.call_count, 6)
            self.assertEqual(scope.module_path(str(official_fib.relative_to(project))), scope.FIBONACCI)
            self.assertEqual(plan, {"shared": [], "library": ["OmegaInit.Core", "OmegaMath.Use", scope.FIBONACCI],
                                    "basis": ["OmegaInit.Core", scope.FIBONACCI], "consumers": ["OmegaMath.Use"],
                                    "common": ["OmegaInit.Core", scope.FIBONACCI]})


if __name__ == "__main__":
    unittest.main()
