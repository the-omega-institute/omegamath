"""Exercise the Omega result reader and writer."""

import base64
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import audit_cache


REPORT = b'{"backend":"mathlib","consumerModules":["Consumer.Root"],"declarations":[]}\n'


class AuditCacheTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def runner(self, name):
        project = self.root / name
        for relative in audit_cache.RULES:
            dest = project / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(audit_cache.ROOT / relative, dest)
        inputs = []
        for label in ("strict/Consumer.Root/olean", "strict/Consumer.Import/olean", "reference/Consumer.Import/olean", "driver/omegaAudit"):
            path = project / "stage" / label
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(label)
            inputs.append([label, str(path)])
        self.write_manifest(project, {"kind": "official-interface", "arguments": ["Consumer.Root", "Consumer.Other", "--basis"],
                                     "report": str(project / "report.json"), "files": inputs})
        return project

    def write_manifest(self, project, data):
        (project / "manifest.json").write_text(json.dumps(data))

    def invoke(self, project, operation, code):
        stdout = io.StringIO()
        with patch.object(audit_cache, "ROOT", project), patch.dict(os.environ, OMEGA_AUDIT_CACHE=str(project / "cache")), \
             redirect_stdout(stdout):
            args = [operation, str(project / "manifest.json")]
            if code:
                with self.assertRaises(SystemExit) as error:
                    audit_cache.main(args)
                self.assertEqual(error.exception.code, code, stdout.getvalue())
            else:
                audit_cache.main(args)
        return stdout.getvalue()

    def seed(self):
        first = self.runner("producer")
        self.assertIn("miss", self.invoke(first, "lookup", 1))
        (first / "report.json").write_bytes(REPORT)
        self.invoke(first, "store", 0)
        records = list((first / "cache/produced").glob("*.json"))
        self.assertEqual(len(records), 1)
        return records[0]

    def restore(self, project, record):
        dest = project / "cache/restored" / record.name
        dest.parent.mkdir(parents=True)
        shutil.copyfile(record, dest)
        return dest

    def test_same_inputs_in_another_checkout_restore_original_report_bytes(self):
        record = self.seed()
        consumer = self.runner("consumer")
        manifest = json.loads((consumer / "manifest.json").read_text())
        manifest["files"].reverse()
        self.write_manifest(consumer, manifest)
        self.restore(consumer, record)
        self.assertIn("hit", self.invoke(consumer, "lookup", 0))
        self.assertEqual((consumer / "report.json").read_bytes(), REPORT)
        self.assertFalse((consumer / "cache/produced").exists())

    def test_transitive_inputs_driver_and_audit_rules_each_invalidate(self):
        record = self.seed()
        for i, file in enumerate(("stage/strict/Consumer.Import/olean", "stage/reference/Consumer.Import/olean",
                                  "stage/driver/omegaAudit", "src/OmegaChecks/check.py", "lean-toolchain")):
            with self.subTest(file=file):
                consumer = self.runner(f"consumer-{i}")
                self.restore(consumer, record)
                (consumer / file).write_bytes(b"changed input")
                self.assertIn("miss", self.invoke(consumer, "lookup", 1))
                self.assertFalse((consumer / "report.json").exists())

    def test_backend_kind_ordered_roots_and_report_presence_each_invalidate(self):
        record = self.seed()
        for i, change in enumerate(({"kind": "common-interface"}, {"arguments": ["Consumer.Other", "Consumer.Root", "--basis"]},
                                    {"arguments": ["Consumer.Root", "--basis"]}, {"report": None})):
            with self.subTest(change=change):
                consumer = self.runner(f"consumer-{i}")
                self.restore(consumer, record)
                self.write_manifest(consumer, json.loads((consumer / "manifest.json").read_text()) | change)
                self.assertIn("miss", self.invoke(consumer, "lookup", 1))
                self.assertFalse((consumer / "report.json").exists())

    def test_corrupt_record_never_replaces_the_report(self):
        record = self.seed()
        for i, change in enumerate(({"report": base64.b64encode(b"changed report").decode()}, {"report": "?"},
                                    {"kind": "strict-kernel"}, {"key": "f" * 64}, {"schema": "obsolete"})):
            with self.subTest(change=change):
                consumer = self.runner(f"consumer-{i}")
                restored = self.restore(consumer, record)
                restored.write_text(json.dumps(json.loads(restored.read_text()) | change))
                previous = consumer / "report.json"
                previous.write_bytes(b"previous report")
                self.invoke(consumer, "lookup", 1)
                self.assertEqual(previous.read_bytes(), b"previous report")
                self.assertFalse((consumer / "cache/produced").exists())

    def test_changed_input_or_missing_report_prevents_store(self):
        project = self.runner("producer")
        self.assertIn("miss", self.invoke(project, "lookup", 1))
        self.invoke(project, "store", 1)
        (project / "report.json").write_bytes(REPORT)
        (project / "stage/strict/Consumer.Import/olean").write_bytes(b"changed since lookup")
        self.invoke(project, "store", 1)
        self.assertFalse((project / "cache/produced").exists())


if __name__ == "__main__":
    unittest.main()
