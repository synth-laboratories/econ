import hashlib
import tempfile
import unittest
from pathlib import Path

from lint import inventory, links


class ArchiveLintTests(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent)
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.page = self.root / "example.md"
        self.page.write_bytes(b"example")
        self.row = hashlib.sha256(b"example").hexdigest() + "  example.md\n"
        self.manifest = self.root / "SHA256SUMS"
        self.manifest.write_text(self.row)

    def test_detects_changed_and_unlisted_files(self) -> None:
        self.assertEqual(inventory(self.root), [])
        self.page.write_bytes(b"edit")
        (self.root / "extra").touch()
        self.assertEqual(
            inventory(self.root), ["example.md: SHA-256 mismatch", "extra: unlisted file"]
        )

    def test_detects_duplicate_and_missing_files(self) -> None:
        self.manifest.write_text(self.row * 2)
        self.page.unlink()
        self.assertEqual(len(inventory(self.root)), 2)

    def test_checks_local_links_and_skips_examples(self) -> None:
        self.page.write_text(
            "[self](example.md) [absent](missing.md) [outside](../test_lint.py)\n"
            "```md\n[placeholder](missing.md)\n```\n"
        )
        errors = links(self.root, self.page)
        self.assertEqual(len(errors), 2)
        self.assertIn("missing.md", errors[0])
        self.assertIn("../test_lint.py", errors[1])
