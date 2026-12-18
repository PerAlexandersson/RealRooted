#!/usr/bin/env python3
"""Source-only regressions for the Literature Links exporter (no Lean or Git writes)."""

from __future__ import annotations

import json
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True

import export_literature_links as export
from challenge_catalog import CatalogError, parse_challenge_source, source_declarations

REVISION = "a" * 40


def entry(*, doi: str = "", url: str = "", kind: str = "article-journal") -> dict:
    csl = {"type": kind, "title": "A paper"}
    if doi:
        csl["DOI"] = doi
    if url:
        csl["URL"] = url
    return {"label": "A26", "csl": csl, "bibtex": ""}


class ReferenceTests(unittest.TestCase):
    def test_explicit_identifiers_and_old_arxiv_versions(self) -> None:
        self.assertEqual(export.direct_identifiers(
            "arXiv:math/0611826v2, https://arxiv.org/pdf/2501.12345v3.pdf; "
            "[paper](https://doi.org/10.1234/THING(2))."
        ), [("arxiv", "math/0611826", "v2"), ("arxiv", "2501.12345", "v3"),
            ("doi", "10.1234/thing(2)", None)])
        self.assertEqual(export.direct_identifiers("Theorem 2.4 (2007); issue #2634"), [])

    def test_paper_identity_and_revision_are_not_conflated(self) -> None:
        bib = export.Bibliography({"Paper": entry(
            doi="10.1234/paper", url="https://arxiv.org/abs/2501.12345")})
        published = bib.references("[@Paper, Thm. 2.4]", set())[0]
        versioned = bib.references("arXiv:2501.12345v2, Theorem 2.4", set())[0]
        self.assertEqual(published.locator, "Thm. 2.4")
        self.assertEqual(versioned.version, "v2")
        self.assertNotEqual(published.paper, versioned.paper)
        self.assertTrue(bib.papers[versioned.paper].uri.startswith("https://arxiv.org/"))

    def test_eprint_metadata_and_missing_identifier(self) -> None:
        paper = entry()
        paper["bibtex"] = '@article{key, eprint = {math/0611826v2}}'
        bib = export.Bibliography({"Old": paper, "Book": entry()})
        skipped: set[str] = set()
        refs = bib.references("[@Old, Sec. 3; @Book; @Unknown]", skipped)
        self.assertEqual(refs, [export.Reference("Old", "v2", "Sec. 3")])
        self.assertEqual(skipped, {"Book: no DOI/arXiv identifier", "Unknown: unknown bibliography key"})

    def test_ambiguous_prose_locator_is_not_assigned(self) -> None:
        bib = export.Bibliography({})
        refs = bib.references("Theorem 2 of arXiv:2501.12345 and arXiv:2501.54321", set())
        self.assertEqual(len(refs), 2)
        self.assertTrue(all(ref.locator is None for ref in refs))
        versions = bib.references(
            "Theorem 2 of arXiv:2501.12345v1; Theorem 3 of arXiv:2501.12345v2", set(),
        )
        self.assertEqual({ref.version for ref in versions}, {"v1", "v2"})
        self.assertTrue(all(ref.locator is None for ref in versions))

    def test_empty_csl_type_does_not_invent_publication_metadata(self) -> None:
        bib = export.Bibliography({"Misc": entry(doi="10.1234/misc", kind="")})
        self.assertIsNone(bib.papers["Misc"].citation)
        self.assertEqual(bib.papers["Misc"].uri, "https://doi.org/10.1234/misc")


class ExportFixture(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.write("website/symcat/bibliography.json", json.dumps({
            "schema_version": 1,
            "entries": {"Paper": entry(doi="10.1234/paper"), "NoIdentifier": entry()},
        }))
        self.write("website/symcat/labels.json", '{"sample":"sample.htm#sample"}')
        self.owner = self.write("RealRooted/Sample.lean", '''module
/-! Module-only background arXiv:2501.99999, Theorem 8. -/
public section
namespace RealRooted.Sample
/-- A direct reference [@Paper, Thm. 2.4]. -/
@[simp]
theorem proven : True := by trivial
/-- arXiv:2501.11111v2, Theorem 3. -/ theorem inline : True := by trivial
/-- arXiv:2501.22222. -/
private theorem secret : True := by trivial
/-- arXiv:2501.33333. -/
section
-- A docstring cannot jump over a command.
theorem unrelated : True := by trivial
end
end RealRooted.Sample
''')
        self.challenge = self.write("RealRooted/Challenges/Sample.lean", '''module
public import RealRooted.Sample
/-!
<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "sample"
formalized = "2026-01-02"
references = ["Paper", "NoIdentifier"]
[[theorems]]
name = "RealRooted.Sample.proven"
module = "RealRooted.Sample"
label = "A checked claim"
headline = true
symcat = "sample"
-->
<!-- realrooted-catalog-content -->
# Sample
A source-recorded claim [@Paper, Thm. 2.4].
## References
[@Paper]
<!-- /realrooted-catalog-content -->
-/
''')
        self.page = parse_challenge_source("RealRooted/Challenges/Sample.lean",
                                           self.challenge.read_text())

    def write(self, name: str, content: str) -> Path:
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
        return path

    def render(self) -> tuple[dict, dict]:
        with patch.object(export, "load_catalog", return_value=(self.page,)), patch.object(
            export, "source_paths", return_value=[self.owner, self.challenge],
        ):
            return export.render_export(self.root, REVISION)

    def test_determinism_provenance_dedup_and_no_module_reference_leak(self) -> None:
        files, stats = self.render()
        self.assertEqual(self.render(), (files, stats))
        self.assertEqual(stats["annotations"], 3)
        rows = [json.loads(line) for name, content in files.items() if name.endswith(".jsonl")
                for line in content.splitlines()]
        self.assertTrue(all(row["relation"] == "relatedMatch" for row in rows))
        located = next(row for row in rows if row["subject"][0].get("location") == {"locator": "Thm. 2.4"})
        evidence = located["extensions"][export.PROVENANCE]
        self.assertEqual(len(evidence["evidence"]), 2)
        self.assertEqual(evidence["symcat"], ["https://www.symmetricfunctions.com/sample.htm#sample"])
        unlocated = next(row for row in rows if "location" not in row["subject"][0])
        self.assertNotIn("kind", unlocated)
        self.assertNotIn("status", unlocated)
        inline = next(row for row in rows if row["subject"][0].get("version") == "v2")
        self.assertEqual(inline["subject"][0]["location"], {"locator": "Theorem 3"})
        self.assertEqual(stats["module_references_not_expanded"], ["RealRooted/Sample.lean"])
        self.assertEqual(json.loads(files["_defaults.json"])["object"]["version"], REVISION)
        self.assertFalse(any("99999" in name or "22222" in name or "33333" in name for name in files))

    def test_comments_in_strings_are_not_docstrings(self) -> None:
        text = 'def s := "/-- arXiv:2501.12345 -/"\n-- /-- ignored -/\n/-- real /- nested -/ -/'
        comments = export.doc_comments(text)
        self.assertEqual(len(comments), 1)
        self.assertIn("nested", comments[0][3])

    def test_attached_docstrings_do_not_cross_module_comments_or_commands(self) -> None:
        declarations = source_declarations(self.root, self.owner, include_source=False)
        docs = export.attached_docs(self.owner.read_text(), declarations)
        self.assertEqual(set(docs), {"RealRooted.Sample.proven", "RealRooted.Sample.inline"})

    def test_check_detects_changes_missing_and_obsolete_files_without_writing(self) -> None:
        files, _ = self.render()
        output = self.root / "export"
        export.synchronize(output, files, check=False)
        self.assertEqual(export.synchronize(output, files, check=True), [])
        self.write("export/stale.JSONL", '{}\n')
        self.write("export/Paper.jsonl", 'changed\n')
        (output / "_defaults.json").unlink()
        differences = export.synchronize(output, files, check=True)
        self.assertEqual(differences, ["Paper.jsonl", "_defaults.json", "stale.JSONL"])
        self.assertEqual((output / "Paper.jsonl").read_text(), 'changed\n')
        export.synchronize(output, files, check=False)
        self.assertEqual(export.synchronize(output, files, check=True), [])
        self.assertFalse((output / "stale.JSONL").exists())

    def test_source_revision_rejects_uncommitted_inputs(self) -> None:
        clean = subprocess.CompletedProcess([], 0, stdout="")
        log = subprocess.CompletedProcess([], 0, stdout=REVISION + "\n")
        dirty = subprocess.CompletedProcess([], 1)
        with patch.object(export.subprocess, "run", side_effect=[clean, log, dirty, clean]):
            with self.assertRaisesRegex(CatalogError, "commit source changes"):
                export.source_revision(self.root)
        untracked = subprocess.CompletedProcess([], 0, stdout="RealRooted/New.lean\n")
        with patch.object(export.subprocess, "run", side_effect=[clean, log, clean, untracked]):
            with self.assertRaisesRegex(CatalogError, "commit source changes"):
                export.source_revision(self.root)

    def test_shallow_history_is_rejected_instead_of_moving_pin(self) -> None:
        shallow = subprocess.CompletedProcess([], 0, stdout="true\n")
        with patch.object(export.subprocess, "run", return_value=shallow):
            with self.assertRaisesRegex(CatalogError, "fetch-depth: 0"):
                export.source_revision(self.root)

    def test_output_must_not_overwrite_repository_inputs(self) -> None:
        with redirect_stderr(StringIO()):
            self.assertEqual(export.main([
                "--repo-root", str(self.root), "--output", str(self.root),
            ]), 1)
        self.assertTrue(self.owner.exists())

    def test_cli_check_exit_status(self) -> None:
        files, stats = self.render()
        output = self.root / "annotations"
        with redirect_stdout(StringIO()), redirect_stderr(StringIO()), patch.object(
            export, "source_revision", return_value=REVISION,
        ), patch.object(
            export, "render_export", return_value=(files, stats),
        ):
            args = ["--repo-root", str(self.root / "repo"), "--output", str(output)]
            self.assertEqual(export.main(args + ["--check"]), 1)
            self.assertFalse(output.exists())
            self.assertEqual(export.main(args), 0)
            self.assertEqual(export.main(args + ["--check"]), 0)


if __name__ == "__main__":
    unittest.main()
