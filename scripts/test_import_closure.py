#!/usr/bin/env python3
"""Regression tests for the lightweight Lean import-header parser."""
from __future__ import annotations

import pathlib
import tempfile
import unittest

from check_import_closure import imports_of


class ImportHeaderTests(unittest.TestCase):
    def parse(self, text: str) -> list[str]:
        scratch = pathlib.Path.cwd() / ".scratch" / "tmp"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as tmp:
            path = pathlib.Path(tmp) / "Fixture.lean"
            path.write_text(text)
            return imports_of(path)

    def test_module_name_may_follow_import_on_next_line(self) -> None:
        actual = self.parse(
            """/-
A file comment containing text outside the import header.
-/
module

public import Mathlib.MeasureTheory.Measure.Sum
public import
  PercLib.CriticalLRP.Analysis.VeryLongQualifiedModuleName

private import all Other.Module

/-! The header has ended. -/
attribute [local instance] Classical.propDecidable
public import Not.AnImport
"""
        )
        self.assertEqual(
            actual,
            [
                "Mathlib.MeasureTheory.Measure.Sum",
                "PercLib.CriticalLRP.Analysis.VeryLongQualifiedModuleName",
                "Other.Module",
            ],
        )

    def test_malformed_continuation_stays_fail_closed(self) -> None:
        self.assertEqual(self.parse("module\npublic import\n  two names\n"), [])
        self.assertEqual(self.parse("module\npublic import\n"), [])


if __name__ == "__main__":
    unittest.main()
