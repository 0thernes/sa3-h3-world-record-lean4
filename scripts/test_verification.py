#!/usr/bin/env python3
"""Negative controls for the verification drivers. No Lean toolchain required."""
# SPDX-License-Identifier: Apache-2.0
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from tamper_test import EXPECTED as FALSE_MESSAGE, validate_negative
from verify_oracle import check_rust_counts
from verify_six_kernels import EXPECTED, audit_axioms, check_export


def line(name, deps):
    if not deps:
        return f"'{name}' does not depend on any axioms"
    return f"'{name}' depends on axioms: [{', '.join(deps)}]"


class VerificationTests(unittest.TestCase):
    def test_wrong_lean_failure(self):
        def result(msg, code=1, stderr=""):
            row = {"severity": "error", "pos": {"line": 2}, "data": msg}
            return subprocess.CompletedProcess(["lean"], code, json.dumps(row), stderr)

        validate_negative(result(FALSE_MESSAGE))
        for r in [result("unknown module"), result("syntax error"),
                  result(FALSE_MESSAGE, code=0), result(FALSE_MESSAGE, code=2),
                  result(FALSE_MESSAGE, stderr="unrelated error"),
                  result(FALSE_MESSAGE.replace("1616", "1617"))]:
            with self.subTest(result=r), self.assertRaises(RuntimeError):
                validate_negative(r)

    def test_exact_axiom_reports(self):
        rows = [line(name, deps) for name, deps in EXPECTED.items()]
        self.assertEqual(len(rows), 16)
        self.assertEqual(audit_axioms("\n".join(rows)), EXPECTED)
        for i in range(len(rows)):
            for mutation in [rows[:i]+rows[i+1:], rows+[rows[i]],
                             rows[:i]+[rows[(i+1) % len(rows)]]+rows[i+1:]]:
                with self.subTest(row=i), self.assertRaises(RuntimeError):
                    audit_axioms("\n".join(mutation))
        for bad in ("sorryAx", "Custom.axiom", "trustCompiler", "ofReduceBool", "Classical.choice"):
            with self.subTest(axiom=bad), self.assertRaises(RuntimeError):
                audit_axioms("\n".join([line(next(iter(EXPECTED)), [bad])] + rows[1:]))

    def test_export_requires_theorems(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/"lean.export"
            def reject(contents):
                p.write_text(contents, encoding="utf-8")
                with self.assertRaises(RuntimeError):
                    check_export(p)

            reject("")
            records = [{"meta":{"lean":{"version":"4.35.0"}}}]
            for i, name in enumerate(EXPECTED, 1):
                records.append({"in":i, "str":{"pre":0, "str":name}})
            reject("\n".join(map(json.dumps,records)))
            # Merely seeing the name tokens, or all but one proof, is insufficient.
            for i in range(1,len(EXPECTED)):
                records.append({"thm":{"name":i,"type":2,"value":3}})
            reject("\n".join(map(json.dumps,records)))

    def test_rust_counts(self):
        text = ("planes = 762\nvalid_systems = 45382039\nmin_lift = 0 (tight_lifts = 1190217)\n"
                "min_4_atom = 0\nnegatives = 0\n")
        check_rust_counts(text)
        for bad in ("", text+"negatives = 0\n", text.replace("45382039","45382038"),
                    text.replace("1190217","1190218"), text.replace("negatives = 0","negatives = 1")):
            with self.subTest(output=bad), self.assertRaises(RuntimeError):
                check_rust_counts(bad)


if __name__ == "__main__":
    unittest.main(verbosity=2)
