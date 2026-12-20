#!/usr/bin/env python3
"""Check the current SA3 targets with Lean or with all six verification modes.

The full replay additionally needs leanchecker-paranoid, leanexport,
con-leche, con-ron and nanoda_bin. A missing tool fails the selected run.
Outputs go under .lake/build. Historical receipts are never overwritten.
"""
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PIN = "leanprover/lean4:v4.35.0"
PERMITTED = ["propext", "Classical.choice", "Quot.sound"]
NONE, P, PQ, ALL = (), ("propext",), ("propext", "Quot.sound"), tuple(PERMITTED)
EXPECTED = {
    "SA3Record.y1616_perm": PQ,
    "SA3Record.y1616_empty": P,
    "SA3Record.y1616_singleton": P,
    "SA3Record.y1616_sum_all_N": P,
    "SA3Record.no_three_ratio12_faces": PQ,
    "SA3Record.quad_all16_atoms_nonneg": ALL,
    "SA3Record.y1616_all_atoms_nonneg_all_N": ALL,
    "SA3Record.y1616_feasible_interval_6": ALL,
    "SA3Record.sa3_record_ladder_and_gap": NONE,
    "SA3Record.cross3_proportional": PQ,
    "SA3Record.two_ratio_face_unique_ray": PQ,
    "SA3Record.quadKind1Table_well_formed": NONE,
    "SA3Record.three_tier_world_record_ledger": ALL,
    "PalomarChallenge.target_all_N_atoms_and_interval6_sa3": ALL,
    "PalomarChallenge.target_two_face_rigidity": PQ,
    "PalomarChallenge.target_record_ladder_and_gap": ALL,
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def audit_axioms(text: str) -> dict:
    reports = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line.strip())
        require(m, f"Unexpected Lean report: {line}")
        name = m[1]
        deps = tuple(m[2].split(", ")) if m[2] else ()
        require(name not in reports, f"Duplicate report: {name}")
        require(name in EXPECTED and sorted(deps) == sorted(EXPECTED[name]), f"Unexpected dependencies: {line}")
        reports[name] = deps
    require(reports.keys() == EXPECTED.keys(), f"Missing declarations: {EXPECTED.keys() - reports.keys()}")
    return reports


def check_export(path: Path) -> str:
    """Check lean4export v3 name references and actual theorem records."""
    names = {0: ""}
    seen = set()
    digest = hashlib.sha256()
    with path.open("rb") as src:
        for i, line in enumerate(src):
            digest.update(line)
            row = json.loads(line)
            if i == 0:
                require(row["meta"]["lean"]["version"] == "4.35.0", "Wrong Lean version in export")
            if "in" in row:
                n = row["in"]
                require(n not in names, "Repeated name index in export")
                part = row["str"] if "str" in row else row["num"]
                prefix = names[part["pre"]]
                suffix = part["str"] if "str" in part else str(part["i"])
                names[n] = f"{prefix}.{suffix}" if prefix else suffix
            if "thm" in row:
                thm = row["thm"]
                name = names[thm["name"]]
                if name in EXPECTED:
                    require(name not in seen and "value" in thm and "type" in thm,
                            f"Duplicate or incomplete export of {name}")
                    seen.add(name)
    require(seen == EXPECTED.keys(), f"Missing theorem exports: {EXPECTED.keys() - seen}")
    return digest.hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-only", action="store_true", help="run only the Lean build and 16 dependency checks")
    args = parser.parse_args()
    mode = "lean-only" if args.lean_only else "six-modes"
    build = ROOT / ".lake" / "build"
    build.mkdir(parents=True, exist_ok=True)
    receipt = build / f"sa3-{mode}.json"
    report = {"mode": mode, "toolchain": PIN, "passed": [], "all_ok": False}

    def save():
        receipt.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    save()
    require((ROOT/"lean-toolchain").read_text().strip() == PIN, "Unexpected Lean toolchain pin")
    comp = json.loads((ROOT/"comparator.json").read_text(encoding="utf-8"))
    targets = [name for name in EXPECTED if name.startswith("PalomarChallenge.")]
    require(comp["theorem_names"] == targets and comp["permitted_axioms"] == PERMITTED,
            "Comparator targets or axiom policy changed")
    env = dict(os.environ, ELAN_TOOLCHAIN=PIN)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, env=env, text=True).strip())
    env["PATH"] = str(prefix/"bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = os.pathsep.join([str(build/"lib"/"lean"), str(prefix/"lib"/"lean")])

    def run(tool, *cmd, output=None):
        exe = shutil.which(tool, path=env["PATH"])
        require(exe, f"Required executable unavailable: {tool}")
        p = subprocess.run([exe, *cmd], cwd=ROOT, env=env, timeout=1800,
                           stdout=subprocess.PIPE if output is None else output, stderr=subprocess.PIPE)
        out = (p.stdout or b"").decode("utf-8", errors="replace")
        err = p.stderr.decode("utf-8", errors="replace")
        require(p.returncode == 0, f"{tool} exited {p.returncode}\n{out[-3000:]}\n{err[-3000:]}")
        return out

    version = run("lean", "--version").strip()
    require("version 4.35.0," in version, version)
    report["lean"] = version
    sources = [ROOT/f for f in ("lean-toolchain", "lakefile.toml", "comparator.json",
                                 "SA3Record.lean", "PalomarSolution.lean", "VerifyAxioms.lean")]
    sources += sorted((ROOT/"SA3Record").glob("*.lean"))

    def digests():
        return {f.relative_to(ROOT).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest() for f in sources}

    report["inputs"] = digests()
    run("lake", "build", "SA3Record", "PalomarSolution", "VerifyAxioms")
    report["declarations"] = audit_axioms(run("lake", "env", "lean", "VerifyAxioms.lean"))
    report["passed"].append("Lean")
    print("Lean build and 16 dependency reports passed.", flush=True)
    save()
    if not args.lean_only:
        for tool in ("leanchecker", "leanchecker-paranoid"):
            run(tool, "--fresh", "PalomarSolution")
            report["passed"].append(tool)
            print(f"{tool} passed.", flush=True)
            save()
        with tempfile.TemporaryDirectory(dir=build) as td:
            dest = Path(td)/"PalomarSolution.export"
            with dest.open("wb") as out:
                run("leanexport", "PalomarSolution", "--", *EXPECTED, output=out)
            report["export_sha256"] = check_export(dest)
            require(dest.stat().st_size > 500, "Truncated export")
            cfg = Path(td)/"nanoda.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(dest),
                "use_stdin": False,
                "permitted_axioms": PERMITTED,
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "pp_decl_names": [],
                "pp_options": {"all": False},
                "pp_to_stdout": False,
                "print_success_message": True,
            }), encoding="utf-8")
            for tool in ("con-leche", "con-ron", "nanoda_bin"):
                if tool == "nanoda_bin":
                    run(tool, str(cfg))
                else:
                    run(tool, "--verified", str(dest))
                report["passed"].append(tool)
                print(f"{tool} passed.", flush=True)
                save()
    require(report["inputs"] == digests(), "Inputs changed during replay")
    require(len(report["passed"]) == (1 if args.lean_only else 6), "Missing verification modes")
    report["all_ok"] = True
    save()
    print(f"{mode} passed. Receipt: {receipt.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
