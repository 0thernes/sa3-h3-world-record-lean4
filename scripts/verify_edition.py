"""Check the edition, full tracked inventory, paper bundle and selected data links."""
from pathlib import Path
from hashlib import sha256
import re
import json
import subprocess
import tarfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(name):
    return (ROOT / name).read_text(encoding="utf8")


def check_template(citation, template):
    """Require the deposit label to identify the same source edition as CFF."""
    for key, field in (("version", "version"), ("date-released", "publication_date"),
                       ("title", "title")):
        lines = re.findall(r'^' + re.escape(key) + r': "([^"\n]+)"[ \t]*$', citation, re.M)
        require(len(lines) == 1 and lines[0] == template.get(field), f"Metadata drift in {key}")


def check_metadata():
    citation = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    template = json.loads((ROOT / ".zenodo.json").read_text(encoding="utf-8"))
    check_template(citation, template)
    for key in ("title", "version", "publication_date"):
        try:
            check_template(citation, {**template, key: None})
        except ValueError:
            continue
        raise RuntimeError(f"Accepted missing metadata for {key}")
    print("Verified title, edition and issue date with three negative controls.")


def verify():
    verify_paths(subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT))


def verify_paths(raw):
    check_metadata()
    tracked = {p.decode("utf8") for p in raw.split(b"\0") if p}
    manifest = "CHECKSUMS.sha256"
    hashes = {}
    for line in read(manifest).splitlines():
        digest,name = line.split("  ", 1)
        require(name in tracked and name not in hashes, name)
        require(sha256((ROOT/name).read_bytes()).hexdigest() == digest, name)
        hashes[name] = digest
    require(set(hashes) == tracked - {manifest}, "inventory does not cover every tracked file")
    version = read("VERSION").strip()
    package = tomllib.loads(read("lakefile.toml"))["version"]
    require(f"## {package} " in read("CHANGELOG.md") and f"**{package}**" in read("README.md"), "development version")
    require(f"releases/tag/v{version})" in read("README.md"), "release link")
    commit = re.search(r'^commit: "([a-f0-9]{40})"$', read("CITATION.cff"), re.M)
    require(commit and f"/tree/{commit.group(1)})" in read("README.md"), "release commit")
    require(f'version: "{version}"' in read("CITATION.cff").splitlines(), "citation version")
    pdf = "dist/Donahue_2026_sa3_h3_world_record_lean4.pdf"
    require(hashes["paper/main.pdf"] == hashes[pdf], "PDFs disagree")
    with tarfile.open(ROOT / "dist/arxiv_submission.tar.gz", "r:gz") as archive:
        names = {"main.tex", "main.bbl", "refs.bib"}
        require(len(archive.getmembers()) == 3 and set(archive.getnames()) == names,
                "unexpected source bundle")
        for name in names:
            require(archive.getmember(name).isfile(), name)
            require(archive.extractfile(name).read() == (ROOT/"paper"/name).read_bytes(), name)
    cert = json.loads(read("data/cert_sa3_world_record.json"))["tier3_p12"]
    weights = {max(r["faces"]): r["w"] for r in cert["q0"]}
    require(len(cert["q0"]) == len(weights) == 13, "quadruple keys")
    rows = {}
    for row in read("paper/main.tex").splitlines():
        cells = [s.strip().strip("$") for s in row.rstrip("\\").split("&")]
        if len(cells) == 6 and cells[1].isdigit():
            for start in (0, 3):
                name,t,q = cells[start:start+3]
                if name:
                    require(name not in rows, "duplicate table row")
                    rows[name] = [int(t),int(q)]
    expected = {"Generic": [cert["gen_t"],weights[3]]}
    for k,(ratio,t) in enumerate(zip(cert["ratios"],cert["tri_weights"],strict=True),4):
        expected["%d:%d" % tuple(ratio)] = [t,weights[k]]
    require(rows == expected, "paper weights differ from the certificate")
    rust = read("engine/sa3_verify_rust.rs")
    # The Rust program reads the sparse two-face table at run time.
    # Check the separate constants it uses for the other weights.
    for key,field in (("W_UNIT","D"),("W_SINGLE","a"),("W_PAIR","b")):
        require(f'const {key}: i64 = {cert[field]};' in rust, key)
    triple = re.search(r"const TRI_W: .*?= (\[.*?\]);", rust).group(1)
    require(json.loads(triple) == [0,0,0,cert["gen_t"],*cert["tri_weights"]], "Rust triple weights")
    ratios = rust.split("const RATIOS:",1)[1].split("=",1)[1].split(";",1)[0]
    require([[int(p),int(q)] for p,q in re.findall(r"\((\d+),\s*(\d+)\)",ratios)] == cert["ratios"],
            "Rust ratios")
    quad = rust.split("fn quad_kind0_w",1)[1].split("}",1)[0]
    pairs = [(int(k),int(v)) for k,v in re.findall(r"(\d+)\s*=>\s*(\d+)",quad)]
    require(len(pairs) == len(dict(pairs)) and dict(pairs) == {k:v for k,v in weights.items() if v}
            and "_ => 0" in quad, "Rust one-face weights")
    for label in ["W30_P30", "W36_P36", "ATOMS_W30_P30"]:
        record = json.loads(read("engine/exact_opt_"+label+".json"))
        require(f'[{label}](engine/exact_opt_{label}.json) | {record["n_viol"]} |'
                in read("LIMITATIONS.md"),label)
    print(f"Verified {len(hashes)} tracked digests, paper sources, 13 weight rows and solver log summaries.")


if __name__ == "__main__":
    verify()
