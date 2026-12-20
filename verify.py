#!/usr/bin/env python3
"""Build in temporary storage and check the article from source, no pip packages."""
import argparse
import hashlib
import os
from pathlib import Path
import platform
import re
import subprocess as sp
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / 'checks'
PY = [sys.executable, "-B"]
GENG = os.getenv("GENG", "geng")
CADICAL = os.getenv("CADICAL", "cadical")
CXX = os.getenv("CXX", "c++")
START = time.monotonic()


def log(*args):
    print(f"[{time.monotonic() - START:6.1f} s]", *args, flush=True)


def check(ok, *message):
    if not ok:
        raise SystemExit("verification failed: " + " ".join(map(str, message)))


def cpp(dst, *names):
    flags = ["-O3", "-std=c++17", "-Wall", "-Wextra"]
    if platform.system() == "Darwin":
        sdk = sp.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
        flags += ["-isysroot", sdk, "-isystem", sdk + "/usr/include/c++/v1"]
    for name in names:
        sp.run([CXX, *flags, SOURCES / (name+".cpp"), "-o", dst / name], check=True)


def cmd(*args, **kw):
    return sp.check_output(args, text=True, **kw).strip()


def geng(path, *orders):
    with path.open('wb') as out:
        for n in orders:
            sp.run([GENG, "-q", str(n)], stdout=out, check=True)


def run_with_input(prog, path):
    with path.open('rb') as src:
        return cmd(prog, stdin=src)

def graphs(dst):
    cpp(dst, "strong", "strong-core", "projection-graphs", "fourteen-profile",
        "six-local", "eleven", "eleven_weights")
    log(cmd(*PY, SOURCES / "tables.py"))
    js = os.getenv("NODE","node")
    for name in ("three-cross", "order15", "projection-triples"):
        out = cmd(js, SOURCES / (name+".js"))
        log(name, out)
    log("Six colours", cmd(dst / 'six-local'))
    profile = dst / "p.g6"
    geng(profile, *range(5, 10))
    table = run_with_input(dst / 'fourteen-profile', profile)
    literal = cmd(*PY, "-c", "import fourteen; print(fourteen.table)", cwd=SOURCES)
    check(table == literal, "pair profiles")
    log("All sixteen pair profiles agree with the formula generator.")
    small = dst / 'core.g6'
    geng(small, *range(2, 9))
    output = cmd(dst / 'strong')
    log("Forests", output)
    check(output.endswith("checks 15214396"), "forests")
    output = run_with_input(dst / 'strong-core', small)
    log("Cores", output)
    check(output.endswith("checks 7652304"), "cores")
    graphs_file = dst / "input.g6"
    expected = [
      "5 34 2 2 0 0", "6 156 3 3 0 0", "7 1044 491 33 57 0",
      "8 12346 7430 95 282 0", "9 274668 180495 30566 0 39383",
      "10 12005168 7010106 0 0 7010044",
    ]
    for n, line in enumerate(expected, 5):
        geng(graphs_file, n)
        if n == 8:
            log(run_with_input(dst / 'eleven_weights', graphs_file))
        result = run_with_input(dst / 'projection-graphs', graphs_file)
        log("Projection", result)
        check(result == line, n, result)

    # Reuse the order-ten graph stream for the eleven-point theorem.
    eleven = dst / "eleven.log"
    eleven.write_text(run_with_input(dst / 'eleven', graphs_file) + "\n")
    log(cmd(*PY, SOURCES / "eleven_counts.py", eleven))
    bad = dst / 'shortened.log'
    bad.write_text("\n".join(eleven.read_text().splitlines()[:-1]) + "\n")
    check(sp.run([*PY, SOURCES / "eleven_counts.py", bad], stdout=sp.DEVNULL,
                 stderr=sp.DEVNULL).returncode > 0, "missing graph-count row")
    log("Truncated count table rejected.")


def manifest():
    rows = (SOURCES / 'fourteen.md').read_text(encoding="utf-8").splitlines()
    result = {}
    for line in rows:
        if re.fullmatch(r"\| (?:[1-6]|[HM]\d\d) \|(?: \d+ \|){4}", line):
            case, n, c, *_ = [x.strip() for x in line.strip('|').split('|')]
            check(case not in result, case, "duplicate")
            result[case] = (int(n), int(c))
    branches = "1 2 3 4 5 6 H63 H52 H42 H41 H31 H30 M40 M33 M32 M31 M25 M24 M23 M22 M21 M10"
    check(set(result) == set(branches.split()), "case list", result)
    return result

def controls(dst, replayers):
    f = dst / "test.cnf"
    r = dst / "test.lrat"
    # Two opposed units have a one-step contradiction.
    orig = "p cnf 1 2\n1 0\n-1 0\n"
    proof = "3 0 1 2 0\n"
    for name, formula, cert in [
        ("ok", orig, proof), ("sign", orig.replace("-1", "1"), proof),
        ("missing hint", orig, "3 0 1 0\n"),
        ("forward hint", orig, "3 0 1 3 0\n"),
        ("wrong id", orig, "4 0 1 2 0\n"),
        ("truncated", orig, "3 0 1 2\n"),
        ("no empty clause", orig, "3 1 -1 0 0\n"),
    ]:
        f.write_text(formula)
        r.write_text(cert)
        for prog in replayers:
            code = sp.run([prog, f, r], stdout=sp.DEVNULL).returncode
            check(code == (0 if name == "ok" else 2), name, prog, code)
    log("Both replayers accepted the unit test and rejected six mutations each.")


def sat(dst, group):
    ver = cmd(CADICAL, "--version")
    check(ver == "2.1.2", "use CaDiCaL 2.1.2", ver)
    log("CaDiCaL", ver, "group", group)
    cpp(dst, "six-rup", "fourteen-rup")
    replayers = [dst / name for name in ("six-rup", "fourteen-rup")]
    controls(dst, replayers)
    cnf, proof = dst / "obligation.cnf", dst / "proof.lrat"
    seen = 0
    for case, (n, m) in manifest().items():
        if group not in ("all", {"H":"H","M":"M"}.get(case[0],"six")):
            continue

        script = "six-lists.py" if case.isdigit() else "fourteen.py"
        sp.run([*PY, SOURCES / script, cnf, case], check=True)
        with cnf.open() as inp:
            check(inp.readline().strip() == f"p cnf {n} {m}", case, "DIMACS header")
            check(sum(1 for _ in inp) == m, case, "initial clause count")
        digest = hashlib.sha256(cnf.read_bytes()).hexdigest()
        status = sp.run([CADICAL, "--lrat", "--no-binary", cnf, proof],
                        stdout=sp.DEVNULL).returncode
        check(status == 20 and proof.is_file(), case, "solver status", status)
        left, right = [cmd(exe, cnf, proof) for exe in replayers]
        check(left == right and left.startswith(f"RUP verified, original {m},"),
              case, left, right)
        log(case, n, digest, left)
        proof.unlink()
        seen += 1
    check(seen == {"all":22, "six":6, "H":6, "M":10}[group], "incomplete run")
    log(seen, "refutations replayed twice.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part", choices=["all", "graphs", "sat", "six", "H", "M"],
                        nargs="?", default="all")
    part = parser.parse_args().part
    check(__debug__, "keep Python assertions enabled")
    with tempfile.TemporaryDirectory() as work:
        dst = Path(work)
        if part in ("all", "graphs"):
            graphs(dst)
        if part != "graphs":
            sat(dst, "all" if part in ("all", "sat") else part)
    log("PASS", part)


if __name__ == "__main__":
    main()
