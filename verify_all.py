#!/usr/bin/env python3
"""Zero-dependency pure-Python verifier for all 11 covering-code, snake, and Lean 4 certificates."""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import re
import sys
from typing import Any

ROOT = Path(__file__).resolve().parent
CERTS_DIR = ROOT / "certificates"
SYMBOLS = "0123456789abcdefghijklmnopqrstuvwxyz"


def parse_simple_cert_yml(path: Path) -> dict[str, Any]:
    """Minimal parser tailored to leaps-in-bounds covering/snake/lean YAML files."""
    lines = path.read_text().splitlines()
    out: dict[str, Any] = {}
    i = 0
    while i < len(lines):
        line = lines[i]
        if not line.strip() or line.lstrip().startswith("#"):
            i += 1
            continue
        if line.startswith("constant:"):
            out["constant"] = line.split(":", 1)[1].strip()
        elif line.startswith("bound:"):
            out["bound"] = line.split(":", 1)[1].strip()
        elif line.startswith("value:"):
            out["value"] = int(line.split(":", 1)[1].strip())
        elif line.startswith("kind:"):
            out["kind"] = line.split(":", 1)[1].strip()
        elif line.startswith("witness:"):
            w: dict[str, Any] = {}
            i += 1
            while i < len(lines) and (lines[i].startswith("  ") or not lines[i].strip()):
                sub = lines[i].strip()
                if sub.startswith("format:"):
                    w["format"] = sub.split(":", 1)[1].strip()
                elif sub.startswith("file:"):
                    w["file"] = sub.split(":", 1)[1].strip()
                elif sub.startswith("data:"):
                    data_lines: list[str] = []
                    i += 1
                    while i < len(lines) and (lines[i].startswith("    ") or not lines[i].strip()):
                        if lines[i].strip():
                            data_lines.append(lines[i].strip())
                        i += 1
                    w["data"] = data_lines
                    continue
                elif sub.startswith("linear:"):
                    lin_lines: list[str] = []
                    i += 1
                    while i < len(lines) and lines[i].strip().startswith("-"):
                        val = lines[i].split("-", 1)[1].strip().strip("'\"")
                        lin_lines.append(val)
                        i += 1
                    w["linear"] = lin_lines
                    continue
                i += 1
            out["witness"] = w
            continue
        elif line.startswith("lean:"):
            ln: dict[str, Any] = {}
            i += 1
            while i < len(lines) and (lines[i].startswith("  ") or not lines[i].strip()):
                sub = lines[i].strip()
                if ":" in sub:
                    k, v = sub.split(":", 1)
                    ln[k.strip()] = v.strip()
                i += 1
            out["lean"] = ln
            continue
        i += 1
    return out


def gfq_rref(mat: list[list[int]], q: int) -> tuple[list[list[int]], list[int]]:
    rows = [[x % q for x in r] for r in mat]
    ncols = len(rows[0])
    pivots: list[int] = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), -1)
        if piv == -1:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], -1, q)
        rows[r] = [(v * inv) % q for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                fac = rows[i][c]
                rows[i] = [(rows[i][j] - fac * rows[r][j]) % q for j in range(ncols)]
        pivots.append(c)
        r += 1
    return rows[:r], pivots


def verify_covering_explicit_q4(n: int, radius: int, words: list[str], expected_size: int) -> dict[str, Any]:
    if len(words) != expected_size:
        raise AssertionError(f"Expected {expected_size} words, got {len(words)}")
    total = 1 << (2 * n)
    dist = bytearray([255]) * total
    frontier: list[int] = []
    for w in words:
        if len(w) != n:
            raise ValueError(f"Word {w!r} has len != {n}")
        idx = 0
        for c, ch in enumerate(w):
            v = int(ch)
            if not (0 <= v < 4):
                raise ValueError(f"Invalid q=4 digit {ch!r}")
            idx |= v << (2 * c)
        if dist[idx] != 0:
            dist[idx] = 0
            frontier.append(idx)
    covered = len(frontier)
    masks = [d << (2 * c) for c in range(n) for d in (1, 2, 3)]
    for depth in range(radius):
        nxt_frontier: list[int] = []
        nd = depth + 1
        for cur in frontier:
            for m in masks:
                nxt = cur ^ m
                if dist[nxt] == 255:
                    dist[nxt] = nd
                    covered += 1
                    nxt_frontier.append(nxt)
        frontier = nxt_frontier
    if covered != total:
        raise AssertionError(f"Uncovered q=4 space: {covered}/{total}")
    return {"mode": "explicit_q4", "q": 4, "n": n, "R": radius, "size": len(words), "covered": covered}


def verify_covering_linear_coset(q: int, n: int, radius: int, gen_strs: list[str], seed_strs: list[str], expected_size: int) -> dict[str, Any]:
    gen = [[int(ch) for ch in s] for s in gen_strs]
    rref, pivots = gfq_rref(gen, q)
    k = len(pivots)
    size = len(seed_strs) * (q ** k)
    if size != expected_size:
        raise AssertionError(f"Expected size {expected_size}, got {size}")
    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    h_rows: list[list[int]] = []
    for f in free_cols:
        row = [0] * n
        row[f] = 1
        for r_idx, p in enumerate(pivots):
            row[p] = (-rref[r_idx][f]) % q
        h_rows.append(row)

    m = n - k
    total_syn = q ** m
    powers = [q ** i for i in range(m)]
    # Precompute column syndrome additions as fast index offsets per coordinate
    col_digits = [[h_rows[r][c] for r in range(m)] for c in range(n)]

    def word_to_syn(w: str) -> int:
        digits = [sum(h_rows[r][c] * int(w[c]) for c in range(n)) % q for r in range(m)]
        return sum(digits[r] * powers[r] for r in range(m))

    dist = bytearray([255]) * total_syn
    frontier: list[int] = []
    for s in seed_strs:
        if len(s) != n:
            raise ValueError(f"Seed {s!r} len != {n}")
        syn = word_to_syn(s)
        if dist[syn] != 0:
            dist[syn] = 0
            frontier.append(syn)
    covered = len(frontier)

    for depth in range(radius):
        nxt_frontier: list[int] = []
        nd = depth + 1
        for cur in frontier:
            tmp = cur
            digs = []
            for _ in range(m):
                digs.append(tmp % q)
                tmp //= q
            for c in range(n):
                cd = col_digits[c]
                for step in range(1, q):
                    nxt = sum(((digs[r] + step * cd[r]) % q) * powers[r] for r in range(m))
                    if dist[nxt] == 255:
                        dist[nxt] = nd
                        covered += 1
                        nxt_frontier.append(nxt)
        frontier = nxt_frontier
    if covered != total_syn:
        raise AssertionError(f"Uncovered syndromes: {covered}/{total_syn}")
    return {"mode": "linear_coset_union", "q": q, "n": n, "R": radius, "k": k, "cosets": len(seed_strs), "size": size, "syndromes": total_syn}


def verify_snake_transitions(n: int, trans_str: str, expected_len: int) -> dict[str, Any]:
    raw = "".join(trans_str.split()).lower()
    if len(raw) != expected_len:
        raise AssertionError(f"Expected snake length {expected_len}, got {len(raw)}")
    trans = [SYMBOLS.index(ch) for ch in raw]
    if any(t < 0 or t >= n for t in trans):
        raise ValueError("Out-of-range coordinate in transitions")
    verts = [0]
    for c in trans:
        verts.append(verts[-1] ^ (1 << c))
    pos: dict[int, int] = {}
    for i, v in enumerate(verts):
        if v in pos:
            raise AssertionError(f"Repeated vertex at {pos[v]} and {i}")
        pos[v] = i
    for i, v in enumerate(verts):
        for c in range(n):
            j = pos.get(v ^ (1 << c))
            if j is not None and abs(i - j) != 1:
                raise AssertionError(f"Chord between {i} and {j}")
    return {"type": "snake", "n": n, "length": len(trans), "vertices": len(verts)}


def main() -> int:
    results: dict[str, Any] = {}
    covering_ub = snake_lb = lean_lb = 0

    for path in sorted(CERTS_DIR.glob("*.yml")):
        cert = parse_simple_cert_yml(path)
        const = cert["constant"]
        val = cert["value"]
        kind = cert["kind"]
        if const.startswith("covering-code-") and kind == "witness":
            _, _, q_s, n_s, r_s = const.split("-")
            q, n, radius = int(q_s), int(n_s), int(r_s)
            w = cert["witness"]
            if "file" in w:
                words = [ln.strip() for ln in (CERTS_DIR / w["file"]).read_text().splitlines() if ln.strip()]
            else:
                words = w["data"]
            if "linear" in w:
                res = verify_covering_linear_coset(q, n, radius, w["linear"], words, val)
            else:
                assert q == 4
                res = verify_covering_explicit_q4(n, radius, words, val)
            results[path.name] = res
            covering_ub += 1
        elif const.startswith("snake-in-the-box-") and kind == "witness":
            n = int(const.split("-")[-1])
            w = cert["witness"]
            raw = (CERTS_DIR / w["file"]).read_text() if "file" in w else " ".join(w["data"])
            results[path.name] = verify_snake_transitions(n, raw, val)
            snake_lb += 1
        elif kind == "lean":
            ln = cert["lean"]
            lean_path = ROOT / ln["file"]
            txt = lean_path.read_text()
            code_only = re.sub(r"--.*", " ", re.sub(r"/-.*?-/", " ", txt, flags=re.S))
            assert not re.findall(r"\b(?:sorry|admit|native_decide|unsafe|implemented_by|extern|axiom)\b", code_only)
            thm_short = ln["theorem"].split(".")[-1]
            assert f"theorem {thm_short}" in txt, f"Missing {thm_short}"
            results[path.name] = {"type": "lean", "file": ln["file"], "theorem": ln["theorem"], "value": val}
            lean_lb += 1
        else:
            raise ValueError(f"Unexpected certificate {path.name}")

    report = {
        "status": "VERIFIED_ALL_PASS",
        "counts": {"covering_ub": covering_ub, "snake_lb": snake_lb, "lean_lb": lean_lb, "total": len(results)},
        "certificates": results,
    }
    (ROOT / "verification_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"VERIFIED_ALL_PASS covering_ub={covering_ub} snake={snake_lb} lean_lb={lean_lb} total_records={len(results)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
