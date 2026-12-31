# Covering Codes and Snake-in-the-Box Records (v2.0: K5(11,4)<=2500, K4(10,4)<=192, K5(9,4)<=247, K5(10,5)<=155, Snake-14>=5870, 28 Dual Bounds)

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/covering-codes-and-snakes>  
**Release:** `v2.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Version 2.0.0 upgrade adding audited witness codes, dual lower bounds, and pure-Init Lean 4.36.0 proofs beyond v1.0.0:
- **K_5(11, 4) <= 2,500** (`r07_pi`, superseding 2,750 and Keri 3,125)
- **K_4(10, 4) <= 192** (`r07_pi`, -16 vs 208; 4-way verified over all 1,048,576 words)
- **snake-14 >= 5,870** (`r07_pi`, +4 edges vs r06)
- **K_5(9, 4) <= 247** (`r08_codex`, two inequivalent 247-word codes covering 1,953,125 words, plus `FixedPrefix.lean`)
- **K_5(10, 5) <= 155** (`r12_codex`, 125-word linear core + six 5-word orbits covering all 9,765,625 words, `Cover.lean`)
- **28 fixed-prefix dual lower bounds for K_5(10, 5)** (`r13_codex`): keeping the 125-word core, reaching <= 154 words requires modifying at least 3 of the 6 attached orbits (6/6 1-orbit, 15/15 2-orbit, and 7/20 3-orbit exclusions).

## Honest Scope & Open Boundaries

All lower bounds in r08/r13 are conditional on the stated fixed prefixes/cores; global optimality of K_5(10,5)=155 and K_5(9,4)=247 remains open.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `362` (2,066,037 bytes uncompressed; `8` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=80 err=0, json_checked=13 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
