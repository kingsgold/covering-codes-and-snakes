# Quaternary & Quinary Covering Codes and Length-2952 Snake in $Q_{13}$

**Author:** Zining Li (`kingsgold`, Independent Researcher)  
**Repository:** <https://github.com/kingsgold/covering-codes-and-snakes>

Independently cold-verified covering-code upper bounds, standalone Lean `v4.36.0` lower-bound proofs (`0 sorry`, `0 native_decide`, zero Mathlib), and a length-$2952$ snake in $Q_{13}$, formatted directly as `daniel-munro/leaps-in-bounds` certificates.

## Verified Records (`certificates/`)

### 1. Eight Constructive Covering-Code World Records
| Parameter | Prior Best | New UB | Delta | Construction | Certificate |
| :--- | ---: | ---: | ---: | :--- | :--- |
| $K_4(8,4)$ | `28` (Östergård 1991) | **`27`** | `-1` | $13$ $\mathbb{F}_2^2$-additive pairs $+ 1$ patch word | `certificates/covering-code-4-8-4-upper-27.yml` |
| $K_4(10,3)$ | `832` (Kéri / `leaps`) | **`768`** | `-64` | Octacode $\oplus_{\text{ADS}}$ $12$-word cyclic code | `certificates/covering-code-4-10-3-upper-768.yml` |
| $K_5(7,2)$ | `525` (Kéri / `leaps`) | **`500`** | `-25` | $4$ cosets of linear $[7,3]_5$ | `certificates/covering-code-5-7-2-upper-500.yml` |
| $K_5(9,3)$ | `1275` / `1250` | **`1125`** | `-150` / `-125` | $9$ cosets of linear $[9,3]_5$ | `certificates/covering-code-5-9-3-upper-1125.yml` |
| $K_5(9,4)$ | `255` (Kéri / `leaps`) | **`250`** | `-5` | $2$ cosets of linear $[9,3]_5$ | `certificates/covering-code-5-9-4-upper-250.yml` |
| $K_5(9,5)$ | `55` (Kéri / `leaps`) | **`50`** | `-5` | $2$ cosets of linear $[9,2]_5$ | `certificates/covering-code-5-9-5-upper-50.yml` |
| $K_5(10,4)$ | `875` (Kéri) | **`625`** | `-250` | Linear $[10,4]_5$ code | `certificates/covering-code-5-10-4-upper-625.yml` |
| $K_5(11,5)$ | `602` (`arXiv:2608.19872v3`) | **`500`** | `-102` | $4$ cosets of linear $[11,3]_5$ | `certificates/covering-code-5-11-5-upper-500.yml` |

### 2. Formal Lean `v4.36.0` Infinite-Family Lower Bounds (`lean/QuaternaryCoveringEvenOneV2.lean`)
Proves $(45 n^2 - 12 n - 4)\,|C| \ge (15 n - 4)\,4^n$ for all even $n \ge 2$ (`[propext, Classical.choice, Quot.sound]` only):
- **$K_4(8,1) \ge 2735$** (was `2731`, `+4`) — `certificates/covering-code-4-8-1-lower-2735.yml`
- **$K_4(10,1) \ge 34985$** (was `34953`, `+32`) — `certificates/covering-code-4-10-1-lower-34985.yml`
- Corollary: **$K_4(12,1) \ge 466329$** (`+295` over van Wee `466034`) and $K_4(6,1) \ge 229$.

### 3. Length-2952 Snake in $Q_{13}$
- **`snake-in-the-box-13 >= 2952`** (`+2` over `leaps-in-bounds` `2950`, `+6` over MinorTriad `2946`, ties EinsteinArena `#3503`, `2` below `#3504 = 2954`) — `certificates/snake-in-the-box-13-lower-2952.yml`

## Cold Verification

```bash
python3 -B verify_all.py
bash lean/verify_lean.sh   # Requires Lean v4.36.0
```

## Release v2.0.0

Covering codes r07_pi-r13_codex and snake-14 lower bound. Added verified extension artifacts under `v2_update/` while preserving all earlier release files unchanged.
See [`v2_update/README.md`](v2_update/README.md) for verification instructions and exact bounds.
