# Four covering bounds and a 5870-edge induced path

Zining Li, Independent Researcher. Verification supplement, version 2.0.0.

## Replay

Use a 64-bit system with Python 3.10 or later (standard library), a C++17
compiler named `c++`, and the official Lean 4.36.0 distribution including
`leanchecker`. The file `lean-toolchain` pins this version. Put the actual
Lean binary directory, not a toolchain installer, on the clean path. From
this directory with that version installed in elan:

```sh
BIN=$(dirname "$(elan which lean)")
env -i PATH="$BIN:/usr/bin:/bin" python3 -I -B verify_all.py
```

Alternatively replace `$BIN` with the binary directory of an unpacked Lean
4.36.0 release. No downloads, GPU, Python packages, prior build or search are
needed. The verifier compiles into a temporary directory. It prints JSON lines
and exits successfully only after the last line reports `complete` and
`all_passed: true`. Allow time for the single fresh replay of Init and the
proofs. An interrupted replay does not certify the package.

## Inputs and claims

- `certificates/q4-10.txt` gives 192 explicit four-symbol words of length 10
  and radius 4. The verifier rebuilds three cosets over the field of order
  four. The two-bit symbols add by XOR, not addition modulo four.
- `q5-11.txt` contains four generator rows followed by four coset representatives.
  Their union has 2500 words of length 11 and radius 4.
- `q5-9a.txt` and `q5-9b.txt` contain two codes of length 9 and radius 4,
  with 247 words each. Different distance distributions rule out an isometry.
  With the specified 240-word subset fixed, `fixed240.tsv` certifies that
  seven more centres are necessary.
- `q5-10.txt` contains 155 words of length 10 and radius 5. The six
  representatives in `duals.json` define the orbit labels, numbered from zero.
  Each line weight applies to all five translates by `1232322101`. A case
  removes the listed orbits and fixes every other centre. The 28 certificates
  bound repairs for these particular fixed sets, not arbitrary codes.
- `snake14.txt` records 5870 coordinate flips starting at zero. Digits are
  `0` through `9`, then `a` through `d`; whitespace has no meaning. The search
  started from a length-2950 path credited to kgrey, EinsteinArena submission
  2779, and changed the two-layer lift. Only the final path is needed here.

`distance.cpp` finds nearest-centre distances by a coordinate transform.
`balls_full.cpp` enumerates changed coordinates and symbols instead. Both
scan the full space and must agree on every distance count through the
claimed radius and the number of misses. A mathematical coverage failure
returns 2, a malformed input returns 3. The test suite deletes a word from
each code, corrupts the path in two ways, increases an orbit weight and
changes the conclusion of a Lean proof. The expected failures are part of
the run. `score.cpp` computes weighted scores over the entire length-10
space; `balls.cpp` counts balls on a transversal of a translation action.

`Certificates.lean` imports only Init. It proves the weighted counting
implications, a coordinate-slice lemma, and that the listed patch reaches
the listed residual words and combines with the core under a completeness
hypothesis. The executable checks that hypothesis and the numerical score
caps. The coverage and path scans are not Lean theorems. The recursion and
heartbeat settings in the file raise elaboration limits for the explicit
lists and arithmetic. The verifier compiles with `lean -j1 --trust=0`,
checks the dependencies reported for six declarations and runs
`leanchecker --fresh -v Certificates`. No global optimality claim follows.

Code: MIT (see `LICENSE`). Documentation and original certificates:
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Attribution of
prior work is unchanged.
