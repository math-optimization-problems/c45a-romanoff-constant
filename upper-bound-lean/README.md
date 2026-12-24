# Upper Bound $C_{45a} < 4894/10000 = 0.4894$ on Romanoff's Constant

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving

$$\overline{d}\bigl(\{n \in \mathbb{N} : n \text{ odd},\; n = p + 2^k \text{ for prime } p \text{ and } k \ge 0\}\bigr) < \frac{4894}{10000} = 0.4894,$$

declared as `theorem solution : RomanoffC45aUB.romanoffUpperDensity < (4894 : ℝ) / 10000` in [`Challenge.lean`](Challenge.lean). It is proved in [`Solution.lean`](Solution.lean) using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in `Solution.lean` and `RomanoffUpperBound/*.lean`. `Challenge.lean` retains one `sorry` placeholder for Comparator verification.

## Mathematical Overview and Proof Architecture

Let $A = \{n \text{ odd} : n = p + 2^k \text{ for prime } p,\, k \ge 0\}$. For any odd modulus $M$ and positive period $T$ satisfying $2^T \equiv 1 \pmod M$, each residue class $a \pmod M$ satisfies both the trivial odd-density bound $\le \frac{1}{2M}$ and the finite-obstruction PNT-in-AP bound $\le \frac{\nu(a)}{T \varphi(M) \log 2}$, where $\nu(a) = |\{0 \le r < T : \gcd(a - 2^r, M) = 1\}|$.

1. **PNT in Arithmetic Progressions (`RomanoffUpperBound/PNTInAP_Newman.lean`)**: Proves `RomanoffUpperBound.primeCounting_ap_limsup_le` via a rectangular-contour Newman–Zagier Tauberian argument built directly on Mathlib's Dirichlet $L$-function continuation and non-vanishing on $\operatorname{Re}(s) = 1$.
2. **Per-Class Obstruction Framework (`RomanoffUpperBound/Obstruction.lean`)**: Proves `RomanoffUpperBound.classCount_eventually_le_trivial`, `RomanoffUpperBound.classCount_eventually_le_pnt`, `RomanoffUpperBound.classCount_eventually_le_lifted`, and `RomanoffUpperBound.romanoffUpperDensity_le_of_partition`, allowing each residue class $a_0 \pmod{1365}$ to be refined by an independent squarefree odd modulus $M$ divisible by $1365$.
3. **Mod-1365 Symmetry Reduction and 720-Period Factored Base (`RomanoffUpperBound/CRTBase.lean`, `RomanoffUpperBound/CRTCollapse.lean`)**:
   - The base primes $3, 5, 7, 13$ (product $1365$, $\operatorname{ord}_{1365}(2) = 12$) partition the $1365$ classes via `classify1365` into six orbits under multiplication by powers of $2$ (`liftedSum_shift`) and coordinatewise prime-field inversion (`liftedSum_inv`):
     - `24` classes equivalent to surviving mod-12 set $\{0\}$;
     - `180` classes equivalent to $\{0, 4\}$;
     - `160` classes equivalent to $\{0, 4, 8\}$;
     - `36` classes equivalent to $\{0, 2, 6\}$ plus `36` classes equivalent to $\{0, 4, 6\}$ (mapped to $\{0, 2, 6\}$ by reflection and shift);
     - `929` remaining classes bounded by the trivial odd-density term $\frac{1}{2 \cdot 1365}$.
   - Base prime definitions and verified primality tables (`RomanoffUpperBound/Defs.lean`, `RomanoffUpperBound/PrimesCert.lean`).
   - Three base prime groups with periods dividing $48, 36, 60$ (`g4 = [97, 673, 17, 257, 241]`, `g3 = [73, 19, 37, 109]`, `g5 = [31, 11, 41, 61, 151, 331]`) factor `survCount` at period $T_0 = 720$ across the active slices (`survCount_base720_eq`, `sum_baseGroup_eq_foldBaseProfile3`).
4. **128-Bucket Concave Jensen Compression (`RomanoffUpperBound/JensenZDP.lean`, `ZDP1.lean`, `ZDP2.lean`)**:
   - On Case-1 orbits ($4 \mid s$ for every surviving mod-12 residue $s$), `clusters1` comprises $36$ odd-prime clusters (starting with $m = 7$, primes $[127, 43, 29, 113]$, followed by $35$ odd-prime clusters $m \ge 11$ with $2^{4m} \equiv 1$ and $2^4 \not\equiv 1 \pmod q$; $110$ cluster primes, $129$ primes total including the $19$ base primes, largest prime $49{,}477$).
   - On the $\{0, 2, 6\}$ / $\{0, 4, 6\}$ orbit ($2 \mid s$ for every surviving $s$), `clusters2` comprises $16$ odd-prime clusters (starting with $m = 7$, primes $[127, 43]$, followed by $15$ odd-prime clusters $m \ge 11$ with $2^{2m} \equiv 1$ and $2^2 \not\equiv 1 \pmod q$; $25$ cluster primes, $44$ primes total including the $19$ base primes).
   - At each cluster step, `jensenStep128` compresses the exact product distribution into $128$ buckets with ceiling-rounded weights and weighted-mean coordinates. Superadditivity of $\min$ (`jensenStep128_sound`) certifies that every step upper-bounds the exact expectation for all concave payoffs $z \mapsto \min(A, B z)$.
5. **Exact Integer Evaluation and Assembly (`BaseProfC1.lean`, `BaseProfOth.lean`, `ShardC1_0.lean`, `ShardC1_1.lean`, `ShardOth_0..3.lean`, `Main.lean`)**:
   - Using Mathlib's `Real.log_two_gt_d9` ($0.6931471803 < \log 2$) and verified integer upper scalings `K1_NUM / K_DEN` and `K2_NUM / K_DEN` ($K_{\text{den}} = 10^{12}$), the 256-entry lookup tables `U1Tab` and `U2Tab` are paired against the factored base profiles across six evaluation shards.
   - The final verified integer inequality yields the exact rational upper bound $0.489398341661\ldots < 4894/10000 = 0.4894$ (margin $1.658 \times 10^{-6}$).

## Scope and Limitations

- The theorem establishes the upper asymptotic density bound `RomanoffC45aUB.romanoffUpperDensity < 4894 / 10000` (coinciding with $C_{45a}$ if the asymptotic density exists, matching the convention of `teorth/optimizationproblems` `constants/45a.md`).
- Compared to the live unstarred entry in `teorth/optimizationproblems` (`0.490180063290061`, Andrew Yoo, 2026), this formalization reduces the upper bound by $7.80063 \times 10^{-4}$. Larger-modulus entries marked `*` in `constants/45a.md` reach lower values, so this is not the smallest reported upper bound. This formalization is currently marked `unreviewed` in `formalization.yaml`.
- `comparator.json` provides the Comparator configuration (`Challenge` vs `Solution`, theorem `solution`, standard permitted axioms, `enable_nanoda: true`).

## Building

```bash
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This package is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
