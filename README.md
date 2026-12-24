# Romanoff's Constant (`C_45a`) — Lean 4.36.0 Formalizations

This repository contains three Lean 4.36.0 (`Mathlib v4.36.0`) formalizations related to Romanoff's constant (`C_45a` in `teorth/optimizationproblems`):

## Contents

- [`upper-bound-lean/`](upper-bound-lean/) — **Upper bound $C_{45a} < 4894/10000 = 0.4894$** (`solution : RomanoffC45aUB.romanoffUpperDensity < 4894 / 10000`), proved without external analytic hypotheses via a Newman–Zagier PNT-in-AP bound, mod-1365 symmetry reduction, 720-period base factorization, and 128-bucket concave Jensen compression. See [`upper-bound-lean/README.md`](upper-bound-lean/README.md).
- [`lower-bound-lean/`](lower-bound-lean/) — **Conditional lower bound $d \ge 10834/100000 = 0.10834$** on Romanoff's constant (`solution : RomanoffC45aLB.TargetStatement`), under three explicit published analytic hypotheses ($C_0 \le 0.66016181585$, Khalfalah–Pintz 2006 Theorem 2 $R_0 \le 1.93780$, and Elsholtz–Schlage-Puchta 2018 `CAP = 8` moment bound), avoiding the disproved Pintz (2006) Lemma $2''$ inequality $R_0 < 1.93656$. See [`lower-bound-lean/README.md`](lower-bound-lean/README.md).
- [`r0-bound-disproof-lean/`](r0-bound-disproof-lean/) — **Published companion finite-subsum certificate refuting Pintz's $R_0$ bound** (`PALOMAR-2026-12-19-000209 v1`, commit `17edc1fb552d`, `solution : RomanoffR0Disproof.TargetStatement`): proves there exists a finite set $S$ of positive odd squarefree integers with $\sum_{m \in S} f(m)/\operatorname{ord}_m(2) > 193656/100000 = 1.93656$, contradicting Pintz (2006, Lemma $2''$) when combined outside Lean with $C_0 > 0.6601618158$. L. Eriksson ([AIRR preprint ARR-2026-67SVA6J4588YQS5T](https://airr.science/papers/ARR-2026-67SVA6J4588YQS5T/)) previously refuted Pintz's bound via exact integer computation and interval arithmetic. See [`r0-bound-disproof-lean/README.md`](r0-bound-disproof-lean/README.md).
- `SHA256SUMS.txt` — SHA-256 integrity manifest for tracked files, excluding `SHA256SUMS.txt` itself.

## Building

```bash
cd upper-bound-lean   # or lower-bound-lean, or r0-bound-disproof-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
