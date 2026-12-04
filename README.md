# Two-processor session scheduling is strongly NP-complete

[中文](README.zh-CN.md) · [MathOverflow question](https://mathoverflow.net/questions/124631) · [Left to Solve answer](https://github.com/lefttosolve2/open-math-agents/issues/190902)

Each indivisible job goes to one of two identical processors in a synchronized session. Each processor load is capped by a common integer limit. The session duration is the larger of its two loads, and the objective is their sum over all sessions. The decision version is strongly NP-complete even when the threshold equals half the total processing time.

The reduction starts from [3-PARTITION](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf#page=55). It adds short jobs and distinct long jobs to the scaled input. Reaching the work lower bound forces the two loads in every session to be equal. Each long job occupies a queue by itself and forces a distinct session. Taking the opposite load modulo the scale recovers one short job and a triple from the input. A 3-partition gives the inverse schedule.

## Lean verification

- `MO124631.three_partition_reduction` proves the equivalence in both directions, allowing any finite number of sessions. It also proves that each recovered block has exactly three jobs.
- `MO124631.size_bounds` proves the construction uses exactly $5q$ jobs and bounds the capacity and threshold by polynomials in the source parameters.
- `MO124631Tests.lean` checks one feasible and one infeasible instance and prints the axiom dependencies of both theorems. The audit found only `propext`, `Classical.choice`, and `Quot.sound`.

The formalization covers the reduction and size bounds. The complexity conclusion uses Garey and Johnson's strong NP-completeness theorem for 3-PARTITION and the polynomial-time assignment certificate check described in the issue.

```sh
lake exe cache get
lake --wfail build
lake env lean MO124631Tests.lean
lake env leanchecker -v MO124631 MO124631Tests
```
