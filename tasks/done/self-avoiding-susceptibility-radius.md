---
id: self-avoiding-susceptibility-radius
title: The exact susceptibility radius for self-avoiding walks
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# The exact susceptibility radius for self-avoiding walks

## Goal

Complete **FZKO** from the branching random walk article. The lattice
path counts, submultiplicativity, and the root-limit and infimum formula
already exist. Add the dimension lower bound and the full susceptibility
radius, including the endpoint.

## Target

For `d : ℕ` with `1 ≤ d`, let `cₙ = pathCount d 0 n`, the number of
self-avoiding nearest-neighbour lattice paths of length `n` from the
origin. Let `μ` be the limit and infimum of `cₙ^(1/n)` from
`exists_tendsto_card_paths_rpow_eq_iInf`. Prove `d ≤ μ ≤ 2*d - 1`.
For any nonnegative finite weight `z`, set
`χ(z) = ∑' n, (cₙ : ℝ≥0∞) * (z : ℝ≥0∞)^n`.
Prove that `χ(z) < ∞` when `z < μ⁻¹` and `χ(z) = ∞` when `μ⁻¹ ≤ z`.
Use `z : ℝ≥0` or an equivalent finite nonnegative real parameter.
Include `z = 0`, `d = 1`, and equality at the radius.

For the lower bound, inject words of length `n` in the `d` positive
coordinate directions into paths. Height given by the sum of the
coordinates increases by one at each step, so vertices do not repeat.
At the radius use the infimum formula to bound every positive-index
term below by one. For the strict region use the existing nonnegative
root-test lemma.

## Owned files

- New `PercLib/Models/SelfAvoidingSusceptibilityRadius.lean`.
- Its alphabetical import in `PercLib.lean`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Models/ConnectiveConstant.lean`, especially
  `exists_tendsto_card_paths_rpow_eq_iInf`.
- `PercLib/Percolation/Bond/PathCountSusceptibility.lean`, including
  `ENNReal.tsum_coe_mul_pow_lt_top_of_tendsto_rpow_inv`.
- `wiki/articles/branching-random-walk.md#tag-FZKO` and its proof.
  Search Mathlib and Tau Ceti before adding generic count or series lemmas.

## Stop condition

The lower bound and the two regions compile with `lake build --wfail`.
Leave tagging to a separate review. If the path injection blocks, report
the exact missing statement and prove the radius from the existing
limit and infimum first.

## Hand-off

Give the full Lean statements, demonstrate how the endpoint is included,
list reuse searches, and include the exact-head gate result.
