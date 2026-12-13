/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Models.BinaryTreeArm

/-!
# Normalizing the critical binary-tree survival block

The normalized scalar `(r / Q r) / r²` is eventually the reciprocal of
`r * Q r`. The binary-tree depth limit gives the constant `1 / 4`.

## Main results

* `tendsto_div_div_sq_of_mul` gives the scalar implication.
* `tendsto_binaryTree_survival_block_normalized` applies it to the depth event.
-/

@[expose] public section

open Filter Topology PercLib.Percolation.Bond

namespace PercLib.Models

/-- A positive limit of `r * Q r` gives the reciprocal limit of the normalized
quotient. Only the factor `r` is cancelled, and it is nonzero eventually. -/
theorem tendsto_div_div_sq_of_mul (Q : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun r : ℕ => (r : ℝ) * Q r) atTop (𝓝 c)) :
    Tendsto (fun r : ℕ => ((r : ℝ) / Q r) / (r : ℝ) ^ 2) atTop (𝓝 (1 / c)) := by
  rw [one_div]
  apply (h.inv₀ hc.ne').congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  symm
  calc
    ((r : ℝ) / Q r) / (r : ℝ) ^ 2 = ((r : ℝ) * 1) / ((r : ℝ) * ((r : ℝ) * Q r)) := by
      rw [div_div, mul_one]
      congr 1
      ring
    _ = 1 / ((r : ℝ) * Q r) := mul_div_mul_left _ _ hr0
    _ = ((r : ℝ) * Q r)⁻¹ := one_div _

/-- On the critical rooted binary tree, the normalized survival-block scalar
converges to one quarter. -/
theorem tendsto_binaryTree_survival_block_normalized :
    let q : Sym2 (List (Fin 2)) → unitInterval := fun e =>
      if e ∈ (SimpleGraph.fromRel fun u w : List (Fin 2) => ∃ b, w = b :: u).edgeSet then
        (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) else 0
    let Q : ℕ → ℝ := fun r => (law q {ω | ∃ w ∈ cluster ω [], w.length = r}).toReal
    Tendsto (fun r : ℕ => ((r : ℝ) / Q r) / (r : ℝ) ^ 2) atTop (𝓝 (1 / 4)) := by
  intro q Q
  refine tendsto_div_div_sq_of_mul Q (show (0 : ℝ) < 4 by norm_num) ?_
  simpa only [Q, law_reach_depth_eq_binaryArm q (fun _ _ => rfl)] using tendsto_mul_binaryArm

end PercLib.Models
