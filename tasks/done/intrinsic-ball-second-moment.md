---
id: intrinsic-ball-second-moment
title: Cubic bound for the second moment of an intrinsic ball
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Cubic bound for the second moment of an intrinsic ball

## Goal

Prove the mathematical content of wiki assertion **RP0G** (`critical-arm-bounds`):
`E |B(o,r)|² ≤ (E |B(o,r)|)³` for a transitive independent bond law. This is an
intrinsic-geometry prerequisite independent of the high-dimensional lace results.
The existing ball definitions, measurability, first moments and transport are
already merged; the radius-preserving three-path argument is the missing step.

Suggested next queue: Apple, after the maintainer's current assignments. This is
unclaimed until a draft PR claims it. Branch from and target
`claude/zen-lovelace-rvlcw2`; use `work/codex-pub-apple-intrinsic-ball-second-moment`.

## Target

Use `intrinsicBall` from `IntrinsicGeometry/Defs.lean`. For every countable vertex
type, independent profile invariant under a transitive family of permutations,
root `o` and natural radius `r`, prove

```lean
theorem lintegral_intrinsicBall_sq_le_cube
    {V : Type*} [Countable V] (q : Sym2 V → unitInterval)
    (hq : ∀ x y : V, ∃ σ : V ≃ V,
      σ x = y ∧ ∀ e, q (Sym2.map σ e) = q e)
    (o : V) (r : ℕ) :
    (∫⁻ ω, ((intrinsicBall ω o r).encard : ℝ≥0∞) ^ 2 ∂law q) ≤
      (∫⁻ ω, ((intrinsicBall ω o r).encard : ℝ≥0∞) ∂law q) ^ 3
```

The transitivity binder is the existing one in
`lintegral_encard_ball_eq_of_transitive`. It is not a new bundled input. The bound
must allow infinite expectations and `r = 0`, without local finiteness, a degree
bound, finite susceptibility, or a criticality assumption.

Prove a reusable statement for an arbitrary profile before the transitive corollary:
with `a_r(u,v) = law q {ω | v ∈ intrinsicBall ω u r}` (written inline),

`law q {ω | x ∈ intrinsicBall ω o r ∧ y ∈ intrinsicBall ω o r}`
`≤ ∑' z, a_r(o,z) * a_r(z,x) * a_r(z,y)`.

Choose consistent shortest paths to `x` and `y`, split at their last shared branch
point, and apply iterated finite-witness BK. Each of the three path lengths must
remain at most `r`. An unrestricted three-point cluster bound alone does not prove
this radius-sensitive statement. Coincident vertices and empty path segments must
be included. Sum with Tonelli and use the merged ball-mean transport lemma.

No new definition, instance, notation or tag is requested. Tagging RP0G is a later
correspondence-only change. The new theorem module requires interface review.

## Owned files

- New `PercLib/Percolation/Bond/IntrinsicBallMoments.lean` (theorems only).
- Its one alphabetical import in `PercLib.lean`.
- Move this task file to `tasks/done/` when both targets are proved.

Existing geometry, graph, exploration and definition files are inputs, not owned
files. Post `QUESTION:` if a separate shared-interface change is genuinely needed.

## Allowed inputs

- `PercLib/Percolation/Bond/IntrinsicGeometry/Defs.lean`.
- `PercLib/Percolation/Bond/{IntrinsicBalls,IntrinsicRenewal,Transport}.lean`.
- `PercLib/Percolation/Bond/TreeGraph/BranchPoint.lean`,
  `PercLib/Combinatorics/TreeSplitting.lean`, and `PercLib/Probability/CountableBK.lean`.
- Mathlib's graph-distance, walks/paths and infinite-sum/integral APIs; pinned Tau Ceti.
- Public source: `wiki/articles/critical-arm-bounds.md#tag-RP0G` and its proof;
  attribution is recorded in `wiki/records/critical-arm-bounds.json`.

Search for existing path decomposition and shortest-path APIs before writing graph
lemmas. Reuse `measurableSet_edist_le`, `measurable_encard_ball`,
`lintegral_encard_ball` and `lintegral_encard_ball_eq_of_transitive` where applicable.

## Stop condition

The arbitrary-profile three-path bound and full transitive second-moment inequality
compile with `--wfail`, followed by the gate and required exact-head CI. Report any
missing prerequisite immediately with `BLOCKED:`. If the radius constraint cannot
be justified or the statement is false, open a Mathematical gap issue; do not add
it as a hypothesis or replace the ball by the full cluster.

## Hand-off

Include both Lean statements in full, explain the three length bounds and the
infinite-expectation case, list reuse searches, and provide exact-head validation.
State the candidate RP0G match and that no tag/definition changes. End with
`Contributor: codex-pub-apple`.
