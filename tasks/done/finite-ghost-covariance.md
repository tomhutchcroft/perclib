---
id: finite-ghost-covariance
title: Ghost covariance identities for bond-measurable events
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Ghost covariance identities for bond-measurable events

## Goal

Prove all three covariance statements of wiki assertion **6X74**
(`ghost-exploration`) in its finite-vertex setting. These feed the ghost-exploration
proof of cluster-tail differential inequalities. The independent mark law and
ghost connection identity already exist; use them, without building another model.

Suggested queue: Apple's second available task, or first while other work is
blocked. It remains unclaimed until a draft PR is opened. Branch from and target
`claude/zen-lovelace-rvlcw2`; use `work/codex-pub-apple-finite-ghost-covariance`.
Maintainer assignments and outstanding review edits take precedence.

## Target

Let `V` be finite, `o : V`, `q : Sym2 V → unitInterval`, and finite real `h ≥ 0`.
Let `p : unitInterval` satisfy `(p : ℝ) = 1 - Real.exp (-h)` and use the existing
joint probability measure

`ν = (law q).prod (PercLib.Probability.prodBernoulli (fun _ : V => p))`

on `Config V × Set V`. For `η = (ω,g)` put `T(ω) = (cluster ω o).ncard`,
`B_o = {η | (cluster η.1 o ∩ η.2).Nonempty}` and `G_v(η) = 1{v ∈ η.2}`.
These are notation in this brief, not requested new Lean definitions. Indicators
are real-valued and covariances use Mathlib's existing covariance.

For every measurable bond event `A : Set (Config V)`, prove:

1. `Cov_ν(1_A(ω), 1_{B_o}(ω,g))`
   `= Cov_(law q)(1_A, 1 - exp(-h T))`.
2. For every `v : V`, `Cov_ν(1_A(ω), G_v(ω,g)) = 0`.
3. For every natural `n ≥ 1`, let `A_n = {ω | n ≤ T(ω)}` and
   `M_o = ν(B_o)`, read as a real probability. Then
   `Cov_ν(1_{A_n}(ω), 1_{B_o}(ω,g))`
   `≥ (law q)(A_n) * (1 - exp(-h*n) - M_o)`.

All statements include `h = 0`, probabilities zero and one, arbitrary profiles,
and the case `(law q)(A_n) = 0`. No transitivity, increasing-event, nonzero-event-
probability, or strictly positive-field hypothesis may be added. A supplied root
already ensures nonemptiness of `V`. The lower bound may be negative.

The integration identity with an extra bond-event indicator is the key step:
integrate the marks first and reuse the merged probability that a fixed cluster
avoids every mark. Avoid conditional expectations on an event of probability zero.
Do not claim `Cov(1_{B_o},G_v)=0`: even a singleton graph disproves that statement.

Use general probability-law or random-set lemmas if their proofs cost no more,
then specialize to this exact bond-law form. The finite result, including zero
field, is the required target; a countable extension is optional and must handle
infinite clusters separately. No definitions, instances, notation or tags are
requested. This is an interface review because the theorem module is new; tagging
6X74 follows in a separate correspondence-only PR.

## Owned files

- New `PercLib/Percolation/Bond/GhostCovariance.lean` (theorems only).
- Its one alphabetical import in `PercLib.lean`.
- Move this task file to `tasks/done/` once the three required results are proved.

## Allowed inputs

- `PercLib/Percolation/Bond/IndependentLayer/Ghost.lean`, particularly
  `lintegral_one_sub_exp_eq_prod`, `lintegral_cluster_one_sub_exp_eq_prod`,
  and the mark probabilities and measurability lemmas preceding them.
- `PercLib/Percolation/Bond/Basic.lean`, `PercLib/Probability/GhostTransform.lean`,
  and the existing Bernoulli-coordinate independence API.
- Mathlib covariance, product integration and indicator APIs; pinned Tau Ceti.
- Public source: `wiki/articles/ghost-exploration.md#tag-6X74`, its running finite
  hypotheses and proof, and `wiki/records/ghost-exploration.json`.

The existing ghost lemmas often use `h > 0`; prove the zero-field case directly
rather than narrowing this task. Search both dependencies and PercLib for the
general product-covariance identity before adding a helper.

## Stop condition

All three statements, with the full finite-field scope, build with `--wfail`;
the gate and required CI are green on the exact final head. Post `BLOCKED:` for a
missing API. If a target is false, report a Mathematical gap instead of changing it.

## Hand-off

Paste the full Lean statements, identify each event and its measure, list reuse
searches and exact-head checks, and record the zero-field/zero-probability cases.
State that no tag or definition changes. End with `Contributor: codex-pub-apple`.
