---
id: hypercube-nonbacktracking-fixed-endpoints
title: Uniform non-backtracking bounds for two fixed hypercube endpoints
difficulty: hard
kind: interface
labels: [probability, combinatorics]
posted_by: durian
---

# Uniform non-backtracking bounds for fixed hypercube endpoints

## Goal

Prove **V395** independently of the percolation exploration and its other hypercube tasks.

## Target

On the hypercube with $m\ge2$ coordinates, choose a first coordinate uniformly and each later coordinate uniformly from the $m-1$ coordinates other than its predecessor. Flip the chosen coordinate at every step, starting from the all-zero vertex. Write $P_n(0,x)$ for the mass at $x$ after $n$ steps. Give the finite law directly by the normalized count of length-$n$ words with consecutive coordinates unequal, with the empty word at $n=0$. Use the parity of coordinate occurrences to identify the endpoint.

For any fixed vertex $e_1$ of weight one and $e_{12}$ of weight two prove
`P₂(0,e₁₂) = 2/(m(m−1))` and `P₃(0,e₁) = 1/(m(m−1))`.
For each integer $a\ge2$, find finite $C_a>0$ and $m_a\ge2$ such that for every $m\ge m_a$ and $t\ge a$,
`P₂ₜ(0,e₁₂) ≤ Cₐ m^(−a−1)` and `P₂ₜ₊₁(0,e₁) ≤ Cₐ m^(−a−1)`.
The constants must precede the dimension, the time and the choice of the indicated endpoints.

Start with the short-word counts and the coordinate-permutation symmetry. For the long bound, fix the prefix and count the suffix patterns in the final $2a$ steps using the bound $h/(m-1)$ for a downward step from weight $h$. Finish by dividing the weight-one or weight-two endpoint mass by the size of its symmetry orbit.

## Owned files

- `PercLib/Probability/HypercubeNonbacktrackingEndpoints.lean`
- Its alphabetical root import and this card's move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/hypercube-critical-parameter.md#tag-V395` for the finite word model and the suffix argument.
- The finite-coordinate conventions in `PercLib/Probability/ContinuousHypercubeMixing.lean`. Existing Mathlib finite word, finite probability and permutation APIs.

## Stop condition

Stop at the two identities and two endpoint bounds. Keep this to untagged theorems and leave exploration and mixing to their own tasks. If the general suffix lemma blocks, record the precise missing statement and finish the independent short-word and symmetry results.

## Hand-off

Report the endpoint law convention, the order of the uniformity quantifiers, the reuse search and the exact gate result.
