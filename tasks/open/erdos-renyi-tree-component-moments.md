---
id: erdos-renyi-tree-component-moments
title: Count tree components and bound their variance in a finite Erdős–Rényi graph
difficulty: hard
kind: interface
labels: [probability, finite-random-graphs, combinatorics]
posted_by: durian
---

# Count tree components and bound their variance in a finite Erdős–Rényi graph

## Goal

Prove the component-counting and variance portion of wiki assertion **P1F1**.
Keep the enumeration of labelled trees on a fixed vertex set as a separate
input to the expectation formula. This lets the probabilistic counting proceed
independently of the Prüfer-code theorem.

## Target

Use independent bond percolation on the complete graph on `Fin N`, with constant
off-diagonal opening probability `p` and arbitrary diagonal profile. Write
`q = 1 - p` for the real closing probability. For `N ≥ 2` and `0 < p < 1`,
let `X_j` count components of size `j` whose induced open graph is a tree.
Count each component once, including isolated vertices at `j = 1`.

1. For `1 ≤ j ≤ N`, define or reuse `t_j` as the number of simple trees on
   the labelled set `Fin j`. Prove
   `a_j = E[X_j] = choose(N,j) * t_j * p^(j-1) * q^d_j`,
   where `d_j = j*(N-j) + (choose(j,2) - (j-1))` with natural exponents.
   The one-vertex tree count is one. State the expectation without assuming
   a closed form for `t_j`.
2. For `1 ≤ j,k ≤ N`, prove the ordered distinct-component expectation
   `E[X_j*X_k - 1_{j=k}*X_j]`. It is zero when `j+k > N`. Otherwise it is
   `a_j*a_k * (choose(N-j,k) / choose(N,k)) * q^(-j*k)`, where the quotient
   is real and the final factor means `1 / q^(j*k)`. The correction counts
   each closed edge between the two distinct supports once.
3. For `0 < p ≤ 1/(N+1)` and every finite `J ⊆ {1,…,N}`, prove
   `Var(∑ j ∈ J, X_j) ≤ E[∑ j ∈ J, X_j]`. Use the pair formula after
   averaging over locations, including the zero regime `j+k > N`.

The first milestone is the single-support cylinder calculation and its sum
over vertex supports. Reuse the complete-graph bond law and component support
API. Avoid a separate random-graph model or an assumed component independence
statement.

## Owned files

New `PercLib/Models/ErdosRenyi/TreeComponentMoments.lean`, its aggregate import
in `PercLib.lean`, and the verbatim card move to `tasks/done/`.

## Allowed inputs

`PercLib/Models/Tags/ErdosRenyi.lean`, `PercLib/Percolation/Bond/Basic.lean`,
`PercLib/Percolation/Bond/UniformRootVolume.lean`, pinned Mathlib and Tau Ceti,
and [P1F1 in the finite-subcritical-clusters article](../../wiki/articles/finite-subcritical-clusters.md#tag-P1F1).
Search the pins and PercLib for existing finite product-measure and tree-count
lemmas before introducing helpers.

## Stop condition

Prove the three targets and run the module build with `--wfail`. A closed-form
Cayley count and the full P1F1 tag are follow-up work. If blocked, report the
exact missing lemma and continue with the real and binomial inequalities in
the variance argument while the cylinder or enumeration API is resolved.

## Hand-off

Open a draft PR beginning with this card's ID to claim the task. In the final
PR, identify the existing bond and support definitions and the declarations
for the fixed-support count, the pair correction, and the variance result.
Include the exact-head pinned gate and axiom audit.
