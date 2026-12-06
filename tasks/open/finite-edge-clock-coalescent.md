---
id: finite-edge-clock-coalescent
title: Finite edge-clock coalescent and its partition generator
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Finite edge-clock coalescent and its partition generator

## Goal

Prove **Z960** on arbitrary finite vertex types. This is independent of
any asymptotic random-graph result. Claim with a draft against integration.
The proof can start while the card PR is in CI.

## Target

Let `V` be finite and let the initial partition be any probability law
on `Setoid V`. Index independent rate-one clocks by the unordered
nonloop pairs. The partition `X_t` is the transitive closure of the initial
partition joined with edges whose clocks have rung by time `t≥0`.

Show that at a pair of distinct current blocks `A,B`, the merger rate is
`|A| |B|`, and that internal rings leave the partition unchanged. For every
real-valued function `F` of the partition, prove that its expected value is
smooth on positive times, with the right derivative at zero, and

```text
(d/dt) E[F(X_t)] = E[∑ unordered distinct {A,B} in X_t,
                       |A| |B| (F(merge(X_t,A,B)) − F(X_t))].
```

Preserve arbitrary initial partition laws independent of the clocks and
include the empty vertex type and the one-block case. An equivalent finite
transition-kernel construction may use an independent Bernoulli snapshot
of parameter `1 − exp(−t)` on the unordered edges. In that formulation,
establish its clock interpretation and composition law before deriving the
generator. The composition follows by taking the union of two independent
snapshots, where edge survival probabilities multiply. For the derivative,
first count the fibers from crossing edges to unordered block pairs. Do
not replace the unordered sum by an ordered sum without correcting its
factor.

## Owned files

- New `PercLib/Percolation/Bond/FiniteEdgeClockCoalescent.lean`.
- Its alphabetical import in `PercLib.lean`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Percolation/Bond/PartitionDerivative.lean` for the existing
  merger derivative and block-pair fiber method.
- `PercLib/Percolation/Bond/ClusterPartition.lean` and
  `PercLib/Percolation/Bond/MomentDerivatives.lean` for component and
  finite product-law APIs.
- `wiki/articles/multiplicative-coalescent.md#tag-Z960` and its proof.
- Search Mathlib and Tau Ceti for finite kernels, the exponential law,
  finite product derivatives and semigroups before adding helpers.

## Stop condition

The clock interpretation, merger rates and expectation identity all
compile, including the time-zero right derivative. Leave tagging to a
separate PR. If the process-level step blocks, post the precise missing
lemma and finish the crossing-edge count independently.

## Hand-off

Give the main statements, indicate how time zero and arbitrary initial
laws enter, and record reuse searches and exact-head gate results.
