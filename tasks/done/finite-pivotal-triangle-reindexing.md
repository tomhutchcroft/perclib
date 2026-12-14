---
id: finite-pivotal-triangle-reindexing
title: Prove constancy of the finite pivotal triangle sum by reindexing
difficulty: medium
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Supply the constancy input to the finite averaging step in [60X1](../../wiki/articles/finite-magnetization-deletion.md#tag-60X1).

## Target

Let V be a finite type, E a finite set of ordered pairs of vertices, and T a real kernel on V. For y in V put

```text
F(y) = Σ_(u,v)∈E Σ_w T(y,u) T(v,w) T(w,y).
```

Given a permutation σ of V such that (u,v) belongs to E if and only if (σu,σv) does, and T(σa,σb)=T(a,b) for all a,b, show F(σy)=F(y).

Deduce that F(y)=F(z) for all y,z if for every pair y,z some such permutation sends y to z. Keep the one-permutation statement separate from the consequence. The ordered pairs must be reindexed without interchanging endpoints.

## Owned files

- New `PercLib/Analysis/FinitePivotalTriangleReindexing.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

60X1 and Mathlib's equivalence and finite-sum reindexing APIs. The kernel invariance and existence of a label permutation are inputs. No graph probability or new definition is required. The averaging bound is a separate card.

## Stop condition

Stop at the two constancy statements. If the nested sum reindexing blocks, first show that the coordinatewise permutation restricts to a bijection of E.

## Hand-off

Report the finite-sum reindexing APIs used and the exact-head local checks.
