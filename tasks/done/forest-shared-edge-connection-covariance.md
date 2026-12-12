---
id: forest-shared-edge-connection-covariance
title: Compute the covariance of two forest connections sharing one edge
difficulty: easy
kind: proof-only
labels: [probability, good-first-task]
posted_by: durian
---

## Goal

Formalize the finite cylinder calculation for two unique paths in
[8KVE](../../wiki/articles/forest-connections.md#tag-8KVE) that share just
their first bond. The three-edge example is also recorded in PR #360.

## Target

Use a finite law of three independent Boolean coordinates with real opening
probabilities p, q and r in [0,1]. Name the coordinates e, f and g. The
connection from o to a opens e and f, and the connection from o to b opens e
and g. Prove that the two cylinder masses are pq and pr, and their joint
mass is pqr. Deduce that the joint mass minus the product of their masses is
p(1−p)qr. Include the case p=0 or p=1, in which this difference is zero.

Use the existing finite product-law API or explicit finite weighted sums
over the eight Boolean assignments. The event conditions and masses must
appear in the formal statements.

## Owned files

- New `PercLib/Probability/SharedEdgeConnectionCovariance.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

8KVE, the finite cylinder rules in PercLib and the pinned Mathlib finite-sum
and probability APIs. Reuse existing mass formulas where they apply.

## Stop condition

Stop at the untagged three-coordinate calculation. Leave the arbitrary
forest connection theorem and graph representation outside this card.

## Hand-off

Report the event representations, the shared-edge joint mass and the exact-head gate.
