---
id: dfs-prescribed-fair-bit-coordinates
title: Count assignments satisfying a prescribed list of fair choices
difficulty: easy
kind: proof-only
labels: [probability, combinatorics, good-first-task]
posted_by: durian
---

## Goal

Supply the conditional counting step used in wiki assertion
[1QSK](../../wiki/articles/adaptive-three-point.md#tag-1QSK).

## Target

For a finite index type I, a subset S of its indices and a Boolean assignment
on S, show that the fraction of assignments I → Bool restricting to that
assignment is 2^(-|S|), equivalently 1 / 2^|S|. Prove the fibre cardinality
2^(|I| − |S|) by identifying the free coordinates with the complement. Include
the empty and full subsets without additional hypotheses.

## Owned files

- New `PercLib/Combinatorics/FairBitRestrictionCount.lean`
- The alphabetical root import and this card's move to `tasks/done/`.

## Allowed inputs

Mathlib finite cardinality, subtypes and restriction of functions. This task
stands on its own and does not require a DFS law or another task's module.

## Stop condition

The fibre count and normalized fraction pass the focused warnings-as-errors
build. If both already exist at matching generality, report the declaration
names instead of duplicating them.

## Hand-off

Give the declarations, the duplicate search and exact-head checks. Leave
the 1QSK tag for the full DFS theorem.
