# Maintainer round

How the maintainers integrate finished work. The rules for contributors are in
[COORDINATION.md](COORDINATION.md), [AGENTS.md](../AGENTS.md) and
[CONTRIBUTING.md](../CONTRIBUTING.md); decisions in [DECISIONS.md](DECISIONS.md) (D-34,
D-35 above all); current progress in [STATUS.md](STATUS.md).

Pull requests from `work/codex-pub-*` branches are reviewed and merged by the Codex coordinator, as delegated in [CODEX-COORDINATOR.md](CODEX-COORDINATOR.md).

## 1. Integrate finished work, as one gated batch

For each finished branch or pull request:

- **Proof-only change** (theorems and lemmas only, no definition, no `@[tag]`): merge on a
  green gate.
- **Interface change** (a definition, structure, instance, notation or `@[tag]`): merge
  only after a review of the statements against their source that includes the D-35 binder
  table.
- **Failed, blocked, or statement found false**: do not merge the broken part; record it and
  either fix it or open a "Mathematical gap" issue.

Merging onto the integration branch `claude/zen-lovelace-rvlcw2` is done with
`scripts/integrate.sh BASE BRANCH...` (see its header), which merges with `--no-ff`, keeps
every `public import` line of `PercLib.lean` once on import-only conflicts, adds missing
imports (`scripts/check_import_closure.py PercLib`), and runs the gate once:

```sh
scripts/gate.sh <tip>       # prints "== gate passed on <sha>"
```

A failure means the batch does not move: the culprit branch is dropped, the branch is reset
locally (never on the remote), and the rest is re-merged and re-gated. An "INTERFACE"
notice is not a failure; it must correspond to reviewed interface changes. Kernel replay
(`scripts/kernel_replay.sh`) runs regularly on a gated commit in a separate worktree.

Push only the integration branch. Never push directly to `main`, never force-push, never
rewrite history. The integration branch reaches `main` through a pull request merged with a
merge commit on green CI. Announce interface changes in `docs/INTERFACE_CHANGES.md` before
they merge.

Progress is reported as wiki assertions `proved` and tagged statements reviewed (D-35),
never as lines.

## 2. Close the round

Update [STATUS.md](STATUS.md) (progress, collaborators, open pull requests), commit it and
push the integration branch.
