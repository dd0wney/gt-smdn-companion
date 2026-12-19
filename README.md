# GT-SMDN Companion

<a href="https://ot-it-cyber.com/book"><img src="docs/cover.png" width="180" align="right" alt="Cover of Protecting Critical Infrastructure by Darragh Downey"></a>

The machine-checked proofs and simulations behind *Protecting Critical Infrastructure* by Darragh Downey.

Use this repository to check the book's maths yourself. To rerun a result from the book, see [REPRODUCE.md](REPRODUCE.md).

## What this does and does not show

**The proofs show that the maths follows from its assumptions.** They do not show that the assumptions describe your plant, or that the framework predicts real attacks. That has not been tested against a structured set of incidents.

**The simulations show how the formulas behave.** Their inputs are relative scores chosen by the author. The results are not measurements, and the percentages are not forecasts for any real facility.

**The network models are fictional.** "Steve's utility" and the others are small teaching examples. No real company's network is here.

**Do not use any of this to make a live safety decision.** Follow your site's procedures and your process safety team.

## What is here

| Folder | Contents |
|---|---|
| `lean4-proofs/GTSMDN/` | The proofs, in Lean 4 |
| `lean4-proofs/Euclid/` | Supporting definitions and proofs that they build on |
| `simulations/` | Monte Carlo simulations in Python |
| `models/` | The fictional networks and their centrality rankings, exported from the reference Go implementation [graphdb](https://github.com/dd0wney/graphdb) (`examples/ot-representative-models`) |
| `verification/` | Checks that separate implementations agree on the same numbers |
| `scripts/priority_flow/` | A checker for one-way data flow in a network you describe |

## Where to find results from the book

| Book | Here |
|---|---|
| GT-RQ bounds (Appendix B, B.6.2 and B.6.3) | `lean4-proofs/GTSMDN/GTRQ.lean` |
| Edges lower the score (B.7.1a) | `lean4-proofs/GTSMDN/GTRQ.lean` |
| Entropy and patching (B.7.5 and B.7.6) | `lean4-proofs/GTSMDN/Entropy.lean`, `Patching.lean` |
| Edges and nodes (Remark B.1.2f) | `lean4-proofs/GTSMDN/Graph/CutEdge.lean`, `Graph/Scope.lean` |
| Share of time secure (Chapter 2) | `lean4-proofs/GTSMDN/SemiMarkov.lean` |
| Priority Flow (Appendix D, D.2.1) | `lean4-proofs/GTSMDN/PriorityFlow.lean` |

Steve scores 0.668 in the 33-node model here. The book's 0.89 is an illustrative composite: no single facility produced it, and no network map for it exists. A centrality score belongs to one network, so the two are not comparable.

## Run the simulations

You need Python 3.10 or later and [uv](https://docs.astral.sh/uv/).

```sh
make setup      # install the Python packages
make test       # run the Python tests
make simulate   # write charts to output/simulations/
```

The random seed is fixed, so repeat runs give the same numbers.

## Check the proofs

You need [elan](https://github.com/leanprover/elan), the Lean installer. The first run downloads several gigabytes.

Run `make proofs` first. The commands `make verify` and `make verify-models` need the proof build that `make proofs` produces.

```sh
make proofs     # build every proof
make audit      # confirm that no proof relies on an unproven assumption
make verify     # recompute the published rankings with the proven algorithm
```

`make audit` accepts only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

## Commands named in the book

The book prints the commands below. Run them from the top of this repository, after `make setup` (and `make proofs` for the Lean ones).

| In the book | What it does |
|---|---|
| `make verify-models` | Recompute the published centrality rankings, with NetworkX and with the proven Lean algorithm |
| `make verify-models-full` | The same, plus the full 114-node telecom ranking. This takes about two hours. |
| `make priority-flow-coverage` | Count reachable attack paths before and after Priority Flow (Chapter 6) |
| `make lean-audit` | The same as `make audit` |
| `pytest verification/differential/` | The differential checks behind the rankings |

Two commands in the book are not here yet. `make sl-table` and `make sl-table-check` produce the security-level campaign table in Chapter 8, and they also check the chapter's text, which is not public. The figures they produce are marked **[S]** in the book.

## Check your own network design

Describe your systems, their priorities and their data flows in a JSON file. `scripts/priority_flow/examples/purdue_demo.json` is an example.

```sh
make certify EXPORT=path/to/your-network.json
```

A pass means that **the design you described** has no route from a lower-priority system to a higher-priority one. It cannot tell you whether the plant matches the description. A network map is sensitive, so keep yours out of public repositories.

## Found a mistake?

Please open an issue. Include the file, what you expected and what you got.

This repository is generated from the book's source, so pull requests cannot be merged directly. Accepted fixes appear in the next generated release.

## Licence

MIT. See [LICENSE](LICENSE). The book itself is not covered by this licence.

This repository is generated from the book's own source. `SOURCE.json` records the version it came from. Each release is tagged with the name of the book revision it matches, which the book's copyright page gives.
