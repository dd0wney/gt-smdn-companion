# GT-SMDN Companion

The machine-checked proofs and simulations behind *Protecting Critical Infrastructure* by Darragh Downey.

Use this repository to check the book's maths yourself.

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
| `models/` | The fictional networks, and their centrality rankings |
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

Steve scores 0.668 in the 33-node model here. The book's 0.89 is an illustration for a larger utility, and no network map for it exists. A centrality score belongs to one network, so the two are not comparable.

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

```sh
make proofs     # build every proof
make audit      # confirm that no proof relies on an unproven assumption
make verify     # recompute the published rankings with the proven algorithm
```

`make audit` accepts only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

## Check your own network design

Describe your systems, their priorities and their data flows in a JSON file. `scripts/priority_flow/examples/purdue_demo.json` is an example.

```sh
make certify EXPORT=path/to/your-network.json
```

A pass means that **the design you described** has no route from a lower-priority system to a higher-priority one. It cannot tell you whether the plant matches the description. A network map is sensitive, so keep yours out of public repositories.

## Found a mistake?

Please open an issue. Include the file, what you expected and what you got.

## Licence

MIT. See [LICENSE](LICENSE). The book itself is not covered by this licence.

This repository is generated from the book's own source. `SOURCE.json` records the version it came from.
