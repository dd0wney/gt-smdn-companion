# Reproduce the book's checked results

*Protecting Critical Infrastructure* says what was checked. This page says how to run each check again. It matches the companion release `ebook-2026-12-19-r4`.

Read the limits first.

- A proof shows that the maths follows from its assumptions. It does not show that the assumptions describe your plant.
- A simulation shows how a formula behaves. Its inputs are scores that the author chose, so its output is not a measurement or a forecast.
- The networks are fictional teaching examples. No real facility is in them.

### Before you start

Run every command from the top of a fresh clone of this repository.

- **Python commands** need [uv](https://docs.astral.sh/uv/) and Python 3.10 or later. Run `make setup` once.
- **Lean commands** need [elan](https://github.com/leanprover/elan). The Lean toolchain is the one named in `lean4-proofs/lean-toolchain`, and elan installs it. Run `make proofs` once after `make setup`. The first run downloads several gigabytes and takes about 15 minutes with a cold cache.

```text
make setup
```

The continuous integration job runs these two steps for you.

Each section below gives the claim as the book words it, the files involved, the commands, and the output you should see. Counts of tests and declarations are exact for this release. Times are from one desktop machine, so treat them as rough.

A command in a block marked `sh` runs in this repository's continuous integration (the `reproduce` job), through `make reproduce`. A command that takes too long for that is in a block marked `text`, and you run it by hand.

## Chapter 1

**The claim.** The betweenness centrality (BC) figures marked **[V]** are "the scores of the six topologies", "recomputed and cross-checked by three independent implementations" against the values stored with each model. The properties of the algorithm are "machine-checked in the Lean 4 proof assistant", and every declaration is swept for non-standard axioms.

**Files.**

- `verification/models/*.json` holds the six topologies and their published scores.
- `verification/differential/test_model_bc.py` recomputes the scores with NetworkX and with the Lean routine.
- `verification/differential/reference_bc.py` and `test_bc_differential.py` hold the reference implementation and its comparison.
- `scripts/proof_search/audit.py` runs the axiom sweep.

**Toolchain.** The NetworkX check needs only Python. The full check and the sweep need elan and `make proofs`.

**Fast path: NetworkX recomputes every score.**

```sh
.venv/bin/python -m pytest verification/differential/test_model_bc.py -k networkx -q
```

Expected output:

```text
6 passed, 3 deselected
```

**Full check: NetworkX and the Lean routine.** This takes about four minutes after `make proofs`.

```sh
.venv/bin/python -m pytest verification/differential -q
```

Expected output:

```text
32 passed
```

**Axiom sweep.**

```sh
make lean-audit
```

Expected output:

```text
audited 444 decl(s); all clean -> output/proof-audit.md
```

The file `output/proof-audit.md` lists every declaration and the axioms it uses. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

**What is not here.** The book names a third implementation, in Go, that also recomputes the scores. The Go code is not part of this companion, so you cannot rerun that leg. Agreement of implementations makes a transcription error unlikely. It does not make a score true of a real network. The book's composite figures, such as Steve at 0.89, are marked **[C]** and are not computed here. The book states that a score belongs to one network, so scores from different networks do not compare directly.

## Chapter 2

**The claim.** When the reference simulator compares the conditional value at risk (CVaR) of GT-RQ under targeting of high-BC nodes with uniformly random targeting, it "reports a much smaller severity multiplier of roughly 1.26–1.39× across the five reference models". The 3 to 30 times range in the chapter is a different quantity, the ratio of attack probabilities, and the author chose it.

**Files.** `simulations/gt_rq.py` runs the comparison. `simulations/tail_risk.py` computes the VaR, CVaR and their intervals. The five models are in `models/data/*/snapshot.json`.

**Toolchain.** Python only. The run takes a few seconds. The random seed is fixed.

```sh
.venv/bin/python -m simulations.gt_rq
```

Expected output: a report for each model, then this summary.

```text
ADVERSARIAL CVaR SEVERITY MULTIPLIER SUMMARY
  steves_utility                             1.39×
  steves_utility_no_steve                    1.36×
  chemical_facility                          1.31×
  water_flat                                 1.26×
  water_vlan                                 1.36×
```

**What this shows and does not show.** The inputs to the simulator (detection, remediation, attack frequency, vulnerability and impact) are relative scores that the author chose. The multipliers describe how the formula behaves on these five fictional networks. They are not measurements of any real attack. The chapter's other figures, such as the 1 per cent and 30 per cent attack probabilities and the dollar examples, are the author's working figures or illustrations, and there is nothing to rerun for them.

## Chapter 6

**The claim.** Measured on the facility models, enforcing one-way data flow removes 50 per cent of the reachable (entry, target) pairs in the utility with Steve, 100 per cent with Steve removed, and 0 per cent in the chemical facility. The result depends on one assumption: enforcement cuts an edge only when both ends are technical assets, because "a hardware boundary control stops a packet and not a person".

**Files.**

- `scripts/priority_flow/coverage.py` counts the pairs before and after.
- `scripts/priority_flow/zones.json` declares the zones, the entry points and the critical assets. Change this file to test a different judgement.
- `verification/models/*.json` holds the models.
- `scripts/priority_flow/tests/test_coverage.py` holds the sensitivity test.

**Toolchain.** Python only. Both commands take a few seconds.

**The coverage table.**

```sh
make priority-flow-coverage
```

Expected output:

```text
model                           pairs  before  after  removed   eliminated
------------------------------------------------------------------------------
chemical_facility                  15      15     15        9     0.0%
      residual paths run through: IT_OT_Coord (15), DCS_Engineer (15), Safety_Engineer (9)
steves_utility                     18      18      9       14    50.0%
      residual paths run through: Steve (9), IT_Admin (3), Vendor_Rep (3)
steves_utility_without_steve       18      18      0       14   100.0%
```

**The sensitivity test.** The book says that switching off the exemption for people raises elimination to 100 per cent on every model. This test checks that statement.

```sh
.venv/bin/python -m pytest scripts/priority_flow/tests/test_coverage.py -k test_actor_exemption_is_what_drives_the_residue -q
```

Expected output:

```text
1 passed, 25 deselected
```

**What this shows and does not show.** The zones, entry points and critical assets are the author's judgements about fictional models. The count is of reachable pairs, not of simple paths, so a dense graph does not score better for being dense. The count shows what a data diode cannot cut when a person bridges the boundary. It does not show how many real incidents a diode would stop.

## Chapter 8

**The claim.** The security-level table is marked **[S]**. It models each security level as an adversary with the standard's four parameters, runs it against 300 generated plants with and without unidirectional flow, and reports how often a critical asset is reached and the median time to reach it.

**This table cannot be rerun from the companion yet.** The script that produces it, `scripts/sl_campaign_table.py`, and the targets `make sl-table` and `make sl-table-check` are not included in this repository. The generator of the 300 plants is not included either. A later release may add them. Until then, treat the table as the author's simulation result that you cannot check here. The plants are generated, so the table describes those plants and not any real site.

**What you can rerun.** The reachability count of Chapter 6 uses the same idea on the six named models, without the adversary parameters or the times. It tells you which crossings survive when a person is on the path.

```sh
make priority-flow-coverage
```

Expected output: the table shown in the Chapter 6 section.

## Chapter 9

The figures in this chapter are composites and illustrations: the dependency and redundancy factors, the worked examples, and the case study of independent verification. No script or proof produced them, so there is nothing to rerun.

## Chapter 11

The figures in this chapter are composites and illustrations, and the statistics that it quotes come from the cited sources. No script or proof in this repository produced them, so there is nothing to rerun.

## Chapter 12

The reproduction number examples (for example, 0.3 divided by 0.1) are arithmetic on a composite baseline. The 4-hour containment target is the author's judgement. The chapter has no verified or simulated result, so there is nothing to rerun.

## Chapter 16

The chapter's case descriptions and figures are composites and illustrations. No script or proof in this repository produced them, so there is nothing to rerun.

## Chapter 18

The chapter argues from the earlier results and from public cases. It adds no figure of its own, so there is nothing to rerun. To check the results that it relies on, use the sections for Chapters 1, 6 and 8 and for Appendix B.

## Appendix B

**The claim.** The core theorems of the appendix are "formalised and machine-checked in the Lean 4 proof assistant". The proofs show that the results follow from the stated definitions and assumptions. They do not show that those assumptions describe a real system. Some statements are not formalised, and the appendix says which. The semi-Markov deadline table comes from a simulation of 400,000 systems in each row.

**Toolchain.** Lean commands need elan and the toolchain in `lean4-proofs/lean-toolchain`, which elan installs. The first `make proofs` downloads several gigabytes and then builds for about 15 minutes. A repeat run is much faster. The simulation needs only Python.

**Build and audit.**

```sh
make proofs
make audit
make lean-audit
```

Expected output: `make proofs` ends with a line that starts `Build completed successfully`. Both audit commands end with the line below. The count of declarations changes when a release adds proofs.

```text
audited 444 decl(s); all clean -> output/proof-audit.md
```

`make audit` and `make lean-audit` do the same thing. The audit accepts only `propext`, `Classical.choice` and `Quot.sound`.

**Where each theorem is.** All files are under `lean4-proofs/GTSMDN/`. The table in `lean4-proofs/README.md` lists every theorem with its status, including the ones that are counterexamples or only restate an earlier result. Read that table for the exact statement.

| Appendix B result | File |
|---|---|
| B.6.2 GT-RQ bounds, B.6.3 entropy floor, B.7.1a edge-aware score | `GTRQ.lean` |
| B.7.1b to B.7.6b entropy results | `Entropy.lean` |
| B.7.5g and B.7.5h a patch can lower the Process Score | `PortfolioScope.lean` |
| B.7.5b and B.7.5c patching gain and optimal patching | `Patching.lean` |
| B.2.2 and B.3.2 betweenness centrality, base case only | `BetweennessCentrality.lean` |
| A source or a sink has BC 0 | `Graph/Terminal.lean` |
| B.1.2f a cut edge dominates every node, per pair | `Graph/CutEdge.lean` |
| Where the informal BC claims hold and fail | `Graph/Scope.lean` |
| Fast BC proven equal to the definition | `Graph/Brandes.lean`, `Graph/BrandesFast.lean`, `Graph/FastBC.lean` |
| Semi-Markov odds, four-state odds, mean time to failure | `SemiMarkov.lean` |
| D.2.1 Priority Flow | `PriorityFlow.lean` |
| D.2.1 on a computed graph, and the checker for your own design | `Graph/Upstream.lean`, `PriorityFlowChecker.lean` |

**The semi-Markov deadline table.** The book holds the mean dwell times fixed and changes only the shape of the Weibull distribution. The inputs are illustrative and are not fitted to incidents. The run takes a few seconds. The seed is fixed.

```sh
.venv/bin/python -m simulations.semi_markov
```

Expected output:

```text
Four-state semi-Markov model (ILLUSTRATIVE parameters, not fitted to incidents)
  exact long-run share Operational: 46.6%   exact MTTF: 812 days
  shape     oper.   MTTF  P(<=30d)  P(<=90d) P(<=365d)
    0.5     46.5%    812      3.3%     10.7%     37.6%
    1.0     46.6%    812      0.3%      3.4%     30.7%
    3.0     46.7%    812      0.0%      0.2%     29.3%
```

The columns for 90 and 365 days match the book's table. The share of time Operational differs from the book's 47 per cent by rounding and by sampling. The exact value, 46.6 per cent, comes from the formula that Lean proves.

**Check a Priority Flow design with the proven checker.** This runs the Lean checker on the example architecture in `scripts/priority_flow/examples/purdue_demo.json`. It writes a generated file under `lean4-proofs/Certify/`.

```sh
make certify EXPORT=scripts/priority_flow/examples/purdue_demo.json
```

Expected output:

```text
CERTIFIED: Certify.Cert_purdue_demo (...)
The Lean kernel verified the Priority Flow audit; no_upstream, flow_acyclic and reaches_antisymm hold for this architecture.
```

A pass means that the design you described has no route from a lower-priority system to a higher-priority one. It cannot tell you whether your plant matches the description.

**The full 114-node telecom ranking.** This command takes about two hours, so the continuous integration job does not run it. Run it by hand after `make proofs`.

```text
make verify-models-full
```

It runs the NetworkX test and then recomputes the ranking with the Lean routine for every node of the 114-node telecom model. The command succeeds when it prints no error and exits with status 0.

**What is not checked.** The step from the renewal-reward formula to an actual long-run time average is a classical theorem that the book cites and does not formalise. The game-theoretic form of GT-RQ with the optimal strategy is not formalised. Choosing the best defence in each state is not solved.
