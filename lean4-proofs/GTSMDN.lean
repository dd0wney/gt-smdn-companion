/-
  GT-SMDN: Game-Theoretic Semi-Markov Decision Network
  Formal Proofs in Lean 4

  This library provides machine-checkable proofs for the mathematical
  foundations of the GT-SMDN framework as presented in:

  "Protecting Critical Infrastructure: A Game-Theoretic Approach to
   Security Modelling and Decision Networks" by Darragh Downey (2025)

  Key Results:
  - GT-RQ metric boundedness (0 < GT-RQ < ∞)
  - Entropy properties and CVSS-based operationalisation
  - Betweenness centrality risk correspondence
  - Patching effectiveness theorems
  - Priority Flow theorem (DAG property + no-upstream security property)
-/

import GTSMDN.Basic
import GTSMDN.Entropy
import GTSMDN.GTRQ
import GTSMDN.Inhabited
import GTSMDN.Necessity
import GTSMDN.BetweennessCentrality
import GTSMDN.Patching
import GTSMDN.PortfolioScope
import GTSMDN.SemiMarkov
import GTSMDN.PriorityFlow
import GTSMDN.PriorityFlowChecker
import GTSMDN.Graph.Basic
import GTSMDN.Graph.PathCount
import GTSMDN.Graph.Walks
import GTSMDN.Graph.Recurrence
import GTSMDN.Graph.BFS
import GTSMDN.Graph.Betweenness
import GTSMDN.Graph.Split
import GTSMDN.Graph.Brandes
import GTSMDN.Graph.FastBC
import GTSMDN.Graph.Dependency
import GTSMDN.Graph.BrandesFast
import GTSMDN.Graph.CutEdge
import GTSMDN.Graph.Terminal
import GTSMDN.Graph.Upstream
import GTSMDN.Graph.Scope
import GTSMDN.Graph.Fixtures
