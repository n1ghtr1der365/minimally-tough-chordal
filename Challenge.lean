module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Advertised Statement: `Arxiv.«2603.05100».no_minimally_tough_chordal_above_one.variants.le_two`

No finite non-complete chordal graph is minimally $t$-tough for any $1 < t \le 2$.

All auxiliary definitions (`SimpleGraph.IsChordal`, `Mathoverflow210811.numComponents`,
`Mathoverflow210811.IsTough`, `Mathoverflow210811.HasToughness`,
`Mathoverflow210811.IsMinimallyTough`) are reproduced verbatim from
`google-deepmind/formal-conjectures` (`origin/main @ 280e5a8`):
- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Chordal.lean`
- `FormalConjectures/Mathoverflow/210811.lean`
- `FormalConjectures/Arxiv/2603.05100/MinimallyToughChordal.lean`
-/

namespace SimpleGraph

variable {V : Type*}

/-- A graph is *chordal* if it contains no induced cycle of length `k ≥ 4`. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ (cycleGraph k).IsIndContained G

end SimpleGraph

namespace Mathoverflow210811

open SimpleGraph

variable {V : Type*}

/-- The number of connected components of the graph $G - S$ obtained from $G$ by deleting the
vertices in $S$. -/
noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

/-- A graph $G$ is $t$-tough if deleting any set $S$ of vertices that disconnects the graph
leaves at most $|S| / t$ components, that is, $t \cdot c(G - S) \leq |S|$ whenever
$c(G - S) > 1$. -/
def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

/-- The toughness of $G$ is $t$: the graph is $t$-tough, but not $t'$-tough for any $t' > t$. -/
def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

/-- A graph $G$ is minimally $t$-tough if the toughness of $G$ is $t$ and the deletion of any
edge from $G$ decreases the toughness. -/
def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

end Mathoverflow210811

namespace Arxiv.«2603.05100»

open SimpleGraph Mathoverflow210811

/-- No finite non-complete chordal graph is minimally $t$-tough for any $1 < t \le 2$. -/
theorem no_minimally_tough_chordal_above_one.variants.le_two :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsChordal →
      ∀ t : ℝ, 1 < t → t ≤ 2 → ¬ IsMinimallyTough G t := by
  sorry

end Arxiv.«2603.05100»
