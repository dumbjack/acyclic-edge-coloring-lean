module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Acyclic Edge Coloring Conjecture (`maxDegree_le_three` Variant) — Challenge

Formal statement of `AcyclicEdgeColoringConjecture.acyclic_edge_coloring_conjecture.variants.maxDegree_le_three`
from `FormalConjectures/Paper/AcyclicEdgeColoringConjecture.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/EdgeColouring.lean`.
-/

@[expose] public section

namespace SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` is a partition of the edges
of `H`: the colour classes cover `H` (`H = ⨆ i, c i`) and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- An edge colouring `c : ι → SimpleGraph V` is proper if no two adjacent edges are assigned
the same colour, i.e. there is no path of length 2 in a colour class. -/
def IsProperEdgeColouring {V ι : Type*} (c : ι → SimpleGraph V) : Prop :=
  ∀ (i : ι) (v u w : V), (c i).Adj v u → (c i).Adj v w → u = w

/-- An acyclic edge colouring is a proper edge colouring `c : ι → SimpleGraph V` with no
2-coloured cycle, i.e. the union of any two colour classes is acyclic. -/
def IsAcyclicEdgeColouring {V ι : Type*} (c : ι → SimpleGraph V) : Prop :=
  IsProperEdgeColouring c ∧ ∀ a b : ι, (c a ⊔ c b).IsAcyclic

/-- `AcyclicEdgeColourable G k` asserts that the graph `G` has an acyclic edge colouring
with at most `k` colours. -/
def AcyclicEdgeColourable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Fin k → SimpleGraph V, IsEdgeColouring G c ∧ IsAcyclicEdgeColouring c

end SimpleGraph

open SimpleGraph

namespace AcyclicEdgeColoringConjecture

/--
$G$ satisfies the acyclic edge coloring conjecture if it has an acyclic edge coloring with at most
`G.maxDegree + 2` colors.
-/
def AcyclicEdgeColoringConjectureFor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.AcyclicEdgeColourable (G.maxDegree + 2)

/--
**The acyclic edge coloring conjecture holds for graphs with maximum degree at most 3.**
-/
theorem acyclic_edge_coloring_conjecture.variants.maxDegree_le_three :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 3 →
        AcyclicEdgeColoringConjectureFor G := by
  sorry

end AcyclicEdgeColoringConjecture
