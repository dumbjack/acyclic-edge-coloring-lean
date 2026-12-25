module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Acyclic Edge Coloring Conjecture (`maxDegree_le_three` Variant) — Solution

Elementary, self-contained proof of
`AcyclicEdgeColoringConjecture.acyclic_edge_coloring_conjecture.variants.maxDegree_le_three`:
every finite simple graph `G` with `G.maxDegree ≤ 3` admits an acyclic edge coloring
with `G.maxDegree + 2` colors.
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

section Proof

private def edgeGraph {V : Type*} (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj x y := (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun ⟨h1, h2⟩ => huv (h1.symm.trans h2))
    (fun ⟨h1, h2⟩ => huv (h2.symm.trans h1))⟩

private def delEdge {V : Type*} (H : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' =>
    h.2 (h'.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩

private lemma bot_isAcyclic {V : Type*} : (⊥ : SimpleGraph V).IsAcyclic := by
  intro _ p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons h _ => exact h

private lemma delEdge_le {V : Type*} (H : SimpleGraph V) (u v : V) :
    delEdge H u v ≤ H := fun _ _ h => h.1

private lemma delEdge_sup_edgeGraph {V : Type*} (H : SimpleGraph V) {u v : V}
    (huv : H.Adj u v) :
    delEdge H u v ⊔ edgeGraph u v huv.ne = H := by
  ext x y
  simp only [sup_adj, delEdge, edgeGraph]
  constructor
  · rintro (⟨h, _⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    · exact h
    · exact huv
    · exact huv.symm
  · intro h
    by_cases he : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · exact Or.inr he
    · exact Or.inl ⟨h, he⟩

private lemma isAcyclic_mono {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (h2 : G₂.IsAcyclic) : G₁.IsAcyclic := by
  intro v p hp
  exact h2 (p.mapLe hle) (hp.mapLe hle)

private lemma walk_transfer_of_not_edge {V : Type*} {G : SimpleGraph V}
    {u v : V} (huv : u ≠ v) :
    ∀ {x y : V} (p : (G ⊔ edgeGraph u v huv).Walk x y),
      s(u, v) ∉ p.edges → G.Reachable x y := by
  intro x y p
  induction p with
  | nil => intro _; exact Reachable.refl _
  | @cons a b c hab rest ih =>
    intro hmem
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hmem
    have habG : G.Adj a b := by
      rcases hab with h | h
      · exact h
      · exfalso
        apply hmem.1
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    exact (Adj.reachable habG).trans (ih hmem.2)

private lemma walk_split_at_edge {V : Type*} {G : SimpleGraph V}
    {u v : V} :
    ∀ {x y : V} (p : G.Walk x y),
      p.edges.Nodup → s(u, v) ∈ p.edges →
      (∃ (p₁ : G.Walk x u) (p₂ : G.Walk v y), s(u, v) ∉ p₁.edges ∧ s(u, v) ∉ p₂.edges) ∨
      (∃ (q₁ : G.Walk x v) (q₂ : G.Walk u y), s(u, v) ∉ q₁.edges ∧ s(u, v) ∉ q₂.edges) := by
  intro x y p
  induction p with
  | nil => simp
  | @cons a b c hab rest ih =>
    intro hnodup hmem
    simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup hmem
    rcases hmem with heq | hrest
    · have hcase : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        simpa [Sym2.eq_iff] using heq.symm
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Walk.nil, rest, by simp, hnodup.1⟩
      · exact Or.inr ⟨Walk.nil, rest, by simp, Sym2.eq_swap ▸ hnodup.1⟩
    · rcases ih hnodup.2 hrest with ⟨p₁, p₂, h1, h2⟩ | ⟨q₁, q₂, h1, h2⟩
      · refine Or.inl ⟨Walk.cons hab p₁, p₂, ?_, h2⟩
        simp only [Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨fun h => hnodup.1 (h ▸ hrest), h1⟩
      · refine Or.inr ⟨Walk.cons hab q₁, q₂, ?_, h2⟩
        simp only [Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨fun h => hnodup.1 (h ▸ hrest), h1⟩

private lemma isAcyclic_sup_edgeGraph {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u v : V} (huv : u ≠ v)
    (hnr : ¬ G.Reachable u v) :
    (G ⊔ edgeGraph u v huv).IsAcyclic := by
  intro x p hp
  by_cases hmem : s(u, v) ∈ p.edges
  · rcases walk_split_at_edge p hp.edges_nodup hmem with
      ⟨p₁, p₂, h1, h2⟩ | ⟨q₁, q₂, h1, h2⟩
    · have r1 : G.Reachable x u := walk_transfer_of_not_edge huv p₁ h1
      have r2 : G.Reachable v x := walk_transfer_of_not_edge huv p₂ h2
      exact hnr (r1.symm.trans r2.symm)
    · have r1 : G.Reachable x v := walk_transfer_of_not_edge huv q₁ h1
      have r2 : G.Reachable u x := walk_transfer_of_not_edge huv q₂ h2
      exact hnr (r2.trans r1)
  · have hsub : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
      intro e he
      have hne : e ≠ s(u, v) := fun h => hmem (h ▸ he)
      have he' : e ∈ (G ⊔ edgeGraph u v huv).edgeSet := Walk.edges_subset_edgeSet p he
      revert hne he'
      refine Sym2.ind (fun a b => ?_) e
      simp only [mem_edgeSet, sup_adj, edgeGraph]
      rintro hne (h | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact h
      · exact absurd rfl hne
      · exact absurd Sym2.eq_swap hne
    let pG : G.Walk x x := p.transfer G (fun e he => hsub e he)
    have hpG : pG.IsCycle := by
      rw [Walk.isCycle_def] at hp ⊢
      refine ⟨?_, ?_, ?_⟩
      · simpa [pG] using hp.1
      · simpa [pG] using hp.2.1
      · simpa [pG] using hp.2.2
    exact hG pG hpG

private def hasColor {V : Type*} {k : ℕ} (c : Fin k → SimpleGraph V) (α : Fin k) (u : V) : Prop :=
  ∃ w, (c α).Adj u w

private lemma not_reachable_of_isolated {V : Type*} {k : ℕ}
    {c : Fin k → SimpleGraph V} {α β : Fin k} {u v : V}
    (huv : u ≠ v) (hα : ¬ hasColor c α u) (hβ : ¬ hasColor c β u) :
    ¬ (c α ⊔ c β).Reachable u v := by
  intro hr
  rcases hr with ⟨p⟩
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ huw _ =>
    rcases huw with h | h
    · exact hα ⟨w, h⟩
    · exact hβ ⟨w, h⟩

private lemma not_reachable_of_deadend {V : Type*} {k : ℕ}
    {c : Fin k → SimpleGraph V} (hprop : IsProperEdgeColouring c)
    {α β : Fin k} {u v w : V}
    (huv : u ≠ v) (hwv : w ≠ v)
    (huα : ¬ hasColor c α u) (huw : (c β).Adj u w) (hwα : ¬ hasColor c α w) :
    ¬ (c α ⊔ c β).Reachable u v := by
  intro hr
  rcases hr.exists_isPath with ⟨p, hp⟩
  cases p with
  | nil => exact huv rfl
  | @cons _ y _ huy q =>
    have hy : y = w := by
      rcases huy with h | h
      · exact absurd ⟨y, h⟩ huα
      · exact hprop β u y w h huw
    subst y
    have hu_not_q : u ∉ q.support := by
      have hnod := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnod
      exact hnod.1
    cases q with
    | nil => exact hwv rfl
    | @cons _ z _ hwz r =>
      have hz : z = u := by
        rcases hwz with h | h
        · exact absurd ⟨z, h⟩ hwα
        · exact hprop β w z u h huw.symm
      subst z
      apply hu_not_q
      simp

private def addColor {V : Type*} {k : ℕ} (c : Fin k → SimpleGraph V)
    (α : Fin k) (u v : V) (huv : u ≠ v) : Fin k → SimpleGraph V :=
  Function.update c α (c α ⊔ edgeGraph u v huv)

private lemma addColor_isEdgeColouring {V : Type*} {k : ℕ}
    {H : SimpleGraph V} {c : Fin k → SimpleGraph V}
    (hc : IsEdgeColouring H c) {α : Fin k} {u v : V}
    (huv : u ≠ v) (hnadj : ¬ H.Adj u v) :
    IsEdgeColouring (H ⊔ edgeGraph u v huv) (addColor c α u v huv) := by
  constructor
  · ext x y
    simp only [sup_adj, iSup_adj, addColor]
    rw [hc.1]
    simp only [iSup_adj]
    constructor
    · rintro (⟨i, hi⟩ | he)
      · refine ⟨i, ?_⟩
        by_cases hia : i = α
        · subst hia; simp [hi]
        · simp [hia, hi]
      · exact ⟨α, by simp [he]⟩
    · rintro ⟨i, hi⟩
      by_cases hia : i = α
      · subst i
        simp only [Function.update_self, sup_adj] at hi
        rcases hi with h | h
        · exact Or.inl ⟨α, h⟩
        · exact Or.inr h
      · simp only [Function.update_of_ne hia] at hi
        exact Or.inl ⟨i, hi⟩
  · intro i j hij
    rw [disjoint_iff]
    ext x y
    simp only [inf_adj, bot_adj, addColor]
    have hnot_c : ∀ l, ¬ (c l).Adj u v := by
      intro l hl
      apply hnadj
      rw [hc.1]
      exact iSup_adj.mpr ⟨l, hl⟩
    have hnot_e : ∀ l, ¬ ((c l).Adj x y ∧ (edgeGraph u v huv).Adj x y) := by
      intro l ⟨hl, he⟩
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_c l hl
      · exact hnot_c l hl.symm
    have hdisj : ¬ ((c i).Adj x y ∧ (c j).Adj x y) := by
      have hd := hc.2 i j hij
      rw [disjoint_iff] at hd
      have := congrArg (fun G : SimpleGraph V => G.Adj x y) hd
      simpa [inf_adj, bot_adj] using this
    by_cases hia : i = α
    · subst i
      have hja : j ≠ α := hij.symm
      simp only [Function.update_self, Function.update_of_ne hja, sup_adj, iff_false]
      rintro ⟨h1 | h1, h2⟩
      · exact hdisj ⟨h1, h2⟩
      · exact hnot_e j ⟨h2, h1⟩
    · by_cases hja : j = α
      · subst j
        simp only [Function.update_self, Function.update_of_ne hia, sup_adj, iff_false]
        rintro ⟨h1, h2 | h2⟩
        · exact hdisj ⟨h1, h2⟩
        · exact hnot_e i ⟨h1, h2⟩
      · simp only [Function.update_of_ne hia, Function.update_of_ne hja, iff_false]
        exact hdisj

private lemma addColor_isProper {V : Type*} {k : ℕ}
    {c : Fin k → SimpleGraph V} (hprop : IsProperEdgeColouring c)
    {α : Fin k} {u v : V} (huv : u ≠ v)
    (huα : ¬ hasColor c α u) (hvα : ¬ hasColor c α v) :
    IsProperEdgeColouring (addColor c α u v huv) := by
  intro i x y z hxy hxz
  by_cases hia : i = α
  · subst i
    simp only [addColor, Function.update_self, sup_adj] at hxy hxz
    rcases hxy with hxy | hxy <;> rcases hxz with hxz | hxz
    · exact hprop α x y z hxy hxz
    · rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨y, hxy⟩ huα
      · exact absurd ⟨y, hxy⟩ hvα
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨z, hxz⟩ huα
      · exact absurd ⟨z, hxz⟩ hvα
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2.symm
      · exact absurd h1 huv
      · exact absurd h1.symm huv
      · exact h2.symm
  · simp only [addColor, Function.update_of_ne hia] at hxy hxz
    exact hprop i x y z hxy hxz

private lemma addColor_isAcyclic {V : Type*} {k : ℕ}
    {c : Fin k → SimpleGraph V} (hacyc : IsAcyclicEdgeColouring c)
    {α : Fin k} {u v : V} (huv : u ≠ v)
    (huα : ¬ hasColor c α u) (hvα : ¬ hasColor c α v)
    (hnr : ∀ β : Fin k, β ≠ α → ¬ (c α ⊔ c β).Reachable u v) :
    IsAcyclicEdgeColouring (addColor c α u v huv) := by
  refine ⟨addColor_isProper hacyc.1 huv huα hvα, fun a b => ?_⟩
  by_cases ha : a = α
  · subst a
    by_cases hb : b = α
    · subst b
      simp only [addColor, Function.update_self, sup_idem]
      exact isAcyclic_sup_edgeGraph (by simpa using hacyc.2 α α) huv
        (by
          intro hr
          rcases hr with ⟨p⟩
          cases p with
          | nil => exact huv rfl
          | @cons _ w _ huw _ => exact huα ⟨w, huw⟩)
    · have hsup : addColor c α u v huv α ⊔ addColor c α u v huv b =
          (c α ⊔ c b) ⊔ edgeGraph u v huv := by
        simp only [addColor, Function.update_self, Function.update_of_ne hb]
        ac_rfl
      rw [hsup]
      exact isAcyclic_sup_edgeGraph (hacyc.2 α b) huv (hnr b hb)
  · by_cases hb : b = α
    · subst b
      have hsup : addColor c α u v huv a ⊔ addColor c α u v huv α =
          (c α ⊔ c a) ⊔ edgeGraph u v huv := by
        simp only [addColor, Function.update_self, Function.update_of_ne ha]
        ac_rfl
      rw [hsup]
      exact isAcyclic_sup_edgeGraph (hacyc.2 α a) huv (hnr a ha)
    · simp only [addColor, Function.update_of_ne ha, Function.update_of_ne hb]
      exact hacyc.2 a b

private def delColor {V : Type*} {k : ℕ} (c : Fin k → SimpleGraph V) (u v : V) :
    Fin k → SimpleGraph V :=
  fun i => delEdge (c i) u v

private lemma delColor_isEdgeColouring {V : Type*} {k : ℕ}
    {H : SimpleGraph V} {c : Fin k → SimpleGraph V}
    (hc : IsEdgeColouring H c) (u v : V) :
    IsEdgeColouring (delEdge H u v) (delColor c u v) := by
  constructor
  · ext x y
    simp only [delEdge, iSup_adj, delColor]
    rw [hc.1]
    simp only [iSup_adj]
    constructor
    · rintro ⟨⟨i, hi⟩, hne⟩; exact ⟨i, hi, hne⟩
    · rintro ⟨i, hi, hne⟩; exact ⟨⟨i, hi⟩, hne⟩
  · intro i j hij
    exact Disjoint.mono (delEdge_le (c i) u v) (delEdge_le (c j) u v) (hc.2 i j hij)

private lemma delColor_isAcyclic {V : Type*} {k : ℕ}
    {c : Fin k → SimpleGraph V} (hacyc : IsAcyclicEdgeColouring c) (u v : V) :
    IsAcyclicEdgeColouring (delColor c u v) := by
  refine ⟨fun i x y z hxy hxz => hacyc.1 i x y z hxy.1 hxz.1, fun a b => ?_⟩
  exact isAcyclic_mono (sup_le_sup (delEdge_le (c a) u v) (delEdge_le (c b) u v)) (hacyc.2 a b)

private noncomputable def incColors {V : Type*} [Fintype V] {k : ℕ}
    (c : Fin k → SimpleGraph V) (u : V) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun α => hasColor c α u)

private lemma mem_incColors {V : Type*} [Fintype V] {k : ℕ}
    (c : Fin k → SimpleGraph V) (u : V) (α : Fin k) :
    α ∈ incColors c u ↔ hasColor c α u := by
  classical
  simp [incColors]

private lemma card_incColors_le_degree {V : Type*} [Fintype V] {k : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {c : Fin k → SimpleGraph V} (hc : IsEdgeColouring H c) (u : V) :
    (incColors c u).card ≤ H.degree u := by
  classical
  have hmap : ∀ α ∈ incColors c u, ∃ w ∈ H.neighborFinset u, (c α).Adj u w := by
    intro α hα
    rcases (mem_incColors c u α).mp hα with ⟨w, hw⟩
    refine ⟨w, ?_, hw⟩
    rw [SimpleGraph.mem_neighborFinset, hc.1]
    exact iSup_adj.mpr ⟨α, hw⟩
  choose f hf_mem hf_adj using hmap
  have hinj : ∀ α₁ (h₁ : α₁ ∈ incColors c u) α₂ (h₂ : α₂ ∈ incColors c u),
      f α₁ h₁ = f α₂ h₂ → α₁ = α₂ := by
    intro α₁ h₁ α₂ h₂ heq
    by_contra hne
    have hd := hc.2 α₁ α₂ hne
    rw [disjoint_iff] at hd
    have h1 := hf_adj α₁ h₁
    have h2 := hf_adj α₂ h₂
    rw [heq] at h1
    have := congrArg (fun G : SimpleGraph V => G.Adj u (f α₂ h₂)) hd
    simp [inf_adj, bot_adj, h1, h2] at this
  exact Finset.card_le_card_of_injOn
    (fun α => if h : α ∈ incColors c u then f α h else u)
    (fun α hα => by
      have hα' : α ∈ incColors c u := Finset.mem_coe.mp hα
      simpa [hα'] using hf_mem α hα')
    (fun α₁ h₁ α₂ h₂ heq => by
      have h₁' : α₁ ∈ incColors c u := Finset.mem_coe.mp h₁
      have h₂' : α₂ ∈ incColors c u := Finset.mem_coe.mp h₂
      simp only [h₁', h₂', dite_true] at heq
      exact hinj α₁ h₁' α₂ h₂' heq)

private lemma degree_delEdge_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v)
    [DecidableRel (delEdge G u v).Adj] :
    (delEdge G u v).degree u + 1 ≤ G.degree u := by
  classical
  have hsub : (delEdge G u v).neighborFinset u ⊆ (G.neighborFinset u).erase v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => hw.2 (Or.inl ⟨rfl, h⟩), hw.1⟩
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hv] at hcard
  have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv⟩
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hcard hpos
  omega

private lemma degree_delEdge_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V)
    [DecidableRel (delEdge G u v).Adj] :
    (delEdge G u v).degree x ≤ G.degree x := by
  have hsub : (delEdge G u v).neighborFinset x ⊆ G.neighborFinset x := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw.1
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hsub

/-- Recoloring an edge `a b` from `β` to `γ` when `a` and `b` share only color `β`
preserves being an acyclic edge coloring of `H` and updates incident colors cleanly. -/
private lemma recolor_disjoint_edge {V : Type*} [Fintype V] {k : ℕ}
    {H : SimpleGraph V} {c : Fin k → SimpleGraph V}
    (hc : IsEdgeColouring H c) (hacyc : IsAcyclicEdgeColouring c)
    {a b : V} {β γ : Fin k}
    (hab : (c β).Adj a b)
    (hγa : γ ∉ incColors c a) (hγb : γ ∉ incColors c b)
    (hinter : incColors c a ∩ incColors c b = {β}) :
    ∃ c₁ : Fin k → SimpleGraph V,
      IsEdgeColouring H c₁ ∧ IsAcyclicEdgeColouring c₁ ∧
      (c₁ γ).Adj a b ∧
      (∀ x y δ, ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → ((c₁ δ).Adj x y ↔ (c δ).Adj x y)) ∧
      (∀ x, x ≠ a → x ≠ b → incColors c₁ x = incColors c x) ∧
      incColors c₁ a = insert γ ((incColors c a).erase β) ∧
      incColors c₁ b = insert γ ((incColors c b).erase β) := by
  classical
  have hab_ne : a ≠ b := hab.ne
  have hHab : H.Adj a b := by rw [hc.1]; exact iSup_adj.mpr ⟨β, hab⟩
  let H₀ := delEdge H a b
  let c₀ := delColor c a b
  have hc₀ : IsEdgeColouring H₀ c₀ := delColor_isEdgeColouring hc a b
  have hacyc₀ : IsAcyclicEdgeColouring c₀ := delColor_isAcyclic hacyc a b
  have haγ₀ : ¬ hasColor c₀ γ a := fun ⟨y, hy⟩ => hγa ((mem_incColors c a γ).mpr ⟨y, hy.1⟩)
  have hbγ₀ : ¬ hasColor c₀ γ b := fun ⟨y, hy⟩ => hγb ((mem_incColors c b γ).mpr ⟨y, hy.1⟩)
  have haβ₀ : ¬ hasColor c₀ β a := by
    rintro ⟨y, hy1, hy2⟩
    exact hy2 (Or.inl ⟨rfl, hacyc.1 β a y b hy1 hab⟩)
  have hbβ₀ : ¬ hasColor c₀ β b := by
    rintro ⟨y, hy1, hy2⟩
    exact hy2 (Or.inr ⟨rfl, hacyc.1 β b y a hy1 hab.symm⟩)
  have hdisj₀ : Disjoint (incColors c₀ a) (incColors c₀ b) := by
    rw [Finset.disjoint_left]
    intro δ hδa hδb
    rcases (mem_incColors c₀ a δ).mp hδa with ⟨y, hy⟩
    rcases (mem_incColors c₀ b δ).mp hδb with ⟨z, hz⟩
    have hmem : δ ∈ incColors c a ∩ incColors c b :=
      Finset.mem_inter.mpr ⟨(mem_incColors c a δ).mpr ⟨y, hy.1⟩, (mem_incColors c b δ).mpr ⟨z, hz.1⟩⟩
    rw [hinter, Finset.mem_singleton] at hmem
    subst hmem
    exact haβ₀ ⟨y, hy⟩
  let c₁ := addColor c₀ γ a b hab_ne
  have hc₁ : IsEdgeColouring H c₁ := by
    rw [← delEdge_sup_edgeGraph H hHab]
    exact addColor_isEdgeColouring hc₀ hab_ne (fun h => h.2 (Or.inl ⟨rfl, rfl⟩))
  have hacyc₁ : IsAcyclicEdgeColouring c₁ :=
    addColor_isAcyclic hacyc₀ hab_ne haγ₀ hbγ₀ fun δ _ => by
      by_cases haδ : hasColor c₀ δ a
      · have hbδ : ¬ hasColor c₀ δ b := fun h =>
          Finset.disjoint_left.mp hdisj₀ ((mem_incColors c₀ a δ).mpr haδ) ((mem_incColors c₀ b δ).mpr h)
        exact fun hr => not_reachable_of_isolated hab_ne.symm hbγ₀ hbδ hr.symm
      · exact not_reachable_of_isolated hab_ne haγ₀ haδ
  have hadj_other : ∀ x y δ, ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      ((c₁ δ).Adj x y ↔ (c δ).Adj x y) := by
    intro x y δ hne
    simp only [c₁, addColor, c₀, delColor, delEdge]
    by_cases hδγ : δ = γ
    · subst hδγ
      simp only [Function.update_self, sup_adj, edgeGraph, hne, or_false, not_false_eq_true, and_true]
    · simp only [Function.update_of_ne hδγ]
      simp only [delColor, delEdge, hne, not_false_eq_true, and_true]
  refine ⟨c₁, hc₁, hacyc₁, ?_, hadj_other, ?_, ?_, ?_⟩
  · simp [c₁, addColor, edgeGraph]
  · intro x hxa hxb
    ext δ
    simp only [mem_incColors, hasColor]
    constructor <;> rintro ⟨y, hy⟩
    · refine ⟨y, (hadj_other x y δ ?_).mp hy⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hxa rfl
      · exact hxb rfl
    · refine ⟨y, (hadj_other x y δ ?_).mpr hy⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hxa rfl
      · exact hxb rfl
  · ext δ
    simp only [mem_incColors, Finset.mem_insert, Finset.mem_erase, hasColor, c₁, addColor]
    by_cases hδγ : δ = γ
    · subst hδγ
      simp only [Function.update_self, sup_adj, edgeGraph, true_or, iff_true]
      exact ⟨b, Or.inr (Or.inl ⟨trivial, rfl⟩)⟩
    · simp only [Function.update_of_ne hδγ, hδγ, false_or]
      by_cases hδβ : δ = β
      · subst hδβ
        simp only [ne_eq, not_true_eq_false, false_and, iff_false]
        exact haβ₀
      · simp only [ne_eq, hδβ, not_false_eq_true, true_and]
        constructor
        · rintro ⟨y, hy⟩; exact ⟨y, hy.1⟩
        · rintro ⟨y, hy⟩
          refine ⟨y, hy, ?_⟩
          rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
          · have hd := hc.2 δ β hδβ
            rw [disjoint_iff] at hd
            have := congrArg (fun G : SimpleGraph V => G.Adj a y) hd
            simp [inf_adj, bot_adj, hy, hab] at this
          · exact hab_ne h1
  · ext δ
    simp only [mem_incColors, Finset.mem_insert, Finset.mem_erase, hasColor, c₁, addColor]
    by_cases hδγ : δ = γ
    · subst hδγ
      simp only [Function.update_self, sup_adj, edgeGraph, true_or, iff_true]
      exact ⟨a, Or.inr (Or.inr ⟨trivial, rfl⟩)⟩
    · simp only [Function.update_of_ne hδγ, hδγ, false_or]
      by_cases hδβ : δ = β
      · subst hδβ
        simp only [ne_eq, not_true_eq_false, false_and, iff_false]
        exact hbβ₀
      · simp only [ne_eq, hδβ, not_false_eq_true, true_and]
        constructor
        · rintro ⟨y, hy⟩; exact ⟨y, hy.1⟩
        · rintro ⟨y, hy⟩
          refine ⟨y, hy, ?_⟩
          rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
          · exact hab_ne h1.symm
          · have hd := hc.2 δ β hδβ
            rw [disjoint_iff] at hd
            have := congrArg (fun G : SimpleGraph V => G.Adj b y) hd
            simp [inf_adj, bot_adj, hy, hab.symm] at this

private lemma extend_caseA {V : Type*} [Fintype V] {k : ℕ}
    {H : SimpleGraph V} {c : Fin k → SimpleGraph V}
    (hc : IsEdgeColouring H c) (hacyc : IsAcyclicEdgeColouring c)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ H.Adj u v)
    (hdisj : Disjoint (incColors c u) (incColors c v))
    (hfree : ∃ α : Fin k, α ∉ incColors c u ∧ α ∉ incColors c v) :
    ∃ c' : Fin k → SimpleGraph V,
      IsEdgeColouring (H ⊔ edgeGraph u v huv) c' ∧ IsAcyclicEdgeColouring c' := by
  rcases hfree with ⟨α, huα, hvα⟩
  have huα' : ¬ hasColor c α u := fun h => huα ((mem_incColors c u α).mpr h)
  have hvα' : ¬ hasColor c α v := fun h => hvα ((mem_incColors c v α).mpr h)
  refine ⟨addColor c α u v huv, addColor_isEdgeColouring hc huv hnadj,
    addColor_isAcyclic hacyc huv huα' hvα' fun β _ => ?_⟩
  by_cases huβ : hasColor c β u
  · have hvβ : ¬ hasColor c β v := by
      intro hvβ
      exact Finset.disjoint_left.mp hdisj ((mem_incColors c u β).mpr huβ) ((mem_incColors c v β).mpr hvβ)
    exact fun hr => not_reachable_of_isolated huv.symm hvα' hvβ hr.symm
  · exact not_reachable_of_isolated huv huα' huβ

private lemma extend_four_of_deg_le_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {c : Fin 4 → SimpleGraph V}
    (hc : IsEdgeColouring H c) (hacyc : IsAcyclicEdgeColouring c)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ H.Adj u v)
    (hdu : H.degree u ≤ 1) (hdv : H.degree v ≤ 1)
    (hdall : ∀ x : V, H.degree x ≤ 2) :
    ∃ c' : Fin 4 → SimpleGraph V,
      IsEdgeColouring (H ⊔ edgeGraph u v huv) c' ∧ IsAcyclicEdgeColouring c' := by
  classical
  have hcu : (incColors c u).card ≤ 1 := le_trans (card_incColors_le_degree H hc u) hdu
  have hcv : (incColors c v).card ≤ 1 := le_trans (card_incColors_le_degree H hc v) hdv
  by_cases hdisj : Disjoint (incColors c u) (incColors c v)
  · have hlt : (incColors c u ∪ incColors c v).card < (Finset.univ : Finset (Fin 4)).card := by
      have h1 := Finset.card_union_le (incColors c u) (incColors c v)
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨α, _, hα⟩
    rw [Finset.mem_union, not_or] at hα
    exact extend_caseA hc hacyc huv hnadj hdisj ⟨α, hα⟩
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨β, hβu, hβv⟩
    rcases (mem_incColors c u β).mp hβu with ⟨w, huw⟩
    have hwv : w ≠ v := by
      intro h; subst h
      apply hnadj
      rw [hc.1]; exact iSup_adj.mpr ⟨β, huw⟩
    have hcw : (incColors c w).card ≤ 2 := le_trans (card_incColors_le_degree H hc w) (hdall w)
    have hlt : (incColors c u ∪ incColors c v ∪ incColors c w).card < (Finset.univ : Finset (Fin 4)).card := by
      have hβw : β ∈ incColors c w := (mem_incColors c w β).mpr ⟨u, huw.symm⟩
      have hcu_eq : incColors c u = {β} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hβu, fun x hx => by
        by_contra hne
        have : 2 ≤ (incColors c u).card := Finset.one_lt_card.mpr ⟨x, hx, β, hβu, hne⟩
        omega⟩
      have hcv_eq : incColors c v = {β} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hβv, fun x hx => by
        by_contra hne
        have : 2 ≤ (incColors c v).card := Finset.one_lt_card.mpr ⟨x, hx, β, hβv, hne⟩
        omega⟩
      rw [hcu_eq, hcv_eq, Finset.union_idempotent]
      have hsub : ({β} ∪ incColors c w) = incColors c w :=
        Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hβw)
      rw [hsub]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨α, _, hα⟩
    simp only [Finset.mem_union, not_or] at hα
    rcases hα with ⟨⟨huα, hvα⟩, hwα⟩
    have huα' : ¬ hasColor c α u := fun h => huα ((mem_incColors c u α).mpr h)
    have hvα' : ¬ hasColor c α v := fun h => hvα ((mem_incColors c v α).mpr h)
    have hwα' : ¬ hasColor c α w := fun h => hwα ((mem_incColors c w α).mpr h)
    refine ⟨addColor c α u v huv, addColor_isEdgeColouring hc huv hnadj,
      addColor_isAcyclic hacyc huv huα' hvα' fun γ _ => ?_⟩
    by_cases hγβ : γ = β
    · subst hγβ
      exact not_reachable_of_deadend hacyc.1 huv hwv huα' huw hwα'
    · have huγ : ¬ hasColor c γ u := by
        intro h
        have hmem := (mem_incColors c u γ).mpr h
        have : 2 ≤ (incColors c u).card := Finset.one_lt_card.mpr ⟨γ, hmem, β, hβu, hγβ⟩
        omega
      exact not_reachable_of_isolated huv huα' huγ

private lemma extend_caseB_five {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {c : Fin 5 → SimpleGraph V}
    (hc : IsEdgeColouring H c) (hacyc : IsAcyclicEdgeColouring c)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ H.Adj u v)
    (hdu : H.degree u ≤ 2) (hdv : H.degree v ≤ 2)
    (hdall : ∀ x : V, H.degree x ≤ 3)
    (β : Fin 5) (hinter : incColors c u ∩ incColors c v = {β}) :
    ∃ c' : Fin 5 → SimpleGraph V,
      IsEdgeColouring (H ⊔ edgeGraph u v huv) c' ∧ IsAcyclicEdgeColouring c' := by
  classical
  have hcu : (incColors c u).card ≤ 2 := le_trans (card_incColors_le_degree H hc u) hdu
  have hcv : (incColors c v).card ≤ 2 := le_trans (card_incColors_le_degree H hc v) hdv
  have hβu : β ∈ incColors c u := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self β)).1
  have hβv : β ∈ incColors c v := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self β)).2
  have hunion_le : (incColors c u ∪ incColors c v).card ≤ 3 := by
    have h1 := Finset.card_union_add_card_inter (incColors c u) (incColors c v)
    rw [hinter, Finset.card_singleton] at h1
    omega
  let avail : Finset (Fin 5) := Finset.univ \ (incColors c u ∪ incColors c v)
  have havail_ge2 : 2 ≤ avail.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    omega
  by_cases hgood : ∃ α ∈ avail, ¬ (c α ⊔ c β).Reachable u v
  · rcases hgood with ⟨α, hα, hnrβ⟩
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hα
    have huα' : ¬ hasColor c α u := fun h => hα.2.1 ((mem_incColors c u α).mpr h)
    have hvα' : ¬ hasColor c α v := fun h => hα.2.2 ((mem_incColors c v α).mpr h)
    refine ⟨addColor c α u v huv, addColor_isEdgeColouring hc huv hnadj,
      addColor_isAcyclic hacyc huv huα' hvα' fun γ _ => ?_⟩
    by_cases hγβ : γ = β
    · subst hγβ; exact hnrβ
    · by_cases huγ : hasColor c γ u
      · have hvγ : ¬ hasColor c γ v := by
          intro hvγ
          have hmem : γ ∈ incColors c u ∩ incColors c v :=
            Finset.mem_inter.mpr ⟨(mem_incColors c u γ).mpr huγ, (mem_incColors c v γ).mpr hvγ⟩
          rw [hinter, Finset.mem_singleton] at hmem
          exact hγβ hmem
        exact fun hr => not_reachable_of_isolated huv.symm hvα' hvγ hr.symm
      · exact not_reachable_of_isolated huv huα' huγ
  · push Not at hgood
    rcases Finset.one_lt_card.mp (by omega : 1 < avail.card) with ⟨α₁, hα₁, α₂, hα₂, hαne⟩
    rcases (mem_incColors c u β).mp hβu with ⟨w, huw⟩
    rcases (mem_incColors c v β).mp hβv with ⟨z, hvz⟩
    have hwv : w ≠ v := fun h => hnadj (by rw [hc.1, ← h]; exact iSup_adj.mpr ⟨β, huw⟩)
    have hzu : z ≠ u := fun h => hnadj (by rw [hc.1, ← h]; exact iSup_adj.mpr ⟨β, hvz.symm⟩)
    have hwz : w ≠ z := fun h => huv (hacyc.1 β w u v huw.symm (h ▸ hvz.symm))
    have hα_not_uv : ∀ α ∈ avail, ¬ hasColor c α u ∧ ¬ hasColor c α v := by
      intro α hα
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hα
      exact ⟨fun h => hα.2.1 ((mem_incColors c u α).mpr h),
             fun h => hα.2.2 ((mem_incColors c v α).mpr h)⟩
    have hw_has : ∀ α ∈ avail, hasColor c α w := by
      intro α hα
      by_contra hno
      exact not_reachable_of_deadend hacyc.1 huv hwv (hα_not_uv α hα).1 huw hno (hgood α hα)
    have hz_has : ∀ α ∈ avail, hasColor c α z := by
      intro α hα
      by_contra hno
      exact not_reachable_of_deadend hacyc.1 huv.symm hzu (hα_not_uv α hα).2 hvz hno (hgood α hα).symm
    have hα₁w : α₁ ∈ incColors c w := (mem_incColors c w α₁).mpr (hw_has α₁ hα₁)
    have hα₂w : α₂ ∈ incColors c w := (mem_incColors c w α₂).mpr (hw_has α₂ hα₂)
    have hβw : β ∈ incColors c w := (mem_incColors c w β).mpr ⟨u, huw.symm⟩
    have hα₁z : α₁ ∈ incColors c z := (mem_incColors c z α₁).mpr (hz_has α₁ hα₁)
    have hα₂z : α₂ ∈ incColors c z := (mem_incColors c z α₂).mpr (hz_has α₂ hα₂)
    have hβz : β ∈ incColors c z := (mem_incColors c z β).mpr ⟨v, hvz.symm⟩
    have hα₁β : α₁ ≠ β := fun h => (hα_not_uv α₁ hα₁).1 (h ▸ (mem_incColors c u β).mp hβu)
    have hα₂β : α₂ ≠ β := fun h => (hα_not_uv α₂ hα₂).1 (h ▸ (mem_incColors c u β).mp hβu)
    have hcw_le : (incColors c w).card ≤ 3 := le_trans (card_incColors_le_degree H hc w) (hdall w)
    have hcz_le : (incColors c z).card ≤ 3 := le_trans (card_incColors_le_degree H hc z) (hdall z)
    have h3_card : ({β, α₁, α₂} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hαne]
      · simp [hα₁β.symm, hα₂β.symm]
    have hcw_eq : incColors c w = {β, α₁, α₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by omega)).symm
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcz_eq : incColors c z = {β, α₁, α₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by omega)).symm
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hinter_uw : incColors c u ∩ incColors c w = {β} := by
      ext δ; simp only [Finset.mem_inter, Finset.mem_singleton]
      rw [hcw_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hδu, h | h | h⟩
        · exact h
        · rw [h] at hδu; exact absurd ((mem_incColors c u α₁).mp hδu) (hα_not_uv α₁ hα₁).1
        · rw [h] at hδu; exact absurd ((mem_incColors c u α₂).mp hδu) (hα_not_uv α₂ hα₂).1
      · rintro rfl; exact ⟨hβu, Or.inl rfl⟩
    let rem : Finset (Fin 5) := Finset.univ \ {β, α₁, α₂}
    have hrem_card : rem.card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, h3_card]
    rcases Finset.one_lt_card.mp (by omega : 1 < rem.card) with ⟨γ₁, hγ₁, γ₂, hγ₂, hγne⟩
    have hrem_eq : rem = {γ₁, γ₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [hrem_card, Finset.card_pair hγne]
    have hγ_not_wz : ∀ γ ∈ rem, γ ∉ incColors c w ∧ γ ∉ incColors c z := by
      intro γ hγ
      rw [Finset.mem_sdiff] at hγ
      exact ⟨by rw [hcw_eq]; exact hγ.2, by rw [hcz_eq]; exact hγ.2⟩
    have hγ_ne_β : ∀ γ ∈ rem, γ ≠ β := fun γ hγ h => (Finset.mem_sdiff.mp hγ).2 (by simp [h])
    have hγ_not_avail : ∀ γ ∈ rem, γ ≠ α₁ ∧ γ ≠ α₂ := fun γ hγ =>
      ⟨fun h => (Finset.mem_sdiff.mp hγ).2 (by simp [h]),
       fun h => (Finset.mem_sdiff.mp hγ).2 (by simp [h])⟩
    have hex_γu : ∃ γ ∈ rem, γ ∉ incColors c u := by
      by_contra hall; push Not at hall
      have hsub : {β, γ₁, γ₂} ⊆ incColors c u := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h]; exact hβu
        · rw [h]; exact hall γ₁ hγ₁
        · rw [h]; exact hall γ₂ hγ₂
      have hcard3 : ({β, γ₁, γ₂} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hγne]
        simp [(hγ_ne_β γ₁ hγ₁).symm, (hγ_ne_β γ₂ hγ₂).symm]
      have := Finset.card_le_card hsub
      omega
    rcases hex_γu with ⟨γu, hγu_rem, hγu_not_u⟩
    rcases recolor_disjoint_edge hc hacyc huw hγu_not_u (hγ_not_wz γu hγu_rem).1 hinter_uw with
      ⟨c₁, hc₁, hacyc₁, huw₁, hadj₁, hother₁, hcu₁, hcw₁⟩
    have hcv₁ : incColors c₁ v = incColors c v := hother₁ v huv.symm hwv.symm
    by_cases hγu_in_v : γu ∉ incColors c v
    · -- Subcase B1: γu ∉ incColors c v -> C₁(u) ∩ C₁(v) = ∅
      have hdisj₁ : Disjoint (incColors c₁ u) (incColors c₁ v) := by
        rw [hcu₁, hcv₁, Finset.disjoint_left]
        intro δ hδu hδv
        simp only [Finset.mem_insert, Finset.mem_erase] at hδu
        rcases hδu with rfl | ⟨hδβ, hδu'⟩
        · exact hγu_in_v hδv
        · have hmem : δ ∈ incColors c u ∩ incColors c v := Finset.mem_inter.mpr ⟨hδu', hδv⟩
          rw [hinter, Finset.mem_singleton] at hmem
          exact hδβ hmem
      have hα₁u₁ : α₁ ∉ incColors c₁ u := by
        rw [hcu₁, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨(hγ_not_avail γu hγu_rem).1.symm, fun h => (hα_not_uv α₁ hα₁).1 ((mem_incColors c u α₁).mp h.2)⟩
      have hα₁v₁ : α₁ ∉ incColors c₁ v := by
        rw [hcv₁]; exact fun h => (hα_not_uv α₁ hα₁).2 ((mem_incColors c v α₁).mp h)
      exact extend_caseA hc₁ hacyc₁ huv hnadj hdisj₁ ⟨α₁, hα₁u₁, hα₁v₁⟩
    · -- Subcase B2: γu ∈ incColors c v, so C(v) = {β, γu}. Recolor vz -> γv, then uv -> β!
      push Not at hγu_in_v
      have hcv_eq : incColors c v = {β, γu} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair (hγ_ne_β γu hγu_rem).symm]; exact hcv
      have hex_γv : ∃ γv ∈ rem, γv ≠ γu := by
        rcases Finset.mem_insert.mp (hrem_eq ▸ hγu_rem) with rfl | h
        · exact ⟨γ₂, hγ₂, hγne.symm⟩
        · rw [Finset.mem_singleton] at h; subst h; exact ⟨γ₁, hγ₁, hγne⟩
      rcases hex_γv with ⟨γv, hγv_rem, hγv_ne_γu⟩
      have hγv_not_v₁ : γv ∉ incColors c₁ v := by
        rw [hcv₁, hcv_eq]; simp [hγ_ne_β γv hγv_rem, hγv_ne_γu]
      have hcz₁ : incColors c₁ z = incColors c z := hother₁ z hzu hwz.symm
      have hγv_not_z₁ : γv ∉ incColors c₁ z := by
        rw [hcz₁]; exact (hγ_not_wz γv hγv_rem).2
      have hvz₁ : (c₁ β).Adj v z := by
        refine (hadj₁ v z β ?_).mpr hvz
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact huv h.symm
        · exact hwv h.symm
      have hinter_vz₁ : incColors c₁ v ∩ incColors c₁ z = {β} := by
        rw [hcv₁, hcz₁, hcv_eq, hcz_eq]
        ext δ; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2 | h2 | h2⟩
          · exact h1
          · exact absurd (h2.symm.trans h1) hα₁β
          · exact absurd (h2.symm.trans h1) hα₂β
          · exact absurd (h1.symm.trans h2) (hγ_ne_β γu hγu_rem)
          · exact absurd (h1.symm.trans h2) (hγ_not_avail γu hγu_rem).1
          · exact absurd (h1.symm.trans h2) (hγ_not_avail γu hγu_rem).2
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      rcases recolor_disjoint_edge hc₁ hacyc₁ hvz₁ hγv_not_v₁ hγv_not_z₁ hinter_vz₁ with
        ⟨c₂, hc₂, hacyc₂, hvz₂, hadj₂, hother₂, hcv₂, hcz₂⟩
      have hcu₂ : incColors c₂ u = incColors c₁ u := hother₂ u huv hzu.symm
      have hcw₂ : incColors c₂ w = incColors c₁ w := hother₂ w hwv hwz
      have huw₂ : (c₂ γu).Adj u w := by
        refine (hadj₂ u w γu ?_).mpr huw₁
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact huv h
        · exact hzu h.symm
      have huβ₂ : ¬ hasColor c₂ β u := by
        rw [← mem_incColors, hcu₂, hcu₁]; simp [(hγ_ne_β γu hγu_rem).symm]
      have hvβ₂ : ¬ hasColor c₂ β v := by
        rw [← mem_incColors, hcv₂]; simp [(hγ_ne_β γv hγv_rem).symm]
      have hwβ₂ : ¬ hasColor c₂ β w := by
        rw [← mem_incColors, hcw₂, hcw₁]; simp [(hγ_ne_β γu hγu_rem).symm]
      have hzβ₂ : ¬ hasColor c₂ β z := by
        rw [← mem_incColors, hcz₂]; simp [(hγ_ne_β γv hγv_rem).symm]
      refine ⟨addColor c₂ β u v huv, addColor_isEdgeColouring hc₂ huv hnadj,
        addColor_isAcyclic hacyc₂ huv huβ₂ hvβ₂ fun δ _ => ?_⟩
      by_cases hδγu : δ = γu
      · subst hδγu
        exact not_reachable_of_deadend hacyc₂.1 huv hwv huβ₂ huw₂ hwβ₂
      · by_cases hδγv : δ = γv
        · subst hδγv
          exact fun hr => not_reachable_of_deadend hacyc₂.1 huv.symm hzu hvβ₂ hvz₂ hzβ₂ hr.symm
        · have hvδ₂ : ¬ hasColor c₂ δ v := by
            rw [← mem_incColors, hcv₂, hcv₁, hcv_eq]
            simp [hδγv, hδγu]
          exact fun hr => not_reachable_of_isolated huv.symm hvβ₂ hvδ₂ hr.symm

private lemma extend_five_of_deg_le_three {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {c : Fin 5 → SimpleGraph V}
    (hc : IsEdgeColouring H c) (hacyc : IsAcyclicEdgeColouring c)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ H.Adj u v)
    (hdu : H.degree u ≤ 2) (hdv : H.degree v ≤ 2)
    (hdall : ∀ x : V, H.degree x ≤ 3) :
    ∃ c' : Fin 5 → SimpleGraph V,
      IsEdgeColouring (H ⊔ edgeGraph u v huv) c' ∧ IsAcyclicEdgeColouring c' := by
  classical
  have hcu : (incColors c u).card ≤ 2 := le_trans (card_incColors_le_degree H hc u) hdu
  have hcv : (incColors c v).card ≤ 2 := le_trans (card_incColors_le_degree H hc v) hdv
  have hinter_le : (incColors c u ∩ incColors c v).card ≤ 2 :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) hcu
  by_cases h0 : (incColors c u ∩ incColors c v).card = 0
  · have hdisj : Disjoint (incColors c u) (incColors c v) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hlt : (incColors c u ∪ incColors c v).card < (Finset.univ : Finset (Fin 5)).card := by
      have h1 := Finset.card_union_le (incColors c u) (incColors c v)
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨α, _, hα⟩
    rw [Finset.mem_union, not_or] at hα
    exact extend_caseA hc hacyc huv hnadj hdisj ⟨α, hα⟩
  · by_cases h1 : (incColors c u ∩ incColors c v).card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨β, hβ⟩
      exact extend_caseB_five H hc hacyc huv hnadj hdu hdv hdall β hβ
    · -- Case C: |incColors c u ∩ incColors c v| = 2, so incColors c u = incColors c v = {β₁, β₂}
      have h2 : (incColors c u ∩ incColors c v).card = 2 := by omega
      rcases Finset.card_eq_two.mp h2 with ⟨β₁, β₂, hβne, hinter⟩
      have hcu_eq : incColors c u = {β₁, β₂} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · rw [← hinter]; exact Finset.inter_subset_left
        · rw [Finset.card_pair hβne]; exact hcu
      have hcv_eq : incColors c v = {β₁, β₂} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · rw [← hinter]; exact Finset.inter_subset_right
        · rw [Finset.card_pair hβne]; exact hcv
      let avail : Finset (Fin 5) := Finset.univ \ {β₁, β₂}
      have havail_card : avail.card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, Finset.card_pair hβne]
      by_cases hgood : ∃ α ∈ avail, ¬ (c α ⊔ c β₁).Reachable u v ∧ ¬ (c α ⊔ c β₂).Reachable u v
      · rcases hgood with ⟨α, hα, hnr1, hnr2⟩
        have hα_not : α ∉ ({β₁, β₂} : Finset (Fin 5)) := (Finset.mem_sdiff.mp hα).2
        have huα' : ¬ hasColor c α u := by rw [← mem_incColors, hcu_eq]; exact hα_not
        have hvα' : ¬ hasColor c α v := by rw [← mem_incColors, hcv_eq]; exact hα_not
        refine ⟨addColor c α u v huv, addColor_isEdgeColouring hc huv hnadj,
          addColor_isAcyclic hacyc huv huα' hvα' fun γ _ => ?_⟩
        by_cases hγ1 : γ = β₁
        · subst hγ1; exact hnr1
        · by_cases hγ2 : γ = β₂
          · subst hγ2; exact hnr2
          · have huγ : ¬ hasColor c γ u := by
              rw [← mem_incColors, hcu_eq]; simp [hγ1, hγ2]
            exact not_reachable_of_isolated huv huα' huγ
      · push Not at hgood
        have hβ₁u : β₁ ∈ incColors c u := by rw [hcu_eq]; simp
        have hβ₂u : β₂ ∈ incColors c u := by rw [hcu_eq]; simp
        rcases (mem_incColors c u β₁).mp hβ₁u with ⟨w₁, huw₁⟩
        rcases (mem_incColors c u β₂).mp hβ₂u with ⟨w₂, huw₂⟩
        have hw₁v : w₁ ≠ v := fun h => hnadj (by rw [hc.1, ← h]; exact iSup_adj.mpr ⟨β₁, huw₁⟩)
        have hw₂v : w₂ ≠ v := fun h => hnadj (by rw [hc.1, ← h]; exact iSup_adj.mpr ⟨β₂, huw₂⟩)
        have hα_not_u : ∀ α ∈ avail, ¬ hasColor c α u := by
          intro α hα; rw [← mem_incColors, hcu_eq]; exact (Finset.mem_sdiff.mp hα).2
        have hcover : avail ⊆ incColors c w₁ ∪ incColors c w₂ := by
          intro α hα
          rw [Finset.mem_union]
          by_cases hr1 : (c α ⊔ c β₁).Reachable u v
          · left
            rw [mem_incColors]
            by_contra hno
            exact not_reachable_of_deadend hacyc.1 huv hw₁v (hα_not_u α hα) huw₁ hno hr1
          · right
            have hr2 : (c α ⊔ c β₂).Reachable u v := hgood α hα hr1
            rw [mem_incColors]
            by_contra hno
            exact not_reachable_of_deadend hacyc.1 huv hw₂v (hα_not_u α hα) huw₂ hno hr2
        have hcw₁_le : (incColors c w₁).card ≤ 3 := le_trans (card_incColors_le_degree H hc w₁) (hdall w₁)
        have hcw₂_le : (incColors c w₂).card ≤ 3 := le_trans (card_incColors_le_degree H hc w₂) (hdall w₂)
        have hβ₁w₁ : β₁ ∈ incColors c w₁ := (mem_incColors c w₁ β₁).mpr ⟨u, huw₁.symm⟩
        have hβ₂w₂ : β₂ ∈ incColors c w₂ := (mem_incColors c w₂ β₂).mpr ⟨u, huw₂.symm⟩
        -- Pigeonhole: either (avail ∩ incColors c w₁).card = 2 or (avail ∩ incColors c w₂).card = 2
        have hcard_inter : ∀ (w : V) (β : Fin 5), β ∈ incColors c w → β ∈ ({β₁, β₂} : Finset (Fin 5)) →
            (incColors c w).card ≤ 3 → (avail ∩ incColors c w).card ≤ 2 := by
          intro w β hβw hβmem hcw
          have hβnot : β ∉ avail ∩ incColors c w := by
            simp only [Finset.mem_inter, avail, Finset.mem_sdiff]
            intro h; exact h.1.2 hβmem
          have hsub : insert β (avail ∩ incColors c w) ⊆ incColors c w :=
            Finset.insert_subset hβw Finset.inter_subset_right
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hβnot] at h1
          omega
        have hpig : (avail ∩ incColors c w₁).card = 2 ∨ (avail ∩ incColors c w₂).card = 2 := by
          have hsub : avail ⊆ (avail ∩ incColors c w₁) ∪ (avail ∩ incColors c w₂) := by
            intro α hα
            rcases Finset.mem_union.mp (hcover hα) with h | h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hα, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hα, h⟩)
          have h1 := le_trans (Finset.card_le_card hsub)
            (Finset.card_union_le (avail ∩ incColors c w₁) (avail ∩ incColors c w₂))
          have hb1 := hcard_inter w₁ β₁ hβ₁w₁ (by simp) hcw₁_le
          have hb2 := hcard_inter w₂ β₂ hβ₂w₂ (by simp) hcw₂_le
          omega
        -- Helper: given `w` with `(c β).Adj u w`, `(avail ∩ incColors c w).card = 2`, recolor `uw` to the 3rd color in `avail`!
        have hreduce : ∀ (β β' : Fin 5) (w : V),
            ({β₁, β₂} : Finset (Fin 5)) = {β, β'} → β ≠ β' →
            (c β).Adj u w → w ≠ v →
            (incColors c w).card ≤ 3 →
            (avail ∩ incColors c w).card = 2 →
            ∃ c' : Fin 5 → SimpleGraph V,
              IsEdgeColouring (H ⊔ edgeGraph u v huv) c' ∧ IsAcyclicEdgeColouring c' := by
          intro β β' w hpair hne huw hwv hcw h2w
          have hβw : β ∈ incColors c w := (mem_incColors c w β).mpr ⟨u, huw.symm⟩
          have hβnot : β ∉ avail ∩ incColors c w := by
            simp only [Finset.mem_inter, avail, Finset.mem_sdiff]
            intro h; exact h.1.2 (hpair ▸ by simp)
          have hcw_eq : incColors c w = insert β (avail ∩ incColors c w) := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · exact Finset.insert_subset hβw Finset.inter_subset_right
            · rw [Finset.card_insert_of_notMem hβnot, h2w]; exact hcw
          have hlt : (avail ∩ incColors c w).card < avail.card := by omega
          rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨α₃, hα₃_av, hα₃_not⟩
          have hα₃_not_w : α₃ ∉ incColors c w := fun h => hα₃_not (Finset.mem_inter.mpr ⟨hα₃_av, h⟩)
          have hα₃_not_u : α₃ ∉ incColors c u := by
            rw [hcu_eq]; exact (Finset.mem_sdiff.mp hα₃_av).2
          have hinter_uw : incColors c u ∩ incColors c w = {β} := by
            rw [hcu_eq, hpair, hcw_eq]
            ext δ
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, avail, Finset.mem_sdiff]
            constructor
            · rintro ⟨h1 | h1, h2 | ⟨⟨_, hnot⟩, _⟩⟩
              · exact h1
              · have hmem : β ∈ ({β₁, β₂} : Finset (Fin 5)) := by rw [hpair]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rw [h1] at hnot; exact False.elim (hnot hmem)
              · exact absurd (h1.symm.trans h2) hne.symm
              · have hmem : β' ∈ ({β₁, β₂} : Finset (Fin 5)) := by rw [hpair]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rw [h1] at hnot; exact False.elim (hnot hmem)
            · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
          rcases recolor_disjoint_edge hc hacyc huw hα₃_not_u hα₃_not_w hinter_uw with
            ⟨c₁, hc₁, hacyc₁, _, _, hother₁, hcu₁, _⟩
          have hcv₁ : incColors c₁ v = incColors c v := hother₁ v huv.symm hwv.symm
          have hinter₁ : incColors c₁ u ∩ incColors c₁ v = {β'} := by
            rw [hcu₁, hcv₁, hcu_eq, hcv_eq, hpair]
            ext δ
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
            have hα₃_not_pair : α₃ ≠ β ∧ α₃ ≠ β' := by
              have h := (Finset.mem_sdiff.mp hα₃_av).2
              rw [hpair, Finset.mem_insert, Finset.mem_singleton, not_or] at h
              exact h
            constructor
            · rintro ⟨h1 | ⟨hδβ, h1 | h1⟩, h2 | h2⟩
              · exact absurd (h1.symm.trans h2) hα₃_not_pair.1
              · exact absurd (h1.symm.trans h2) hα₃_not_pair.2
              · exact absurd h1 hδβ
              · exact absurd h1 hδβ
              · exact absurd (h1.symm.trans h2) hne.symm
              · exact h1
            · rintro rfl
              exact ⟨Or.inr ⟨hne.symm, Or.inr rfl⟩, Or.inr rfl⟩
          exact extend_caseB_five H hc₁ hacyc₁ huv hnadj hdu hdv hdall β' hinter₁
        rcases hpig with h2w₁ | h2w₂
        · exact hreduce β₁ β₂ w₁ rfl hβne huw₁ hw₁v hcw₁_le h2w₁
        · exact hreduce β₂ β₁ w₂ (Finset.pair_comm β₁ β₂) hβne.symm huw₂ hw₂v hcw₂_le h2w₂

private lemma acyclic_four_of_maxDegree_le_two {V : Type*} [Fintype V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.maxDegree ≤ 2 → G.AcyclicEdgeColourable 4 := by
  intro m
  induction m with
  | zero =>
    intro G _ hm _
    have hGbot : G = ⊥ :=
      SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hm)
    subst hGbot
    refine ⟨fun _ => ⊥, ⟨by simp, fun _ _ _ => disjoint_bot_left⟩,
      ⟨fun _ _ _ _ h => False.elim h, fun _ _ => by simp⟩⟩
  | succ m ih =>
    intro G _ hm hmax
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨e, he⟩
    revert he
    refine Sym2.ind (fun u v he => ?_) e
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    classical
    let H := delEdge G u v
    have hcardH : H.edgeFinset.card = m := by
      have heq : H.edgeFinset = G.edgeFinset.erase s(u, v) := by
        ext e'
        refine Sym2.ind (fun a b => ?_) e'
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_erase,
          ne_eq, Sym2.eq_iff]
        simp only [H, delEdge]
        tauto
      rw [heq, Finset.card_erase_of_mem he]
      omega
    have hmaxH : H.maxDegree ≤ 2 :=
      SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x =>
        le_trans (degree_delEdge_le G u v x) (le_trans (G.degree_le_maxDegree x) hmax)
    rcases ih H hcardH hmaxH with ⟨c, hc, hacyc⟩
    have hdu : H.degree u ≤ 1 := by
      have h1 := degree_delEdge_lt G huv
      have h2 := le_trans (G.degree_le_maxDegree u) hmax
      dsimp only [H]; omega
    have hdv : H.degree v ≤ 1 := by
      have h1 := degree_delEdge_lt G huv.symm
      have h2 := le_trans (G.degree_le_maxDegree v) hmax
      have hsymm : delEdge G v u = delEdge G u v := by
        ext x y; simp only [delEdge]; tauto
      rw [hsymm] at h1
      dsimp only [H]; omega
    have hdall : ∀ x, H.degree x ≤ 2 := fun x => le_trans (H.degree_le_maxDegree x) hmaxH
    have hnadj : ¬ H.Adj u v := fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
    rcases extend_four_of_deg_le_two H hc hacyc huv.ne hnadj hdu hdv hdall with ⟨c', hc', hacyc'⟩
    rw [delEdge_sup_edgeGraph G huv] at hc'
    exact ⟨c', hc', hacyc'⟩

private lemma acyclic_five_of_maxDegree_le_three {V : Type*} [Fintype V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.maxDegree ≤ 3 → G.AcyclicEdgeColourable 5 := by
  intro m
  induction m with
  | zero =>
    intro G _ hm _
    have hGbot : G = ⊥ :=
      SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hm)
    subst hGbot
    refine ⟨fun _ => ⊥, ⟨by simp, fun _ _ _ => disjoint_bot_left⟩,
      ⟨fun _ _ _ _ h => False.elim h, fun _ _ => by simp⟩⟩
  | succ m ih =>
    intro G _ hm hmax
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨e, he⟩
    revert he
    refine Sym2.ind (fun u v he => ?_) e
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    classical
    let H := delEdge G u v
    have hcardH : H.edgeFinset.card = m := by
      have heq : H.edgeFinset = G.edgeFinset.erase s(u, v) := by
        ext e'
        refine Sym2.ind (fun a b => ?_) e'
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_erase,
          ne_eq, Sym2.eq_iff]
        simp only [H, delEdge]
        tauto
      rw [heq, Finset.card_erase_of_mem he]
      omega
    have hmaxH : H.maxDegree ≤ 3 :=
      SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x =>
        le_trans (degree_delEdge_le G u v x) (le_trans (G.degree_le_maxDegree x) hmax)
    rcases ih H hcardH hmaxH with ⟨c, hc, hacyc⟩
    have hdu : H.degree u ≤ 2 := by
      have h1 := degree_delEdge_lt G huv
      have h2 := le_trans (G.degree_le_maxDegree u) hmax
      dsimp only [H]; omega
    have hdv : H.degree v ≤ 2 := by
      have h1 := degree_delEdge_lt G huv.symm
      have h2 := le_trans (G.degree_le_maxDegree v) hmax
      have hsymm : delEdge G v u = delEdge G u v := by
        ext x y; simp only [delEdge]; tauto
      rw [hsymm] at h1
      dsimp only [H]; omega
    have hdall : ∀ x, H.degree x ≤ 3 := fun x => le_trans (H.degree_le_maxDegree x) hmaxH
    have hnadj : ¬ H.Adj u v := fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
    rcases extend_five_of_deg_le_three H hc hacyc huv.ne hnadj hdu hdv hdall with ⟨c', hc', hacyc'⟩
    rw [delEdge_sup_edgeGraph G huv] at hc'
    exact ⟨c', hc', hacyc'⟩

private lemma isAcyclic_of_maxDegree_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : G.maxDegree ≤ 1) :
    G.IsAcyclic := by
  intro x p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ y _ hxy q =>
    cases q with
    | nil => simp at hlen
    | @cons _ z _ hyz r =>
      have hxz_ne : x ≠ z := by
        have hnod := hp.support_nodup
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnod
        -- y is adjacent to both x and z; if x = z then p has edge s(x, y) twice!
        intro h; subst h
        have hed := hp.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hed
        exact hed.1 (Or.inl Sym2.eq_swap)
      have hdeg : 2 ≤ G.degree y := by
        have h1 : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
        have h2 : z ∈ G.neighborFinset y := (G.mem_neighborFinset y z).mpr hyz
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr ⟨x, h1, z, h2, hxz_ne⟩
      have hle := le_trans (G.degree_le_maxDegree y) hmax
      omega

end Proof

/--
**The acyclic edge coloring conjecture holds for graphs with maximum degree at most 3.**
-/
theorem acyclic_edge_coloring_conjecture.variants.maxDegree_le_three :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 3 →
        AcyclicEdgeColoringConjectureFor G := by
  intro V _ G _ hmax
  unfold AcyclicEdgeColoringConjectureFor
  have hcases : G.maxDegree = 0 ∨ G.maxDegree = 1 ∨ G.maxDegree = 2 ∨ G.maxDegree = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0]
    have hGbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have hpos : 0 < G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      have := G.degree_le_maxDegree u
      omega
    subst hGbot
    refine ⟨fun _ => ⊥, ⟨by simp, fun _ _ _ => disjoint_bot_left⟩,
      ⟨fun _ _ _ _ h => False.elim h, fun _ _ => by simp⟩⟩
  · rw [h1]
    have hacycG : G.IsAcyclic := isAcyclic_of_maxDegree_le_one G (by omega)
    let c : Fin 3 → SimpleGraph V := fun i => if i = 0 then G else ⊥
    refine ⟨c, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · ext u v
      simp only [iSup_adj, c]
      constructor
      · intro h; exact ⟨0, by simp [h]⟩
      · rintro ⟨i, hi⟩
        by_cases hi0 : i = 0
        · subst hi0; simpa using hi
        · simp [hi0] at hi
    · intro i j hij
      by_cases hi0 : i = 0
      · subst hi0; simp [c, hij.symm]
      · simp [c, hi0]
    · intro i v u w hvu hvw
      by_cases hi0 : i = 0
      · subst hi0
        simp only [c, ↓reduceIte] at hvu hvw
        by_contra hne
        have hdeg : 2 ≤ G.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.one_lt_card.mpr
            ⟨u, (G.mem_neighborFinset v u).mpr hvu,
             w, (G.mem_neighborFinset v w).mpr hvw, hne⟩
        have := G.degree_le_maxDegree v
        omega
      · simp [c, hi0] at hvu
    · intro a b
      refine isAcyclic_mono ?_ hacycG
      refine sup_le ?_ ?_
      · by_cases ha : a = 0 <;> simp [c, ha]
      · by_cases hb : b = 0 <;> simp [c, hb]
  · rw [h2]
    exact acyclic_four_of_maxDegree_le_two G.edgeFinset.card G rfl (by omega)
  · rw [h3]
    exact acyclic_five_of_maxDegree_le_three G.edgeFinset.card G rfl (by omega)

end AcyclicEdgeColoringConjecture
