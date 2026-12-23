module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# No Finite Non-Complete Chordal Graph Is Minimally $t$-Tough for $1 < t \le 2$

This file proves `Arxiv.«2603.05100».no_minimally_tough_chordal_above_one.variants.le_two`:
no finite non-complete chordal graph $G$ is minimally $t$-tough for any $1 < t \le 2$.

## Architecture (reusable for future $t > 2$ extensions)
1. **Toughness & bridge-cut helpers**: general finite-graph lemmas on component counts under
   single-edge deletion, useless-set removal, and bridge-endpoint isolation.
2. **Chordal full-component lemma (Dirac 1961)**: for any clique $K$ and any connected component
   $C$ of $G - K$, there exists $w \in C$ adjacent to all of $N_G(C)$.
3. **Leaf-separator edge isolation lemma** (valid for **all $t > 1$**): for any leaf clique module
   $R$ attached to a clique $P$ via $S_L = N_G(R) \subsetneq P$ and any critical edge $vw$ in $S_L$,
   $|U_{\mathrm{full}}(v, w)| + |R| < t$.
4. **Minimal non-clique component dichotomy & main theorem** ($1 < t \le 2$).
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

namespace MinimallyToughChordal

open SimpleGraph Mathoverflow210811

/-! ### Section 1: General Toughness & Bridge-Cut Helpers -/

section GraphHelpers

variable {V : Type*} [Fintype V]

/-- If `HasToughness G t`, then `G` is not complete (there exist two distinct non-adjacent vertices). -/
lemma exists_not_adj_of_hasToughness {G : SimpleGraph V} {t : ℝ} (h : HasToughness G t) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra hall
  push Not at hall
  have htop : IsTough G (t + 1) := by
    intro S hS
    exfalso
    have hsub : Subsingleton (G.induce Sᶜ).ConnectedComponent := by
      refine ⟨fun c d => ?_⟩
      induction c using ConnectedComponent.ind with | _ x =>
      induction d using ConnectedComponent.ind with | _ y =>
      by_cases hxy : x = y
      · rw [hxy]
      · exact ConnectedComponent.sound
          (Adj.reachable (hall x.1 y.1 (Subtype.coe_ne_coe.mpr hxy)))
    have hle : numComponents G S ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  exact h.2 (t + 1) (lt_add_one t) htop

/-- If `x, y ∈ Sᶜ` are not reachable in `G.induce Sᶜ`, then `2 ≤ numComponents G S`. -/
lemma two_le_numComponents_of_not_reachable {G : SimpleGraph V} {S : Set V}
    {x y : (Sᶜ : Set V)} (hxy : ¬ (G.induce Sᶜ).Reachable x y) :
    2 ≤ numComponents G S := by
  classical
  have : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
  have hne : (G.induce Sᶜ).connectedComponentMk x ≠ (G.induce Sᶜ).connectedComponentMk y :=
    fun heq => hxy (ConnectedComponent.exact heq)
  have h2 : 2 ≤ Fintype.card (G.induce Sᶜ).ConnectedComponent := by
    calc 2 = ({(G.induce Sᶜ).connectedComponentMk x,
               (G.induce Sᶜ).connectedComponentMk y} : Finset _).card :=
          (Finset.card_pair hne).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card (G.induce Sᶜ).ConnectedComponent := rfl
  rw [numComponents, Nat.card_eq_fintype_card]
  exact h2

omit [Fintype V] in
/-- Every pair reachable in `G.induce Sᶜ` is either reachable in `(G - {s(v,w)}).induce Sᶜ`
    or connects through `{v, w}` in `(G - {s(v,w)}).induce Sᶜ`. -/
lemma reachable_deleteEdge_or_endpoints {G : SimpleGraph V} {S : Set V} {v w : V}
    (hv : v ∈ Sᶜ) (hw : w ∈ Sᶜ) {a b : (Sᶜ : Set V)} (h : (G.induce Sᶜ).Reachable a b) :
    ((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable a b ∨
      ((((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable a ⟨v, hv⟩ ∨
        ((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable a ⟨w, hw⟩) ∧
       (((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable ⟨v, hv⟩ b ∨
        ((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable ⟨w, hw⟩ b)) := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons x y z hxy q ih =>
    by_cases he : s(x.1, y.1) = s(v, w)
    · have hxy_vw : (x.1 = v ∧ y.1 = w) ∨ (x.1 = w ∧ y.1 = v) := by
        simpa [Sym2.eq_iff] using he
      have hx_ep : ((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable x ⟨v, hv⟩ ∨
                   ((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable x ⟨w, hw⟩ := by
        rcases hxy_vw with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl (Reachable.refl _)
        · exact Or.inr (Reachable.refl _)
      have hy_ep : ((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable ⟨v, hv⟩ y ∨
                   ((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable ⟨w, hw⟩ y := by
        rcases hxy_vw with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Reachable.refl _)
        · exact Or.inl (Reachable.refl _)
      rcases ih with hqz | ⟨_, htz⟩
      · right
        refine ⟨hx_ep, ?_⟩
        rcases hy_ep with hvy | hwy
        · exact Or.inl (hvy.trans hqz)
        · exact Or.inr (hwy.trans hqz)
      · exact Or.inr ⟨hx_ep, htz⟩
    · have hadj : ((G.deleteEdges {s(v, w)}).induce Sᶜ).Adj x y := ⟨hxy, fun h => he h.1⟩
      rcases ih with hqz | ⟨hy_ep, htz⟩
      · exact Or.inl (hadj.reachable.trans hqz)
      · right
        refine ⟨?_, htz⟩
        rcases hy_ep with hyv | hyw
        · exact Or.inl (hadj.reachable.trans hyv)
        · exact Or.inr (hadj.reachable.trans hyw)

/-- Deleting a critical edge `e = s(v, w)` from a `t`-tough graph `G` yields a witness cut `S`
    for which `e` is a bridge of `G - S`, `c((G - e) - S) = c(G - S) + 1`, and
    `|S| < t * (c(G - S) + 1)`. -/
lemma deleteEdge_bridge_witness {G : SimpleGraph V} {t : ℝ} {v w : V}
    (hvw : G.Adj v w) (htough : IsTough G t)
    (hnot : ¬ IsTough (G.deleteEdges {s(v, w)}) t) :
    ∃ S : Set V, ∃ (hv : v ∈ Sᶜ) (hw : w ∈ Sᶜ),
      (G.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨w, hw⟩ ∧
      ¬ ((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable ⟨v, hv⟩ ⟨w, hw⟩ ∧
      numComponents (G.deleteEdges {s(v, w)}) S = numComponents G S + 1 ∧
      (S.ncard : ℝ) < t * (numComponents G S + 1 : ℕ) := by
  classical
  unfold IsTough at hnot
  push Not at hnot
  obtain ⟨S, hgt1, hlt⟩ := hnot
  set G' := G.deleteEdges {s(v, w)}
  let φ : (G'.induce Sᶜ).ConnectedComponent → (G.induce Sᶜ).ConnectedComponent :=
    ConnectedComponent.map ⟨id, fun {_ _} h => h.1⟩
  have hφ_surj : Function.Surjective φ := by
    intro c
    induction c using ConnectedComponent.ind with | _ x =>
    exact ⟨(G'.induce Sᶜ).connectedComponentMk x, rfl⟩
  have hvw_compl : v ∈ Sᶜ ∧ w ∈ Sᶜ := by
    by_contra hmem
    have heq_ind : G'.induce Sᶜ = G.induce Sᶜ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [comap_adj, G', deleteEdges_adj,
        Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro _ he
      have : (a = v ∧ b = w) ∨ (a = w ∧ b = v) := by simpa [Sym2.eq_iff] using he
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmem ⟨ha, hb⟩
      · exact hmem ⟨hb, ha⟩
    have hnc : numComponents G' S = numComponents G S := by simp only [numComponents, heq_ind]
    rw [hnc] at hgt1 hlt
    exact not_lt.mpr (htough S hgt1) hlt
  obtain ⟨hv, hw⟩ := hvw_compl
  have hconn : (G.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := Adj.reachable hvw
  have hdisconn : ¬ (G'.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
    intro hreach
    have hφ_inj : Function.Injective φ := by
      intro c₁ c₂ heq
      induction c₁ using ConnectedComponent.ind with | _ a =>
      induction c₂ using ConnectedComponent.ind with | _ b =>
      have hab : (G.induce Sᶜ).Reachable a b := ConnectedComponent.exact heq
      apply ConnectedComponent.sound
      rcases reachable_deleteEdge_or_endpoints hv hw hab with h | ⟨ha_ep, hb_ep⟩
      · exact h
      · rcases ha_ep with hav | haw <;> rcases hb_ep with hvb | hwb
        · exact hav.trans hvb
        · exact (hav.trans hreach).trans hwb
        · exact (haw.trans hreach.symm).trans hvb
        · exact haw.trans hwb
    have hnc : numComponents G' S = numComponents G S :=
      Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
    rw [hnc] at hgt1 hlt
    exact not_lt.mpr (htough S hgt1) hlt
  have hcard : numComponents G' S = numComponents G S + 1 := by
    set c_v := (G'.induce Sᶜ).connectedComponentMk ⟨v, hv⟩
    set c_w := (G'.induce Sᶜ).connectedComponentMk ⟨w, hw⟩
    have hcvw : c_v ≠ c_w := fun h => hdisconn (ConnectedComponent.exact h)
    have hbij : Function.Bijective
        (fun c : {c : (G'.induce Sᶜ).ConnectedComponent // c ≠ c_w} => φ c.1) := by
      constructor
      · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
        apply Subtype.ext
        induction c₁ using ConnectedComponent.ind with | _ a =>
        induction c₂ using ConnectedComponent.ind with | _ b =>
        have hab : (G.induce Sᶜ).Reachable a b := ConnectedComponent.exact heq
        rcases reachable_deleteEdge_or_endpoints hv hw hab with h | ⟨ha_ep, hb_ep⟩
        · exact ConnectedComponent.sound h
        · have hav : (G'.induce Sᶜ).Reachable a ⟨v, hv⟩ := by
            rcases ha_ep with h | h
            · exact h
            · exact absurd (ConnectedComponent.sound h) hc₁
          have hvb : (G'.induce Sᶜ).Reachable ⟨v, hv⟩ b := by
            rcases hb_ep with h | h
            · exact h
            · exact absurd (ConnectedComponent.sound h.symm) hc₂
          exact ConnectedComponent.sound (hav.trans hvb)
      · intro d
        obtain ⟨c, rfl⟩ := hφ_surj d
        by_cases hcw : c = c_w
        · refine ⟨⟨c_v, hcvw⟩, ?_⟩
          rw [hcw]
          exact ConnectedComponent.sound hconn
        · exact ⟨⟨c, hcw⟩, rfl⟩
    have heq1 : Nat.card {c : (G'.induce Sᶜ).ConnectedComponent // c ≠ c_w} = numComponents G S :=
      Nat.card_congr (Equiv.ofBijective _ hbij)
    have heq2 : numComponents G' S =
        Nat.card {c : (G'.induce Sᶜ).ConnectedComponent // c ≠ c_w} + 1 := by
      have : Fintype (G'.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
      have hpos : 0 < Fintype.card (G'.induce Sᶜ).ConnectedComponent :=
        Fintype.card_pos_iff.mpr ⟨c_w⟩
      rw [numComponents, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have := Fintype.card_subtype_compl (p := fun c : (G'.induce Sᶜ).ConnectedComponent => c = c_w)
      simp only [Fintype.card_unique, ne_eq] at this ⊢
      omega
    omega
  refine ⟨S, hv, hw, hconn, hdisconn, hcard, ?_⟩
  rw [hcard] at hlt
  exact hlt

omit [Fintype V] in
/-- Every common neighbor of `v` and `w` must lie in `S` when `s(v, w)` is a bridge of `G - S`. -/
lemma common_neighbor_mem_of_bridge {G : SimpleGraph V} {S : Set V} {v w : V}
    (hv : v ∈ Sᶜ) (hw : w ∈ Sᶜ)
    (hdisconn : ¬ ((G.deleteEdges {s(v, w)}).induce Sᶜ).Reachable ⟨v, hv⟩ ⟨w, hw⟩)
    {z : V} (hzv : G.Adj v z) (hzw : G.Adj z w) : z ∈ S := by
  by_contra hz
  have h1 : ((G.deleteEdges {s(v, w)}).induce Sᶜ).Adj ⟨v, hv⟩ ⟨z, hz⟩ := by
    refine ⟨hzv, fun h => ?_⟩
    simp only [fromEdgeSet_adj, Function.Embedding.subtype_apply, Set.mem_singleton_iff,
      Sym2.eq_iff] at h
    rcases h.1 with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hzw.ne h2
    · exact hzv.ne h2.symm
  have h2 : ((G.deleteEdges {s(v, w)}).induce Sᶜ).Adj ⟨z, hz⟩ ⟨w, hw⟩ := by
    refine ⟨hzw, fun h => ?_⟩
    simp only [fromEdgeSet_adj, Function.Embedding.subtype_apply, Set.mem_singleton_iff,
      Sym2.eq_iff] at h
    rcases h.1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hzv.ne h1.symm
    · exact hzw.ne h1
  exact hdisconn (h1.reachable.trans h2.reachable)

omit [Fintype V] in
/-- Removing a subset `A ⊆ S` whose neighbors in `Sᶜ` all lie in the component of `c₀`
    (and each `a ∈ A` has at least one neighbor in `c₀`'s component) preserves `numComponents`. -/
lemma numComponents_sdiff_eq {G : SimpleGraph V} {S A : Set V} (_hAS : A ⊆ S)
    {c₀ : (Sᶜ : Set V)}
    (h_has_nb : ∀ a ∈ A, ∃ x : (Sᶜ : Set V), (G.induce Sᶜ).Reachable c₀ x ∧ G.Adj a x.1)
    (h_only_nb : ∀ a ∈ A, ∀ y : (Sᶜ : Set V), G.Adj a y.1 → (G.induce Sᶜ).Reachable c₀ y) :
    numComponents G (S \ A) = numComponents G S := by
  classical
  have hsub : S \ A ⊆ S := Set.sdiff_subset
  let ι : (Sᶜ : Set V) → ((S \ A)ᶜ : Set V) := fun x => ⟨x.1, fun hx => x.2 (hsub hx)⟩
  let ψ : (G.induce Sᶜ).ConnectedComponent → (G.induce (S \ A)ᶜ).ConnectedComponent :=
    ConnectedComponent.map ⟨ι, fun {_ _} h => h⟩
  have hmemA : ∀ u : ((S \ A)ᶜ : Set V), u.1 ∉ Sᶜ → u.1 ∈ A := by
    intro u hu
    have h2 := u.2
    simp only [Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not] at h2 hu
    exact h2 hu
  -- Clean walk induction: every walk in G.induce (S \ A)ᶜ either stays in Sᶜ, or both endpoints satisfy InC0
  have hwalk : ∀ {a b : ((S \ A)ᶜ : Set V)}, (G.induce (S \ A)ᶜ).Walk a b →
      (∃ (ha : a.1 ∈ Sᶜ) (hb : b.1 ∈ Sᶜ), (G.induce Sᶜ).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
      ((∀ ha : a.1 ∈ Sᶜ, (G.induce Sᶜ).Reachable c₀ ⟨a.1, ha⟩) ∧
       (∀ hb : b.1 ∈ Sᶜ, (G.induce Sᶜ).Reachable c₀ ⟨b.1, hb⟩)) := by
    intro a b p
    induction p with
    | @nil x =>
      by_cases hx : x.1 ∈ Sᶜ
      · exact Or.inl ⟨hx, hx, Reachable.refl _⟩
      · exact Or.inr ⟨fun h => absurd h hx, fun h => absurd h hx⟩
    | @cons u w z huw q ih =>
      rcases ih with ⟨hw, hz, hwz⟩ | ⟨hInW, hInZ⟩
      · by_cases hu : u.1 ∈ Sᶜ
        · exact Or.inl ⟨hu, hz,
            (Adj.reachable (G := G.induce Sᶜ) (u := ⟨u.1, hu⟩) (v := ⟨w.1, hw⟩) huw).trans hwz⟩
        · right
          refine ⟨fun h => absurd h hu, fun _ => ?_⟩
          exact (h_only_nb u.1 (hmemA u hu) ⟨w.1, hw⟩ huw).trans hwz
      · right
        refine ⟨?_, hInZ⟩
        intro hu
        by_cases hw : w.1 ∈ Sᶜ
        · exact (hInW hw).trans
            (Adj.reachable (G := G.induce Sᶜ) (u := ⟨w.1, hw⟩) (v := ⟨u.1, hu⟩) huw.symm)
        · exact h_only_nb w.1 (hmemA w hw) ⟨u.1, hu⟩ huw.symm
  have hbij : Function.Bijective ψ := by
    constructor
    · intro c₁ c₂ heq
      induction c₁ using ConnectedComponent.ind with | _ x =>
      induction c₂ using ConnectedComponent.ind with | _ y =>
      obtain ⟨p⟩ := ConnectedComponent.exact heq
      apply ConnectedComponent.sound
      rcases hwalk p with ⟨_, _, hxy⟩ | ⟨hx, hy⟩
      · exact hxy
      · exact (hx x.2).symm.trans (hy y.2)
    · intro c
      induction c using ConnectedComponent.ind with | _ y =>
      by_cases hy : y.1 ∈ Sᶜ
      · refine ⟨(G.induce Sᶜ).connectedComponentMk ⟨y.1, hy⟩, ?_⟩
        exact congrArg (G.induce (S \ A)ᶜ).connectedComponentMk (Subtype.ext rfl)
      · obtain ⟨x, _, hadj⟩ := h_has_nb y.1 (hmemA y hy)
        refine ⟨(G.induce Sᶜ).connectedComponentMk x, ?_⟩
        exact ConnectedComponent.sound
          (Adj.reachable (G := G.induce (S \ A)ᶜ) (u := ι x) (v := y) hadj.symm)
  exact (Nat.card_congr (Equiv.ofBijective ψ hbij)).symm

end GraphHelpers

/-! ### Section 2: Chordal Full-Component Lemma (Dirac 1961) -/

section ChordalLemma

variable {V : Type*} [Fintype V]

/-- Helper: adjacency in `cycleGraph (m + 3)` for `m ≥ 1` (`m + 3 ≥ 4`). -/
private lemma cycleGraph_adj_iff_aux {L : ℕ} (hL : 4 ≤ L) (x y : Fin L) :
    (cycleGraph L).Adj x y ↔
      (x.val + 1 = y.val) ∨ (y.val + 1 = x.val) ∨
      (x.val = 0 ∧ y.val = L - 1) ∨ (y.val = 0 ∧ x.val = L - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [cycleGraph_adj (n := m + 2)]
  have h1 : (1 : Fin (m + 4)).val = 1 := by simp
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · rintro (h | h)
    · have hval : (x - y).val = 1 := by simpa [Fin.ext_iff, h1] using h
      rw [Fin.val_sub] at hval
      by_cases hxy : y.val ≤ x.val
      · have : (m + 4 - y.val + x.val) % (m + 4) = x.val - y.val := by
          have : m + 4 - y.val + x.val = (m + 4) + (x.val - y.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hval
        right; left; omega
      · have : (m + 4 - y.val + x.val) % (m + 4) = m + 4 + x.val - y.val := by
          have : m + 4 - y.val + x.val = m + 4 + x.val - y.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hval
        right; right; left; omega
    · have hval : (y - x).val = 1 := by simpa [Fin.ext_iff, h1] using h
      rw [Fin.val_sub] at hval
      by_cases hxy : x.val ≤ y.val
      · have : (m + 4 - x.val + y.val) % (m + 4) = y.val - x.val := by
          have : m + 4 - x.val + y.val = (m + 4) + (y.val - x.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hval
        left; omega
      · have : (m + 4 - x.val + y.val) % (m + 4) = m + 4 + y.val - x.val := by
          have : m + 4 - x.val + y.val = m + 4 + y.val - x.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hval
        right; right; right; omega
  · rintro (h | h | ⟨hx0, hyL⟩ | ⟨hy0, hxL⟩)
    · right; ext; rw [Fin.val_sub, h1]
      have : m + 4 - x.val + y.val = (m + 4) + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · left; ext; rw [Fin.val_sub, h1]
      have : m + 4 - y.val + x.val = (m + 4) + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · left; ext; rw [Fin.val_sub, h1]
      have : m + 4 - y.val + x.val = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · right; ext; rw [Fin.val_sub, h1]
      have : m + 4 - x.val + y.val = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]

/-- Helper: any walk `p` of length `≥ k` splits at vertex `p.getVert k` into prefix of length `k`
    and suffix of length `p.length - k`. -/
private lemma walk_split_at {W : Type*} {H : SimpleGraph W} {a b : W} (p : H.Walk a b) :
    ∀ k ≤ p.length,
      (∃ q₁ : H.Walk a (p.getVert k), q₁.length = k) ∧
      (∃ q₂ : H.Walk (p.getVert k) b, q₂.length = p.length - k) := by
  induction p with
  | nil =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this; exact ⟨⟨Walk.nil, rfl⟩, ⟨Walk.nil, rfl⟩⟩
  | @cons x y z hxy q ih =>
    intro k hk
    cases k with
    | zero => exact ⟨⟨Walk.nil, rfl⟩, ⟨Walk.cons hxy q, rfl⟩⟩
    | succ k' =>
      simp only [Walk.length_cons] at hk
      obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := ih k' (by omega)
      exact ⟨⟨Walk.cons hxy q₁, by simp [hq₁]⟩, ⟨q₂, by simp [hq₂]⟩⟩

/-- **Dirac's Chordal Full-Component Lemma (1961):**
    In a finite chordal graph `G`, for any clique `K` and any connected component `C` of `G - K`,
    there exists a vertex `w ∈ C` adjacent to every vertex of `K` that has a neighbor in `C`. -/
lemma exists_vertex_complete_to_nbhd {G : SimpleGraph V} (hG : G.IsChordal)
    {K : Set V} (hK : G.IsClique K) (C : (G.induce Kᶜ).ConnectedComponent) :
    ∃ w : (Kᶜ : Set V), (G.induce Kᶜ).connectedComponentMk w = C ∧
      ∀ s ∈ K, (∃ c : (Kᶜ : Set V), (G.induce Kᶜ).connectedComponentMk c = C ∧ G.Adj c.1 s) → G.Adj w.1 s := by
  classical
  let Cfin : Finset (Kᶜ : Set V) := Finset.univ.filter (fun c => (G.induce Kᶜ).connectedComponentMk c = C)
  have hCne : Cfin.Nonempty := by
    induction C using ConnectedComponent.ind with | _ c =>
    exact ⟨c, by simp [Cfin]⟩
  let S : Finset V := Finset.univ.filter (fun s =>
    s ∈ K ∧ ∃ c ∈ Cfin, G.Adj c.1 s)
  -- Pick w ∈ Cfin maximizing |(S.filter (G.Adj w.1))|
  obtain ⟨w, hwC, hwmax⟩ := Finset.exists_max_image Cfin (fun c => (S.filter (fun s => G.Adj c.1 s)).card) hCne
  have hw_mk : (G.induce Kᶜ).connectedComponentMk w = C := (Finset.mem_filter.mp hwC).2
  refine ⟨w, hw_mk, ?_⟩
  intro a haK ⟨ca, hca_mk, hca_a⟩
  by_contra hwa
  have haS : a ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨haK, ca, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca_mk⟩, hca_a⟩
  -- Existence of a walk in G.induce Kᶜ from w to a neighbor of a
  have hex : ∃ m : ℕ, ∃ (u : (Kᶜ : Set V)) (p : (G.induce Kᶜ).Walk w u), G.Adj u.1 a ∧ p.length = m := by
    have hreach : (G.induce Kᶜ).Reachable w ca :=
      ConnectedComponent.exact (hw_mk.trans hca_mk.symm)
    obtain ⟨p⟩ := hreach
    exact ⟨p.length, ca, p, hca_a, rfl⟩
  let m := Nat.find hex
  obtain ⟨u, p, hua, hplen⟩ := Nat.find_spec hex
  change p.length = m at hplen
  have hm_min : ∀ k < m, ∀ (u' : (Kᶜ : Set V)) (q : (G.induce Kᶜ).Walk w u'), G.Adj u'.1 a → q.length ≠ k := by
    intro k hk u' q hq hlen
    exact Nat.find_min hex hk ⟨u', q, hq, hlen⟩
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hplen
    cases p with
    | nil => exact hwa hua
    | cons _ _ => simp at hplen
  -- No vertex before the end of p is adjacent to a
  have hno_a : ∀ i < m, ¬ G.Adj (p.getVert i).1 a := by
    intro i hi hadj
    obtain ⟨⟨q₁, hq₁⟩, _⟩ := walk_split_at p i (by omega)
    exact hm_min i hi (p.getVert i) q₁ hadj hq₁
  -- Now by maximality of w, since u ∈ Cfin, a ∈ S.filter(Adj u) \ S.filter(Adj w),
  -- there exists b ∈ S.filter(Adj w) \ S.filter(Adj u)!
  have huC : u ∈ Cfin := by
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ConnectedComponent.sound p.reachable.symm).trans hw_mk
  have hcard_le : (S.filter (fun s => G.Adj u.1 s)).card ≤ (S.filter (fun s => G.Adj w.1 s)).card :=
    hwmax u huC
  have hex_b : ∃ b ∈ S, G.Adj w.1 b ∧ ¬ G.Adj u.1 b := by
    by_contra hno
    push Not at hno
    have hsub : S.filter (fun s => G.Adj w.1 s) ⊂ S.filter (fun s => G.Adj u.1 s) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro s hs
        simp only [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, hno s hs.1 hs.2⟩
      · intro heq
        have ha_in : a ∈ S.filter (fun s => G.Adj u.1 s) := Finset.mem_filter.mpr ⟨haS, hua⟩
        rw [← heq] at ha_in
        exact hwa (Finset.mem_filter.mp ha_in).2
    exact not_lt.mpr hcard_le (Finset.card_lt_card hsub)
  obtain ⟨b, hbS, hwb, hub⟩ := hex_b
  have hbK : b ∈ K := (Finset.mem_filter.mp hbS).2.1
  have hab_ne : a ≠ b := fun h => hwa (h ▸ hwb)
  have hab : G.Adj a b := hK haK hbK hab_ne
  -- Pick largest j < m with G.Adj (p.getVert j).1 b
  let Bidx : Finset ℕ := (Finset.range m).filter (fun i => G.Adj (p.getVert i).1 b)
  have hBne : Bidx.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hwb⟩⟩
  let j := Bidx.max' hBne
  have hj_mem : j ∈ Bidx := Finset.max'_mem Bidx hBne
  have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
  have hjb : G.Adj (p.getVert j).1 b := (Finset.mem_filter.mp hj_mem).2
  have hno_b : ∀ i, j < i → i ≤ m → ¬ G.Adj (p.getVert i).1 b := by
    intro i hji him hadj
    by_cases him' : i = m
    · subst him'; rw [← hplen, Walk.getVert_length] at hadj; exact hub hadj
    · have hiB : i ∈ Bidx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadj⟩
      have hle : i ≤ j := Finset.le_max' Bidx i hiB
      omega
  have hp_ne : ∀ i k, i < k → k ≤ m → p.getVert i ≠ p.getVert k := by
    intro i k hik hkm heq
    obtain ⟨⟨q₁, hq₁⟩, _⟩ := walk_split_at p i (by omega)
    obtain ⟨_, ⟨q₂, hq₂⟩⟩ := walk_split_at p k (by omega)
    have hq₂_ex : ∃ q₂' : (G.induce Kᶜ).Walk (p.getVert i) u, q₂'.length = p.length - k := by
      rw [heq]; exact ⟨q₂, hq₂⟩
    obtain ⟨q₂', hq₂'⟩ := hq₂_ex
    exact hm_min (q₁.append q₂').length (by rw [Walk.length_append, hq₁, hq₂']; omega) u (q₁.append q₂') hua rfl
  have hp_adj_iff : ∀ i k, i < k → k ≤ m → (G.Adj (p.getVert i).1 (p.getVert k).1 ↔ k = i + 1) := by
    intro i k hik hkm
    constructor
    · intro hadj
      by_contra hne
      have hlt2 : i + 1 < k := by omega
      obtain ⟨⟨q₁, hq₁⟩, _⟩ := walk_split_at p i (by omega)
      obtain ⟨_, ⟨q₂, hq₂⟩⟩ := walk_split_at p k (by omega)
      have hadj' : (G.induce Kᶜ).Adj (p.getVert i) (p.getVert k) := hadj
      let q_short : (G.induce Kᶜ).Walk w u := q₁.append (Walk.cons hadj' q₂)
      exact hm_min q_short.length (by dsimp [q_short]; rw [Walk.length_append, Walk.length_cons, hq₁, hq₂]; omega) u q_short hua rfl
    · rintro rfl
      exact Walk.adj_getVert_succ p (by omega)
  -- Build the induced cycle of length L = m - j + 3 ≥ 4!
  let L := m - j + 3
  have hL4 : 4 ≤ L := by omega
  let f : Fin L → V := fun idx =>
    if idx.val = 0 then a
    else if idx.val = 1 then b
    else (p.getVert (j + (idx.val - 2))).1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    ext
    dsimp [f] at hxy
    split_ifs at hxy with hx0 hy0 hy1 hx1 hy0' hy1'
    · omega
    · exact absurd hxy hab_ne
    · exact absurd (hxy ▸ haK) (p.getVert _).2
    · exact absurd hxy.symm hab_ne
    · omega
    · exact absurd (hxy ▸ hbK) (p.getVert _).2
    · exact absurd (hxy.symm ▸ haK) (p.getVert _).2
    · exact absurd (hxy.symm ▸ hbK) (p.getVert _).2
    · by_contra hne
      have hsub : p.getVert (j + (x.val - 2)) = p.getVert (j + (y.val - 2)) := Subtype.ext hxy
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hp_ne (j + (x.val - 2)) (j + (y.val - 2)) (by omega) (by omega) hsub
      · exact hp_ne (j + (y.val - 2)) (j + (x.val - 2)) (by omega) (by omega) hsub.symm
  have hf_adj : ∀ x y : Fin L, G.Adj (f x) (f y) ↔ (cycleGraph L).Adj x y := by
    intro x y
    rw [cycleGraph_adj_iff_aux hL4]
    dsimp [f]
    split_ifs with hx0 hy0 hy1 hx1 hy0' hy1'
    · simp [hx0, hy0]; omega
    · simp [hx0, hy1, hab]
    · constructor
      · intro hadj
        have hidx : j + (y.val - 2) = m := by
          by_contra hne
          exact hno_a (j + (y.val - 2)) (by omega) hadj.symm
        right; right; left; omega
      · rintro (h | h | ⟨_, hyL⟩ | ⟨_, hxL⟩) <;> try omega
        have : j + (y.val - 2) = m := by omega
        rw [this, ← hplen, Walk.getVert_length]; exact hua.symm
    · simp [hx1, hy0', hab.symm]
    · simp [hx1, hy1']
    · constructor
      · intro hadj
        have hidx : j + (y.val - 2) = j := by
          by_contra hne
          exact hno_b (j + (y.val - 2)) (by omega) (by omega) hadj.symm
        left; omega
      · rintro (h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> try omega
        have : j + (y.val - 2) = j := by omega
        rw [this]; exact hjb.symm
    · constructor
      · intro hadj
        have hidx : j + (x.val - 2) = m := by
          by_contra hne
          exact hno_a (j + (x.val - 2)) (by omega) hadj
        right; right; right; omega
      · rintro (h | h | ⟨_, _⟩ | ⟨_, hxL⟩) <;> try omega
        have : j + (x.val - 2) = m := by omega
        rw [this, ← hplen, Walk.getVert_length]; exact hua
    · constructor
      · intro hadj
        have hidx : j + (x.val - 2) = j := by
          by_contra hne
          exact hno_b (j + (x.val - 2)) (by omega) (by omega) hadj
        right; left; omega
      · rintro (h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> try omega
        have : j + (x.val - 2) = j := by omega
        rw [this]; exact hjb
    · by_cases hxy : x.val = y.val
      · constructor
        · intro hadj; exact absurd (by rw [hxy] at hadj; exact hadj) (G.loopless.irrefl _)
        · rintro (h | h | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
      · rcases lt_or_gt_of_ne hxy with hlt | hgt
        · rw [hp_adj_iff (j + (x.val - 2)) (j + (y.val - 2)) (by omega) (by omega)]
          constructor
          · intro h; left; omega
          · rintro (h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> omega
        · rw [adj_comm, hp_adj_iff (j + (y.val - 2)) (j + (x.val - 2)) (by omega) (by omega)]
          constructor
          · intro h; right; left; omega
          · rintro (h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> omega
  exact hG L hL4 ⟨⟨⟨f, hf_inj⟩, fun {x y} => hf_adj x y⟩⟩

end ChordalLemma

/-! ### Section 3: Leaf-Separator Edge Isolation Lemma (Valid for ALL `t > 1`) -/

section LeafIsolation

variable {V : Type*} [Fintype V]

/-- **Leaf-Separator Edge Isolation Lemma (for ALL `t > 1`):**
    Let `G` be a `t`-tough finite graph (`t > 1`), `R` a nonempty clique, `P` a clique disjoint
    from `R`, and `S_L ⊆ P` the set of neighbors of `R` in `P` such that:
    - `R` is complete to `S_L`,
    - every neighbor of `R` lies in `R ∪ S_L`, and
    - `P \ S_L` is nonempty.
    Then for any critical edge `e = s(v, w)` with `v, w ∈ S_L` (`v ≠ w`), letting
    `C₀ = {v, w} ∪ R` and `U_full = {z ∈ (N(v) ∪ N(w)) \ C₀ | N[z] ⊆ N[v] ∪ N[w]}`,
    we have `|U_full| + |R| < t`. -/
lemma leaf_separator_edge_isolation {G : SimpleGraph V} {t : ℝ} (ht1 : 1 < t)
    (htough : IsTough G t)
    {R P S_L : Set V}
    (hRne : R.Nonempty)
    (hP_clique : G.IsClique P)
    (hRP_disj : Disjoint R P)
    (hSL_sub : S_L ⊆ P)
    (hR_complete_SL : ∀ y ∈ R, ∀ u ∈ S_L, G.Adj y u)
    (hR_nb : ∀ y ∈ R, ∀ z : V, G.Adj y z → z ∈ R ∪ S_L)
    (hP_extra : (P \ S_L).Nonempty)
    {v w : V} (hvSL : v ∈ S_L) (hwSL : w ∈ S_L) (hvw_ne : v ≠ w)
    (hcrit : ¬ IsTough (G.deleteEdges {s(v, w)}) t) :
    let C₀ : Set V := {v, w} ∪ R
    let Nvw : Set V := {z : V | z = v ∨ z = w ∨ G.Adj v z ∨ G.Adj w z}
    let Ufull : Set V := {z ∈ Nvw \ C₀ | ∀ y : V, G.Adj z y → y ∈ Nvw}
    (Ufull.ncard : ℝ) + (R.ncard : ℝ) < t := by
  classical
  intro C₀ Nvw Ufull
  have hvw : G.Adj v w := hP_clique (hSL_sub hvSL) (hSL_sub hwSL) hvw_ne
  -- Step 1: |S_L| ≥ 2t (since S_L separates R from P \ S_L)
  have hSL_card : 2 * t ≤ (S_L.ncard : ℝ) := by
    obtain ⟨y₀, hy₀⟩ := hRne
    obtain ⟨p₀, hp₀P, hp₀SL⟩ := hP_extra
    have hy₀_c : y₀ ∈ S_Lᶜ := fun h => Set.disjoint_left.mp hRP_disj hy₀ (hSL_sub h)
    have hp₀_c : p₀ ∈ S_Lᶜ := hp₀SL
    have hnot_reach : ¬ (G.induce S_Lᶜ).Reachable ⟨y₀, hy₀_c⟩ ⟨p₀, hp₀_c⟩ := by
      intro ⟨q⟩
      have hstay : ∀ {a b : (S_Lᶜ : Set V)}, (G.induce S_Lᶜ).Walk a b → a.1 ∈ R → b.1 ∈ R := by
        intro a b q' ha
        induction q' with
        | nil => exact ha
        | @cons x y z hxy _ ih =>
          have hy_mem := hR_nb x.1 ha y.1 hxy
          rcases hy_mem with hyR | hySL
          · exact ih hyR
          · exact absurd hySL y.2
      have hp₀R : p₀ ∈ R := hstay q hy₀
      exact Set.disjoint_left.mp hRP_disj hp₀R hp₀P
    have h2 : 2 ≤ numComponents G S_L := two_le_numComponents_of_not_reachable hnot_reach
    have hle := htough S_L (by omega)
    have h2' : (2 : ℝ) ≤ (numComponents G S_L : ℝ) := by exact_mod_cast h2
    nlinarith
  -- Step 2: Bridge witness S for e = s(v, w)
  obtain ⟨S, hvS, hwS, hconn, hdisconn, hcard_del, hS_lt⟩ :=
    deleteEdge_bridge_witness hvw htough hcrit
  -- Common neighbors of v, w lie in S: in particular R, S_L \ {v,w}, and P \ S_L lie in S!
  have hR_sub_S : R ⊆ S := fun y hy =>
    common_neighbor_mem_of_bridge hvS hwS hdisconn (hR_complete_SL y hy v hvSL).symm
      (hR_complete_SL y hy w hwSL)
  have hP_sub_S : P \ {v, w} ⊆ S := by
    intro p ⟨hpP, hpvw⟩
    have hpv : p ≠ v := fun h => hpvw (Or.inl h)
    have hpw : p ≠ w := fun h => hpvw (Or.inr h)
    exact common_neighbor_mem_of_bridge hvS hwS hdisconn
      (hP_clique (hSL_sub hvSL) hpP hpv.symm) (hP_clique hpP (hSL_sub hwSL) hpw)
  -- |S| ≥ |S_L| ≥ 2t, hence k = numComponents G S ≥ 2!
  have hS_ge_SL : S_L.ncard ≤ S.ncard := by
    obtain ⟨y₀, hy₀⟩ := hRne
    obtain ⟨p₀, hp₀P, hp₀SL⟩ := hP_extra
    have h1 : (S_L \ {v, w}) ∪ {y₀, p₀} ⊆ S := by
      rintro z (⟨hzSL, hzvw⟩ | (rfl | rfl))
      · exact hP_sub_S ⟨hSL_sub hzSL, hzvw⟩
      · exact hR_sub_S hy₀
      · refine hP_sub_S ⟨hp₀P, ?_⟩
        rintro (rfl | rfl)
        · exact hp₀SL hvSL
        · exact hp₀SL hwSL
    have hdisj : Disjoint (S_L \ {v, w}) {y₀, p₀} := by
      rw [Set.disjoint_left]
      rintro z ⟨hzSL, _⟩ (rfl | rfl)
      · exact Set.disjoint_left.mp hRP_disj hy₀ (hSL_sub hzSL)
      · exact hp₀SL hzSL
    have hy₀p₀ : y₀ ≠ p₀ := fun h => Set.disjoint_left.mp hRP_disj hy₀ (h ▸ hp₀P)
    have hcard_le := Set.ncard_le_ncard h1 (Set.toFinite S)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_pair hy₀p₀] at hcard_le
    have hsub_vw : {v, w} ⊆ S_L := by rintro z (rfl | rfl); exact hvSL; exact hwSL
    have hdiff := Set.ncard_sdiff hsub_vw (Set.toFinite _)
    rw [Set.ncard_pair hvw_ne] at hdiff
    omega
  set k := numComponents G S
  have hk2 : 2 ≤ k := by
    have h2t : 2 * t ≤ (S.ncard : ℝ) := le_trans hSL_card (by exact_mod_cast hS_ge_SL)
    have hk_gt1 : (2 : ℝ) < (k + 1 : ℕ) := by
      have : t * 2 < t * (k + 1 : ℕ) := by linarith
      nlinarith
    have : 2 < k + 1 := by exact_mod_cast hk_gt1
    omega
  -- Step 3: Remove R from S: S' = S \ R has numComponents G S' = k
  set S' := S \ R
  have hS'_nc : numComponents G S' = k := by
    refine numComponents_sdiff_eq hR_sub_S (c₀ := ⟨v, hvS⟩) ?_ ?_
    · intro y hy
      exact ⟨⟨v, hvS⟩, Reachable.refl _, hR_complete_SL y hy v hvSL⟩
    · intro y hy z hadj
      have hz_mem := hR_nb y hy z.1 hadj
      rcases hz_mem with hzR | hzSL
      · exact absurd (hR_sub_S hzR) z.2
      · by_cases hzv : z.1 = v
        · have heq : (⟨v, hvS⟩ : (Sᶜ : Set V)) = z := Subtype.ext hzv.symm
          rw [← heq]
        · by_cases hzw : z.1 = w
          · have heq : (⟨w, hwS⟩ : (Sᶜ : Set V)) = z := Subtype.ext hzw.symm
            rw [← heq]; exact hconn
          · refine absurd (hP_sub_S ⟨hSL_sub hzSL, ?_⟩) z.2
            rintro (rfl | rfl)
            · exact hzv rfl
            · exact hzw rfl
  -- Step 4: Bridge-endpoint isolation: in G' - S, the v-component is {v} and the w-component is {w}
  set G' := G.deleteEdges {s(v, w)}
  have h_iso_v : ∀ z : (Sᶜ : Set V), (G'.induce Sᶜ).Reachable ⟨v, hvS⟩ z → z.1 = v := by
    intro z hzv
    by_contra hzne
    -- Consider S_v = S' ∪ {v}: |S_v| = |S| - |R| + 1 ≤ |S| < t * (k + 1), yet numComponents G S_v ≥ k + 1!
    set S_v := insert v S'
    have hvS' : v ∉ S' := fun h => hvS h.1
    have hSv_card : S_v.ncard + R.ncard = S.ncard + 1 := by
      rw [Set.ncard_insert_of_notMem hvS' (Set.toFinite S')]
      have hdiffR : S'.ncard = S.ncard - R.ncard := Set.ncard_sdiff hR_sub_S (Set.toFinite _)
      have hR_le : R.ncard ≤ S.ncard := Set.ncard_le_ncard hR_sub_S (Set.toFinite S)
      omega
    have hR_pos : 1 ≤ R.ncard := (Set.ncard_pos (Set.toFinite R)).mpr hRne
    have hSv_lt : (S_v.ncard : ℝ) < t * (k + 1 : ℕ) := by
      have : S_v.ncard ≤ S.ncard := by omega
      exact lt_of_le_of_lt (by exact_mod_cast this) hS_lt
    -- Show k + 1 ≤ numComponents G S_v via an injection Option ((G.induce Sᶜ).ConnectedComponent) → (G.induce S_vᶜ).ConnectedComponent
    have hSv_sub : S_v ⊆ insert v S := Set.insert_subset_insert Set.sdiff_subset
    have hw_Sv : w ∈ S_vᶜ := by
      simp only [Set.mem_compl_iff, S_v, Set.mem_insert_iff, not_or]
      exact ⟨hvw_ne.symm, fun h => hwS h.1⟩
    have hz_Sv : z.1 ∈ S_vᶜ := by
      simp only [Set.mem_compl_iff, S_v, Set.mem_insert_iff, not_or]
      exact ⟨hzne, fun h => z.2 h.1⟩
    -- Key walk lemma in G.induce S_vᶜ:
    -- Partition S_vᶜ into: (1) {a ∈ Sᶜ | Reachable_{G'-S} v a} (contains z, NOT w!),
    --                      (2) R ∪ {a ∈ Sᶜ | Reachable_{G'-S} w a} (contains w and R!),
    --                      (3) other components D ≠ C_1 of G - S!
    -- No edge in G.induce S_vᶜ crosses between these classes!
    let cls : (S_vᶜ : Set V) → Option (G.induce Sᶜ).ConnectedComponent := fun a =>
      if haS : a.1 ∈ Sᶜ then
        if (G'.induce Sᶜ).Reachable ⟨v, hvS⟩ ⟨a.1, haS⟩ then none
        else some ((G.induce Sᶜ).connectedComponentMk ⟨a.1, haS⟩)
      else
        some ((G.induce Sᶜ).connectedComponentMk ⟨w, hwS⟩)
    have hcls_adj : ∀ a b : (S_vᶜ : Set V), (G.induce S_vᶜ).Adj a b → cls a = cls b := by
      intro a b hab
      have hav : a.1 ≠ v := fun h => a.2 (by simp [S_v, h])
      have hbv : b.1 ≠ v := fun h => b.2 (by simp [S_v, h])
      have haR : a.1 ∉ Sᶜ → a.1 ∈ R := by
        intro h; have := a.2
        simp only [Set.mem_compl_iff, S_v, Set.mem_insert_iff, S', Set.mem_sdiff, not_or, not_and, not_not] at this h
        exact this.2 h
      have hbR : b.1 ∉ Sᶜ → b.1 ∈ R := by
        intro h; have := b.2
        simp only [Set.mem_compl_iff, S_v, Set.mem_insert_iff, S', Set.mem_sdiff, not_or, not_and, not_not] at this h
        exact this.2 h
      dsimp only [cls]
      by_cases haS : a.1 ∈ Sᶜ <;> by_cases hbS : b.1 ∈ Sᶜ
      · simp only [haS, hbS, ↓reduceDIte]
        have hab' : (G'.induce Sᶜ).Adj ⟨a.1, haS⟩ ⟨b.1, hbS⟩ := by
          refine ⟨hab, fun h => ?_⟩
          simp only [fromEdgeSet_adj, Function.Embedding.subtype_apply, Set.mem_singleton_iff,
            Sym2.eq_iff] at h
          rcases h.1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hav h1
          · exact hbv h2
        by_cases hrv_a : (G'.induce Sᶜ).Reachable ⟨v, hvS⟩ ⟨a.1, haS⟩
        · have hrv_b : (G'.induce Sᶜ).Reachable ⟨v, hvS⟩ ⟨b.1, hbS⟩ := hrv_a.trans hab'.reachable
          simp only [hrv_a, hrv_b, ↓reduceIte]
        · have hrv_b : ¬ (G'.induce Sᶜ).Reachable ⟨v, hvS⟩ ⟨b.1, hbS⟩ :=
            fun h => hrv_a (h.trans hab'.symm.reachable)
          simp only [hrv_a, hrv_b, ↓reduceIte]
          congr 1
          exact ConnectedComponent.sound (Adj.reachable (G := G.induce Sᶜ) (u := ⟨a.1, haS⟩) (v := ⟨b.1, hbS⟩) hab)
      · simp only [haS, hbS, ↓reduceDIte]
        have ha_mem := hR_nb b.1 (hbR hbS) a.1 hab.symm
        rcases ha_mem with haR' | haSL
        · exact absurd (hR_sub_S haR') haS
        · have haw : a.1 = w := by
            by_contra hne
            refine haS (hP_sub_S ⟨hSL_sub haSL, ?_⟩)
            rintro (h1 | h2); exact hav h1; exact hne h2
          have heq : (⟨a.1, haS⟩ : (Sᶜ : Set V)) = ⟨w, hwS⟩ := Subtype.ext haw
          rw [heq]
          simp only [hdisconn, ↓reduceIte]
      · simp only [haS, hbS, ↓reduceDIte]
        have hb_mem := hR_nb a.1 (haR haS) b.1 hab
        rcases hb_mem with hbR' | hbSL
        · exact absurd (hR_sub_S hbR') hbS
        · have hbw : b.1 = w := by
            by_contra hne
            refine hbS (hP_sub_S ⟨hSL_sub hbSL, ?_⟩)
            rintro (h1 | h2); exact hbv h1; exact hne h2
          have heq : (⟨b.1, hbS⟩ : (Sᶜ : Set V)) = ⟨w, hwS⟩ := Subtype.ext hbw
          rw [heq]
          simp only [hdisconn, ↓reduceIte]
      · simp only [haS, hbS, ↓reduceDIte]
    let F : (G.induce S_vᶜ).ConnectedComponent → Option (G.induce Sᶜ).ConnectedComponent :=
      ConnectedComponent.lift cls (fun _ _ q hp => by
        clear hp
        induction q with
        | nil => rfl
        | cons h _ ih => exact (hcls_adj _ _ h).trans ih)
    have hF_surj : Function.Surjective F := by
      rintro (_ | c)
      · refine ⟨(G.induce S_vᶜ).connectedComponentMk ⟨z.1, hz_Sv⟩, ?_⟩
        change cls ⟨z.1, hz_Sv⟩ = none
        simp only [cls, z.2, ↓reduceDIte, hzv, ↓reduceIte]
      · by_cases hc : c = (G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩
        · refine ⟨(G.induce S_vᶜ).connectedComponentMk ⟨w, hw_Sv⟩, ?_⟩
          change cls ⟨w, hw_Sv⟩ = some c
          simp only [cls, hwS, ↓reduceDIte, hdisconn, ↓reduceIte, hc]
          exact congrArg some (ConnectedComponent.sound hconn.symm)
        · induction c using ConnectedComponent.ind with | _ a =>
          have ha_not_rv : ¬ (G'.induce Sᶜ).Reachable ⟨v, hvS⟩ a := by
            intro h
            let hom : (G'.induce Sᶜ) →g (G.induce Sᶜ) := ⟨id, fun {_ _} e => e.1⟩
            have hG : (G.induce Sᶜ).Reachable ⟨v, hvS⟩ a := h.map hom
            exact hc (ConnectedComponent.sound hG.symm)
          have ha_Sv : a.1 ∈ S_vᶜ := by
            simp only [Set.mem_compl_iff, S_v, Set.mem_insert_iff, not_or]
            refine ⟨fun h => ?_, fun h => a.2 h.1⟩
            have heq : (⟨v, hvS⟩ : (Sᶜ : Set V)) = a := Subtype.ext h.symm
            exact ha_not_rv (heq ▸ Reachable.refl _)
          refine ⟨(G.induce S_vᶜ).connectedComponentMk ⟨a.1, ha_Sv⟩, ?_⟩
          change cls ⟨a.1, ha_Sv⟩ = some ((G.induce Sᶜ).connectedComponentMk a)
          simp only [cls, a.2, ↓reduceDIte, ha_not_rv, ↓reduceIte]
    have hle_card : k + 1 ≤ numComponents G S_v := by
      have h1 := Nat.card_le_card_of_surjective F hF_surj
      have : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at h1
      exact h1
    have hSv_tough := htough S_v (by omega)
    have hle_r : (k + 1 : ℕ) ≤ (numComponents G S_v : ℝ) := by exact_mod_cast hle_card
    nlinarith
  -- Symmetrically, in G' - S, the w-component is {w}!
  have h_iso_w : ∀ z : (Sᶜ : Set V), (G'.induce Sᶜ).Reachable ⟨w, hwS⟩ z → z.1 = w := by
    intro z hzw
    -- Swap v and w using symmetry!
    by_contra hzne
    set S_w := insert w S'
    have hwS' : w ∉ S' := fun h => hwS h.1
    have hSw_card : S_w.ncard + R.ncard = S.ncard + 1 := by
      rw [Set.ncard_insert_of_notMem hwS' (Set.toFinite S')]
      have hdiffR : S'.ncard = S.ncard - R.ncard := Set.ncard_sdiff hR_sub_S (Set.toFinite _)
      have hR_le : R.ncard ≤ S.ncard := Set.ncard_le_ncard hR_sub_S (Set.toFinite S)
      omega
    have hR_pos : 1 ≤ R.ncard := (Set.ncard_pos (Set.toFinite R)).mpr hRne
    have hSw_lt : (S_w.ncard : ℝ) < t * (k + 1 : ℕ) := by
      have : S_w.ncard ≤ S.ncard := by omega
      exact lt_of_le_of_lt (by exact_mod_cast this) hS_lt
    have hv_Sw : v ∈ S_wᶜ := by
      simp only [Set.mem_compl_iff, S_w, Set.mem_insert_iff, not_or]
      exact ⟨hvw_ne, fun h => hvS h.1⟩
    have hz_Sw : z.1 ∈ S_wᶜ := by
      simp only [Set.mem_compl_iff, S_w, Set.mem_insert_iff, not_or]
      exact ⟨hzne, fun h => z.2 h.1⟩
    let cls : (S_wᶜ : Set V) → Option (G.induce Sᶜ).ConnectedComponent := fun a =>
      if haS : a.1 ∈ Sᶜ then
        if (G'.induce Sᶜ).Reachable ⟨w, hwS⟩ ⟨a.1, haS⟩ then none
        else some ((G.induce Sᶜ).connectedComponentMk ⟨a.1, haS⟩)
      else
        some ((G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩)
    have hcls_adj : ∀ a b : (S_wᶜ : Set V), (G.induce S_wᶜ).Adj a b → cls a = cls b := by
      intro a b hab
      have haw : a.1 ≠ w := fun h => a.2 (by simp [S_w, h])
      have hbw : b.1 ≠ w := fun h => b.2 (by simp [S_w, h])
      have haR : a.1 ∉ Sᶜ → a.1 ∈ R := by
        intro h; have := a.2
        simp only [Set.mem_compl_iff, S_w, Set.mem_insert_iff, S', Set.mem_sdiff, not_or, not_and, not_not] at this h
        exact this.2 h
      have hbR : b.1 ∉ Sᶜ → b.1 ∈ R := by
        intro h; have := b.2
        simp only [Set.mem_compl_iff, S_w, Set.mem_insert_iff, S', Set.mem_sdiff, not_or, not_and, not_not] at this h
        exact this.2 h
      dsimp only [cls]
      have hdisconn' : ¬ (G'.induce Sᶜ).Reachable ⟨w, hwS⟩ ⟨v, hvS⟩ :=
        fun h => hdisconn h.symm
      by_cases haS : a.1 ∈ Sᶜ <;> by_cases hbS : b.1 ∈ Sᶜ
      · simp only [haS, hbS, ↓reduceDIte]
        have hab' : (G'.induce Sᶜ).Adj ⟨a.1, haS⟩ ⟨b.1, hbS⟩ := by
          refine ⟨hab, fun h => ?_⟩
          simp only [fromEdgeSet_adj, Function.Embedding.subtype_apply, Set.mem_singleton_iff,
            Sym2.eq_iff] at h
          rcases h.1 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hbw h2
          · exact haw h1
        by_cases hrw_a : (G'.induce Sᶜ).Reachable ⟨w, hwS⟩ ⟨a.1, haS⟩
        · have hrw_b : (G'.induce Sᶜ).Reachable ⟨w, hwS⟩ ⟨b.1, hbS⟩ := hrw_a.trans hab'.reachable
          simp only [hrw_a, hrw_b, ↓reduceIte]
        · have hrw_b : ¬ (G'.induce Sᶜ).Reachable ⟨w, hwS⟩ ⟨b.1, hbS⟩ :=
            fun h => hrw_a (h.trans hab'.symm.reachable)
          simp only [hrw_a, hrw_b, ↓reduceIte]
          congr 1
          exact ConnectedComponent.sound (Adj.reachable (G := G.induce Sᶜ) (u := ⟨a.1, haS⟩) (v := ⟨b.1, hbS⟩) hab)
      · simp only [haS, hbS, ↓reduceDIte]
        have ha_mem := hR_nb b.1 (hbR hbS) a.1 hab.symm
        rcases ha_mem with haR' | haSL
        · exact absurd (hR_sub_S haR') haS
        · have hav : a.1 = v := by
            by_contra hne
            refine haS (hP_sub_S ⟨hSL_sub haSL, ?_⟩)
            rintro (h1 | h2); exact hne h1; exact haw h2
          have heq : (⟨a.1, haS⟩ : (Sᶜ : Set V)) = ⟨v, hvS⟩ := Subtype.ext hav
          rw [heq]
          simp only [hdisconn', ↓reduceIte]
      · simp only [haS, hbS, ↓reduceDIte]
        have hb_mem := hR_nb a.1 (haR haS) b.1 hab
        rcases hb_mem with hbR' | hbSL
        · exact absurd (hR_sub_S hbR') hbS
        · have hbv : b.1 = v := by
            by_contra hne
            refine hbS (hP_sub_S ⟨hSL_sub hbSL, ?_⟩)
            rintro (h1 | h2); exact hne h1; exact hbw h2
          have heq : (⟨b.1, hbS⟩ : (Sᶜ : Set V)) = ⟨v, hvS⟩ := Subtype.ext hbv
          rw [heq]
          simp only [hdisconn', ↓reduceIte]
      · simp only [haS, hbS, ↓reduceDIte]
    let F : (G.induce S_wᶜ).ConnectedComponent → Option (G.induce Sᶜ).ConnectedComponent :=
      ConnectedComponent.lift cls (fun _ _ q hp => by
        clear hp
        induction q with
        | nil => rfl
        | cons h _ ih => exact (hcls_adj _ _ h).trans ih)
    have hF_surj : Function.Surjective F := by
      have hdisconn' : ¬ (G'.induce Sᶜ).Reachable ⟨w, hwS⟩ ⟨v, hvS⟩ :=
        fun h => hdisconn h.symm
      rintro (_ | c)
      · refine ⟨(G.induce S_wᶜ).connectedComponentMk ⟨z.1, hz_Sw⟩, ?_⟩
        change cls ⟨z.1, hz_Sw⟩ = none
        simp only [cls, z.2, ↓reduceDIte, hzw, ↓reduceIte]
      · by_cases hc : c = (G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩
        · refine ⟨(G.induce S_wᶜ).connectedComponentMk ⟨v, hv_Sw⟩, ?_⟩
          change cls ⟨v, hv_Sw⟩ = some c
          simp only [cls, hvS, ↓reduceDIte, hdisconn', ↓reduceIte, hc]
        · induction c using ConnectedComponent.ind with | _ a =>
          have ha_not_rw : ¬ (G'.induce Sᶜ).Reachable ⟨w, hwS⟩ a := by
            intro h
            let hom : (G'.induce Sᶜ) →g (G.induce Sᶜ) := ⟨id, fun {_ _} e => e.1⟩
            have hG : (G.induce Sᶜ).Reachable ⟨v, hvS⟩ a :=
              hconn.trans (h.map hom)
            exact hc (ConnectedComponent.sound hG.symm)
          have ha_Sw : a.1 ∈ S_wᶜ := by
            simp only [Set.mem_compl_iff, S_w, Set.mem_insert_iff, not_or]
            refine ⟨fun h => ?_, fun h => a.2 h.1⟩
            have heq : (⟨w, hwS⟩ : (Sᶜ : Set V)) = a := Subtype.ext h.symm
            exact ha_not_rw (heq ▸ Reachable.refl _)
          refine ⟨(G.induce S_wᶜ).connectedComponentMk ⟨a.1, ha_Sw⟩, ?_⟩
          change cls ⟨a.1, ha_Sw⟩ = some ((G.induce Sᶜ).connectedComponentMk a)
          simp only [cls, a.2, ↓reduceDIte, ha_not_rw, ↓reduceIte]
    have hle_card : k + 1 ≤ numComponents G S_w := by
      have h1 := Nat.card_le_card_of_surjective F hF_surj
      have : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at h1
      exact h1
    have hSw_tough := htough S_w (by omega)
    have hle_r : (k + 1 : ℕ) ≤ (numComponents G S_w : ℝ) := by exact_mod_cast hle_card
    nlinarith
  -- Step 5: Therefore Nvw \ {v, w} ⊆ S, and Ufull ⊆ S' = S \ R!
  have hNvw_sub_S : ∀ z ∈ Nvw, z ≠ v → z ≠ w → z ∈ S := by
    intro z hz hzv hzw
    by_contra hzS
    rcases hz with rfl | rfl | hadjv | hadjw
    · exact hzv rfl
    · exact hzw rfl
    · have hadj' : (G'.induce Sᶜ).Adj ⟨v, hvS⟩ ⟨z, hzS⟩ := by
        refine ⟨hadjv, fun h => ?_⟩
        simp only [fromEdgeSet_adj, Function.Embedding.subtype_apply, Set.mem_singleton_iff,
          Sym2.eq_iff] at h
        rcases h.1 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hzw h2
        · exact hzv h2
      exact hzv (h_iso_v ⟨z, hzS⟩ hadj'.reachable)
    · have hadj' : (G'.induce Sᶜ).Adj ⟨w, hwS⟩ ⟨z, hzS⟩ := by
        refine ⟨hadjw, fun h => ?_⟩
        simp only [fromEdgeSet_adj, Function.Embedding.subtype_apply, Set.mem_singleton_iff,
          Sym2.eq_iff] at h
        rcases h.1 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hzw h2
        · exact hzv h2
      exact hzw (h_iso_w ⟨z, hzS⟩ hadj'.reachable)
  have hU_sub_S' : Ufull ⊆ S' := by
    intro z ⟨⟨hzN, hzC0⟩, _⟩
    have hzv : z ≠ v := fun h => hzC0 (Or.inl (Or.inl h))
    have hzw : z ≠ w := fun h => hzC0 (Or.inl (Or.inr h))
    have hzR : z ∉ R := fun h => hzC0 (Or.inr h)
    exact ⟨hNvw_sub_S z hzN hzv hzw, hzR⟩
  -- Step 6: Remove Ufull ∪ R from S: numComponents G (S \ (Ufull ∪ R)) = k!
  have hU_disj_R : Disjoint Ufull R :=
    Set.disjoint_left.mpr (fun z hzU hzR => hzU.1.2 (Or.inr hzR))
  have hUR_sub_S : Ufull ∪ R ⊆ S :=
    Set.union_subset (hU_sub_S'.trans Set.sdiff_subset) hR_sub_S
  have hS''_nc : numComponents G (S \ (Ufull ∪ R)) = k := by
    refine numComponents_sdiff_eq hUR_sub_S (c₀ := ⟨v, hvS⟩) ?_ ?_
    · rintro z (hzU | hzR)
      · rcases hzU.1.1 with rfl | rfl | hadjv | hadjw
        · exact absurd (Or.inl (Or.inl rfl)) hzU.1.2
        · exact absurd (Or.inl (Or.inr rfl)) hzU.1.2
        · exact ⟨⟨v, hvS⟩, Reachable.refl _, hadjv.symm⟩
        · exact ⟨⟨w, hwS⟩, hconn, hadjw.symm⟩
      · exact ⟨⟨v, hvS⟩, Reachable.refl _, hR_complete_SL z hzR v hvSL⟩
    · rintro z (hzU | hzR) y hadj
      · have hyN : y.1 ∈ Nvw := hzU.2 y.1 hadj
        by_cases hyv : y.1 = v
        · have heq : (⟨v, hvS⟩ : (Sᶜ : Set V)) = y := Subtype.ext hyv.symm
          rw [← heq]
        · by_cases hyw : y.1 = w
          · have heq : (⟨w, hwS⟩ : (Sᶜ : Set V)) = y := Subtype.ext hyw.symm
            rw [← heq]; exact hconn
          · exact absurd (hNvw_sub_S y.1 hyN hyv hyw) y.2
      · rcases hR_nb z hzR y.1 hadj with hyR | hySL
        · exact absurd (hR_sub_S hyR) y.2
        · by_cases hyv : y.1 = v
          · have heq : (⟨v, hvS⟩ : (Sᶜ : Set V)) = y := Subtype.ext hyv.symm
            rw [← heq]
          · by_cases hyw : y.1 = w
            · have heq : (⟨w, hwS⟩ : (Sᶜ : Set V)) = y := Subtype.ext hyw.symm
              rw [← heq]; exact hconn
            · refine absurd (hP_sub_S ⟨hSL_sub hySL, ?_⟩) y.2
              rintro (h1 | h2); exact hyv h1; exact hyw h2
  have hS''_tough := htough (S \ (Ufull ∪ R)) (by rw [hS''_nc]; omega)
  rw [hS''_nc] at hS''_tough
  have hdiff_card := Set.ncard_sdiff hUR_sub_S (Set.toFinite _)
  have hunion_card := Set.ncard_union_eq hU_disj_R (Set.toFinite Ufull) (Set.toFinite R)
  have hUR_le : (Ufull ∪ R).ncard ≤ S.ncard := Set.ncard_le_ncard hUR_sub_S (Set.toFinite S)
  have hcast : ((S \ (Ufull ∪ R)).ncard : ℝ) + (Ufull.ncard : ℝ) + (R.ncard : ℝ) = (S.ncard : ℝ) := by
    have : (S \ (Ufull ∪ R)).ncard + Ufull.ncard + R.ncard = S.ncard := by omega
    exact_mod_cast this
  push_cast at hS_lt
  linarith

end LeafIsolation

/-! ### Section 4: Minimal Non-Clique Component Dichotomy & Main Theorem (`1 < t ≤ 2`) -/

section MainProof

variable {V : Type*} [Fintype V]

/-- Every clique in a finite graph extends to a maximal clique. -/
lemma exists_maximal_clique_superset {G : SimpleGraph V} {A : Set V} (hA : G.IsClique A) :
    ∃ K : Finset V, A ⊆ (K : Set V) ∧ G.IsClique (K : Set V) ∧
      ∀ z : V, z ∉ (K : Set V) → ¬ G.IsClique (insert z (K : Set V)) := by
  classical
  let F : Finset (Finset V) := Finset.univ.filter (fun s => A ⊆ (s : Set V) ∧ G.IsClique (s : Set V))
  have hFne : F.Nonempty := ⟨A.toFinset, by simp [F, hA]⟩
  obtain ⟨Kfin, hKmem, hKmax⟩ := Finset.exists_max_image F Finset.card hFne
  obtain ⟨hAK, hKc⟩ := (Finset.mem_filter.mp hKmem).2
  refine ⟨Kfin, hAK, hKc, ?_⟩
  intro z hz hinc
  have hmem' : insert z Kfin ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_insert]
    exact ⟨hAK.trans (Set.subset_insert z _), hinc⟩
  have hle := hKmax (insert z Kfin) hmem'
  rw [Finset.card_insert_of_notMem (by simpa using hz)] at hle
  omega

omit [Fintype V] in
/-- Helper: a maximal clique `P` in a non-complete graph has `Pᶜ.Nonempty`. -/
lemma compl_nonempty_of_isClique_not_complete {G : SimpleGraph V}
    {P : Set V} (hP : G.IsClique P) (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) :
    Pᶜ.Nonempty := by
  obtain ⟨u, v, huv, hna⟩ := hnc
  by_cases hu : u ∈ P
  · refine ⟨v, fun hv => hna (hP hu hv huv)⟩
  · exact ⟨u, hu⟩

/-- Helper: for a clique component `D` of `G - P` (where `P` is a maximal clique of a chordal
    graph `G`), `D` is complete to `S_D := {u ∈ P | ∃ y ∈ D, G.Adj y u}` and `P \ S_D` is nonempty! -/
lemma clique_component_properties {G : SimpleGraph V} (hG : G.IsChordal)
    {P : Set V} (hP_clq : G.IsClique P) (hP_max : ∀ z, z ∉ P → ¬ G.IsClique (insert z P))
    (C : (G.induce Pᶜ).ConnectedComponent)
    (hC_clq : G.IsClique {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C}) :
    let D : Set V := {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C}
    let S_D : Set V := {u ∈ P | ∃ y ∈ D, G.Adj y u}
    D.Nonempty ∧ Disjoint D P ∧ S_D ⊆ P ∧
    (∀ y ∈ D, ∀ z : V, G.Adj y z → z ∈ D ∪ S_D) ∧
    (P \ S_D).Nonempty := by
  intro D S_D
  have hDne : D.Nonempty := by
    induction C using ConnectedComponent.ind with | _ c =>
    exact ⟨c.1, c.2, rfl⟩
  have hDP : Disjoint D P := Set.disjoint_left.mpr (fun x ⟨hx, _⟩ hxP => hx hxP)
  have hSD_sub : S_D ⊆ P := fun _ h => h.1
  have hD_nb : ∀ y ∈ D, ∀ z : V, G.Adj y z → z ∈ D ∪ S_D := by
    rintro y ⟨hyP, hyC⟩ z hyz
    by_cases hzP : z ∈ P
    · exact Or.inr ⟨hzP, y, ⟨hyP, hyC⟩, hyz⟩
    · left
      refine ⟨hzP, ?_⟩
      exact (ConnectedComponent.sound
        (Adj.reachable (G := G.induce Pᶜ) (u := ⟨z, hzP⟩) (v := ⟨y, hyP⟩) hyz.symm)).trans hyC
  have hP_extra : (P \ S_D).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    -- Then S_D = P, so by Dirac's lemma, some w ∈ D is adjacent to ALL of P, contradicting hP_max!
    obtain ⟨w, hwC, hw_all⟩ := exists_vertex_complete_to_nbhd hG hP_clq C
    have hclq_ins : G.IsClique (insert w.1 P) := by
      intro a ha b hb hab
      rcases ha with rfl | haP <;> rcases hb with rfl | hbP
      · exact absurd rfl hab
      · have hbSD : b ∈ S_D := by
          by_contra hnot
          have : b ∈ (P \ S_D) := ⟨hbP, hnot⟩
          rw [hempty] at this; exact this
        obtain ⟨_, y, ⟨hyP, hyC⟩, hyb⟩ := hbSD
        exact hw_all b hbP ⟨⟨y, hyP⟩, hyC, hyb⟩
      · have haSD : a ∈ S_D := by
          by_contra hnot
          have : a ∈ (P \ S_D) := ⟨haP, hnot⟩
          rw [hempty] at this; exact this
        obtain ⟨_, y, ⟨hyP, hyC⟩, hya⟩ := haSD
        exact (hw_all a haP ⟨⟨y, hyP⟩, hyC, hya⟩).symm
      · exact hP_clq haP hbP hab
    exact hP_max w.1 w.2 hclq_ins
  exact ⟨hDne, hDP, hSD_sub, hD_nb, hP_extra⟩

omit [Fintype V] in
/-- If `D ∪ S_D` is a clique, then every vertex of `D` is adjacent to every vertex of `S_D`. -/
lemma clique_union_nbhd_complete {G : SimpleGraph V}
    {P : Set V} {C : (G.induce Pᶜ).ConnectedComponent}
    (hCL : G.IsClique ({x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C} ∪
                       {u ∈ P | ∃ y ∈ {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C}, G.Adj y u})) :
    let D : Set V := {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C}
    let S_D : Set V := {u ∈ P | ∃ y ∈ D, G.Adj y u}
    ∀ y ∈ D, ∀ u ∈ S_D, G.Adj y u := by
  intro D S_D y hy u hu
  have hne : y ≠ u := fun h => by
    rcases hy with ⟨hyP, _⟩
    exact hyP (h ▸ hu.1)
  exact hCL (Or.inl hy) (Or.inr hu) hne

/-- Core finisher: given a maximal clique `P`, a nonempty family of components `D_i` of `G - P`
    (all with `D_i ∪ S_{D_i}` a clique!), a chosen component `D₁`, and a vertex `u₁ ∈ S_{D₁}`
    whose neighbors ALL lie in `P ∪ ⋃ D_i`, we derive `False` from `IsMinimallyTough G t` (`1 < t ≤ 2`). -/
lemma contradiction_of_good_leaf {G : SimpleGraph V} (hG : G.IsChordal)
    {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) (hmin : IsMinimallyTough G t)
    {P : Set V} (hP_clq : G.IsClique P) (hP_max : ∀ z, z ∉ P → ¬ G.IsClique (insert z P))
    (C₁ : (G.induce Pᶜ).ConnectedComponent)
    (hC₁_clq : G.IsClique ({x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C₁} ∪
                           {u ∈ P | ∃ y ∈ {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C₁}, G.Adj y u}))
    {u₁ : V}
    (hu₁_SL : u₁ ∈ {u ∈ P | ∃ y ∈ {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C₁}, G.Adj y u})
    (hu₁_only_clq : ∀ z : V, G.Adj u₁ z → z ∈ P ∨
      ∃ C : (G.induce Pᶜ).ConnectedComponent,
        (∃ hz : z ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨z, hz⟩ = C) ∧
        G.IsClique ({x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C} ∪
                    {u ∈ P | ∃ y ∈ {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C}, G.Adj y u})) :
    False := by
  classical
  set D₁ : Set V := {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C₁}
  set S₁ : Set V := {u ∈ P | ∃ y ∈ D₁, G.Adj y u}
  have hD₁_clq : G.IsClique D₁ := hC₁_clq.subset Set.subset_union_left
  obtain ⟨hD₁_ne, hD₁_P, hS₁_sub, hD₁_nb, hP_extra⟩ :=
    clique_component_properties hG hP_clq hP_max C₁ hD₁_clq
  have hD₁_comp : ∀ y ∈ D₁, ∀ u ∈ S₁, G.Adj y u := clique_union_nbhd_complete hC₁_clq
  -- |S₁| ≥ 3 since S₁ separates D₁ from P \ S₁
  have hS₁_ge3 : 3 ≤ S₁.ncard := by
    obtain ⟨y₀, hy₀⟩ := hD₁_ne
    obtain ⟨p₀, hp₀P, hp₀S₁⟩ := hP_extra
    have hy₀_c : y₀ ∈ S₁ᶜ := fun h => Set.disjoint_left.mp hD₁_P hy₀ (hS₁_sub h)
    have hnr : ¬ (G.induce S₁ᶜ).Reachable ⟨y₀, hy₀_c⟩ ⟨p₀, hp₀S₁⟩ := by
      intro ⟨q⟩
      have hstay : ∀ {a b : (S₁ᶜ : Set V)}, (G.induce S₁ᶜ).Walk a b → a.1 ∈ D₁ → b.1 ∈ D₁ := by
        intro a b q' ha
        induction q' with
        | nil => exact ha
        | @cons x y z hxy _ ih =>
          rcases hD₁_nb x.1 ha y.1 hxy with hyD | hyS
          · exact ih hyD
          · exact absurd hyS y.2
      exact Set.disjoint_left.mp hD₁_P (hstay q hy₀) hp₀P
    have h2 := two_le_numComponents_of_not_reachable hnr
    have hle := hmin.1.1 S₁ (by omega)
    have h2r : (2 : ℝ) ≤ (numComponents G S₁ : ℝ) := by exact_mod_cast h2
    have hgt2 : (2 : ℝ) < (S₁.ncard : ℝ) := by nlinarith
    have : 2 < S₁.ncard := by exact_mod_cast hgt2
    omega
  -- Split: does u₁ have a neighbor in some OTHER component C₂ ≠ C₁ of G - P?
  by_cases hex2 : ∃ z : V, G.Adj u₁ z ∧ z ∉ P ∧ z ∉ D₁
  · -- Subcase 2a: u₁ is adjacent to z ∈ D₂ (for some clique component C₂ ≠ C₁ of G - P)!
    obtain ⟨z, hu₁z, hzP, hzD₁⟩ := hex2
    rcases hu₁_only_clq z hu₁z with hzP' | ⟨C₂, ⟨hzP', hzC₂⟩, hC₂_clq⟩
    · exact absurd hzP' hzP
    -- Pick any v ∈ S₁ \ {u₁}
    have hex_v : ∃ v ∈ S₁, v ≠ u₁ := by
      by_contra hno; push Not at hno
      have hsub : S₁ ⊆ {u₁} := fun v hv => hno v hv
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_singleton] at this; omega
    obtain ⟨v, hvS₁, hvu₁⟩ := hex_v
    have he_mem : s(u₁, v) ∈ G.edgeSet :=
      (mem_edgeSet G).mpr (hP_clq (hS₁_sub hu₁_SL) (hS₁_sub hvS₁) hvu₁.symm)
    have hlt := leaf_separator_edge_isolation ht1 hmin.1.1 hD₁_ne hP_clq hD₁_P hS₁_sub
      hD₁_comp hD₁_nb hP_extra hu₁_SL hvS₁ hvu₁.symm (hmin.2 _ he_mem)
    -- Show z ∈ Ufull(u₁, v)!
    set D₂ : Set V := {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C₂}
    set S₂ : Set V := {u ∈ P | ∃ y ∈ D₂, G.Adj y u}
    have hzD₂ : z ∈ D₂ := ⟨hzP', hzC₂⟩
    have hu₁S₂ : u₁ ∈ S₂ := ⟨hS₁_sub hu₁_SL, z, hzD₂, hu₁z.symm⟩
    have hD₂_nb : ∀ y ∈ D₂, ∀ q : V, G.Adj y q → q ∈ D₂ ∪ S₂ :=
      (clique_component_properties hG hP_clq hP_max C₂ (hC₂_clq.subset Set.subset_union_left)).2.2.2.1
    have hD₂_comp : ∀ y ∈ D₂, ∀ u ∈ S₂, G.Adj y u := clique_union_nbhd_complete hC₂_clq
    have hz_in_U : z ∈ {x ∈ {x : V | x = u₁ ∨ x = v ∨ G.Adj u₁ x ∨ G.Adj v x} \ ({u₁, v} ∪ D₁) |
        ∀ y : V, G.Adj x y → y ∈ {x : V | x = u₁ ∨ x = v ∨ G.Adj u₁ x ∨ G.Adj v x}} := by
      refine ⟨⟨Or.inr (Or.inr (Or.inl hu₁z)), ?_⟩, ?_⟩
      · rintro ((rfl | rfl) | hz1)
        · exact hzP (hS₁_sub hu₁_SL)
        · exact hzP (hS₁_sub hvS₁)
        · exact hzD₁ hz1
      · intro y hzy
        rcases hD₂_nb z hzD₂ y hzy with hyD₂ | hyS₂
        · exact Or.inr (Or.inr (Or.inl (hD₂_comp y hyD₂ u₁ hu₁S₂).symm))
        · by_cases hyu₁ : y = u₁
          · exact Or.inl hyu₁
          · exact Or.inr (Or.inr (Or.inl (hP_clq (hS₁_sub hu₁_SL) hyS₂.1 (Ne.symm hyu₁))))
    set U1 : Set V := {x ∈ {x : V | x = u₁ ∨ x = v ∨ G.Adj u₁ x ∨ G.Adj v x} \ ({u₁, v} ∪ D₁) |
        ∀ y : V, G.Adj x y → y ∈ {x : V | x = u₁ ∨ x = v ∨ G.Adj u₁ x ∨ G.Adj v x}}
    have hU_ge1 : 1 ≤ U1.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hz_in_U⟩
    have hR_ge1 : 1 ≤ D₁.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hD₁_ne
    have hU_r : (1 : ℝ) ≤ (U1.ncard : ℝ) := by exact_mod_cast hU_ge1
    have hR_r : (1 : ℝ) ≤ (D₁.ncard : ℝ) := by exact_mod_cast hR_ge1
    have hlt' : (U1.ncard : ℝ) + (D₁.ncard : ℝ) < t := hlt
    linarith
  · -- Subcase 2b: every neighbor of u₁ lies in P ∪ D₁!
    push Not at hex2
    -- Pick two distinct vertices v, w ∈ S₁ \ {u₁} (possible since |S₁| ≥ 3)
    have hcard_rest : 2 ≤ (S₁ \ {u₁}).ncard := by
      have := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hu₁_SL) (Set.toFinite _)
      rw [Set.ncard_singleton] at this; omega
    obtain ⟨v, hv_rest⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (S₁ \ {u₁}).ncard)
    have hcard_rest2 : 1 ≤ ((S₁ \ {u₁}) \ {v}).ncard := by
      have := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hv_rest) (Set.toFinite _)
      rw [Set.ncard_singleton] at this; omega
    obtain ⟨w, hw_rest, hvw_ne'⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < ((S₁ \ {u₁}) \ {v}).ncard)
    have hvw_ne : v ≠ w := Ne.symm hvw_ne'
    have hvS₁ : v ∈ S₁ := hv_rest.1
    have hvu₁ : v ≠ u₁ := hv_rest.2
    have hwS₁ : w ∈ S₁ := hw_rest.1
    have hwu₁ : w ≠ u₁ := hw_rest.2
    have he_mem : s(v, w) ∈ G.edgeSet :=
      (mem_edgeSet G).mpr (hP_clq (hS₁_sub hvS₁) (hS₁_sub hwS₁) hvw_ne)
    have hlt := leaf_separator_edge_isolation ht1 hmin.1.1 hD₁_ne hP_clq hD₁_P hS₁_sub
      hD₁_comp hD₁_nb hP_extra hvS₁ hwS₁ hvw_ne (hmin.2 _ he_mem)
    -- Show u₁ ∈ Ufull(v, w)!
    have hu₁_in_U : u₁ ∈ {x ∈ {x : V | x = v ∨ x = w ∨ G.Adj v x ∨ G.Adj w x} \ ({v, w} ∪ D₁) |
        ∀ y : V, G.Adj x y → y ∈ {x : V | x = v ∨ x = w ∨ G.Adj v x ∨ G.Adj w x}} := by
      refine ⟨⟨Or.inr (Or.inr (Or.inl (hP_clq (hS₁_sub hvS₁) (hS₁_sub hu₁_SL) hvu₁))), ?_⟩, ?_⟩
      · rintro ((rfl | rfl) | hu₁D₁)
        · exact hvu₁ rfl
        · exact hwu₁ rfl
        · exact Set.disjoint_left.mp hD₁_P hu₁D₁ (hS₁_sub hu₁_SL)
      · intro y hu₁y
        by_cases hyP : y ∈ P
        · by_cases hyv : y = v
          · exact Or.inl hyv
          · exact Or.inr (Or.inr (Or.inl (hP_clq (hS₁_sub hvS₁) hyP (Ne.symm hyv))))
        · have hyD₁ : y ∈ D₁ := hex2 y hu₁y hyP
          exact Or.inr (Or.inr (Or.inl (hD₁_comp y hyD₁ v hvS₁).symm))
    set U2 : Set V := {x ∈ {x : V | x = v ∨ x = w ∨ G.Adj v x ∨ G.Adj w x} \ ({v, w} ∪ D₁) |
        ∀ y : V, G.Adj x y → y ∈ {x : V | x = v ∨ x = w ∨ G.Adj v x ∨ G.Adj w x}}
    have hU_ge1 : 1 ≤ U2.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u₁, hu₁_in_U⟩
    have hR_ge1 : 1 ≤ D₁.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hD₁_ne
    have hU_r : (1 : ℝ) ≤ (U2.ncard : ℝ) := by exact_mod_cast hU_ge1
    have hR_r : (1 : ℝ) ≤ (D₁.ncard : ℝ) := by exact_mod_cast hR_ge1
    have hlt' : (U2.ncard : ℝ) + (D₁.ncard : ℝ) < t := hlt
    linarith

/-- Main theorem inside `MinimallyToughChordal` namespace. -/
theorem no_minimally_tough_chordal_le_two {G : SimpleGraph V} (hG : G.IsChordal)
    {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) : ¬ IsMinimallyTough G t := by
  classical
  intro hmin
  have hnc := exists_not_adj_of_hasToughness hmin.1
  -- Consider all "bad" pairs (P, C) where P is a maximal clique of G and C is a component of G - P
  -- whose closed component D ∪ S_D is NOT a clique!
  let IsMaxClq (P : Finset V) : Prop :=
    G.IsClique (P : Set V) ∧ ∀ z : V, z ∉ (P : Set V) → ¬ G.IsClique (insert z (P : Set V))
  let IsBad (P : Finset V) (D : Finset V) : Prop :=
    IsMaxClq P ∧
    ∃ C : (G.induce (P : Set V)ᶜ).ConnectedComponent,
      (D : Set V) = {x : V | ∃ hx : x ∈ (P : Set V)ᶜ,
        (G.induce (P : Set V)ᶜ).connectedComponentMk ⟨x, hx⟩ = C} ∧
      ¬ G.IsClique ((D : Set V) ∪ {u ∈ (P : Set V) | ∃ y ∈ (D : Set V), G.Adj y u})
  by_cases hexBad : ∃ (P D : Finset V), IsBad P D
  · -- Case B: Pick (P₂, D*) minimizing D*.card among all bad pairs!
    let BadFin : Finset (Finset V × Finset V) :=
      Finset.univ.filter (fun p => IsBad p.1 p.2)
    have hBne : BadFin.Nonempty := by
      obtain ⟨P, D, hPD⟩ := hexBad
      exact ⟨(P, D), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPD⟩⟩
    obtain ⟨⟨P₂, Dstar⟩, hmemB, hminB⟩ := Finset.exists_min_image BadFin (fun p => p.2.card) hBne
    obtain ⟨⟨hP₂_clq, hP₂_max⟩, Cstar, hDstar_eq, hnot_clq⟩ := (Finset.mem_filter.mp hmemB).2
    -- By Dirac's lemma, ∃ w ∈ Dstar complete to S₀ = {u ∈ P₂ | ∃ y ∈ Dstar, G.Adj y u}
    obtain ⟨w, hwC, hw_all⟩ := exists_vertex_complete_to_nbhd hG hP₂_clq Cstar
    set S₀ : Set V := {u ∈ (P₂ : Set V) | ∃ y ∈ (Dstar : Set V), G.Adj y u}
    have hS₀w_clq : G.IsClique (insert w.1 S₀) := by
      intro a ha b hb hab
      rcases ha with rfl | haS <;> rcases hb with rfl | hbS
      · exact absurd rfl hab
      · obtain ⟨hbP, y, hyD, hyb⟩ := hbS
        rw [hDstar_eq] at hyD
        obtain ⟨hyP, hyC⟩ := hyD
        exact hw_all b hbP ⟨⟨y, hyP⟩, hyC, hyb⟩
      · obtain ⟨haP, y, hyD, hya⟩ := haS
        rw [hDstar_eq] at hyD
        obtain ⟨hyP, hyC⟩ := hyD
        exact (hw_all a haP ⟨⟨y, hyP⟩, hyC, hya⟩).symm
      · exact hP₂_clq haS.1 hbS.1 hab
    -- Extend insert w.1 S₀ to a maximal clique P!
    obtain ⟨Pfin, hS₀w_sub_P, hP_clq, hP_max⟩ := exists_maximal_clique_superset hS₀w_clq
    let P : Set V := (Pfin : Set V)
    have hwP : w.1 ∈ P := hS₀w_sub_P (Set.mem_insert w.1 S₀)
    have hS₀_sub_P : S₀ ⊆ P := (Set.subset_insert w.1 S₀).trans hS₀w_sub_P
    -- Every vertex of P is in S₀ ∪ Dstar (because w ∈ Dstar is only adjacent to Dstar ∪ S₀!)
    have hP_sub : P ⊆ (Dstar : Set V) ∪ S₀ := by
      intro x hxP
      by_cases hxw : x = w.1
      · left; rw [hxw, hDstar_eq]; exact ⟨w.2, hwC⟩
      · have hwx : G.Adj w.1 x := hP_clq hwP hxP (Ne.symm hxw)
        by_cases hxP₂ : x ∈ (P₂ : Set V)
        · right; exact ⟨hxP₂, w.1, by rw [hDstar_eq]; exact ⟨w.2, hwC⟩, hwx⟩
        · left; rw [hDstar_eq]
          exact ⟨hxP₂, (ConnectedComponent.sound
            (Adj.reachable (G := G.induce (P₂ : Set V)ᶜ) (u := ⟨x, hxP₂⟩) (v := w) hwx.symm)).trans hwC⟩
    -- Since Dstar ∪ S₀ is NOT a clique while P IS a clique, there is x₀ ∈ (Dstar \ P)!
    have hex_x₀ : (Dstar : Set V) \ P ≠ ∅ := by
      intro hempty
      have hsub : (Dstar : Set V) ∪ S₀ ⊆ P := by
        rintro x (hxD | hxS)
        · by_contra hxP
          have : x ∈ (Dstar : Set V) \ P := ⟨hxD, hxP⟩
          rw [hempty] at this; exact this
        · exact hS₀_sub_P hxS
      exact hnot_clq (hP_clq.subset hsub)
    obtain ⟨x₀, hx₀D, hx₀P⟩ := Set.nonempty_iff_ne_empty.mpr hex_x₀
    -- Any component C of G - P that intersects Dstar is STRICTLY contained in Dstar (since w ∈ P ∩ Dstar)!
    have hcomp_sub_Dstar : ∀ (C : (G.induce Pᶜ).ConnectedComponent),
        (∃ x : (Pᶜ : Set V), (G.induce Pᶜ).connectedComponentMk x = C ∧ x.1 ∈ (Dstar : Set V)) →
        ({x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C} ⊂ (Dstar : Set V)) := by
      intro C ⟨c, hcC, hcD⟩
      have hsub : {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C} ⊆ (Dstar : Set V) := by
        rintro x ⟨hxP, hxC⟩
        have hreach : (G.induce Pᶜ).Reachable c ⟨x, hxP⟩ :=
          ConnectedComponent.exact (hcC.trans hxC.symm)
        obtain ⟨q⟩ := hreach
        have hstay : ∀ {a b : (Pᶜ : Set V)}, (G.induce Pᶜ).Walk a b → a.1 ∈ (Dstar : Set V) → b.1 ∈ (Dstar : Set V) := by
          intro a b q' ha
          induction q' with
          | nil => exact ha
          | @cons y z _ hyz _ ih =>
            by_cases hzP₂ : z.1 ∈ (P₂ : Set V)
            · exfalso
              have hzS₀ : z.1 ∈ S₀ := ⟨hzP₂, y.1, ha, hyz⟩
              exact z.2 (hS₀_sub_P hzS₀)
            · apply ih
              rw [hDstar_eq] at ha ⊢
              obtain ⟨hyP₂, hyC⟩ := ha
              exact ⟨hzP₂, (ConnectedComponent.sound
                (Adj.reachable (G := G.induce (P₂ : Set V)ᶜ) (u := ⟨z.1, hzP₂⟩) (v := ⟨y.1, hyP₂⟩) hyz.symm)).trans hyC⟩
        exact hstay q hcD
      refine ⟨hsub, fun hge => ?_⟩
      have hwD : w.1 ∈ (Dstar : Set V) := by rw [hDstar_eq]; exact ⟨w.2, hwC⟩
      exact (hge hwD).1 hwP
    -- By minimality of Dstar.card, EVERY component C of G - P intersecting Dstar has D_C ∪ S_C a CLIQUE!
    have hcomp_good : ∀ (C : (G.induce Pᶜ).ConnectedComponent),
        (∃ x : (Pᶜ : Set V), (G.induce Pᶜ).connectedComponentMk x = C ∧ x.1 ∈ (Dstar : Set V)) →
        G.IsClique ({x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C} ∪
                    {u ∈ P | ∃ y ∈ {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C}, G.Adj y u}) := by
      intro C hex
      by_contra hbadC
      set DC : Set V := {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C}
      have hssub : DC ⊂ (Dstar : Set V) := hcomp_sub_Dstar C hex
      have hmemC : (Pfin, DC.toFinset) ∈ BadFin := by
        simp only [BadFin, Finset.mem_filter, Finset.mem_univ, true_and, IsBad, IsMaxClq, Set.coe_toFinset]
        exact ⟨⟨hP_clq, hP_max⟩, C, rfl, hbadC⟩
      have hle := hminB (Pfin, DC.toFinset) hmemC
      dsimp at hle
      have hlt : DC.toFinset.card < Dstar.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => by simpa using hssub.1 (by simpa using hx), fun heq => hssub.2 ?_⟩
        intro x hx; have : x ∈ DC.toFinset := by rw [heq]; exact hx
        simpa using this
      omega
    -- Take C₁ = component of x₀ in G - P!
    let C₁ := (G.induce Pᶜ).connectedComponentMk ⟨x₀, hx₀P⟩
    have hC₁_good := hcomp_good C₁ ⟨⟨x₀, hx₀P⟩, rfl, hx₀D⟩
    set D₁ : Set V := {x : V | ∃ hx : x ∈ Pᶜ, (G.induce Pᶜ).connectedComponentMk ⟨x, hx⟩ = C₁}
    -- Because Dstar is connected and D₁ ⊊ Dstar, there is an edge from D₁ to Dstar \ D₁!
    -- Any such neighbor u₁ MUST lie in P ∩ Dstar (so u₁ ∈ S₁ and u₁ ∈ Dstar)!
    have hex_u₁ : ∃ u₁ ∈ P, u₁ ∈ (Dstar : Set V) ∧ ∃ y ∈ D₁, G.Adj y u₁ := by
      have hwD : w.1 ∈ (Dstar : Set V) := by rw [hDstar_eq]; exact ⟨w.2, hwC⟩
      rw [hDstar_eq] at hx₀D
      obtain ⟨hx₀P₂, hx₀C⟩ := hx₀D
      have hreach : (G.induce (P₂ : Set V)ᶜ).Reachable ⟨x₀, hx₀P₂⟩ w :=
        ConnectedComponent.exact (hx₀C.trans hwC.symm)
      obtain ⟨q⟩ := hreach
      -- Walk along q from x₀ ∈ D₁ to w ∉ D₁ (since w ∈ P); find first step leaving D₁!
      have hfind : ∀ {a b : ((P₂ : Set V)ᶜ : Set V)}, (G.induce (P₂ : Set V)ᶜ).Walk a b →
          a.1 ∈ D₁ → b.1 ∉ D₁ →
          ∃ u₁ ∈ P, u₁ ∈ (Dstar : Set V) ∧ ∃ y ∈ D₁, G.Adj y u₁ := by
        intro a b q' ha hb
        induction q' with
        | nil => exact absurd ha hb
        | @cons x y z hxy q'' ih =>
          by_cases hyD₁ : y.1 ∈ D₁
          · exact ih hyD₁ hb
          · have hyP : y.1 ∈ P := by
              by_contra hyP'
              apply hyD₁
              obtain ⟨hxP, hxC₁⟩ := ha
              refine ⟨hyP', (ConnectedComponent.sound
                (Adj.reachable (G := G.induce Pᶜ) (u := ⟨y.1, hyP'⟩) (v := ⟨x.1, hxP⟩) hxy.symm)).trans hxC₁⟩
            have hyDstar : y.1 ∈ (Dstar : Set V) := by
              have hxDstar : x.1 ∈ (Dstar : Set V) := (hcomp_sub_Dstar C₁ ⟨⟨x₀, hx₀P⟩, rfl, by rw [hDstar_eq]; exact ⟨hx₀P₂, hx₀C⟩⟩).1 ha
              rw [hDstar_eq] at hxDstar ⊢
              exact ⟨y.2, (ConnectedComponent.sound
                (Adj.reachable (G := G.induce (P₂ : Set V)ᶜ) (u := y) (v := x) hxy.symm)).trans hxDstar.2⟩
            exact ⟨y.1, hyP, hyDstar, x.1, ha, hxy⟩
      exact hfind q ⟨hx₀P, rfl⟩ (fun h => h.1 hwP)
    obtain ⟨u₁, hu₁P, hu₁Dstar, y₁, hy₁D₁, hy₁u₁⟩ := hex_u₁
    -- Every neighbor z of u₁ outside P lies in Dstar (since u₁ ∈ Dstar and S₀ ⊆ P), so its component is good!
    refine contradiction_of_good_leaf hG ht1 ht2 hmin hP_clq hP_max C₁ hC₁_good ⟨hu₁P, y₁, hy₁D₁, hy₁u₁⟩ ?_
    intro z hu₁z
    by_cases hzP : z ∈ P
    · exact Or.inl hzP
    · right
      have hzDstar : z ∈ (Dstar : Set V) := by
        by_cases hzP₂ : z ∈ (P₂ : Set V)
        · exact absurd (hS₀_sub_P ⟨hzP₂, u₁, hu₁Dstar, hu₁z⟩) hzP
        · rw [hDstar_eq] at hu₁Dstar ⊢
          exact ⟨hzP₂, (ConnectedComponent.sound
            (Adj.reachable (G := G.induce (P₂ : Set V)ᶜ) (u := ⟨z, hzP₂⟩) (v := ⟨u₁, hu₁Dstar.1⟩) hu₁z.symm)).trans hu₁Dstar.2⟩
      let Cz := (G.induce Pᶜ).connectedComponentMk ⟨z, hzP⟩
      exact ⟨Cz, ⟨hzP, rfl⟩, hcomp_good Cz ⟨⟨z, hzP⟩, rfl, hzDstar⟩⟩
  · -- Case A: NO bad pair exists! For ANY maximal clique P, EVERY component C of G - P has D_C ∪ S_C a clique!
    push Not at hexBad
    obtain ⟨Pfin, _, hP_clq, hP_max⟩ := exists_maximal_clique_superset (G := G) (A := ∅) (by simp)
    obtain ⟨x₀, hx₀P⟩ := compl_nonempty_of_isClique_not_complete hP_clq hnc
    let C₁ := (G.induce (Pfin : Set V)ᶜ).connectedComponentMk ⟨x₀, hx₀P⟩
    have hgood : ∀ C : (G.induce (Pfin : Set V)ᶜ).ConnectedComponent,
        G.IsClique ({x : V | ∃ hx : x ∈ (Pfin : Set V)ᶜ, (G.induce (Pfin : Set V)ᶜ).connectedComponentMk ⟨x, hx⟩ = C} ∪
                    {u ∈ (Pfin : Set V) | ∃ y ∈ {x : V | ∃ hx : x ∈ (Pfin : Set V)ᶜ, (G.induce (Pfin : Set V)ᶜ).connectedComponentMk ⟨x, hx⟩ = C}, G.Adj y u}) := by
      intro C
      by_contra hbad
      set DC : Set V := {x : V | ∃ hx : x ∈ (Pfin : Set V)ᶜ, (G.induce (Pfin : Set V)ᶜ).connectedComponentMk ⟨x, hx⟩ = C}
      exact hexBad Pfin DC.toFinset
        ⟨⟨hP_clq, hP_max⟩, C, by simp [DC], by simpa [DC] using hbad⟩
    have hC₁_good := hgood C₁
    set D₁ : Set V := {x : V | ∃ hx : x ∈ (Pfin : Set V)ᶜ, (G.induce (Pfin : Set V)ᶜ).connectedComponentMk ⟨x, hx⟩ = C₁}
    set S₁ : Set V := {u ∈ (Pfin : Set V) | ∃ y ∈ D₁, G.Adj y u}
    -- S₁ is nonempty (otherwise G is disconnected, contradicting t-toughness with t > 1!)
    have hS₁_ne : S₁.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hP_ne : (Pfin : Set V).Nonempty := by
        by_contra hPe
        rw [Set.not_nonempty_iff_eq_empty] at hPe
        exact hP_max x₀ (by simp [hPe]) (by simp [hPe])
      obtain ⟨p₀, hp₀P⟩ := hP_ne
      have hnr : ¬ (G.induce (∅ : Set V)ᶜ).Reachable ⟨x₀, by simp⟩ ⟨p₀, by simp⟩ := by
        intro ⟨q⟩
        have hstay : ∀ {a b : ((∅ : Set V)ᶜ : Set V)}, (G.induce (∅ : Set V)ᶜ).Walk a b → a.1 ∈ D₁ → b.1 ∈ D₁ := by
          intro a b q' ha
          induction q' with
          | nil => exact ha
          | @cons x y _ hxy _ ih =>
            have hnb := (clique_component_properties hG hP_clq hP_max C₁ (hC₁_good.subset Set.subset_union_left)).2.2.2.1
            rcases hnb x.1 ha y.1 hxy with hyD | hyS
            · exact ih hyD
            · have hyS' : y.1 ∈ S₁ := hyS
              rw [hempty] at hyS'; exact hyS'.elim
        have hp₀D₁ := hstay q ⟨hx₀P, rfl⟩
        exact hp₀D₁.1 hp₀P
      have h2 := two_le_numComponents_of_not_reachable hnr
      have hle := hmin.1.1 ∅ (by omega)
      simp only [Set.ncard_empty, Nat.cast_zero] at hle
      have h2r : (2 : ℝ) ≤ (numComponents G ∅ : ℝ) := by exact_mod_cast h2
      nlinarith
    obtain ⟨u₁, hu₁⟩ := hS₁_ne
    refine contradiction_of_good_leaf hG ht1 ht2 hmin hP_clq hP_max C₁ hC₁_good hu₁ ?_
    intro z _
    by_cases hzP : z ∈ (Pfin : Set V)
    · exact Or.inl hzP
    · exact Or.inr ⟨(G.induce (Pfin : Set V)ᶜ).connectedComponentMk ⟨z, hzP⟩, ⟨hzP, rfl⟩, hgood _⟩

end MainProof

end MinimallyToughChordal

namespace Arxiv.«2603.05100»

open SimpleGraph Mathoverflow210811

/-- No finite non-complete chordal graph is minimally $t$-tough for any $1 < t \le 2$. -/
theorem no_minimally_tough_chordal_above_one.variants.le_two :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsChordal →
      ∀ t : ℝ, 1 < t → t ≤ 2 → ¬ IsMinimallyTough G t :=
  fun _ _ _ hG _ ht1 ht2 => MinimallyToughChordal.no_minimally_tough_chordal_le_two hG ht1 ht2

end Arxiv.«2603.05100»
