module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
public import Papers.arxiv_2107_14421.Preliminaries
import Papers.arxiv_2107_14421.GraphOperations
public import PaperLib.Combinatorics.SpectralGraph.PrincipalRatio
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# General Ring Construction and Spectral Jump Bounds

This module formalizes the general symmetric ring construction $\mathrm{Ring}_{r, d, G_2}$, its
Chebyshev eigenvector ratio formula (`ringWithGadget_chebyshev_ratio`), and shared spectral-jump
and exponential Chebyshev bounds used in Section 4.1 of Yueheng Zhang's "On the principal
eigenvector of a graph" (`arXiv:2107.14421`), all under standard Lean axioms.

## Main declarations

- **General ring construction**: `ringWithGadget`, `card_ringWithGadget_vertices`, `ringLayerRep`,
  `addEdge_ringWithGadget_inr`, `ringWithGadget_connected`, `ringWithGadget_isRegularOfDegree`,
  `ringLayerPerm`, `ringLayerPerm_one`, `ringLayerPerm_mul`, `ringLayerPerm_inv`,
  `ringLayerPerm_injective`, `ringWithGadget_principalEigenvector_layer_const`, `ringReflectIso`,
  `ringWithGadget_principalEigenvector_reflect`,
  `ringWithGadget_principalEigenvector_eq_on_symmetric_layers`, `ringWithGadget_chebyshev_ratio`.
- **Shared spectral jump and exponential Chebyshev bounds**: `ringWithGadget_dist_two_inr`,
  `ringWithGadget_addEdge_lambda_gt`, `chebyshevT_gt_exp_of_lower`.
-/

public section

namespace Papers.arxiv_2107_14421

open Finset

/-! ### 1. General `Ring_{r, d, G₂}` Construction and Chebyshev Ratio -/

section RingWithGadget

/-- The general ring graph `Ring_{r, d, G₂}` formed by attaching the gadget `G₂` (at vertices
`v₁, v₂ : W`) to the two end layers `L_{-r}` (`i = 0`) and `L_r` (`i = 2 * r`) of the Cartesian
product `P_{2r+1} □ K_{d-1}`. -/
def ringWithGadget (r d : ℕ) {W : Type*} (G₂ : SimpleGraph W) (v₁ v₂ : W) :
    SimpleGraph ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) where
  Adj x y := match x, y with
    | .inl a, .inl b =>
      (SimpleGraph.pathGraph (2 * r + 1) □ (⊤ : SimpleGraph (Fin (d - 1)))).Adj a b
    | .inr w₁, .inr w₂ => G₂.Adj w₁ w₂
    | .inl a, .inr w => (w = v₁ ∧ a.1.val = 0) ∨ (w = v₂ ∧ a.1.val = 2 * r)
    | .inr w, .inl b => (w = v₁ ∧ b.1.val = 0) ∨ (w = v₂ ∧ b.1.val = 2 * r)
  symm.symm x y := by cases x <;> cases y <;> simp [SimpleGraph.adj_comm]
  loopless.irrefl x := by cases x <;> simp

/-- Definitional unfolding of `ringWithGadget`. -/
theorem ringWithGadget_def (r d : ℕ) {W : Type*} (G₂ : SimpleGraph W) (v₁ v₂ : W) :
    ringWithGadget r d G₂ v₁ v₂ =
      { Adj := fun x y ↦ match x, y with
          | .inl a, .inl b =>
            (SimpleGraph.pathGraph (2 * r + 1) □ (⊤ : SimpleGraph (Fin (d - 1)))).Adj a b
          | .inr w₁, .inr w₂ => G₂.Adj w₁ w₂
          | .inl a, .inr w => (w = v₁ ∧ a.1.val = 0) ∨ (w = v₂ ∧ a.1.val = 2 * r)
          | .inr w, .inl b => (w = v₁ ∧ b.1.val = 0) ∨ (w = v₂ ∧ b.1.val = 2 * r)
        symm.symm := fun x y h ↦ by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]
        loopless.irrefl := fun x h ↦ by cases x <;> simp_all } := by
  rfl

/-- Adjacency within the ring body `P_{2r+1} □ K_{d-1}` of `ringWithGadget`. -/
@[simp, grind =]
theorem ringWithGadget_adj_inl_inl {r d : ℕ} {W : Type*} {G₂ : SimpleGraph W} {v₁ v₂ : W}
    (a b : Fin (2 * r + 1) × Fin (d - 1)) :
    (ringWithGadget r d G₂ v₁ v₂).Adj (Sum.inl a) (Sum.inl b) ↔
      (SimpleGraph.pathGraph (2 * r + 1) □ (⊤ : SimpleGraph (Fin (d - 1)))).Adj a b := by
  rfl

/-- Adjacency within the gadget `W` of `ringWithGadget`. -/
@[simp, grind =]
theorem ringWithGadget_adj_inr_inr {r d : ℕ} {W : Type*} {G₂ : SimpleGraph W} {v₁ v₂ : W}
    (w₁ w₂ : W) :
    (ringWithGadget r d G₂ v₁ v₂).Adj (Sum.inr w₁) (Sum.inr w₂) ↔ G₂.Adj w₁ w₂ := by
  rfl

/-- Adjacency from a ring vertex to a gadget vertex in `ringWithGadget`. -/
@[simp, grind =]
theorem ringWithGadget_adj_inl_inr {r d : ℕ} {W : Type*} {G₂ : SimpleGraph W} {v₁ v₂ : W}
    (a : Fin (2 * r + 1) × Fin (d - 1)) (w : W) :
    (ringWithGadget r d G₂ v₁ v₂).Adj (Sum.inl a) (Sum.inr w) ↔
      (w = v₁ ∧ a.1.val = 0) ∨ (w = v₂ ∧ a.1.val = 2 * r) := by
  rfl

/-- Adjacency from a gadget vertex to a ring vertex in `ringWithGadget`. -/
@[simp, grind =]
theorem ringWithGadget_adj_inr_inl {r d : ℕ} {W : Type*} {G₂ : SimpleGraph W} {v₁ v₂ : W}
    (w : W) (b : Fin (2 * r + 1) × Fin (d - 1)) :
    (ringWithGadget r d G₂ v₁ v₂).Adj (Sum.inr w) (Sum.inl b) ↔
      (w = v₁ ∧ b.1.val = 0) ∨ (w = v₂ ∧ b.1.val = 2 * r) := by
  rfl

/-- Decidable adjacency relation for `ringWithGadget`. -/
instance instDecidableRelRingWithGadgetAdj (r d : ℕ) {W : Type*} [DecidableEq W]
    (G₂ : SimpleGraph W) [DecidableRel G₂.Adj] (v₁ v₂ : W) :
    DecidableRel (ringWithGadget r d G₂ v₁ v₂).Adj :=
  fun x y ↦ match x, y with
    | .inl a, .inl b => inferInstanceAs (Decidable
        ((SimpleGraph.pathGraph (2 * r + 1) □ (⊤ : SimpleGraph (Fin (d - 1)))).Adj a b))
    | .inr w₁, .inr w₂ => inferInstanceAs (Decidable (G₂.Adj w₁ w₂))
    | .inl a, .inr w => inferInstanceAs (Decidable
        ((w = v₁ ∧ a.1.val = 0) ∨ (w = v₂ ∧ a.1.val = 2 * r)))
    | .inr w, .inl b => inferInstanceAs (Decidable
        ((w = v₁ ∧ b.1.val = 0) ∨ (w = v₂ ∧ b.1.val = 2 * r)))

/-- Vertex count of `ringWithGadget r d G₂ v₁ v₂`. -/
theorem card_ringWithGadget_vertices (r d : ℕ) {W : Type*} [Fintype W] :
    Fintype.card ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) =
      (2 * r + 1) * (d - 1) + Fintype.card W := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Representative vertex `(⟨r + j, _⟩, ⟨0, _⟩)` in vertical layer `L_j` (`0 ≤ j ≤ r`) of
`ringWithGadget r d G₂ v₁ v₂`. -/
def ringLayerRep (r d : ℕ) {W : Type*} (hd : 2 ≤ d) (j : ℕ) (hj : j ≤ r) :
    (Fin (2 * r + 1) × Fin (d - 1)) ⊕ W :=
  Sum.inl (⟨r + j, by omega⟩, ⟨0, by omega⟩)

/-- Definitional unfolding of `ringLayerRep`. -/
theorem ringLayerRep_def (r d : ℕ) {W : Type*} (hd : 2 ≤ d) (j : ℕ) (hj : j ≤ r) :
    ringLayerRep (W := W) r d hd j hj = Sum.inl (⟨r + j, by omega⟩, ⟨0, by omega⟩) := by
  rfl

/-- Adding an edge inside the gadget `W` commutes with `ringWithGadget`. -/
theorem addEdge_ringWithGadget_inr (r d : ℕ) {W : Type*} (G₂ : SimpleGraph W) (v₁ v₂ u v : W) :
    addEdge (ringWithGadget r d G₂ v₁ v₂) (Sum.inr u) (Sum.inr v) =
      ringWithGadget r d (addEdge G₂ u v) v₁ v₂ := by
  ext x y; cases x <;> cases y <;> simp [addEdge_adj]

/-- For connected gadget `G₂`, `ringWithGadget r d G₂ v₁ v₂` is connected. -/
theorem ringWithGadget_connected {r d : ℕ} {W : Type*} {G₂ : SimpleGraph W} {v₁ v₂ : W}
    (hG₂ : G₂.Connected) :
    (ringWithGadget r d G₂ v₁ v₂).Connected := by
  have : Nonempty ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) := ⟨Sum.inr v₁⟩
  refine ⟨fun x y ↦ ?_⟩
  have hreach (z : (Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) :
      (ringWithGadget r d G₂ v₁ v₂).Reachable (Sum.inr v₁) z := by
    cases z with
    | inr w =>
      let f : G₂ →g ringWithGadget r d G₂ v₁ v₂ :=
        ⟨Sum.inr, fun h ↦ (ringWithGadget_adj_inr_inr _ _).mpr h⟩
      exact (hG₂ v₁ w).map f
    | inl a =>
      let z₀ : Fin (2 * r + 1) × Fin (d - 1) := (⟨0, by omega⟩, a.2)
      have hadj : (ringWithGadget r d G₂ v₁ v₂).Adj (Sum.inr v₁) (Sum.inl z₀) :=
        (ringWithGadget_adj_inr_inl _ _).mpr (Or.inl ⟨rfl, rfl⟩)
      let f : SimpleGraph.pathGraph (2 * r + 1) →g ringWithGadget r d G₂ v₁ v₂ :=
        ⟨fun i ↦ Sum.inl (i, a.2), fun {i j} hij ↦
          (ringWithGadget_adj_inl_inl _ _).mpr (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hij, rfl⟩))⟩
      have hpre := (SimpleGraph.preconnected_pathGraph (2 * r + 1) ⟨0, by omega⟩ a.1).map f
      exact hadj.reachable.trans (by simpa [f, z₀] using hpre)
  exact (hreach x).symm.trans (hreach y)

/-- If `2 ≤ d`, `v₁ ≠ v₂`, `G₂.degree v₁ = G₂.degree v₂ = 1`, and all other vertices of `G₂` have
degree `d`, then `ringWithGadget r d G₂ v₁ v₂` is `d`-regular. -/
theorem ringWithGadget_isRegularOfDegree {r d : ℕ} {W : Type*} [Fintype W] {G₂ : SimpleGraph W}
    [DecidableRel G₂.Adj] {v₁ v₂ : W} (hd : 2 ≤ d) (hv : v₁ ≠ v₂)
    (hdeg₁ : G₂.degree v₁ = 1) (hdeg₂ : G₂.degree v₂ = 1)
    (hdeg : ∀ w : W, w ≠ v₁ → w ≠ v₂ → G₂.degree w = d)
    [DecidableRel (ringWithGadget r d G₂ v₁ v₂).Adj] :
    (ringWithGadget r d G₂ v₁ v₂).IsRegularOfDegree d := by
  classical
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let G := ringWithGadget r d G₂ v₁ v₂
  cases x with
  | inl a =>
    let vpart : Finset ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) :=
      (Finset.univ.erase a.2).map ⟨fun k ↦ Sum.inl (a.1, k), fun _ _ h ↦ by simpa using h⟩
    let lpart : Finset ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) :=
      if h0 : a.1.val = 0 then {Sum.inr v₁} else {Sum.inl (⟨a.1.val - 1, by omega⟩, a.2)}
    let rpart : Finset ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) :=
      if h2r : a.1.val = 2 * r then {Sum.inr v₂} else {Sum.inl (⟨a.1.val + 1, by omega⟩, a.2)}
    have hnb : G.neighborFinset (Sum.inl a) = vpart ∪ (lpart ∪ rpart) := by
      ext y
      rw [SimpleGraph.mem_neighborFinset]
      dsimp [G, vpart, lpart, rpart]
      rcases y with b | w
      · simp only [ringWithGadget_adj_inl_inl, SimpleGraph.boxProd_adj,
          SimpleGraph.pathGraph_adj, SimpleGraph.top_adj, Finset.mem_union, Finset.mem_map,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro (⟨h1 | h2, hbk⟩ | ⟨hkne, hbi⟩)
          · right; right; split_ifs <;> simp [Fin.ext_iff, Prod.ext_iff] <;> omega
          · right; left; split_ifs <;> simp [Fin.ext_iff, Prod.ext_iff] <;> omega
          · left; exact ⟨b.2, hkne.symm, congrArg Sum.inl (Prod.ext hbi rfl)⟩
        · rintro (⟨k, hka, hkb⟩ | hl | hr)
          · rw [← Sum.inl.inj hkb]; exact Or.inr ⟨hka.symm, rfl⟩
          · split_ifs at hl with h0
            · simp at hl
            · obtain ⟨rfl⟩ := Sum.inl.inj (Finset.mem_singleton.mp hl)
              exact Or.inl ⟨Or.inr (by dsimp; omega), rfl⟩
          · split_ifs at hr with h2r
            · simp at hr
            · obtain ⟨rfl⟩ := Sum.inl.inj (Finset.mem_singleton.mp hr)
              exact Or.inl ⟨Or.inl rfl, rfl⟩
      · simp only [ringWithGadget_adj_inl_inr, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨rfl, h0⟩ | ⟨rfl, h2r⟩) <;> [exact Or.inr (Or.inl (by simp [h0]));
            exact Or.inr (Or.inr (by simp [h2r]))]
        · rintro (⟨_, _, h⟩ | hl | hr)
          · cases h
          · split_ifs at hl with h0 <;> simp_all
          · split_ifs at hr with h2r <;> simp_all
    have hdlr : Disjoint lpart rpart := by
      dsimp [lpart, rpart]; split_ifs <;> simp [hv, Fin.ext_iff, Prod.ext_iff]
    have hdv : Disjoint vpart (lpart ∪ rpart) := by
      have ha1 := a.1.isLt
      rw [Finset.disjoint_union_right]
      constructor <;> dsimp [vpart, lpart, rpart] <;> split_ifs with h0 <;>
        simp only [Finset.disjoint_left, Finset.mem_map, Finset.mem_singleton]
      · rintro _ ⟨_, _, rfl⟩ h; cases h
      · rintro _ ⟨_, _, rfl⟩ h
        have hv1 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h)).1
        dsimp at hv1; omega
      · rintro _ ⟨_, _, rfl⟩ h; cases h
      · rintro _ ⟨_, _, rfl⟩ h
        have hv1 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h)).1
        dsimp at hv1; omega
    rw [hnb, Finset.card_union_of_disjoint hdv, Finset.card_union_of_disjoint hdlr]
    have hvcard : vpart.card = d - 2 := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    have hlcard : lpart.card = 1 := by dsimp [lpart]; split_ifs <;> simp
    have hrcard : rpart.card = 1 := by dsimp [rpart]; split_ifs <;> simp
    omega
  | inr w =>
    let gin : Finset ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) :=
      (G₂.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩
    let mkC (i : Fin (2 * r + 1)) : Finset ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) :=
      Finset.univ.map ⟨fun k : Fin (d - 1) ↦ Sum.inl (i, k), fun _ _ h ↦ by simpa using h⟩
    let gcross₁ := if w = v₁ then mkC ⟨0, by omega⟩ else ∅
    let gcross₂ := if w = v₂ then mkC ⟨2 * r, by omega⟩ else ∅
    have hnb : G.neighborFinset (Sum.inr w) = gin ∪ (gcross₁ ∪ gcross₂) := by
      ext y
      rw [SimpleGraph.mem_neighborFinset]
      dsimp [G, gin, gcross₁, gcross₂, mkC]
      rcases y with b | w'
      · simp only [ringWithGadget_adj_inr_inl, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨rfl, hb⟩ | ⟨rfl, hb⟩)
          · right; left; simp only [↓reduceIte, Finset.mem_map, Finset.mem_univ, true_and]
            exact ⟨b.2, congrArg Sum.inl (Prod.ext (Fin.ext hb.symm) rfl)⟩
          · right; right; simp only [↓reduceIte, Finset.mem_map, Finset.mem_univ, true_and]
            exact ⟨b.2, congrArg Sum.inl (Prod.ext (Fin.ext hb.symm) rfl)⟩
        · rintro (⟨_, _, h⟩ | hc1 | hc2)
          · cases h
          · split_ifs at hc1 with hw1 <;> simp only [Finset.mem_map, Finset.mem_univ, true_and,
              Finset.notMem_empty] at hc1
            obtain ⟨k, hk⟩ := hc1
            exact Or.inl ⟨hw1, (congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hk)).1).symm⟩
          · split_ifs at hc2 with hw2 <;> simp only [Finset.mem_map, Finset.mem_univ, true_and,
              Finset.notMem_empty] at hc2
            obtain ⟨k, hk⟩ := hc2
            exact Or.inr ⟨hw2, (congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hk)).1).symm⟩
      · simp only [ringWithGadget_adj_inr_inr, Finset.mem_union, Finset.mem_map,
          SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk, Sum.inr.injEq,
          exists_eq_right]
        refine ⟨Or.inl, ?_⟩
        rintro (h | hc1 | hc2)
        · exact h
        · split_ifs at hc1 <;> simp at hc1
        · split_ifs at hc2 <;> simp at hc2
    have hd12 : Disjoint gcross₁ gcross₂ := by
      dsimp [gcross₁, gcross₂, mkC]
      split_ifs with h1 h2 <;> simp_all [Finset.disjoint_left]
    have hdin : Disjoint gin (gcross₁ ∪ gcross₂) := by
      rw [Finset.disjoint_union_right]
      constructor <;> dsimp [gin, gcross₁, gcross₂, mkC] <;> split_ifs <;>
        simp [Finset.disjoint_left]
    rw [hnb, Finset.card_union_of_disjoint hdin, Finset.card_union_of_disjoint hd12]
    have hgincard : gin.card = G₂.degree w := by
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    have hmkC (i : Fin (2 * r + 1)) : (mkC i).card = d - 1 := by simp [mkC]
    rw [hgincard]
    by_cases hw1 : w = v₁
    · subst hw1; simp [gcross₁, gcross₂, hmkC, hdeg₁, hv]; omega
    · by_cases hw2 : w = v₂
      · subst hw2; simp [gcross₁, gcross₂, hmkC, hdeg₂, hv.symm]; omega
      · simp [gcross₁, gcross₂, hw1, hw2, hdeg w hw1 hw2]

/-- Automorphism of `ringWithGadget r d G₂ v₁ v₂` permuting the horizontal layers via `σ` and
fixing `W`. -/
def ringLayerPerm (r d : ℕ) {W : Type*} (G₂ : SimpleGraph W) (v₁ v₂ : W)
    (σ : Equiv.Perm (Fin (d - 1))) :
    ringWithGadget r d G₂ v₁ v₂ ≃g ringWithGadget r d G₂ v₁ v₂ where
  toFun
    | .inl (i, k) => .inl (i, σ k)
    | .inr w => .inr w
  invFun
    | .inl (i, k) => .inl (i, σ.symm k)
    | .inr w => .inr w
  left_inv x := by cases x with | inl a => simp | inr w => rfl
  right_inv x := by cases x with | inl a => simp | inr w => rfl
  map_rel_iff' {x y} := by
    cases x <;> cases y <;>
      simp [SimpleGraph.boxProd_adj, SimpleGraph.top_adj, σ.injective.eq_iff]

/-- Definitional evaluation of `ringLayerPerm` on ring vertices. -/
@[simp, grind =]
theorem ringLayerPerm_inl (r d : ℕ) {W : Type*} (G₂ : SimpleGraph W) (v₁ v₂ : W)
    (σ : Equiv.Perm (Fin (d - 1))) (i : Fin (2 * r + 1)) (k : Fin (d - 1)) :
    ringLayerPerm r d G₂ v₁ v₂ σ (Sum.inl (i, k)) = Sum.inl (i, σ k) := by
  rfl

/-- Definitional evaluation of `ringLayerPerm` on gadget vertices. -/
@[simp, grind =]
theorem ringLayerPerm_inr (r d : ℕ) {W : Type*} (G₂ : SimpleGraph W) (v₁ v₂ : W)
    (σ : Equiv.Perm (Fin (d - 1))) (w : W) :
    ringLayerPerm r d G₂ v₁ v₂ σ (Sum.inr w) = Sum.inr w := by
  rfl

/-- `ringLayerPerm` maps `1 : Equiv.Perm (Fin (d - 1))` to the identity graph automorphism. -/
@[simp]
theorem ringLayerPerm_one (r d : ℕ) {W : Type*} (G₂ : SimpleGraph W) (v₁ v₂ : W) :
    ringLayerPerm r d G₂ v₁ v₂ 1 = SimpleGraph.Iso.refl := by
  ext x
  cases x <;> rfl

/-- `ringLayerPerm` respects multiplication (composition of automorphisms). -/
theorem ringLayerPerm_mul (r d : ℕ) {W : Type*} (G₂ : SimpleGraph W) (v₁ v₂ : W)
    (σ₁ σ₂ : Equiv.Perm (Fin (d - 1))) :
    ringLayerPerm r d G₂ v₁ v₂ (σ₁ * σ₂) =
      (ringLayerPerm r d G₂ v₁ v₂ σ₁).comp (ringLayerPerm r d G₂ v₁ v₂ σ₂) := by
  ext x
  cases x <;> rfl

/-- `ringLayerPerm` maps `σ⁻¹` to the inverse graph automorphism. -/
@[simp]
theorem ringLayerPerm_inv (r d : ℕ) {W : Type*} (G₂ : SimpleGraph W) (v₁ v₂ : W)
    (σ : Equiv.Perm (Fin (d - 1))) :
    ringLayerPerm r d G₂ v₁ v₂ σ⁻¹ = (ringLayerPerm r d G₂ v₁ v₂ σ).symm := by
  ext x
  cases x <;> rfl

/-- `ringLayerPerm r d G₂ v₁ v₂` embeds `S_{d - 1}` injectively into
`Aut(ringWithGadget r d G₂ v₁ v₂)`. -/
theorem ringLayerPerm_injective (r d : ℕ) {W : Type*} (G₂ : SimpleGraph W) (v₁ v₂ : W) :
    Function.Injective (ringLayerPerm r d G₂ v₁ v₂) := by
  intro σ₁ σ₂ h
  ext k
  have h' := DFunLike.congr_fun h (Sum.inl (⟨0, by omega⟩, k))
  simp only [ringLayerPerm_inl, Sum.inl.injEq, Prod.mk.injEq, true_and] at h'
  exact congrArg Fin.val h'

/-- The principal eigenvector of `ringWithGadget r d G₂ v₁ v₂` is constant on every vertical layer
`L_i`. -/
theorem ringWithGadget_principalEigenvector_layer_const {r d : ℕ} {W : Type*} [Fintype W]
    {G₂ : SimpleGraph W} {v₁ v₂ : W} (hd : 2 ≤ d)
    [DecidableRel (ringWithGadget r d G₂ v₁ v₂).Adj]
    (hconn : (ringWithGadget r d G₂ v₁ v₂).Connected)
    (i : Fin (2 * r + 1)) (k : Fin (d - 1)) :
    (ringWithGadget r d G₂ v₁ v₂).principalEigenvector (Sum.inl (i, k)) =
      (ringWithGadget r d G₂ v₁ v₂).principalEigenvector (Sum.inl (i, ⟨0, by omega⟩)) := by
  let k₀ : Fin (d - 1) := ⟨0, by omega⟩
  simpa [k₀] using hconn.principalEigenvector_comp_aut
    (ringLayerPerm r d G₂ v₁ v₂ (Equiv.swap k₀ k)) (Sum.inl (i, k₀))

/-- Reflection automorphism of `ringWithGadget r d G₂ v₁ v₂` reversing layers `i ↦ 2r - i`
and applying a gadget involution `τ` swapping `v₁ ↔ v₂`. -/
def ringReflectIso (r d : ℕ) {W : Type*} {G₂ : SimpleGraph W} {v₁ v₂ : W}
    (τ : G₂ ≃g G₂) (hτ₁ : τ v₁ = v₂) (hτ₂ : τ v₂ = v₁) :
    ringWithGadget r d G₂ v₁ v₂ ≃g ringWithGadget r d G₂ v₁ v₂ where
  toFun
    | .inl (i, k) => .inl (⟨2 * r - i.val, by omega⟩, k)
    | .inr w => .inr (τ w)
  invFun
    | .inl (i, k) => .inl (⟨2 * r - i.val, by omega⟩, k)
    | .inr w => .inr (τ.symm w)
  left_inv x := by
    cases x with
    | inl a => exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    | inr w => simp
  right_inv x := by
    cases x with
    | inl a => exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    | inr w => simp
  map_rel_iff' {x y} := by
    have hτ_eq₁ : ∀ w : W, τ w = v₁ ↔ w = v₂ := fun w ↦
      ⟨fun h ↦ by rw [← τ.symm_apply_apply w, h, ← hτ₂, τ.symm_apply_apply], fun h ↦ h ▸ hτ₂⟩
    have hτ_eq₂ : ∀ w : W, τ w = v₂ ↔ w = v₁ := fun w ↦
      ⟨fun h ↦ by rw [← τ.symm_apply_apply w, h, ← hτ₁, τ.symm_apply_apply], fun h ↦ h ▸ hτ₁⟩
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        dsimp
        simp only [ringWithGadget_adj_inl_inl, SimpleGraph.boxProd_adj,
          SimpleGraph.pathGraph_adj]
        have ha := a.1.isLt; have hb := b.1.isLt
        refine or_congr (and_congr ?_ Iff.rfl) (and_congr Iff.rfl ?_)
        · rw [or_comm]; refine or_congr ?_ ?_ <;> omega
        · simp only [Fin.ext_iff]; omega
      | inr w =>
        dsimp
        simp only [ringWithGadget_adj_inl_inr, hτ_eq₁, hτ_eq₂]
        have ha := a.1.isLt
        rw [or_comm]
        refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_) <;> omega
    | inr w =>
      cases y with
      | inl b =>
        dsimp
        simp only [ringWithGadget_adj_inr_inl, hτ_eq₁, hτ_eq₂]
        have hb := b.1.isLt
        rw [or_comm]
        refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_) <;> omega
      | inr w' => simp [τ.map_rel_iff]

/-- By reflection symmetry, `principalEigenvector` agrees on layers `L_{-j}` and `L_j`. -/
theorem ringWithGadget_principalEigenvector_reflect {r d : ℕ} {W : Type*} [Fintype W]
    {G₂ : SimpleGraph W} {v₁ v₂ : W} (hd : 2 ≤ d)
    [DecidableRel (ringWithGadget r d G₂ v₁ v₂).Adj]
    (hconn : (ringWithGadget r d G₂ v₁ v₂).Connected)
    (τ : G₂ ≃g G₂) (hτ₁ : τ v₁ = v₂) (hτ₂ : τ v₂ = v₁) {j : ℕ} (hj : j ≤ r) :
    (ringWithGadget r d G₂ v₁ v₂).principalEigenvector
        (Sum.inl (⟨r - j, by omega⟩, ⟨0, by omega⟩)) =
      (ringWithGadget r d G₂ v₁ v₂).principalEigenvector
        (Sum.inl (⟨r + j, by omega⟩, ⟨0, by omega⟩)) := by
  have hcomp := hconn.principalEigenvector_comp_aut
    (ringReflectIso r d τ hτ₁ hτ₂) (Sum.inl (⟨r - j, by omega⟩, ⟨0, by omega⟩))
  have hidx : (⟨2 * r - (r - j), by omega⟩ : Fin (2 * r + 1)) = ⟨r + j, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simpa [ringReflectIso, hidx] using hcomp.symm

/-- Combining vertical-layer constancy and reflection symmetry, `principalEigenvector` agrees across
all vertices in `L_j ∪ L_{-j}` (`0 ≤ j ≤ r`). -/
theorem ringWithGadget_principalEigenvector_eq_on_symmetric_layers {r d : ℕ} {W : Type*}
    [Fintype W] {G₂ : SimpleGraph W} {v₁ v₂ : W} (hd : 2 ≤ d)
    [DecidableRel (ringWithGadget r d G₂ v₁ v₂).Adj]
    (hconn : (ringWithGadget r d G₂ v₁ v₂).Connected)
    (τ : G₂ ≃g G₂) (hτ₁ : τ v₁ = v₂) (hτ₂ : τ v₂ = v₁)
    {j : ℕ} (hj : j ≤ r) {i : Fin (2 * r + 1)} (hi : i.val = r + j ∨ i.val = r - j)
    (k : Fin (d - 1)) :
    (ringWithGadget r d G₂ v₁ v₂).principalEigenvector (Sum.inl (i, k)) =
      (ringWithGadget r d G₂ v₁ v₂).principalEigenvector (ringLayerRep r d hd j hj) := by
  rw [ringWithGadget_principalEigenvector_layer_const hd hconn i k, ringLayerRep_def]
  rcases hi with hi | hi
  · have hi_eq : i = ⟨r + j, by omega⟩ := Fin.ext hi
    rw [hi_eq]
  · have hi_eq : i = ⟨r - j, by omega⟩ := Fin.ext hi
    rw [hi_eq]
    exact ringWithGadget_principalEigenvector_reflect hd hconn τ hτ₁ hτ₂ hj

/-- Chebyshev ratio formula along the symmetric path layers of `ringWithGadget r d G₂ v₁ v₂`:
`q (ringLayerRep r d j) / q (ringLayerRep r d 0) = T_j ((λ₁ - d + 2) / 2)` for `j ≤ r`. -/
theorem ringWithGadget_chebyshev_ratio {r d : ℕ} {W : Type*} [Fintype W]
    {G₂ : SimpleGraph W} {v₁ v₂ : W} (hd : 2 ≤ d)
    [DecidableRel (ringWithGadget r d G₂ v₁ v₂).Adj]
    (hconn : (ringWithGadget r d G₂ v₁ v₂).Connected)
    (τ : G₂ ≃g G₂) (hτ₁ : τ v₁ = v₂) (hτ₂ : τ v₂ = v₁)
    {j : ℕ} (hj : j ≤ r) :
    (ringWithGadget r d G₂ v₁ v₂).principalEigenvector (ringLayerRep r d hd j hj) /
        (ringWithGadget r d G₂ v₁ v₂).principalEigenvector
          (ringLayerRep r d hd 0 (Nat.zero_le r)) =
      (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval
        (((ringWithGadget r d G₂ v₁ v₂).adjSpectralRadius - (d : ℝ) + 2) / 2) := by
  classical
  let G := ringWithGadget r d G₂ v₁ v₂
  let q := G.principalEigenvector
  let lam := G.adjSpectralRadius
  let t : ℝ := (lam - (d : ℝ) + 2) / 2
  let a : ℕ → ℝ := fun k ↦ if hk : k ≤ r then q (ringLayerRep r d hd k hk) else 0
  have ha_eq : ∀ {k : ℕ} (hk : k ≤ r), a k = q (ringLayerRep r d hd k hk) := fun hk ↦ by
    simp [a, hk]
  have hq0_ne : a 0 ≠ 0 := by
    rw [ha_eq (Nat.zero_le r)]
    exact (hconn.principalEigenvector_pos _).ne'
  have hinterior_eq : ∀ {k : ℕ} (hk : k < r),
      q (Sum.inl (⟨r + k - 1, by omega⟩, ⟨0, by omega⟩)) +
        q (Sum.inl (⟨r + k + 1, by omega⟩, ⟨0, by omega⟩)) +
        ((d : ℝ) - 2) * q (Sum.inl (⟨r + k, by omega⟩, ⟨0, by omega⟩)) =
      lam * q (ringLayerRep r d hd k hk.le) := by
    intro k hk
    let vpart : Finset ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) :=
      (Finset.univ.erase (⟨0, by omega⟩ : Fin (d - 1))).map
        ⟨fun l ↦ Sum.inl (⟨r + k, by omega⟩, l), fun _ _ h ↦ by simpa using h⟩
    let xL : (Fin (2 * r + 1) × Fin (d - 1)) ⊕ W := Sum.inl (⟨r + k - 1, by omega⟩, ⟨0, by omega⟩)
    let xR : (Fin (2 * r + 1) × Fin (d - 1)) ⊕ W := Sum.inl (⟨r + k + 1, by omega⟩, ⟨0, by omega⟩)
    have hnb : G.neighborFinset (ringLayerRep r d hd k hk.le) = insert xL (insert xR vpart) := by
      ext y
      rw [SimpleGraph.mem_neighborFinset]
      dsimp [G, ringLayerRep, vpart, xL, xR]
      rcases y with b | w
      · simp only [ringWithGadget_adj_inl_inl, SimpleGraph.boxProd_adj,
          SimpleGraph.pathGraph_adj, SimpleGraph.top_adj, Finset.mem_insert, Finset.mem_map,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro (⟨h1 | h2, hb0⟩ | ⟨hb0, hbi⟩)
          · right; left
            exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) hb0.symm)
          · left; exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp at h2 ⊢; omega)) hb0.symm)
          · right; right; exact ⟨b.2, hb0.symm, congrArg Sum.inl (Prod.ext hbi rfl)⟩
        · rintro (h | h | ⟨l, hl, hlb⟩)
          · obtain ⟨rfl⟩ := Sum.inl.inj h
            exact Or.inl ⟨Or.inr (by dsimp; omega), rfl⟩
          · obtain ⟨rfl⟩ := Sum.inl.inj h
            exact Or.inl ⟨Or.inl rfl, rfl⟩
          · rw [← Sum.inl.inj hlb]; exact Or.inr ⟨hl.symm, rfl⟩
      · simp only [ringWithGadget_adj_inl_inr, Finset.mem_insert, Finset.mem_map]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
        · rintro (h | h | ⟨_, _, h⟩) <;> cases h
    have hne : xL ≠ xR := by
      simp only [xL, xR, ne_eq, Sum.inl.injEq, Prod.ext_iff, Fin.ext_iff]; omega
    have hnL : xL ∉ vpart := by
      simp only [xL, vpart, Finset.mem_map, not_exists, not_and]
      intro l _ h; have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h)).1; dsimp at this; omega
    have hnR : xR ∉ vpart := by
      simp only [xR, vpart, Finset.mem_map, not_exists, not_and]
      intro l _ h; have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h)).1; dsimp at this; omega
    have hnot : xL ∉ insert xR vpart := fun h ↦ (Finset.mem_insert.mp h).elim hne hnL
    have hvsum :
        ∑ x ∈ vpart, q x = ((d : ℝ) - 2) * q (Sum.inl (⟨r + k, by omega⟩, ⟨0, by omega⟩)) := by
      have hsub : ((d - 1 - 1 : ℕ) : ℝ) = (d : ℝ) - 2 := by
        rw [show d - 1 - 1 = d - 2 by omega, Nat.cast_sub hd]; norm_num
      rw [Finset.sum_map,
        Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (d - 1))) ↦
          ringWithGadget_principalEigenvector_layer_const hd hconn ⟨r + k, by omega⟩ l,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsub]
    have hsum := hconn.sum_neighborFinset_principalEigenvector (ringLayerRep r d hd k hk.le)
    change ∑ w ∈ G.neighborFinset (ringLayerRep r d hd k hk.le), q w =
      lam * q (ringLayerRep r d hd k hk.le) at hsum
    rw [hnb, Finset.sum_insert hnot, Finset.sum_insert hnR, hvsum] at hsum
    linarith
  suffices hgoal :
      ∀ k : ℕ, (hk : k ≤ r) → a k / a 0 = (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t by
    simpa [a, ha_eq hj, ha_eq (Nat.zero_le r), t, q, lam, G] using hgoal j hj
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro _; simp [div_self hq0_ne]
  | one =>
    intro hr1
    have heq := hinterior_eq (k := 0) hr1
    have hfinL : (⟨r + 0 - 1, by omega⟩ : Fin (2 * r + 1)) = ⟨r - 1, by omega⟩ := rfl
    have hfinR : (⟨r + 0 + 1, by omega⟩ : Fin (2 * r + 1)) = ⟨r + 1, by omega⟩ := rfl
    have hfin0 : (⟨r + 0, by omega⟩ : Fin (2 * r + 1)) = ⟨r, by omega⟩ := rfl
    have hL : q (Sum.inl (⟨r + 0 - 1, by omega⟩, ⟨0, by omega⟩)) = a 1 := by
      rw [hfinL]; dsimp [q, G]
      rw [ringWithGadget_principalEigenvector_reflect hd hconn τ hτ₁ hτ₂ (j := 1) hr1]
      exact (ha_eq hr1).symm
    have hR : q (Sum.inl (⟨r + 0 + 1, by omega⟩, ⟨0, by omega⟩)) = a 1 := by
      rw [hfinR]; exact (ha_eq hr1).symm
    have h00 : q (Sum.inl (⟨r + 0, by omega⟩, ⟨0, by omega⟩)) = a 0 := by
      rw [hfin0]; exact (ha_eq (Nat.zero_le r)).symm
    have h00' : q (ringLayerRep r d hd 0 (Nat.zero_le r)) = a 0 := (ha_eq (Nat.zero_le r)).symm
    rw [hL, hR, h00, h00'] at heq
    have ht : a 1 / a 0 = t := by dsimp [t]; rw [div_eq_iff hq0_ne]; linarith
    simpa [Polynomial.Chebyshev.T_one] using ht
  | more m ih0 ih1 =>
    intro hm2
    have hm1 : m + 1 < r := by omega
    have heq := hinterior_eq hm1
    have hfinL : (⟨r + (m + 1) - 1, by omega⟩ : Fin (2 * r + 1)) = ⟨r + m, by omega⟩ := rfl
    have hfinR : (⟨r + (m + 1) + 1, by omega⟩ : Fin (2 * r + 1)) = ⟨r + (m + 2), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hL : q (Sum.inl (⟨r + (m + 1) - 1, by omega⟩, ⟨0, by omega⟩)) = a m := by
      rw [hfinL]; exact (ha_eq (by omega)).symm
    have hR : q (Sum.inl (⟨r + (m + 1) + 1, by omega⟩, ⟨0, by omega⟩)) = a (m + 2) := by
      rw [hfinR]; exact (ha_eq hm2).symm
    have hM : q (Sum.inl (⟨r + (m + 1), by omega⟩, ⟨0, by omega⟩)) = a (m + 1) :=
      (ha_eq hm1.le).symm
    have hM' : q (ringLayerRep r d hd (m + 1) hm1.le) = a (m + 1) := (ha_eq hm1.le).symm
    rw [hL, hR, hM, hM'] at heq
    have hrec_a : a (m + 2) = 2 * t * a (m + 1) - a m := by dsimp [t]; linarith
    have hrec_T : Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ (m : ℤ) := by simp [Nat.cast_add]
    rw [hrec_T, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, ← ih0 (by omega), ← ih1 (by omega),
      hrec_a, sub_div, mul_div_assoc]

end RingWithGadget

/-! ### 2. Shared Spectral Jump and Exponential Chebyshev Helpers -/

section SharedHelpers

private lemma real_sqrt_one_add_gt {x : ℝ} (hx0 : 0 < x) (hx3 : x < 3) :
    1 + x / 3 < Real.sqrt (1 + x) := by
  refine Real.lt_sqrt_of_sq_lt ?_; nlinarith

/-- Two non-adjacent gadget vertices with a common gadget neighbor are at distance `2` in
`ringWithGadget r d G₂ v₁ v₂`. -/
theorem ringWithGadget_dist_two_inr {r d : ℕ} {W : Type*} {G₂ : SimpleGraph W}
    {v₁ v₂ u v z : W} (huv : u ≠ v) (hnadj : ¬ G₂.Adj u v)
    (huz : G₂.Adj u z) (hzv : G₂.Adj z v) :
    (ringWithGadget r d G₂ v₁ v₂).dist (Sum.inr u) (Sum.inr v) = 2 := by
  let G := ringWithGadget r d G₂ v₁ v₂
  let p : G.Walk (Sum.inr u) (Sum.inr v) :=
    SimpleGraph.Walk.cons ((ringWithGadget_adj_inr_inr _ _).mpr huz)
      (SimpleGraph.Walk.cons ((ringWithGadget_adj_inr_inr _ _).mpr hzv) SimpleGraph.Walk.nil)
  have hle : G.dist (Sum.inr u) (Sum.inr v) ≤ 2 := SimpleGraph.dist_le p
  have hne0 : G.dist (Sum.inr u) (Sum.inr v) ≠ 0 := fun h0 ↦
    huv (Sum.inr.inj ((SimpleGraph.Reachable.dist_eq_zero_iff ⟨p⟩).mp h0))
  have hne1 : G.dist (Sum.inr u) (Sum.inr v) ≠ 1 :=
    mt SimpleGraph.dist_eq_one_iff_adj.mp fun h ↦ hnadj ((ringWithGadget_adj_inr_inr _ _).mp h)
  dsimp [G] at hle hne0 hne1
  omega

/-- Spectral radius lower bound (`lambda_jump` schema) for adding an internal non-edge `{u_e, v_e}`
to a `d`-regular gadget ring `ringWithGadget r d G₂ w₁ w₂` (`3 ≤ d`). -/
theorem ringWithGadget_addEdge_lambda_gt {r d : ℕ} {W : Type*} [Fintype W]
    {G₂ : SimpleGraph W} [DecidableRel G₂.Adj]
    {w₁ w₂ u_e v_e a₁ a₂ : W}
    (hd : 3 ≤ d) (hG₂ : G₂.Connected)
    (hw₁₂ : w₁ ≠ w₂) (hw₁u : w₁ ≠ u_e) (hw₁v : w₁ ≠ v_e) (hw₂u : w₂ ≠ u_e) (hw₂v : w₂ ≠ v_e)
    (ha₁w₁ : a₁ ≠ w₁) (ha₁w₂ : a₁ ≠ w₂) (ha₂w₁ : a₂ ≠ w₁) (ha₂w₂ : a₂ ≠ w₂)
    (ha₁₂ : a₁ ≠ a₂) (ha₁u : a₁ ≠ u_e) (ha₁v : a₁ ≠ v_e) (ha₂u : a₂ ≠ u_e) (ha₂v : a₂ ≠ v_e)
    (hu_e : u_e ≠ v_e) (hnadj : ¬ G₂.Adj u_e v_e)
    (hnbr₁ : G₂.neighborFinset w₁ = {a₁}) (hnbr₂ : G₂.neighborFinset w₂ = {a₂})
    (hdeg : ∀ w : W, w ≠ w₁ → w ≠ w₂ → G₂.degree w = d)
    [DecidableRel (addEdge (ringWithGadget r d G₂ w₁ w₂) (.inr u_e) (.inr v_e)).Adj] :
    (d : ℝ) + 4 / (3 * (d : ℝ) * ((Fintype.card W : ℝ) - 2)) <
      (addEdge (ringWithGadget r d G₂ w₁ w₂) (Sum.inr u_e) (Sum.inr v_e)).adjSpectralRadius := by
  classical
  let S : Set W := {w | w ≠ w₁ ∧ w ≠ w₂}
  let G' := addEdge G₂ u_e v_e
  let H := G'.induce S
  let G := addEdge (ringWithGadget r d G₂ w₁ w₂) (Sum.inr u_e) (Sum.inr v_e)
  have hGconn : G.Connected :=
    Connected.addEdge (ringWithGadget_connected hG₂) (Sum.inr u_e) (Sum.inr v_e)
  let Sfull : Set ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ W) := Sum.inr '' S
  have hSfull_ne : Sfull.Nonempty := ⟨Sum.inr u_e, u_e, ⟨hw₁u.symm, hw₂u.symm⟩, rfl⟩
  have hSfull_lt : Sfull ≠ Set.univ := fun h ↦ by
    rcases (h.symm ▸ Set.mem_univ _ : Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ Sfull) with
      ⟨_, _, hbad⟩
    cases hbad
  let eIso : H ≃g G.induce Sfull :=
    { toFun := fun x ↦ ⟨Sum.inr x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext (Sum.inr.inj (Exists.choose_spec
        (⟨x.1, x.2, rfl⟩ : ∃ a ∈ S, Sum.inr a = Sum.inr x.1)).2)
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
      map_rel_iff' := fun {x y} ↦ by simp [H, G, G', addEdge_adj] }
  have hlt_G : H.adjSpectralRadius < G.adjSpectralRadius := by
    rw [eIso.adjSpectralRadius_eq]
    exact adjSpectralRadius_induce_lt_of_ssubset hGconn hSfull_ne hSfull_lt
  have hdeg_add : ∀ x : W, G'.degree x =
      if x = u_e ∨ x = v_e then G₂.degree x + 1 else G₂.degree x := fun x ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hx
    · rcases hx with hxu | hxv
      · subst hxu
        have hnb : G'.neighborFinset x = insert v_e (G₂.neighborFinset x) := by
          ext y; simp [G', SimpleGraph.mem_neighborFinset, addEdge_adj, hu_e]; tauto
        rw [hnb, Finset.card_insert_of_notMem (by simp [hnadj])]
      · subst hxv
        have hnb : G'.neighborFinset x = insert u_e (G₂.neighborFinset x) := by
          ext y; simp [G', SimpleGraph.mem_neighborFinset, addEdge_adj, hu_e.symm]; tauto
        rw [hnb, Finset.card_insert_of_notMem (by simp [G₂.adj_comm, hnadj])]
    · have hnb : G'.neighborFinset x = G₂.neighborFinset x := by
        ext y; simp [G', SimpleGraph.mem_neighborFinset, addEdge_adj, not_or.mp hx]
      rw [hnb]
  have hw₁_adj_iff : ∀ w : W, G'.Adj w₁ w ↔ w = a₁ := fun w ↦ by
    have hmem : w ∈ G₂.neighborFinset w₁ ↔ w = a₁ := by rw [hnbr₁, Finset.mem_singleton]
    rw [SimpleGraph.mem_neighborFinset] at hmem
    simp [G', addEdge_adj, hw₁u, hw₁v, hmem]
  have hw₂_adj_iff : ∀ w : W, G'.Adj w₂ w ↔ w = a₂ := fun w ↦ by
    have hmem : w ∈ G₂.neighborFinset w₂ ↔ w = a₂ := by rw [hnbr₂, Finset.mem_singleton]
    rw [SimpleGraph.mem_neighborFinset] at hmem
    simp [G', addEdge_adj, hw₂u, hw₂v, hmem]
  have hHdeg : ∀ x : S, (H.degree x : ℝ) =
      if x.1 = a₁ ∨ x.1 = a₂ then (d : ℝ) - 1
      else if x.1 = u_e ∨ x.1 = v_e then (d : ℝ) + 1
      else (d : ℝ) := fun x ↦ by
    let emb : S ↪ W := ⟨Subtype.val, Subtype.coe_injective⟩
    have hcard_eq : H.degree x =
        ((G'.neighborFinset x.1).filter (fun w ↦ w ≠ w₁ ∧ w ≠ w₂)).card := by
      have hmap : (H.neighborFinset x).map emb =
          (G'.neighborFinset x.1).filter (fun w ↦ w ≠ w₁ ∧ w ≠ w₂) := by
        ext w; simp [H, emb, S, SimpleGraph.mem_neighborFinset]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap]
    split_ifs with ha hue
    · rcases ha with hxa1 | hxa2
      · have hda : G'.degree a₁ = d := by
          rw [hdeg_add, ite_eq_right_iff.mpr (fun h ↦ (by simp [ha₁u, ha₁v] at h)),
            hdeg a₁ ha₁w₁ ha₁w₂]
        have hfilt : (G'.neighborFinset x.1).filter (fun w ↦ w ≠ w₁ ∧ w ≠ w₂) =
            (G'.neighborFinset x.1).erase w₁ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨h, h1, _⟩ ↦ ⟨h1, h⟩, fun ⟨h1, h⟩ ↦ ⟨h, h1, by
            rintro rfl; rw [hxa1, G'.adj_comm, hw₂_adj_iff] at h; exact ha₁₂ h⟩⟩
        have hmem : w₁ ∈ G'.neighborFinset x.1 := by
          rw [SimpleGraph.mem_neighborFinset, hxa1, G'.adj_comm, hw₁_adj_iff]
        rw [hcard_eq, hfilt, Finset.card_erase_of_mem hmem,
          SimpleGraph.card_neighborFinset_eq_degree, hxa1, hda, Nat.cast_sub (by omega),
          Nat.cast_one]
      · have hda : G'.degree a₂ = d := by
          rw [hdeg_add, ite_eq_right_iff.mpr (fun h ↦ (by simp [ha₂u, ha₂v] at h)),
            hdeg a₂ ha₂w₁ ha₂w₂]
        have hfilt : (G'.neighborFinset x.1).filter (fun w ↦ w ≠ w₁ ∧ w ≠ w₂) =
            (G'.neighborFinset x.1).erase w₂ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨h, _, h2⟩ ↦ ⟨h2, h⟩, fun ⟨h2, h⟩ ↦ ⟨h, by
            rintro rfl; rw [hxa2, G'.adj_comm, hw₁_adj_iff] at h; exact ha₁₂ h.symm, h2⟩⟩
        have hmem : w₂ ∈ G'.neighborFinset x.1 := by
          rw [SimpleGraph.mem_neighborFinset, hxa2, G'.adj_comm, hw₂_adj_iff]
        rw [hcard_eq, hfilt, Finset.card_erase_of_mem hmem,
          SimpleGraph.card_neighborFinset_eq_degree, hxa2, hda, Nat.cast_sub (by omega),
          Nat.cast_one]
    · have hno12 : ∀ w ∈ G'.neighborFinset x.1, w ≠ w₁ ∧ w ≠ w₂ := fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hw
        constructor <;> rintro rfl <;>
          [exact ha (Or.inl ((hw₁_adj_iff _).mp hw.symm));
           exact ha (Or.inr ((hw₂_adj_iff _).mp hw.symm))]
      rw [hcard_eq, Finset.filter_true_of_mem hno12, SimpleGraph.card_neighborFinset_eq_degree,
        hdeg_add, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hue)), hdeg x.1 x.2.1 x.2.2,
        Nat.cast_add, Nat.cast_one]
    · have hno12 : ∀ w ∈ G'.neighborFinset x.1, w ≠ w₁ ∧ w ≠ w₂ := fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hw
        constructor <;> rintro rfl <;>
          [exact ha (Or.inl ((hw₁_adj_iff _).mp hw.symm));
           exact ha (Or.inr ((hw₂_adj_iff _).mp hw.symm))]
      rw [hcard_eq, Finset.filter_true_of_mem hno12, SimpleGraph.card_neighborFinset_eq_degree,
        hdeg_add, ite_eq_right_iff.mpr (fun h ↦ False.elim (hue h)), hdeg x.1 x.2.1 x.2.2]
  let xa₁ : S := ⟨a₁, ha₁w₁, ha₁w₂⟩
  let xa₂ : S := ⟨a₂, ha₂w₁, ha₂w₂⟩
  let xu : S := ⟨u_e, hw₁u.symm, hw₂u.symm⟩
  let xv : S := ⟨v_e, hw₁v.symm, hw₂v.symm⟩
  have hcardS : (Fintype.card S : ℝ) = (Fintype.card W : ℝ) - 2 := by
    have hnat : Fintype.card S = Fintype.card W - 2 := by
      rw [Fintype.card_of_subtype (Finset.univ \ {w₁, w₂}) (fun w ↦ by simp [S]),
        Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, Finset.card_pair hw₁₂]
    have h2le : 2 ≤ Fintype.card W := by
      simpa [Finset.card_pair hw₁₂] using Finset.card_le_univ ({w₁, w₂} : Finset W)
    rw [hnat, Nat.cast_sub h2le, Nat.cast_ofNat]
  let T : Finset S := {xa₁, xa₂, xu, xv}
  have h1a : xa₁ ∉ ({xa₂, xu, xv} : Finset S) := by simp [xa₁, xa₂, xu, xv, ha₁₂, ha₁u, ha₁v]
  have h2a : xa₂ ∉ ({xu, xv} : Finset S) := by simp [xa₂, xu, xv, ha₂u, ha₂v]
  have h3a : xu ∉ ({xv} : Finset S) := by simp [xu, xv, hu_e]
  have hm_ge : 4 ≤ Fintype.card S := by
    have hT : T.card = 4 := by
      rw [Finset.card_insert_of_notMem h1a, Finset.card_insert_of_notMem h2a,
        Finset.card_insert_of_notMem h3a, Finset.card_singleton]
    exact hT ▸ Finset.card_le_univ T
  have hsum_sq : ∑ x : S, (H.degree x : ℝ) ^ 2 = (Fintype.card S : ℝ) * (d : ℝ) ^ 2 + 4 := by
    have hsum_diff : ∑ x : S, ((H.degree x : ℝ) ^ 2 - (d : ℝ) ^ 2) = 4 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ T)]
      have hrest : ∑ x ∈ Finset.univ \ T, ((H.degree x : ℝ) ^ 2 - (d : ℝ) ^ 2) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, T, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hx
          have h1 : x.1 ≠ a₁ := fun h ↦ hx.1 (Subtype.ext h)
          have h2 : x.1 ≠ a₂ := fun h ↦ hx.2.1 (Subtype.ext h)
          have h3 : x.1 ≠ u_e := fun h ↦ hx.2.2.1 (Subtype.ext h)
          have h4 : x.1 ≠ v_e := fun h ↦ hx.2.2.2 (Subtype.ext h)
          rw [hHdeg x]; simp [h1, h2, h3, h4]
      rw [hrest, zero_add, Finset.sum_insert h1a, Finset.sum_insert h2a,
        Finset.sum_insert h3a, Finset.sum_singleton]
      have hx1 : (H.degree xa₁ : ℝ) = (d : ℝ) - 1 := by rw [hHdeg xa₁]; simp [xa₁]
      have hx2 : (H.degree xa₂ : ℝ) = (d : ℝ) - 1 := by rw [hHdeg xa₂]; simp [xa₂]
      have hxu : (H.degree xu : ℝ) = (d : ℝ) + 1 := by
        rw [hHdeg xu]; simp [xu, ha₁u.symm, ha₂u.symm]
      have hxv : (H.degree xv : ℝ) = (d : ℝ) + 1 := by
        rw [hHdeg xv]; simp [xv, ha₁v.symm, ha₂v.symm]
      rw [hx1, hx2, hxu, hxv]; ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_diff
    linarith
  have hm_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hm_ge4 : (4 : ℝ) ≤ Fintype.card S := by exact_mod_cast hm_ge
  let eps : ℝ := 4 / ((d : ℝ) ^ 2 * (Fintype.card S : ℝ))
  have heps_pos : 0 < eps := by positivity
  have heps_lt3 : eps < 3 := by dsimp [eps]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hsqrt_gt : (d : ℝ) + 4 / (3 * (d : ℝ) * (Fintype.card S : ℝ)) <
      Real.sqrt (((Fintype.card S : ℝ) * (d : ℝ) ^ 2 + 4) / (Fintype.card S : ℝ)) := by
    have hmul : (d : ℝ) * (1 + eps / 3) < (d : ℝ) * Real.sqrt (1 + eps) :=
      mul_lt_mul_of_pos_left (real_sqrt_one_add_gt heps_pos heps_lt3) hd_pos
    have hleft : (d : ℝ) * (1 + eps / 3) =
        (d : ℝ) + 4 / (3 * (d : ℝ) * (Fintype.card S : ℝ)) := by dsimp [eps]; field_simp
    have hright : (d : ℝ) * Real.sqrt (1 + eps) =
        Real.sqrt (((Fintype.card S : ℝ) * (d : ℝ) ^ 2 + 4) / (Fintype.card S : ℝ)) := by
      conv_lhs => rw [← Real.sqrt_sq hd_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; dsimp [eps]; field_simp
    rwa [hleft, hright] at hmul
  have hqavg := sqrt_sum_sq_degree_div_card_le_adjSpectralRadius H
  rw [hsum_sq] at hqavg
  rw [← hcardS]
  exact (hsqrt_gt.trans_le hqavg).trans hlt_G

/-- Exponential lower bound on `T_r t` whenever `t > 1 + eps` with `2 * eps > 1 / (4 d^2)` and
`n ≤ 2 (d - 1) r + 5 d` (`n > 18 d^3`, `3 ≤ d`). -/
theorem chebyshevT_gt_exp_of_lower {r d n : ℕ} {t eps : ℝ}
    (hd : 3 ≤ d) (hn_gt : 18 * d ^ 3 < n)
    (hn_le : (n : ℝ) ≤ 2 * ((d : ℝ) - 1) * (r : ℝ) + 5 * (d : ℝ))
    (heps_pos : 0 < eps) (heps_bound : 1 / (4 * (d : ℝ) ^ 2) < 2 * eps) (ht : 1 + eps < t) :
    Real.exp ((n : ℝ) / (18 * (d : ℝ) ^ 3)) < (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval t := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hn_gt_real : 18 * (d : ℝ) ^ 3 < (n : ℝ) := by exact_mod_cast hn_gt
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_zero : r = 0 := by omega
    rw [hr_zero, Nat.cast_zero, mul_zero, zero_add] at hn_le
    nlinarith [pow_nonneg hd_pos.le 2]
  have ht_ge1 : 1 ≤ |t| := (by linarith : (1 : ℝ) < t).le.trans (le_abs_self t)
  rw [eval_chebyshevT_real_eq_sqrt ht_ge1 r]
  have ht2_gt : 1 / (4 * (d : ℝ) ^ 2) < t ^ 2 - 1 := heps_bound.trans (by nlinarith)
  have hsqrt_gt : 1 / (2 * (d : ℝ)) < Real.sqrt (t ^ 2 - 1) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rwa [show (1 / (2 * (d : ℝ))) ^ 2 = 1 / (4 * (d : ℝ) ^ 2) by ring]
  let x : ℝ := t + Real.sqrt (t ^ 2 - 1)
  let x' : ℝ := t - Real.sqrt (t ^ 2 - 1)
  have hx_gt : 1 + 1 / (2 * (d : ℝ)) < x := by dsimp [x]; linarith
  have hx'_pow_pos : 0 < x' ^ r := by
    have : Real.sqrt (t ^ 2 - 1) < t := (Real.sqrt_lt' (by linarith)).mpr (by linarith)
    exact pow_pos (by dsimp [x']; linarith) r
  let delta : ℝ := 1 / (2 * (d : ℝ))
  let y : ℝ := 1 / (2 * (d : ℝ) + 1)
  have hy_exp : Real.exp y ≤ 1 + delta := by
    have hdelta_pos : 0 < 1 + delta := by dsimp [delta]; positivity
    have hy1 : 1 - y = (1 + delta)⁻¹ := by dsimp [y, delta]; field_simp; ring
    have hadd := Real.add_one_le_exp (-y)
    rw [Real.exp_neg] at hadd
    exact (inv_le_inv₀ hdelta_pos (Real.exp_pos y)).mp (by linarith)
  have hy_lt_x : Real.exp y < x := hy_exp.trans_lt (by simpa [delta] using hx_gt)
  have hpow_gt : Real.exp ((r : ℝ) * y) < x ^ r := by
    have hpow := pow_lt_pow_left₀ hy_lt_x (Real.exp_pos y).le (by omega : r ≠ 0)
    rwa [← Real.exp_nat_mul] at hpow
  have hT_gt : Real.exp ((r : ℝ) * y - 1) < (x ^ r + x' ^ r) / 2 := by
    have h2_lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    have hinv_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [one_div]; exact inv_strictAnti₀ two_pos h2_lt
    have h1 : (Real.exp 1)⁻¹ * Real.exp ((r : ℝ) * y) < (1 / 2) * x ^ r :=
      mul_lt_mul' hinv_lt.le hpow_gt (Real.exp_pos _).le (by positivity)
    have hexp_shift : (Real.exp 1)⁻¹ * Real.exp ((r : ℝ) * y) = Real.exp ((r : ℝ) * y - 1) := by
      rw [Real.exp_sub, div_eq_inv_mul, mul_comm]
    linarith
  have hmargin : (n : ℝ) / (18 * (d : ℝ) ^ 3) < (r : ℝ) * y - 1 := by
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hden_pos : 0 < 2 * ((d : ℝ) - 1) * (2 * (d : ℝ) + 1) := by positivity
    have hden_lt : 2 * ((d : ℝ) - 1) * (2 * (d : ℝ) + 1) < 4 * (d : ℝ) ^ 2 := by nlinarith
    have hry_gt : ((n : ℝ) - 5 * (d : ℝ)) / (4 * (d : ℝ) ^ 2) < (r : ℝ) * y := by
      have hnum_pos : 0 < (n : ℝ) - 5 * (d : ℝ) := by nlinarith [pow_nonneg hd_pos.le 2]
      have h2 := (div_lt_div_of_pos_left hnum_pos hden_pos hden_lt).trans_le
        (div_le_div_of_nonneg_right
          (by linarith : (n : ℝ) - 5 * (d : ℝ) ≤ 2 * ((d : ℝ) - 1) * (r : ℝ)) hden_pos.le)
      have h3 : (2 * ((d : ℝ) - 1) * (r : ℝ)) / (2 * ((d : ℝ) - 1) * (2 * (d : ℝ) + 1)) =
          (r : ℝ) * y := by dsimp [y]; field_simp [hd1.ne']
      exact h3 ▸ h2
    have hmul_gt : 18 * (d : ℝ) ^ 4 < (n : ℝ) * (d : ℝ) := by
      calc 18 * (d : ℝ) ^ 4 = (18 * (d : ℝ) ^ 3) * (d : ℝ) := by ring
        _ < (n : ℝ) * (d : ℝ) := mul_lt_mul_of_pos_right hn_gt_real hd_pos
    have hsub_mul :
        ((n : ℝ) + 18 * (d : ℝ) ^ 3) * 4 < ((n : ℝ) - 5 * (d : ℝ)) * (18 * (d : ℝ)) := by
      nlinarith [pow_nonneg hd_pos.le 2]
    have hcalc : (n : ℝ) / (18 * (d : ℝ) ^ 3) <
        ((n : ℝ) - 5 * (d : ℝ)) / (4 * (d : ℝ) ^ 2) - 1 := by
      rw [lt_sub_iff_add_lt, div_add_one (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have hsq_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
      calc ((n : ℝ) + 18 * (d : ℝ) ^ 3) * (4 * (d : ℝ) ^ 2)
          = ((n : ℝ) + 18 * (d : ℝ) ^ 3) * 4 * (d : ℝ) ^ 2 := by ring
        _ < ((n : ℝ) - 5 * (d : ℝ)) * (18 * (d : ℝ)) * (d : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right hsub_mul hsq_pos
        _ = ((n : ℝ) - 5 * (d : ℝ)) * (18 * (d : ℝ) ^ 3) := by ring
    exact hcalc.trans (by linarith)
  exact (Real.exp_lt_exp.mpr hmargin).trans hT_gt

end SharedHelpers

end Papers.arxiv_2107_14421
