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
public import Papers.arxiv_2107_14421.RingConstruction
public import PaperLib.Combinatorics.SpectralGraph.PrincipalRatio
import Papers.arxiv_2107_14421.GraphOperations

/-!
# Zhang's `Ring_{r, d}` Construction and Spectral Jump Bounds

This module formalizes Constructions `final_1` and `final_2`, Proposition `ring` applied to
`Ring_{r, d} + e`, Lemma `lambda_jump`, and the resulting exponential principal ratio lower bound
for Zhang's family `Ring_{r, d} + e` (`3 ≤ d`) from Section 4.1 of Yueheng Zhang's "On the
principal eigenvector of a graph" (`arXiv:2107.14421`), all under standard Lean axioms.

## Main declarations

- **Zhang's gadget and ring graphs**: `zhangGadget`, `zhangGadget_def`, `zhangRing`,
  `zhangRing_def`, `zhangRing_adj`, `zhangRingAddEdge`, `zhangRingAddEdge_def`,
  `zhangRingAddEdge_adj`, `card_zhangRing_vertices`.
- **Connectivity, regularity, distance, and symmetry**: `zhangGadget_connected`,
  `zhangRing_connected`, `zhangRing_isRegularOfDegree`, `zhangRing_dist_two`,
  `zhangGadgetAddEdgeIso`.
- **Spectral jump and exponential ratio**: `zhangRingAddEdge_lambda_gt`,
  `zhangRingAddEdge_principalRatio_gt_exp`.
-/

public section

namespace Papers.arxiv_2107_14421

open Finset

section ZhangRing

/-- Zhang's gadget `G₂` (`Construction final_1`, `3 ≤ d`) on two `(d + 1)`-cliques `H₁, H₂` plus
two dangling vertices `w₁ = inr (inr 0)` and `w₂ = inr (inr 1)`: remove `{0, 1}` and `{2, 3}`
from `H₁`, remove `{0, 1}` from `H₂`, add cross edges `{H₁.2, H₂.0}` and `{H₁.3, H₂.1}`, and
attach `w₁ ~ H₁.0` and `w₂ ~ H₁.1`. -/
def zhangGadget (d : ℕ) : SimpleGraph (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) where
  Adj x y := match x, y with
    | .inl a, .inl b =>
      a ≠ b ∧
        ¬ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)) ∧
        ¬ ((a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2))
    | .inr (.inl a), .inr (.inl b) =>
      a ≠ b ∧ ¬ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0))
    | .inl a, .inr (.inl b) => (a.val = 2 ∧ b.val = 0) ∨ (a.val = 3 ∧ b.val = 1)
    | .inr (.inl b), .inl a => (a.val = 2 ∧ b.val = 0) ∨ (a.val = 3 ∧ b.val = 1)
    | .inl a, .inr (.inr k) => (a.val = 0 ∧ k = 0) ∨ (a.val = 1 ∧ k = 1)
    | .inr (.inr k), .inl a => (a.val = 0 ∧ k = 0) ∨ (a.val = 1 ∧ k = 1)
    | .inr (.inl _), .inr (.inr _) => False
    | .inr (.inr _), .inr (.inl _) => False
    | .inr (.inr _), .inr (.inr _) => False
  symm.symm x y h := by
    rcases x with a | (a | a) <;> rcases y with b | (b | b) <;>
      simp_all [ne_comm] <;> tauto
  loopless.irrefl x := by
    rcases x with a | (a | a) <;> simp

/-- Definitional unfolding of `zhangGadget`. -/
theorem zhangGadget_def (d : ℕ) :
    zhangGadget d =
      { Adj := fun x y ↦ match x, y with
          | .inl a, .inl b =>
            a ≠ b ∧
              ¬ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)) ∧
              ¬ ((a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2))
          | .inr (.inl a), .inr (.inl b) =>
            a ≠ b ∧ ¬ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0))
          | .inl a, .inr (.inl b) => (a.val = 2 ∧ b.val = 0) ∨ (a.val = 3 ∧ b.val = 1)
          | .inr (.inl b), .inl a => (a.val = 2 ∧ b.val = 0) ∨ (a.val = 3 ∧ b.val = 1)
          | .inl a, .inr (.inr k) => (a.val = 0 ∧ k = 0) ∨ (a.val = 1 ∧ k = 1)
          | .inr (.inr k), .inl a => (a.val = 0 ∧ k = 0) ∨ (a.val = 1 ∧ k = 1)
          | .inr (.inl _), .inr (.inr _) => False
          | .inr (.inr _), .inr (.inl _) => False
          | .inr (.inr _), .inr (.inr _) => False
        symm.symm := fun x y h ↦ by
          rcases x with a | (a | a) <;> rcases y with b | (b | b) <;>
            simp_all [ne_comm] <;> tauto
        loopless.irrefl := fun x h ↦ by
          rcases x with a | (a | a) <;> simp_all } := by
  rfl

/-- Adjacency within `H₁` in `zhangGadget d`. -/
@[simp, grind =]
theorem zhangGadget_adj_inl_inl {d : ℕ} (a b : Fin (d + 1)) :
    (zhangGadget d).Adj (.inl a) (.inl b) ↔
      a ≠ b ∧ ¬ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)) ∧
        ¬ ((a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2)) := Iff.rfl

/-- Adjacency within `H₂` in `zhangGadget d`. -/
@[simp, grind =]
theorem zhangGadget_adj_inr_inl {d : ℕ} (a b : Fin (d + 1)) :
    (zhangGadget d).Adj (.inr (.inl a)) (.inr (.inl b)) ↔
      a ≠ b ∧ ¬ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)) := Iff.rfl

/-- Adjacency from `H₁` to `H₂` in `zhangGadget d`. -/
@[simp, grind =]
theorem zhangGadget_adj_inl_H2 {d : ℕ} (a b : Fin (d + 1)) :
    (zhangGadget d).Adj (.inl a) (.inr (.inl b)) ↔
      (a.val = 2 ∧ b.val = 0) ∨ (a.val = 3 ∧ b.val = 1) := Iff.rfl

/-- Adjacency from `H₂` to `H₁` in `zhangGadget d`. -/
@[simp, grind =]
theorem zhangGadget_adj_H2_inl {d : ℕ} (b a : Fin (d + 1)) :
    (zhangGadget d).Adj (.inr (.inl b)) (.inl a) ↔
      (a.val = 2 ∧ b.val = 0) ∨ (a.val = 3 ∧ b.val = 1) := Iff.rfl

/-- Adjacency from `H₁` to dangling vertices `{w₁, w₂}` in `zhangGadget d`. -/
@[simp, grind =]
theorem zhangGadget_adj_inl_w {d : ℕ} (a : Fin (d + 1)) (k : Fin 2) :
    (zhangGadget d).Adj (.inl a) (.inr (.inr k)) ↔
      (a.val = 0 ∧ k = 0) ∨ (a.val = 1 ∧ k = 1) := Iff.rfl

/-- Adjacency from dangling vertices `{w₁, w₂}` to `H₁` in `zhangGadget d`. -/
@[simp, grind =]
theorem zhangGadget_adj_w_inl {d : ℕ} (k : Fin 2) (a : Fin (d + 1)) :
    (zhangGadget d).Adj (.inr (.inr k)) (.inl a) ↔
      (a.val = 0 ∧ k = 0) ∨ (a.val = 1 ∧ k = 1) := Iff.rfl

/-- No edges between `H₂` and dangling vertices in `zhangGadget d`. -/
@[simp, grind =]
theorem zhangGadget_adj_H2_w {d : ℕ} (a : Fin (d + 1)) (k : Fin 2) :
    (zhangGadget d).Adj (.inr (.inl a)) (.inr (.inr k)) ↔ False := Iff.rfl

/-- No edges between dangling vertices and `H₂` in `zhangGadget d`. -/
@[simp, grind =]
theorem zhangGadget_adj_w_H2 {d : ℕ} (k : Fin 2) (a : Fin (d + 1)) :
    (zhangGadget d).Adj (.inr (.inr k)) (.inr (.inl a)) ↔ False := Iff.rfl

/-- No edges between the two dangling vertices in `zhangGadget d`. -/
@[simp, grind =]
theorem zhangGadget_adj_w_w {d : ℕ} (k l : Fin 2) :
    (zhangGadget d).Adj (.inr (.inr k)) (.inr (.inr l)) ↔ False := Iff.rfl

/-- Decidable adjacency relation for `zhangGadget d`. -/
instance instDecidableRelZhangGadgetAdj (d : ℕ) : DecidableRel (zhangGadget d).Adj :=
  fun x y ↦ match x, y with
    | .inl a, .inl b => decidable_of_iff' _ (zhangGadget_adj_inl_inl a b)
    | .inr (.inl a), .inr (.inl b) => decidable_of_iff' _ (zhangGadget_adj_inr_inl a b)
    | .inl a, .inr (.inl b) => decidable_of_iff' _ (zhangGadget_adj_inl_H2 a b)
    | .inr (.inl b), .inl a => decidable_of_iff' _ (zhangGadget_adj_H2_inl b a)
    | .inl a, .inr (.inr k) => decidable_of_iff' _ (zhangGadget_adj_inl_w a k)
    | .inr (.inr k), .inl a => decidable_of_iff' _ (zhangGadget_adj_w_inl k a)
    | .inr (.inl a), .inr (.inr k) => isFalse (zhangGadget_adj_H2_w a k).mp
    | .inr (.inr k), .inr (.inl a) => isFalse (zhangGadget_adj_w_H2 k a).mp
    | .inr (.inr k), .inr (.inr l) => isFalse (zhangGadget_adj_w_w k l).mp

/-- Zhang's `Ring_{r, d}` graph (`Construction final_1`), obtained by attaching `zhangGadget d`
at its dangling vertices `w₁ = inr (inr 0)` and `w₂ = inr (inr 1)` to `P_{2r+1} □ K_{d-1}`. -/
def zhangRing (r d : ℕ) :
    SimpleGraph ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2)) :=
  ringWithGadget r d (zhangGadget d) (.inr (.inr 0)) (.inr (.inr 1))

/-- Definitional unfolding of `zhangRing`. -/
theorem zhangRing_def (r d : ℕ) :
    zhangRing r d = ringWithGadget r d (zhangGadget d) (.inr (.inr 0)) (.inr (.inr 1)) := by
  rfl

/-- Characterization of adjacency in `zhangRing r d`. -/
@[simp, grind =]
theorem zhangRing_adj (r d : ℕ)
    {x y : (Fin (2 * r + 1) × Fin (d - 1)) ⊕ (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2)} :
    (zhangRing r d).Adj x y ↔
      (ringWithGadget r d (zhangGadget d) (.inr (.inr 0)) (.inr (.inr 1))).Adj x y := by
  rfl

/-- Decidable adjacency relation for `zhangRing r d`. -/
instance instDecidableRelZhangRingAdj (r d : ℕ) : DecidableRel (zhangRing r d).Adj :=
  fun _ _ ↦ decidable_of_iff' _ (zhangRing_adj r d)

/-- Zhang's perturbed graph `Ring_{r, d} + e` (`Construction final_2`), obtained by adding the
removed edge `{H₁.2, H₁.3}` back into `zhangRing r d`. -/
def zhangRingAddEdge (r d : ℕ) :
    SimpleGraph ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2)) :=
  addEdge (zhangRing r d) (.inr (.inl (2 : Fin (d + 1)))) (.inr (.inl (3 : Fin (d + 1))))

/-- Definitional unfolding of `zhangRingAddEdge`. -/
theorem zhangRingAddEdge_def (r d : ℕ) :
    zhangRingAddEdge r d =
      addEdge (zhangRing r d) (.inr (.inl (2 : Fin (d + 1)))) (.inr (.inl (3 : Fin (d + 1)))) := by
  rfl

/-- Characterization of adjacency in `zhangRingAddEdge r d`. -/
@[simp, grind =]
theorem zhangRingAddEdge_adj (r d : ℕ)
    {x y : (Fin (2 * r + 1) × Fin (d - 1)) ⊕ (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2)} :
    (zhangRingAddEdge r d).Adj x y ↔
      (addEdge (zhangRing r d)
        (.inr (.inl (2 : Fin (d + 1)))) (.inr (.inl (3 : Fin (d + 1))))).Adj x y := by
  rfl

/-- Decidable adjacency relation for `zhangRingAddEdge r d`. -/
instance instDecidableRelZhangRingAddEdgeAdj (r d : ℕ) :
    DecidableRel (zhangRingAddEdge r d).Adj :=
  fun _ _ ↦ decidable_of_iff' _ (zhangRingAddEdge_adj r d)

/-- Vertex count of `zhangRing r d` and `zhangRingAddEdge r d`:
`(2 * r + 1) * (d - 1) + 2 * (d + 1) + 2`. -/
theorem card_zhangRing_vertices (r d : ℕ) :
    Fintype.card ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2)) =
      (2 * r + 1) * (d - 1) + 2 * (d + 1) + 2 := by
  rw [card_ringWithGadget_vertices]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- For `3 ≤ d`, `zhangGadget d` is connected. -/
theorem zhangGadget_connected {d : ℕ} (hd : 3 ≤ d) : (zhangGadget d).Connected := by
  have : Nonempty (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) := ⟨.inl 0⟩
  refine ⟨fun x y ↦ ?_⟩
  have hreach (z : Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) :
      (zhangGadget d).Reachable (.inl 0) z := by
    let p0 : Fin (d + 1) := ⟨0, by omega⟩
    let p1 : Fin (d + 1) := ⟨1, by omega⟩
    let p2 : Fin (d + 1) := ⟨2, by omega⟩
    let p3 : Fin (d + 1) := ⟨3, by omega⟩
    have h02 : (zhangGadget d).Adj (.inl p0) (.inl p2) := by
      simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]
      dsimp [p0, p2]; omega
    have h21 : (zhangGadget d).Adj (.inl p2) (.inl p1) := by
      simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]
      dsimp [p2, p1]; omega
    have h03 : (zhangGadget d).Adj (.inl p0) (.inl p3) := by
      simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]
      dsimp [p0, p3]; omega
    have hz0 : (0 : Fin (d + 1)) = p0 := rfl
    rw [hz0]
    rcases z with a | (b | k)
    · by_cases ha0 : a.val = 0
      · have : a = p0 := Fin.ext ha0; subst this; exact SimpleGraph.Reachable.refl _
      · by_cases ha1 : a.val = 1
        · have : a = p1 := Fin.ext ha1; subst this; exact h02.reachable.trans h21.reachable
        · have h0a : (zhangGadget d).Adj (.inl p0) (.inl a) := by
            simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]
            dsimp [p0]; omega
          exact h0a.reachable
    · have h2H0 : (zhangGadget d).Adj (.inl p2) (.inr (.inl p0)) := by simp [p2, p0]
      have h3H1 : (zhangGadget d).Adj (.inl p3) (.inr (.inl p1)) := by simp [p3, p1]
      by_cases hb0 : b.val = 0
      · have : b = p0 := Fin.ext hb0; subst this; exact h02.reachable.trans h2H0.reachable
      · by_cases hb1 : b.val = 1
        · have : b = p1 := Fin.ext hb1; subst this; exact h03.reachable.trans h3H1.reachable
        · have hH0b : (zhangGadget d).Adj (.inr (.inl p0)) (.inr (.inl b)) := by
            simp only [zhangGadget_adj_inr_inl, ne_eq, Fin.ext_iff]
            dsimp [p0]; omega
          exact (h02.reachable.trans h2H0.reachable).trans hH0b.reachable
    · fin_cases k
      · have h0w0 : (zhangGadget d).Adj (.inl p0) (.inr (.inr 0)) := by simp [p0]
        exact h0w0.reachable
      · have h1w1 : (zhangGadget d).Adj (.inl p1) (.inr (.inr 1)) := by simp [p1]
        exact (h02.reachable.trans h21.reachable).trans h1w1.reachable
  exact (hreach x).symm.trans (hreach y)

private lemma zhangGadget_neighborFinset_w0 {d : ℕ} (hd : 3 ≤ d) :
    (zhangGadget d).neighborFinset (.inr (.inr 0)) = {.inl ⟨0, by omega⟩} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  rcases y with a | (a | k)
  · simp only [zhangGadget_adj_w_inl, Sum.inl.injEq]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact Fin.ext h
      · cases h
    · intro h; subst h; simp
  · simp
  · simp

private lemma zhangGadget_neighborFinset_w1 {d : ℕ} (hd : 3 ≤ d) :
    (zhangGadget d).neighborFinset (.inr (.inr 1)) = {.inl ⟨1, by omega⟩} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  rcases y with a | (a | k)
  · simp only [zhangGadget_adj_w_inl, Sum.inl.injEq]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · cases h
      · exact Fin.ext h
    · intro h; subst h; simp
  · simp
  · simp

private lemma card_fin_filter_ne_single {n : ℕ} (a : Fin n) :
    (Finset.univ.filter fun c : Fin n ↦ c ≠ a).card = n - 1 := by
  rw [Finset.filter_ne' Finset.univ a, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

private lemma card_fin_filter_ne_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (Finset.univ.filter fun c : Fin n ↦ c ≠ a ∧ c ≠ b).card = n - 2 := by
  have heq : Finset.univ.filter (fun c : Fin n ↦ c ≠ a ∧ c ≠ b) =
      (Finset.univ.erase a).erase b := by
    ext c; simp [and_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma card_fin_filter_eq {n : ℕ} (a : Fin n) :
    (Finset.univ.filter fun c : Fin n ↦ c = a).card = 1 := by
  rw [Finset.filter_eq' Finset.univ a]
  simp

private lemma zhangGadget_degree_split {d : ℕ} (w : Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) :
    (zhangGadget d).degree w =
      (Finset.univ.filter fun c : Fin (d + 1) ↦ (zhangGadget d).Adj w (.inl c)).card +
      (Finset.univ.filter fun c : Fin (d + 1) ↦ (zhangGadget d).Adj w (.inr (.inl c))).card +
      (∑ k : Fin 2, if (zhangGadget d).Adj w (.inr (.inr k)) then 1 else 0) := by
  have hset : (zhangGadget d).neighborFinset w = Finset.univ.filter ((zhangGadget d).Adj w) := by
    ext y; simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter, add_assoc]

private lemma zhangGadget_degree_other {d : ℕ} (hd : 3 ≤ d)
    (w : Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2)
    (hw0 : w ≠ .inr (.inr 0)) (hw1 : w ≠ .inr (.inr 1)) :
    (zhangGadget d).degree w = d := by
  rw [zhangGadget_degree_split]
  rcases w with a | (b | k)
  · rw [Fin.sum_univ_two]
    by_cases ha0 : a.val = 0
    · have h1 : (Finset.univ.filter fun c : Fin (d + 1) ↦
          (zhangGadget d).Adj (.inl a) (.inl c)) =
          Finset.univ.filter fun c : Fin (d + 1) ↦ c ≠ a ∧ c ≠ ⟨1, by omega⟩ :=
        Finset.filter_congr fun c _ ↦ by
          simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]; omega
      have h2 : (Finset.univ.filter fun c : Fin (d + 1) ↦
          (zhangGadget d).Adj (.inl a) (.inr (.inl c))) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun c _ ↦ by
          simp only [zhangGadget_adj_inl_H2]; omega
      rw [h1, h2, Finset.card_empty,
        card_fin_filter_ne_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      simp [zhangGadget_adj_inl_w, ha0]; omega
    · by_cases ha1 : a.val = 1
      · have h1 : (Finset.univ.filter fun c : Fin (d + 1) ↦
            (zhangGadget d).Adj (.inl a) (.inl c)) =
            Finset.univ.filter fun c : Fin (d + 1) ↦ c ≠ a ∧ c ≠ ⟨0, by omega⟩ :=
          Finset.filter_congr fun c _ ↦ by
            simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]; omega
        have h2 : (Finset.univ.filter fun c : Fin (d + 1) ↦
            (zhangGadget d).Adj (.inl a) (.inr (.inl c))) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun c _ ↦ by
            simp only [zhangGadget_adj_inl_H2]; omega
        rw [h1, h2, Finset.card_empty,
          card_fin_filter_ne_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        simp [zhangGadget_adj_inl_w, ha1]; omega
      · by_cases ha2 : a.val = 2
        · have h1 : (Finset.univ.filter fun c : Fin (d + 1) ↦
              (zhangGadget d).Adj (.inl a) (.inl c)) =
              Finset.univ.filter fun c : Fin (d + 1) ↦ c ≠ a ∧ c ≠ ⟨3, by omega⟩ :=
            Finset.filter_congr fun c _ ↦ by
              simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]; omega
          have h2 : (Finset.univ.filter fun c : Fin (d + 1) ↦
              (zhangGadget d).Adj (.inl a) (.inr (.inl c))) =
              Finset.univ.filter fun c : Fin (d + 1) ↦ c = ⟨0, by omega⟩ :=
            Finset.filter_congr fun c _ ↦ by
              simp only [zhangGadget_adj_inl_H2, Fin.ext_iff]; omega
          rw [h1, h2,
            card_fin_filter_ne_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
            card_fin_filter_eq]
          simp [zhangGadget_adj_inl_w, ha0, ha1]; omega
        · by_cases ha3 : a.val = 3
          · have h1 : (Finset.univ.filter fun c : Fin (d + 1) ↦
                (zhangGadget d).Adj (.inl a) (.inl c)) =
                Finset.univ.filter fun c : Fin (d + 1) ↦ c ≠ a ∧ c ≠ ⟨2, by omega⟩ :=
              Finset.filter_congr fun c _ ↦ by
                simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]; omega
            have h2 : (Finset.univ.filter fun c : Fin (d + 1) ↦
                (zhangGadget d).Adj (.inl a) (.inr (.inl c))) =
                Finset.univ.filter fun c : Fin (d + 1) ↦ c = ⟨1, by omega⟩ :=
              Finset.filter_congr fun c _ ↦ by
                simp only [zhangGadget_adj_inl_H2, Fin.ext_iff]; omega
            rw [h1, h2,
              card_fin_filter_ne_pair
                (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
              card_fin_filter_eq]
            simp [zhangGadget_adj_inl_w, ha0, ha1]; omega
          · have h1 : (Finset.univ.filter fun c : Fin (d + 1) ↦
                (zhangGadget d).Adj (.inl a) (.inl c)) =
                Finset.univ.filter fun c : Fin (d + 1) ↦ c ≠ a :=
              Finset.filter_congr fun c _ ↦ by
                simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]; omega
            have h2 : (Finset.univ.filter fun c : Fin (d + 1) ↦
                (zhangGadget d).Adj (.inl a) (.inr (.inl c))) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun c _ ↦ by
                simp only [zhangGadget_adj_inl_H2]; omega
            rw [h1, h2, Finset.card_empty, card_fin_filter_ne_single]
            simp [zhangGadget_adj_inl_w, ha0, ha1]
  · have hsum_w : (∑ k : Fin 2, if (zhangGadget d).Adj (.inr (.inl b)) (.inr (.inr k))
        then 1 else 0) = 0 := by simp
    rw [hsum_w]
    by_cases hb0 : b.val = 0
    · have h1 : (Finset.univ.filter fun c : Fin (d + 1) ↦
          (zhangGadget d).Adj (.inr (.inl b)) (.inl c)) =
          Finset.univ.filter fun c : Fin (d + 1) ↦ c = ⟨2, by omega⟩ :=
        Finset.filter_congr fun c _ ↦ by
          simp only [zhangGadget_adj_H2_inl, Fin.ext_iff]; omega
      have h2 : (Finset.univ.filter fun c : Fin (d + 1) ↦
          (zhangGadget d).Adj (.inr (.inl b)) (.inr (.inl c))) =
          Finset.univ.filter fun c : Fin (d + 1) ↦ c ≠ b ∧ c ≠ ⟨1, by omega⟩ :=
        Finset.filter_congr fun c _ ↦ by
          simp only [zhangGadget_adj_inr_inl, ne_eq, Fin.ext_iff]; omega
      rw [h1, h2, card_fin_filter_eq,
        card_fin_filter_ne_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      omega
    · by_cases hb1 : b.val = 1
      · have h1 : (Finset.univ.filter fun c : Fin (d + 1) ↦
            (zhangGadget d).Adj (.inr (.inl b)) (.inl c)) =
            Finset.univ.filter fun c : Fin (d + 1) ↦ c = ⟨3, by omega⟩ :=
          Finset.filter_congr fun c _ ↦ by
            simp only [zhangGadget_adj_H2_inl, Fin.ext_iff]; omega
        have h2 : (Finset.univ.filter fun c : Fin (d + 1) ↦
            (zhangGadget d).Adj (.inr (.inl b)) (.inr (.inl c))) =
            Finset.univ.filter fun c : Fin (d + 1) ↦ c ≠ b ∧ c ≠ ⟨0, by omega⟩ :=
          Finset.filter_congr fun c _ ↦ by
            simp only [zhangGadget_adj_inr_inl, ne_eq, Fin.ext_iff]; omega
        rw [h1, h2, card_fin_filter_eq,
          card_fin_filter_ne_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        omega
      · have h1 : (Finset.univ.filter fun c : Fin (d + 1) ↦
            (zhangGadget d).Adj (.inr (.inl b)) (.inl c)) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun c _ ↦ by
            simp only [zhangGadget_adj_H2_inl]; omega
        have h2 : (Finset.univ.filter fun c : Fin (d + 1) ↦
            (zhangGadget d).Adj (.inr (.inl b)) (.inr (.inl c))) =
            Finset.univ.filter fun c : Fin (d + 1) ↦ c ≠ b :=
          Finset.filter_congr fun c _ ↦ by
            simp only [zhangGadget_adj_inr_inl, ne_eq, Fin.ext_iff]; omega
        rw [h1, h2, Finset.card_empty, card_fin_filter_ne_single]; omega
  · fin_cases k <;> [exact absurd rfl hw0; exact absurd rfl hw1]

/-- For `3 ≤ d`, `zhangRing r d` is connected. -/
theorem zhangRing_connected (r : ℕ) {d : ℕ} (hd : 3 ≤ d) : (zhangRing r d).Connected :=
  ringWithGadget_connected (zhangGadget_connected hd)

/-- For `3 ≤ d`, `zhangRing r d` is `d`-regular. -/
theorem zhangRing_isRegularOfDegree (r : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    (zhangRing r d).IsRegularOfDegree d := by
  have hreg := ringWithGadget_isRegularOfDegree (r := r) (d := d) (G₂ := zhangGadget d)
    (v₁ := .inr (.inr 0)) (v₂ := .inr (.inr 1)) (by omega) (by simp) ?_ ?_
    (zhangGadget_degree_other hd)
  · intro x
    have h1 := hreg x
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1 ⊢
    convert h1 using 2
    ext y
    simp [SimpleGraph.mem_neighborFinset, zhangRing_adj]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, zhangGadget_neighborFinset_w0 hd,
      Finset.card_singleton]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, zhangGadget_neighborFinset_w1 hd,
      Finset.card_singleton]

/-- In `zhangRing r d` (`3 ≤ d`), the added-edge endpoints `H₁.2` and `H₁.3` are at distance `2`. -/
theorem zhangRing_dist_two (r : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    (zhangRing r d).dist (.inr (.inl (2 : Fin (d + 1)))) (.inr (.inl (3 : Fin (d + 1)))) = 2 := by
  let u2 : Fin (d + 1) := ⟨2, by omega⟩
  let u3 : Fin (d + 1) := ⟨3, by omega⟩
  have hu2 : (2 : Fin (d + 1)) = u2 := by
    apply Fin.ext; change 2 % (d + 1) = 2; exact Nat.mod_eq_of_lt (by omega)
  have hu3 : (3 : Fin (d + 1)) = u3 := by
    apply Fin.ext; change 3 % (d + 1) = 3; exact Nat.mod_eq_of_lt (by omega)
  rw [hu2, hu3]
  refine ringWithGadget_dist_two_inr (z := .inl ⟨0, by omega⟩)
    (by simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]; dsimp [u2, u3]; omega) ?_ ?_ ?_
  · simp only [zhangGadget_adj_inl_inl, not_and, not_not]; intro _ _; dsimp [u2, u3]; left; simp
  · simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]; dsimp [u2]; omega
  · simp only [zhangGadget_adj_inl_inl, ne_eq, Fin.ext_iff]; dsimp [u3]; omega

private def swap01 (d : ℕ) (hd : 3 ≤ d) (a : Fin (d + 1)) : Fin (d + 1) :=
  if a.val = 0 then ⟨1, by omega⟩ else if a.val = 1 then ⟨0, by omega⟩ else a

private lemma swap01_val {d : ℕ} (hd : 3 ≤ d) (a : Fin (d + 1)) :
    (swap01 d hd a).val = if a.val = 0 then 1 else if a.val = 1 then 0 else a.val := by
  dsimp [swap01]; split_ifs <;> rfl

private lemma swap01_invol {d : ℕ} (hd : 3 ≤ d) (a : Fin (d + 1)) :
    swap01 d hd (swap01 d hd a) = a := by
  apply Fin.ext; rw [swap01_val, swap01_val]
  by_cases h0 : a.val = 0
  · simp [h0]
  · by_cases h1 : a.val = 1 <;> simp [h0, h1]

private def swap0123 (d : ℕ) (hd : 3 ≤ d) (a : Fin (d + 1)) : Fin (d + 1) :=
  if a.val = 0 then ⟨1, by omega⟩
  else if a.val = 1 then ⟨0, by omega⟩
  else if a.val = 2 then ⟨3, by omega⟩
  else if a.val = 3 then ⟨2, by omega⟩
  else a

private lemma swap0123_val {d : ℕ} (hd : 3 ≤ d) (a : Fin (d + 1)) :
    (swap0123 d hd a).val =
      if a.val = 0 then 1
      else if a.val = 1 then 0
      else if a.val = 2 then 3
      else if a.val = 3 then 2
      else a.val := by
  dsimp [swap0123]; split_ifs <;> rfl

private lemma swap0123_invol {d : ℕ} (hd : 3 ≤ d) (a : Fin (d + 1)) :
    swap0123 d hd (swap0123 d hd a) = a := by
  apply Fin.ext; rw [swap0123_val, swap0123_val]
  by_cases h0 : a.val = 0
  · simp [h0]
  · by_cases h1 : a.val = 1
    · simp [h1]
    · by_cases h2 : a.val = 2
      · simp [h2]
      · by_cases h3 : a.val = 3 <;> simp [h0, h1, h2, h3]

private def zhangSwapFun (d : ℕ) (hd : 3 ≤ d) :
    Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2 → Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2
  | .inl a => .inl (swap0123 d hd a)
  | .inr (.inl b) => .inr (.inl (swap01 d hd b))
  | .inr (.inr k) => .inr (.inr (1 - k))

private lemma zhangSwapFun_invol {d : ℕ} (hd : 3 ≤ d)
    (x : Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) :
    zhangSwapFun d hd (zhangSwapFun d hd x) = x := by
  rcases x with a | (b | k)
  · exact congrArg Sum.inl (swap0123_invol hd a)
  · exact congrArg (Sum.inr ∘ Sum.inl) (swap01_invol hd b)
  · fin_cases k <;> rfl

private lemma zhangGadget_adj_swap {d : ℕ} (hd : 3 ≤ d)
    (x y : Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) :
    (zhangGadget d).Adj (zhangSwapFun d hd x) (zhangSwapFun d hd y) ↔
      (zhangGadget d).Adj x y := by
  have hs1 : ∀ a b : Fin (d + 1), swap01 d hd a = swap01 d hd b ↔ a = b := fun a b ↦
    ⟨fun h ↦ by simpa [swap01_invol hd] using congrArg (swap01 d hd) h, congrArg _⟩
  have hs2 : ∀ a b : Fin (d + 1), swap0123 d hd a = swap0123 d hd b ↔ a = b := fun a b ↦
    ⟨fun h ↦ by simpa [swap0123_invol hd] using congrArg (swap0123 d hd) h, congrArg _⟩
  have hv01 (a : Fin (d + 1)) :
      ((swap01 d hd a).val = 0 ↔ a.val = 1) ∧ ((swap01 d hd a).val = 1 ↔ a.val = 0) := by
    rw [swap01_val]
    by_cases h0 : a.val = 0
    · simp [h0]
    · by_cases h1 : a.val = 1 <;> simp [h0, h1]
  have hv23 (a : Fin (d + 1)) :
      ((swap0123 d hd a).val = 0 ↔ a.val = 1) ∧
      ((swap0123 d hd a).val = 1 ↔ a.val = 0) ∧
      ((swap0123 d hd a).val = 2 ↔ a.val = 3) ∧
      ((swap0123 d hd a).val = 3 ↔ a.val = 2) := by
    rw [swap0123_val]
    by_cases h0 : a.val = 0
    · simp [h0]
    · by_cases h1 : a.val = 1
      · simp [h1]
      · by_cases h2 : a.val = 2
        · simp [h2]
        · by_cases h3 : a.val = 3 <;> simp [h0, h1, h2, h3]
  rcases x with a | (a | k) <;> rcases y with b | (b | l) <;> dsimp [zhangSwapFun]
  · simp only [zhangGadget_adj_inl_inl, ne_eq, hs2 a b]
    refine and_congr Iff.rfl (and_congr (not_congr ?_) (not_congr ?_))
    · rw [(hv23 a).1, (hv23 a).2.1, (hv23 b).1, (hv23 b).2.1, or_comm]
    · rw [(hv23 a).2.2.1, (hv23 a).2.2.2, (hv23 b).2.2.1, (hv23 b).2.2.2, or_comm]
  · simp only [zhangGadget_adj_inl_H2, (hv23 a).2.2.1, (hv23 a).2.2.2, (hv01 b).1, (hv01 b).2]
    exact or_comm
  · simp only [zhangGadget_adj_inl_w, (hv23 a).1, (hv23 a).2.1]
    fin_cases l <;> [simp [or_comm]; simp [or_comm]]
  · simp only [zhangGadget_adj_H2_inl, (hv23 b).2.2.1, (hv23 b).2.2.2, (hv01 a).1, (hv01 a).2]
    exact or_comm
  · simp only [zhangGadget_adj_inr_inl, ne_eq, hs1 a b, (hv01 a).1, (hv01 a).2,
      (hv01 b).1, (hv01 b).2]
    exact and_congr Iff.rfl (not_congr or_comm)
  · simp
  · simp only [zhangGadget_adj_w_inl, (hv23 b).1, (hv23 b).2.1]
    fin_cases k <;> [simp [or_comm]; simp [or_comm]]
  · simp
  · simp

/-- Symmetry automorphism of `addEdge (zhangGadget d) (.inl 2) (.inl 3)` swapping the dangling
vertices `w₁ ↔ w₂`. -/
def zhangGadgetAddEdgeIso {d : ℕ} (hd : 3 ≤ d) :
    addEdge (zhangGadget d) (.inl (2 : Fin (d + 1))) (.inl (3 : Fin (d + 1))) ≃g
      addEdge (zhangGadget d) (.inl (2 : Fin (d + 1))) (.inl (3 : Fin (d + 1))) where
  toFun := zhangSwapFun d hd
  invFun := zhangSwapFun d hd
  left_inv := zhangSwapFun_invol hd
  right_inv := zhangSwapFun_invol hd
  map_rel_iff' {x y} := by
    let u2 : Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2 := .inl (2 : Fin (d + 1))
    let u3 : Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2 := .inl (3 : Fin (d + 1))
    have h2v : ((2 : Fin (d + 1))).val = 2 := by
      change 2 % (d + 1) = 2; exact Nat.mod_eq_of_lt (by omega)
    have h3v : ((3 : Fin (d + 1))).val = 3 := by
      change 3 % (d + 1) = 3; exact Nat.mod_eq_of_lt (by omega)
    have h2 : zhangSwapFun d hd u2 = u3 := by
      apply congrArg Sum.inl; apply Fin.ext
      rw [swap0123_val, h2v, h3v]; simp
    have h3 : zhangSwapFun d hd u3 = u2 := by
      simpa [h2] using zhangSwapFun_invol hd u2
    have h_eq : ∀ z : Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2,
        (zhangSwapFun d hd z = u2 ↔ z = u3) ∧ (zhangSwapFun d hd z = u3 ↔ z = u2) := fun z ↦
      ⟨⟨fun hz ↦ by simpa [h2, zhangSwapFun_invol hd z] using congrArg (zhangSwapFun d hd) hz,
          fun hz ↦ hz ▸ h3⟩,
       ⟨fun hz ↦ by simpa [h3, zhangSwapFun_invol hd z] using congrArg (zhangSwapFun d hd) hz,
          fun hz ↦ hz ▸ h2⟩⟩
    change (addEdge (zhangGadget d) u2 u3).Adj (zhangSwapFun d hd x) (zhangSwapFun d hd y) ↔
      (addEdge (zhangGadget d) u2 u3).Adj x y
    simp only [addEdge_adj, zhangGadget_adj_swap hd,
      (h_eq x).1, (h_eq x).2, (h_eq y).1, (h_eq y).2]
    exact or_congr Iff.rfl (and_congr Iff.rfl or_comm)

private lemma adjSpectralRadius_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] :
    G₁.adjSpectralRadius = G₂.adjSpectralRadius := by
  subst h; exact SimpleGraph.adjSpectralRadius_congr d₁ d₂

private lemma principalEigenvector_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] :
    G₁.principalEigenvector = G₂.principalEigenvector := by
  subst h; exact SimpleGraph.principalEigenvector_congr d₁ d₂

/-- Lemma `lambda_jump`: for `3 ≤ d`, `λ₁(Ring_{r, d} + e) > d + 2 / (3 * d * (d + 1))`. -/
theorem zhangRingAddEdge_lambda_gt (r : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    (d : ℝ) + 2 / (3 * (d : ℝ) * ((d : ℝ) + 1)) < (zhangRingAddEdge r d).adjSpectralRadius := by
  let u2 : Fin (d + 1) := ⟨2, by omega⟩
  let u3 : Fin (d + 1) := ⟨3, by omega⟩
  have hu2 : (2 : Fin (d + 1)) = u2 := by
    apply Fin.ext; change 2 % (d + 1) = 2; exact Nat.mod_eq_of_lt (by omega)
  have hu3 : (3 : Fin (d + 1)) = u3 := by
    apply Fin.ext; change 3 % (d + 1) = 3; exact Nat.mod_eq_of_lt (by omega)
  have hcard :
      ((Fintype.card (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) : ℝ) - 2) =
        2 * ((d : ℝ) + 1) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have hmain := ringWithGadget_addEdge_lambda_gt (r := r) (d := d)
    (G₂ := zhangGadget d) (w₁ := .inr (.inr 0)) (w₂ := .inr (.inr 1))
    (u_e := .inl u2) (v_e := .inl u3)
    (a₁ := .inl ⟨0, by omega⟩) (a₂ := .inl ⟨1, by omega⟩)
    hd (zhangGadget_connected hd)
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)
    (by simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]; omega)
    (by simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]; dsimp [u2]; omega)
    (by simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]; dsimp [u3]; omega)
    (by simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]; dsimp [u2]; omega)
    (by simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]; dsimp [u3]; omega)
    (by simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]; dsimp [u2, u3]; omega)
    (by simp only [zhangGadget_adj_inl_inl, not_and, not_not]; intro _ _; dsimp [u2, u3]; left
        exact ⟨rfl, rfl⟩)
    (zhangGadget_neighborFinset_w0 hd) (zhangGadget_neighborFinset_w1 hd)
    (zhangGadget_degree_other hd)
  rw [hcard] at hmain
  have heq : 4 / (3 * (d : ℝ) * (2 * ((d : ℝ) + 1))) = 2 / (3 * (d : ℝ) * ((d : ℝ) + 1)) := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [heq] at hmain
  have hG_eq : zhangRingAddEdge r d =
      addEdge (ringWithGadget r d (zhangGadget d) (.inr (.inr 0)) (.inr (.inr 1)))
        (.inr (.inl u2)) (.inr (.inl u3)) := by
    rw [zhangRingAddEdge_def, zhangRing_def, hu2, hu3]
  have hrad := adjSpectralRadius_eq_of_eq hG_eq
  exact hrad.symm ▸ hmain

/-- Proposition `ring`: for `3 ≤ d` and `0 ≤ j ≤ r`, the principal eigenvector layer ratio along
the symmetric ring of `zhangRingAddEdge r d` equals
`T_j ((λ₁(Ring_{r, d} + e) - d + 2) / 2)`. -/
theorem zhangRingAddEdge_chebyshev_ratio {r d : ℕ} (hd : 3 ≤ d) {j : ℕ} (hj : j ≤ r) :
    (zhangRingAddEdge r d).principalEigenvector (ringLayerRep r d (by omega) j hj) /
        (zhangRingAddEdge r d).principalEigenvector
          (ringLayerRep r d (by omega) 0 (Nat.zero_le r)) =
      (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval
        (((zhangRingAddEdge r d).adjSpectralRadius - (d : ℝ) + 2) / 2) := by
  let G₂' := addEdge (zhangGadget d) (.inl (2 : Fin (d + 1))) (.inl (3 : Fin (d + 1)))
  let G' := ringWithGadget r d G₂' (.inr (.inr 0)) (.inr (.inr 1))
  have hEq : zhangRingAddEdge r d = G' := by
    rw [zhangRingAddEdge_def, zhangRing_def, addEdge_ringWithGadget_inr]
  have hG'_conn : G'.Connected :=
    ringWithGadget_connected (Connected.addEdge (zhangGadget_connected hd) _ _)
  have hratio_eq := ringWithGadget_chebyshev_ratio (r := r) (d := d) (G₂ := G₂')
    (v₁ := .inr (.inr 0)) (v₂ := .inr (.inr 1)) (by omega) hG'_conn
    (zhangGadgetAddEdgeIso hd) rfl rfl (j := j) hj
  change G'.principalEigenvector (ringLayerRep r d (by omega) j hj) /
      G'.principalEigenvector (ringLayerRep r d (by omega) 0 (Nat.zero_le r)) =
    (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval ((G'.adjSpectralRadius - (d : ℝ) + 2) / 2)
    at hratio_eq
  have hpeq :
      G'.principalEigenvector (ringLayerRep r d (by omega) j hj) /
          G'.principalEigenvector (ringLayerRep r d (by omega) 0 (Nat.zero_le r)) =
        (zhangRingAddEdge r d).principalEigenvector (ringLayerRep r d (by omega) j hj) /
          (zhangRingAddEdge r d).principalEigenvector
            (ringLayerRep r d (by omega) 0 (Nat.zero_le r)) := by
    rw [principalEigenvector_eq_of_eq hEq.symm]
  have hreq : G'.adjSpectralRadius = (zhangRingAddEdge r d).adjSpectralRadius :=
    adjSpectralRadius_eq_of_eq hEq.symm
  rw [hpeq, hreq] at hratio_eq
  exact hratio_eq

/-- Exponential principal ratio lower bound for Zhang's `Ring_{r, d} + e` (`3 ≤ d`) whenever
the total vertex count exceeds `18 * d ^ 3`. -/
theorem zhangRingAddEdge_principalRatio_gt_exp {r d : ℕ} (hd : 3 ≤ d)
    (hn : 18 * d ^ 3 < (2 * r + 1) * (d - 1) + 2 * (d + 1) + 2) :
    Real.exp ((((2 * r + 1) * (d - 1) + 2 * (d + 1) + 2 : ℕ) : ℝ) / (18 * (d : ℝ) ^ 3)) <
      (zhangRingAddEdge r d).principalRatio := by
  have hEq : zhangRingAddEdge r d =
      ringWithGadget r d
        (addEdge (zhangGadget d) (.inl (2 : Fin (d + 1))) (.inl (3 : Fin (d + 1))))
        (.inr (.inr 0)) (.inr (.inr 1)) := by
    rw [zhangRingAddEdge_def, zhangRing_def, addEdge_ringWithGadget_inr]
  have hG_conn : (zhangRingAddEdge r d).Connected :=
    hEq ▸ ringWithGadget_connected (Connected.addEdge (zhangGadget_connected hd) _ _)
  have hratio_eq := zhangRingAddEdge_chebyshev_ratio (r := r) hd le_rfl
  have hrat_le :
      (zhangRingAddEdge r d).principalEigenvector (ringLayerRep r d (by omega) r le_rfl) /
        (zhangRingAddEdge r d).principalEigenvector
          (ringLayerRep r d (by omega) 0 (Nat.zero_le r)) ≤
      (zhangRingAddEdge r d).principalRatio :=
    hG_conn.div_le_principalRatio _ _
  have hlam := zhangRingAddEdge_lambda_gt r hd
  have hdiv : 2 / (3 * (d : ℝ) * ((d : ℝ) + 1)) = 2 * (1 / (3 * (d : ℝ) * ((d : ℝ) + 1))) := by
    ring
  have ht_gt : 1 + 1 / (3 * (d : ℝ) * ((d : ℝ) + 1)) <
      ((zhangRingAddEdge r d).adjSpectralRadius - (d : ℝ) + 2) / 2 := by
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have heps_pos : 0 < 1 / (3 * (d : ℝ) * ((d : ℝ) + 1)) := by positivity
  have heps_bound : 1 / (4 * (d : ℝ) ^ 2) < 2 * (1 / (3 * (d : ℝ) * ((d : ℝ) + 1))) := by
    rw [show 2 * (1 / (3 * (d : ℝ) * ((d : ℝ) + 1))) = 2 / (3 * (d : ℝ) * ((d : ℝ) + 1)) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let n : ℕ := (2 * r + 1) * (d - 1) + 2 * (d + 1) + 2
  have hn_le : (n : ℝ) ≤ 2 * ((d : ℝ) - 1) * (r : ℝ) + 5 * (d : ℝ) := by
    have hn_eq : (n : ℝ) = 2 * ((d : ℝ) - 1) * (r : ℝ) + 3 * (d : ℝ) + 3 := by
      dsimp [n]
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      push_cast; rw [hd1]; ring
    linarith
  have hexp := chebyshevT_gt_exp_of_lower hd hn hn_le heps_pos heps_bound ht_gt
  rw [← hratio_eq] at hexp
  exact hexp.trans_le hrat_le

end ZhangRing

end Papers.arxiv_2107_14421
