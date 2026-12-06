module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Rade T. Živaljević, "Bier
   spheres of extremal volume and generalized permutohedra", arXiv:2108.00618,
   https://arxiv.org/abs/2108.00618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00618.BistellarVolume
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.Hull

import PaperLib.Topology.BorsukUlam.OctahedralTucker
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Van Kampen–Flores Polytope and Balanced Van Kampen–Flores Theorem

Formalization of Section 2, Part 3 (Corollary 6 and Theorem 7, lines 384–408)
of `arXiv:2108.00618v1` (`bier_fans-3.tex`) under standard Lean
axioms: the Van Kampen–Flores polytope equals every balanced Bier starshaped body
(`starBody_eq_vkfPolytope_of_isBalancedComplex`, `iUnion_starBody_eq_vkfPolytope`) and the
Balanced Van Kampen–Flores theorem of Jojić–Panina–Živaljević (`balanced_van_kampen_flores`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2108_00618

open Finset Function MeasureTheory PreAbstractSimplicialComplex Set
open scoped BigOperators Pointwise

/-! ### 1. The Van Kampen–Flores polytope -/

private lemma sum_eq_zero_of_isCircuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} (hb : IsCircuit b) : ∑ k : Fin n, b k = 0 := by
  have hker : (fun _ : Fin n ↦ (1 : ℝ)) ∈ LinearMap.ker (circuitCombination b) :=
    (isCircuit_iff.mp hb).2.2 ▸ Submodule.subset_span (Set.mem_singleton _)
  simpa [LinearMap.mem_ker, circuitCombination_apply] using hker

private lemma sum_stdCircuit {n : ℕ} (hn : 1 ≤ n) : ∑ k : Fin n, stdCircuit (n := n) k = 0 := by
  ext j; rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, Submodule.coe_zero]
  simp_rw [stdCircuit_apply]
  simp [Finset.sum_sub_distrib, Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

private lemma mem_cone_bierSimplex_of_coeffs {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} {S T : Finset (Fin n)} (hST : Disjoint S T) {c : Fin n → ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hcs : ∀ k ∉ S ∪ T, c k = 0) (hcle : ∑ k : Fin n, c k ≤ 1) :
    ∑ k : Fin n, c k • (if k ∈ T then -b k else b k) ∈
      convexHull ℝ (insert (0 : E) (bierSimplex b S T)) := by
  classical
  let sgn : Fin n → E := fun k ↦ if k ∈ T then -b k else b k
  let v : Option (Fin n) → E := fun | none => 0 | some k => if k ∈ S ∪ T then sgn k else 0
  let w : Option (Fin n) → ℝ := fun | none => 1 - ∑ k : Fin n, c k | some k => c k
  have hsum := (convex_convexHull ℝ (insert (0 : E) (bierSimplex b S T))).sum_mem
    (t := Finset.univ) (w := w) (z := v)
    (fun o _ ↦ match o with | none => sub_nonneg.mpr hcle | some k => hc0 k)
    (by simp [w, Fintype.sum_option])
    (fun o _ ↦ subset_convexHull ℝ _ (match o with
      | none => Set.mem_insert 0 _
      | some k => by
        dsimp only [v]; split_ifs with hk
        · rw [bierSimplex_def]; refine Set.mem_insert_of_mem _ (subset_convexHull ℝ _ ?_)
          exact (Finset.mem_union.mp hk).elim
            (fun h ↦ Or.inl ⟨k, h, by simp [sgn, Finset.disjoint_left.mp hST h]⟩)
            (fun h ↦ Or.inr ⟨k, h, by simp [sgn, h]⟩)
        · exact Set.mem_insert 0 _))
  rwa [Fintype.sum_option, show w none • v none = 0 by simp [v], zero_add,
    Finset.sum_congr rfl fun k _ ↦ show w (some k) • v (some k) = c k • sgn k by
      dsimp only [w, v]; split_ifs with hk <;> [rfl; simp [hcs k hk]]] at hsum

private lemma zero_mem_vkfPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (hn : 1 ≤ n) (b : Fin n → E) : (0 : E) ∈ vkfPolytope b := by
  rw [vkfPolytope_def]; let k₀ : Fin n := ⟨0, hn⟩
  simpa [← smul_add] using convex_convexHull ℝ (Set.range b ∪ Set.range (-b))
    (subset_convexHull ℝ _ (Or.inl ⟨k₀, rfl⟩)) (subset_convexHull ℝ _ (Or.inr ⟨k₀, rfl⟩))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)

/-- Every Bier starshaped body `starBody b K` is contained in the Van Kampen–Flores polytope
`vkfPolytope b` whenever `1 ≤ n`. -/
theorem starBody_subset_vkfPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (hn : 1 ≤ n) (b : Fin n → E) (K : PreAbstractSimplicialComplex (Fin n)) :
    starBody b K ⊆ vkfPolytope b := by
  have h0 := zero_mem_vkfPolytope hn b
  intro x hx; rw [starBody_def] at hx; rcases hx with rfl | hx
  · exact h0
  · simp only [Set.mem_iUnion] at hx; obtain ⟨σ, _, hxσ⟩ := hx; rw [vkfPolytope_def] at h0 ⊢
    refine convexHull_min (Set.insert_subset_iff.mpr ⟨h0, ?_⟩) (convex_convexHull ℝ _) hxσ
    rw [bierSimplex_def]; exact convexHull_mono
      (Set.union_subset_union (Set.image_subset_range b _) (Set.image_subset_range (-b) _))

/-- The Van Kampen–Flores polytope `vkfPolytope b` is centrally symmetric: `-Ω = Ω`. -/
theorem neg_vkfPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (b : Fin n → E) :
    -vkfPolytope b = vkfPolytope b := by
  rw [vkfPolytope_def, ← convexHull_neg]; congr 1; ext x
  simp only [Set.mem_neg, Set.mem_union, Set.mem_range, Pi.neg_apply]
  exact ⟨fun h ↦ h.elim (fun ⟨y, hy⟩ ↦ Or.inr ⟨y, by simp [hy]⟩)
      (fun ⟨y, hy⟩ ↦ Or.inl ⟨y, by simpa using hy⟩),
    fun h ↦ h.elim (fun ⟨y, hy⟩ ↦ Or.inr ⟨y, by simp [hy]⟩)
      (fun ⟨y, hy⟩ ↦ Or.inl ⟨y, by simp [← hy]⟩)⟩

private lemma mem_vkfPolytope_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (hn : 1 ≤ n) (b : Fin n → E) {x : E} :
    x ∈ vkfPolytope b ↔
      ∃ c : Fin n → ℝ, (∑ k : Fin n, |c k| ≤ 1) ∧ x = ∑ k : Fin n, c k • b k := by
  let R : Set E := {y | ∃ c : Fin n → ℝ, (∑ k : Fin n, |c k| ≤ 1) ∧ y = ∑ k : Fin n, c k • b k}
  have hR : Convex ℝ R := by
    rintro _ ⟨c₁, h1, rfl⟩ _ ⟨c₂, h2, rfl⟩ u v hu hv huv
    refine ⟨fun k ↦ u * c₁ k + v * c₂ k, ?_,
      by simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩
    calc ∑ k : Fin n, |u * c₁ k + v * c₂ k|
        ≤ ∑ k : Fin n, (u * |c₁ k| + v * |c₂ k|) := Finset.sum_le_sum fun k _ ↦
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
      _ ≤ 1 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; nlinarith
  constructor
  · intro hx; rw [vkfPolytope_def] at hx; refine convexHull_min (fun y hy ↦ ?_) hR hx; classical
    have hs (i : Fin n) (r : ℝ) (hr : |r| ≤ 1) : r • b i ∈ R := ⟨Pi.single i r,
      by rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp)]; simpa, by simp⟩
    rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [by simpa using hs i 1 (by norm_num), by simpa using hs i (-1) (by norm_num)]
  · rintro ⟨c, hcle, rfl⟩; classical
    let v : Option (Fin n) → E := fun | none => 0 | some k => if 0 ≤ c k then b k else -b k
    let w : Option (Fin n) → ℝ := fun | none => 1 - ∑ k : Fin n, |c k| | some k => |c k|
    have hcv : Convex ℝ (vkfPolytope b) := vkfPolytope_def b ▸ convex_convexHull ℝ _
    have hsum := hcv.sum_mem (t := Finset.univ) (w := w) (z := v)
      (fun (o : Option (Fin n)) _ ↦ match o with
        | none => sub_nonneg.mpr hcle | some k => abs_nonneg _)
      (by simp [w, Fintype.sum_option]) (fun (o : Option (Fin n)) _ ↦ match o with
        | none => zero_mem_vkfPolytope hn b
        | some k => by
          rw [vkfPolytope_def]; refine subset_convexHull ℝ _ ?_
          dsimp only [v]; split_ifs <;> [exact Or.inl ⟨k, rfl⟩; exact Or.inr ⟨k, rfl⟩])
    rwa [Fintype.sum_option, show w none • v none = 0 by simp [v], zero_add,
      Finset.sum_congr rfl fun k _ ↦ show w (some k) • v (some k) = c k • b k by
        dsimp only [w, v]; split_ifs with hk
        exacts [by rw [abs_of_nonneg hk],
          by rw [abs_of_neg (not_le.mp hk), neg_smul, smul_neg, neg_neg]]] at hsum

private lemma sum_abs_sub_le_of_median {n : ℕ} (c : Fin n → ℝ) (β : ℝ)
    (hlt : 2 * (Finset.univ.filter fun k : Fin n ↦ c k < β).card ≤ n)
    (hgt : 2 * (Finset.univ.filter fun k : Fin n ↦ β < c k).card ≤ n) :
    ∑ k : Fin n, |c k - β| ≤ ∑ k : Fin n, |c k| := by
  have nonneg_case : ∀ (d : Fin n → ℝ) (γ : ℝ), 0 ≤ γ →
      2 * (Finset.univ.filter fun k : Fin n ↦ d k < γ).card ≤ n →
      ∑ k : Fin n, |d k - γ| ≤ ∑ k : Fin n, |d k| := fun d γ hγ hdl ↦ by
    let A : Finset (Fin n) := Finset.univ.filter fun k ↦ d k < γ
    have hA_card : 2 * A.card ≤ n := hdl
    have hA_le : (A.card : ℝ) ≤ (Aᶜ.card : ℝ) := by
      have hcard := Finset.card_add_card_compl A; rw [Fintype.card_fin] at hcard
      exact_mod_cast (by omega : A.card ≤ Aᶜ.card)
    calc ∑ k : Fin n, |d k - γ|
        = ∑ k ∈ A, |d k - γ| + ∑ k ∈ Aᶜ, |d k - γ| := (Finset.sum_add_sum_compl A _).symm
      _ ≤ ∑ k ∈ A, (|d k| + γ) + ∑ k ∈ Aᶜ, (|d k| - γ) := add_le_add
          (Finset.sum_le_sum fun _ _ ↦ (abs_sub _ _).trans (by rw [abs_of_nonneg hγ]))
          (Finset.sum_le_sum fun k hk ↦ by
            have hle : γ ≤ d k := by simpa [A, not_lt] using hk
            rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (hγ.trans hle)])
      _ = (∑ k : Fin n, |d k|) + ((A.card : ℝ) - (Aᶜ.card : ℝ)) * γ := by
          rw [← Finset.sum_add_sum_compl A (fun k ↦ |d k|)]
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, nsmul_eq_mul]; ring
      _ ≤ ∑ k : Fin n, |d k| :=
          by linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hA_le) hγ]
  rcases le_total 0 β with hβ | hβ
  · exact nonneg_case c β hβ hlt
  · refine (Finset.sum_congr rfl fun k _ ↦ by
        rw [← abs_neg (c k - β)]; congr 1; simp [sub_eq_add_neg]; ring).trans_le
      ((nonneg_case (-c) (-β) (neg_nonneg.mpr hβ) (by simpa [neg_lt_neg_iff] using hgt)).trans_eq
        (Finset.sum_congr rfl fun k _ ↦ abs_neg (c k)))

private lemma le_sort_of_symm_le {n : ℕ} {c : Fin n → ℝ} {k i : Fin n}
    (h : (Tuple.sort c).symm k ≤ i) : c k ≤ c (Tuple.sort c i) := by
  simpa using Tuple.monotone_sort c h

private lemma sort_le_of_le_symm {n : ℕ} {c : Fin n → ℝ} {i k : Fin n}
    (h : i ≤ (Tuple.sort c).symm k) : c (Tuple.sort c i) ≤ c k := by
  simpa using Tuple.monotone_sort c h

private lemma card_filter_lt_le_of_sort {n : ℕ} (c : Fin n → ℝ) (r : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ c k < c (Tuple.sort c r)).card ≤ r.1 := by
  let π := Tuple.sort c
  have hle : (Finset.univ.filter fun k : Fin n ↦ c k < c (π r)).card ≤ (Finset.Iio r).card := by
    refine Finset.card_le_card_of_injOn π.symm (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ π.symm.injective h)
    rw [Finset.coe_Iio, Set.mem_Iio]; rw [Finset.coe_filter] at hk; by_contra! hge
    linarith [sort_le_of_le_symm hge, hk.2]
  simpa [Fin.card_Iio] using hle

private lemma card_filter_gt_le_of_sort {n : ℕ} (c : Fin n → ℝ) (r : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ c (Tuple.sort c r) < c k).card ≤ n - (r.1 + 1) := by
  let π := Tuple.sort c
  have hle :
      (Finset.univ.filter fun k : Fin n ↦ c (π r) < c k).card ≤ (Finset.Iic r)ᶜ.card := by
    refine Finset.card_le_card_of_injOn π.symm (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ π.symm.injective h)
    rw [Finset.coe_compl, Finset.coe_Iic, Set.mem_compl_iff, Set.mem_Iic]
    rw [Finset.coe_filter] at hk; intro hle'; linarith [le_sort_of_symm_le hle', hk.2]
  simpa [Finset.card_compl, Fintype.card_fin, Fin.card_Iic] using hle

/-- Every balanced simplicial complex is a proper simplicial complex (`1 ≤ n` and `univ ∉ K`). -/
theorem isProperComplex_of_isBalancedComplex {n : ℕ} (hn : 1 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsBalancedComplex K) :
    IsProperComplex K := by
  refine isProperComplex_iff.mpr ⟨hn, fun hu ↦ ?_⟩
  rcases isBalancedComplex_iff.mp hK with ⟨m, rfl, rfl⟩ | ⟨m, hm, rfl, _, hupp⟩
  · have hle := (mem_skeletonComplex_iff.mp hu).2; simp at hle; omega
  · have hle := (mem_skeletonComplex_iff.mp (hupp hu)).2; simp at hle; omega

/-- The Alexander dual of a balanced simplicial complex is balanced. -/
theorem isBalancedComplex_alexanderDual {n : ℕ} (hn : 1 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsBalancedComplex K) :
    IsBalancedComplex K.alexanderDual := by
  rw [isBalancedComplex_iff]
  rcases isBalancedComplex_iff.mp hK with ⟨m, rfl, rfl⟩ | ⟨m, hm, rfl, hlow, hupp⟩
  · refine Or.inl ⟨m, rfl, SetLike.ext fun S ↦ ?_⟩
    rw [mem_alexanderDual_compl_iff, mem_skeletonComplex_iff, mem_skeletonComplex_iff]
    refine ⟨fun ⟨hSne, hne, hnot⟩ ↦ ⟨hSne, ?_⟩, fun ⟨hSne, hSle⟩ ↦ ⟨hSne,
      fun hu ↦ by subst hu; simp at hSle; omega,
      fun h ↦ by have hc := h.2; rw [Finset.card_compl, Fintype.card_fin] at hc; omega⟩⟩
    by_contra! hgt; exact hnot ⟨Finset.nonempty_iff_ne_empty.mpr fun hc ↦
      hne ((Finset.compl_eq_empty_iff S).mp hc),
      by rw [Finset.card_compl, Fintype.card_fin]; omega⟩
  · refine Or.inr ⟨m, hm, rfl, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
    · obtain ⟨hSne, hSle⟩ := mem_skeletonComplex_iff.mp hS
      refine mem_alexanderDual_compl_iff.mpr ⟨hSne, fun hu ↦ by subst hu; simp at hSle; omega,
        fun hSc ↦ by have hc := (mem_skeletonComplex_iff.mp (hupp hSc)).2
                     rw [Finset.card_compl, Fintype.card_fin] at hc; omega⟩
    · obtain ⟨hSne, hne, hSc⟩ := mem_alexanderDual_compl_iff.mp hS
      refine mem_skeletonComplex_iff.mpr ⟨hSne, ?_⟩
      by_contra! hgt; exact hSc <| hlow (mem_skeletonComplex_iff.mpr
        ⟨Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hne ((Finset.compl_eq_empty_iff S).mp hc),
          by rw [Finset.card_compl, Fintype.card_fin]; omega⟩)

private lemma mem_dual_faceIdeal_iff {n : ℕ} (hn : 1 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hu : (Finset.univ : Finset (Fin n)) ∉ K)
    (T : Finset (Fin n)) :
    (T : Set (Fin n)) ∈ K.alexanderDual.faceIdeal ↔
      ((Tᶜ : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [faceIdeal_alexanderDual hu, LowerSet.mem_alexanderDual_iff, ← Finset.coe_compl]

private lemma exists_balanced_bier_shift {n : ℕ} (hn : 1 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsBalancedComplex K) (c : Fin n → ℝ) :
    ∃ β : ℝ,
      ((Finset.univ.filter fun k : Fin n ↦ β < c k : Finset (Fin n)) : Set (Fin n)) ∈
        K.faceIdeal ∧
      ((Finset.univ.filter fun k : Fin n ↦ c k < β : Finset (Fin n)) : Set (Fin n)) ∈
        K.alexanderDual.faceIdeal ∧
      ∑ k : Fin n, |c k - β| ≤ ∑ k : Fin n, |c k| := by
  have hu : (Finset.univ : Finset (Fin n)) ∉ K :=
    (isProperComplex_iff.mp (isProperComplex_of_isBalancedComplex hn hK)).2
  rcases isBalancedComplex_iff.mp hK with ⟨m, rfl, rfl⟩ | ⟨m, hm, rfl, hlow, hupp⟩
  · let r : Fin (2 * m + 1) := ⟨m, by omega⟩; let β : ℝ := c (Tuple.sort c r)
    have hS : (Finset.univ.filter fun k ↦ β < c k).card ≤ m :=
      (card_filter_gt_le_of_sort c r).trans (by dsimp only [r]; omega)
    have hT : (Finset.univ.filter fun k ↦ c k < β).card ≤ m :=
      (card_filter_lt_le_of_sort c r).trans (by dsimp only [r]; omega)
    refine ⟨β, coe_mem_faceIdeal_skeletonComplex_iff.mpr hS, (mem_dual_faceIdeal_iff (by omega)
      hu _).mpr ?_, sum_abs_sub_le_of_median c β (by omega) (by omega)⟩
    rw [coe_mem_faceIdeal_skeletonComplex_iff, Finset.card_compl, Fintype.card_fin]; omega
  · let π := Tuple.sort c; let r₁ : Fin (2 * m) := ⟨m - 1, by omega⟩
    let r₂ : Fin (2 * m) := ⟨m, by omega⟩; let β₁ : ℝ := c (π r₁); let β₂ : ℝ := c (π r₂)
    have hS₁ : (Finset.univ.filter fun k ↦ β₁ < c k).card ≤ m :=
      (card_filter_gt_le_of_sort c r₁).trans (by dsimp only [r₁]; omega)
    have hT₁ : (Finset.univ.filter fun k ↦ c k < β₁).card ≤ m - 1 :=
      (card_filter_lt_le_of_sort c r₁).trans (by dsimp only [r₁]; omega)
    have hS₂ : (Finset.univ.filter fun k ↦ β₂ < c k).card ≤ m - 1 :=
      (card_filter_gt_le_of_sort c r₂).trans (by dsimp only [r₂]; omega)
    have hT₂ : (Finset.univ.filter fun k ↦ c k < β₂).card ≤ m :=
      (card_filter_lt_le_of_sort c r₂).trans (by dsimp only [r₂]; omega)
    by_cases hmem : ((Finset.univ.filter fun k : Fin (2 * m) ↦ β₁ < c k :
        Finset (Fin (2 * m))) : Set (Fin (2 * m))) ∈ K.faceIdeal
    · refine ⟨β₁, hmem, (mem_dual_faceIdeal_iff (by omega) hu _).mpr fun hc ↦ ?_,
        sum_abs_sub_le_of_median c β₁ (by omega) (by omega)⟩
      have hsub : (((Finset.univ.filter fun k ↦ c k < β₁)ᶜ : Finset (Fin (2 * m))) :
          Set (Fin (2 * m))) ∈ (skeletonComplex (2 * m) m).faceIdeal := faceIdeal_mono hupp hc
      rw [coe_mem_faceIdeal_skeletonComplex_iff, Finset.card_compl, Fintype.card_fin] at hsub
      omega
    · refine ⟨β₂, faceIdeal_mono hlow (coe_mem_faceIdeal_skeletonComplex_iff.mpr hS₂),
        (mem_dual_faceIdeal_iff (by omega) hu _).mpr fun hc ↦ ?_,
        sum_abs_sub_le_of_median c β₂ (by omega) (by omega)⟩
      have hsub : (Finset.univ.filter fun k ↦ c k < β₂) ⊆
          (Finset.univ.filter fun k ↦ β₁ < c k)ᶜ := fun k hk ↦ by
        rw [Finset.mem_compl, Finset.mem_filter]; intro ⟨_, hlt⟩
        have hk2 : c k < c (π r₂) := (Finset.mem_filter.mp hk).2
        have hj2 : (π.symm k).1 < m := by
          by_contra! hge; linarith [sort_le_of_le_symm (show r₂ ≤ π.symm k from hge)]
        linarith [le_sort_of_symm_le
          (Fin.le_def.mpr (by dsimp only [r₁]; omega : (π.symm k).1 ≤ r₁.1))]
      exact hmem (K.faceIdeal.lower (Finset.coe_subset.mpr (Finset.subset_compl_comm.mp hsub)) hc)

/-- For any balanced simplicial complex `K` and any zero-sum family `b : Fin n → E`, the
Van Kampen–Flores polytope `vkfPolytope b` is contained in `starBody b K`. -/
theorem vkfPolytope_subset_starBody_of_isBalancedComplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 1 ≤ n) {b : Fin n → E} (hb : ∑ k : Fin n, b k = 0)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsBalancedComplex K) :
    vkfPolytope b ⊆ starBody b K := by
  intro x hx; obtain ⟨c, hcle, rfl⟩ := (mem_vkfPolytope_iff hn b).mp hx
  obtain ⟨β, hS, hT, hsum_le⟩ := exists_balanced_bier_shift hn hK c
  let c' : Fin n → ℝ := fun k ↦ c k - β
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ β < c k
  let T : Finset (Fin n) := Finset.univ.filter fun k ↦ c k < β
  have hST : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h2 h1
  rw [show ∑ k : Fin n, c k • b k = ∑ k : Fin n, c' k • b k by
    simp only [c', sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hb, smul_zero, sub_zero],
    starBody_def]
  by_cases hST_empty : S = ∅ ∧ T = ∅
  · refine Or.inl (Finset.sum_eq_zero fun k _ ↦ ?_)
    have hS0 : k ∉ S := hST_empty.1 ▸ Finset.notMem_empty k
    have hT0 : k ∉ T := hST_empty.2 ▸ Finset.notMem_empty k
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hS0 hT0
    simp [c', le_antisymm (not_lt.mp hT0) (not_lt.mp hS0)]
  · refine Or.inr (Set.mem_iUnion₂.mpr ⟨S.disjSum T, ?_, ?_⟩)
    · rw [bierSphere_def, disjSum_mem_deletedJoin_iff]
      refine ⟨by rw [Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty]; tauto,
        coe_mem_faceIdeal_iff.mp hS, coe_mem_faceIdeal_iff.mp hT, hST⟩
    · rw [toLeft_disjSum, toRight_disjSum, show ∑ k : Fin n, c' k • b k =
          ∑ k : Fin n, |c' k| • (if k ∈ T then -b k else b k) from
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hkT : k ∈ T
          · have hklt : c' k < 0 := sub_neg.mpr (Finset.mem_filter.mp hkT).2
            simp only [hkT, ↓reduceIte, abs_of_neg hklt, smul_neg, neg_smul, neg_neg]
          · have hkge : 0 ≤ c' k := sub_nonneg.mpr <|
              not_lt.mp fun h ↦ hkT (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
            simp only [hkT, ↓reduceIte, abs_of_nonneg hkge]]
      refine mem_cone_bierSimplex_of_coeffs hST (fun _ ↦ abs_nonneg _) (fun k hk ↦ ?_)
        (hsum_le.trans hcle)
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hk; push Not at hk
      simp [c', le_antisymm (hk.1 (Finset.mem_univ k)) (hk.2 (Finset.mem_univ k))]

/-- For any balanced simplicial complex `K` and any zero-sum family `b : Fin n → E` (`1 ≤ n`),
`starBody b K = vkfPolytope b`. -/
theorem starBody_eq_vkfPolytope_of_isBalancedComplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 1 ≤ n) {b : Fin n → E} (hb : ∑ k : Fin n, b k = 0)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsBalancedComplex K) :
    starBody b K = vkfPolytope b :=
  Set.Subset.antisymm (starBody_subset_vkfPolytope hn b K)
    (vkfPolytope_subset_starBody_of_isBalancedComplex hn hb hK)

/-- Circuit specialization: for any circuit `b : Fin n → E` and balanced complex `K`,
`starBody b K = vkfPolytope b`. -/
theorem starBody_eq_vkfPolytope_of_isCircuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} (hb : IsCircuit b) {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsBalancedComplex K) : starBody b K = vkfPolytope b :=
  starBody_eq_vkfPolytope_of_isBalancedComplex (isCircuit_iff.mp hb).1
    (sum_eq_zero_of_isCircuit hb) hK

/-- Canonical specialization in `ConvexBody.zeroSumSubspace n`: for every balanced complex `K`,
`canonicalStarBody K = canonicalVkfPolytope n`. -/
theorem canonicalStarBody_eq_canonicalVkfPolytope_of_isBalancedComplex {n : ℕ} (hn : 1 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsBalancedComplex K) :
    canonicalStarBody K = canonicalVkfPolytope n := by
  rw [canonicalStarBody_def, canonicalVkfPolytope_def]
  exact starBody_eq_vkfPolytope_of_isBalancedComplex hn (sum_stdCircuit hn) hK

/-- The union of `starBody b K` over all proper simplicial complexes `K` on `Fin n` equals
`vkfPolytope b`. -/
theorem iUnion_starBody_eq_vkfPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (hn : 1 ≤ n) {b : Fin n → E} (hb : ∑ k : Fin n, b k = 0) :
    (⋃ (K : PreAbstractSimplicialComplex (Fin n)) (_ : IsProperComplex K), starBody b K) =
      vkfPolytope b := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun K _ ↦ starBody_subset_vkfPolytope hn b K) ?_
  let K₀ := skeletonComplex n (n / 2)
  have hK₀_bal : IsBalancedComplex K₀ := by
    rw [isBalancedComplex_iff]; rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · refine Or.inr ⟨m, by omega, rfl, fun _ hS ↦ ?_, fun _ hS ↦ ?_⟩ <;>
        obtain ⟨h1, h2⟩ := mem_skeletonComplex_iff.mp hS <;>
        exact mem_skeletonComplex_iff.mpr ⟨h1, by omega⟩
    · refine Or.inl ⟨m, rfl, ?_⟩; dsimp only [K₀]; rw [show (2 * m + 1) / 2 = m by omega]
  exact (vkfPolytope_subset_starBody_of_isBalancedComplex hn hb hK₀_bal).trans
    (Set.subset_iUnion₂ (s := fun K _ ↦ starBody b K) K₀
      (isProperComplex_of_isBalancedComplex hn hK₀_bal))

/-! ### 2. The Balanced Van Kampen–Flores Theorem -/

private def posPart {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ := max (x i) 0
private def sPos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin n, posPart x i
private noncomputable def posSupp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < x i
private noncomputable def negSupp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i < 0
private lemma sPos_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ sPos x :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
private lemma continuous_sPos {n : ℕ} : Continuous (sPos (n := n)) :=
  continuous_finsetSum _ fun i _ ↦ ((EuclideanSpace.proj i).continuous).max continuous_const
private lemma posSupp_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : posSupp (-x) = negSupp x := by
  ext i; simp [posSupp, negSupp]
private lemma negSupp_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : negSupp (-x) = posSupp x := by
  ext i; simp [posSupp, negSupp]
private lemma disjoint_posSupp_negSupp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (posSupp x) (negSupp x) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
private lemma card_posSupp_add_card_negSupp_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (posSupp x).card + (negSupp x).card ≤ n := by
  rw [← Finset.card_union_of_disjoint (disjoint_posSupp_negSupp x)]
  simpa [Fintype.card_fin] using Finset.card_le_univ (posSupp x ∪ negSupp x)

private lemma sPos_pos_of_mem_sphere_of_eq {n : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (heq : sPos x.1 = sPos (-x.1)) :
    0 < sPos x.1 := by
  have hne : x.1 ≠ 0 := fun h0 ↦ by have h := mem_sphere_zero_iff_norm.mp x.2; simp [h0] at h
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x.1 i ≠ 0 := by by_contra! h0; exact hne (PiLp.ext h0)
  have hpos (z : EuclideanSpace ℝ (Fin n)) (hz : 0 < z i) : 0 < sPos z := lt_of_lt_of_le
    (lt_max_of_lt_left hz) (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i))
  rcases lt_or_gt_of_ne hi with hlt | hgt
  exacts [heq ▸ hpos (-x.1) (by simpa using hlt), hpos x.1 hgt]

private noncomputable def posSimplex {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : 0 < sPos x) :
    Convexity.StdSimplex ℝ (Fin n) where
  weights := Finsupp.onFinset Finset.univ (fun i ↦ (sPos x)⁻¹ * posPart x i) (by simp)
  nonneg := fun i ↦ by
    change 0 ≤ Finsupp.onFinset Finset.univ (fun j ↦ (sPos x)⁻¹ * posPart x j) (by simp) i
    rw [Finsupp.onFinset_apply]
    exact mul_nonneg (inv_nonneg.mpr hx.le) (le_max_right _ _)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.onFinset_apply, ← Finset.mul_sum]; exact inv_mul_cancel₀ hx.ne'

private lemma posSimplex_weights_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : 0 < sPos x)
    (i : Fin n) : (posSimplex x hx).weights i = (sPos x)⁻¹ * posPart x i := by simp [posSimplex]

private lemma support_posSimplex {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : 0 < sPos x) :
    (posSimplex x hx).weights.support = posSupp x := by
  ext i; rw [Finsupp.mem_support_iff, posSimplex_weights_apply, posSupp, Finset.mem_filter]
  simp [hx.ne', posPart]

private noncomputable def extPos {n m : ℕ}
    (f : Convexity.StdSimplex ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin m) : ℝ :=
  if hx : 0 < sPos x then sPos x * f (posSimplex x hx) k else 0

private lemma continuous_extPos {n m : ℕ} (hn : 1 ≤ n)
    {f : Convexity.StdSimplex ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Continuous f)
    (k : Fin m) : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ extPos f x k) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g : Convexity.StdSimplex ℝ (Fin n) → ℝ := fun p ↦ f p k
  have hg : Continuous g := (EuclideanSpace.proj k).continuous.comp hf
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ p, |g p| ≤ C₀ := fun p ↦ (hC p (Set.mem_univ p)).trans (le_max_left _ _)
  rw [continuous_iff_continuousAt]; intro x₀; by_cases hx₀ : 0 < sPos x₀
  · let U : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < sPos x}
    have hpMap : Continuous (fun x : U ↦ posSimplex x.1 x.2) := by
      rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous_iff]
      refine continuous_pi fun i ↦ ?_
      change Continuous fun x : U ↦ (posSimplex x.1 x.2).weights i
      simp_rw [posSimplex_weights_apply]
      exact ((continuous_sPos.comp continuous_subtype_val).inv₀ fun x ↦ x.2.ne').mul
        (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).max continuous_const)
    have hcontU : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ extPos f x k) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((continuous_sPos.comp continuous_subtype_val).mul (hg.comp hpMap)).congr fun x ↦ ?_
      dsimp only [Set.domRestrict_apply, extPos, g]; split_ifs with hx
      exacts [rfl, absurd x.2 hx]
    exact hcontU.continuousAt ((isOpen_lt continuous_const continuous_sPos).mem_nhds hx₀)
  · have hs0 : sPos x₀ = 0 := le_antisymm (not_lt.mp hx₀) (sPos_nonneg x₀)
    have hlim : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ C₀ * sPos x) (nhds x₀)
        (nhds 0) := by rw [← mul_zero C₀, ← hs0]; exact continuous_sPos.continuousAt.const_mul C₀
    rw [ContinuousAt, show extPos f x₀ k = 0 by simp [extPos, hx₀],
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hlim
    rw [Real.norm_eq_abs]; by_cases hx : 0 < sPos x
    · simp only [extPos, hx, ↓reduceDIte, abs_mul, abs_of_nonneg hx.le]
      exact (mul_le_mul_of_nonneg_left (hC₀ _) hx.le).trans_eq (mul_comm _ _)
    · simp only [extPos, hx, ↓reduceDIte, abs_zero]
      exact mul_nonneg (le_max_right C 0) (sPos_nonneg x)

private def bvkfZeroSet {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ((posSupp y : Set (Fin n)) ∈ K.faceIdeal ∧
      (negSupp y : Set (Fin n)) ∈ K.alexanderDual.faceIdeal) ∨
    ((negSupp y : Set (Fin n)) ∈ K.faceIdeal ∧
      (posSupp y : Set (Fin n)) ∈ K.alexanderDual.faceIdeal)}

private lemma unit_single_mem_bvkfZeroSet {n : ℕ} (hn : 3 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsBalancedComplex K) :
    ∃ y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, y₀.1 ∈ bvkfZeroSet K := by
  have hu : (Finset.univ : Finset (Fin n)) ∉ K :=
    (isProperComplex_iff.mp (isProperComplex_of_isBalancedComplex (by omega) hK)).2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; let k₀ : Fin n := ⟨0, by omega⟩
  have hsing : (({k₀} : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal := by
    rcases isBalancedComplex_iff.mp hK with ⟨m, hn_eq, rfl⟩ | ⟨m, _, hn_eq, hlow, _⟩
    · rw [coe_mem_faceIdeal_skeletonComplex_iff, Finset.card_singleton]; omega
    · exact faceIdeal_mono hlow
        (coe_mem_faceIdeal_skeletonComplex_iff.mpr (by rw [Finset.card_singleton]; omega))
  have hempty : ((∅ : Finset (Fin n)) : Set (Fin n)) ∈ K.alexanderDual.faceIdeal :=
    (mem_dual_faceIdeal_iff (by omega) hu ∅).mpr (by
      rw [Finset.compl_empty, coe_mem_faceIdeal_iff]
      rintro (h0 | h0); exacts [Finset.univ_nonempty.ne_empty h0, hu h0])
  let y₀Vec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 then 1 else 0)
  have hnorm : ‖y₀Vec‖ = 1 := by
    have hsq : ‖y₀Vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [show ∀ i : Fin n, ‖y₀Vec.ofLp i‖ ^ 2 = if i = k₀ then (1 : ℝ) else 0 from
        fun i ↦ by change ‖if i.1 = 0 then (1 : ℝ) else 0‖ ^ 2 = _
                   by_cases hi : i.1 = 0 <;> simp [hi, Fin.ext_iff, k₀]]
      simp
    nlinarith [norm_nonneg y₀Vec]
  have hS0 : posSupp y₀Vec = {k₀} := Finset.ext fun i ↦ by
    simp only [posSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change (0 < if i.1 = 0 then (1 : ℝ) else 0) ↔ i = k₀
    by_cases hi : i.1 = 0 <;> simp [hi, Fin.ext_iff, k₀]
  have hT0 : negSupp y₀Vec = ∅ := Finset.ext fun i ↦ by
    simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]; change (0 : ℝ) ≤ if i.1 = 0 then 1 else 0
    split_ifs <;> norm_num
  exact ⟨⟨y₀Vec, mem_sphere_zero_iff_norm.mpr hnorm⟩, by
    dsimp only [bvkfZeroSet, Set.mem_ofPred_eq]; rw [hS0, hT0]; exact Or.inl ⟨hsing, hempty⟩⟩

private lemma exists_sphere_mem_bvkfZeroSet_and_eq {n : ℕ} (hn : 3 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)}
    {f : Convexity.StdSimplex ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 3))} (hf : Continuous f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_open : IsOpen A)
    (hA_compl : Aᶜ = bvkfZeroSet K ∪ (Neg.neg ⁻¹' A))
    (hy₀ : ∃ y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, y₀.1 ∈ bvkfZeroSet K) :
    ∃ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (h1 : 0 < sPos x.1) (h2 : 0 < sPos (-x.1)),
      x.1 ∈ bvkfZeroSet K ∧ f (posSimplex x.1 h1) = f (posSimplex (-x.1) h2) := by
  let r : ℕ := n - 1
  let eIso := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega : r + 1 = n))
  let toSph : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun y ↦ ⟨eIso y.1, by simp [eIso.norm_map]⟩
  have htoSph : Continuous toSph := (eIso.continuous.comp continuous_subtype_val).subtype_mk _
  let As : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := Subtype.val ⁻¹' A
  let B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := Asᶜ
  have hB_closed : IsClosed B := (hA_open.preimage continuous_subtype_val).isClosed_compl
  have hB_eq : B = {x | x.1 ∈ bvkfZeroSet K} ∪ (Neg.neg ⁻¹' As) := by
    ext x; change x.1 ∈ Aᶜ ↔ x.1 ∈ bvkfZeroSet K ∨ (-x).1 ∈ A; rw [hA_compl]; rfl
  obtain ⟨y₀, hy₀Z⟩ := hy₀; have hB_ne : B.Nonempty := ⟨y₀, hB_eq ▸ Or.inl hy₀Z⟩
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → (Fin r → ℝ) := fun y j ↦
    let x := toSph y
    if hj : j.1 < n - 3 then extPos f x.1 ⟨j.1, hj⟩ - extPos f (-x.1) ⟨j.1, hj⟩
    else if j.1 = n - 3 then sPos x.1 - sPos (-x.1)
    else Metric.infDist x B - Metric.infDist (-x) B
  have hψ_cont : Continuous ψ := continuous_pi fun j ↦ by
    let oddDiff {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g) :
        Continuous (fun y ↦ g (toSph y) - g (-toSph y)) :=
      (hg.comp htoSph).sub (hg.comp (continuous_neg.comp htoSph))
    by_cases hj1 : j.1 < n - 3
    · exact (oddDiff ((continuous_extPos (by omega) hf ⟨j.1, hj1⟩).comp
        continuous_subtype_val)).congr fun y ↦ by dsimp only [ψ]; split_ifs; rfl
    · by_cases hj2 : j.1 = n - 3
      · exact (oddDiff (continuous_sPos.comp continuous_subtype_val)).congr
          fun y ↦ by dsimp only [ψ]; split_ifs; rfl
      · exact (oddDiff (Metric.continuous_infDist_pt B)).congr
          fun y ↦ by dsimp only [ψ]; split_ifs; rfl
  have hψ_odd : ∀ y, ψ (-y) = -ψ y := fun y ↦ by
    ext j; dsimp only [ψ, Pi.neg_apply]
    rw [show toSph (-y) = -toSph y from Subtype.ext (eIso.map_neg y.1)]
    have hcoe : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (-z).1 = -z.1 := fun _ ↦ rfl
    split_ifs <;> simp only [hcoe, neg_neg] <;> ring
  obtain ⟨y, hy0⟩ := exists_zero_of_continuous_odd_sphere (le_refl r) hψ_cont hψ_odd
  let x := toSph y
  have hsum_eq : sPos x.1 = sPos (-x.1) :=
    sub_eq_zero.mp (by simpa [ψ] using congrFun hy0 ⟨n - 3, by omega⟩)
  have hpos1 : 0 < sPos x.1 := sPos_pos_of_mem_sphere_of_eq hsum_eq
  have hxZ : x.1 ∈ bvkfZeroSet K := by
    have hdist : Metric.infDist x B = Metric.infDist (-x) B := sub_eq_zero.mp (by
      simpa [ψ, show ¬ (n - 2 < n - 3) by omega, show n - 2 ≠ n - 3 by omega] using
        congrFun hy0 ⟨n - 2, by omega⟩)
    by_contra hxnot; by_cases hxA : x ∈ As
    · have hpos := (hB_closed.notMem_iff_infDist_pos hB_ne).mp (· hxA)
      have hmem : -x ∈ B := hB_eq ▸ Or.inr (by simpa using hxA)
      rw [Metric.infDist_zero_of_mem hmem] at hdist; linarith
    · have hmemB : x ∈ B := hxA
      have hzero := Metric.infDist_zero_of_mem hmemB; rw [hB_eq] at hmemB
      linarith [(hB_closed.notMem_iff_infDist_pos hB_ne).mp (· <| hmemB.resolve_left hxnot)]
  refine ⟨x, hpos1, hsum_eq ▸ hpos1, hxZ, ?_⟩; ext k
  have hj : extPos f x.1 k - extPos f (-x.1) k = 0 := by
    simpa [ψ, k.isLt] using congrFun hy0 ⟨k.1, by omega⟩
  dsimp only [extPos] at hj; simp only [hpos1, ↓reduceDIte, ← hsum_eq] at hj
  exact mul_left_cancel₀ hpos1.ne' (sub_eq_zero.mp hj)

private lemma isOpen_pos_neg_cylinder {n : ℕ} (S T : Finset (Fin n)) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) | S ⊆ posSupp y ∧ T ⊆ negSupp y} := by
  rw [show {y : EuclideanSpace ℝ (Fin n) | S ⊆ posSupp y ∧ T ⊆ negSupp y} =
      (⋂ i ∈ S, {y | 0 < y i}) ∩ (⋂ i ∈ T, {y | y i < 0}) by
    ext y; simp [posSupp, negSupp, Finset.subset_iff]]
  exact (isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const
    (EuclideanSpace.proj i).continuous).inter (isOpen_biInter_finset fun i _ ↦
      isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)

private lemma exists_sphere_zero_even_balanced {m : ℕ} (hm : 2 ≤ m)
    {K : PreAbstractSimplicialComplex (Fin (2 * m))}
    (hlow : skeletonComplex (2 * m) (m - 1) ≤ K) (hupp : K ≤ skeletonComplex (2 * m) m)
    {f : Convexity.StdSimplex ℝ (Fin (2 * m)) → EuclideanSpace ℝ (Fin (2 * m - 3))}
    (hf : Continuous f) :
    ∃ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1)
      (h1 : 0 < sPos x.1) (h2 : 0 < sPos (-x.1)),
      x.1 ∈ bvkfZeroSet K ∧ f (posSimplex x.1 h1) = f (posSimplex (-x.1) h2) := by
  have hK : IsBalancedComplex K :=
    isBalancedComplex_iff.mpr (Or.inr ⟨m, by omega, rfl, hlow, hupp⟩)
  have hu : (Finset.univ : Finset (Fin (2 * m))) ∉ K :=
    (isProperComplex_iff.mp (isProperComplex_of_isBalancedComplex (by omega) hK)).2
  let k₀ : Fin (2 * m) := ⟨0, by omega⟩
  let inK (X : Finset (Fin (2 * m))) : Prop := (X : Set (Fin (2 * m))) ∈ K.faceIdeal
  let P (y : EuclideanSpace ℝ (Fin (2 * m))) : Prop := m + 1 ≤ (posSupp y).card
  let Q (y : EuclideanSpace ℝ (Fin (2 * m))) : Prop :=
    (posSupp y).card = m ∧ (negSupp y).card ≤ m - 1 ∧ ¬ inK (posSupp y) ∧ inK (posSupp y)ᶜ
  let R (y : EuclideanSpace ℝ (Fin (2 * m))) : Prop :=
    (posSupp y).card = m ∧ (negSupp y).card = m ∧ ((¬ inK (posSupp y) ∧ inK (negSupp y)) ∨
      ((inK (posSupp y) ↔ inK (negSupp y)) ∧ k₀ ∈ posSupp y))
  let Apos : Set (EuclideanSpace ℝ (Fin (2 * m))) := {y | P y ∨ Q y ∨ R y}
  have hA_open : IsOpen Apos := isOpen_iff_forall_mem_open.mpr fun y hy ↦ by
    refine ⟨{y' | posSupp y ⊆ posSupp y' ∧ negSupp y ⊆ negSupp y'}, fun y' ⟨hSsub, hTsub⟩ ↦ ?_,
      isOpen_pos_neg_cylinder _ _, ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    have hS_le := Finset.card_le_card hSsub; have hT_le := Finset.card_le_card hTsub
    have hcard_le := card_posSupp_add_card_negSupp_le y'
    dsimp only [Apos, P, Q, R, Set.mem_ofPred_eq] at hy ⊢
    rcases hy with hyP | ⟨hSc, hTc, hSnK, hScK⟩ | ⟨hSc, hTc, hRcond⟩
    · exact Or.inl (by omega)
    · by_cases hSp : m + 1 ≤ (posSupp y').card; · exact Or.inl hSp
      have hSeq := (Finset.eq_of_subset_of_card_le hSsub (by omega)).symm
      rcases Nat.lt_or_eq_of_le (by omega : (negSupp y').card ≤ m) with hTlt | hTeq
      · exact Or.inr (Or.inl ⟨by omega, by omega, hSeq ▸ hSnK, hSeq ▸ hScK⟩)
      · have hTc : negSupp y' = (posSupp y')ᶜ := Finset.eq_of_subset_of_card_le
          (Finset.subset_compl_iff_disjoint_left.mpr (disjoint_posSupp_negSupp y'))
          (by rw [Finset.card_compl, Fintype.card_fin]; omega)
        exact Or.inr (Or.inr ⟨by omega, hTeq, Or.inl ⟨hSeq ▸ hSnK, hTc ▸ hSeq ▸ hScK⟩⟩)
    · have hSeq := (Finset.eq_of_subset_of_card_le hSsub (by omega)).symm
      have hTeq := (Finset.eq_of_subset_of_card_le hTsub (by omega)).symm
      exact Or.inr (Or.inr ⟨by omega, by omega, by simpa [hSeq, hTeq] using hRcond⟩)
  have hA_disj : Disjoint Apos (Neg.neg ⁻¹' Apos) := Set.disjoint_left.mpr fun y hy hny ↦ by
    have hcard_le := card_posSupp_add_card_negSupp_le y
    rw [Set.mem_preimage] at hny; dsimp only [Apos, P, Q, R, Set.mem_ofPred_eq] at hy hny
    rw [posSupp_neg, negSupp_neg] at hny
    rcases hy with hyP | hyQ | ⟨_, _, hR⟩ <;>
      rcases hny with hnP | hnQ | ⟨_, _, hnR⟩ <;> try omega
    rcases hR with ⟨h1, h2⟩ | ⟨hiff, h0S⟩ <;> rcases hnR with ⟨h3, h4⟩ | ⟨hiff', h0T⟩
    exacts [h1 h4, h1 (hiff'.mp h2), h3 (hiff.mp h4),
      Finset.disjoint_left.mp (disjoint_posSupp_negSupp y) h0S h0T]
  have hA_compl : Aposᶜ = bvkfZeroSet K ∪ (Neg.neg ⁻¹' Apos) := by
    have small_mem {X : Finset (Fin (2 * m))} (hX : X.card ≤ m - 1) : inK X :=
      faceIdeal_mono hlow (coe_mem_faceIdeal_skeletonComplex_iff.mpr hX)
    have big_notMem {X : Finset (Fin (2 * m))} (hX : m + 1 ≤ X.card) : ¬ inK X := fun hmem ↦ by
      have hle : (X : Set (Fin (2 * m))) ∈ (skeletonComplex (2 * m) m).faceIdeal :=
        faceIdeal_mono hupp hmem
      rw [coe_mem_faceIdeal_skeletonComplex_iff] at hle; omega
    have dual_iff (X : Finset (Fin (2 * m))) :
        (X : Set (Fin (2 * m))) ∈ K.alexanderDual.faceIdeal ↔ ¬ inK Xᶜ :=
      mem_dual_faceIdeal_iff (by omega) hu X
    have small_dual {X : Finset (Fin (2 * m))} (hX : X.card ≤ m - 1) :
        (X : Set (Fin (2 * m))) ∈ K.alexanderDual.faceIdeal :=
      (dual_iff X).mpr (big_notMem (by rw [Finset.card_compl, Fintype.card_fin]; omega))
    ext y; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage]; constructor
    · intro hyA; have hcard_le := card_posSupp_add_card_negSupp_le y
      by_cases hTp : m + 1 ≤ (negSupp y).card
      · exact Or.inr (Or.inl (by dsimp only [P]; rwa [posSupp_neg]))
      · have hSle : (posSupp y).card ≤ m := by by_contra! hgt; exact hyA (Or.inl hgt)
        rcases Nat.lt_or_eq_of_le hSle with hSlt | hSeq <;>
          rcases Nat.lt_or_eq_of_le (by omega : (negSupp y).card ≤ m) with hTlt | hTeq
        · exact Or.inl (Or.inl ⟨small_mem (by omega), small_dual (by omega)⟩)
        · by_cases hTK : inK (negSupp y)
          · exact Or.inl (Or.inr ⟨hTK, small_dual (by omega)⟩)
          · by_cases hTcK : inK (negSupp y)ᶜ
            · refine Or.inr (Or.inr (Or.inl ?_))
              dsimp only [Q]; rw [posSupp_neg, negSupp_neg]; exact ⟨hTeq, by omega, hTK, hTcK⟩
            · exact Or.inl (Or.inl ⟨small_mem (by omega), (dual_iff _).mpr hTcK⟩)
        · by_cases hSK : inK (posSupp y)
          · exact Or.inl (Or.inl ⟨hSK, small_dual (by omega)⟩)
          · exact Or.inl (Or.inr ⟨small_mem (by omega),
              (dual_iff _).mpr fun hScK ↦ hyA (Or.inr (Or.inl ⟨hSeq, by omega, hSK, hScK⟩))⟩)
        · have huniv : posSupp y ∪ negSupp y = Finset.univ := Finset.eq_univ_of_card _ (by
            rw [Finset.card_union_of_disjoint (disjoint_posSupp_negSupp y), hSeq, hTeq,
              Fintype.card_fin]; omega)
          refine Or.inr (Or.inr (Or.inr ?_))
          dsimp only [R]; rw [posSupp_neg, negSupp_neg]; refine ⟨hTeq, hSeq, ?_⟩
          by_cases hST : inK (posSupp y) ↔ inK (negSupp y)
          · exact Or.inr ⟨hST.symm,
              (Finset.mem_union.mp (huniv ▸ Finset.mem_univ k₀)).resolve_left
                fun h0S ↦ hyA (Or.inr (Or.inr ⟨hSeq, hTeq, Or.inr ⟨hST, h0S⟩⟩))⟩
          · have hSK : inK (posSupp y) := by_contra fun hSK ↦ hyA (Or.inr (Or.inr
              ⟨hSeq, hTeq, Or.inl ⟨hSK, by_contra fun hTK ↦ hST (iff_of_false hSK hTK)⟩⟩))
            exact Or.inl ⟨fun hTK ↦ hST (iff_of_true hSK hTK), hSK⟩
    · rintro (hyZ | hny) hyA
      · dsimp only [Apos, P, Q, R, bvkfZeroSet, Set.mem_ofPred_eq] at hyA hyZ
        rcases hyA with hyP | ⟨_, _, hSnK, hScK⟩ | ⟨hSc, hTc, _⟩
        · have hScK := small_mem (X := (posSupp y)ᶜ)
            (by rw [Finset.card_compl, Fintype.card_fin]; omega)
          rcases hyZ with ⟨hSK, _⟩ | ⟨_, hSD⟩
          exacts [big_notMem hyP hSK, (dual_iff _).mp hSD hScK]
        · rcases hyZ with ⟨hSK, _⟩ | ⟨_, hSD⟩; exacts [hSnK hSK, (dual_iff _).mp hSD hScK]
        · have hcomp : (posSupp y)ᶜ = negSupp y := (Finset.eq_of_subset_of_card_le
            (Finset.subset_compl_iff_disjoint_right.mpr (disjoint_posSupp_negSupp y).symm)
            (by rw [Finset.card_compl, Fintype.card_fin]; omega)).symm
          rcases hyZ with ⟨hSK, hTD⟩ | ⟨hTK, hSD⟩
          exacts [(dual_iff _).mp hTD (by rwa [← hcomp, compl_compl]),
            (dual_iff _).mp hSD (hcomp ▸ hTK)]
      · exact Set.disjoint_right.mp hA_disj hny hyA
  exact exists_sphere_mem_bvkfZeroSet_and_eq (by omega) hf hA_open hA_compl
    (unit_single_mem_bvkfZeroSet (by omega) hK)

private lemma exists_sphere_zero_odd_balanced {m : ℕ} (hm : 1 ≤ m)
    {f : Convexity.StdSimplex ℝ (Fin (2 * m + 1)) → EuclideanSpace ℝ (Fin (2 * m + 1 - 3))}
    (hf : Continuous f) :
    ∃ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1)
      (h1 : 0 < sPos x.1) (h2 : 0 < sPos (-x.1)),
      x.1 ∈ bvkfZeroSet (skeletonComplex (2 * m + 1) m) ∧
        f (posSimplex x.1 h1) = f (posSimplex (-x.1) h2) := by
  let K := skeletonComplex (2 * m + 1) m
  have hK : IsBalancedComplex K := isBalancedComplex_iff.mpr (Or.inl ⟨m, rfl, rfl⟩)
  have hu : (Finset.univ : Finset (Fin (2 * m + 1))) ∉ K :=
    (isProperComplex_iff.mp (isProperComplex_of_isBalancedComplex (by omega) hK)).2
  let Apos : Set (EuclideanSpace ℝ (Fin (2 * m + 1))) := {y | m + 1 ≤ (posSupp y).card}
  have hA_open : IsOpen Apos := isOpen_iff_forall_mem_open.mpr fun y hy ↦
    ⟨{y' | posSupp y ⊆ posSupp y' ∧ negSupp y ⊆ negSupp y'}, fun _ hy' ↦
      hy.trans (Finset.card_le_card hy'.1), isOpen_pos_neg_cylinder _ _,
      ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
  have hA_compl : Aposᶜ = bvkfZeroSet K ∪ (Neg.neg ⁻¹' Apos) := by
    have dual_iff (T : Finset (Fin (2 * m + 1))) :
        (T : Set (Fin (2 * m + 1))) ∈ K.alexanderDual.faceIdeal ↔ T.card ≤ m := by
      rw [mem_dual_faceIdeal_iff (by omega) hu]; dsimp only [K]
      rw [coe_mem_faceIdeal_skeletonComplex_iff, Finset.card_compl, Fintype.card_fin]; omega
    ext y; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage]
    dsimp only [Apos, Set.mem_ofPred_eq, bvkfZeroSet]; rw [posSupp_neg, dual_iff, dual_iff]
    dsimp only [K]
    rw [coe_mem_faceIdeal_skeletonComplex_iff, coe_mem_faceIdeal_skeletonComplex_iff]
    constructor
    · intro hSle; by_cases hT : m + 1 ≤ (negSupp y).card
      exacts [Or.inr hT, Or.inl (Or.inl ⟨by omega, by omega⟩)]
    · rintro ((⟨hS, _⟩ | ⟨_, hS⟩) | hT) hSle; any_goals omega
      have hcard := card_posSupp_add_card_negSupp_le y; omega
  exact exists_sphere_mem_bvkfZeroSet_and_eq (by omega) hf hA_open hA_compl
    (unit_single_mem_bvkfZeroSet (by omega) hK)

/-- **Balanced Van Kampen–Flores Theorem** (Jojić–Panina–Živaljević): if `3 ≤ n` and `K` is a
balanced simplicial complex on `Fin n`, then every continuous map `f : Δ^{n-1} → ℝ^{n-3}`
identifies points supported on two disjoint faces `F₁ ∈ K` and `F₂ ∈ K°`. -/
theorem balanced_van_kampen_flores {n : ℕ} (hn : 3 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsBalancedComplex K)
    {f : Convexity.StdSimplex ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 3))} (hf : Continuous f) :
    ∃ (F₁ F₂ : Finset (Fin n)), F₁ ∈ K ∧ F₂ ∈ K.alexanderDual ∧ Disjoint F₁ F₂ ∧
      ∃ (p₁ p₂ : Convexity.StdSimplex ℝ (Fin n)),
        p₁.weights.support ⊆ F₁ ∧ p₂.weights.support ⊆ F₂ ∧ f p₁ = f p₂ := by
  have ⟨x, h1, h2, hxZ, hfeq⟩ :
      ∃ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
        (h1 : 0 < sPos x.1) (h2 : 0 < sPos (-x.1)),
        x.1 ∈ bvkfZeroSet K ∧ f (posSimplex x.1 h1) = f (posSimplex (-x.1) h2) := by
    rcases isBalancedComplex_iff.mp hK with ⟨m, rfl, rfl⟩ | ⟨m, _, rfl, hlow, hupp⟩
    · exact exists_sphere_zero_odd_balanced (by omega) hf
    · exact exists_sphere_zero_even_balanced (by omega) hlow hupp hf
  let p₁ := posSimplex x.1 h1; let p₂ := posSimplex (-x.1) h2
  have hp₁ : p₁.weights.support = posSupp x.1 := support_posSimplex x.1 h1
  have hp₂ : p₂.weights.support = negSupp x.1 := by rw [support_posSimplex, posSupp_neg]
  have hS : (posSupp x.1).Nonempty := hp₁ ▸ p₁.support_weights_nonempty
  have hT : (negSupp x.1).Nonempty := hp₂ ▸ p₂.support_weights_nonempty
  have of_mem {L : PreAbstractSimplicialComplex (Fin n)} {F : Finset (Fin n)}
      (hne : F.Nonempty) (hm : (F : Set (Fin n)) ∈ L.faceIdeal) : F ∈ L :=
    (coe_mem_faceIdeal_iff.mp hm).resolve_left hne.ne_empty
  rcases hxZ with ⟨hSK, hTD⟩ | ⟨hTK, hSD⟩
  · exact ⟨posSupp x.1, negSupp x.1, of_mem hS hSK, of_mem hT hTD,
      disjoint_posSupp_negSupp x.1, p₁, p₂, hp₁.subset, hp₂.subset, hfeq⟩
  · exact ⟨negSupp x.1, posSupp x.1, of_mem hT hTK, of_mem hS hSD,
      (disjoint_posSupp_negSupp x.1).symm, p₂, p₁, hp₂.subset, hp₁.subset, hfeq.symm⟩

/-- Convex-hull image version of the Balanced Van Kampen–Flores Theorem:
`f(Conv(F₁)) ∩ f(Conv(F₂))` is nonempty for disjoint faces `F₁ ∈ K` and `F₂ ∈ K°`. -/
theorem balanced_van_kampen_flores_convexHull {n : ℕ} (hn : 3 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsBalancedComplex K)
    {f : Convexity.StdSimplex ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 3))} (hf : Continuous f) :
    ∃ (F₁ F₂ : Finset (Fin n)), F₁ ∈ K ∧ F₂ ∈ K.alexanderDual ∧ Disjoint F₁ F₂ ∧
      (f '' Convexity.convexHull ℝ
          ((fun i ↦ Convexity.StdSimplex.single (R := ℝ) i) '' (F₁ : Set (Fin n))) ∩
        f '' Convexity.convexHull ℝ
          ((fun i ↦ Convexity.StdSimplex.single (R := ℝ) i) ''
            (F₂ : Set (Fin n)))).Nonempty := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hdisj, p₁, p₂, hp₁, hp₂, hfeq⟩ :=
    balanced_van_kampen_flores hn hK hf
  have mem_hull {p : Convexity.StdSimplex ℝ (Fin n)} {F : Finset (Fin n)}
      (hp : p.weights.support ⊆ F) : p ∈ Convexity.convexHull ℝ
        ((fun i ↦ Convexity.StdSimplex.single (R := ℝ) i) '' (F : Set (Fin n))) := by
    rw [← Convexity.StdSimplex.iConvexComb_single p]
    exact Convexity.IsConvexSet.convexHull.iConvexComb_mem fun i hi ↦
      Convexity.subset_convexHull_self ⟨i, hp (Finsupp.mem_support_iff.mpr hi), rfl⟩
  exact ⟨F₁, F₂, hF₁, hF₂, hdisj, f p₁, ⟨p₁, mem_hull hp₁, rfl⟩, ⟨p₂, mem_hull hp₂, hfeq.symm⟩⟩

/-- Coordinate-space specialization of the Balanced Van Kampen–Flores Theorem for continuous maps
`f : Δ^{n-1} → (Fin (n - 3) → ℝ)`. -/
theorem balanced_van_kampen_flores_pi {n : ℕ} (hn : 3 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsBalancedComplex K)
    {f : Convexity.StdSimplex ℝ (Fin n) → (Fin (n - 3) → ℝ)} (hf : Continuous f) :
    ∃ (F₁ F₂ : Finset (Fin n)), F₁ ∈ K ∧ F₂ ∈ K.alexanderDual ∧ Disjoint F₁ F₂ ∧
      ∃ (p₁ p₂ : Convexity.StdSimplex ℝ (Fin n)),
        p₁.weights.support ⊆ F₁ ∧ p₂.weights.support ⊆ F₂ ∧ f p₁ = f p₂ := by
  let e := (EuclideanSpace.equiv (Fin (n - 3)) ℝ).symm
  obtain ⟨F₁, F₂, hF₁, hF₂, hdisj, p₁, p₂, hp₁, hp₂, hfeq⟩ :=
    balanced_van_kampen_flores hn hK (e.continuous.comp hf)
  exact ⟨F₁, F₂, hF₁, hF₂, hdisj, p₁, p₂, hp₁, hp₂, e.injective hfeq⟩

end Papers.arxiv_2108_00618
