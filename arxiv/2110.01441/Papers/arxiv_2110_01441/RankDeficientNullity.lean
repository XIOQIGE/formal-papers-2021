/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Negro, "Sample distribution theory
   using Coarea Formula", arXiv:2110.01441v1, https://arxiv.org/abs/2110.01441v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Rank-Deficient Fiber Nullity for `C^1` Maps

This module proves the `C^1` rank-deficient fiber-nullity theorem for Euclidean Hausdorff measure:
for `1 ≤ m < k`, `m ≤ n`, `j < m`, and any `ContDiff ℝ 1` map
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)`, for `μHE[m]`-almost every `y`,
the `(k - m)`-dimensional Hausdorff measure of
`{x | finrank ℝ (range (fderiv ℝ φ x)) = j} ∩ φ⁻¹{y}` is zero.

## Main declarations

* `Papers.arxiv_2110_01441.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_finrank_lt`

## Source correspondence

* `SamplingDistrTheory.tex` (Theorem 3.4 `\label{Coarea gen}`,
  lines 389–403, and Remark 3.5(iii) `\label{oss J>0}`, lines 427–433).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_01441

/-! ### 1. Finite Dyadic Tree Min-Cut Lemma -/

section DyadicMinCut

private def cap (m_dim : ℝ) (k : ℤ) : ℝ := ((2 : ℝ) ^ k) ^ m_dim
private lemma cap_pos (m_dim : ℝ) (k : ℤ) : 0 < cap m_dim k :=
  Real.rpow_pos_of_pos (zpow_pos zero_lt_two k) m_dim
private lemma cap_nonneg (m_dim : ℝ) (k : ℤ) : 0 ≤ cap m_dim k := (cap_pos m_dim k).le

private def child {n : ℕ} (m : Fin n → ℤ) (b : Fin n → Fin 2) : Fin n → ℤ :=
  fun i ↦ 2 * m i + (b i : ℤ)

private lemma child_injective {n : ℕ} (m : Fin n → ℤ) : Function.Injective (child m) := by
  intro b₁ b₂ h; ext i; have hi := congrFun h i; simp only [child] at hi
  have := (b₁ i).isLt; have := (b₂ i).isLt; omega

private lemma dyadicCube_child_subset {n : ℕ} (k : ℤ) (m : Fin n → ℤ) (b : Fin n → Fin 2) :
    TauCeti.dyadicCube k (child m b) ⊆ TauCeti.dyadicCube (k + 1) m := fun x hx ↦ by
  rw [TauCeti.mem_dyadicCube] at hx ⊢; rw [TauCeti.dyadicIndex_add_one, hx]
  ext i; simp only [child]; have := (b i).isLt; omega

private lemma dyadicCube_add_one_eq_iUnion_child {n : ℕ} (k : ℤ) (m : Fin n → ℤ) :
    TauCeti.dyadicCube (k + 1) m = ⋃ b : Fin n → Fin 2, TauCeti.dyadicCube k (child m b) := by
  refine Subset.antisymm ?_ (iUnion_subset fun b ↦ dyadicCube_child_subset k m b)
  intro x hx; rw [TauCeti.mem_dyadicCube, TauCeti.dyadicIndex_add_one] at hx
  refine mem_iUnion.mpr ⟨fun i ↦ ⟨(TauCeti.dyadicIndex k x i % 2).toNat, by omega⟩, ?_⟩
  rw [TauCeti.mem_dyadicCube]; ext i; have hi := congrFun hx i; simp only [child]; omega

private lemma disjoint_dyadicCube_child {n : ℕ} (k : ℤ) (m : Fin n → ℤ)
    {b₁ b₂ : Fin n → Fin 2} (hne : b₁ ≠ b₂) :
    Disjoint (TauCeti.dyadicCube k (child m b₁)) (TauCeti.dyadicCube k (child m b₂)) :=
  TauCeti.disjoint_dyadicCube.mpr fun h ↦ hne (child_injective m h)

private noncomputable def cutCap {n : ℕ} (E : Set (Fin n → ℝ)) (k₀ : ℤ) (m_dim : ℝ) :
    ℕ → (Fin n → ℤ) → ℝ
  | 0, m => by classical exact if (TauCeti.dyadicCube k₀ m ∩ E).Nonempty then cap m_dim k₀ else 0
  | i + 1, m =>
      min (cap m_dim (k₀ + i + 1)) (∑ b : Fin n → Fin 2, cutCap E k₀ m_dim i (child m b))

private noncomputable def cutCubes {n : ℕ} (E : Set (Fin n → ℝ)) (k₀ : ℤ) (m_dim : ℝ) :
    ℕ → (Fin n → ℤ) → Finset (ℤ × (Fin n → ℤ))
  | 0, m => by classical exact if (TauCeti.dyadicCube k₀ m ∩ E).Nonempty then {(k₀, m)} else ∅
  | i + 1, m =>
      if ∑ b : Fin n → Fin 2, cutCap E k₀ m_dim i (child m b) ≤ cap m_dim (k₀ + i + 1) then
        Finset.univ.biUnion fun b ↦ cutCubes E k₀ m_dim i (child m b) else {(k₀ + i + 1, m)}

private def descendants (n : ℕ) (k₀ : ℤ) :
    ℕ → (Fin n → ℤ) → Finset (ℤ × (Fin n → ℤ))
  | 0, m => {(k₀, m)}
  | i + 1, m =>
      insert (k₀ + i + 1, m) (Finset.univ.biUnion fun b ↦ descendants n k₀ i (child m b))

private lemma mem_cutCubes_le_and_subset {n : ℕ} (E : Set (Fin n → ℝ)) (k₀ : ℤ) (m_dim : ℝ) :
    ∀ (i : ℕ) (m : Fin n → ℤ) (p : ℤ × (Fin n → ℤ)),
      p ∈ cutCubes E k₀ m_dim i m →
      k₀ ≤ p.1 ∧ p.1 ≤ k₀ + i ∧ TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube (k₀ + i) m
  | 0, m, p, hp => by
      simp only [cutCubes, Int.ofNat_zero, add_zero] at hp ⊢; split_ifs at hp
      · rcases Finset.mem_singleton.mp hp with rfl; exact ⟨le_rfl, le_rfl, Subset.rfl⟩
      · simp at hp
  | i + 1, m, p, hp => by
      simp only [cutCubes] at hp
      have hstep : k₀ + (i : ℤ) + 1 = k₀ + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      split_ifs at hp
      · rcases Finset.mem_biUnion.mp hp with ⟨b, -, hpb⟩
        obtain ⟨h1, h2, h3⟩ := mem_cutCubes_le_and_subset E k₀ m_dim i (child m b) p hpb
        exact ⟨h1, by omega, h3.trans (hstep ▸ dyadicCube_child_subset (k₀ + i) m b)⟩
      · rcases Finset.mem_singleton.mp hp with rfl; exact ⟨by omega, by omega, by rw [hstep]⟩

private lemma cutCap_nonneg_and_le {n : ℕ} (E : Set (Fin n → ℝ)) (k₀ : ℤ) (m_dim : ℝ) :
    ∀ (i : ℕ) (m : Fin n → ℤ),
      0 ≤ cutCap E k₀ m_dim i m ∧ cutCap E k₀ m_dim i m ≤ cap m_dim (k₀ + i)
  | 0, m => by
      simp only [cutCap, Int.ofNat_zero, add_zero]
      split_ifs <;> [exact ⟨cap_nonneg m_dim k₀, le_rfl⟩; exact ⟨le_rfl, cap_nonneg m_dim k₀⟩]
  | i + 1, m => by
      simp only [cutCap]
      have hsum : 0 ≤ ∑ b : Fin n → Fin 2, cutCap E k₀ m_dim i (child m b) :=
        Finset.sum_nonneg fun b _ ↦ (cutCap_nonneg_and_le E k₀ m_dim i (child m b)).1
      rw [← show k₀ + (i : ℤ) + 1 = k₀ + ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      exact ⟨le_min (cap_nonneg m_dim _) hsum, min_le_left _ _⟩

private lemma sum_cutCubes_eq_cutCap {n : ℕ} (E : Set (Fin n → ℝ)) (k₀ : ℤ) (m_dim : ℝ) :
    ∀ (i : ℕ) (m : Fin n → ℤ),
      ∑ p ∈ cutCubes E k₀ m_dim i m, cap m_dim p.1 = cutCap E k₀ m_dim i m
  | 0, m => by simp only [cutCubes, cutCap]; split_ifs <;> simp
  | i + 1, m => by
      simp only [cutCubes, cutCap]; split_ifs with hle
      · have hdisj :
            ((Finset.univ : Finset (Fin n → Fin 2)) : Set (Fin n → Fin 2)).PairwiseDisjoint
              fun b ↦ cutCubes E k₀ m_dim i (child m b) := fun b₁ _ b₂ _ hne ↦ by
          change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨y, hy⟩ := TauCeti.dyadicCube_nonempty p.1 p.2
          exact (disjoint_dyadicCube_child (k₀ + i) m hne).le_bot
            ⟨(mem_cutCubes_le_and_subset E k₀ m_dim i (child m b₁) p hp1).2.2 hy,
             (mem_cutCubes_le_and_subset E k₀ m_dim i (child m b₂) p hp2).2.2 hy⟩
        rw [Finset.sum_biUnion fun b₁ hb₁ b₂ hb₂ hne ↦ hdisj hb₁ hb₂ hne]
        simp_rw [sum_cutCubes_eq_cutCap E k₀ m_dim i (child m _)]; exact (min_eq_right hle).symm
      · simp only [Finset.sum_singleton]; exact (min_eq_left (le_of_not_ge hle)).symm

private lemma dyadicCube_inter_subset_biUnion_cutCubes {n : ℕ} (E : Set (Fin n → ℝ))
    (k₀ : ℤ) (m_dim : ℝ) :
    ∀ (i : ℕ) (m : Fin n → ℤ),
      TauCeti.dyadicCube (k₀ + i) m ∩ E ⊆
        ⋃ p ∈ cutCubes E k₀ m_dim i m, TauCeti.dyadicCube p.1 p.2
  | 0, m => fun x hx ↦ by
      simp only [Int.ofNat_zero, add_zero] at hx; simp only [cutCubes]
      split_ifs with hne <;> [simpa using hx.1; exact False.elim (hne ⟨x, hx⟩)]
  | i + 1, m => fun x hx ↦ by
      simp only [cutCubes]
      have hstep : k₀ + (i : ℤ) + 1 = k₀ + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      split_ifs
      · rw [← hstep, dyadicCube_add_one_eq_iUnion_child] at hx
        rcases mem_iUnion.mp hx.1 with ⟨b, hxb⟩
        rcases mem_iUnion₂.mp (dyadicCube_inter_subset_biUnion_cutCubes E k₀ m_dim i (child m b)
          ⟨hxb, hx.2⟩) with ⟨p, hp, hxp⟩
        exact mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hp⟩, hxp⟩
      · exact mem_iUnion₂.mpr ⟨(k₀ + i + 1, m), Finset.mem_singleton_self _, hstep ▸ hx.1⟩

private lemma mem_descendants_le_and_subset {n : ℕ} (k₀ : ℤ) :
    ∀ (i : ℕ) (m : Fin n → ℤ) (p : ℤ × (Fin n → ℤ)), p ∈ descendants n k₀ i m →
      k₀ ≤ p.1 ∧ p.1 ≤ k₀ + i ∧ TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube (k₀ + i) m
  | 0, m, p, hp => by rcases Finset.mem_singleton.mp hp with rfl; simp
  | i + 1, m, p, hp => by
      simp only [descendants, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hp
      have hstep : k₀ + (i : ℤ) + 1 = k₀ + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      rcases hp with rfl | ⟨b, hpb⟩
      · exact ⟨by omega, by omega, by rw [hstep]⟩
      · obtain ⟨h1, h2, h3⟩ := mem_descendants_le_and_subset k₀ i (child m b) p hpb
        exact ⟨h1, by omega, h3.trans (hstep ▸ dyadicCube_child_subset (k₀ + i) m b)⟩

private lemma sum_descendants_step {n : ℕ} (k₀ : ℤ) (i : ℕ) (m : Fin n → ℤ)
    (f : ℤ × (Fin n → ℤ) → ℝ) :
    ∑ p ∈ descendants n k₀ (i + 1) m, f p =
      f (k₀ + i + 1, m) + ∑ b : Fin n → Fin 2, ∑ p ∈ descendants n k₀ i (child m b), f p := by
  simp only [descendants]
  have hnot : (k₀ + i + 1, m) ∉ Finset.univ.biUnion fun b ↦ descendants n k₀ i (child m b) := by
    rw [Finset.mem_biUnion]; rintro ⟨b, -, hmem⟩
    have := (mem_descendants_le_and_subset k₀ i (child m b) _ hmem).2.1; omega
  rw [Finset.sum_insert hnot]; congr 1
  refine Finset.sum_biUnion fun b₁ _ b₂ _ hne ↦ ?_
  change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
  obtain ⟨y, hy⟩ := TauCeti.dyadicCube_nonempty p.1 p.2
  exact (disjoint_dyadicCube_child (k₀ + i) m hne).le_bot
    ⟨(mem_descendants_le_and_subset k₀ i (child m b₁) p hp1).2.2 hy,
     (mem_descendants_le_and_subset k₀ i (child m b₂) p hp2).2.2 hy⟩

private lemma cutCap_budget_le {n : ℕ} (E : Set (Fin n → ℝ)) (k₀ : ℤ) (m_dim : ℝ)
    (w : ℤ → (Fin n → ℤ) → ℝ) (hw : ∀ k m', 0 ≤ w k m') :
    ∀ (i : ℕ) (m : Fin n → ℤ) (r : ℝ), 0 ≤ r →
      (∀ y ∈ TauCeti.dyadicCube (k₀ + i) m ∩ E,
        r ≤ ∑ j ∈ Finset.range (i + 1), w (k₀ + j) (TauCeti.dyadicIndex (k₀ + j) y)) →
      r * cutCap E k₀ m_dim i m ≤ ∑ p ∈ descendants n k₀ i m, w p.1 p.2 * cap m_dim p.1
  | 0, m, r, hr, hbud => by
      simp only [cutCap, descendants, Finset.sum_singleton]; split_ifs with hne
      · obtain ⟨y, hy⟩ := hne; have hy_bud := hbud y (by simpa using hy)
        rw [Finset.range_one, Finset.sum_singleton, Int.ofNat_zero, add_zero,
          TauCeti.mem_dyadicCube.mp hy.1] at hy_bud
        exact mul_le_mul_of_nonneg_right hy_bud (cap_nonneg m_dim k₀)
      · rw [mul_zero]; exact mul_nonneg (hw k₀ m) (cap_nonneg m_dim k₀)
  | i + 1, m, r, hr, hbud => by
      let r' : ℝ := max (r - w (k₀ + i + 1) m) 0
      have hr' : 0 ≤ r' := le_max_right _ _
      have hstep : k₀ + (i : ℤ) + 1 = k₀ + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      have hbud_child : ∀ (b : Fin n → Fin 2) (y : Fin n → ℝ),
          y ∈ TauCeti.dyadicCube (k₀ + i) (child m b) ∩ E →
          r' ≤ ∑ j ∈ Finset.range (i + 1), w (k₀ + j) (TauCeti.dyadicIndex (k₀ + j) y) :=
        fun b y hy ↦ by
          have hy_parent : y ∈ TauCeti.dyadicCube (k₀ + ((i + 1 : ℕ) : ℤ)) m ∩ E :=
            ⟨hstep ▸ dyadicCube_child_subset (k₀ + i) m b hy.1, hy.2⟩
          have hy_bud := hbud y hy_parent
          rw [Finset.sum_range_succ, TauCeti.mem_dyadicCube.mp hy_parent.1, ← hstep] at hy_bud
          exact max_le (by linarith) (Finset.sum_nonneg fun _ _ ↦ hw _ _)
      have hsum_ih : r' * (∑ b : Fin n → Fin 2, cutCap E k₀ m_dim i (child m b)) ≤
          ∑ b : Fin n → Fin 2, ∑ p ∈ descendants n k₀ i (child m b),
            w p.1 p.2 * cap m_dim p.1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ ↦
          cutCap_budget_le E k₀ m_dim w hw i (child m b) r' hr' (hbud_child b)
      have hcap_nn := (cutCap_nonneg_and_le E k₀ m_dim (i + 1) m).1
      have hcap_le_top : cutCap E k₀ m_dim (i + 1) m ≤ cap m_dim (k₀ + i + 1) := min_le_left _ _
      have hcap_le_sum : cutCap E k₀ m_dim (i + 1) m ≤
          ∑ b : Fin n → Fin 2, cutCap E k₀ m_dim i (child m b) := min_le_right _ _
      have hrr'_nn : 0 ≤ r - r' := sub_nonneg.mpr (max_le (sub_le_self r (hw _ _)) hr)
      have hrr'_le : r - r' ≤ w (k₀ + i + 1) m := sub_le_comm.mp (le_max_left _ _)
      calc r * cutCap E k₀ m_dim (i + 1) m
          = (r - r') * cutCap E k₀ m_dim (i + 1) m + r' * cutCap E k₀ m_dim (i + 1) m := by ring
        _ ≤ w (k₀ + i + 1) m * cap m_dim (k₀ + i + 1) +
              r' * ∑ b : Fin n → Fin 2, cutCap E k₀ m_dim i (child m b) := by gcongr; exact hw _ _
        _ ≤ w (k₀ + i + 1) m * cap m_dim (k₀ + i + 1) +
              ∑ b : Fin n → Fin 2, ∑ p ∈ descendants n k₀ i (child m b),
                w p.1 p.2 * cap m_dim p.1 := by gcongr
        _ = ∑ p ∈ descendants n k₀ (i + 1) m, w p.1 p.2 * cap m_dim p.1 :=
            (sum_descendants_step k₀ i m fun p ↦ w p.1 p.2 * cap m_dim p.1).symm

private lemma sum_biUnion_descendants_le {n : ℕ} (k₀ : ℤ) (d : ℕ) (m_dim : ℝ)
    (w : ℤ → (Fin n → ℤ) → ℝ) (hw : ∀ k m', 0 ≤ w k m')
    (R : Finset (Fin n → ℤ)) (S : Finset (ℤ × (Fin n → ℤ))) (hsupp : ∀ p, p ∉ S → w p.1 p.2 = 0) :
    ∑ m ∈ R, ∑ p ∈ descendants n k₀ d m, w p.1 p.2 * cap m_dim p.1 ≤
      ∑ p ∈ S, w p.1 p.2 * cap m_dim p.1 := by
  have hdisj : (R : Set (Fin n → ℤ)).PairwiseDisjoint (descendants n k₀ d) :=
    fun m₁ _ m₂ _ hne ↦ by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨y, hy⟩ := TauCeti.dyadicCube_nonempty p.1 p.2
      exact (TauCeti.disjoint_dyadicCube.mpr hne).le_bot
        ⟨(mem_descendants_le_and_subset k₀ d m₁ p hp1).2.2 hy,
         (mem_descendants_le_and_subset k₀ d m₂ p hp2).2.2 hy⟩
  rw [← Finset.sum_biUnion hdisj]
  let g : ℤ × (Fin n → ℤ) → ℝ := fun p ↦ w p.1 p.2 * cap m_dim p.1
  calc ∑ p ∈ R.biUnion (descendants n k₀ d), g p
      = ∑ p ∈ (R.biUnion (descendants n k₀ d)) ∩ S, g p :=
        (Finset.sum_subset Finset.inter_subset_left fun p hp hnf ↦ by
          simp [g, hsupp p fun hpS ↦ hnf (Finset.mem_inter.mpr ⟨hp, hpS⟩)]).symm
    _ ≤ ∑ p ∈ S, g p := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun p _ _ ↦ mul_nonneg (hw p.1 p.2) (cap_nonneg m_dim p.1)

end DyadicMinCut

/-! ### 2. Finite-Family Dyadic Eilenberg Inequality on `Fin n → ℝ` -/

section EilenbergFinite

private lemma ediam_dyadicCube_le {n : ℕ} (k : ℤ) (m : Fin n → ℤ) :
    Metric.ediam (TauCeti.dyadicCube k m) ≤ ENNReal.ofReal ((2 : ℝ) ^ k) :=
  Metric.ediam_le_of_forall_dist_le fun _ hx _ hy ↦ (TauCeti.dist_lt_of_mem_dyadicCube hx hy).le

private lemma dyadicIndex_eq_of_mem_dyadicCube_of_le {n : ℕ} {k k_max : ℤ} (hk : k ≤ k_max)
    {m : Fin n → ℤ} {x₀ y : Fin n → ℝ} (hx₀ : x₀ ∈ TauCeti.dyadicCube k m)
    (hy : y ∈ TauCeti.dyadicCube k m) :
    TauCeti.dyadicIndex k_max y = TauCeti.dyadicIndex k_max x₀ :=
  TauCeti.dyadicIndex_eq_of_le hk
    ((TauCeti.mem_dyadicCube.mp hy).trans (TauCeti.mem_dyadicCube.mp hx₀).symm)

private def nearbyCubes {n : ℕ} (m₀ : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Finset.univ.image fun δ : Fin n → Fin 3 ↦ fun r ↦ m₀ r + ((δ r : ℤ) - 1)

private lemma card_nearbyCubes_le {n : ℕ} (m₀ : Fin n → ℤ) : (nearbyCubes m₀).card ≤ 3 ^ n :=
  Finset.card_image_le.trans (by simp [Fintype.card_pi, Fintype.card_fin])

private lemma dyadicIndex_mem_nearbyCubes_of_dist_lt {n : ℕ} {k : ℤ} {y y₀ : Fin n → ℝ}
    (hdist : dist y y₀ < (2 : ℝ) ^ k) :
    TauCeti.dyadicIndex k y ∈ nearbyCubes (TauCeti.dyadicIndex k y₀) := by
  have hcoord : ∀ r : Fin n,
      TauCeti.dyadicIndex k y₀ r - 1 ≤ TauCeti.dyadicIndex k y r ∧
        TauCeti.dyadicIndex k y r ≤ TauCeti.dyadicIndex k y₀ r + 1 := by
    intro r
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
    have hdiv : |y r / (2 : ℝ) ^ k - y₀ r / (2 : ℝ) ^ k| < 1 := by
      rw [← sub_div, abs_div, abs_of_pos hpos, div_lt_one hpos]
      exact (Real.dist_eq (y r) (y₀ r) ▸ dist_le_pi_dist y y₀ r).trans_lt hdist
    rw [TauCeti.dyadicIndex_apply, TauCeti.dyadicIndex_apply]
    have hy1 := Int.floor_le (y r / (2 : ℝ) ^ k)
    have hy2 := Int.lt_floor_add_one (y r / (2 : ℝ) ^ k)
    have hy01 := Int.floor_le (y₀ r / (2 : ℝ) ^ k)
    have hy02 := Int.lt_floor_add_one (y₀ r / (2 : ℝ) ^ k)
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hdiv
    constructor <;> by_contra hneg <;> push Not at hneg
    · have hcast : ((⌊y r / (2 : ℝ) ^ k⌋ + 1 : ℤ) : ℝ) ≤
          ((⌊y₀ r / (2 : ℝ) ^ k⌋ - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : _)
      push_cast at hcast; linarith
    · have hcast : ((⌊y₀ r / (2 : ℝ) ^ k⌋ + 2 : ℤ) : ℝ) ≤
          ((⌊y r / (2 : ℝ) ^ k⌋ : ℤ) : ℝ) := by exact_mod_cast (by omega : _)
      push_cast at hcast; linarith
  refine Finset.mem_image.mpr ⟨fun r ↦ ⟨(TauCeti.dyadicIndex k y r -
      TauCeti.dyadicIndex k y₀ r + 1).toNat, by have := hcoord r; omega⟩,
    Finset.mem_univ _, ?_⟩
  ext r; have := hcoord r; dsimp only; omega

private lemma exists_zpow_bracket {u : ℝ} (hu : 0 < u) {k_max : ℤ} (huk : u < (2 : ℝ) ^ k_max) :
    ∃ k : ℤ, k ≤ k_max ∧ (2 : ℝ) ^ (k - 1) ≤ u ∧ u < (2 : ℝ) ^ k := by
  let k : ℤ := ⌊Real.logb 2 u⌋ + 1
  have hlo : (2 : ℝ) ^ (k - 1) ≤ u := by
    rw [← Real.rpow_intCast, ← Real.rpow_logb zero_lt_two (by norm_num) hu]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simp only [k, add_sub_cancel_right]; exact Int.floor_le _)
  have hhi : u < (2 : ℝ) ^ k := by
    rw [← Real.rpow_intCast, ← Real.rpow_logb zero_lt_two (by norm_num) hu]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (by simp only [k, Int.cast_add, Int.cast_one]; exact Int.lt_floor_add_one _)
  have hk_lt : k - 1 < k_max :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hlo.trans_lt huk)
  exact ⟨k, by omega, hlo, hhi⟩

private lemma monotone_iSup_add_iSup {f g : ℕ → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    (⨆ q, f q) + (⨆ q, g q) = ⨆ q, f q + g q := by
  refine le_antisymm ?_ (iSup_le fun q ↦ add_le_add (le_iSup f q) (le_iSup g q))
  rw [ENNReal.iSup_add]; refine iSup_le fun p ↦ ?_; rw [ENNReal.add_iSup]
  exact iSup_le fun q ↦
    le_iSup_of_le (max p q) (add_le_add (hf (le_max_left p q)) (hg (le_max_right p q)))

private lemma monotone_finset_sum_iSup {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ≥0∞)
    (hF : ∀ a, Monotone (F a)) :
    ∑ a ∈ s, ⨆ q : ℕ, F a q = ⨆ q : ℕ, ∑ a ∈ s, F a q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih,
        monotone_iSup_add_iSup (hF a) fun _ _ hq ↦ Finset.sum_le_sum fun b _ ↦ hF b hq]
      simp_rw [Finset.sum_insert ha]

private lemma pre_m_block_bound {n : ℕ} {X : Type*} [EMetricSpace X] {N : ℕ}
    {A : Fin N → Set X} {f : Fin N → X → (Fin n → ℝ)} {K : ℝ≥0} (hK : 0 < K)
    (hf : ∀ a, LipschitzOnWith K (f a) (A a)) {m_dim t_dim : ℝ} (hm : 0 < m_dim)
    (c : Fin N → ℕ → Set X) (k_max : ℤ)
    (hc_bound : ∀ a i, (K : ℝ≥0∞) * ediam (c a i) < ENNReal.ofReal ((2 : ℝ) ^ k_max))
    (hc_fin : ∀ a i, ediam (c a i) < ⊤) (active : Finset (Fin N × ℕ))
    (hact : ∀ ai ∈ active, (A ai.1 ∩ c ai.1 ai.2).Nonempty ∧ 0 < ediam (c ai.1 ai.2))
    (r_blk : ℝ) (hr_blk : 0 < r_blk) :
    let E_blk : Set (Fin n → ℝ) :=
      {y | ENNReal.ofReal r_blk < ∑ ai ∈ active,
        ⨆ _ : y ∈ f ai.1 '' (A ai.1 ∩ c ai.1 ai.2), ediam (c ai.1 ai.2) ^ t_dim}
    OuterMeasure.mkMetric'.pre (fun s : Set (Fin n → ℝ) ↦ ediam s ^ m_dim)
        (ENNReal.ofReal ((2 : ℝ) ^ k_max)) E_blk ≤
      ENNReal.ofReal ((3 : ℝ) ^ n * (2 : ℝ) ^ m_dim * (K : ℝ) ^ m_dim / r_blk *
        ∑ ai ∈ active, (ediam (c ai.1 ai.2)).toReal ^ (m_dim + t_dim)) := by
  classical
  intro E_blk
  let pre_m := OuterMeasure.mkMetric'.pre (fun s : Set (Fin n → ℝ) ↦ ediam s ^ m_dim)
    (ENNReal.ofReal ((2 : ℝ) ^ k_max))
  rcases active.eq_empty_or_nonempty with hact_empty | hact_ne
  · rw [show E_blk = ∅ by ext y; simp [E_blk, hact_empty], measure_empty]; exact zero_le
  have hdiam_pos : ∀ ai ∈ active, 0 < (ediam (c ai.1 ai.2)).toReal := fun ai hai ↦
    ENNReal.toReal_pos (hact ai hai).2.ne' (hc_fin ai.1 ai.2).ne
  have hKu_lt : ∀ ai ∈ active, (K : ℝ) * (ediam (c ai.1 ai.2)).toReal < (2 : ℝ) ^ k_max := by
    intro ai hai; have hb := hc_bound ai.1 ai.2
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal (hc_fin ai.1 ai.2).ne,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)] at hb
    exact (ENNReal.ofReal_lt_ofReal_iff (zpow_pos zero_lt_two k_max)).mp hb
  choose k_ai hk_le hk_lo hk_hi using fun ai hai ↦
    exists_zpow_bracket (mul_pos hK (hdiam_pos ai hai)) (hKu_lt ai hai)
  let k_ext : Fin N × ℕ → ℤ := fun ai ↦ if hai : ai ∈ active then k_ai ai hai else k_max
  have hk_ext_eq : ∀ ai (hai : ai ∈ active), k_ext ai = k_ai ai hai :=
    fun _ hai ↦ by simp only [k_ext, hai, ↓reduceDIte]
  have hk_ext_le : ∀ ai ∈ active, k_ext ai ≤ k_max :=
    fun ai hai ↦ (hk_ext_eq ai hai).symm ▸ hk_le ai hai
  let x₀_def : X := (hact hact_ne.choose hact_ne.choose_spec).1.some
  let x₀ : Fin N × ℕ → X := fun ai ↦ if hai : ai ∈ active then (hact ai hai).1.some else x₀_def
  have hx₀ : ∀ ai ∈ active, x₀ ai ∈ A ai.1 ∩ c ai.1 ai.2 := fun ai hai ↦ by
    simp only [x₀, hai, ↓reduceDIte]; exact (hact ai hai).1.some_mem
  let nearby : Fin N × ℕ → Finset (Fin n → ℤ) :=
    fun ai ↦ nearbyCubes (TauCeti.dyadicIndex (k_ext ai) (f ai.1 (x₀ ai)))
  have hnear_mem : ∀ ai ∈ active, ∀ x ∈ A ai.1 ∩ c ai.1 ai.2,
      TauCeti.dyadicIndex (k_ext ai) (f ai.1 x) ∈ nearby ai := by
    intro ai hai x hx
    have h1 : edist (f ai.1 x) (f ai.1 (x₀ ai)) ≤ (K : ℝ≥0∞) * ediam (c ai.1 ai.2) :=
      (hf ai.1 hx.1 (hx₀ ai hai).1).trans
        (by gcongr; exact Metric.edist_le_ediam_of_mem hx.2 (hx₀ ai hai).2)
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (hc_fin ai.1 ai.2).ne) h1
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul,
      ENNReal.coe_toReal] at h2
    exact dyadicIndex_mem_nearbyCubes_of_dist_lt
      (h2.trans_lt (by rw [hk_ext_eq ai hai]; exact hk_hi ai hai))
  let k₀ : ℤ := active.inf' hact_ne k_ext
  have hk₀_le : ∀ ai ∈ active, k₀ ≤ k_ext ai := fun ai hai ↦ Finset.inf'_le k_ext hai
  let d : ℕ := (k_max - k₀).toNat
  have hkd : k₀ + (d : ℤ) = k_max := by
    have := (hk₀_le hact_ne.choose hact_ne.choose_spec).trans (hk_ext_le _ hact_ne.choose_spec)
    dsimp [d]; omega
  let S : Finset (ℤ × (Fin n → ℤ)) :=
    active.biUnion fun ai ↦ (nearby ai).image fun m' ↦ (k_ext ai, m')
  let w : ℤ → (Fin n → ℤ) → ℝ := fun k m' ↦ ∑ ai ∈ active,
    if k = k_ext ai ∧ m' ∈ nearby ai then (ediam (c ai.1 ai.2)).toReal ^ t_dim else 0
  have hw_nn : ∀ k m', 0 ≤ w k m' :=
    fun k m' ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hw_supp : ∀ p, p ∉ S → w p.1 p.2 = 0 := fun ⟨k, m'⟩ hp ↦
    Finset.sum_eq_zero fun ai hai ↦ by
      split_ifs with h
      · have hmem : (k, m') ∈ S := Finset.mem_biUnion.mpr
          ⟨ai, hai, Finset.mem_image.mpr ⟨m', h.2, Prod.ext h.1.symm rfl⟩⟩
        exact absurd hmem hp
      · rfl
  let R : Finset (Fin n → ℤ) :=
    S.image fun q' ↦ TauCeti.dyadicIndex k_max (TauCeti.dyadicCube_nonempty q'.1 q'.2).some
  have hE_cov_R : E_blk ⊆ ⋃ m ∈ R, TauCeti.dyadicCube (k₀ + d) m ∩ E_blk := by
    intro y hy
    have hex : ∃ ai ∈ active, y ∈ f ai.1 '' (A ai.1 ∩ c ai.1 ai.2) := by
      by_contra hall; push Not at hall
      have hz : (∑ ai ∈ active,
          ⨆ _ : y ∈ f ai.1 '' (A ai.1 ∩ c ai.1 ai.2), ediam (c ai.1 ai.2) ^ t_dim) = 0 :=
        Finset.sum_eq_zero fun ai hai ↦ by simp [hall ai hai]
      have hy' : ENNReal.ofReal r_blk < _ := hy
      rw [hz] at hy'; exact (ENNReal.ofReal_pos.mpr hr_blk).not_ge hy'.le
    rcases hex with ⟨ai, hai, x, hx, rfl⟩
    let q' : ℤ × (Fin n → ℤ) := (k_ext ai, TauCeti.dyadicIndex (k_ext ai) (f ai.1 x))
    have hq'S : q' ∈ S := Finset.mem_biUnion.mpr
      ⟨ai, hai, Finset.mem_image.mpr ⟨q'.2, hnear_mem ai hai x hx, rfl⟩⟩
    have hm_eq := dyadicIndex_eq_of_mem_dyadicCube_of_le (hk_ext_le ai hai)
      (TauCeti.dyadicCube_nonempty q'.1 q'.2).some_mem
      (TauCeti.mem_dyadicCube_dyadicIndex q'.1 (f ai.1 x))
    refine mem_iUnion₂.mpr ⟨TauCeti.dyadicIndex k_max (f ai.1 x),
      Finset.mem_image.mpr ⟨q', hq'S, hm_eq.symm⟩, ?_, hy⟩
    rw [hkd]; exact TauCeti.mem_dyadicCube_dyadicIndex k_max (f ai.1 x)
  have hbud : ∀ m ∈ R, ∀ y ∈ TauCeti.dyadicCube (k₀ + d) m ∩ E_blk,
      r_blk ≤ ∑ j ∈ Finset.range (d + 1), w (k₀ + j) (TauCeti.dyadicIndex (k₀ + j) y) := by
    intro m _ y hy
    have hterm_ge : ∀ ai ∈ active,
        (if y ∈ f ai.1 '' (A ai.1 ∩ c ai.1 ai.2) then
            (ediam (c ai.1 ai.2)).toReal ^ t_dim else 0) ≤
          ∑ j ∈ Finset.range (d + 1),
            if k₀ + j = k_ext ai ∧ TauCeti.dyadicIndex (k₀ + j) y ∈ nearby ai then
              (ediam (c ai.1 ai.2)).toReal ^ t_dim else 0 := fun ai hai ↦ by
      split_ifs with hy_im
      · rcases hy_im with ⟨x, hx, rfl⟩
        let j : ℕ := (k_ext ai - k₀).toNat
        have hj_lt : j < d + 1 := by
          have := hk₀_le ai hai; have := hk_ext_le ai hai; dsimp [j, d]; omega
        have hj_eq : k₀ + (j : ℤ) = k_ext ai := by have := hk₀_le ai hai; dsimp [j]; omega
        refine (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> positivity)
          (Finset.mem_range.mpr hj_lt)).trans' ?_
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj_eq, hj_eq ▸ hnear_mem ai hai x hx⟩ h]
      · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hLHS_eq : (∑ ai ∈ active,
        ⨆ _ : y ∈ f ai.1 '' (A ai.1 ∩ c ai.1 ai.2), ediam (c ai.1 ai.2) ^ t_dim) =
        ENNReal.ofReal (∑ ai ∈ active, if y ∈ f ai.1 '' (A ai.1 ∩ c ai.1 ai.2) then
          (ediam (c ai.1 ai.2)).toReal ^ t_dim else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by split_ifs <;> positivity]
      refine Finset.sum_congr rfl fun ai hai ↦ ?_
      split_ifs with hy_im
      · rw [ciSup_pos hy_im, ← ENNReal.ofReal_rpow_of_pos (hdiam_pos ai hai),
          ENNReal.ofReal_toReal (hc_fin ai.1 ai.2).ne]
      · simp [hy_im]
    have hy_mem : ENNReal.ofReal r_blk < _ := hy.2; rw [hLHS_eq] at hy_mem
    have hS_pos : 0 < ∑ ai ∈ active, if y ∈ f ai.1 '' (A ai.1 ∩ c ai.1 ai.2) then
        (ediam (c ai.1 ai.2)).toReal ^ t_dim else 0 := by
      by_contra hle; push Not at hle; rw [ENNReal.ofReal_of_nonpos hle] at hy_mem
      exact (ENNReal.ofReal_pos.mpr hr_blk).not_ge hy_mem.le
    refine ((ENNReal.ofReal_lt_ofReal_iff hS_pos).mp hy_mem).le.trans
      ((Finset.sum_le_sum hterm_ge).trans_eq ?_)
    simp only [w]; exact Finset.sum_comm
  have hcov_cut : E_blk ⊆ ⋃ m ∈ R, ⋃ u ∈ cutCubes E_blk k₀ m_dim d m,
      TauCeti.dyadicCube u.1 u.2 := fun y hy ↦ by
    rcases mem_iUnion₂.mp (hE_cov_R hy) with ⟨m, hmR, hym⟩
    exact mem_iUnion₂.mpr
      ⟨m, hmR, dyadicCube_inter_subset_biUnion_cutCubes E_blk k₀ m_dim d m hym⟩
  have hpre_le : pre_m E_blk ≤ ENNReal.ofReal (∑ m ∈ R, cutCap E_blk k₀ m_dim d m) := calc
    pre_m E_blk ≤ pre_m (⋃ m ∈ R, ⋃ u ∈ cutCubes E_blk k₀ m_dim d m,
        TauCeti.dyadicCube u.1 u.2) := OuterMeasure.mono pre_m hcov_cut
    _ ≤ ∑ m ∈ R, ∑ u ∈ cutCubes E_blk k₀ m_dim d m, pre_m (TauCeti.dyadicCube u.1 u.2) :=
        (measure_biUnion_finset_le R _).trans
          (Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _)
    _ ≤ ∑ m ∈ R, ∑ u ∈ cutCubes E_blk k₀ m_dim d m, ENNReal.ofReal (cap m_dim u.1) :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun u hu ↦ by
          have hu_le : u.1 ≤ k_max :=
            (mem_cutCubes_le_and_subset E_blk k₀ m_dim d m u hu).2.1.trans_eq hkd
          refine (OuterMeasure.mkMetric'.pre_le ((ediam_dyadicCube_le u.1 u.2).trans
            (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) hu_le)))).trans ?_
          dsimp only [cap]; rw [← ENNReal.ofReal_rpow_of_pos (zpow_pos zero_lt_two u.1)]
          exact ENNReal.rpow_le_rpow (ediam_dyadicCube_le u.1 u.2) hm.le
    _ = ENNReal.ofReal (∑ m ∈ R, cutCap E_blk k₀ m_dim d m) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ (cutCap_nonneg_and_le E_blk k₀ m_dim d m).1]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [← sum_cutCubes_eq_cutCap E_blk k₀ m_dim d m,
            ENNReal.ofReal_sum_of_nonneg fun u _ ↦ cap_nonneg m_dim u.1]
  have hS_bound : ∑ p' ∈ S, w p'.1 p'.2 * cap m_dim p'.1 ≤
      (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim * (K : ℝ) ^ m_dim *
        ∑ ai ∈ active, (ediam (c ai.1 ai.2)).toReal ^ (m_dim + t_dim) := by
    have hswap_S : ∑ p' ∈ S, w p'.1 p'.2 * cap m_dim p'.1 =
        ∑ ai ∈ active, (ediam (c ai.1 ai.2)).toReal ^ t_dim *
          ∑ p' ∈ S, if p'.1 = k_ext ai ∧ p'.2 ∈ nearby ai then cap m_dim p'.1 else 0 := by
      simp only [w, Finset.sum_mul, ite_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ai _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p' _ ↦ by split_ifs with h <;> simp [h]
    have hinner_le : ∀ ai ∈ active,
        (∑ p' ∈ S, if p'.1 = k_ext ai ∧ p'.2 ∈ nearby ai then cap m_dim p'.1 else 0) ≤
          (3 : ℝ) ^ n * cap m_dim (k_ext ai) := fun ai _ ↦ by
      let F_ai := S.filter fun p' ↦ p'.1 = k_ext ai ∧ p'.2 ∈ nearby ai
      have hinj : Set.InjOn Prod.snd (F_ai : Set (ℤ × (Fin n → ℤ))) := fun p₁ hp₁ p₂ hp₂ hsnd ↦ by
        simp only [F_ai, Finset.coe_filter, mem_ofPred_eq] at hp₁ hp₂
        exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) hsnd
      have hcard : F_ai.card ≤ 3 ^ n :=
        (Finset.card_image_of_injOn hinj).symm.le.trans ((Finset.card_le_card fun m' hm' ↦ by
          rcases Finset.mem_image.mp hm' with ⟨p', hp', rfl⟩
          exact (Finset.mem_filter.mp hp').2.2).trans (card_nearbyCubes_le _))
      rw [show (∑ p' ∈ S, if p'.1 = k_ext ai ∧ p'.2 ∈ nearby ai then cap m_dim p'.1 else 0) =
          ∑ _ ∈ F_ai, cap m_dim (k_ext ai) by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun p' _ ↦ by split_ifs with h <;> simp [h],
        Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (cap_nonneg m_dim _)
    have hcap_le : ∀ ai ∈ active,
        (ediam (c ai.1 ai.2)).toReal ^ t_dim * ((3 : ℝ) ^ n * cap m_dim (k_ext ai)) ≤
          (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim * (K : ℝ) ^ m_dim *
            (ediam (c ai.1 ai.2)).toReal ^ (m_dim + t_dim) := fun ai hai ↦ by
      have hd_pos := hdiam_pos ai hai
      have h2k_le : (2 : ℝ) ^ (k_ext ai) ≤ 2 * ((K : ℝ) * (ediam (c ai.1 ai.2)).toReal) := by
        rw [show (2 : ℝ) ^ (k_ext ai) = 2 * (2 : ℝ) ^ (k_ext ai - 1) by
          rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf]
        exact mul_le_mul_of_nonneg_left ((hk_ext_eq ai hai).symm ▸ hk_lo ai hai) zero_le_two
      have hcap_bd : cap m_dim (k_ext ai) ≤
          (2 : ℝ) ^ m_dim * (K : ℝ) ^ m_dim * (ediam (c ai.1 ai.2)).toReal ^ m_dim :=
        (Real.rpow_le_rpow (zpow_pos zero_lt_two _).le h2k_le hm.le).trans_eq (by
          rw [Real.mul_rpow (by norm_num) (mul_nonneg (NNReal.coe_nonneg K) hd_pos.le),
            Real.mul_rpow (NNReal.coe_nonneg K) hd_pos.le]; ring)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap_bd (by positivity))
        (by positivity)).trans_eq ?_
      rw [Real.rpow_add hd_pos]; ring
    calc ∑ p' ∈ S, w p'.1 p'.2 * cap m_dim p'.1 = _ := hswap_S
      _ ≤ ∑ ai ∈ active,
            (ediam (c ai.1 ai.2)).toReal ^ t_dim * ((3 : ℝ) ^ n * cap m_dim (k_ext ai)) :=
          Finset.sum_le_sum fun ai hai ↦
            mul_le_mul_of_nonneg_left (hinner_le ai hai) (by positivity)
      _ ≤ ∑ ai ∈ active, (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim * (K : ℝ) ^ m_dim *
            (ediam (c ai.1 ai.2)).toReal ^ (m_dim + t_dim) := Finset.sum_le_sum hcap_le
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hcut_bud : r_blk * ∑ m ∈ R, cutCap E_blk k₀ m_dim d m ≤
      ∑ p' ∈ S, w p'.1 p'.2 * cap m_dim p'.1 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun m hmR ↦
      cutCap_budget_le E_blk k₀ m_dim w hw_nn d m r_blk hr_blk.le (hbud m hmR)).trans
      (sum_biUnion_descendants_le k₀ d m_dim w hw_nn R S hw_supp)
  exact hpre_le.trans (ENNReal.ofReal_le_ofReal (by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr_blk, mul_comm _ r_blk]; exact hcut_bud.trans hS_bound))

private lemma eilenberg_pre_m_bound {n : ℕ} {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {N : ℕ} (hN_ne : N ≠ 0) {A : Fin N → Set X} {f : Fin N → X → (Fin n → ℝ)}
    {K : ℝ≥0} (hK : 0 < K) (hf : ∀ a, LipschitzOnWith K (f a) (A a))
    {m_dim t_dim : ℝ} (hm : 0 < m_dim) (ht : 0 < t_dim) {α : ℝ} (hα : 0 < α)
    (hfin_A : ∀ a : Fin N, μH[m_dim + t_dim] (A a) < ⊤) (q : ℕ) (k_max : ℤ) :
    OuterMeasure.mkMetric'.pre (fun s : Set (Fin n → ℝ) ↦ Metric.ediam s ^ m_dim)
        (ENNReal.ofReal ((2 : ℝ) ^ k_max))
        {y | ENNReal.ofReal α < ∑ a : Fin N,
          OuterMeasure.mkMetric'.pre (fun s : Set X ↦ Metric.ediam s ^ t_dim)
            ((q + 1 : ℕ) : ℝ≥0∞)⁻¹ (A a ∩ f a ⁻¹' {y})} ≤
      ENNReal.ofReal (4 * (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim / α) *
        ∑ a : Fin N, (K : ℝ≥0∞) ^ m_dim * μH[m_dim + t_dim] (A a) := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
  let pre_t : OuterMeasure X :=
    OuterMeasure.mkMetric'.pre (fun s : Set X ↦ Metric.ediam s ^ t_dim) ((q + 1 : ℕ) : ℝ≥0∞)⁻¹
  let E_q : Set (Fin n → ℝ) := {y | ENNReal.ofReal α < ∑ a : Fin N, pre_t (A a ∩ f a ⁻¹' {y})}
  let pre_m := OuterMeasure.mkMetric'.pre (fun s : Set (Fin n → ℝ) ↦ Metric.ediam s ^ m_dim)
    (ENNReal.ofReal ((2 : ℝ) ^ k_max))
  let rhs : ℝ≥0∞ := ENNReal.ofReal (4 * (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim / α) *
    ∑ a : Fin N, (K : ℝ≥0∞) ^ m_dim * μH[m_dim + t_dim] (A a)
  change pre_m E_q ≤ rhs
  refine ENNReal.le_of_forall_pos_le_add fun ε_nn hε_nn _ ↦ ?_
  let C_const : ℝ := (4 * (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim / α) * (K : ℝ) ^ m_dim
  have hC_pos : 0 < C_const := by positivity
  let ε : ℝ := (ε_nn : ℝ) / (2 * C_const)
  have hε_pos : 0 < ε := div_pos (NNReal.coe_pos.mpr hε_nn) (by positivity)
  let δ_ε : ℝ := ε / (2 * N); have hδε_pos : 0 < δ_ε := by positivity
  let η : ℝ≥0∞ := min (((q + 1 : ℕ) : ℝ≥0∞)⁻¹)
    (ENNReal.ofReal ((2 : ℝ) ^ (k_max - 1)) / (K : ℝ≥0∞))
  have hη_pos : 0 < η := lt_min (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (zpow_pos zero_lt_two _)).ne' ENNReal.coe_ne_top)
  have hη_q : η ≤ ((q + 1 : ℕ) : ℝ≥0∞)⁻¹ := min_le_left _ _
  have hη_fin : η < ⊤ := hη_q.trans_lt (ENNReal.inv_lt_top.mpr (by positivity))
  have hKη_lt : (K : ℝ≥0∞) * η < ENNReal.ofReal ((2 : ℝ) ^ k_max) := by
    have h1 : (K : ℝ≥0∞) * η ≤ ENNReal.ofReal ((2 : ℝ) ^ (k_max - 1)) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le).trans_eq
        (ENNReal.mul_div_cancel (ENNReal.coe_pos.mpr hK).ne' ENNReal.coe_ne_top)
    exact h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (zpow_pos zero_lt_two k_max)).mpr
      (zpow_lt_zpow_right₀ (by norm_num) (sub_one_lt k_max)))
  have hc_ex : ∀ a : Fin N, ∃ c_a : ℕ → Set X,
      A a ⊆ (⋃ i, c_a i) ∧ (∀ i, Metric.ediam (c_a i) ≤ η) ∧
        (∑' i, ⨆ _ : (c_a i).Nonempty, Metric.ediam (c_a i) ^ (m_dim + t_dim)) <
          μH[m_dim + t_dim] (A a) + ENNReal.ofReal δ_ε := fun a ↦ by
    have hlt : μH[m_dim + t_dim] (A a) < μH[m_dim + t_dim] (A a) + ENNReal.ofReal δ_ε :=
      ENNReal.lt_add_right (hfin_A a).ne (ENNReal.ofReal_pos.mpr hδε_pos).ne'
    nth_rw 1 [Measure.hausdorffMeasure_apply] at hlt
    exact by simpa only [iInf_lt_iff, exists_prop] using (le_iSup₂ η hη_pos).trans_lt hlt
  choose c hc_cov hc_diam hc_sum using hc_ex
  have hc_fin : ∀ a i, Metric.ediam (c a i) < ⊤ := fun a i ↦ (hc_diam a i).trans_lt hη_fin
  have hc_bound : ∀ a i, (K : ℝ≥0∞) * Metric.ediam (c a i) < ENNReal.ofReal ((2 : ℝ) ^ k_max) :=
    fun a i ↦ (mul_le_mul_of_nonneg_left (hc_diam a i) zero_le).trans_lt hKη_lt
  let v : Fin N → ℕ → ℝ := fun a i ↦
    if (A a ∩ c a i).Nonempty ∧ 0 < Metric.ediam (c a i) then
      (Metric.ediam (c a i)).toReal ^ (m_dim + t_dim) else 0
  have hv_nn : ∀ a i, 0 ≤ v a i := fun a i ↦ by dsimp [v]; split_ifs <;> positivity
  have hv_tsum_le : ∀ a : Fin N, ∑' i : ℕ, ENNReal.ofReal (v a i) ≤
      μH[m_dim + t_dim] (A a) + ENNReal.ofReal δ_ε := fun a ↦ by
    refine (tsum_le_tsum fun i ↦ ?_).trans (hc_sum a).le
    dsimp only [v]; split_ifs with h
    · rw [ciSup_pos (h.1.mono inter_subset_right),
        ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos h.2.ne' (hc_fin a i).ne),
        ENNReal.ofReal_toReal (hc_fin a i).ne]
    · simp only [ENNReal.ofReal_zero, zero_le]
  have hv_summable : ∀ a : Fin N, Summable (v a) := fun a ↦
    summable_of_sum_range_le (c := (∑' i : ℕ, ENNReal.ofReal (v a i)).toReal) (hv_nn a)
      fun K_n ↦ ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hv_nn a i) ▸
        ENNReal.toReal_mono ((hv_tsum_le a).trans_lt
          (ENNReal.add_lt_top.mpr ⟨hfin_A a, ENNReal.ofReal_lt_top⟩)).ne
          ((ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hv_nn a i).symm ▸ sum_le_tsum _)
  let u : ℕ → ℝ := fun i ↦ ∑ a : Fin N, v a i
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ Finset.sum_nonneg fun a _ ↦ hv_nn a i
  have hu_sum : Summable u := summable_sum fun a _ ↦ hv_summable a
  have hM_step : ∀ p M_prev : ℕ, ∃ M_next : ℕ, M_prev < M_next ∧
      ∑' i, u i - ∑ i ∈ Finset.range M_next, u i < ε / (4 : ℝ) ^ (p + 1) := by
    intro p M_prev
    have hev : ∀ᶠ m in atTop,
        ∑' i, u i - ε / (4 : ℝ) ^ (p + 1) < ∑ i ∈ Finset.range m, u i :=
      hu_sum.hasSum.tendsto_sum_nat.eventually
        (lt_mem_nhds (by linarith [show 0 < ε / (4 : ℝ) ^ (p + 1) by positivity]))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
    exact ⟨max M₀ (M_prev + 1), by omega, by linarith [hM₀ _ (le_max_left M₀ (M_prev + 1))]⟩
  let M : ℕ → ℕ := Nat.rec 0 fun p M_prev ↦ Classical.choose (hM_step p M_prev)
  have hM_strict : ∀ p, M p < M (p + 1) := fun p ↦ (Classical.choose_spec (hM_step p (M p))).1
  have hM_tail : ∀ p, ∑' i, u i - ∑ i ∈ Finset.range (M (p + 1)), u i < ε / (4 : ℝ) ^ (p + 1) :=
    fun p ↦ (Classical.choose_spec (hM_step p (M p))).2
  have hM_le : ∀ p, p ≤ M p :=
    Nat.rec le_rfl fun p ih ↦ Nat.succ_le_of_lt (ih.trans_lt (hM_strict p))
  let I : ℕ → Finset ℕ := fun p ↦ Finset.Ico (M p) (M (p + 1))
  have hI_part : ∀ P : ℕ, (Finset.range P).biUnion I = Finset.range (M P) := fun P ↦ by
    induction P with
    | zero => simp [M]
    | succ P ih =>
        rw [Finset.range_add_one, Finset.biUnion_insert, ih, Finset.range_eq_Ico,
          Finset.range_eq_Ico, Finset.union_comm,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (M P)) (hM_strict P).le]
  have hI_mono : ∀ p₁ p₂, p₁ < p₂ → Disjoint (I p₁) (I p₂) := fun p₁ p₂ hlt ↦ by
    have hle : M (p₁ + 1) ≤ M p₂ :=
      (strictMono_nat_of_lt_succ hM_strict).monotone (Nat.succ_le_of_lt hlt)
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [I, Finset.mem_Ico] at hx1 hx2; omega
  have hI_disj : Pairwise (Disjoint on I) := fun _ _ hne ↦
    (lt_or_gt_of_ne hne).elim (hI_mono _ _) fun h ↦ (hI_mono _ _ h).symm
  let r_p : ℕ → ℝ := fun p ↦ (α / 4) * (1 / 2 : ℝ) ^ p
  have hr_p_pos : ∀ p, 0 < r_p p := fun p ↦ by dsimp [r_p]; positivity
  let active_p : ℕ → Finset (Fin N × ℕ) := fun p ↦
    (Finset.univ ×ˢ I p).filter fun ai ↦
      (A ai.1 ∩ c ai.1 ai.2).Nonempty ∧ 0 < Metric.ediam (c ai.1 ai.2)
  have hact_p : ∀ p ai, ai ∈ active_p p →
      (A ai.1 ∩ c ai.1 ai.2).Nonempty ∧ 0 < Metric.ediam (c ai.1 ai.2) :=
    fun p ai hai ↦ (Finset.mem_filter.mp hai).2
  let E_qp : ℕ → Set (Fin n → ℝ) := fun p ↦
    {y | ENNReal.ofReal (r_p p) < ∑ ai ∈ active_p p,
      ⨆ _ : y ∈ f ai.1 '' (A ai.1 ∩ c ai.1 ai.2), Metric.ediam (c ai.1 ai.2) ^ t_dim}
  have hEq_cov : E_q ⊆ ⋃ p : ℕ, E_qp p := fun y hy ↦ by
    let g_term : Fin N → ℕ → ℝ≥0∞ := fun a i ↦
      if (A a ∩ c a i).Nonempty ∧ 0 < Metric.ediam (c a i) ∧ y ∈ f a '' (A a ∩ c a i) then
        Metric.ediam (c a i) ^ t_dim else 0
    have hpre_le_term : ∀ a i, pre_t (A a ∩ c a i ∩ f a ⁻¹' {y}) ≤ g_term a i := fun a i ↦ by
      dsimp only [g_term]; split_ifs with h
      · exact (OuterMeasure.mkMetric'.pre_le ((Metric.ediam_mono (inter_subset_left.trans
          inter_subset_right)).trans ((hc_diam a i).trans hη_q))).trans (ENNReal.rpow_le_rpow
          (Metric.ediam_mono (inter_subset_left.trans inter_subset_right)) ht.le)
      · push Not at h
        by_cases hy_im : y ∈ f a '' (A a ∩ c a i)
        · have hne : (A a ∩ c a i).Nonempty := by rcases hy_im with ⟨x, hx, -⟩; exact ⟨x, hx⟩
          have hed0 : Metric.ediam (A a ∩ c a i ∩ f a ⁻¹' {y}) ≤ 0 :=
            (Metric.ediam_mono (inter_subset_left.trans inter_subset_right)).trans_eq
              (nonpos_iff_eq_zero.mp (not_lt.mp fun hpos ↦ h hne hpos hy_im))
          refine (OuterMeasure.mkMetric'.pre_le (hed0.trans zero_le)).trans ?_
          rw [nonpos_iff_eq_zero.mp hed0, ENNReal.zero_rpow_of_pos ht]
        · rw [show A a ∩ c a i ∩ f a ⁻¹' {y} = ∅ by
            ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
              iff_false]; rintro ⟨hx, rfl⟩; exact hy_im ⟨x, hx, rfl⟩, measure_empty]
    have hsum_α : ENNReal.ofReal α < ∑' p : ℕ, ∑ i ∈ I p, ∑ a : Fin N, g_term a i := by
      have hsub (a : Fin N) : A a ∩ f a ⁻¹' {y} ⊆ ⋃ i, A a ∩ c a i ∩ f a ⁻¹' {y} :=
        fun _ ⟨hxA, hxf⟩ ↦ by
          obtain ⟨i, hxi⟩ := mem_iUnion.mp (hc_cov a hxA)
          exact mem_iUnion.mpr ⟨i, ⟨hxA, hxi⟩, hxf⟩
      have h1 : ENNReal.ofReal α < ∑ a : Fin N, ∑' i : ℕ, g_term a i :=
        hy.trans_le (Finset.sum_le_sum fun a _ ↦ (OuterMeasure.mono pre_t (hsub a)).trans
          ((measure_iUnion_le _).trans (tsum_le_tsum (hpre_le_term a))))
      have h2 : ∑ a : Fin N, ∑' i : ℕ, g_term a i = ∑' i : ℕ, ∑ a : Fin N, g_term a i :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
      refine h1.trans_le (h2.le.trans ?_)
      rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_le fun K_n ↦ (Finset.sum_le_sum_of_subset
        (Finset.range_mono (hM_le K_n))).trans (by
          rw [← hI_part K_n, Finset.sum_biUnion fun _ _ _ _ hne ↦ hI_disj hne]
          exact sum_le_tsum _)
    have hrewrite : ∀ p : ℕ, (∑ i ∈ I p, ∑ a : Fin N, g_term a i) =
        ∑ ai ∈ active_p p, ⨆ _ : y ∈ f ai.1 '' (A ai.1 ∩ c ai.1 ai.2),
          Metric.ediam (c ai.1 ai.2) ^ t_dim := fun p ↦ by
      rw [← Finset.sum_product_right (f := fun ai : Fin N × ℕ ↦ g_term ai.1 ai.2)]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun ai hai hnf ↦ ?_).symm.trans
        (Finset.sum_congr rfl fun ai hai ↦ ?_)
      · rw [Finset.mem_filter, not_and] at hnf; dsimp only [g_term]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnf hai ⟨h.1, h.2.1⟩)
      · have h1 := hact_p p ai hai; dsimp only [g_term]
        by_cases hy_im : y ∈ f ai.1 '' (A ai.1 ∩ c ai.1 ai.2)
        · rw [ciSup_pos hy_im, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.1, h1.2, hy_im⟩ h]
        · simp [hy_im]
    simp_rw [hrewrite] at hsum_α
    by_contra hnot; simp only [mem_iUnion, E_qp, mem_ofPred_eq, not_exists, not_lt] at hnot
    have hhas : HasSum r_p (α / 2) := by
      convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (α / 4) using 1; ring
    linarith [show α < α / 2 from (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
      (hsum_α.trans_le ((tsum_le_tsum hnot).trans_eq (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ (hr_p_pos p).le) hhas.summable,
          hhas.tsum_eq])))]
  have hact_sum_eq : ∀ p : ℕ,
      ∑ ai ∈ active_p p, (Metric.ediam (c ai.1 ai.2)).toReal ^ (m_dim + t_dim) =
        ∑ i ∈ I p, ∑ a : Fin N, v a i := fun p ↦ by
    rw [← Finset.sum_product_right (f := fun ai : Fin N × ℕ ↦ v ai.1 ai.2)]
    refine (Finset.sum_congr rfl fun ai hai ↦ ?_).trans
      (Finset.sum_subset (Finset.filter_subset _ _) fun ai hai hnf ↦ ?_)
    · dsimp only [v]; exact (ite_eq_left_iff.mpr fun h ↦ absurd (hact_p p ai hai) h).symm
    · rw [Finset.mem_filter, not_and] at hnf; dsimp only [v]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnf hai h)
  have hpre_0 : pre_m (E_qp 0) ≤ rhs + ENNReal.ofReal (C_const * ((N : ℝ) * δ_ε)) := by
    have hblk := pre_m_block_bound (t_dim := t_dim) hK hf hm c k_max hc_bound hc_fin
      (active_p 0) (hact_p 0) (r_p 0) (hr_p_pos 0)
    rw [hact_sum_eq 0] at hblk
    have hsum0 : ∑ i ∈ I 0, ∑ a : Fin N, v a i ≤ ∑ a : Fin N, ∑' i : ℕ, v a i :=
      Finset.sum_comm.le.trans (Finset.sum_le_sum fun a _ ↦
        (hv_summable a).sum_le_tsum (I 0) fun i _ ↦ hv_nn a i)
    have hofReal_0 : ENNReal.ofReal (∑ a : Fin N, ∑' i : ℕ, v a i) ≤
        ∑ a : Fin N, (μH[m_dim + t_dim] (A a) + ENNReal.ofReal δ_ε) :=
      (ENNReal.ofReal_sum_of_nonneg fun a _ ↦ tsum_nonneg (hv_nn a)).le.trans
        (Finset.sum_le_sum fun a _ ↦
          (ENNReal.ofReal_tsum_of_nonneg (hv_nn a) (hv_summable a)).symm ▸ hv_tsum_le a)
    have hC_eq : ENNReal.ofReal C_const =
        ENNReal.ofReal (4 * (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim / α) * (K : ℝ≥0∞) ^ m_dim := by
      simp only [C_const]; rw [ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg K) hm.le, ENNReal.ofReal_coe_nnreal]
    calc pre_m (E_qp 0) ≤ ENNReal.ofReal (C_const * ∑ a : Fin N, ∑' i : ℕ, v a i) :=
          hblk.trans (ENNReal.ofReal_le_ofReal (by
            rw [show (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim * (K : ℝ) ^ m_dim / r_p 0 = C_const by
              simp only [r_p, pow_zero, mul_one, C_const]; ring]
            exact mul_le_mul_of_nonneg_left hsum0 hC_pos.le))
      _ = ENNReal.ofReal C_const * ENNReal.ofReal (∑ a : Fin N, ∑' i : ℕ, v a i) :=
          ENNReal.ofReal_mul hC_pos.le
      _ ≤ ENNReal.ofReal C_const * ∑ a : Fin N, (μH[m_dim + t_dim] (A a) + ENNReal.ofReal δ_ε) :=
          mul_le_mul_of_nonneg_left hofReal_0 zero_le
      _ = rhs + ENNReal.ofReal (C_const * ((N : ℝ) * δ_ε)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add]
          congr 1
          · rw [hC_eq, mul_assoc, Finset.mul_sum]
          · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
              ← ENNReal.ofReal_mul hC_pos.le]
  have hpre_succ : ∀ p : ℕ, pre_m (E_qp (p + 1)) ≤
      ENNReal.ofReal (C_const * ε * (1 / 2 : ℝ) ^ (p + 1)) := fun p ↦ by
    have hblk := pre_m_block_bound (t_dim := t_dim) hK hf hm c k_max hc_bound hc_fin
      (active_p (p + 1)) (hact_p (p + 1)) (r_p (p + 1)) (hr_p_pos (p + 1))
    rw [hact_sum_eq (p + 1)] at hblk
    have htail : ∑ i ∈ I (p + 1), ∑ a : Fin N, v a i < ε / (4 : ℝ) ^ (p + 1) := by
      have h1 : ∑ i ∈ I (p + 1), u i =
          ∑ i ∈ Finset.range (M (p + 2)), u i - ∑ i ∈ Finset.range (M (p + 1)), u i :=
        Finset.sum_Ico_eq_sub _ (hM_strict (p + 1)).le
      have h2 := hu_sum.sum_le_tsum (Finset.range (M (p + 2))) fun i _ ↦ hu_nn i
      change ∑ i ∈ I (p + 1), u i < _; linarith [hM_tail p]
    refine hblk.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim * (K : ℝ) ^ m_dim / r_p (p + 1) =
        C_const * (2 : ℝ) ^ (p + 1) by simp only [r_p, C_const, one_div, inv_pow]; field_simp]
    refine (mul_le_mul_of_nonneg_left htail.le (by positivity)).trans_eq ?_
    rw [show (4 : ℝ) ^ (p + 1) = (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p + 1) by
      rw [← mul_pow]; norm_num, one_div, inv_pow]; field_simp
  have hsum_succ : ∑' p : ℕ, pre_m (E_qp (p + 1)) ≤ ENNReal.ofReal (C_const * ε) := by
    have hhas : HasSum (fun p : ℕ ↦ C_const * ε * (1 / 2 : ℝ) ^ (p + 1)) (C_const * ε) := by
      convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (C_const * ε * (1 / 2)) using 1
      · ext p; rw [pow_succ']; ring
      · ring
    exact (tsum_le_tsum hpre_succ).trans_eq (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ by positivity) hhas.summable, hhas.tsum_eq])
  calc pre_m E_q ≤ pre_m (⋃ p : ℕ, E_qp p) := OuterMeasure.mono pre_m hEq_cov
    _ ≤ ∑' p : ℕ, pre_m (E_qp p) := measure_iUnion_le _
    _ = pre_m (E_qp 0) + ∑' p : ℕ, pre_m (E_qp (p + 1)) :=
        tsum_eq_zero_add' CompleteLattice.summable
    _ ≤ (rhs + ENNReal.ofReal (C_const * ((N : ℝ) * δ_ε))) + ENNReal.ofReal (C_const * ε) :=
        add_le_add hpre_0 hsum_succ
    _ = rhs + ENNReal.ofReal (C_const * ((N : ℝ) * δ_ε) + C_const * ε) := by
        rw [add_assoc, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ rhs + (ε_nn : ℝ≥0∞) := by
        gcongr; rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
        have hcalc : C_const * ((N : ℝ) * δ_ε) + C_const * ε = (3 / 4 : ℝ) * (ε_nn : ℝ) := by
          dsimp [δ_ε, ε]; field_simp [hC_pos.ne', hN_pos.ne']; ring
        linarith [NNReal.coe_nonneg ε_nn]

private lemma eilenberg_finite_dyadic {n : ℕ} {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {N : ℕ} {A : Fin N → Set X} {f : Fin N → X → (Fin n → ℝ)}
    {K : ℝ≥0} (hK : 0 < K) (hf : ∀ a, LipschitzOnWith K (f a) (A a))
    {m_dim t_dim : ℝ} (hm : 0 < m_dim) (ht : 0 < t_dim) {α : ℝ} (hα : 0 < α) :
    μH[m_dim] {y : Fin n → ℝ | ENNReal.ofReal α < ∑ a : Fin N, μH[t_dim] (A a ∩ f a ⁻¹' {y})} ≤
      ENNReal.ofReal (4 * (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim / α) *
        ∑ a : Fin N, (K : ℝ≥0∞) ^ m_dim * μH[m_dim + t_dim] (A a) := by
  classical
  let E : Set (Fin n → ℝ) := {y | ENNReal.ofReal α < ∑ a : Fin N, μH[t_dim] (A a ∩ f a ⁻¹' {y})}
  rcases eq_or_ne N 0 with rfl | hN_ne
  · change μH[m_dim] E ≤ _; rw [show E = ∅ by ext y; simp [E, not_lt.mpr (zero_le :
      (0 : ℝ≥0∞) ≤ ENNReal.ofReal α)], measure_empty]; exact zero_le
  by_cases htop : ∃ a : Fin N, μH[m_dim + t_dim] (A a) = ⊤
  · obtain ⟨a₀, ha₀⟩ := htop
    have hc_ne : ENNReal.ofReal (4 * (3 : ℝ) ^ n * (2 : ℝ) ^ m_dim / α) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hsum_top : (∑ a : Fin N, (K : ℝ≥0∞) ^ m_dim * μH[m_dim + t_dim] (A a)) = ⊤ :=
      eq_top_iff.mpr ((by simp [ha₀, (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hK)
        ENNReal.coe_ne_top).ne'] : (⊤ : ℝ≥0∞) = (K : ℝ≥0∞) ^ m_dim *
        μH[m_dim + t_dim] (A a₀)).trans_le (Finset.single_le_sum
        (f := fun a : Fin N ↦ (K : ℝ≥0∞) ^ m_dim * μH[m_dim + t_dim] (A a))
        (fun _ _ ↦ zero_le) (Finset.mem_univ a₀)))
    rw [hsum_top, ENNReal.mul_top hc_ne]; exact le_top
  push Not at htop
  have hfin_A : ∀ a : Fin N, μH[m_dim + t_dim] (A a) < ⊤ := fun a ↦ (htop a).lt_top
  let pre_t : ℕ → OuterMeasure X := fun q ↦
    OuterMeasure.mkMetric'.pre (fun s : Set X ↦ Metric.ediam s ^ t_dim) ((q : ℝ≥0∞)⁻¹)
  have hpre_t_mono : Monotone pre_t := fun _ _ h ↦ OuterMeasure.mkMetric'.mono_pre_nat _ h
  have hH_t_eq : ∀ s : Set X, μH[t_dim] s = ⨆ q : ℕ, pre_t (q + 1) s := fun s ↦ by
    rw [show μH[t_dim] s = (OuterMeasure.mkMetric (fun r ↦ r ^ t_dim) : OuterMeasure X) s by
      rw [Measure.hausdorffMeasure, OuterMeasure.coe_mkMetric],
      OuterMeasure.mkMetric, OuterMeasure.mkMetric'.eq_iSup_nat, OuterMeasure.iSup_apply]
    exact le_antisymm (iSup_le fun q ↦ le_iSup_of_le q (hpre_t_mono (Nat.le_succ q) s))
      (iSup_le fun q ↦ le_iSup (fun k ↦ pre_t k s) (q + 1))
  let E_q : ℕ → Set (Fin n → ℝ) :=
    fun q ↦ {y | ENNReal.ofReal α < ∑ a : Fin N, pre_t (q + 1) (A a ∩ f a ⁻¹' {y})}
  have hEq_mono : Monotone E_q := fun _ _ hq _ hy ↦
    hy.trans_le (Finset.sum_le_sum fun _ _ ↦ hpre_t_mono (Nat.add_le_add_right hq 1) _)
  have hE_sub : E ⊆ ⋃ q : ℕ, E_q q := fun y hy ↦ by
    dsimp only [E, mem_ofPred_eq] at hy; simp_rw [hH_t_eq] at hy
    rw [monotone_finset_sum_iSup Finset.univ (fun a q ↦ pre_t (q + 1) (A a ∩ f a ⁻¹' {y}))
      fun _ _ _ hq ↦ hpre_t_mono (Nat.add_le_add_right hq 1) _] at hy
    exact mem_iUnion.mpr (lt_iSup_iff.mp hy)
  let M_q : ℕ → Set (Fin n → ℝ) := fun q ↦ ⋂ k ≥ q, toMeasurable (μH[m_dim]) (E_q k)
  have hMq_mono : Monotone M_q :=
    fun _ _ hq ↦ subset_iInter₂ fun k hk ↦ iInter₂_subset k (hq.trans hk)
  have hμE_le : μH[m_dim] E ≤ ⨆ q : ℕ, μH[m_dim] (E_q q) :=
    (measure_mono (hE_sub.trans (iUnion_mono fun _ ↦ subset_iInter₂ fun _ hk ↦
      (hEq_mono hk).trans (subset_toMeasurable _ _)))).trans (hMq_mono.measure_iUnion.trans_le
      (iSup_le fun q ↦ le_iSup_of_le q
        ((measure_mono (iInter₂_subset q le_rfl)).trans_eq (measure_toMeasurable _))))
  refine hμE_le.trans (iSup_le fun q ↦ ?_)
  rw [show μH[m_dim] (E_q q) = ⨆ (r : ℝ≥0∞) (_ : 0 < r),
      OuterMeasure.mkMetric'.pre (fun s : Set (Fin n → ℝ) ↦ Metric.ediam s ^ m_dim) r (E_q q) by
    rw [show μH[m_dim] (E_q q) = (OuterMeasure.mkMetric (fun r ↦ r ^ m_dim) :
        OuterMeasure (Fin n → ℝ)) (E_q q) by
      rw [Measure.hausdorffMeasure, OuterMeasure.coe_mkMetric],
      OuterMeasure.mkMetric, OuterMeasure.mkMetric']; simp only [OuterMeasure.iSup_apply]]
  refine iSup₂_le fun r hr ↦ ?_
  obtain ⟨k_max, hkmax_le⟩ : ∃ k_max : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k_max) ≤ r := by
    by_cases hr_top : r = ⊤
    · exact ⟨0, hr_top ▸ le_top⟩
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
      refine ⟨⌊Real.logb 2 r.toReal⌋,
        (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal hr_top)⟩
      rw [← Real.rpow_intCast]
      conv_rhs => rw [← Real.rpow_logb zero_lt_two (by norm_num) hr_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le (Real.logb 2 r.toReal))
  exact (OuterMeasure.mkMetric'.mono_pre _ hkmax_le (E_q q)).trans
    (eilenberg_pre_m_bound hN_ne hK hf hm ht hα hfin_A q k_max)

end EilenbergFinite

/-! ### 3. Local `C^1` Rank-`j` Rescaling and Global Fiber Nullity -/

section RankDeficientLocal

private lemma snd_apply_zero_eq_zero_of_finrank_range_eq {q k p : ℕ}
    {M : ((Fin q → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] ((Fin q → ℝ) × (Fin p → ℝ))}
    (hfst : ∀ z, (M z).1 = z.1) (hrank : finrank ℝ (LinearMap.range M) = q)
    (w : Fin k → ℝ) : (M (0, w)).2 = 0 := by
  let proj₁ : LinearMap.range M →ₗ[ℝ] (Fin q → ℝ) :=
    (LinearMap.fst ℝ (Fin q → ℝ) (Fin p → ℝ)).comp (LinearMap.range M).subtype
  have hsurj : Surjective proj₁ :=
    fun u ↦ ⟨⟨M (u, 0), LinearMap.mem_range_self M (u, 0)⟩, hfst (u, 0)⟩
  have hker_zero : finrank ℝ (LinearMap.ker proj₁) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker proj₁
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_pi, Fintype.card_fin, hrank] at hrn
    omega
  have := Module.finrank_zero_iff.mp hker_zero
  exact congrArg Prod.snd (congrArg (fun x : LinearMap.ker proj₁ ↦ x.1.1)
    (Subsingleton.elim ⟨⟨M (0, w), LinearMap.mem_range_self M (0, w)⟩, hfst (0, w)⟩ 0))

private lemma exists_linear_rank_splitting {k n m : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hm : finrank ℝ (LinearMap.range L.toLinearMap) = m) :
    ∃ (eF : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin m → ℝ) × (Fin (n - m) → ℝ))
      (πK : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k - m) → ℝ))
      (eE : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin m → ℝ) × (Fin (k - m) → ℝ)),
      ∀ x, eE x = ((eF (L x)).1, πK x) := by
  classical
  set W := LinearMap.range L.toLinearMap; set K := LinearMap.ker L.toLinearMap
  have hKdim : finrank ℝ K = k - m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [hm, finrank_euclideanSpace_fin] at hrn; change m + finrank ℝ K = k at hrn; omega
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  have hW'dim : finrank ℝ W' = n - m := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hWW'
    rw [hm, finrank_euclideanSpace_fin] at h1; omega
  let eFW := (Submodule.prodEquivOfIsCompl W W' hWW').symm.toContinuousLinearEquiv
  let eF : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin m → ℝ) × (Fin (n - m) → ℝ) :=
    eFW.trans ((ContinuousLinearEquiv.ofFinrankEq (by simp [hm])).prodCongr
      (ContinuousLinearEquiv.ofFinrankEq (by simp [hW'dim])))
  let pq : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin (n - m) → ℝ)).comp (eF : _ →L[ℝ] _)
  obtain ⟨K', hKK'⟩ := Submodule.exists_isCompl K
  let eEK := (Submodule.prodEquivOfIsCompl K K' hKK').symm.toContinuousLinearEquiv
  let πK : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k - m) → ℝ) :=
    ((ContinuousLinearEquiv.ofFinrankEq (by simp [hKdim]) : K ≃L[ℝ] (Fin (k - m) → ℝ)) :
        K →L[ℝ] _).comp ((ContinuousLinearMap.fst ℝ K K').comp (eEK : _ →L[ℝ] _))
  let T : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin m → ℝ) × (Fin (k - m) → ℝ) := (pq.comp L).prod πK
  have hT_inj : Injective T := by
    intro x₁ x₂ hx; rw [← sub_eq_zero]; set z := x₁ - x₂
    have h0 : T z = 0 := by rw [map_sub, hx, sub_self]
    have hLz : L z = 0 := by
      have hsymm : eFW.symm (⟨L z, LinearMap.mem_range_self L.toLinearMap z⟩, 0) = L z := by
        change (W.subtype.coprod W'.subtype) (_, 0) = L z; simp
      have hfw : (eFW (L z)).1 = ⟨L z, LinearMap.mem_range_self L.toLinearMap z⟩ :=
        (congrArg (fun t ↦ (eFW t).1) hsymm).symm.trans (by simp)
      simpa [T, pq, eF, hfw] using congrArg Prod.fst h0
    have hek : (eEK z).1 = ⟨z, hLz⟩ := by
      have hsymm : eEK.symm (⟨z, hLz⟩, 0) = z := by
        change (K.subtype.coprod K'.subtype) (⟨z, hLz⟩, 0) = z; simp
      exact (congrArg (fun t ↦ (eEK t).1) hsymm).symm.trans (by simp)
    exact congrArg Subtype.val
      (by simpa [T, πK, hek] using congrArg Prod.snd h0 : (⟨z, hLz⟩ : K) = 0)
  have hfin_eq : finrank ℝ (EuclideanSpace ℝ (Fin k)) =
      finrank ℝ ((Fin m → ℝ) × (Fin (k - m) → ℝ)) := by
    rw [finrank_euclideanSpace_fin, finrank_prod, finrank_pi, finrank_pi, Fintype.card_fin,
      Fintype.card_fin]
    have := hm ▸ LinearMap.finrank_range_le L.toLinearMap
    rw [finrank_euclideanSpace_fin] at this; omega
  exact ⟨eF, πK, (LinearEquiv.ofBijective (T : _ →ₗ[ℝ] _)
    ⟨hT_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hT_inj⟩
    ).toContinuousLinearEquiv, fun _ ↦ rfl⟩

private def prodFinIsometryEquiv (a b : ℕ) :
    ((Fin a → ℝ) × (Fin b → ℝ)) ≃ᵢ (Fin (a + b) → ℝ) where
  toEquiv := Fin.appendEquiv a b
  isometry_toFun := isometry_iff_dist_eq.mpr fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ by
    change dist (Fin.append u₁ v₁) (Fin.append u₂ v₂) = dist (u₁, v₁) (u₂, v₂)
    refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr (Fin.addCases
      (fun i ↦ by rw [Fin.append_left, Fin.append_left, Prod.dist_eq]
                  exact (dist_le_pi_dist u₁ u₂ i).trans (le_max_left _ _))
      (fun i ↦ by rw [Fin.append_right, Fin.append_right, Prod.dist_eq]
                  exact (dist_le_pi_dist v₁ v₂ i).trans (le_max_right _ _)))) ?_
    rw [Prod.dist_eq]
    exact max_le ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ by
      simpa [Fin.append_left] using
        dist_le_pi_dist (Fin.append u₁ v₁) (Fin.append u₂ v₂) (Fin.castAdd b i))
      ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ by
        simpa [Fin.append_right] using
          dist_le_pi_dist (Fin.append u₁ v₁) (Fin.append u₂ v₂) (Fin.natAdd a i))

private lemma hausdorffMeasure_Icc_prod_eq {j d k : ℕ} (hjk : j + d = k)
    (a_u b_u : Fin j → ℝ) (a_v b_v : Fin d → ℝ) :
    μH[(k : ℝ)] (Set.Icc a_u b_u ×ˢ Set.Icc a_v b_v) =
      (∏ i : Fin j, ENNReal.ofReal (b_u i - a_u i)) *
        ∏ i : Fin d, ENNReal.ofReal (b_v i - a_v i) := by
  let e := prodFinIsometryEquiv j d
  have himg : e '' (Set.Icc a_u b_u ×ˢ Set.Icc a_v b_v) =
      Set.Icc (Fin.append a_u a_v) (Fin.append b_u b_v) := by
    ext x
    simp only [mem_image, mem_prod, mem_Icc, Prod.exists, e, prodFinIsometryEquiv,
      IsometryEquiv.coe_mk]
    refine ⟨fun ⟨u, v, ⟨⟨hau, hbu⟩, ⟨hav, hbv⟩⟩, hx⟩ ↦ hx ▸ ⟨Fin.addCases (fun i ↦ by
          simpa [Fin.append_left] using hau i) (fun i ↦ by simpa [Fin.append_right] using hav i),
        Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hbu i)
          (fun i ↦ by simpa [Fin.append_right] using hbv i)⟩,
      fun ⟨hax, hbx⟩ ↦ ⟨fun i ↦ x (Fin.castAdd d i), fun i ↦ x (Fin.natAdd j i),
        ⟨⟨fun i ↦ by simpa [Fin.append_left] using hax (Fin.castAdd d i),
          fun i ↦ by simpa [Fin.append_left] using hbx (Fin.castAdd d i)⟩,
         ⟨fun i ↦ by simpa [Fin.append_right] using hax (Fin.natAdd j i),
          fun i ↦ by simpa [Fin.append_right] using hbx (Fin.natAdd j i)⟩⟩,
        funext (Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _))⟩⟩
  rw [← e.hausdorffMeasure_image (k : ℝ), himg, ← hjk,
    show ((j + d : ℕ) : ℝ) = (Fintype.card (Fin (j + d)) : ℝ) by simp,
    hausdorffMeasure_pi_real, Real.volume_Icc_pi, Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

private def subbox {d : ℕ} (c : Fin d → ℝ) (r : ℝ) (M : ℕ) (α : Fin d → Fin M) :
    Set (Fin d → ℝ) :=
  Set.Icc (fun i ↦ c i - r + (α i : ℝ) * (2 * r / M))
    (fun i ↦ c i - r + ((α i : ℝ) + 1) * (2 * r / M))

private lemma subbox_subset_closedBall {d : ℕ} (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    {M : ℕ} (hM : 0 < M) (α : Fin d → Fin M) : subbox c r M α ⊆ Metric.closedBall c r := by
  intro x hx; rw [Metric.mem_closedBall, dist_pi_le_iff hr]; intro i
  rw [Real.dist_eq, abs_sub_le_iff]; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlo : 0 ≤ (α i : ℝ) * (2 * r / M) := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have h1 : (α i : ℝ) + 1 ≤ M := by exact_mod_cast (α i).isLt
  have hhi : ((α i : ℝ) + 1) * (2 * r / M) ≤ 2 * r :=
    (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
  constructor <;> linarith [hx.1 i, hx.2 i]

private lemma closedBall_subset_iUnion_subbox {d : ℕ} (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r)
    {M : ℕ} (hM : 0 < M) : Metric.closedBall c r ⊆ ⋃ α : Fin d → Fin M, subbox c r M α := by
  intro x hx; rw [Metric.mem_closedBall, dist_pi_le_iff hr.le] at hx
  let step : ℝ := 2 * r / M
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hstep : 0 < step := by positivity
  let idx : Fin d → ℕ := fun i ↦ min (M - 1) ⌊(x i - (c i - r)) / step⌋₊
  refine mem_iUnion.mpr ⟨fun i ↦ ⟨idx i, (min_le_left _ _).trans_lt (Nat.sub_lt hM zero_lt_one)⟩,
    fun i ↦ ?_, fun i ↦ ?_⟩ <;> have hxi := abs_sub_le_iff.mp ((Real.dist_eq _ _).symm ▸ hx i)
  · have hle_fl : (idx i : ℝ) ≤ (x i - (c i - r)) / step := ((Nat.cast_le (α := ℝ)).mpr
      (min_le_right _ _)).trans (Nat.floor_le (div_nonneg (by linarith) hstep.le))
    rw [le_div_iff₀ hstep] at hle_fl; dsimp only; linarith
  · have hle_M : (x i - (c i - r)) / step ≤ M := (div_le_iff₀ hstep).mpr
      (by rw [show (M : ℝ) * step = 2 * r by dsimp [step]; field_simp]; linarith)
    have hlt_up : (x i - (c i - r)) / step ≤ (idx i : ℝ) + 1 := by
      by_cases hcmp : M - 1 ≤ ⌊(x i - (c i - r)) / step⌋₊
      · rw [show idx i = M - 1 from min_eq_left hcmp, Nat.cast_sub hM, Nat.cast_one]; linarith
      · rw [show idx i = ⌊(x i - (c i - r)) / step⌋₊ from min_eq_right (le_of_not_ge hcmp)]
        exact (Nat.lt_floor_add_one _).le
    rw [div_le_iff₀ hstep] at hlt_up; dsimp only; linarith

private lemma dist_le_of_mem_subbox {d : ℕ} (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    {M : ℕ} (hM : 0 < M) (α : Fin d → Fin M) {x y : Fin d → ℝ}
    (hx : x ∈ subbox c r M α) (hy : y ∈ subbox c r M α) : dist x y ≤ 2 * r / M := by
  rw [dist_pi_le_iff (by positivity)]; intro i; rw [Real.dist_eq, abs_sub_le_iff]
  have : ((α i : ℝ) + 1) * (2 * r / M) - (α i : ℝ) * (2 * r / M) = 2 * r / M := by ring
  constructor <;> linarith [hx.1 i, hx.2 i, hy.1 i, hy.2 i]

private lemma exists_local_rank_lt_null {k n m j : ℕ}
    (hm : 1 ≤ m) (hmk : m < k) (hmn : m ≤ n) (hjm : j < m)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (a : EuclideanSpace ℝ (Fin k))
    (ha : finrank ℝ (LinearMap.range (fderiv ℝ φ a).toLinearMap) = j) :
    ∃ W : Set (EuclideanSpace ℝ (Fin k)), IsOpen W ∧ a ∈ W ∧
      ∀ᵐ y ∂μHE[m],
        μHE[k - m] (({x | finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = j} ∩
          W) ∩ φ ⁻¹' {y}) = 0 := by
  classical
  let R_j : Set (EuclideanSpace ℝ (Fin k)) :=
    {x | finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = j}
  obtain ⟨eF, πK, eE, heE⟩ := exists_linear_rank_splitting (fderiv ℝ φ a) ha
  have hjp : j + (n - j) = n := Nat.add_sub_of_le (hjm.le.trans hmn)
  have hjk : j + (k - j) = k := Nat.add_sub_of_le (hjm.le.trans hmk.le)
  let pq : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin j → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin j → ℝ) (Fin (n - j) → ℝ)).comp (eF : _ →L[ℝ] _)
  let prem : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin (n - j) → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin j → ℝ) (Fin (n - j) → ℝ)).comp (eF : _ →L[ℝ] _)
  let Φ₀ : EuclideanSpace ℝ (Fin k) → (Fin j → ℝ) × (Fin (k - j) → ℝ) :=
    fun x ↦ (pq (φ x), πK x)
  have hΦ₀_cd : ContDiff ℝ 1 Φ₀ := (pq.contDiff.comp hφ).prodMk πK.contDiff
  have hΦ₀c : ContDiffAt ℝ 1 Φ₀ a := hΦ₀_cd.contDiffAt
  have hΦ₀d : HasFDerivAt Φ₀ (eE : _ →L[ℝ] _) a := by
    rw [show (eE : _ →L[ℝ] _) = (pq.comp (fderiv ℝ φ a)).prod πK from ContinuousLinearMap.ext heE]
    exact (pq.hasFDerivAt.comp a (hφ.differentiable one_ne_zero a).hasFDerivAt).prodMk
      πK.hasFDerivAt
  set Ψ := hΦ₀c.localInverse hΦ₀d one_ne_zero
  have hΨc : ContDiffAt ℝ 1 Ψ (Φ₀ a) := hΦ₀c.to_localInverse hΦ₀d one_ne_zero
  have hleft : ∀ᶠ x in 𝓝 a, Ψ (Φ₀ x) = x :=
    (hΦ₀c.hasStrictFDerivAt hΦ₀d one_ne_zero).eventually_left_inverse
  have hright : ∀ᶠ z in 𝓝 (Φ₀ a), Φ₀ (Ψ z) = z :=
    (hΦ₀c.hasStrictFDerivAt hΦ₀d one_ne_zero).eventually_right_inverse
  let u₀ : Fin j → ℝ := (Φ₀ a).1
  let v₀ : Fin (k - j) → ℝ := (Φ₀ a).2
  have hleft_z : ∀ᶠ z in 𝓝 (u₀, v₀), ∀ᶠ w in 𝓝 (Ψ z), Ψ (Φ₀ w) = w := by
    change ∀ᶠ z in 𝓝 (Φ₀ a), _
    exact hΨc.continuousAt.preimage_mem_nhds
      (by rw [hleft.self_of_nhds]; exact hleft.eventually_nhds)
  have hB_ev : ∀ᶠ z in 𝓝 (u₀, v₀),
      Φ₀ (Ψ z) = z ∧ ContDiffAt ℝ 1 Ψ z ∧ ∀ᶠ w in 𝓝 (Ψ z), Ψ (Φ₀ w) = w :=
    hright.and ((hΨc.eventually (by simp)).and hleft_z)
  rw [nhds_prod_eq, Filter.Eventually, mem_prod_iff] at hB_ev
  obtain ⟨A_u, hAu, A_v, hAv, hProdSub⟩ := hB_ev
  obtain ⟨r_a, hr_a, hBu⟩ := Metric.mem_nhds_iff.mp hAu
  obtain ⟨r_b, hr_b, hBv⟩ := Metric.mem_nhds_iff.mp hAv
  let r₁ : ℝ := min r_a r_b / 2
  have hr₁ : 0 < r₁ := by positivity
  let B : Set ((Fin j → ℝ) × (Fin (k - j) → ℝ)) :=
    Metric.ball u₀ (2 * r₁) ×ˢ Metric.ball v₀ (2 * r₁)
  have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hB_prop : ∀ z ∈ B, Φ₀ (Ψ z) = z ∧ ContDiffAt ℝ 1 Ψ z ∧ ∀ᶠ w in 𝓝 (Ψ z), Ψ (Φ₀ w) = w :=
    fun z hz ↦ hProdSub
      ⟨hBu (Metric.ball_subset_ball (by dsimp [r₁]; linarith [min_le_left r_a r_b]) hz.1),
       hBv (Metric.ball_subset_ball (by dsimp [r₁]; linarith [min_le_right r_a r_b]) hz.2)⟩
  let K₀ : Set ((Fin j → ℝ) × (Fin (k - j) → ℝ)) :=
    Metric.closedBall u₀ r₁ ×ˢ Metric.closedBall v₀ r₁
  have hK₀_sub : K₀ ⊆ B := prod_mono (Metric.closedBall_subset_ball (by linarith))
    (Metric.closedBall_subset_ball (by linarith))
  have hK₀_comp : IsCompact K₀ := (isCompact_closedBall u₀ r₁).prod (isCompact_closedBall v₀ r₁)
  have hK₀_conv : Convex ℝ K₀ := (convex_closedBall u₀ r₁).prod (convex_closedBall v₀ r₁)
  have hK₀_nhds : K₀ ∈ 𝓝 (Φ₀ a) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds u₀ hr₁)
      (Metric.closedBall_mem_nhds v₀ hr₁)
  obtain ⟨δ₀, hδ₀, hW_prop⟩ :=
    Metric.mem_nhds_iff.mp (hleft.and (hΦ₀c.continuousAt.preimage_mem_nhds hK₀_nhds))
  let W : Set (EuclideanSpace ℝ (Fin k)) := Metric.ball a δ₀
  let g : (Fin j → ℝ) × (Fin (k - j) → ℝ) → (Fin (n - j) → ℝ) := fun z ↦ prem (φ (Ψ z))
  let φ_tilde : (Fin j → ℝ) × (Fin (k - j) → ℝ) → (Fin j → ℝ) × (Fin (n - j) → ℝ) :=
    fun z ↦ eF (φ (Ψ z))
  have hφ_tilde_eq : ∀ z ∈ B, φ_tilde z = (z.1, g z) := fun z hz ↦
    Prod.ext (by simpa [φ_tilde, pq, Φ₀] using congrArg Prod.fst (hB_prop z hz).1) rfl
  have hg_contAt : ∀ z ∈ B, ContDiffAt ℝ 1 g z := fun z hz ↦
    prem.contDiff.contDiffAt.comp z (hφ.contDiffAt.comp z (hB_prop z hz).2.1)
  have hfg_cont : ContinuousOn (fderiv ℝ g) K₀ := fun z hz ↦
    ((hg_contAt z (hK₀_sub hz)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C_u, hCu_le⟩ := hK₀_comp.exists_bound_of_continuousOn hfg_cont
  let C_0 : ℝ := max C_u 0 + 1
  have hC0_ge1 : 1 ≤ C_0 := by dsimp [C_0]; linarith [le_max_right C_u 0]
  let L_v : (Fin (k - j) → ℝ) →L[ℝ] ((Fin j → ℝ) × (Fin (k - j) → ℝ)) :=
    (0 : (Fin (k - j) → ℝ) →L[ℝ] (Fin j → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin (k - j) → ℝ))
  let Dv : (Fin j → ℝ) × (Fin (k - j) → ℝ) → (Fin (k - j) → ℝ) →L[ℝ] (Fin (n - j) → ℝ) :=
    fun z ↦ (fderiv ℝ g z).comp L_v
  have hDv_uc : UniformContinuousOn Dv K₀ :=
    hK₀_comp.uniformContinuousOn_of_continuous (hfg_cont.clm_comp continuousOn_const)
  let S₀ : Set ((Fin j → ℝ) × (Fin (k - j) → ℝ)) := Φ₀ '' (R_j ∩ W)
  have hS₀_sub : S₀ ⊆ K₀ := by rintro z ⟨x, ⟨-, hxW⟩, rfl⟩; exact (hW_prop hxW).2
  have hDv_zero : ∀ z ∈ S₀, Dv z = 0 := by
    rintro _ ⟨x, ⟨hxR, hxW⟩, rfl⟩
    have hx_mem : Φ₀ x ∈ K₀ := (hW_prop hxW).2; have hΨx : Ψ (Φ₀ x) = x := (hW_prop hxW).1
    obtain ⟨_, hΨc_x, hleft_x⟩ := hB_prop _ (hK₀_sub hx_mem)
    have hΨ_diff : DifferentiableAt ℝ Ψ (Φ₀ x) := hΨc_x.differentiableAt one_ne_zero
    have hφ_diff : DifferentiableAt ℝ φ (Ψ (Φ₀ x)) := hφ.differentiable one_ne_zero _
    have hg_diff : DifferentiableAt ℝ g (Φ₀ x) :=
      prem.differentiableAt.comp _ (hφ_diff.comp _ hΨ_diff)
    have hcomp_eq : φ_tilde =ᶠ[𝓝 (Φ₀ x)] (fun y ↦ (y.1, g y)) :=
      Filter.eventually_of_mem (hB_open.mem_nhds (hK₀_sub hx_mem)) hφ_tilde_eq
    have hM_eq : fderiv ℝ φ_tilde (Φ₀ x) =
        (ContinuousLinearMap.fst ℝ (Fin j → ℝ) (Fin (k - j) → ℝ)).prod (fderiv ℝ g (Φ₀ x)) := by
      rw [hcomp_eq.fderiv_eq]; exact (hasFDerivAt_fst.prodMk hg_diff.hasFDerivAt).fderiv
    have hchain_id : (fderiv ℝ Ψ (Φ₀ x)).comp (fderiv ℝ Φ₀ x) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
      have hΦ₀_diff : DifferentiableAt ℝ Φ₀ x := hΦ₀_cd.differentiable one_ne_zero x
      rw [← (hΨ_diff.hasFDerivAt.comp x hΦ₀_diff.hasFDerivAt).fderiv,
        (show (Ψ ∘ Φ₀) =ᶠ[𝓝 x] id from hΨx ▸ hleft_x).fderiv_eq, fderiv_id]
    have hΨ_surj : Surjective (fderiv ℝ Ψ (Φ₀ x)) := fun ξ ↦
      ⟨fderiv ℝ Φ₀ x ξ, by simpa using congrArg (fun f ↦ f ξ) hchain_id⟩
    have hchain_f : fderiv ℝ φ_tilde (Φ₀ x) =
        (eF : _ →L[ℝ] _).comp ((fderiv ℝ φ (Ψ (Φ₀ x))).comp (fderiv ℝ Ψ (Φ₀ x))) :=
      (eF.hasFDerivAt.comp _ (hφ_diff.hasFDerivAt.comp _ hΨ_diff.hasFDerivAt)).fderiv
    have hM_rank : finrank ℝ (LinearMap.range (fderiv ℝ φ_tilde (Φ₀ x)).toLinearMap) = j := by
      have hrange : LinearMap.range (fderiv ℝ φ_tilde (Φ₀ x)).toLinearMap =
          Submodule.map eF.toLinearEquiv.toLinearMap
            (LinearMap.range (fderiv ℝ φ (Ψ (Φ₀ x))).toLinearMap) := by
        rw [hchain_f]; ext y
        simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, LinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_toLinearEquiv]
        exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨fderiv ℝ φ (Ψ (Φ₀ x)) (fderiv ℝ Ψ (Φ₀ x) ξ), ⟨_, rfl⟩, hξ⟩,
          fun ⟨_, ⟨ξ, rfl⟩, hξ⟩ ↦ let ⟨η, hη⟩ := hΨ_surj ξ; ⟨η, by rw [hη]; exact hξ⟩⟩
      rw [hrange, LinearEquiv.finrank_map_eq eF.toLinearEquiv, hΨx]; exact hxR
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simpa [Dv, L_v, hM_eq] using snd_apply_zero_eq_zero_of_finrank_range_eq
      (M := (fderiv ℝ φ_tilde (Φ₀ x)).toLinearMap) (fun y ↦ by rw [hM_eq]; rfl) hM_rank w
  have hΨ_on : ContDiffOn ℝ 1 Ψ K₀ := fun z hz ↦ (hB_prop z (hK₀_sub hz)).2.1.contDiffWithinAt
  obtain ⟨K_Ψ, hK_Ψ⟩ :=
    (hΨ_on.locallyLipschitzOn hK₀_conv).exists_lipschitzOnWith_of_compact hK₀_comp
  let eCod : ((Fin j → ℝ) × (Fin (n - j) → ℝ)) ≃ᵢ (Fin n → ℝ) :=
    (prodFinIsometryEquiv j (n - j)).trans
      (IsometryEquiv.piCongrLeft (Y := fun _ ↦ ℝ) (finCongr hjp))
  have hE_null : ∀ α : ℝ, 0 < α →
      μH[(m : ℝ)] {y' | ENNReal.ofReal α <
        μH[((k - m : ℕ) : ℝ)] (S₀ ∩ φ_tilde ⁻¹' {y'})} = 0 := by
    intro α hα
    let E_α := {y' : (Fin j → ℝ) × (Fin (n - j) → ℝ) |
      ENNReal.ofReal α < μH[((k - m : ℕ) : ℝ)] (S₀ ∩ φ_tilde ⁻¹' {y'})}
    let C_tot : ℝ := (4 * (3 : ℝ) ^ n * (2 : ℝ) ^ m / α) * C_0 ^ m * (2 * r₁) ^ k
    have hCtot_pos : 0 < C_tot := by positivity
    have hle_all : ∀ η₀ : ℝ, 0 < η₀ → μH[(m : ℝ)] E_α ≤ ENNReal.ofReal η₀ := by
      intro η₀ hη₀
      let ε : ℝ := min 1 (η₀ / (C_tot + 1))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hη₀ (by positivity))
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      obtain ⟨δ, hδ, hDv_δ⟩ := Metric.uniformContinuousOn_iff.mp hDv_uc ε hε_pos
      obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (div_pos hδ (by positivity : 0 < 2 * r₁))
      let M : ℕ := M₀ + 1
      have hstep_lt : 2 * r₁ / M < δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < M)).mpr (by
        have := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hM₀; push_cast [M]; linarith)
      let box (ab : (Fin j → Fin M) × (Fin (k - j) → Fin M)) :=
        subbox u₀ r₁ M ab.1 ×ˢ subbox v₀ r₁ M ab.2
      let I_surv := (Finset.univ : Finset ((Fin j → Fin M) × (Fin (k - j) → Fin M))).filter
        fun ab ↦ (S₀ ∩ box ab).Nonempty
      let N : ℕ := I_surv.card
      let idx_to_ab (i : Fin N) := (I_surv.equivFin.symm i).1
      let T_εL : ((Fin j → ℝ) × (Fin (k - j) → ℝ)) →L[ℝ] _ :=
        (ε • ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _)
      let T_ε_invL : ((Fin j → ℝ) × (Fin (k - j) → ℝ)) →L[ℝ] _ :=
        (ε⁻¹ • ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _)
      let A_arr (i : Fin N) := T_ε_invL '' (S₀ ∩ box (idx_to_ab i))
      let f_arr (_ : Fin N) (w : (Fin j → ℝ) × (Fin (k - j) → ℝ)) := eCod (φ_tilde (T_εL w))
      let K_ε : ℝ≥0 := ⟨C_0 * ε, by positivity⟩
      have hKε_pos : 0 < K_ε := NNReal.coe_pos.mp (show (0 : ℝ) < C_0 * ε by positivity)
      have hT_inv_cancel : ∀ z, T_εL (T_ε_invL z) = z := fun ⟨u, v⟩ ↦
        Prod.ext (by simp [T_εL, T_ε_invL, smul_smul, mul_inv_cancel₀ hε_pos.ne']) rfl
      have hf_lip : ∀ i : Fin N, LipschitzOnWith K_ε (f_arr i) (A_arr i) := by
        intro i; let ab := idx_to_ab i
        obtain ⟨z₀, hz₀S, hz₀Q⟩ := (Finset.mem_filter.mp (I_surv.equivFin.symm i).2).2
        have hbox_sub : box ab ⊆ K₀ := prod_mono
          (subbox_subset_closedBall u₀ hr₁.le (Nat.succ_pos M₀) _)
          (subbox_subset_closedBall v₀ hr₁.le (Nat.succ_pos M₀) _)
        have hQ_conv : Convex ℝ (T_ε_invL '' box ab) :=
          ((convex_Icc _ _).prod (convex_Icc _ _)).linear_image T_ε_invL.toLinearMap
        have hlip_Q : LipschitzOnWith K_ε (fun w ↦ φ_tilde (T_εL w)) (T_ε_invL '' box ab) := by
          refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun w hw ↦ ?_)
            (fun w hw ↦ ?_) hQ_conv
          · rcases hw with ⟨z, hzQ, rfl⟩
            exact (eF.toContinuousLinearMap.differentiableAt.comp _
              ((hφ.differentiable one_ne_zero _).comp _ ((hB_prop _ (by
                rw [hT_inv_cancel]; exact hK₀_sub (hbox_sub hzQ))).2.1.differentiableAt
                one_ne_zero))).comp _ T_εL.differentiableAt
          · rcases hw with ⟨z, hzQ, rfl⟩
            have hzK : z ∈ K₀ := hbox_sub hzQ; have hzB : z ∈ B := hK₀_sub hzK
            have hg_diff : DifferentiableAt ℝ g z := prem.differentiableAt.comp _
              ((hφ.differentiable one_ne_zero _).comp _
                ((hB_prop z hzB).2.1.differentiableAt one_ne_zero))
            have hfd_eq : HasFDerivAt (fun w ↦ φ_tilde (T_εL w))
                (((ContinuousLinearMap.fst ℝ _ _).prod (fderiv ℝ g z)).comp T_εL)
                (T_ε_invL z) := by
              have h1 := (hasFDerivAt_fst.prodMk hg_diff.hasFDerivAt).congr_of_eventuallyEq
                (Filter.eventually_of_mem (hB_open.mem_nhds hzB) hφ_tilde_eq)
              exact HasFDerivAt.comp (T_ε_invL z) (by rwa [hT_inv_cancel]) T_εL.hasFDerivAt
            rw [← NNReal.coe_le_coe, coe_nnNorm, hfd_eq.fderiv]
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨du, dv⟩ ↦ ?_
            have hdist : dist z z₀ < δ := by
              rw [Prod.dist_eq, max_lt_iff]
              exact ⟨(dist_le_of_mem_subbox u₀ hr₁.le (Nat.succ_pos M₀) ab.1 hzQ.1 hz₀Q.1
                  ).trans_lt hstep_lt,
                (dist_le_of_mem_subbox v₀ hr₁.le (Nat.succ_pos M₀) ab.2 hzQ.2 hz₀Q.2
                  ).trans_lt hstep_lt⟩
            have hDv_norm : ‖Dv z‖ < ε := by
              simpa [hDv_zero z₀ hz₀S, dist_zero_right] using
                hDv_δ z hzK z₀ (hS₀_sub hz₀S) hdist
            have hn1 : ‖(ε • du, (0 : Fin (k - j) → ℝ))‖ ≤ ε * ‖(du, dv)‖ := by
              rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
                Real.norm_of_nonneg hε_pos.le]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε_pos.le
            have hg_bound : ‖fderiv ℝ g z (ε • du, dv)‖ ≤ C_0 * ε * ‖(du, dv)‖ := by
              rw [show (ε • du, dv) = (ε • du, (0 : Fin (k - j) → ℝ)) + L_v dv by
                ext <;> simp [L_v], map_add]
              calc ‖fderiv ℝ g z (ε • du, 0) + fderiv ℝ g z (L_v dv)‖
                  ≤ ‖fderiv ℝ g z (ε • du, 0)‖ + ‖Dv z dv‖ := norm_add_le _ _
                _ ≤ max C_u 0 * (ε * ‖(du, dv)‖) + ε * ‖(du, dv)‖ := add_le_add
                      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hCu_le z hzK).trans
                        (le_max_left _ _)) hn1 (norm_nonneg _) (le_max_right _ _)))
                      ((ContinuousLinearMap.le_opNorm (Dv z) dv).trans
                        (mul_le_mul hDv_norm.le (le_max_right _ _) (norm_nonneg _) hε_pos.le))
                _ = C_0 * ε * ‖(du, dv)‖ := by dsimp [C_0]; ring
            change ‖(ε • du, fderiv ℝ g z (ε • du, dv))‖ ≤ (C_0 * ε) * ‖(du, dv)‖
            rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg hε_pos.le]
            refine max_le ((mul_le_mul_of_nonneg_left
              ((le_max_left ‖du‖ ‖dv‖).trans_eq (Prod.norm_def (du, dv)).symm) hε_pos.le).trans
              (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hε_pos.le hC0_ge1)
                (norm_nonneg _))) hg_bound
        have h1 := eCod.isometry.lipschitzWith.comp_lipschitzOnWith
          (hlip_Q.mono (image_mono (inter_subset_right (s := S₀))))
        rwa [one_mul] at h1
      have hfib_eq : ∀ (i : Fin N) (y' : (Fin j → ℝ) × (Fin (n - j) → ℝ)),
          μH[((k - m : ℕ) : ℝ)] (A_arr i ∩ f_arr i ⁻¹' {eCod y'}) =
            μH[((k - m : ℕ) : ℝ)] (S₀ ∩ box (idx_to_ab i) ∩ φ_tilde ⁻¹' {y'}) := by
        intro i y'
        have hz1 : ∀ z ∈ box (idx_to_ab i), φ_tilde z = y' → z.1 = y'.1 := fun z hz hφz ↦
          (congrArg Prod.fst (hφ_tilde_eq z (hK₀_sub (prod_mono
            (subbox_subset_closedBall u₀ hr₁.le (Nat.succ_pos M₀) _)
            (subbox_subset_closedBall v₀ hr₁.le (Nat.succ_pos M₀) _) hz))).symm).trans
            (congrArg Prod.fst hφz)
        let τ : (Fin j → ℝ) × (Fin (k - j) → ℝ) := ((ε⁻¹ - 1) • y'.1, 0)
        have hset : A_arr i ∩ f_arr i ⁻¹' {eCod y'} =
            (· + τ) '' (S₀ ∩ box (idx_to_ab i) ∩ φ_tilde ⁻¹' {y'}) := by
          ext w
          simp only [A_arr, f_arr, mem_inter_iff, mem_image, mem_preimage, mem_singleton_iff]
          refine ⟨fun ⟨⟨z, hz, hzw⟩, hfw⟩ ↦ ?_, fun ⟨z, ⟨hz, hφz⟩, hzw⟩ ↦ ?_⟩
          · subst hzw
            have hφz : φ_tilde z = y' := eCod.injective (by simpa [hT_inv_cancel] using hfw)
            exact ⟨z, ⟨hz, hφz⟩, by ext r <;> simp [T_ε_invL, τ, hz1 z hz.2 hφz, sub_smul]⟩
          · subst hzw
            have hτ : z + τ = T_ε_invL z := by
              ext r <;> simp [T_ε_invL, τ, hz1 z hz.2 hφz, sub_smul]
            exact ⟨⟨z, hz, hτ.symm⟩, by simp [hτ, hT_inv_cancel, hφz]⟩
        rw [hset]
        exact (isometry_add_right τ).hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _)) _
      have hE_sub : eCod '' E_α ⊆
          {y : Fin n → ℝ | ENNReal.ofReal α < ∑ i : Fin N,
            μH[((k - m : ℕ) : ℝ)] (A_arr i ∩ f_arr i ⁻¹' {y})} := by
        rintro _ ⟨y', hy', rfl⟩
        have hsub_fib : S₀ ∩ φ_tilde ⁻¹' {y'} ⊆
            ⋃ i : Fin N, S₀ ∩ box (idx_to_ab i) ∩ φ_tilde ⁻¹' {y'} := by
          intro z ⟨hzS, hφz⟩; have hzK := hS₀_sub hzS
          obtain ⟨α_u, hzu⟩ := mem_iUnion.mp
            (closedBall_subset_iUnion_subbox u₀ hr₁ (Nat.succ_pos M₀) hzK.1)
          obtain ⟨α_v, hzv⟩ := mem_iUnion.mp
            (closedBall_subset_iUnion_subbox v₀ hr₁ (Nat.succ_pos M₀) hzK.2)
          have hab : (α_u, α_v) ∈ I_surv :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hzS, hzu, hzv⟩⟩
          exact mem_iUnion.mpr ⟨I_surv.equivFin ⟨(α_u, α_v), hab⟩,
            ⟨hzS, by simpa [box, idx_to_ab] using And.intro hzu hzv⟩, hφz⟩
        dsimp only [E_α, mem_ofPred_eq] at hy'; refine hy'.trans_le ?_
        simp_rw [hfib_eq]; exact (measure_mono hsub_fib).trans (measure_iUnion_fintype_le _ _)
      have hbox_meas : ∀ i : Fin N, μH[((m : ℝ) + ((k - m : ℕ) : ℝ))] (A_arr i) ≤
          ENNReal.ofReal ((ε⁻¹) ^ j * (2 * r₁ / M) ^ k) := fun i ↦ by
        rw [show (m : ℝ) + ((k - m : ℕ) : ℝ) = (k : ℝ) by
          rw [← Nat.cast_add, Nat.add_sub_of_le hmk.le]]
        let ab := idx_to_ab i; let step := 2 * r₁ / M; have hstep_pos : 0 < step := by positivity
        let a_u : Fin j → ℝ := fun r ↦ ε⁻¹ * (u₀ r - r₁ + (ab.1 r : ℝ) * step)
        let b_u : Fin j → ℝ := fun r ↦ ε⁻¹ * (u₀ r - r₁ + ((ab.1 r : ℝ) + 1) * step)
        let a_v : Fin (k - j) → ℝ := fun r ↦ v₀ r - r₁ + (ab.2 r : ℝ) * step
        let b_v : Fin (k - j) → ℝ := fun r ↦ v₀ r - r₁ + ((ab.2 r : ℝ) + 1) * step
        have himg_eq : T_ε_invL '' box ab = Set.Icc a_u b_u ×ˢ Set.Icc a_v b_v := by
          ext ⟨u, v⟩; simp only [box, subbox, mem_image, mem_prod, mem_Icc, Prod.exists]
          refine ⟨fun ⟨z₁, z₂, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hz⟩ ↦ ?_,
            fun ⟨⟨hua, hub⟩, ⟨hva, hvb⟩⟩ ↦ ⟨ε • u, v, ⟨⟨fun r ↦ ?_, fun r ↦ ?_⟩, hva, hvb⟩,
              by ext r <;> simp [T_ε_invL, smul_smul, inv_mul_cancel₀ hε_pos.ne']⟩⟩
          · have hu_eq : ε⁻¹ • z₁ = u := congrArg Prod.fst hz
            have hv_eq : z₂ = v := congrArg Prod.snd hz
            rw [← hu_eq, ← hv_eq]
            exact ⟨⟨fun r ↦ mul_le_mul_of_nonneg_left (h1a r) (by positivity),
              fun r ↦ mul_le_mul_of_nonneg_left (h1b r) (by positivity)⟩, h2a, h2b⟩
          · simpa [a_u, mul_left_comm, mul_assoc, hε_pos.ne'] using
              mul_le_mul_of_nonneg_left (hua r) hε_pos.le
          · simpa [b_u, mul_left_comm, mul_assoc, hε_pos.ne'] using
              mul_le_mul_of_nonneg_left (hub r) hε_pos.le
        refine (measure_mono (image_mono inter_subset_right)).trans ?_
        rw [himg_eq, hausdorffMeasure_Icc_prod_eq hjk]
        have hpu : ∀ r : Fin j, b_u r - a_u r = ε⁻¹ * step := fun _ ↦ by dsimp [a_u, b_u]; ring
        have hpv : ∀ r : Fin (k - j), b_v r - a_v r = step := fun _ ↦ by dsimp [a_v, b_v]; ring
        simp_rw [hpu, hpv, Finset.prod_const, Finset.card_fin]
        rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ ε⁻¹ * step), mul_pow,
          ← ENNReal.ofReal_pow hstep_pos.le, ← ENNReal.ofReal_mul (by positivity),
          mul_assoc, ← pow_add, hjk]
      have hN_le : (N : ℝ) ≤ (M : ℝ) ^ k := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by
          simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ← pow_add, hjk])
      have hEil := eilenberg_finite_dyadic hKε_pos hf_lip (by exact_mod_cast hm : (0 : ℝ) < m)
        (by exact_mod_cast Nat.sub_pos_of_lt hmk : (0 : ℝ) < ((k - m : ℕ) : ℝ)) hα
      have hK_pow : (K_ε : ℝ≥0∞) ^ (m : ℝ) = ENNReal.ofReal ((C_0 * ε) ^ m) := by
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (Nat.cast_nonneg m), Real.rpow_natCast]; rfl
      have hε_pow : ε ^ m * (ε⁻¹) ^ j = ε ^ (m - j) := by
        conv_lhs => rw [← Nat.sub_add_cancel hjm.le]
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hε_pos.ne', one_pow, mul_one]
      have hε_mj : ε ^ (m - j) ≤ ε := by
        simpa using pow_le_pow_of_le_one hε_pos.le hε_le1 (Nat.sub_pos_of_lt hjm)
      have hM_pow : (M : ℝ) ^ k * (2 * r₁ / M) ^ k = (2 * r₁) ^ k := by
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M₀)
        rw [← mul_pow]; congr 1; field_simp
      calc μH[(m : ℝ)] E_α = μH[(m : ℝ)] (eCod '' E_α) := (eCod.hausdorffMeasure_image _ _).symm
        _ ≤ _ := (measure_mono hE_sub).trans hEil
        _ ≤ ENNReal.ofReal (4 * (3 : ℝ) ^ n * (2 : ℝ) ^ (m : ℝ) / α) *
              ∑ _ : Fin N, (K_ε : ℝ≥0∞) ^ (m : ℝ) *
                ENNReal.ofReal ((ε⁻¹) ^ j * (2 * r₁ / M) ^ k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hbox_meas i) zero_le) zero_le
        _ ≤ ENNReal.ofReal (C_tot * ε) := by
            rw [Real.rpow_natCast, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hK_pow,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hN_le (by positivity)) (by positivity)).trans_eq (by
                dsimp [C_tot]; rw [← hε_pow, ← hM_pow, mul_pow]; ring)
              |>.trans (mul_le_mul_of_nonneg_left hε_mj hCtot_pos.le))
        _ ≤ ENNReal.ofReal η₀ := ENNReal.ofReal_le_ofReal <|
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hCtot_pos.le).trans
              ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))
    by_contra hne
    have hpos : 0 < (μH[(m : ℝ)] E_α).toReal :=
      ENNReal.toReal_pos hne ((hle_all 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top).ne
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
      (hle_all ((μH[(m : ℝ)] E_α).toReal / 2) (by positivity))
    rw [ENNReal.toReal_ofReal (by positivity)] at h1; linarith
  let N₀ : Set ((Fin j → ℝ) × (Fin (n - j) → ℝ)) :=
    {y' | μH[((k - m : ℕ) : ℝ)] (S₀ ∩ φ_tilde ⁻¹' {y'}) ≠ 0}
  have hN₀_null : μH[(m : ℝ)] N₀ = 0 := by
    have hcov : N₀ ⊆ ⋃ q : ℕ, {y' | ENNReal.ofReal (1 / (q + 1 : ℝ)) <
        μH[((k - m : ℕ) : ℝ)] (S₀ ∩ φ_tilde ⁻¹' {y'})} := fun y' hy' ↦ by
      obtain ⟨q, hq⟩ := ENNReal.exists_inv_nat_lt hy'; rcases q with _ | q; · simp at hq
      refine mem_iUnion.mpr ⟨q, ?_⟩
      rw [mem_ofPred_eq, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        show ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]; exact hq
    exact measure_mono_null hcov
      (measure_iUnion_null fun q ↦ hE_null (1 / (q + 1 : ℝ)) (by positivity))
  have hN_null : μHE[m] (eF.symm '' N₀) = 0 := by
    rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
    have hLip : LipschitzWith ‖eF.symm.toContinuousLinearMap‖₊ eF.symm := fun x y ↦ by
      simpa [edist_dist] using eF.symm.toContinuousLinearMap.lipschitzWith x y
    exact le_antisymm ((hLip.hausdorffMeasure_image_le (Nat.cast_nonneg m) N₀).trans_eq
      (by rw [hN₀_null, mul_zero])) zero_le
  refine ⟨W, Metric.isOpen_ball, Metric.mem_ball_self hδ₀,
    measure_mono_null (fun y hy ↦ ?_) hN_null⟩
  by_contra hnot; apply hy
  have hfib_zero : μH[((k - m : ℕ) : ℝ)] (S₀ ∩ φ_tilde ⁻¹' {eF y}) = 0 :=
    not_not.mp fun hmem ↦ hnot ⟨eF y, hmem, eF.symm_apply_apply y⟩
  have himg_eq : (R_j ∩ W) ∩ φ ⁻¹' {y} ⊆ Ψ '' (S₀ ∩ φ_tilde ⁻¹' {eF y}) := by
    intro x ⟨⟨hxR, hxW⟩, hφx⟩; refine ⟨Φ₀ x, ⟨⟨x, ⟨hxR, hxW⟩, rfl⟩, ?_⟩, (hW_prop hxW).1⟩
    change eF (φ (Ψ (Φ₀ x))) = eF y; rw [(hW_prop hxW).1, hφx]
  dsimp only [mem_ofPred_eq]; rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
  have hle := (hK_Ψ.mono (show S₀ ∩ φ_tilde ⁻¹' {eF y} ⊆ K₀ from
    inter_subset_left.trans hS₀_sub)).hausdorffMeasure_image_le (Nat.cast_nonneg (k - m))
  rw [hfib_zero, mul_zero] at hle; exact measure_mono_null himg_eq (le_antisymm hle zero_le)

end RankDeficientLocal

/-- For a `C^1` map `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` with `1 ≤ m < k`,
`m ≤ n`, and `j < m`, the rank-`j` locus of `fderiv ℝ φ` has `μHE[k - m]`-null intersections with
`μHE[m]`-almost every fiber `φ ⁻¹' {y}`. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_finrank_lt {k n m j : ℕ}
    (hm : 1 ≤ m) (hmk : m < k) (hmn : m ≤ n) (hjm : j < m)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ) :
    ∀ᵐ y ∂μHE[m],
      μHE[k - m] ({x | Module.finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = j} ∩
        φ ⁻¹' {y}) = 0 := by
  classical
  let R_j : Set (EuclideanSpace ℝ (Fin k)) :=
    {x | Module.finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = j}
  choose W hW_open hW_mem hW_null using
    fun a (ha : a ∈ R_j) ↦ exists_local_rank_lt_null hm hmk hmn hjm hφ a ha
  let U_cov : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin k)) :=
    fun a ↦ if ha : a ∈ R_j then W a ha else univ
  have hU_nhds : ∀ a ∈ R_j, U_cov a ∈ 𝓝 a := fun a ha ↦ by
    simp only [U_cov, ha, ↓reduceDIte]; exact (hW_open a ha).mem_nhds (hW_mem a ha)
  obtain ⟨t, ht_count, ht_sub, hR_cov⟩ :=
    (HereditarilyLindelofSpace.isLindelof R_j).elim_nhds_subcover U_cov hU_nhds
  have hae : ∀ᵐ y ∂μHE[m], ∀ a ∈ t, μHE[k - m] ((R_j ∩ U_cov a) ∩ φ ⁻¹' {y}) = 0 :=
    (ae_ball_iff ht_count).mpr fun a ha ↦ by
      simp only [U_cov, ht_sub a ha, ↓reduceDIte]; exact hW_null a (ht_sub a ha)
  refine hae.mono fun y hy ↦ measure_mono_null (fun x ⟨hxR, hφx⟩ ↦ ?_)
    ((measure_biUnion_null_iff ht_count).mpr hy)
  rcases mem_iUnion₂.mp (hR_cov hxR) with ⟨a, ha, hxa⟩
  exact mem_iUnion₂.mpr ⟨a, ha, ⟨hxR, hxa⟩, hφx⟩

end Papers.arxiv_2110_01441
