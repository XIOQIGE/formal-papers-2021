module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.LowerBoundOPTDecomp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karp Grid Partitioning, Concentration, and Splitting-Pair Bounds (Section 5.2)

This module defines the vanishing-parameter Karp grid (`karpDelta`, `karpR`, `karpD`, `karpRect`)
and Karp partitioning TSP tour `karpTour`, proves simultaneous count concentration
`karp_grid_counts_aas`, and establishes the deterministic tour-cost and splitting-pair bounds
`karpTour_cost_and_split_bounds` used in `LowerBoundITP.lean`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section LowerBoundITPKarp

/-! ### 1. Vanishing-parameter Karp grid and asymptotics -/

/-- Vanishing grid excess parameter `δ(n) = 1 / √(optQ n) = Θ(n^(-1/8))`. -/
noncomputable def karpDelta (n : ℕ) : ℝ := 1 / Real.sqrt (optQ n : ℝ)

/-- Grid side count `r(n) = max 1 ⌊√(√n / (1 + δ(n)))⌋`. -/
noncomputable def karpR (n : ℕ) : ℕ :=
  max 1 (Nat.floor (Real.sqrt (Real.sqrt (n : ℝ) / (1 + karpDelta n))))

/-- Grid cell side length `D(n) = 1 / r(n)`. -/
noncomputable def karpD (n : ℕ) : ℝ := 1 / (karpR n : ℝ)

/-- Grid square `(i, j)` of side `karpD n` partitioning `[0, 1)²`. -/
noncomputable def karpRect (n : ℕ) (i j : Fin (karpR n)) : Rect where
  x0 := (i.val : ℝ) * karpD n
  w := karpD n
  y0 := (j.val : ℝ) * karpD n
  h := karpD n
  hw := div_nonneg zero_le_one (Nat.cast_nonneg _)
  hh := div_nonneg zero_le_one (Nat.cast_nonneg _)


theorem karpDelta_eq (n : ℕ) : karpDelta n = 1 / Real.sqrt (optQ n : ℝ) := by rw [karpDelta]

theorem karpD_eq (n : ℕ) : karpD n = 1 / (karpR n : ℝ) := by rw [karpD]

@[simp]
theorem karpRect_x0 (n : ℕ) (i j : Fin (karpR n)) :
    (karpRect n i j).x0 = (i.val : ℝ) * karpD n := by unfold karpRect; rfl

@[simp]
theorem karpRect_w (n : ℕ) (i j : Fin (karpR n)) :
    (karpRect n i j).w = karpD n := by unfold karpRect; rfl

@[simp]
theorem karpRect_y0 (n : ℕ) (i j : Fin (karpR n)) :
    (karpRect n i j).y0 = (j.val : ℝ) * karpD n := by unfold karpRect; rfl

@[simp]
theorem karpRect_h (n : ℕ) (i j : Fin (karpR n)) :
    (karpRect n i j).h = karpD n := by unfold karpRect; rfl

theorem karpDelta_pos (n : ℕ) : 0 < karpDelta n := by
  unfold karpDelta
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (optQ_pos n)))

theorem karpDelta_le_one (n : ℕ) : karpDelta n ≤ 1 := by
  unfold karpDelta
  have h1 : (1 : ℝ) ≤ Real.sqrt (optQ n : ℝ) := by
    have : (1 : ℝ) ≤ (optQ n : ℝ) := by exact_mod_cast optQ_pos n
    simpa using Real.sqrt_le_sqrt this
  exact div_le_one_of_le₀ h1 (by positivity)

theorem karpR_pos (n : ℕ) : 1 ≤ karpR n := le_max_left _ _

theorem karpD_pos (n : ℕ) : 0 < karpD n := by
  unfold karpD; exact div_pos zero_lt_one (Nat.cast_pos.mpr (karpR_pos n))

theorem tendsto_karpDelta_zero : Tendsto karpDelta atTop (𝓝 0) := by
  unfold karpDelta
  simpa [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp optQ_tendsto_atTop)

theorem eventually_karpR_sq_bounds :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt (n : ℝ) / (1 + 2 * karpDelta n) ≤ (karpR n : ℝ) ^ 2 ∧
      (karpR n : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) / (1 + karpDelta n) := by
  filter_upwards [eventually_ge_atTop 16,
    optQ_tendsto_atTop.eventually_ge_atTop 144] with n hn16 hq144
  have hqb := optQ_bounds hn16
  have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have hδ0 : 0 < karpDelta n := karpDelta_pos n
  have hδ1 : karpDelta n ≤ 1 := karpDelta_le_one n
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  set u : ℝ := Real.sqrt (Real.sqrt (n : ℝ) / (1 + karpDelta n))
  have hu_sq : u ^ 2 = Real.sqrt (n : ℝ) / (1 + karpDelta n) :=
    Real.sq_sqrt (div_nonneg hsq_pos.le (by linarith))
  have hu_ge : Real.sqrt (optQ n : ℝ) ≤ u := by
    have h1 : (optQ n : ℝ) ≤ Real.sqrt (n : ℝ) / (1 + karpDelta n) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [hqb.2.2.1]
    exact Real.sqrt_le_sqrt h1
  have hsq_q_ge : (12 : ℝ) ≤ Real.sqrt (optQ n : ℝ) := by
    have h := Real.sqrt_le_sqrt hq144
    have h12 : Real.sqrt (144 : ℝ) = 12 := by
      rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hu2 : 2 ≤ u := by linarith
  have hfl_ge1 : 1 ≤ Nat.floor u := Nat.le_floor (by norm_cast; linarith)
  have hr_eq : (karpR n : ℝ) = (Nat.floor u : ℝ) := by
    unfold karpR; rw [max_eq_right hfl_ge1]
  have hr_le : (karpR n : ℝ) ≤ u := by rw [hr_eq]; exact Nat.floor_le (by linarith)
  have hr_gt : u - 1 < (karpR n : ℝ) := by rw [hr_eq]; linarith [Nat.lt_floor_add_one u]
  have hhi : (karpR n : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) / (1 + karpDelta n) := by
    rw [← hu_sq]
    exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (karpR n)]) hr_le
  have hlo : Real.sqrt (n : ℝ) / (1 + 2 * karpDelta n) ≤ (karpR n : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have huδ : 2 * (1 + 2 * karpDelta n) ≤ u * karpDelta n := by
      have h1 : (optQ n : ℝ) ^ 2 / 2 ≤ u ^ 2 := by
        rw [hu_sq, le_div_iff₀ (by linarith)]
        have : (optQ n : ℝ) ^ 2 / 2 * (1 + karpDelta n) ≤ (optQ n : ℝ) ^ 2 := by nlinarith
        linarith [hqb.2.2.1]
      have h2 : (optQ n : ℝ) / 2 ≤ u := by
        have hsq : ((optQ n : ℝ) / 2) ^ 2 ≤ u ^ 2 := by nlinarith
        nlinarith [sq_nonneg (u - (optQ n : ℝ) / 2)]
      have h3 : 6 ≤ ((optQ n : ℝ) / 2) * karpDelta n := by
        unfold karpDelta
        have hrew : ((optQ n : ℝ) / 2) * (1 / Real.sqrt (optQ n : ℝ)) =
            Real.sqrt (optQ n : ℝ) / 2 := by
          have hsqq := Real.mul_self_sqrt hq_pos.le
          have hsqq_ne : Real.sqrt (optQ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
          field_simp [hsqq_ne]; linarith
        rw [hrew]; linarith
      have h4 : ((optQ n : ℝ) / 2) * karpDelta n ≤ u * karpDelta n :=
        mul_le_mul_of_nonneg_right h2 hδ0.le
      linarith
    have hsq_lb : (u - 1) ^ 2 ≤ (karpR n : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (karpR n)]) (le_of_lt hr_gt)
    have hmul1 : (u ^ 2 - 2 * u) * (1 + 2 * karpDelta n) ≤
      (karpR n : ℝ) ^ 2 * (1 + 2 * karpDelta n) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have hmul2 : u ^ 2 * (1 + karpDelta n) = Real.sqrt (n : ℝ) := by
      rw [hu_sq, div_mul_cancel₀ _ (by linarith)]
    have hmul3 : 2 * u * (1 + 2 * karpDelta n) ≤ u ^ 2 * karpDelta n := by
      have := mul_le_mul_of_nonneg_left huδ (by linarith : 0 ≤ u)
      linarith
    nlinarith
  exact ⟨hlo, hhi⟩

theorem tendsto_karpR_div_sqrt_zero :
    Tendsto (fun n ↦ (karpR n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n ↦ (optQ n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp optQ_tendsto_atTop
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [eventually_ge_atTop 16, eventually_karpR_sq_bounds] with n hn16 hrb
  have hqb := optQ_bounds hn16
  have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : (karpR n : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) :=
    hrb.2.trans (div_le_self hsq_pos.le (by linarith [karpDelta_pos n]))
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hsq_pos, inv_mul_eq_div, le_div_iff₀ hq_pos]
  have hr_le : (karpR n : ℝ) * (optQ n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsq : ((karpR n : ℝ) * (optQ n : ℝ)) ^ 2 ≤ Real.sqrt (n : ℝ) ^ 2 := by
      rw [mul_pow, sq (Real.sqrt (n : ℝ))]
      exact mul_le_mul hr_sq hqb.2.2.1 (sq_nonneg _) hsq_pos.le
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (karpR n)) hq_pos.le]
  exact hr_le

theorem karpRect_halfOpen_subset_unitSquare (n : ℕ) (i j : Fin (karpR n)) :
    (karpRect n i j).halfOpen ⊆ unitSquare := by
  intro p hp
  simp only [Rect.mem_halfOpen_iff, karpRect_x0, karpRect_w, karpRect_y0, karpRect_h,
    karpD_eq] at hp
  rw [mem_unitSquare_iff]
  have h1 := (halfOpen_subdiv_mem_iff (a := 0) (L := 1) zero_lt_one (karpR_pos n) (t := p 0)).mpr
    ⟨i, by simpa only [zero_add, add_mul, one_mul] using hp.1⟩
  have h2 := (halfOpen_subdiv_mem_iff (a := 0) (L := 1) zero_lt_one (karpR_pos n) (t := p 1)).mpr
    ⟨j, by simpa only [zero_add, add_mul, one_mul] using hp.2⟩
  exact ⟨⟨h1.1, le_of_lt (by linarith [h1.2])⟩, ⟨h2.1, le_of_lt (by linarith [h2.2])⟩⟩

theorem karpRect_halfOpen_disjoint (n : ℕ)
    {a b : Fin (karpR n) × Fin (karpR n)} (hne : a ≠ b) :
    Disjoint (karpRect n a.1 a.2).halfOpen (karpRect n b.1 b.2).halfOpen := by
  rw [Set.disjoint_left]; intro p h1 h2
  simp only [Rect.mem_halfOpen_iff, karpRect_x0, karpRect_w, karpRect_y0, karpRect_h] at h1 h2
  have hrew : (1 : ℝ) / (karpR n : ℝ) = karpD n := by rw [karpD_eq]
  by_cases hi : a.1 = b.1
  · have hj : a.2 ≠ b.2 := fun h ↦ hne (Prod.ext hi h)
    have hd := halfOpen_subdiv_disjoint (a := 0) (L := 1) zero_lt_one (karpR_pos n) hj
    rw [hrew] at hd
    exact Set.disjoint_left.mp hd
      (show p 1 ∈ _ from ⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩)
      ⟨by linarith [h2.2.1], by linarith [h2.2.2]⟩
  · have hd := halfOpen_subdiv_disjoint (a := 0) (L := 1) zero_lt_one (karpR_pos n) hi
    rw [hrew] at hd
    exact Set.disjoint_left.mp hd
      (show p 0 ∈ _ from ⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩)
      ⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩

theorem mem_openUnitSquare_iff_exists_karpRect (n : ℕ) {p : Plane} :
    p ∈ openUnitSquare ↔ ∃ k : Fin (karpR n * karpR n),
      p ∈ (karpRect n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen := by
  rw [mem_openUnitSquare_iff]
  have hrew : (1 : ℝ) / (karpR n : ℝ) = karpD n := by rw [karpD_eq]
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := (halfOpen_subdiv_mem_iff (a := 0) (L := 1) zero_lt_one (karpR_pos n)).mp
      (by simpa using hx)
    obtain ⟨j, hj⟩ := (halfOpen_subdiv_mem_iff (a := 0) (L := 1) zero_lt_one (karpR_pos n)).mp
      (by simpa using hy)
    rw [hrew] at hi hj
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [Equiv.symm_apply_apply, Rect.mem_halfOpen_iff, karpRect_x0, karpRect_w,
      karpRect_y0, karpRect_h]
    exact ⟨⟨by linarith [hi.1], by linarith [hi.2]⟩, ⟨by linarith [hj.1], by linarith [hj.2]⟩⟩
  · rintro ⟨k, hk⟩
    simp only [Rect.mem_halfOpen_iff, karpRect_x0, karpRect_w, karpRect_y0, karpRect_h] at hk
    have h1 := (halfOpen_subdiv_mem_iff (a := 0) (L := 1) zero_lt_one (karpR_pos n) (t := p 0)).mpr
      ⟨(finProdFinEquiv.symm k).1, by rw [hrew]; exact ⟨by linarith [hk.1.1], by linarith [hk.1.2]⟩⟩
    have h2 := (halfOpen_subdiv_mem_iff (a := 0) (L := 1) zero_lt_one (karpR_pos n) (t := p 1)).mpr
      ⟨(finProdFinEquiv.symm k).2, by rw [hrew]; exact ⟨by linarith [hk.2.1], by linarith [hk.2.2]⟩⟩
    exact ⟨by simpa using h1, by simpa using h2⟩

/-! ### 2. Vanishing-`δ(n)` Chernoff concentration across Karp's grid -/

theorem karp_grid_counts_aas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) :
    let E (n : ℕ) : Set Ω := { ω |
      ∀ k : Fin (karpR n * karpR n),
        Real.sqrt (n : ℝ) <
          ((@Finset.filter Plane
            (· ∈ (karpRect n (finProdFinEquiv.symm k).1
              (finProdFinEquiv.symm k).2).halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) ∧
        ((@Finset.filter Plane
            (· ∈ (karpRect n (finProdFinEquiv.symm k).1
              (finProdFinEquiv.symm k).2).halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) <
          (1 + 3 * karpDelta n) * Real.sqrt (n : ℝ) }
    EventAAS P E ∧ (∀ n, NullMeasurableSet (E n) P) := by
  classical
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  let R (n : ℕ) (k : Fin (karpR n * karpR n)) : Rect :=
    karpRect n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let goodFin (n : ℕ) : Set (Fin n → Plane) := { x |
    ∀ k : Fin (karpR n * karpR n),
      Real.sqrt (n : ℝ) <
        ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n k).halfOpen)).card : ℝ) ∧
      ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n k).halfOpen)).card : ℝ) <
        (1 + 3 * karpDelta n) * Real.sqrt (n : ℝ) }
  have hgoodFin_meas : ∀ n, MeasurableSet (goodFin n) := by
    intro n
    have heq : goodFin n = ⋂ k : Fin (karpR n * karpR n),
        ({ x : Fin n → Plane |
          Real.sqrt (n : ℝ) <
            ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n k).halfOpen)).card : ℝ) } ∩
         { x : Fin n → Plane |
          ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n k).halfOpen)).card : ℝ) <
            (1 + 3 * karpDelta n) * Real.sqrt (n : ℝ) }) := by ext x; simp [goodFin]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ ?_
    have hcnt : Measurable (fun x : Fin n → Plane ↦
        ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n k).halfOpen)).card : ℝ)) := by
      have hf : (fun x : Fin n → Plane ↦
          ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n k).halfOpen)).card : ℝ)) =
          fun x ↦ ∑ i : Fin n, (R n k).halfOpen.indicator (fun _ ↦ (1 : ℝ)) (x i) := by
        funext x; rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : x i ∈ (R n k).halfOpen <;> simp [Set.indicator, hi]
      rw [hf]
      exact Finset.measurable_sum _ fun i _ ↦
        (measurable_const.indicator (R n k).measurableSet_halfOpen).comp (measurable_pi_apply i)
    exact (measurableSet_lt measurable_const hcnt).inter (measurableSet_lt hcnt measurable_const)
  let E (n : ℕ) : Set Ω := { ω |
    ∀ k : Fin (karpR n * karpR n),
      Real.sqrt (n : ℝ) <
        (((sampleFinset X n ω).filter (· ∈ (R n k).halfOpen)).card : ℝ) ∧
      (((sampleFinset X n ω).filter (· ∈ (R n k).halfOpen)).card : ℝ) <
        (1 + 3 * karpDelta n) * Real.sqrt (n : ℝ) }
  have hae_eq : ∀ n, ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' goodFin n) =ᵐ[P] E n := by
    intro n
    filter_upwards [ae_injective_sample hX n] with ω hinj
    have hcard_eq : ∀ k : Fin (karpR n * karpR n),
        ((sampleFinset X n ω).filter (· ∈ (R n k).halfOpen)).card =
          (Finset.univ.filter (fun i : Fin n ↦ X i.val ω ∈ (R n k).halfOpen)).card := fun k ↦ by
      have himg : (sampleFinset X n ω).filter (· ∈ (R n k).halfOpen) =
          (Finset.univ.filter (fun i : Fin n ↦ X i.val ω ∈ (R n k).halfOpen)).image
            (fun i : Fin n ↦ X i.val ω) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          sampleFinset_eq_image_fin]
        constructor
        · rintro ⟨⟨i, rfl⟩, hp⟩; exact ⟨i, hp, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
      rw [himg, Finset.card_image_of_injective _ hinj]
    simp only [Set.mem_preimage, goodFin, E, Set.mem_ofPred_eq, hcard_eq]
  have hnull : ∀ n, NullMeasurableSet (E n) P := fun n ↦
    (nullMeasurableSet_fin_pullback hX n (hgoodFin_meas n)).1.congr (hae_eq n)
  refine ⟨?_, hnull⟩
  have htail_zero : Tendsto (fun n : ℕ ↦
      2 * ((optQ n : ℝ) + 1) ^ 2 * Real.exp (-(optQ n : ℝ) / 64)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦
        2 * ((optQ n : ℝ) + 1) ^ 2 * (6 * 64 ^ 3 / (optQ n : ℝ) ^ 3)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n ↦ (optQ n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp optQ_tendsto_atTop
      have h1 : Tendsto (fun n ↦
          (12 * 64 ^ 3 : ℝ) * (1 + (optQ n : ℝ)⁻¹) ^ 2 * (optQ n : ℝ)⁻¹)
          atTop (𝓝 ((12 * 64 ^ 3 : ℝ) * (1 + 0) ^ 2 * 0)) :=
        (((tendsto_const_nhds.add hinv).pow 2).const_mul _).mul hinv
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      field_simp [hq.ne']; ring
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with n _
    have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_ge : ((optQ n : ℝ) / 64) ^ 3 / 6 ≤ Real.exp ((optQ n : ℝ) / 64) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (optQ n : ℝ) / 64 by positivity) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum; linarith [sq_nonneg ((optQ n : ℝ) / 64)]
    have hexp_le : Real.exp (-(optQ n : ℝ) / 64) ≤ 6 * 64 ^ 3 / (optQ n : ℝ) ^ 3 := by
      rw [neg_div, Real.exp_neg, inv_eq_one_div]
      have h1 : 1 / Real.exp ((optQ n : ℝ) / 64) ≤ 1 / (((optQ n : ℝ) / 64) ^ 3 / 6) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hexp_ge
      have hrew : 1 / (((optQ n : ℝ) / 64) ^ 3 / 6) = 6 * 64 ^ 3 / (optQ n : ℝ) ^ 3 := by
        field_simp [hq.ne']
      linarith
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hlb_lim : Tendsto (fun n : ℕ ↦
      1 - 2 * ((optQ n : ℝ) + 1) ^ 2 * Real.exp (-(optQ n : ℝ) / 64)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htail_zero
  rw [eventAAS_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ measureReal_le_one P (E n))
  filter_upwards [eventually_ge_atTop 16, eventually_karpR_sq_bounds,
    tendsto_karpDelta_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n hn16 hrb hδ_half
  have hqb := optQ_bounds hn16
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hδ0 : 0 < karpDelta n := karpDelta_pos n
  have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have hP_eq : P.real (E n) =
      (Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)).real (goodFin n) := by
    have h1 : P (E n) = P ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' goodFin n) :=
      (measure_congr (hae_eq n)).symm
    rw [measureReal_def, h1, ← measureReal_def]
    exact (nullMeasurableSet_fin_pullback hX n (hgoodFin_meas n)).2
  rw [hP_eq]
  set Q : Measure (Fin n → Plane) := Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)
  have : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  rw [show Q.real (goodFin n) = 1 - Q.real (goodFin n)ᶜ by
    rw [probReal_compl_eq_one_sub (hgoodFin_meas n)]; ring]
  have hsub_union : (goodFin n)ᶜ ⊆ ⋃ k : Fin (karpR n * karpR n),
      { x : Fin n → Plane |
        (karpDelta n / 4) * (uniformMeasure unitSquare).real (R n k).halfOpen * (n : ℝ) ≤
          |((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n k).halfOpen)).card : ℝ) -
            (uniformMeasure unitSquare).real (R n k).halfOpen * (n : ℝ)| } := by
    intro x hx
    simp only [Set.mem_compl_iff, goodFin, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨k, hk⟩ := hx
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    have hμ_eq : (uniformMeasure unitSquare).real (R n k).halfOpen = (karpD n) ^ 2 := by
      have hsub := karpRect_halfOpen_subset_unitSquare n
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      rw [measureReal_def, uniformMeasure_unitSquare,
        Measure.restrict_apply (R n k).measurableSet_halfOpen,
        Set.inter_eq_left.mpr hsub, (R n k).volume_halfOpen, Rect.area_eq,
        ENNReal.toReal_ofReal (by
          simp only [R, karpRect_w, karpRect_h]
          exact mul_nonneg (karpD_pos n).le (karpD_pos n).le)]
      simp only [R, karpRect_w, karpRect_h]; ring
    have hμn_lo : (1 + karpDelta n) * Real.sqrt (n : ℝ) ≤ (karpD n) ^ 2 * (n : ℝ) := by
      unfold karpD
      have hr2_pos : (0 : ℝ) < (karpR n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (karpR_pos n))
      rw [div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ hr2_pos]
      have h1 := mul_le_mul_of_nonneg_left hrb.2 (show 0 ≤ 1 + karpDelta n by linarith)
      rw [mul_div_cancel₀ _ (by linarith)] at h1
      have hsq_mul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      calc (1 + karpDelta n) * Real.sqrt (n : ℝ) * (karpR n : ℝ) ^ 2
          = Real.sqrt (n : ℝ) * ((1 + karpDelta n) * (karpR n : ℝ) ^ 2) := by ring
        _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left h1 hsq_pos.le
        _ = (n : ℝ) := hsq_mul
    have hμn_hi : (karpD n) ^ 2 * (n : ℝ) ≤ (1 + 2 * karpDelta n) * Real.sqrt (n : ℝ) := by
      unfold karpD
      have hr2_pos : (0 : ℝ) < (karpR n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (karpR_pos n))
      rw [div_pow, one_pow, one_div_mul_eq_div, div_le_iff₀ hr2_pos]
      have h1 := mul_le_mul_of_nonneg_left hrb.1 (show 0 ≤ 1 + 2 * karpDelta n by linarith)
      rw [mul_div_cancel₀ _ (by linarith)] at h1
      have hsq_mul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := hsq_mul.symm
        _ ≤ Real.sqrt (n : ℝ) * ((1 + 2 * karpDelta n) * (karpR n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hsq_pos.le
        _ = (1 + 2 * karpDelta n) * Real.sqrt (n : ℝ) * (karpR n : ℝ) ^ 2 := by ring
    simp only [Set.mem_ofPred_eq, hμ_eq]
    by_contra hlt; push Not at hlt
    rw [abs_lt] at hlt
    apply hk
    have hlo_c : Real.sqrt (n : ℝ) < (1 - karpDelta n / 4) * ((karpD n) ^ 2 * (n : ℝ)) := by
      have h1 : (1 - karpDelta n / 4) * ((1 + karpDelta n) * Real.sqrt (n : ℝ)) ≤
          (1 - karpDelta n / 4) * ((karpD n) ^ 2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hμn_lo (by linarith)
      have h2 : 1 < (1 - karpDelta n / 4) * (1 + karpDelta n) := by nlinarith
      nlinarith
    have hhi_c : (1 + karpDelta n / 4) * ((karpD n) ^ 2 * (n : ℝ)) ≤
        (1 + 3 * karpDelta n) * Real.sqrt (n : ℝ) := by
      have h1 : (1 + karpDelta n / 4) * ((karpD n) ^ 2 * (n : ℝ)) ≤
          (1 + karpDelta n / 4) * ((1 + 2 * karpDelta n) * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hμn_hi (by linarith)
      have h2 : (1 + karpDelta n / 4) * (1 + 2 * karpDelta n) ≤ 1 + 3 * karpDelta n := by nlinarith
      nlinarith
    exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  have hQ_le : Q.real (goodFin n)ᶜ ≤
      ∑ k : Fin (karpR n * karpR n), 2 * Real.exp (-(optQ n : ℝ) / 64) := by
    calc Q.real (goodFin n)ᶜ
        ≤ Q.real (⋃ k : Fin (karpR n * karpR n),
            { x : Fin n → Plane |
              (karpDelta n / 4) * (uniformMeasure unitSquare).real (R n k).halfOpen * (n : ℝ) ≤
                |((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n k).halfOpen)).card : ℝ) -
                  (uniformMeasure unitSquare).real (R n k).halfOpen * (n : ℝ)| }) :=
          measureReal_mono hsub_union (measure_ne_top Q _)
      _ ≤ ∑ k : Fin (karpR n * karpR n),
            Q.real { x : Fin n → Plane |
              (karpDelta n / 4) * (uniformMeasure unitSquare).real (R n k).halfOpen * (n : ℝ) ≤
                |((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n k).halfOpen)).card : ℝ) -
                  (uniformMeasure unitSquare).real (R n k).halfOpen * (n : ℝ)| } :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ k : Fin (karpR n * karpR n), 2 * Real.exp (-(optQ n : ℝ) / 64) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hch := chernoff_binomial_measure_le (uniformMeasure unitSquare)
            (R n k).measurableSet_halfOpen n (by positivity : 0 < karpDelta n / 4)
            (by linarith [karpDelta_le_one n])
          refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
          have hμ_eq : (uniformMeasure unitSquare).real (R n k).halfOpen = (karpD n) ^ 2 := by
            have hsub := karpRect_halfOpen_subset_unitSquare n
              (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
            rw [measureReal_def, uniformMeasure_unitSquare,
              Measure.restrict_apply (R n k).measurableSet_halfOpen,
              Set.inter_eq_left.mpr hsub, (R n k).volume_halfOpen, Rect.area_eq,
              ENNReal.toReal_ofReal (by
                simp only [R, karpRect_w, karpRect_h]
                exact mul_nonneg (karpD_pos n).le (karpD_pos n).le)]
            simp only [R, karpRect_w, karpRect_h]; ring
          rw [hμ_eq]
          have hμn_ge : (optQ n : ℝ) ^ 2 ≤ (karpD n) ^ 2 * (n : ℝ) := by
            unfold karpD
            have hr2_pos : (0 : ℝ) < (karpR n : ℝ) ^ 2 :=
              sq_pos_of_pos (Nat.cast_pos.mpr (karpR_pos n))
            rw [div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ hr2_pos]
            have hr2_le : (karpR n : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) :=
              hrb.2.trans (div_le_self hsq_pos.le (by linarith))
            have hsq_mul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg n)
            calc (optQ n : ℝ) ^ 2 * (karpR n : ℝ) ^ 2
                ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                  mul_le_mul hqb.2.2.1 hr2_le (sq_nonneg _) hsq_pos.le
              _ = (n : ℝ) := hsq_mul
          have hδ_sq : (karpDelta n / 4) ^ 2 / 4 = 1 / (64 * (optQ n : ℝ)) := by
            unfold karpDelta
            rw [div_pow, div_pow, one_pow, Real.sq_sqrt hq_pos.le]; ring
          have hmul := mul_le_mul_of_nonneg_left hμn_ge
            (show 0 ≤ 1 / (64 * (optQ n : ℝ)) by positivity)
          have hlhs : 1 / (64 * (optQ n : ℝ)) * (optQ n : ℝ) ^ 2 = (optQ n : ℝ) / 64 := by
            field_simp [hq_pos.ne']
          have hrhs : -((karpDelta n / 4) ^ 2 / 4) * (karpD n) ^ 2 * (n : ℝ) =
              -(1 / (64 * (optQ n : ℝ)) * ((karpD n) ^ 2 * (n : ℝ))) := by rw [hδ_sq]; ring
          linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul] at hQ_le
  have hr2_lt : (karpR n : ℝ) * (karpR n : ℝ) ≤ ((optQ n : ℝ) + 1) ^ 2 := by
    rw [← sq]
    exact (hrb.2.trans (div_le_self hsq_pos.le (by linarith))).trans hqb.2.2.2.le
  have hQ_le2 : Q.real (goodFin n)ᶜ ≤
      2 * ((optQ n : ℝ) + 1) ^ 2 * Real.exp (-(optQ n : ℝ) / 64) := by
    have h1 := mul_le_mul_of_nonneg_right hr2_lt
      (show 0 ≤ 2 * Real.exp (-(optQ n : ℝ) / 64) by positivity)
    linarith
  linarith

/-! ### 3. Karp grid tour construction and deterministic bounds -/

/-- Optimal TSP tour on the points of `V` lying in Karp grid square `(i, j)`. -/
noncomputable def karpCellTour (n : ℕ) (V : Finset Plane) (i j : Fin (karpR n)) : List Plane := by
  classical
  exact (exists_optimal_tspTour (V.filter (· ∈ (karpRect n i j).halfOpen))).choose

private theorem karpCellTour_spec (n : ℕ) (V : Finset Plane) (i j : Fin (karpR n)) :
    IsTSPTour (@Finset.filter Plane (· ∈ (karpRect n i j).halfOpen) (Classical.decPred _) V)
      (karpCellTour n V i j) ∧
    cycleCost (karpCellTour n V i j) =
      tspCost (@Finset.filter Plane (· ∈ (karpRect n i j).halfOpen) (Classical.decPred _) V) := by
  classical
  exact (exists_optimal_tspTour (V.filter (· ∈ (karpRect n i j).halfOpen))).choose_spec

/-- Karp's partitioning TSP tour on `V`, visiting each grid square `(i, j)` in column-wise order
along an optimal intra-cell TSP tour (with any points outside `[0, 1)²` appended at the end). -/
noncomputable def karpTour (n : ℕ) (V : Finset Plane) : List Plane := by
  classical
  let cells := ((List.finRange (karpR n * karpR n)).map fun q ↦
    karpCellTour n V (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).flatten
  let rem := (V.filter (· ∉ openUnitSquare)).toList
  exact cells ++ rem

/-- `karpTour n V` is always a valid TSP tour on `V`. -/
theorem karpTour_isTSPTour (n : ℕ) (V : Finset Plane) : IsTSPTour V (karpTour n V) := by
  classical
  rw [isTSPTour_iff]
  let block (q : Fin (karpR n * karpR n)) : List Plane :=
    karpCellTour n V (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  have hmem_block : ∀ q x, x ∈ block q ↔
      x ∈ V ∧ x ∈ (karpRect n (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).halfOpen := by
    intro q x
    rw [((isTSPTour_iff.mp (karpCellTour_spec n V _ _).1).2 x), Finset.mem_filter]
  have hnodup_cells : ((List.finRange (karpR n * karpR n)).map block).flatten.Nodup := by
    rw [List.nodup_flatten]
    constructor
    · intro l hl
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl
      exact (isTSPTour_iff.mp (karpCellTour_spec n V _ _).1).1
    · rw [List.pairwise_map]
      refine (List.nodup_finRange _).imp_of_mem fun {q₁ q₂} _ _ hne ↦ ?_
      intro x hx1 hx2
      exact Set.disjoint_left.mp
        (karpRect_halfOpen_disjoint n (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
        ((hmem_block q₁ x).mp hx1).2 ((hmem_block q₂ x).mp hx2).2
  have hdisj_rem : ∀ x ∈ ((List.finRange (karpR n * karpR n)).map block).flatten,
      x ∉ (V.filter (· ∉ openUnitSquare)).toList := by
    intro x hx hxr
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl
    have hopen : x ∈ openUnitSquare :=
      (mem_openUnitSquare_iff_exists_karpRect n).mpr ⟨q, ((hmem_block q x).mp hxl).2⟩
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hxr)).2 hopen
  constructor
  · unfold karpTour
    exact List.nodup_append.mpr ⟨hnodup_cells, Finset.nodup_toList _, fun x hx y hy hxy ↦
      hdisj_rem x hx (hxy ▸ hy)⟩
  · intro x
    unfold karpTour
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and,
      Finset.mem_toList, Finset.mem_filter]
    constructor
    · rintro (⟨l, ⟨q, rfl⟩, hxl⟩ | ⟨hxV, _⟩)
      · exact ((hmem_block q x).mp hxl).1
      · exact hxV
    · intro hxV
      by_cases hopen : x ∈ openUnitSquare
      · obtain ⟨q, hq⟩ := (mem_openUnitSquare_iff_exists_karpRect n).mp hopen
        exact Or.inl ⟨block q, ⟨q, rfl⟩, (hmem_block q x).mpr ⟨hxV, hq⟩⟩
      · exact Or.inr ⟨hxV, hopen⟩

private theorem pathCost_flatten_eq_sum {L : List (List Plane)}
    (hne : ∀ l ∈ L, l ≠ []) :
    pathCost L.flatten =
      (∑ i : Fin L.length, pathCost L[i]) +
      ∑ i : Fin (L.length - 1),
        dist (L[i.val]'(by omega) |>.getLast (hne _ (List.getElem_mem _)))
          (L[i.val + 1]'(by omega) |>.head (hne _ (List.getElem_mem _))) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha : a ≠ [] := hne a List.mem_cons_self
    have hrest : ∀ l ∈ rest, l ≠ [] := fun l hl ↦ hne l (List.mem_cons_of_mem a hl)
    cases rest with
    | nil => simp
    | cons b bs =>
      have hih := ih hrest
      have hb : b ≠ [] := hrest b List.mem_cons_self
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hb
      have hfl : (b :: bs).flatten = y :: (ys ++ bs.flatten) := by simp [hy]
      rw [List.flatten_cons, hfl, pathCost_append_cons]
      have hhead : (b :: bs)[0].head hb = y := by simp [hy]
      obtain ⟨a₀, as, rfl⟩ := List.exists_cons_of_ne_nil ha
      rw [pathCost_cons_append_singleton]
      have hsum1 : ∑ i : Fin ((a₀ :: as) :: b :: bs).length,
          pathCost ((a₀ :: as) :: b :: bs)[i] =
          pathCost (a₀ :: as) + ∑ i : Fin (b :: bs).length, pathCost (b :: bs)[i] :=
        Fin.sum_univ_succ _
      have hsum2 : ∑ i : Fin (((a₀ :: as) :: b :: bs).length - 1),
          dist (((a₀ :: as) :: b :: bs)[i.val]'(by omega) |>.getLast
              (hne _ (List.getElem_mem _)))
            (((a₀ :: as) :: b :: bs)[i.val + 1]'(by omega) |>.head
              (hne _ (List.getElem_mem _))) =
          dist ((a₀ :: as).getLast ha) ((b :: bs)[0].head hb) +
          ∑ i : Fin ((b :: bs).length - 1),
            dist ((b :: bs)[i.val]'(by omega) |>.getLast (hrest _ (List.getElem_mem _)))
              ((b :: bs)[i.val + 1]'(by omega) |>.head (hrest _ (List.getElem_mem _))) :=
        Fin.sum_univ_succ _
      rw [hsum1, hsum2, hhead]
      rw [hfl] at hih
      linarith

private theorem getD_flatten_block {L : List (List Plane)} (d : Plane) :
    ∀ (idx : ℕ) (hidx : idx < L.length) (t : ℕ), t < L[idx].length →
      L.flatten.getD (((L.take idx).map List.length).sum + t) d = L[idx].getD t d := by
  induction L with
  | nil => intro idx hidx; simp at hidx
  | cons a rest ih =>
    intro idx hidx t ht
    cases idx with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add,
        List.getElem_cons_zero] at ht ⊢
      rw [List.flatten_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left ht]
    | succ idx' =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ] at ht ⊢
      rw [List.flatten_cons, List.getD_eq_getElem?_getD, add_assoc,
        List.getElem?_append_right (Nat.le_add_right a.length _), Nat.add_sub_cancel_left,
        ← List.getD_eq_getElem?_getD]
      exact ih idx' (by simpa using hidx) t ht

private theorem karpTour_dist_in_cell {n : ℕ} {i j : Fin (karpR n)} {x y : Plane}
    (hx : x ∈ (karpRect n i j).halfOpen) (hy : y ∈ (karpRect n i j).halfOpen) :
    dist x y ≤ 2 * karpD n := by
  simp only [Rect.mem_halfOpen_iff, karpRect_x0, karpRect_w, karpRect_y0, karpRect_h] at hx hy
  have hl1 := dist_plane_le_l1 x y
  have hdx : |x 0 - y 0| ≤ karpD n :=
    abs_le.mpr ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩
  have hdy : |x 1 - y 1| ≤ karpD n :=
    abs_le.mpr ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩
  linarith

private theorem karpTour_cost_bounds {n k : ℕ} (hk : 1 ≤ k)
    {V : Finset Plane} (hV_open : ∀ p ∈ V, p ∈ openUnitSquare)
    (hcnt : ∀ q : Fin (karpR n * karpR n),
      k < (@Finset.filter Plane (· ∈ (karpRect n (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm q).2).halfOpen) (Classical.decPred _) V).card) :
    (∑ q : Fin (karpR n * karpR n),
        tspCost (@Finset.filter Plane (· ∈ (karpRect n (finProdFinEquiv.symm q).1
          (finProdFinEquiv.symm q).2).halfOpen) (Classical.decPred _) V)) - 2 * (karpR n : ℝ) ≤
      depotTourCost depotLower (karpTour n V) ∧
    depotTourCost depotLower (karpTour n V) ≤
      (∑ q : Fin (karpR n * karpR n),
        tspCost (@Finset.filter Plane (· ∈ (karpRect n (finProdFinEquiv.symm q).1
          (finProdFinEquiv.symm q).2).halfOpen) (Classical.decPred _) V)) +
        5 * (karpR n : ℝ) + 2004 := by
  classical
  set m : ℕ := karpR n * karpR n
  let Vq (q : Fin m) : Finset Plane :=
    V.filter (· ∈ (karpRect n (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).halfOpen)
  let block (q : Fin m) : List Plane :=
    karpCellTour n V (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  let L : List (List Plane) := (List.finRange m).map block
  have hL_len : L.length = m := by simp [L]
  have htour_eq : karpTour n V = L.flatten := by
    unfold karpTour
    have hrem : V.filter (· ∉ openUnitSquare) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      exact hV_open p
    simp [hrem, L, block, m]
  have hblock_spec : ∀ q : Fin m, IsTSPTour (Vq q) (block q) ∧
    cycleCost (block q) = tspCost (Vq q) :=
    fun q ↦ karpCellTour_spec n V _ _
  have hblock_len : ∀ q : Fin m, (block q).length = (Vq q).card := fun q ↦ by
    have ht := isTSPTour_iff.mp (hblock_spec q).1
    have hto : (block q).toFinset = Vq q := by ext x; rw [List.mem_toFinset]; exact ht.2 x
    rw [← hto, List.toFinset_card_of_nodup ht.1]
  have hblock_ne : ∀ q : Fin m, block q ≠ [] := fun q h0 ↦ by
    have hlen := hblock_len q
    rw [h0, List.length_nil] at hlen
    dsimp only [Vq] at hlen
    have := hcnt q; omega
  have hL_ne : ∀ l ∈ L, l ≠ [] := by
    intro l hl; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl; exact hblock_ne q
  have hL_get : ∀ (i : ℕ) (hi : i < L.length), L[i] = block ⟨i, by omega⟩ := fun i hi ↦ by
    simp [L]
  have hpath_block_bounds : ∀ q : Fin m,
      tspCost (Vq q) - 2 * karpD n ≤ pathCost (block q) ∧ pathCost (block q) ≤ tspCost (Vq q) := by
    intro q
    rw [← (hblock_spec q).2]
    obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil (hblock_ne q)
    rw [ha]
    cases as with
    | nil =>
      simp only [cycleCost_singleton, pathCost_singleton, le_refl, and_true]
      linarith [karpD_pos n]
    | cons b bs =>
      have hcyc : cycleCost (a :: b :: bs) =
          pathCost (a :: b :: bs) + dist ((a :: b :: bs).getLast (List.cons_ne_nil _ _)) a := by
        rw [cycleCost_cons_cons, pathCost_cons_append_singleton]
      have ha_mem : a ∈ Vq q := ((isTSPTour_iff.mp (hblock_spec q).1).2 a).1 (by rw [ha]; simp)
      have hl_mem : (a :: b :: bs).getLast (List.cons_ne_nil _ _) ∈ Vq q :=
        ((isTSPTour_iff.mp (hblock_spec q).1).2 _).1 (by rw [ha]; exact List.getLast_mem _)
      have hd := karpTour_dist_in_cell (Finset.mem_filter.mp hl_mem).2
        (Finset.mem_filter.mp ha_mem).2
      exact ⟨by linarith,
        by linarith [hcyc, dist_nonneg (x := (a :: b :: bs).getLast (List.cons_ne_nil _ _)) (y :=
          a)]⟩
  have hflat_eq := pathCost_flatten_eq_sum hL_ne
  have htour_ne : L.flatten ≠ [] := by
    intro h0
    have hm_pos : 0 < m := Nat.mul_pos (karpR_pos n) (karpR_pos n)
    have hmem : block ⟨0, hm_pos⟩ ∈ L :=
      List.mem_map.mpr ⟨⟨0, hm_pos⟩, List.mem_finRange _, rfl⟩
    have hsub := List.flatten_eq_nil_iff.mp h0 _ hmem
    exact hblock_ne ⟨0, hm_pos⟩ hsub
  obtain ⟨c0, cs, hc_eq⟩ := List.exists_cons_of_ne_nil htour_ne
  have hdepot_eq : depotTourCost depotLower (karpTour n V) =
      dist depotLower c0 + pathCost L.flatten +
        dist ((c0 :: cs).getLast (List.cons_ne_nil _ _)) depotLower := by
    rw [htour_eq, hc_eq, depotTourCost_eq]
    have h1 := pathCost_cons_append_singleton depotLower depotLower (c0 :: cs)
    have hlast : (depotLower :: (c0 :: cs)).getLast (List.cons_ne_nil _ _) =
        (c0 :: cs).getLast (List.cons_ne_nil _ _) := by simp
    rw [hlast] at h1
    simp only [List.cons_append, pathCost_cons_cons] at h1 ⊢
    linarith
  have hc0_unit : c0 ∈ unitSquare := by
    have hmem : c0 ∈ karpTour n V := by rw [htour_eq, hc_eq]; exact List.mem_cons_self
    exact openUnitSquare_subset_unitSquare
      (hV_open c0 (((isTSPTour_iff.mp (karpTour_isTSPTour n V)).2 c0).1 hmem))
  have hclast_unit : (c0 :: cs).getLast (List.cons_ne_nil _ _) ∈ unitSquare := by
    have hmem : (c0 :: cs).getLast (List.cons_ne_nil _ _) ∈ karpTour n V := by
      rw [htour_eq, hc_eq]; exact List.getLast_mem _
    exact openUnitSquare_subset_unitSquare
      (hV_open _ (((isTSPTour_iff.mp (karpTour_isTSPTour n V)).2 _).1 hmem))
  have hsum_L_eq : ∑ i : Fin L.length, pathCost L[i] = ∑ q : Fin m, pathCost (block q) := by
    rw [← Fintype.sum_equiv (finCongr hL_len) (fun i ↦ pathCost L[i])
      (fun q ↦ pathCost (block q))
      (fun i ↦ by dsimp only [finCongr]; exact congrArg pathCost (hL_get i.val i.isLt))]
  have hlb : (∑ q : Fin m, tspCost (Vq q)) - 2 * (karpR n : ℝ) ≤
      depotTourCost depotLower (karpTour n V) := by
    have hsum_lo : (∑ q : Fin m, tspCost (Vq q)) - 2 * (karpR n : ℝ) ≤
        ∑ i : Fin L.length, pathCost L[i] := by
      rw [hsum_L_eq]
      have h2 := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ (hpath_block_bounds q).1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h2
      have hrew : (m : ℝ) * (2 * karpD n) = 2 * (karpR n : ℝ) := by
        dsimp only [m]; rw [karpD_eq]
        have hr_pos : (0 : ℝ) < (karpR n : ℝ) := Nat.cast_pos.mpr (karpR_pos n)
        push_cast; field_simp [hr_pos.ne']
      linarith
    have hj_nn : 0 ≤ ∑ i : Fin (L.length - 1),
        dist (L[i.val]'(by omega) |>.getLast (hL_ne _ (List.getElem_mem _)))
          (L[i.val + 1]'(by omega) |>.head (hL_ne _ (List.getElem_mem _))) :=
      Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    linarith [hdepot_eq, hflat_eq, dist_nonneg (x := depotLower) (y := c0),
      dist_nonneg (x := (c0 :: cs).getLast (List.cons_ne_nil _ _)) (y := depotLower)]
  have hub : depotTourCost depotLower (karpTour n V) ≤
      (∑ q : Fin m, tspCost (Vq q)) + 5 * (karpR n : ℝ) + 2004 := by
    have hsum_hi : ∑ i : Fin L.length, pathCost L[i] ≤ ∑ q : Fin m, tspCost (Vq q) := by
      rw [hsum_L_eq]
      exact Finset.sum_le_sum fun q _ ↦ (hpath_block_bounds q).2
    have hj_hi : ∑ i : Fin (L.length - 1),
        dist (L[i.val]'(by omega) |>.getLast (hL_ne _ (List.getElem_mem _)))
          (L[i.val + 1]'(by omega) |>.head (hL_ne _ (List.getElem_mem _))) ≤
        5 * (karpR n : ℝ) := by
      have hpt : ∀ i : Fin (L.length - 1),
          dist (L[i.val]'(by omega) |>.getLast (hL_ne _ (List.getElem_mem _)))
            (L[i.val + 1]'(by omega) |>.head (hL_ne _ (List.getElem_mem _))) ≤
          3 * karpD n + if (i.val + 1) % karpR n = 0 then (2 : ℝ) else 0 := by
        intro i
        set q₁ : Fin m := ⟨i.val, by omega⟩
        set q₂ : Fin m := ⟨i.val + 1, by omega⟩
        set p₁ := L[i.val]'(by omega) |>.getLast (hL_ne _ (List.getElem_mem _))
        set p₂ := L[i.val + 1]'(by omega) |>.head (hL_ne _ (List.getElem_mem _))
        have hp1 : p₁ ∈ Vq q₁ := by
          have hmem : p₁ ∈ block q₁ := by
            have hget := hL_get i.val (by omega); dsimp only [p₁]
            rw [← hget]; exact List.getLast_mem _
          exact ((isTSPTour_iff.mp (hblock_spec q₁).1).2 p₁).1 hmem
        have hp2 : p₂ ∈ Vq q₂ := by
          have hmem : p₂ ∈ block q₂ := by
            have hget := hL_get (i.val + 1) (by omega); dsimp only [p₂]
            rw [← hget]; exact List.head_mem _
          exact ((isTSPTour_iff.mp (hblock_spec q₂).1).2 p₂).1 hmem
        split_ifs with hmod
        · have hd2 : dist p₁ p₂ ≤ 2 := dist_unitSquare_le_two
            (openUnitSquare_subset_unitSquare (hV_open p₁ (Finset.mem_filter.mp hp1).1))
            (openUnitSquare_subset_unitSquare (hV_open p₂ (Finset.mem_filter.mp hp2).1))
          linarith [karpD_pos n]
        · rw [add_zero]
          have hr_pos : 0 < karpR n := karpR_pos n
          have hr2 : 2 ≤ karpR n := by
            by_contra h
            have h1 : karpR n = 1 := by omega
            exact hmod (by rw [h1]; exact Nat.mod_one _)
          have hdiv_eq : (i.val + 1) / karpR n = i.val / karpR n := by
            have hlt : i.val % karpR n + 1 < karpR n := by
              have hlt1 := Nat.mod_lt i.val hr_pos
              have hne : i.val % karpR n + 1 ≠ karpR n := by
                intro heq; apply hmod
                rw [Nat.add_mod, show 1 % karpR n = 1 from Nat.mod_eq_of_lt (by omega), heq,
                  Nat.mod_self]
              omega
            have h1 : i.val + 1 = karpR n * (i.val / karpR n) + (i.val % karpR n + 1) := by
              have := Nat.div_add_mod i.val (karpR n); omega
            rw [h1, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt hlt, add_zero]
          have hmod_eq : (i.val + 1) % karpR n = i.val % karpR n + 1 := by
            have h1 := Nat.div_add_mod (i.val + 1) (karpR n)
            have h2 := Nat.div_add_mod i.val (karpR n)
            rw [hdiv_eq] at h1; omega
          have hm1 := (Finset.mem_filter.mp hp1).2; have hm2 := (Finset.mem_filter.mp hp2).2
          simp only [Rect.mem_halfOpen_iff, karpRect_x0, karpRect_w, karpRect_y0,
            karpRect_h] at hm1 hm2
          have h1x : (finProdFinEquiv.symm q₁).1.val = i.val / karpR n := rfl
          have h1y : (finProdFinEquiv.symm q₁).2.val = i.val % karpR n := rfl
          have h2x : (finProdFinEquiv.symm q₂).1.val = (i.val + 1) / karpR n := rfl
          have h2y : (finProdFinEquiv.symm q₂).2.val = (i.val + 1) % karpR n := rfl
          rw [h1x, h1y] at hm1; rw [h2x, h2y, hdiv_eq, hmod_eq] at hm2
          push_cast at hm2
          have hl1 := dist_plane_le_l1 p₁ p₂
          have hdx : |p₁ 0 - p₂ 0| ≤ karpD n :=
            abs_le.mpr ⟨by linarith [hm1.1.1, hm2.1.2], by linarith [hm1.1.2, hm2.1.1]⟩
          have hdy : |p₁ 1 - p₂ 1| ≤ 2 * karpD n :=
            abs_le.mpr ⟨by linarith [hm1.2.1, hm2.2.2],
              by linarith [hm1.2.2, hm2.2.1, karpD_pos n]⟩
          linarith
      have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum1
      have hterm1 : ((L.length - 1 : ℕ) : ℝ) * (3 * karpD n) ≤ 3 * (karpR n : ℝ) := by
        have hle : ((L.length - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          rw [hL_len]; exact_mod_cast Nat.sub_le m 1
        have hrew : (m : ℝ) * (3 * karpD n) = 3 * (karpR n : ℝ) := by
          dsimp only [m]; rw [karpD_eq]
          have hr_pos : (0 : ℝ) < (karpR n : ℝ) := Nat.cast_pos.mpr (karpR_pos n)
          push_cast; field_simp [hr_pos.ne']
        exact (mul_le_mul_of_nonneg_right hle
          (mul_nonneg (by norm_num) (karpD_pos n).le)).trans (le_of_eq hrew)
      have hterm2 : ∑ i : Fin (L.length - 1),
            (if (i.val + 1) % karpR n = 0 then (2 : ℝ) else 0) ≤ 2 * (karpR n : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : (Finset.univ.filter fun i : Fin (L.length - 1) ↦
            (i.val + 1) % karpR n = 0).card ≤ karpR n := by
          have hinj : Set.InjOn (fun i : Fin (L.length - 1) ↦ (i.val + 1) / karpR n)
              (Finset.univ.filter fun i : Fin (L.length - 1) ↦ (i.val + 1) % karpR n = 0) := by
            intro i₁ hi₁ i₂ hi₂ heq
            dsimp only at heq
            have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
            have hd1 := Nat.div_add_mod (i₁.val + 1) (karpR n)
            have hd2 := Nat.div_add_mod (i₂.val + 1) (karpR n)
            rw [heq] at hd1
            ext; omega
          have hsub : ((Finset.univ.filter fun i : Fin (L.length - 1) ↦
              (i.val + 1) % karpR n = 0).image (fun i ↦ (i.val + 1) / karpR n)) ⊆
              Finset.range (karpR n) := by
            intro q hq
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
            rw [Finset.mem_range]
            have hi_lt : i.val + 1 < karpR n * karpR n := by rw [hL_len] at i; omega
            exact Nat.div_lt_of_lt_mul hi_lt
          calc (Finset.univ.filter fun i : Fin (L.length - 1) ↦ (i.val + 1) % karpR n = 0).card
              = ((Finset.univ.filter fun i : Fin (L.length - 1) ↦
                  (i.val + 1) % karpR n = 0).image (fun i ↦ (i.val + 1) / karpR n)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (karpR n)).card := Finset.card_le_card hsub
            _ = karpR n := Finset.card_range _
        have hleR : ((Finset.univ.filter fun i : Fin (L.length - 1) ↦
            (i.val + 1) % karpR n = 0).card : ℝ) ≤ (karpR n : ℝ) := by exact_mod_cast hcard_le
        linarith
      linarith
    have hd1 : dist depotLower c0 ≤ 1002 := dist_depotLower_unitSquare_le hc0_unit
    have hd2 : dist ((c0 :: cs).getLast (List.cons_ne_nil _ _)) depotLower ≤ 1002 := by
      rw [dist_comm]; exact dist_depotLower_unitSquare_le hclast_unit
    linarith [hdepot_eq, hflat_eq, hsum_hi, hj_hi]
  exact ⟨hlb, hub⟩

private theorem karpTour_split_lower_bound {n k : ℕ} (hk : 1 ≤ k) {U : ℝ}
    {V : Finset Plane} (hV_open : ∀ p ∈ V, p ∈ openUnitSquare)
    (hcnt : ∀ q : Fin (karpR n * karpR n),
      k < (@Finset.filter Plane (· ∈ (karpRect n (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm q).2).halfOpen) (Classical.decPred _) V).card ∧
      ((@Finset.filter Plane (· ∈ (karpRect n (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm q).2).halfOpen) (Classical.decPred _) V).card : ℝ) ≤ U) :
    depotTourCost depotLower (karpTour n V) +
        (2 / U) * (∑ x ∈ V, dist depotLower x) - 6 * (karpR n : ℝ) ≤
      itpCost depotLower k (karpTour n V) := by
  classical
  set m : ℕ := karpR n * karpR n
  let Vq (q : Fin m) : Finset Plane :=
    V.filter (· ∈ (karpRect n (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).halfOpen)
  let block (q : Fin m) : List Plane :=
    karpCellTour n V (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  let L : List (List Plane) := (List.finRange m).map block
  have hL_len : L.length = m := by simp [L]
  have htour_eq : karpTour n V = L.flatten := by
    unfold karpTour
    have hrem : V.filter (· ∉ openUnitSquare) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      exact hV_open p
    simp [hrem, L, block, m]
  have hblock_spec : ∀ q : Fin m, IsTSPTour (Vq q) (block q) ∧
    cycleCost (block q) = tspCost (Vq q) :=
    fun q ↦ karpCellTour_spec n V _ _
  have hblock_len : ∀ q : Fin m, (block q).length = (Vq q).card := fun q ↦ by
    have ht := isTSPTour_iff.mp (hblock_spec q).1
    have hto : (block q).toFinset = Vq q := by ext x; rw [List.mem_toFinset]; exact ht.2 x
    rw [← hto, List.toFinset_card_of_nodup ht.1]
  have hL_get : ∀ (i : ℕ) (hi : i < L.length), L[i] = block ⟨i, by omega⟩ := fun i hi ↦ by
    simp [L]
  obtain ⟨s, hs_eq⟩ := exists_shift_itpCost_eq depotLower hk (karpTour n V)
  rw [← hs_eq, cvrpCost_itpRoutes_eq depotLower hk (Nat.succ_pos s.val) (karpTour n V)]
  set c : List Plane := karpTour n V
  set S_split : Finset ℕ := (Finset.range (c.length - 1)).filter
    (fun j ↦ (j + 1) % k = (s.val + 1) % k ∧ s.val + 1 ≤ j + 1)
  let off (q : Fin m) : ℕ := ((L.take q.val).map List.length).sum
  let jq (q : Fin m) : ℕ := off q + (s.val + 1 + k - (off q + 1) % k) % k
  have hoff_add : ∀ q : Fin m, off q + (block q).length ≤ c.length := fun q ↦ by
    have hlen_c : c.length = (L.map List.length).sum := by rw [htour_eq, List.length_flatten]
    rw [hlen_c]
    have hsplit : L = L.take (q.val + 1) ++ L.drop (q.val + 1) := (List.take_append_drop _ _).symm
    have htake_succ : L.take (q.val + 1) = L.take q.val ++ [block q] := by
      have hlt : q.val < L.length := by omega
      rw [List.take_succ_eq_append_getElem hlt, hL_get q.val hlt]
    conv_rhs => rw [hsplit, htake_succ, List.map_append, List.map_append, List.sum_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    exact Nat.le_add_right _ _
  have hoff_mono : ∀ q₁ q₂ : Fin m, q₁ < q₂ → off q₁ + (block q₁).length ≤ off q₂ := by
    intro q₁ q₂ hlt
    have htake_eq : (L.take q₂.val).take (q₁.val + 1) = L.take (q₁.val + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hsplit : L.take q₂.val = L.take (q₁.val + 1) ++ (L.take q₂.val).drop (q₁.val + 1) := by
      rw [← htake_eq]; exact (List.take_append_drop _ _).symm
    have htake_succ : L.take (q₁.val + 1) = L.take q₁.val ++ [block q₁] := by
      have hlt1 : q₁.val < L.length := by omega
      rw [List.take_succ_eq_append_getElem hlt1, hL_get q₁.val hlt1]
    dsimp only [off]
    rw [hsplit, htake_succ, List.map_append, List.map_append,
      List.sum_append, List.sum_append, List.map_singleton, List.sum_singleton]
    exact Nat.le_add_right _ _
  have hjq_in_block : ∀ q : Fin m,
      (s.val + 1 + k - (off q + 1) % k) % k + 1 < (block q).length := fun q ↦ by
    have h1 : (s.val + 1 + k - (off q + 1) % k) % k < k := Nat.mod_lt _ hk
    have h2 : k < (block q).length := by rw [hblock_len q]; exact (hcnt q).1
    omega
  have hjq_mem : ∀ q : Fin m, jq q ∈ S_split := fun q ↦ by
    simp only [S_split, Finset.mem_filter, Finset.mem_range]
    have hin := hjq_in_block q
    have hoff := hoff_add q
    refine ⟨by dsimp only [jq]; omega, ?_, ?_⟩
    · dsimp only [jq]
      set r := (s.val + 1 + k - (off q + 1) % k) % k
      have hmod_lt : (off q + 1) % k < k := Nat.mod_lt _ hk
      have hadd : (off q + r + 1) % k = ((off q + 1) % k + r) % k := by
        rw [show off q + r + 1 =
          (off q + 1) + r by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hadd]
      have hr_eq : ((off q + 1) % k + (s.val + 1 + k - (off q + 1) % k) % k) % k =
          ((off q + 1) % k + (s.val + 1 + k - (off q + 1) % k)) % k := Nat.add_mod_mod _ _ _
      rw [hr_eq, show (off q + 1) % k + (s.val + 1 + k - (off q + 1) % k) = (s.val + 1) + k by
        omega, Nat.add_mod_right]
    · dsimp only [jq]
      by_cases hq0 : q.val = 0
      · have hoff0 : off q = 0 := by simp [off, hq0]
        rw [hoff0, zero_add]
        by_cases hk1 : k = 1
        · have : s.val = 0 := by have := s.isLt; omega
          omega
        · have h1m : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1m, show s.val + 1 + k - 1 = s.val + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt s.isLt]
      · have hlt0 : (⟨0, by omega⟩ : Fin m) < q := by change 0 < q.val; omega
        have hge := hoff_mono ⟨0, by omega⟩ q hlt0
        have hb0 : k < (block ⟨0, by omega⟩).length := by rw [hblock_len]; exact (hcnt _).1
        have := s.isLt
        omega
  have hjq_inj : Function.Injective jq := by
    intro q₁ q₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have h1 := hoff_mono q₁ q₂ hlt
      have h2 := hjq_in_block q₁
      dsimp only [jq] at heq; omega
    · have h1 := hoff_mono q₂ q₁ hgt
      have h2 := hjq_in_block q₂
      dsimp only [jq] at heq; omega
  have hsum_ge : ∑ q : Fin m,
      splitWeight depotLower (c.getD (jq q) depotLower) (c.getD (jq q + 1) depotLower) ≤
      ∑ j ∈ S_split, splitWeight depotLower (c.getD j depotLower) (c.getD (j + 1) depotLower) := by
    have hsub : Finset.univ.image jq ⊆ S_split := by
      intro j hj; obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hj; exact hjq_mem q
    have h_eq : ∑ j ∈ Finset.univ.image jq,
          splitWeight depotLower (c.getD j depotLower) (c.getD (j + 1) depotLower) =
        ∑ q : Fin m,
          splitWeight depotLower (c.getD (jq q) depotLower) (c.getD (jq q + 1) depotLower) :=
      Finset.sum_image (f := fun j ↦ splitWeight depotLower (c.getD j depotLower)
        (c.getD (j + 1) depotLower)) fun _ _ _ _ h ↦ hjq_inj h
    rw [← h_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ splitWeight_nonneg _ _ _
  have hcell_w : ∀ q : Fin m,
      (2 / U) * (∑ x ∈ Vq q, dist depotLower x) - 6 * karpD n ≤
      splitWeight depotLower (c.getD (jq q) depotLower) (c.getD (jq q + 1) depotLower) := by
    intro q
    set r := (s.val + 1 + k - (off q + 1) % k) % k
    have hr1 : r < (block q).length := by have := hjq_in_block q; omega
    have hr2 : r + 1 < (block q).length := hjq_in_block q
    have hu_eq : c.getD (jq q) depotLower = (block q).getD r depotLower := by
      dsimp only [jq, off]; rw [htour_eq]
      have h := getD_flatten_block (L := L) depotLower q.val (by omega) r
        (by rw [hL_get q.val (by omega)]; exact hr1)
      rwa [hL_get q.val (by omega)] at h
    have hv_eq : c.getD (jq q + 1) depotLower = (block q).getD (r + 1) depotLower := by
      dsimp only [jq, off]; rw [htour_eq, add_assoc]
      have h := getD_flatten_block (L := L) depotLower q.val (by omega) (r + 1)
        (by rw [hL_get q.val (by omega)]; exact hr2)
      rwa [hL_get q.val (by omega)] at h
    set u := c.getD (jq q) depotLower
    set v := c.getD (jq q + 1) depotLower
    have hu_mem : u ∈ Vq q := by
      have h1 : u ∈ block q := by
        rw [hu_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1, Option.getD_some]
        exact List.getElem_mem hr1
      exact ((isTSPTour_iff.mp (hblock_spec q).1).2 u).1 h1
    have hv_mem : v ∈ Vq q := by
      have h1 : v ∈ block q := by
        rw [hv_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2, Option.getD_some]
        exact List.getElem_mem hr2
      exact ((isTSPTour_iff.mp (hblock_spec q).1).2 v).1 h1
    have hpt : ∀ x ∈ Vq q, 2 * dist depotLower x - 6 * karpD n ≤ splitWeight depotLower u v := by
      intro x hx
      rw [splitWeight_eq]
      have hux := karpTour_dist_in_cell (Finset.mem_filter.mp hu_mem).2
        (Finset.mem_filter.mp hx).2
      have hvx := karpTour_dist_in_cell (Finset.mem_filter.mp hv_mem).2
        (Finset.mem_filter.mp hx).2
      have hdu : dist depotLower x ≤ dist depotLower u + 2 * karpD n :=
        (dist_triangle depotLower u x).trans (by linarith only [hux])
      have hdv : dist depotLower x ≤ dist depotLower v + 2 * karpD n :=
        (dist_triangle depotLower v x).trans (by linarith only [hvx])
      have huv : dist u v ≤ 2 * karpD n :=
        karpTour_dist_in_cell (Finset.mem_filter.mp hu_mem).2 (Finset.mem_filter.mp hv_mem).2
      linarith only [hdu, hdv, huv]
    have hsum_q := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at hsum_q
    have hcard_pos : (0 : ℝ) < ((Vq q).card : ℝ) := by
      have := (hcnt q).1; exact_mod_cast (by dsimp only [Vq]; omega : 0 < (Vq q).card)
    have hcard_le_U : ((Vq q).card : ℝ) ≤ U := (hcnt q).2
    have hdiv : (2 / ((Vq q).card : ℝ)) * (∑ x ∈ Vq q, dist depotLower x) - 6 * karpD n ≤
        splitWeight depotLower u v := by
      have h1 := (div_le_iff₀ hcard_pos).mpr (by linarith [hsum_q] :
        2 * (∑ x ∈ Vq q, dist depotLower x) - ((Vq q).card : ℝ) * (6 * karpD n) ≤
        splitWeight depotLower u v * ((Vq q).card : ℝ))
      have h2 : (2 * (∑ x ∈ Vq q, dist depotLower x) - ((Vq q).card : ℝ) * (6 * karpD n)) /
          ((Vq q).card : ℝ) =
          (2 / ((Vq q).card : ℝ)) * (∑ x ∈ Vq q, dist depotLower x) - 6 * karpD n := by
        field_simp [hcard_pos.ne']
      linarith
    have hmono : 2 / U ≤ 2 / ((Vq q).card : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hcard_pos hcard_le_U
    have hnn : 0 ≤ ∑ x ∈ Vq q, dist depotLower x := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    linarith [mul_le_mul_of_nonneg_right hmono hnn]
  have hsum_V : ∑ q : Fin m, ∑ x ∈ Vq q, dist depotLower x = ∑ x ∈ V, dist depotLower x := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) Vq :=
      fun q₁ _ q₂ _ hne ↦ by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        exact Set.disjoint_left.mp (karpRect_halfOpen_disjoint n
          (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : Finset.univ.biUnion Vq = V := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Vq, Finset.mem_filter]
      constructor
      · rintro ⟨_, hpV, _⟩; exact hpV
      · intro hpV
        obtain ⟨q, hq⟩ := (mem_openUnitSquare_iff_exists_karpRect n).mp (hV_open p hpV)
        exact ⟨q, hpV, hq⟩
    rw [← hunion, Finset.sum_biUnion hdisj]
  have hsum_cells := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hcell_w q
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hsum_V] at hsum_cells
  have h6r : (m : ℝ) * (6 * karpD n) = 6 * (karpR n : ℝ) := by
    dsimp only [m]; rw [karpD_eq]
    have hr_pos : (0 : ℝ) < (karpR n : ℝ) := Nat.cast_pos.mpr (karpR_pos n)
    push_cast; field_simp [hr_pos.ne']
  linarith only [hsum_ge, hsum_cells, h6r]

/-- Deterministic tour-cost and ITP splitting-pair bounds for Karp's grid tour. -/
theorem karpTour_cost_and_split_bounds {n k : ℕ} (hk : 1 ≤ k) {U : ℝ}
    {V : Finset Plane} (hV_open : ∀ p ∈ V, p ∈ openUnitSquare)
    (hcnt : ∀ q : Fin (karpR n * karpR n),
      k < (@Finset.filter Plane (· ∈ (karpRect n (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm q).2).halfOpen) (Classical.decPred _) V).card ∧
      ((@Finset.filter Plane (· ∈ (karpRect n (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm q).2).halfOpen) (Classical.decPred _) V).card : ℝ) ≤ U) :
    (∑ q : Fin (karpR n * karpR n),
        tspCost (@Finset.filter Plane (· ∈ (karpRect n (finProdFinEquiv.symm q).1
          (finProdFinEquiv.symm q).2).halfOpen) (Classical.decPred _) V)) - 2 * (karpR n : ℝ) ≤
      depotTourCost depotLower (karpTour n V) ∧
    depotTourCost depotLower (karpTour n V) ≤
      (∑ q : Fin (karpR n * karpR n),
        tspCost (@Finset.filter Plane (· ∈ (karpRect n (finProdFinEquiv.symm q).1
          (finProdFinEquiv.symm q).2).halfOpen) (Classical.decPred _) V)) +
        5 * (karpR n : ℝ) + 2004 ∧
    depotTourCost depotLower (karpTour n V) +
        (2 / U) * (∑ x ∈ V, dist depotLower x) - 6 * (karpR n : ℝ) ≤
      itpCost depotLower k (karpTour n V) := by
  have hc := karpTour_cost_bounds hk hV_open (fun q ↦ (hcnt q).1)
  exact ⟨hc.1, hc.2, karpTour_split_lower_bound hk hV_open hcnt⟩


end LowerBoundITPKarp

end Papers.arxiv_2109_06958
