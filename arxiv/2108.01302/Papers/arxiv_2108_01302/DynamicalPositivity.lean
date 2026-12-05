module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01302.IteratedFolnerStep

import Mathlib.Data.ZMod.Basic

/-!
# Positive-Limit Distinct-Shift Extraction and Finite-Group Counterexamples (Remark 2.3)

Formalization of Remark 2.3 (`\label{rem:PositiveLimitImpliesPositive}`) from Section 2 of
John T. Griesmer, *Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 236–242):

1. Finite-group counterexamples showing why `[Infinite G]` is required for both literal
   multiplier distinctness (`c_i • g_i`, `not_positiveLimitImpliesPositive_finite`) and full
   convolution-shift distinctness (`convShifts c g t`,
   `not_positiveLimitImpliesPositive_convShifts_finite`) on nontrivial finite groups (`G = ZMod 5`).
2. Sharp `[Infinite G]` extraction (`exists_dynamicalCorr_pos_of_iteratedFolnerLimit_pos`):
   when `G` is infinite and `1 ≤ m`, `0 < val` implies the existence of `g : Fin m → G` with
   `0 < L g` and all `m + 1` convolution shifts `convShifts c g t` mutually distinct.

## Main declarations

* `not_positiveLimitImpliesPositive_finite`
* `not_positiveLimitImpliesPositive_convShifts_finite`
* `exists_dynamicalCorr_pos_of_iteratedFolnerLimit_pos`

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex`:

* `\label{rem:PositiveLimitImpliesPositive}` (lines 236–242):
  `not_positiveLimitImpliesPositive_finite`,
  `not_positiveLimitImpliesPositive_convShifts_finite`,
  `exists_dynamicalCorr_pos_of_iteratedFolnerLimit_pos`.

## Formalization notes

* `\label{rem:PositiveLimitImpliesPositive}` (`BohrNhoodsGeneralDiffs.tex`, lines 236–242):
  The remark states without assuming `[Infinite G]` that `0 < I(t)` implies the existence of
  `g₁, ..., g_{d-1} ∈ G` with `0 < L(g₁, ..., g_{d-1}; t)` and mutually distinct `c_i • g_i`
  (or, under the shift-injective formulation of `Correspondence.lean`, injective `convShifts`).
  On a nontrivial finite group `G = ZMod 5`, both statements fail even when all standing
  hypotheses hold:
  1. For literal distinctness `i ↦ c i.castSucc • g i`, take `G = X = ZMod 5` with uniform
     probability measure, `m = 2`, `c = ![1, 1, 3]`, `f = fun _ ↦ ({0} : Set (ZMod 5)).indicator 1`,
     and `t = 0`: we have `L ![0, 0] 0 = 1 / 5 > 0` so `0 < I(0)`, whereas `0 < L g 0` forces
     `x + 3 • g 0 = 0 = x + 3 • g 1` for some `x`, hence `g 0 = g 1` and
     `c 0 • g 0 = c 1 • g 1` (`not_positiveLimitImpliesPositive_finite`).
  2. For `convShifts` injectivity, take `G = X = ZMod 5` with uniform probability measure,
     `m = 2`, `c = ![1, 2, 2]`, `f = fun _ ↦ ({0, 1} : Set (ZMod 5)).indicator 1`, and `t = 1`:
     we have `0 < I(1)` while no `g` has `0 < L(g; 1)` and injective `convShifts c g 1`
     (`not_positiveLimitImpliesPositive_convShifts_finite`).
  Assuming `[Infinite G]` yields the sharp extraction with injective `convShifts c g t`
  (`exists_dynamicalCorr_pos_of_iteratedFolnerLimit_pos`).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise symmDiff

namespace Papers.arxiv_2108_01302

/-! ### Remark 2.3: Finite-Group Counterexamples and Sharp `[Infinite G]` Extraction -/

section RemarkPositiveLimit

private lemma isFolnerSeq_const_univ {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] :
    IsFolnerSeq (fun _ : ℕ ↦ (Finset.univ : Finset G)) := by
  rw [isFolnerSeq_iff]
  refine ⟨fun _ ↦ Finset.univ_nonempty, fun g ↦ ?_⟩
  have hv : g +ᵥ (Set.univ : Set G) = Set.univ := by
    ext x; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_univ, true_and, iff_true]
    exact ⟨-g + x, add_neg_cancel_left g x⟩
  simp only [Finset.coe_univ, hv, symmDiff_self, Set.bot_eq_empty, Set.ncard_empty, Nat.cast_zero,
    zero_div]
  exact tendsto_const_nhds

private lemma iteratedFolnerLimit_const_univ_two {G : Type*} [AddCommGroup G] [Fintype G]
    (L : (Fin 2 → G) → ℝ) :
    IteratedFolnerLimit (fun _ : ℕ ↦ (Finset.univ : Finset G)) L
      (((Fintype.card G : ℝ)⁻¹) *
        ∑ g₀ : G, ((Fintype.card G : ℝ)⁻¹) * ∑ g₁ : G, L ![g₀, g₁]) := by
  rw [iteratedFolnerLimit_succ_iff]
  refine ⟨fun g₀ ↦ ((Fintype.card G : ℝ)⁻¹) * ∑ g₁ : G, L ![g₀, g₁], fun g₀ ↦ ?_,
    tendsto_const_nhds⟩
  rw [iteratedFolnerLimit_succ_iff]
  refine ⟨fun g₁ ↦ L ![g₀, g₁], fun g₁ ↦ ?_, tendsto_const_nhds⟩
  rw [iteratedFolnerLimit_zero_iff]; congr 1

private lemma vaddInvariantMeasure_uniform_zmod5 :
    @VAddInvariantMeasure (ZMod 5) (ZMod 5) _ ⊤ (((5 : ℝ≥0∞)⁻¹) • Measure.count) := by
  let _ : MeasurableSpace (ZMod 5) := ⊤
  refine ⟨fun g s _ ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul]; congr 1
  rw [Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  refine Finset.card_bij (fun x _ ↦ g + x)
    (fun x hx ↦ by simpa [Set.Finite.mem_toFinset, vadd_eq_add] using hx)
    (fun _ _ _ _ h ↦ add_left_cancel h) (fun y hy ↦ ⟨-g + y, ?_, add_neg_cancel_left g y⟩)
  rw [Set.Finite.mem_toFinset] at hy ⊢; change g + (-g + y) ∈ s; rwa [add_neg_cancel_left]

private lemma ergodicVAdd_uniform_zmod5 :
    @ErgodicVAdd (ZMod 5) (ZMod 5) _ ⊤ (((5 : ℝ≥0∞)⁻¹) • Measure.count) := by
  let _ : MeasurableSpace (ZMod 5) := ⊤
  let μ : Measure (ZMod 5) := ((5 : ℝ≥0∞)⁻¹) • Measure.count
  refine ⟨fun {s} _ hinv ↦ ?_⟩
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hs : s.Nonempty
  · right; rw [ae_eq_univ]
    rcases hs with ⟨x₀, hx₀⟩
    have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      have h0 : μ (s \ ((x - x₀) +ᵥ ·) ⁻¹' s) = 0 := (ae_eq_set.mp (hinv (x - x₀))).2
      by_contra hnot
      have hmem : x₀ ∈ s \ ((x - x₀) +ᵥ ·) ⁻¹' s := ⟨hx₀, by simpa [vadd_eq_add] using hnot⟩
      exact (lt_of_lt_of_le (by simp [μ] : (0 : ℝ≥0∞) < μ {x₀})
        (measure_mono (Set.singleton_subset_iff.mpr hmem))).ne' h0
    simp [hs_univ]
  · left; simp [Set.not_nonempty_iff_eq_empty.mp hs]

/-- **Finite-group counterexample for literal Remark 2.3 (multiplier distinctness `c_i • g_i`)**:
without `[Infinite G]`, all standing hypotheses and `0 < I(t)` do NOT imply the existence of
`g : Fin m → G` with `0 < dynamicalCorr μ c f g t` and injective `i ↦ c i.castSucc • g i`.
Witnessed on nontrivial `G = ZMod 5` with `m = 2`, `c = ![1, 1, 3]`, uniform probability
measure on `ZMod 5`, `f = fun _ ↦ ({0} : Set (ZMod 5)).indicator 1`, and `t = 0`. -/
theorem not_positiveLimitImpliesPositive_finite :
    ¬ ∀ {G : Type} [AddCommGroup G] [Countable G]
        {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        [AddAction G X] [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
        {m : ℕ}, 2 ≤ m → ∀ (c : Fin (m + 1) → ℤ),
        (AddMonoid.exponent G : ℤ) ∣ ∑ i, c i →
        (∀ i, (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex) →
        (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) : G →+ G).range.FiniteIndex →
        ∀ (f : Fin (m + 1) → X → ℝ), (∀ i, Measurable (f i)) →
        (∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) →
        ∀ {F : ℕ → Finset G}, IsFolnerSeq F → ∀ (t : G) (val : ℝ),
        IteratedFolnerLimit F (fun g ↦ dynamicalCorr μ c f g t) val →
        0 < val →
        ∃ g : Fin m → G, 0 < dynamicalCorr μ c f g t ∧
          Function.Injective (fun i : Fin m ↦ c i.castSucc • g i) := by
  intro hall
  let _ : MeasurableSpace (ZMod 5) := ⊤
  have _ : MeasurableSingletonClass (ZMod 5) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableConstVAdd (ZMod 5) (ZMod 5) := ⟨fun _ _ _ ↦ trivial⟩
  let μ : Measure (ZMod 5) := ((5 : ℝ≥0∞)⁻¹) • Measure.count
  have _ : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.count_univ, ENNReal.inv_mul_cancel]⟩
  have _ : VAddInvariantMeasure (ZMod 5) (ZMod 5) μ := vaddInvariantMeasure_uniform_zmod5
  have _ : ErgodicVAdd (ZMod 5) (ZMod 5) μ := ergodicVAdd_uniform_zmod5
  let c : Fin 3 → ℤ := ![1, 1, 3]
  let A : Set (ZMod 5) := {0}
  let f : Fin 3 → ZMod 5 → ℝ := fun _ ↦ A.indicator (1 : ZMod 5 → ℝ)
  have hdiv : (AddMonoid.exponent (ZMod 5) : ℤ) ∣ ∑ i : Fin 3, c i := by
    rw [show ∑ i : Fin 3, c i = ((5 : ℕ) : ℤ) by decide]
    exact_mod_cast AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr (by decide)
  have hf_Icc : ∀ (i : Fin 3) (x : ZMod 5), f i x ∈ Set.Icc (0 : ℝ) 1 := fun _ x ↦ by
    by_cases hx : x ∈ A <;> simp [f, hx]
  let val : ℝ := ((Fintype.card (ZMod 5) : ℝ)⁻¹) *
    ∑ g₀ : ZMod 5, ((Fintype.card (ZMod 5) : ℝ)⁻¹) *
      ∑ g₁ : ZMod 5, dynamicalCorr μ c f ![g₀, g₁] 0
  have hint_eq : ∀ φ : ZMod 5 → ℝ, ∫ x, φ x ∂μ = (5 : ℝ)⁻¹ * ∑ x : ZMod 5, φ x := fun φ ↦ by
    rw [integral_smul_measure, integral_fintype (Integrable.of_finite),
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    simp [Measure.real]
  have hterm00_pos : 0 < dynamicalCorr μ c f (![0, 0] : Fin 2 → ZMod 5) (0 : ZMod 5) := by
    rw [dynamicalCorr_def, hint_eq]
    refine mul_pos (by norm_num) (Finset.sum_pos' (fun x _ ↦
      mul_nonneg (hf_Icc (Fin.last 2) _).1 (Finset.prod_nonneg fun j _ ↦ (hf_Icc j.castSucc _).1))
      ⟨(0 : ZMod 5), Finset.mem_univ _, ?_⟩)
    rw [Fin.prod_univ_two, Fin.sum_univ_two]
    have ha0 : (c (Fin.last 2) • (![0, 0] : Fin 2 → ZMod 5) 0) +ᵥ (0 : ZMod 5) = 0 := by decide
    have ha1 : (c (Fin.last 2) • (![0, 0] : Fin 2 → ZMod 5) 1) +ᵥ (0 : ZMod 5) = 0 := by decide
    have ha2 : ((0 : ZMod 5) - (c (0 : Fin 2).castSucc • (![0, 0] : Fin 2 → ZMod 5) 0 +
        c (1 : Fin 2).castSucc • (![0, 0] : Fin 2 → ZMod 5) 1)) +ᵥ (0 : ZMod 5) = 0 := by decide
    change 0 < f (Fin.last 2) _ * (f (0 : Fin 2).castSucc _ * f (1 : Fin 2).castSucc _)
    rw [ha0, ha1, ha2]; simp [f, A]
  have hval_pos : 0 < val := by
    dsimp only [val]
    refine mul_pos (by norm_num) (Finset.sum_pos' (fun g₀ _ ↦ mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun g₁ _ ↦ dynamicalCorr_nonneg μ c (fun i x ↦ (hf_Icc i x).1) _ _))
      ⟨(0 : ZMod 5), Finset.mem_univ _, mul_pos (by norm_num) (Finset.sum_pos'
        (fun g₁ _ ↦ dynamicalCorr_nonneg μ c (fun i x ↦ (hf_Icc i x).1) _ _)
        ⟨(0 : ZMod 5), Finset.mem_univ _, hterm00_pos⟩)⟩)
  obtain ⟨g, hg_pos, hg_inj⟩ := hall (G := ZMod 5) (X := ZMod 5) μ (m := 2) (by omega) c hdiv
    (fun _ ↦ inferInstance) inferInstance f (fun _ _ _ ↦ trivial) hf_Icc
    isFolnerSeq_const_univ 0 val (iteratedFolnerLimit_const_univ_two _) hval_pos
  rw [dynamicalCorr_def, hint_eq] at hg_pos
  have hsum_pos : 0 < ∑ x : ZMod 5, f (Fin.last 2) ((0 - ∑ j : Fin 2, c j.castSucc • g j) +ᵥ x) *
      ∏ j : Fin 2, f j.castSucc ((c (Fin.last 2) • g j) +ᵥ x) :=
    pos_of_mul_pos_right hg_pos (by norm_num)
  have hex_x : ∃ x : ZMod 5, 0 < f (Fin.last 2) ((0 - ∑ j : Fin 2, c j.castSucc • g j) +ᵥ x) *
      ∏ j : Fin 2, f j.castSucc ((c (Fin.last 2) • g j) +ᵥ x) := by
    by_contra hno; push Not at hno
    linarith [Finset.sum_nonpos (s := Finset.univ) fun x _ ↦ hno x]
  rcases hex_x with ⟨x, hx_pos⟩
  have hmemA : ∀ j : Fin 2, (c (Fin.last 2) • g j) +ᵥ x ∈ A := fun j ↦ by
    by_contra hnot
    have h1 : f j.castSucc ((c (Fin.last 2) • g j) +ᵥ x) = 0 :=
      Set.indicator_of_notMem hnot _
    have hzero : f (Fin.last 2) ((0 - ∑ j : Fin 2, c j.castSucc • g j) +ᵥ x) *
        ∏ j : Fin 2, f j.castSucc ((c (Fin.last 2) • g j) +ᵥ x) = 0 := by
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h1, mul_zero]
    linarith
  have h0 : x + 3 • g 0 = 0 := by
    have h := hmemA 0
    simp only [A, Set.mem_singleton_iff, vadd_eq_add, c, Fin.last] at h
    rwa [add_comm] at h
  have h1 : x + 3 • g 1 = 0 := by
    have h := hmemA 1
    simp only [A, Set.mem_singleton_iff, vadd_eq_add, c, Fin.last] at h
    rwa [add_comm] at h
  have hg_eq : g 0 = g 1 := by
    have hmul : (3 : ZMod 5) * g 0 = (3 : ZMod 5) * g 1 := by
      have h30 : (3 : ZMod 5) * g 0 = -x :=
        eq_neg_of_add_eq_zero_right (by simpa [zsmul_eq_mul] using h0)
      have h31 : (3 : ZMod 5) * g 1 = -x :=
        eq_neg_of_add_eq_zero_right (by simpa [zsmul_eq_mul] using h1)
      exact h30.trans h31.symm
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    calc g 0 = ((2 : ZMod 5) * 3) * g 0 := by rw [h23, one_mul]
      _ = (2 : ZMod 5) * ((3 : ZMod 5) * g 0) := by rw [mul_assoc]
      _ = (2 : ZMod 5) * ((3 : ZMod 5) * g 1) := by rw [hmul]
      _ = ((2 : ZMod 5) * 3) * g 1 := by rw [mul_assoc]
      _ = g 1 := by rw [h23, one_mul]
  have hcmul_eq : c (0 : Fin 2).castSucc • g 0 = c (1 : Fin 2).castSucc • g 1 := by
    simp only [c, Fin.castSucc_zero, Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_zsmul, hg_eq]
  exact absurd (hg_inj hcmul_eq) (by decide)

/-- **Finite-group counterexample for Remark 2.3 (`convShifts` injectivity)**:
on `G = ZMod 5`, `m = 2`, `c = ![1, 2, 2]`, uniform probability measure on `ZMod 5`,
and `f = fun _ ↦ ({0, 1} : Set (ZMod 5)).indicator 1`, all standing hypotheses hold and
`0 < I(1)`, yet NO `g : Fin 2 → ZMod 5` satisfies `0 < dynamicalCorr μ c f g 1` and
`Function.Injective (convShifts c g 1)`. -/
theorem not_positiveLimitImpliesPositive_convShifts_finite :
    ¬ ∀ {G : Type} [AddCommGroup G] [Countable G]
        {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        [AddAction G X] [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
        {m : ℕ}, 2 ≤ m → ∀ (c : Fin (m + 1) → ℤ),
        (AddMonoid.exponent G : ℤ) ∣ ∑ i, c i →
        (∀ i, (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex) →
        (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) : G →+ G).range.FiniteIndex →
        ∀ (f : Fin (m + 1) → X → ℝ), (∀ i, Measurable (f i)) →
        (∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) →
        ∀ {F : ℕ → Finset G}, IsFolnerSeq F → ∀ (t : G) (val : ℝ),
        IteratedFolnerLimit F (fun g ↦ dynamicalCorr μ c f g t) val →
        0 < val →
        ∃ g : Fin m → G, 0 < dynamicalCorr μ c f g t ∧
          Function.Injective (convShifts c g t) := by
  intro hall
  let _ : MeasurableSpace (ZMod 5) := ⊤
  have _ : MeasurableSingletonClass (ZMod 5) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableConstVAdd (ZMod 5) (ZMod 5) := ⟨fun _ _ _ ↦ trivial⟩
  let μ : Measure (ZMod 5) := ((5 : ℝ≥0∞)⁻¹) • Measure.count
  have _ : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.count_univ, ENNReal.inv_mul_cancel]⟩
  have _ : VAddInvariantMeasure (ZMod 5) (ZMod 5) μ := vaddInvariantMeasure_uniform_zmod5
  have _ : ErgodicVAdd (ZMod 5) (ZMod 5) μ := ergodicVAdd_uniform_zmod5
  let c : Fin 3 → ℤ := ![1, 2, 2]
  let A : Set (ZMod 5) := {0, 1}
  let f : Fin 3 → ZMod 5 → ℝ := fun _ ↦ A.indicator (1 : ZMod 5 → ℝ)
  have hdiv : (AddMonoid.exponent (ZMod 5) : ℤ) ∣ ∑ i : Fin 3, c i := by
    rw [show ∑ i : Fin 3, c i = ((5 : ℕ) : ℤ) by decide]
    exact_mod_cast AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr (by decide)
  have hf_Icc : ∀ (i : Fin 3) (x : ZMod 5), f i x ∈ Set.Icc (0 : ℝ) 1 := fun _ x ↦ by
    by_cases hx : x ∈ A <;> simp [f, hx]
  let val : ℝ := ((Fintype.card (ZMod 5) : ℝ)⁻¹) *
    ∑ g₀ : ZMod 5, ((Fintype.card (ZMod 5) : ℝ)⁻¹) *
      ∑ g₁ : ZMod 5, dynamicalCorr μ c f ![g₀, g₁] 1
  have hint_eq : ∀ φ : ZMod 5 → ℝ, ∫ x, φ x ∂μ = (5 : ℝ)⁻¹ * ∑ x : ZMod 5, φ x := fun φ ↦ by
    rw [integral_smul_measure, integral_fintype (Integrable.of_finite),
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    simp [Measure.real]
  have hterm11_pos : 0 < dynamicalCorr μ c f (![1, 1] : Fin 2 → ZMod 5) (1 : ZMod 5) := by
    rw [dynamicalCorr_def, hint_eq]
    refine mul_pos (by norm_num) (Finset.sum_pos' (fun x _ ↦
      mul_nonneg (hf_Icc (Fin.last 2) _).1 (Finset.prod_nonneg fun j _ ↦ (hf_Icc j.castSucc _).1))
      ⟨(3 : ZMod 5), Finset.mem_univ _, ?_⟩)
    rw [Fin.prod_univ_two, Fin.sum_univ_two]
    have ha0 : (c (Fin.last 2) • (![1, 1] : Fin 2 → ZMod 5) 0) +ᵥ (3 : ZMod 5) = 0 := by decide
    have ha1 : (c (Fin.last 2) • (![1, 1] : Fin 2 → ZMod 5) 1) +ᵥ (3 : ZMod 5) = 0 := by decide
    have ha2 : ((1 : ZMod 5) - (c (0 : Fin 2).castSucc • (![1, 1] : Fin 2 → ZMod 5) 0 +
        c (1 : Fin 2).castSucc • (![1, 1] : Fin 2 → ZMod 5) 1)) +ᵥ (3 : ZMod 5) = 1 := by decide
    change 0 < f (Fin.last 2) _ * (f (0 : Fin 2).castSucc _ * f (1 : Fin 2).castSucc _)
    rw [ha0, ha1, ha2]; simp [f, A]
  have hval_pos : 0 < val := by
    dsimp only [val]
    refine mul_pos (by norm_num) (Finset.sum_pos' (fun g₀ _ ↦ mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun g₁ _ ↦ dynamicalCorr_nonneg μ c (fun i x ↦ (hf_Icc i x).1) _ _))
      ⟨(1 : ZMod 5), Finset.mem_univ _, mul_pos (by norm_num) (Finset.sum_pos'
        (fun g₁ _ ↦ dynamicalCorr_nonneg μ c (fun i x ↦ (hf_Icc i x).1) _ _)
        ⟨(1 : ZMod 5), Finset.mem_univ _, hterm11_pos⟩)⟩)
  obtain ⟨g, hg_pos, hg_inj⟩ := hall (G := ZMod 5) (X := ZMod 5) μ (m := 2) (by omega) c hdiv
    (fun _ ↦ inferInstance) inferInstance f (fun _ _ _ ↦ trivial) hf_Icc
    isFolnerSeq_const_univ 1 val (iteratedFolnerLimit_const_univ_two _) hval_pos
  rw [dynamicalCorr_def, hint_eq] at hg_pos
  have hsum_pos : 0 < ∑ x : ZMod 5, f (Fin.last 2) ((1 - ∑ j : Fin 2, c j.castSucc • g j) +ᵥ x) *
      ∏ j : Fin 2, f j.castSucc ((c (Fin.last 2) • g j) +ᵥ x) :=
    pos_of_mul_pos_right hg_pos (by norm_num)
  have hex_x : ∃ x : ZMod 5, 0 < f (Fin.last 2) ((1 - ∑ j : Fin 2, c j.castSucc • g j) +ᵥ x) *
      ∏ j : Fin 2, f j.castSucc ((c (Fin.last 2) • g j) +ᵥ x) := by
    by_contra hno; push Not at hno
    linarith [Finset.sum_nonpos (s := Finset.univ) fun x _ ↦ hno x]
  rcases hex_x with ⟨x, hx_pos⟩
  have hmemA : ∀ i : Fin 3, x + convShifts c g 1 i ∈ A := fun i ↦ by
    by_contra hnot
    have hzero : f (Fin.last 2) ((1 - ∑ j : Fin 2, c j.castSucc • g j) +ᵥ x) *
        ∏ j : Fin 2, f j.castSucc ((c (Fin.last 2) • g j) +ᵥ x) = 0 := by
      induction i using Fin.lastCases with
      | last =>
        rw [convShifts_last] at hnot
        have h1 : f (Fin.last 2) ((1 - ∑ j : Fin 2, c j.castSucc • g j) +ᵥ x) = 0 := by
          rw [vadd_eq_add, add_comm]; exact Set.indicator_of_notMem hnot _
        rw [h1, zero_mul]
      | cast j =>
        rw [convShifts_castSucc] at hnot
        have h1 : f j.castSucc ((c (Fin.last 2) • g j) +ᵥ x) = 0 := by
          rw [vadd_eq_add, add_comm]; exact Set.indicator_of_notMem hnot _
        rw [Finset.prod_eq_zero (Finset.mem_univ j) h1, mul_zero]
    linarith
  have hinj' : Function.Injective (fun i : Fin 3 ↦ x + convShifts c g 1 i) :=
    (add_right_injective x).comp hg_inj
  have hcard : (Finset.univ : Finset (Fin 3)).card ≤ ({0, 1} : Finset (ZMod 5)).card :=
    Finset.card_le_card_of_injOn (fun i ↦ x + convShifts c g 1 i)
      (fun i _ ↦ by simpa [A] using hmemA i) (fun _ _ _ _ h ↦ hinj' h)
  revert hcard; decide

private lemma infinite_quotient_ker_zsmul {G : Type*} [AddCommGroup G] [Infinite G] {k : ℤ}
    (hk : (zsmulAddGroupHom k : G →+ G).range.FiniteIndex) :
    Infinite (G ⧸ (zsmulAddGroupHom k : G →+ G).ker) := by
  let φ : G →+ G := zsmulAddGroupHom k
  have _ : φ.range.FiniteIndex := hk
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have _ : Finite φ.range :=
    Finite.of_equiv (G ⧸ φ.ker) (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have _ : Finite (G ⧸ φ.range) := AddSubgroup.finite_quotient_of_finiteIndex
  have huniv_fin : (Set.univ : Set G).Finite := by
    have hcov : (Set.univ : Set G) =
        ⋃ q : G ⧸ φ.range, (QuotientAddGroup.mk : G → G ⧸ φ.range) ⁻¹' {q} := by ext g; simp
    rw [hcov]
    refine Set.finite_iUnion fun q ↦ ?_
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine (Set.finite_range (fun h : φ.range ↦ r + h.1)).subset fun g hg ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq] at hg
    have hmem : -r + g ∈ φ.range := by
      have := φ.range.neg_mem hg; rwa [neg_add_rev, neg_neg] at this
    exact ⟨⟨-r + g, hmem⟩, add_neg_cancel_left r g⟩
  have _ : Finite G := Set.finite_univ_iff.mp huniv_fin
  exact not_finite G

private lemma preimage_singleton_subset_coset_ker {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (y : G) :
    ∃ a : G, ∀ g : G, φ g = y → g ∈ a +ᵥ (φ.ker : Set G) := by
  by_cases h : ∃ a : G, φ a = y
  · rcases h with ⟨a, ha⟩
    refine ⟨a, fun g hg ↦ ⟨g - a, ?_, ?_⟩⟩
    · change φ (g - a) = 0; rw [map_sub, hg, ha, sub_self]
    · change a +ᵥ (g - a) = g; rw [vadd_eq_add]; abel
  · exact ⟨0, fun g hg ↦ absurd ⟨g, hg⟩ h⟩

private lemma tendsto_finset_sum_zero_real {ι : Type*} (s : Finset ι) {u : ι → ℕ → ℝ}
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, u i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma exists_not_mem_finset_cosets_pos {G : Type*} [AddCommGroup G]
    {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    {u : G → ℝ} (hu : ∀ g, u g ∈ Set.Icc (0 : ℝ) 1)
    {val : ℝ} (hlim : Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n, u g) atTop (𝓝 val))
    (hpos : 0 < val)
    {ι : Type*} [Finite ι] (H : ι → AddSubgroup G) (hH : ∀ i, Infinite (G ⧸ H i)) (a : ι → G) :
    ∃ g : G, 0 < u g ∧ ∀ i : ι, g ∉ a i +ᵥ (H i : Set G) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let bad : Set G := ⋃ i : ι, a i +ᵥ (H i : Set G)
  have hbad_zero : Tendsto
      (fun n ↦ ((((F n : Set G) ∩ bad).ncard : ℝ) / ((F n).card : ℝ))) atTop (𝓝 0) := by
    have hsum_zero : Tendsto
        (fun n ↦ ∑ i : ι, ((((F n : Set G) ∩ (a i +ᵥ (H i : Set G))).ncard : ℝ) /
          ((F n).card : ℝ))) atTop (𝓝 0) :=
      tendsto_finset_sum_zero_real Finset.univ fun i _ ↦
        have _ := hH i
        tendsto_folner_coset_zero_of_infiniteIndex hF (H i) (a i)
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hsum_zero
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [show (F n : Set G) ∩ bad = ⋃ i : ι, ((F n : Set G) ∩ (a i +ᵥ (H i : Set G))) by
      simp [bad, Set.inter_iUnion]]
    have hcard : (⋃ i : ι, ((F n : Set G) ∩ (a i +ᵥ (H i : Set G)))).ncard ≤
        ∑ i : ι, ((F n : Set G) ∩ (a i +ᵥ (H i : Set G))).ncard := by
      rw [show (⋃ i : ι, ((F n : Set G) ∩ (a i +ᵥ (H i : Set G)))) =
        ⋃ i ∈ (Finset.univ : Finset ι), ((F n : Set G) ∩ (a i +ᵥ (H i : Set G))) by simp]
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hx]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    exact_mod_cast hcard
  by_contra hall; push Not at hall
  have hle : ∀ n : ℕ, (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n, u g ≤
      ((((F n : Set G) ∩ bad).ncard : ℝ) / ((F n).card : ℝ)) := fun n ↦ by
    let Bn : Finset G := (F n).filter (fun g ↦ g ∈ bad)
    have hBn_eq : (F n : Set G) ∩ bad = (Bn : Set G) := by ext g; simp [Bn]
    rw [hBn_eq, Set.ncard_coe_finset, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [← Finset.sum_filter_add_sum_filter_not (F n) (fun g ↦ g ∈ bad)]
    have houtside : ∑ g ∈ (F n).filter (fun g ↦ ¬ g ∈ bad), u g = 0 :=
      Finset.sum_eq_zero fun g hg ↦ le_antisymm (not_lt.mp fun hlt ↦ by
        obtain ⟨i, hi⟩ := hall g hlt
        exact (Finset.mem_filter.mp hg).2 (Set.mem_iUnion.mpr ⟨i, hi⟩)) (hu g).1
    rw [houtside, add_zero]
    exact (Finset.sum_le_sum fun g _ ↦ (hu g).2).trans_eq (by simp [Bn])
  linarith [le_of_tendsto_of_tendsto hlim hbad_zero (Eventually.of_forall hle)]

private lemma iteratedFolnerLimit_mem_Icc {G : Type*} [AddCommGroup G]
    {F : ℕ → Finset G} (hF : IsFolnerSeq F) {m : ℕ} {L : (Fin m → G) → ℝ} {val : ℝ}
    (hL : ∀ g, L g ∈ Set.Icc (0 : ℝ) 1) (hlim : IteratedFolnerLimit F L val) :
    val ∈ Set.Icc (0 : ℝ) 1 := by
  induction m generalizing val with
  | zero => rw [iteratedFolnerLimit_zero_iff] at hlim; exact hlim ▸ hL Fin.elim0
  | succ k ih =>
    rw [iteratedFolnerLimit_succ_iff] at hlim
    rcases hlim with ⟨L_tail, hL_tail, ht⟩
    have htail : ∀ g₀, L_tail g₀ ∈ Set.Icc (0 : ℝ) 1 :=
      fun g₀ ↦ ih (fun g' ↦ hL (Fin.cons g₀ g')) (hL_tail g₀)
    refine ⟨ge_of_tendsto' ht fun n ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun g₀ _ ↦ (htail g₀).1),
      le_of_tendsto' ht fun n ↦ ?_⟩
    have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.card_pos n)
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g₀ _ ↦ (htail g₀).2)
      (inv_nonneg.mpr hpos.le)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne'])

private lemma exists_prefix_distinct_zsmul {G : Type*} [AddCommGroup G] [Infinite G]
    {F : ℕ → Finset G} (hF : IsFolnerSeq F) {c_end : ℤ}
    (hc_end : (zsmulAddGroupHom c_end : G →+ G).range.FiniteIndex) :
    ∀ (n : ℕ) (L : (Fin (n + 1) → G) → ℝ),
      (∀ g, L g ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (val : ℝ), IteratedFolnerLimit F L val → 0 < val →
      ∀ (prev : Finset G),
        ∃ (g_init : Fin n → G) (val' : ℝ),
          0 < val' ∧
          (∀ i : Fin n, ∀ p ∈ prev, c_end • g_init i ≠ c_end • p) ∧
          Function.Injective (fun i : Fin n ↦ c_end • g_init i) ∧
          Tendsto (fun N ↦ (((F N).card : ℝ)⁻¹) * ∑ x ∈ F N, L (Fin.snoc g_init x))
            atTop (𝓝 val') := by
  intro n
  induction n with
  | zero =>
    intro L _ val hlim hpos _
    rw [iteratedFolnerLimit_succ_iff] at hlim
    rcases hlim with ⟨L_tail, hL_tail, ht⟩
    refine ⟨Fin.elim0, val, hpos, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    refine ht.congr fun N ↦ congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [← (iteratedFolnerLimit_zero_iff).mp (hL_tail x)]
    refine congrArg L (funext fun i ↦ ?_)
    fin_cases i
    change Fin.cons (α := fun _ ↦ G) x Fin.elim0 0 =
      Fin.snoc (α := fun _ ↦ G) Fin.elim0 x (Fin.last 0)
    rw [Fin.cons_zero, Fin.snoc_last]
  | succ k ih =>
    intro L hL val hlim hpos prev
    rw [iteratedFolnerLimit_succ_iff] at hlim
    rcases hlim with ⟨L_tail, hL_tail, ht⟩
    have htail_Icc : ∀ g₀, L_tail g₀ ∈ Set.Icc (0 : ℝ) 1 :=
      fun g₀ ↦ iteratedFolnerLimit_mem_Icc hF (fun g' ↦ hL (Fin.cons g₀ g')) (hL_tail g₀)
    have hinf_ker := infinite_quotient_ker_zsmul (G := G) hc_end
    obtain ⟨g₀, hg₀_pos, hg₀_avoid⟩ := exists_not_mem_finset_cosets_pos hF htail_Icc ht hpos
      (ι := prev) (fun _ ↦ (zsmulAddGroupHom c_end : G →+ G).ker) (fun _ ↦ hinf_ker)
      (fun p ↦ p.1)
    have hg₀_ne : ∀ p ∈ prev, c_end • g₀ ≠ c_end • p := fun p hp heq ↦ by
      refine hg₀_avoid ⟨p, hp⟩ ⟨g₀ - p, ?_, ?_⟩
      · change c_end • (g₀ - p) = 0; rw [smul_sub, heq, sub_self]
      · change p +ᵥ (g₀ - p) = g₀; rw [vadd_eq_add]; abel
    classical
    obtain ⟨g_rest, val', hval'_pos, hrest_avoid, hrest_inj, hrest_lim⟩ :=
      ih (fun g' ↦ L (Fin.cons g₀ g')) (fun g' ↦ hL (Fin.cons g₀ g')) (L_tail g₀) (hL_tail g₀)
        hg₀_pos (insert g₀ prev)
    refine ⟨Fin.cons g₀ g_rest, val', hval'_pos, ?_, ?_, ?_⟩
    · intro i p hp
      refine Fin.cases (hg₀_ne p hp) (fun j ↦ hrest_avoid j p (Finset.mem_insert_of_mem hp)) i
    · intro i₁ i₂ heq
      induction i₁ using Fin.cases with
      | zero => induction i₂ using Fin.cases with
        | zero => rfl
        | succ j₂ => exact absurd heq.symm (hrest_avoid j₂ g₀ (Finset.mem_insert_self g₀ prev))
      | succ j₁ => induction i₂ using Fin.cases with
        | zero => exact absurd heq (hrest_avoid j₁ g₀ (Finset.mem_insert_self g₀ prev))
        | succ j₂ => exact congrArg Fin.succ (hrest_inj heq)
    · exact hrest_lim.congr fun N ↦ congrArg _ (Finset.sum_congr rfl fun x _ ↦
        congrArg L (Fin.cons_snoc_eq_snoc_cons g₀ g_rest x))

/-- **Sharp Remark 2.3 (`\label{rem:PositiveLimitImpliesPositive}`)**: on an infinite abelian
group `G`, if `1 ≤ m`, every `c i • G` and `(c (m - 1) + c m) • G` have finite index in `G`,
`F` is a Følner sequence, and `L : (Fin m → G) → [0, 1]` has iterated Følner limit `val > 0`,
then there exists `g : Fin m → G` with `0 < L g` and all `m + 1` shifts `convShifts c g t`
mutually distinct. -/
theorem exists_dynamicalCorr_pos_of_iteratedFolnerLimit_pos {G : Type*} [AddCommGroup G]
    [Infinite G] {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℤ}
    (hc_fin : ∀ i : Fin (m + 1), (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex)
    (hc_pair : (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) :
      G →+ G).range.FiniteIndex)
    {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    {L : (Fin m → G) → ℝ} (hL_Icc : ∀ g, L g ∈ Set.Icc (0 : ℝ) 1)
    {t : G} {val : ℝ} (hlim : IteratedFolnerLimit F L val) (hpos : 0 < val) :
    ∃ g : Fin m → G, 0 < L g ∧ Function.Injective (convShifts c g t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let c_end : ℤ := c (Fin.last (k + 1))
  let c_pen : ℤ := c (Fin.last k).castSucc
  have hc_end : (zsmulAddGroupHom c_end : G →+ G).range.FiniteIndex := hc_fin (Fin.last (k + 1))
  have hc_pen : (zsmulAddGroupHom c_pen : G →+ G).range.FiniteIndex :=
    hc_fin (Fin.last k).castSucc
  have hc_sum : (zsmulAddGroupHom (c_pen + c_end) : G →+ G).range.FiniteIndex := hc_pair
  obtain ⟨g_init, val', hval'_pos, -, hinit_inj, hlast_lim⟩ :=
    exists_prefix_distinct_zsmul hF hc_end k L hL_Icc val hlim hpos ∅
  let S : G := t - ∑ j : Fin k, c j.castSucc.castSucc • g_init j
  choose a_pen ha_pen using fun j : Fin k ↦
    preimage_singleton_subset_coset_ker (zsmulAddGroupHom c_pen) (S - c_end • g_init j)
  obtain ⟨a_sum, ha_sum⟩ :=
    preimage_singleton_subset_coset_ker (zsmulAddGroupHom (c_pen + c_end)) S
  let ι := Fin k ⊕ Fin k ⊕ Unit
  let H : ι → AddSubgroup G
    | Sum.inl _ => (zsmulAddGroupHom c_end : G →+ G).ker
    | Sum.inr (Sum.inl _) => (zsmulAddGroupHom c_pen : G →+ G).ker
    | Sum.inr (Sum.inr _) => (zsmulAddGroupHom (c_pen + c_end) : G →+ G).ker
  let a : ι → G
    | Sum.inl j => g_init j
    | Sum.inr (Sum.inl j) => a_pen j
    | Sum.inr (Sum.inr _) => a_sum
  have hH_inf : ∀ idx : ι, Infinite (G ⧸ H idx)
    | Sum.inl _ => infinite_quotient_ker_zsmul hc_end
    | Sum.inr (Sum.inl _) => infinite_quotient_ker_zsmul hc_pen
    | Sum.inr (Sum.inr _) => infinite_quotient_ker_zsmul hc_sum
  obtain ⟨g_last, hg_last_pos, hg_last_avoid⟩ :=
    exists_not_mem_finset_cosets_pos hF (fun x ↦ hL_Icc (Fin.snoc g_init x))
      hlast_lim hval'_pos H hH_inf a
  let g : Fin (k + 1) → G := Fin.snoc g_init g_last
  refine ⟨g, hg_last_pos, ?_⟩
  have hlast_eq : convShifts c g t (Fin.last (k + 1)) = S - c_pen • g_last := by
    rw [convShifts_last, Fin.sum_univ_castSucc]
    simp only [g, Fin.snoc_castSucc, Fin.snoc_last, S, c_pen]; abel
  have hne_end : ∀ j : Fin k, c_end • g_last ≠ c_end • g_init j := fun j heq ↦ by
    refine hg_last_avoid (Sum.inl j) ⟨g_last - g_init j, ?_, ?_⟩
    · change c_end • (g_last - g_init j) = 0; rw [smul_sub, heq, sub_self]
    · change g_init j +ᵥ (g_last - g_init j) = g_last; rw [vadd_eq_add]; abel
  have hne_pen : ∀ j : Fin k, S - c_pen • g_last ≠ c_end • g_init j := fun j heq ↦
    hg_last_avoid (Sum.inr (Sum.inl j)) (ha_pen j g_last (by
      change c_pen • g_last = S - c_end • g_init j; rw [← heq]; abel))
  have hne_sum : S - c_pen • g_last ≠ c_end • g_last := fun heq ↦
    hg_last_avoid (Sum.inr (Sum.inr ())) (ha_sum g_last (by
      change (c_pen + c_end) • g_last = S; rw [add_smul, ← heq]; abel))
  have hcast_inj : Function.Injective (fun i : Fin (k + 1) ↦ c_end • g i) := by
    intro i₁ i₂ heq
    induction i₁ using Fin.lastCases with
    | last => induction i₂ using Fin.lastCases with
      | last => rfl
      | cast j₂ =>
        simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at heq; exact absurd heq (hne_end j₂)
    | cast j₁ => induction i₂ using Fin.lastCases with
      | last =>
        simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at heq; exact absurd heq.symm (hne_end j₁)
      | cast j₂ =>
        simp only [g, Fin.snoc_castSucc] at heq; exact congrArg Fin.castSucc (hinit_inj heq)
  intro i₁ i₂ heq
  induction i₁ using Fin.lastCases with
  | last => induction i₂ using Fin.lastCases with
    | last => rfl
    | cast j₂ =>
      rw [hlast_eq, convShifts_castSucc] at heq
      induction j₂ using Fin.lastCases with
      | last => simp only [g, Fin.snoc_last] at heq; exact absurd heq hne_sum
      | cast r₂ => simp only [g, Fin.snoc_castSucc] at heq; exact absurd heq (hne_pen r₂)
  | cast j₁ => induction i₂ using Fin.lastCases with
    | last =>
      rw [hlast_eq, convShifts_castSucc] at heq
      induction j₁ using Fin.lastCases with
      | last => simp only [g, Fin.snoc_last] at heq; exact absurd heq.symm hne_sum
      | cast r₁ => simp only [g, Fin.snoc_castSucc] at heq; exact absurd heq.symm (hne_pen r₁)
    | cast j₂ =>
      rw [convShifts_castSucc, convShifts_castSucc] at heq
      exact congrArg Fin.castSucc (hcast_inj heq)

end RemarkPositiveLimit

end Papers.arxiv_2108_01302

end
