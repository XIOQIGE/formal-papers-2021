module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Knutsen, "Daubechies' time-frequency
   localization operator on Cantor type sets II", arXiv:2104.10976v1,
   https://arxiv.org/abs/2104.10976v1, DOI: https://doi.org/10.1016/j.jfa.2022.109412. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.LocalizationOperator
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2104_10976.CantorSet
public import Papers.arxiv_2104_10976.GammaDensity
public import Papers.arxiv_2104_10976.RelativeAreas

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Daubechies Localization Operators on Generalized Cantor Sets

This module connects `Gabor.localizationOperator` to the generalized Cantor set and relative-area
machinery for Helge Knutsen, "Daubechies' time-frequency localization operator on Cantor type sets
II" (`arXiv:2104.10976`), entirely under standard Lean axioms:

1. Paper-facing localization operators and eigenvalues for both nested indexed and fixed
   spherically symmetric generalized Cantor sets.
2. Daubechies' radial spectral theorem, the optimal localization ball inequality, integral
   eigenvalue representations, operator-norm formulas, and radius monotonicity.
3. Exact canonical-alphabet norm attainment, the factor-2 operator-norm bound for fixed and
   indexed Cantor sets, and the first-eigenvalue product formula and bound (including the sharp
   equality characterization for `1 ≤ n` and the `n = 0` counterexample).
-/

open MeasureTheory Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2104_10976

public section

/-! ### 1. Operator and Eigenvalue Definitions -/

/-- Daubechies' time-frequency localization operator with Gaussian window projecting onto the
`n`-iterate spherically symmetric indexed Cantor set `indexedRadialCantorSet n R M A`. -/
noncomputable def indexedDaubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.localizationOperator
    (Gabor.radialLocalizationWeight
      (Set.indicator (indexedCantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ))))
    Gabor.gaussianWindowLp

theorem indexedDaubechiesCantorOp_def :
    indexedDaubechiesCantorOp = fun (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) ↦
      Gabor.localizationOperator
        (Gabor.radialLocalizationWeight
          (Set.indicator (indexedCantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ))))
        Gabor.gaussianWindowLp := by rfl

/-- Daubechies' time-frequency localization operator with Gaussian window projecting onto the
`n`-iterate spherically symmetric Cantor set `radialCantorSet n R M A`. -/
noncomputable def daubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  indexedDaubechiesCantorOp n R (fun _ ↦ M) (fun _ ↦ A)

theorem daubechiesCantorOp_def :
    daubechiesCantorOp = fun (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) ↦
      indexedDaubechiesCantorOp n R (fun _ ↦ M) (fun _ ↦ A) := by rfl

theorem daubechiesCantorOp_eq_indexed (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    daubechiesCantorOp n R M A = indexedDaubechiesCantorOp n R (fun _ ↦ M) (fun _ ↦ A) := by rfl

/-- The `k`-th eigenvalue of `indexedDaubechiesCantorOp n R M A`. -/
noncomputable def indexedCantorEigenvalue (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (k : ℕ) : ℝ :=
  Gabor.radialLocalizationEigenvalue
    (Set.indicator (indexedCantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ))) k

theorem indexedCantorEigenvalue_def :
    indexedCantorEigenvalue = fun (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) (k : ℕ) ↦
      Gabor.radialLocalizationEigenvalue
        (Set.indicator (indexedCantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ))) k := by rfl

@[simp]
theorem indexedCantorEigenvalue_apply (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) (k : ℕ) :
    indexedCantorEigenvalue n R M A k =
      Gabor.radialLocalizationEigenvalue
        (Set.indicator (indexedCantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ))) k := by rfl

/-- The `k`-th eigenvalue of `daubechiesCantorOp n R M A`. -/
noncomputable def cantorEigenvalue (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) (k : ℕ) : ℝ :=
  indexedCantorEigenvalue n R (fun _ ↦ M) (fun _ ↦ A) k

theorem cantorEigenvalue_def :
    cantorEigenvalue = fun (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) (k : ℕ) ↦
      indexedCantorEigenvalue n R (fun _ ↦ M) (fun _ ↦ A) k := by rfl

theorem cantorEigenvalue_eq_indexed (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) (k : ℕ) :
    cantorEigenvalue n R M A k = indexedCantorEigenvalue n R (fun _ ↦ M) (fun _ ↦ A) k := by rfl

theorem radialLocalizationWeight_indexedCantorSet (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    Gabor.radialLocalizationWeight
        (Set.indicator (indexedCantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ))) =
      Set.indicator (indexedRadialCantorSet n R M A) (fun _ ↦ (1 : ℂ)) := by
  ext p
  rw [Gabor.radialLocalizationWeight_apply]
  by_cases hp : p ∈ indexedRadialCantorSet n R M A
  · simp [hp, mem_indexedRadialCantorSet.mp hp]
  · simp [hp, mt mem_indexedRadialCantorSet.mpr hp]

theorem radialLocalizationWeight_cantorSet (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    Gabor.radialLocalizationWeight
        (Set.indicator (cantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ))) =
      Set.indicator (radialCantorSet n R M A) (fun _ ↦ (1 : ℂ)) := by
  ext p
  rw [Gabor.radialLocalizationWeight_apply]
  by_cases hp : p ∈ radialCantorSet n R M A
  · simp [hp, mem_radialCantorSet.mp hp]
  · simp [hp, mt mem_radialCantorSet.mpr hp]

/-! ### 2. Daubechies' Spectral Theorem, Optimal Ball Bound, and Cantor Eigenvalues -/

/-- Daubechies' radial spectral theorem specialized to the normalized Gaussian window: every
integrable radial weight defines a self-adjoint compact localization operator diagonalized by the
Daubechies Hermite Hilbert basis with radial Gamma eigenvalues. -/
theorem theorem_derivation_spectrum_gaussian_window {ℱ : ℝ → ℝ}
    (hℱ : IntegrableOn ℱ (Set.Ioi (0 : ℝ)) volume) :
    IsSelfAdjoint (Gabor.localizationOperator (Gabor.radialLocalizationWeight ℱ)
        Gabor.gaussianWindowLp) ∧
    IsCompactOperator (Gabor.localizationOperator (Gabor.radialLocalizationWeight ℱ)
        Gabor.gaussianWindowLp) ∧
    ∀ k : ℕ,
      Gabor.localizationOperator (Gabor.radialLocalizationWeight ℱ) Gabor.gaussianWindowLp
          (Gabor.daubechiesHermiteBasis k) =
        ((Gabor.radialLocalizationEigenvalue ℱ k : ℝ) : ℂ) • Gabor.daubechiesHermiteBasis k :=
  ⟨Gabor.isSelfAdjoint_localizationOperator (Gabor.integrable_radialLocalizationWeight hℱ)
      (fun _ ↦ by simp) Gabor.gaussianWindowLp,
    Gabor.isCompactOperator_localizationOperator_radial hℱ,
    Gabor.localizationOperator_radial_apply_daubechiesHermiteBasis hℱ⟩

/-- Optimal localization ball inequality: every radial eigenvalue of the indicator of a
finite-measure radial set `E ⊆ [0, ∞)` is bounded above by the zeroth eigenvalue of the ball of
equal area, `1 - exp(-π · |E|)`. -/
theorem optimal_localization_ball {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Set.Ici (0 : ℝ))
    (hfin : volume E ≠ ⊤) (k : ℕ) :
    Gabor.radialLocalizationEigenvalue (Set.indicator E (fun _ ↦ (1 : ℝ))) k ≤
      1 - Real.exp (-(Real.pi * volume.real E)) := by
  rw [Gabor.radialLocalizationEigenvalue_indicator hE hsub k]
  simpa only [gammaDensity_apply] using setIntegral_gammaDensity_pi_smul_le_ball k hE hsub hfin

private lemma indexedCantorSet_subset_Ici_zero (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (M : ℕ → ℕ) (A : ℕ → Finset ℕ) : indexedCantorSet n R M A ⊆ Set.Ici (0 : ℝ) := by
  rintro r hr
  simp only [indexedCantorSet_def, Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
  rcases hr with ⟨_, _, h1, _⟩
  exact le_trans (by positivity) h1

private lemma integrableOn_indicator_indexedCantorSet (n : ℕ) (R : ℝ) (M : ℕ → ℕ)
    (A : ℕ → Finset ℕ) :
    IntegrableOn (Set.indicator (indexedCantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ)))
      (Set.Ioi (0 : ℝ)) volume := by
  have hfin : volume (indexedCantorSet n (R ^ 2) M A) < ⊤ := by
    rw [indexedCantorSet_def]
    exact (measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_Icc_lt_top)
  rw [IntegrableOn, integrable_indicator_iff (measurableSet_indexedCantorSet n (R ^ 2) M A)]
  exact integrableOn_const (lt_of_le_of_lt (Measure.restrict_apply_le _ _) hfin).ne

private lemma indicator_indexedCantorSet_nonneg (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    ∀ r ∈ Set.Ioi (0 : ℝ),
      0 ≤ Set.indicator (indexedCantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ)) r := fun _ _ ↦
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem indexedCantorEigenvalue_eq_setIntegral (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (k : ℕ) :
    indexedCantorEigenvalue n R M A k =
      ∫ r in indexedCantorSet n (Real.pi * R ^ 2) M A, gammaDensity k r := by
  rw [indexedCantorEigenvalue_apply,
    Gabor.radialLocalizationEigenvalue_indicator (measurableSet_indexedCantorSet n (R ^ 2) M A)
      (indexedCantorSet_subset_Ici_zero n (sq_nonneg R) M A) k,
    indexedCantorSet_scale n Real.pi_pos.le (sq_nonneg R) M A]
  simp only [gammaDensity_apply]

theorem cantorEigenvalue_eq_setIntegral (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) (k : ℕ) :
    cantorEigenvalue n R M A k = ∫ r in cantorSet n (Real.pi * R ^ 2) M A, gammaDensity k r := by
  rw [cantorEigenvalue_eq_indexed, ← indexedCantorSet_const]
  exact indexedCantorEigenvalue_eq_setIntegral n R (fun _ ↦ M) (fun _ ↦ A) k

theorem indexedDaubechiesCantorOp_apply_hermite (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (k : ℕ) :
    indexedDaubechiesCantorOp n R M A (Gabor.daubechiesHermiteBasis k) =
      ((indexedCantorEigenvalue n R M A k : ℝ) : ℂ) • Gabor.daubechiesHermiteBasis k := by
  rw [indexedDaubechiesCantorOp_def, indexedCantorEigenvalue_apply]
  exact Gabor.localizationOperator_radial_apply_daubechiesHermiteBasis
    (integrableOn_indicator_indexedCantorSet n R M A) k

theorem daubechiesCantorOp_apply_hermite (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) (k : ℕ) :
    daubechiesCantorOp n R M A (Gabor.daubechiesHermiteBasis k) =
      ((cantorEigenvalue n R M A k : ℝ) : ℂ) • Gabor.daubechiesHermiteBasis k :=
  indexedDaubechiesCantorOp_apply_hermite n R (fun _ ↦ M) (fun _ ↦ A) k

theorem isSelfAdjoint_indexedDaubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    IsSelfAdjoint (indexedDaubechiesCantorOp n R M A) := by
  rw [indexedDaubechiesCantorOp_def]
  exact (theorem_derivation_spectrum_gaussian_window
    (integrableOn_indicator_indexedCantorSet n R M A)).1

theorem isSelfAdjoint_daubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    IsSelfAdjoint (daubechiesCantorOp n R M A) :=
  isSelfAdjoint_indexedDaubechiesCantorOp n R (fun _ ↦ M) (fun _ ↦ A)

theorem isCompactOperator_indexedDaubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ → ℕ)
    (A : ℕ → Finset ℕ) : IsCompactOperator (indexedDaubechiesCantorOp n R M A) := by
  rw [indexedDaubechiesCantorOp_def]
  exact (theorem_derivation_spectrum_gaussian_window
    (integrableOn_indicator_indexedCantorSet n R M A)).2.1

theorem isCompactOperator_daubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    IsCompactOperator (daubechiesCantorOp n R M A) :=
  isCompactOperator_indexedDaubechiesCantorOp n R (fun _ ↦ M) (fun _ ↦ A)

theorem opNorm_indexedDaubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    ‖indexedDaubechiesCantorOp n R M A‖ = ⨆ k : ℕ, indexedCantorEigenvalue n R M A k := by
  rw [indexedDaubechiesCantorOp_def]
  simpa only [indexedCantorEigenvalue_apply] using
    Gabor.opNorm_localizationOperator_radial_nonneg
      (integrableOn_indicator_indexedCantorSet n R M A)
      (indicator_indexedCantorSet_nonneg n R M A)

theorem opNorm_daubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    ‖daubechiesCantorOp n R M A‖ = ⨆ k : ℕ, cantorEigenvalue n R M A k :=
  opNorm_indexedDaubechiesCantorOp n R (fun _ ↦ M) (fun _ ↦ A)

theorem exists_eq_opNorm_indexedDaubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ → ℕ)
    (A : ℕ → Finset ℕ) :
    ∃ k : ℕ, ‖indexedDaubechiesCantorOp n R M A‖ = indexedCantorEigenvalue n R M A k := by
  rw [indexedDaubechiesCantorOp_def]
  simpa only [indexedCantorEigenvalue_apply] using
    Gabor.exists_eq_opNorm_localizationOperator_radial_nonneg
      (integrableOn_indicator_indexedCantorSet n R M A)
      (indicator_indexedCantorSet_nonneg n R M A)

theorem exists_eq_opNorm_daubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    ∃ k : ℕ, ‖daubechiesCantorOp n R M A‖ = cantorEigenvalue n R M A k :=
  exists_eq_opNorm_indexedDaubechiesCantorOp n R (fun _ ↦ M) (fun _ ↦ A)

theorem indexedCantorEigenvalue_nonneg (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) (k : ℕ) :
    0 ≤ indexedCantorEigenvalue n R M A k := by
  rw [indexedCantorEigenvalue_eq_setIntegral]
  exact setIntegral_nonneg (measurableSet_indexedCantorSet _ _ _ _)
    fun _ hr ↦ gammaDensity_nonneg k (indexedCantorSet_subset_Ici_zero n (by positivity) M A hr)

theorem cantorEigenvalue_nonneg (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) (k : ℕ) :
    0 ≤ cantorEigenvalue n R M A k :=
  indexedCantorEigenvalue_nonneg n R (fun _ ↦ M) (fun _ ↦ A) k

theorem indexedCantorEigenvalue_le_opNorm (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) (k : ℕ) :
    indexedCantorEigenvalue n R M A k ≤ ‖indexedDaubechiesCantorOp n R M A‖ := by
  have h := ContinuousLinearMap.le_opNorm (indexedDaubechiesCantorOp n R M A)
    (Gabor.daubechiesHermiteBasis k)
  rw [indexedDaubechiesCantorOp_apply_hermite, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (indexedCantorEigenvalue_nonneg n R M A k),
    Gabor.daubechiesHermiteBasis.orthonormal.1 k, mul_one, mul_one] at h
  exact h

theorem cantorEigenvalue_le_opNorm (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) (k : ℕ) :
    cantorEigenvalue n R M A k ≤ ‖daubechiesCantorOp n R M A‖ :=
  indexedCantorEigenvalue_le_opNorm n R (fun _ ↦ M) (fun _ ↦ A) k

theorem indexedCantorEigenvalue_zero_canonical_mono_radius (n : ℕ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ ≤ R₂) {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) :
    indexedCantorEigenvalue n R₁ M (fun j ↦ canonicalAlphabet (A j).card) 0 ≤
      indexedCantorEigenvalue n R₂ M (fun j ↦ canonicalAlphabet (A j).card) 0 := by
  rw [indexedCantorEigenvalue_eq_setIntegral, indexedCantorEigenvalue_eq_setIntegral]
  exact setIntegral_indexedCantorSet_canonical_mono_radius n (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁ hR 2) Real.pi_pos.le) hM hA

theorem cantorEigenvalue_zero_canonical_mono_radius (n : ℕ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ ≤ R₂) {M : ℕ} (hM : 0 < M) {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    cantorEigenvalue n R₁ M (canonicalAlphabet A.card) 0 ≤
      cantorEigenvalue n R₂ M (canonicalAlphabet A.card) 0 :=
  indexedCantorEigenvalue_zero_canonical_mono_radius n hR₁ hR (M := fun _ ↦ M) (A := fun _ ↦ A)
    (fun _ _ ↦ hM) (fun _ _ ↦ hA)

/-! ### 3. Corollary 3.1 and Theorem 3.1 (Fixed and Indexed) -/

/-- For any indexed Cantor set with canonical alphabets, the zeroth eigenvalue is the largest
eigenvalue and equals the operator norm of the localization operator. -/
theorem indexed_canonical_alphabet_largest_eigenvalue (n : ℕ) (R : ℝ) {M kA : ℕ → ℕ}
    (hM : ∀ j < n, 0 < M j) (hkA : ∀ j < n, kA j ≤ M j) :
    (∀ k : ℕ, indexedCantorEigenvalue n R M (fun j ↦ canonicalAlphabet (kA j)) k ≤
      indexedCantorEigenvalue n R M (fun j ↦ canonicalAlphabet (kA j)) 0) ∧
    ‖indexedDaubechiesCantorOp n R M (fun j ↦ canonicalAlphabet (kA j))‖ =
      indexedCantorEigenvalue n R M (fun j ↦ canonicalAlphabet (kA j)) 0 := by
  have hle : ∀ k : ℕ, indexedCantorEigenvalue n R M (fun j ↦ canonicalAlphabet (kA j)) k ≤
      indexedCantorEigenvalue n R M (fun j ↦ canonicalAlphabet (kA j)) 0 := fun k ↦ by
    rw [indexedCantorEigenvalue_eq_setIntegral, indexedCantorEigenvalue_eq_setIntegral]
    simpa only [card_canonicalAlphabet] using setIntegral_indexedCantorSet_canonical_le_zero n
      (by positivity) hM (fun j hj ↦ canonicalAlphabet_subset_range (hkA j hj)) k
  refine ⟨hle, le_antisymm ?_ (indexedCantorEigenvalue_le_opNorm n R M _ 0)⟩
  obtain ⟨k, hk⟩ := exists_eq_opNorm_indexedDaubechiesCantorOp n R M
    (fun j ↦ canonicalAlphabet (kA j))
  exact hk.trans_le (hle k)

/-- For a fixed-base Cantor set with canonical alphabet, the zeroth eigenvalue is the largest
eigenvalue and equals the operator norm of the localization operator. -/
theorem corollary_canonical_alphabet_largest_eigenvalue (n : ℕ) (R : ℝ) {M kA : ℕ} (hM : 0 < M)
    (hkA : kA ≤ M) :
    (∀ k : ℕ, cantorEigenvalue n R M (canonicalAlphabet kA) k ≤
      cantorEigenvalue n R M (canonicalAlphabet kA) 0) ∧
    ‖daubechiesCantorOp n R M (canonicalAlphabet kA)‖ =
      cantorEigenvalue n R M (canonicalAlphabet kA) 0 :=
  indexed_canonical_alphabet_largest_eigenvalue n R (M := fun _ ↦ M) (kA := fun _ ↦ kA)
    (fun _ _ ↦ hM) (fun _ _ ↦ hkA)

/-- The operator norm of the canonical-alphabet Cantor localization operator equals its zeroth
eigenvalue. -/
theorem opNorm_daubechiesCantorOp_canonical (n : ℕ) (R : ℝ) {M kA : ℕ} (hM : 0 < M)
    (hkA : kA ≤ M) :
    ‖daubechiesCantorOp n R M (canonicalAlphabet kA)‖ =
      cantorEigenvalue n R M (canonicalAlphabet kA) 0 :=
  (corollary_canonical_alphabet_largest_eigenvalue n R hM hkA).2

/-- Indexed operator-norm upper bound: the operator norm for arbitrary indexed alphabets is at most
twice the zeroth eigenvalue for the corresponding canonical alphabets. -/
theorem indexed_operator_norm_eigenvalue_bound (n : ℕ) (R : ℝ) {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hM : ∀ j < n, 0 < M j) (hA : ∀ j < n, A j ⊆ Finset.range (M j)) :
    ‖indexedDaubechiesCantorOp n R M A‖ ≤
      2 * indexedCantorEigenvalue n R M (fun j ↦ canonicalAlphabet (A j).card) 0 := by
  obtain ⟨k, hk⟩ := exists_eq_opNorm_indexedDaubechiesCantorOp n R M A
  rw [hk, indexedCantorEigenvalue_eq_setIntegral, indexedCantorEigenvalue_eq_setIntegral]
  exact setIntegral_indexedCantorSet_le_two_mul_zero n (by positivity) hM hA k

/-- Fixed-base operator-norm upper bound: the operator norm for any alphabet `A ⊆ {0, …, M - 1}` is
at most twice the zeroth eigenvalue for the canonical alphabet of cardinality `|A|`. -/
theorem theorem_operator_norm_eigenvalue_bound (n : ℕ) (R : ℝ) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    ‖daubechiesCantorOp n R M A‖ ≤ 2 * cantorEigenvalue n R M (canonicalAlphabet A.card) 0 :=
  indexed_operator_norm_eigenvalue_bound n R (M := fun _ ↦ M) (A := fun _ ↦ A)
    (fun _ _ ↦ hM) (fun _ _ ↦ hA)

/-! ### 4. First Eigenvalue Formula, Bound, and Equality Characterization (Lemma 3.7) -/

private lemma geom_sum_exp_neg (kA : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑ a ∈ canonicalAlphabet kA, Real.exp (-(a : ℝ) * c) =
      (1 - Real.exp (-(kA : ℝ) * c)) / (1 - Real.exp (-c)) := by
  rw [canonicalAlphabet_def]
  have hterm : ∀ a : ℕ, Real.exp (-(a : ℝ) * c) = (Real.exp (-c)) ^ a := fun a ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  have hne : Real.exp (-c) ≠ 1 := ne_of_lt (Real.exp_lt_one_iff.mpr (by linarith))
  rw [geom_sum_eq hne, ← Real.exp_nat_mul]
  have h1 : (kA : ℝ) * -c = -(kA : ℝ) * c := by ring
  rw [h1, ← neg_div_neg_eq, neg_sub, neg_sub]

private lemma sum_exp_neg_le_and_eq_iff (A : Finset ℕ) {c : ℝ} (hc : 0 < c) :
    (∑ a ∈ A, Real.exp (-(a : ℝ) * c) ≤
      ∑ b ∈ canonicalAlphabet A.card, Real.exp (-(b : ℝ) * c)) ∧
    (∑ a ∈ A, Real.exp (-(a : ℝ) * c) =
      ∑ b ∈ canonicalAlphabet A.card, Real.exp (-(b : ℝ) * c) ↔
      A = canonicalAlphabet A.card) := by
  let g : ℕ → ℝ := fun a ↦ Real.exp (-(a : ℝ) * c)
  have hg : StrictAnti g := fun a b hab ↦
    Real.exp_lt_exp.mpr (by nlinarith [show (a : ℝ) < (b : ℝ) by exact_mod_cast hab])
  let e : Fin A.card ↪o ℕ := A.orderEmbOfFin rfl
  have hmap : (Finset.univ : Finset (Fin A.card)).map e.toEmbedding = A := by
    ext a; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    exact ⟨by rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem A rfl i,
      fun ha ↦ by change a ∈ Set.range e; rw [Finset.range_orderEmbOfFin]; exact ha⟩
  have hle_idx : ∀ i : Fin A.card, (i : ℕ) ≤ e i := fun i ↦
    Nat.rec (motive := fun m ↦ ∀ hm : m < A.card, m ≤ e ⟨m, hm⟩) (fun _ ↦ Nat.zero_le _)
      (fun m ih hm ↦ Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm))
        (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))) i.1 i.2
  have hsumA : ∑ a ∈ A, g a = ∑ i : Fin A.card, g (e i) := by
    conv_lhs => rw [← hmap]
    rw [Finset.sum_map]; rfl
  have hsumC : ∑ b ∈ canonicalAlphabet A.card, g b = ∑ i : Fin A.card, g (i : ℕ) := by
    rw [canonicalAlphabet_def, Fin.sum_univ_eq_sum_range]
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin A.card)), g (e i) ≤ g (i : ℕ) := fun i _ ↦
    hg.antitone (hle_idx i)
  refine ⟨by rw [hsumA, hsumC]; exact Finset.sum_le_sum hterm_le, ?_⟩
  constructor
  · intro heq
    rw [hsumA, hsumC, Finset.sum_eq_sum_iff_of_le hterm_le] at heq
    have he_id : ∀ i : Fin A.card, e i = (i : ℕ) := fun i ↦
      hg.injective (heq i (Finset.mem_univ i))
    have hEq : Finset.map e.toEmbedding Finset.univ = canonicalAlphabet A.card := by
      rw [canonicalAlphabet_def]
      ext a
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
        Finset.mem_range, he_id]
      exact ⟨by rintro ⟨i, rfl⟩; exact i.2, fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩
    exact hmap.symm.trans hEq
  · intro hAeq; rw [hAeq, card_canonicalAlphabet]

theorem lemma_first_eigenvalue_formula_div (n : ℕ) (R : ℝ) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    cantorEigenvalue n R M A 0 =
      (1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ n))) *
        ∏ j ∈ Finset.Icc 1 n, ∑ a ∈ A, Real.exp (-(a : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j) := by
  rw [cantorEigenvalue_eq_setIntegral]
  set L : ℝ := Real.pi * R ^ 2
  have hL_sum : ∀ j : ℕ,
      ∑ a ∈ A, Real.exp (-(a : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j) =
        ∑ a ∈ A, Real.exp (-(a : ℝ) * L / (M : ℝ) ^ j) := fun j ↦
    Finset.sum_congr rfl fun a _ ↦ by congr 1; simp only [L]; ring
  simp_rw [hL_sum]
  rcases eq_or_lt_of_le (show 0 ≤ L by positivity) with hL0 | hLpos
  · rw [← hL0]
    have hsub : cantorSet n 0 M A ⊆ ({0} : Set ℝ) := by
      simpa using cantorSet_subset_Icc n le_rfl hA
    rw [Measure.restrict_eq_zero.mpr (measure_mono_null hsub (by simp)), integral_zero_measure]
    simp
  · induction n with
    | zero =>
      rw [cantorSet_zero, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLpos.le]
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (gammaDensity 0 r) r := fun r _ ↦ by
        rw [gammaDensity_zero]; simpa using (hasDerivAt_neg r).exp.fun_neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_gammaDensity 0).intervalIntegrable 0 L)]
      simp [sub_eq_add_neg, add_comm]
    | succ n ih =>
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hTpos : 0 < L / (M : ℝ) ^ n := div_pos hLpos (pow_pos hMpos n)
      have hden_ne : 1 - Real.exp (-(L / (M : ℝ) ^ n)) ≠ 0 :=
        ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
      rw [setIntegral_cantorSet_succ_zero n hLpos hM hA, relativeArea_zero_eq, ih]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hdiv : L / (M : ℝ) ^ n / (M : ℝ) = L / (M : ℝ) ^ (n + 1) := by
        rw [pow_succ, div_div]
      have hsum_eq : ∑ a ∈ A, Real.exp (-(a : ℝ) * (L / (M : ℝ) ^ n) / (M : ℝ)) =
          ∑ a ∈ A, Real.exp (-(a : ℝ) * L / (M : ℝ) ^ (n + 1)) :=
        Finset.sum_congr rfl fun a _ ↦ by
          congr 1; rw [pow_succ]; field_simp [hMpos.ne']
      rw [hdiv, hsum_eq]
      have hcancel : (1 - Real.exp (-(L / (M : ℝ) ^ (n + 1)))) /
            (1 - Real.exp (-(L / (M : ℝ) ^ n))) *
            (1 - Real.exp (-(L / (M : ℝ) ^ n))) =
          1 - Real.exp (-(L / (M : ℝ) ^ (n + 1))) :=
        div_mul_cancel₀ _ hden_ne
      calc (1 - Real.exp (-(L / (M : ℝ) ^ (n + 1)))) / (1 - Real.exp (-(L / (M : ℝ) ^ n))) *
            (∑ a ∈ A, Real.exp (-(a : ℝ) * L / (M : ℝ) ^ (n + 1))) *
            ((1 - Real.exp (-(L / (M : ℝ) ^ n))) *
              ∏ j ∈ Finset.Icc 1 n, ∑ a ∈ A, Real.exp (-(a : ℝ) * L / (M : ℝ) ^ j))
          = ((1 - Real.exp (-(L / (M : ℝ) ^ (n + 1)))) / (1 - Real.exp (-(L / (M : ℝ) ^ n))) *
              (1 - Real.exp (-(L / (M : ℝ) ^ n)))) *
            ((∑ a ∈ A, Real.exp (-(a : ℝ) * L / (M : ℝ) ^ (n + 1))) *
              ∏ j ∈ Finset.Icc 1 n, ∑ a ∈ A, Real.exp (-(a : ℝ) * L / (M : ℝ) ^ j)) := by ring
        _ = _ := by rw [hcancel]

/-- Exact multiplicative formula for the zeroth eigenvalue of a fixed-base Cantor localization
operator. -/
theorem lemma_first_eigenvalue_formula (n : ℕ) (R : ℝ) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    cantorEigenvalue n R M A 0 =
      (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2))) *
        ∏ j ∈ Finset.Icc 1 n,
          ∑ a ∈ A, Real.exp (-(a : ℝ) * ((M : ℝ) ^ j)⁻¹ * (Real.pi * R ^ 2)) := by
  rw [lemma_first_eigenvalue_formula_div n R hM hA]
  congr 1
  · congr 2; ring
  · refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; ring

theorem lemma_first_eigenvalue_canonical_formula (n : ℕ) {R : ℝ} (hR : R ≠ 0) {M kA : ℕ}
    (hM : 0 < M) (hkA : kA ≤ M) :
    cantorEigenvalue n R M (canonicalAlphabet kA) 0 =
      (1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ n))) *
        ∏ j ∈ Finset.Icc 1 n,
          ((1 - Real.exp (-(kA : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j)) /
            (1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ j)))) := by
  rw [lemma_first_eigenvalue_formula_div n R hM (canonicalAlphabet_subset_range hkA)]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hc : 0 < Real.pi * R ^ 2 / (M : ℝ) ^ j :=
    div_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hR)) (pow_pos (Nat.cast_pos.mpr hM) j)
  have hsum : ∑ a ∈ canonicalAlphabet kA, Real.exp (-(a : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j) =
      ∑ a ∈ canonicalAlphabet kA, Real.exp (-(a : ℝ) * (Real.pi * R ^ 2 / (M : ℝ) ^ j)) :=
    Finset.sum_congr rfl fun a _ ↦ by congr 1; ring
  rw [hsum, geom_sum_exp_neg kA hc]
  congr 3; ring

/-- Upper bound on the zeroth eigenvalue of a fixed-base Cantor localization operator by the
geometric-series product attained by the canonical alphabet of the same cardinality. -/
theorem lemma_first_eigenvalue_bound (n : ℕ) {R : ℝ} (hR : R ≠ 0) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    cantorEigenvalue n R M A 0 ≤
      (1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ n))) *
        ∏ j ∈ Finset.Icc 1 n,
          ((1 - Real.exp (-(A.card : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j)) /
            (1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ j)))) := by
  have hcard : A.card ≤ M := by simpa using Finset.card_le_card hA
  rw [← lemma_first_eigenvalue_canonical_formula n hR hM hcard,
    lemma_first_eigenvalue_formula_div n R hM hA,
    lemma_first_eigenvalue_formula_div n R hM (canonicalAlphabet_subset_range hcard)]
  have hL : 0 < Real.pi * R ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hR)
  have hpre : 0 ≤ 1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ n)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (div_nonneg hL.le (pow_nonneg (Nat.cast_nonneg M) n))))
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_) hpre
  have hc : 0 < Real.pi * R ^ 2 / (M : ℝ) ^ j := div_pos hL (pow_pos (Nat.cast_pos.mpr hM) j)
  have h1 : ∀ S : Finset ℕ, ∑ a ∈ S, Real.exp (-(a : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j) =
      ∑ a ∈ S, Real.exp (-(a : ℝ) * (Real.pi * R ^ 2 / (M : ℝ) ^ j)) := fun S ↦
    Finset.sum_congr rfl fun a _ ↦ by congr 1; ring
  rw [h1 A, h1 (canonicalAlphabet A.card)]
  exact (sum_exp_neg_le_and_eq_iff A hc).1

/-- Sharp equality characterization for the zeroth-eigenvalue upper bound: for `n ≥ 1` and `R ≠ 0`,
equality holds if and only if the alphabet `A` is canonical. -/
theorem lemma_first_eigenvalue_eq_iff {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R ≠ 0) {M : ℕ}
    (hM : 0 < M) {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    cantorEigenvalue n R M A 0 =
      (1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ n))) *
        ∏ j ∈ Finset.Icc 1 n,
          ((1 - Real.exp (-(A.card : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j)) /
            (1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ j)))) ↔
      A = canonicalAlphabet A.card := by
  have hcard : A.card ≤ M := by simpa using Finset.card_le_card hA
  rw [← lemma_first_eigenvalue_canonical_formula n hR hM hcard]
  constructor
  · intro heq
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp [canonicalAlphabet_def]
    · rw [lemma_first_eigenvalue_formula_div n R hM hA,
        lemma_first_eigenvalue_formula_div n R hM (canonicalAlphabet_subset_range hcard)] at heq
      have hL : 0 < Real.pi * R ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hR)
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hpre_ne : 1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ n)) ≠ 0 :=
        ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr
          (neg_lt_zero.mpr (div_pos hL (pow_pos hMpos n)))))
      have hprod_eq := mul_left_cancel₀ hpre_ne heq
      let Lf : ℕ → ℝ := fun j ↦ ∑ a ∈ A, Real.exp (-(a : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j)
      let Rf : ℕ → ℝ := fun j ↦
        ∑ b ∈ canonicalAlphabet A.card, Real.exp (-(b : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j)
      have hrewrite : ∀ (S : Finset ℕ) (j : ℕ),
          ∑ a ∈ S, Real.exp (-(a : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j) =
            ∑ a ∈ S, Real.exp (-(a : ℝ) * (Real.pi * R ^ 2 / (M : ℝ) ^ j)) := fun S j ↦
        Finset.sum_congr rfl fun a _ ↦ by congr 1; ring
      have hle_j : ∀ j ∈ Finset.Icc 1 n, Lf j ≤ Rf j := fun j _ ↦ by
        simp only [Lf, Rf, hrewrite]
        exact (sum_exp_neg_le_and_eq_iff A (div_pos hL (pow_pos hMpos j))).1
      have hpos_j : ∀ j : ℕ, 0 < Lf j := fun j ↦
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hAne
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      have h1_eq : Lf 1 = Rf 1 := by
        by_contra hne
        have hlt : Lf 1 < Rf 1 := lt_of_le_of_ne (hle_j 1 h1_mem) hne
        have hrest_le : ∏ j ∈ (Finset.Icc 1 n).erase 1, Lf j ≤
            ∏ j ∈ (Finset.Icc 1 n).erase 1, Rf j :=
          Finset.prod_le_prod₀ (fun j _ ↦ (hpos_j j).le)
            (fun j hj ↦ hle_j j (Finset.mem_of_mem_erase hj))
        have hrest_pos : 0 < ∏ j ∈ (Finset.Icc 1 n).erase 1, Lf j :=
          Finset.prod_pos fun j _ ↦ hpos_j j
        have hlt_prod : ∏ j ∈ Finset.Icc 1 n, Lf j < ∏ j ∈ Finset.Icc 1 n, Rf j := by
          rw [← Finset.mul_prod_erase (Finset.Icc 1 n) Lf h1_mem,
            ← Finset.mul_prod_erase (Finset.Icc 1 n) Rf h1_mem]
          exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hrest_pos)
            (mul_le_mul_of_nonneg_left hrest_le (le_trans (hpos_j 1).le hlt.le))
        exact hlt_prod.ne hprod_eq
      simp only [Lf, Rf, hrewrite] at h1_eq
      exact (sum_exp_neg_le_and_eq_iff A (div_pos hL (pow_pos hMpos 1))).2.mp h1_eq
  · intro hAeq; rw [hAeq, card_canonicalAlphabet]

/-- Boundary counterexample at `n = 0`: for `M = 3`, `R = 1`, and the non-canonical alphabet
`{0, 2}`, the zeroth-eigenvalue upper bound holds with equality because the product over
`1 ≤ j ≤ 0` is empty. -/
theorem errata_lemma_first_eigenvalue_eq_n_zero :
    ∃ (M : ℕ) (A : Finset ℕ) (R : ℝ),
      0 < M ∧ A.Nonempty ∧ A ⊂ Finset.range M ∧ 0 < R ∧
      A ≠ canonicalAlphabet A.card ∧
      cantorEigenvalue 0 R M A 0 =
        (1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ 0))) *
          ∏ j ∈ Finset.Icc 1 0,
            ((1 - Real.exp (-(A.card : ℝ) * Real.pi * R ^ 2 / (M : ℝ) ^ j)) /
              (1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ j)))) := by
  refine ⟨3, {0, 2}, 1, by omega, by simp, by decide, zero_lt_one, ?_, ?_⟩
  · rw [canonicalAlphabet_def]; decide
  · simpa using lemma_first_eigenvalue_formula_div 0 1 (M := 3) (A := {0, 2}) (by omega) (by decide)

end

end Papers.arxiv_2104_10976
