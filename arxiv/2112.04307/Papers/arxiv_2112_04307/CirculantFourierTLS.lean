module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Baddoo, Benjamin Herrmann,
   Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton, "Physics-informed dynamic mode
   decomposition (piDMD)", arXiv:2112.04307 (v1), https://arxiv.org/abs/2112.04307. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04307.Defs
public import Papers.arxiv_2112_04307.ShiftInvariant
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Continuous-Space Shift-Invariant piDMD and Circulant Total Least Squares (`arXiv:2112.04307v1`)

This module formalizes Appendices A.3 (`Ap:nufft`) and A.4 (`Ap:circulantTLS`) of
`arXiv:2112.04307v1` under standard Lean axioms:

1. **Appendix A.3 (`Ap:nufft`) — Erratum counterexample and repaired continuous-space piDMD**:
   - Concrete counterexample (`erratum_nufft_fourier_normalization_counterexample`) showing that
     the typographical lower limit `\int_1^1` (`appendices.tex:159`) vanishes identically and the
     literal unnormalized Fourier transform `Eq:fourier` (`appendices.tex:176`) differs by a
     factor of `2` from `Eq:rep2` (`appendices.tex:190`) and Parseval, contrasted directly with
     Mathlib's canonical `fourierCoeffOn` on `[-1, 1]` (`fourierCoeffOn_neg_one_one_eq`).
   - Full `L²(AddCircle 2)` formalization using Mathlib's `fourierBasis` and `haarAddCircle`:
     Parseval's identity (`parseval_circleTwoL2`, `parseval_interval_neg_one_one`), bounded
     Fourier multiplier operators `fourierMultiplierL2`, exact characterization of bounded
     shift-invariant operators (`fourierMultiplierL2_comp_shift`,
     `shiftInvariant_eq_fourierMultiplierL2`), infinite-series wavenumber decoupling
     (`contPiDMD_residual_decouple`, `Eq:circulantCont2`), and exact global + minimum-norm
     optimality of `contOptMultiplierL2` (`Eq:circulantContSol`).
2. **Appendix A.4 (`Ap:circulantTLS`) — Circulant Total Least Squares and DFT noise statistics**:
   - Exact unitary DFT decoupling of the circulant TLS problem
     (`Eq:procrustesTLS` ↔ `Eq:procrustesTLSCirc`), explicit optimal perturbations attaining
     `‖y - a x‖² / (1 + ‖a‖²)`, and closed-form smallest-singular-value lower bound and generic
     attainment.
   - Preservation of equal complex variance and zero cross-covariance of uncorrelated white noise
     under the unitary DFT (`appendices.tex:309-320`), exact real/imaginary variance split
     `σ² / 2` for non-DC/non-Nyquist DFT modes of real white noise, and full unitary invariance
     for circularly symmetric complex white noise.
3. **Non-vacuity witness** (`circulantFourierTLS_nonvacuous`).
-/

namespace Papers.arxiv_2112_04307

open Matrix
open scoped Matrix.Norms.Frobenius

public section

/-! ### Appendix A.3 (`Ap:nufft`): Continuous-Space Shift-Invariant piDMD -/

local instance instFactTwoPos : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

/-- Normalized Haar probability measure on the period-`2` additive circle `AddCircle (2 : ℝ)`
modeling `[-1, 1]` with periodic boundary conditions (`Ap:nufft`). -/
noncomputable abbrev circleTwoMeasure : MeasureTheory.Measure (AddCircle (2 : ℝ)) :=
  @AddCircle.haarAddCircle (2 : ℝ) ⟨by norm_num⟩

/-- Complex Hilbert space `L²(AddCircle 2)` with normalized Haar measure `circleTwoMeasure`
(`Ap:nufft`). -/
abbrev CircleTwoL2 : Type :=
  MeasureTheory.Lp ℂ 2 circleTwoMeasure

/-- Orthonormal Fourier Hilbert basis `{ξ ↦ exp(i π k ξ)}_{k ∈ ℤ}` of `CircleTwoL2`
(`Eq:rep1`, `Eq:rep2`). -/
noncomputable abbrev circleTwoFourierBasis : HilbertBasis ℤ ℂ CircleTwoL2 :=
  @fourierBasis (2 : ℝ) ⟨by norm_num⟩

/-- Literal unnormalized Fourier integral from `Eq:fourier` (`appendices.tex:176`), omitting the
factor `1 / 2` required on `[-1, 1]`. -/
noncomputable def literalFourierCoeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ ξ in (-1 : ℝ)..1, f ξ * Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (ξ : ℂ))

/-- Definitional unfolding of `literalFourierCoeff`. -/
theorem literalFourierCoeff_def (f : ℝ → ℂ) (k : ℤ) :
    literalFourierCoeff f k =
      ∫ ξ in (-1 : ℝ)..1, f ξ * Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (ξ : ℂ)) := by
  rfl

/-- Mathlib's canonical `fourierCoeffOn` on `[-1, 1]` matches the repaired Fourier transform
`Eq:fourier` with normalization factor `1 / 2` and wavenumber frequency `π k`. -/
theorem fourierCoeffOn_neg_one_one_eq (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) f k =
      (1 / 2 : ℂ) *
        ∫ ξ in (-1 : ℝ)..1, f ξ * Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (ξ : ℂ)) := by
  rw [fourierCoeffOn_eq_integral]
  have hlen : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
  have hsmul :
      ((1 / (1 - (-1 : ℝ)) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [hlen]; norm_num
  rw [Complex.real_smul, hsmul]
  congr 1
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, mul_comm]
  congr 2
  rw [hlen]
  push_cast
  ring

/-- Formalization Note #2 counterexample for Appendix A.3 (`Ap:nufft`, `appendices.tex:159,176`):
the typographical integral `\int_1^1` evaluates to `0`, the literal unnormalized coefficient
`Eq:fourier` gives `2 ≠ 1` on `f ≡ 1` and fails Parseval (`2 ≠ 4`), whereas Mathlib's canonical
`fourierCoeffOn` on `[-1, 1]` recovers `1` at `k = 0` and `0` for `k ≠ 0`. -/
theorem erratum_nufft_fourier_normalization_counterexample :
    (∫ _ in (1 : ℝ)..1, (1 : ℂ)) = 0 ∧
    literalFourierCoeff (fun _ ↦ 1) 0 = 2 ∧
    literalFourierCoeff (fun _ ↦ 1) 0 ≠ (1 : ℂ) ∧
    (∫ _ in (-1 : ℝ)..1, ‖(1 : ℂ)‖ ^ 2) = 2 ∧
    ‖literalFourierCoeff (fun _ ↦ 1) 0‖ ^ 2 = 4 ∧
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun _ ↦ (1 : ℂ)) 0 = 1 ∧
    ∀ k : ℤ, k ≠ 0 →
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun _ ↦ (1 : ℂ)) k = 0 := by
  have hlit : literalFourierCoeff (fun _ ↦ 1) 0 = 2 := by
    rw [literalFourierCoeff_def]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, Complex.real_smul]
    norm_num
  have hcanon : ∀ k : ℤ,
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun _ ↦ (1 : ℂ)) k =
        Pi.single (M := fun _ : ℤ ↦ ℂ) (0 : ℤ) (1 : ℂ) k := fun k ↦ by
    have hT : Fact (0 < (1 : ℝ) - (-1 : ℝ)) := ⟨by norm_num⟩
    have h := congrFun (@fourierCoeff_const ((1 : ℝ) - (-1 : ℝ)) hT ℂ _ _ _ (1 : ℂ)) k
    exact h
  refine ⟨intervalIntegral.integral_same, hlit, by rw [hlit]; norm_num, ?_,
    by rw [hlit]; norm_num, ?_, ?_⟩
  · simp only [norm_one, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    norm_num
  · rw [hcanon 0, Pi.single_eq_same]
  · intro k hk
    rw [hcanon k, Pi.single_eq_of_ne hk]

/-- Coordinate representation of `f : CircleTwoL2` in `circleTwoFourierBasis` agrees with
Mathlib's canonical `fourierCoeff`. -/
theorem circleTwoFourierBasis_repr_eq_fourierCoeff (f : CircleTwoL2) (k : ℤ) :
    circleTwoFourierBasis.repr f k = @fourierCoeff (2 : ℝ) ⟨by norm_num⟩ _ _ _ f k :=
  @fourierBasis_repr (2 : ℝ) ⟨by norm_num⟩ f k

/-- For every continuous periodic function `f : C(AddCircle 2, ℂ)`, its `CircleTwoL2` Fourier
coordinates equal its pointwise integral coefficients `fourierCoeff f k`. -/
theorem circleTwoFourierBasis_repr_toLp (f : C(AddCircle (2 : ℝ), ℂ)) (k : ℤ) :
    circleTwoFourierBasis.repr (ContinuousMap.toLp (E := ℂ) 2 circleTwoMeasure ℂ f) k =
      @fourierCoeff (2 : ℝ) ⟨by norm_num⟩ _ _ _ f k := by
  rw [circleTwoFourierBasis_repr_eq_fourierCoeff]
  exact @fourierCoeff_toLp (2 : ℝ) ⟨by norm_num⟩ f k

/-- Parseval `HasSum` identity on full `L²(AddCircle 2)`: the infinite series of squared Fourier
magnitudes converges to `‖f‖ ^ 2`. -/
theorem hasSum_sq_norm_repr_circleTwoL2 (f : CircleTwoL2) :
    HasSum (fun k : ℤ ↦ ‖circleTwoFourierBasis.repr f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h1 : HasSum (fun k : ℤ ↦ ‖circleTwoFourierBasis.repr f k‖ ^ 2)
      (‖circleTwoFourierBasis.repr f‖ ^ 2) := by
    exact_mod_cast lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ENNReal).toReal)
      (circleTwoFourierBasis.repr f)
  simpa using h1

/-- Parseval's identity on full `L²(AddCircle 2)`: `‖f‖ ^ 2 = ∑' k : ℤ, ‖repr f k‖ ^ 2`. -/
theorem parseval_circleTwoL2 (f : CircleTwoL2) :
    ‖f‖ ^ 2 = ∑' k : ℤ, ‖circleTwoFourierBasis.repr f k‖ ^ 2 :=
  (hasSum_sq_norm_repr_circleTwoL2 f).tsum_eq.symm

/-- Parseval's identity in Lebesgue integral form on `[-1, 1]` with the exact factor `2`
relating Lebesgue `∫_{-1}^1 ‖f ξ‖² dξ` to Mathlib's `fourierCoeffOn` (`Ap:nufft`). -/
theorem parseval_interval_neg_one_one {f : ℝ → ℂ}
    (hL2 : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1))) :
    ∫ ξ in (-1 : ℝ)..1, ‖f ξ‖ ^ 2 =
      2 * ∑' k : ℤ, ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) f k‖ ^ 2 := by
  have h := tsum_sq_fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) hL2
  rw [h, smul_eq_mul]
  ring

private lemma memLp_diagMul (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (fun k : ℤ ↦ a k * x k) 2 := by
  rcases ha with ⟨C, hC⟩
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hx : Summable (fun k : ℤ ↦ ‖x k‖ ^ (2 : ℝ)) :=
    (memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hx.mul_left (C ^ (2 : ℝ)))
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hpow : ‖a k‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) (hC k) (by norm_num)
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

private noncomputable def diagMultiplierL2 (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  let C : ℝ := Classical.choose ha
  have hC : ∀ k : ℤ, ‖a k‖ ≤ C := Classical.choose_spec ha
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (a 0)) (hC 0)
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ a k * x k, memLp_diagMul a ha x⟩
      map_add' := fun x y ↦ by ext k; exact mul_add (a k) (x k) (y k)
      map_smul' := fun c x ↦ by ext k; exact mul_left_comm (a k) c (x k) }
    C
    (fun x ↦ by
      have hy : HasSum (fun k : ℤ ↦ ‖a k * x k‖ ^ 2)
          (‖(⟨fun k ↦ a k * x k, memLp_diagMul a ha x⟩ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2) := by
        exact_mod_cast lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ENNReal).toReal)
          (⟨fun k ↦ a k * x k, memLp_diagMul a ha x⟩ : lp (fun _ : ℤ ↦ ℂ) 2)
      have hx : HasSum (fun k : ℤ ↦ ‖x k‖ ^ 2) (‖x‖ ^ 2) := by
        exact_mod_cast lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ENNReal).toReal) x
      have hsq :
          ‖(⟨fun k ↦ a k * x k, memLp_diagMul a ha x⟩ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 ≤
            (C * ‖x‖) ^ 2 := by
        rw [mul_pow, ← hy.tsum_eq, ← hx.tsum_eq, ← tsum_mul_left]
        refine hy.summable.tsum_le_tsum (fun k ↦ ?_) (hx.summable.mul_left (C ^ 2))
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hC k) 2) (sq_nonneg _)
      exact le_of_sq_le_sq hsq (mul_nonneg hC0 (norm_nonneg x)))

/-- Spatial translation operator `(T_φ f)(ξ) = f(ξ + φ)` on full `CircleTwoL2` (`Eq:shift`),
defined canonically via `MeasureTheory.Lp.compMeasurePreservingₗᵢ` for Haar measure. -/
noncomputable def circleTwoShift (φ : AddCircle (2 : ℝ)) : CircleTwoL2 →L[ℂ] CircleTwoL2 :=
  (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (fun t : AddCircle (2 : ℝ) ↦ t + φ)
    (MeasureTheory.measurePreserving_add_right circleTwoMeasure φ)).toContinuousLinearMap

/-- Definitional unfolding of `circleTwoShift`. -/
theorem circleTwoShift_def (φ : AddCircle (2 : ℝ)) :
    circleTwoShift φ =
      (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (fun t : AddCircle (2 : ℝ) ↦ t + φ)
        (MeasureTheory.measurePreserving_add_right circleTwoMeasure φ)).toContinuousLinearMap := by
  rfl

/-- Almost-everywhere spatial translation action of `circleTwoShift φ` on `CircleTwoL2`. -/
theorem circleTwoShift_ae (φ : AddCircle (2 : ℝ)) (f : CircleTwoL2) :
    (circleTwoShift φ f : AddCircle (2 : ℝ) → ℂ) =ᵐ[circleTwoMeasure] fun t ↦ f (t + φ) :=
  MeasureTheory.Lp.coeFn_compMeasurePreserving f
    (MeasureTheory.measurePreserving_add_right circleTwoMeasure φ)

/-- Fourier coordinate action of `circleTwoShift φ`: spatial translation by `φ` multiplies the
`k`-th Fourier coefficient by `@fourier (2 : ℝ) k φ`. -/
@[simp]
theorem circleTwoShift_repr (φ : AddCircle (2 : ℝ)) (f : CircleTwoL2) (k : ℤ) :
    circleTwoFourierBasis.repr (circleTwoShift φ f) k =
      @fourier (2 : ℝ) k φ * circleTwoFourierBasis.repr f k := by
  rw [circleTwoFourierBasis_repr_eq_fourierCoeff, circleTwoFourierBasis_repr_eq_fourierCoeff]
  rw [fourierCoeff, fourierCoeff]
  have hcongr :
      ∫ t : AddCircle (2 : ℝ), @fourier (2 : ℝ) (-k) t • (circleTwoShift φ f) t ∂circleTwoMeasure =
        ∫ t : AddCircle (2 : ℝ), @fourier (2 : ℝ) (-k) t • f (t + φ) ∂circleTwoMeasure := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [circleTwoShift_ae φ f] with t ht
    rw [ht]
  rw [hcongr]
  have hfact : ∀ t : AddCircle (2 : ℝ),
      @fourier (2 : ℝ) (-k) t • f (t + φ) =
        @fourier (2 : ℝ) k φ • (@fourier (2 : ℝ) (-k) (t + φ) • f (t + φ)) := fun t ↦ by
    simp only [smul_eq_mul, ← mul_assoc]
    congr 1
    have hsplit : @fourier (2 : ℝ) (-k) (t + φ) =
        @fourier (2 : ℝ) (-k) t * @fourier (2 : ℝ) (-k) φ := by
      rw [fourier_apply, fourier_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add]
      rfl
    rw [hsplit, ← mul_assoc, mul_comm (@fourier (2 : ℝ) k φ), mul_assoc, ← fourier_add,
      add_neg_cancel, fourier_zero, mul_one]
  simp_rw [hfact]
  rw [MeasureTheory.integral_smul,
    MeasureTheory.integral_add_right_eq_self
      (fun u : AddCircle (2 : ℝ) ↦ @fourier (2 : ℝ) (-k) u • f u) φ,
    smul_eq_mul]

/-- Every Fourier basis mode is an eigenfunction of `circleTwoShift φ`. -/
theorem circleTwoShift_basis (φ : AddCircle (2 : ℝ)) (k : ℤ) :
    circleTwoShift φ (circleTwoFourierBasis k) =
      @fourier (2 : ℝ) k φ • circleTwoFourierBasis k := by
  apply circleTwoFourierBasis.repr.injective
  ext l
  rw [circleTwoShift_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self, lp.single_apply]
  by_cases h : l = k
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Bounded shift-invariant Fourier multiplier operator `(𝒜_a f)(ξ) = ∑' k, a_k fHat(k) e^{iπkξ}`
on full `CircleTwoL2` (`Eq:rep1`). -/
noncomputable def fourierMultiplierL2 (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C) :
    CircleTwoL2 →L[ℂ] CircleTwoL2 :=
  circleTwoFourierBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagMultiplierL2 a ha).comp
      circleTwoFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Fourier coordinate action of `fourierMultiplierL2 a ha` on every `f : CircleTwoL2` and every
wavenumber `k : ℤ`. -/
@[simp]
theorem fourierMultiplierL2_repr (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C)
    (f : CircleTwoL2) (k : ℤ) :
    circleTwoFourierBasis.repr (fourierMultiplierL2 a ha f) k =
      a k * circleTwoFourierBasis.repr f k := by
  simp only [fourierMultiplierL2, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Diagonal action of `fourierMultiplierL2 a ha` on every Fourier Hilbert basis mode `k : ℤ`. -/
theorem fourierMultiplierL2_basis (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C) (k : ℤ) :
    fourierMultiplierL2 a ha (circleTwoFourierBasis k) = a k • circleTwoFourierBasis k := by
  apply circleTwoFourierBasis.repr.injective
  ext l
  rw [fourierMultiplierL2_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self, lp.single_apply]
  by_cases h : l = k
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Exact infinite `L²(AddCircle 2)` Fourier series representation of `fourierMultiplierL2 a ha f`
(`Eq:rep1`). -/
theorem hasSum_fourierMultiplierL2 (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C)
    (f : CircleTwoL2) :
    HasSum
      (fun k : ℤ ↦ (a k * circleTwoFourierBasis.repr f k) • circleTwoFourierBasis k)
      (fourierMultiplierL2 a ha f) := by
  simpa only [fourierMultiplierL2_repr] using
    circleTwoFourierBasis.hasSum_repr (fourierMultiplierL2 a ha f)

/-- Every bounded Fourier multiplier operator `fourierMultiplierL2 a ha` commutes with all spatial
translations `circleTwoShift φ` on full `CircleTwoL2` (`Eq:shift`, `Eq:rep1`). -/
theorem fourierMultiplierL2_comp_shift (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C)
    (φ : AddCircle (2 : ℝ)) (f : CircleTwoL2) :
    fourierMultiplierL2 a ha (circleTwoShift φ f) =
      circleTwoShift φ (fourierMultiplierL2 a ha f) := by
  apply circleTwoFourierBasis.repr.injective
  ext k
  simp only [fourierMultiplierL2_repr, circleTwoShift_repr]
  ring

/-- Characterization of bounded shift-invariant operators on `L²(AddCircle 2)` (`Eq:rep1`):
every bounded linear operator `A : CircleTwoL2 →L[ℂ] CircleTwoL2` commuting with all spatial
translations `circleTwoShift φ` is a bounded Fourier multiplier `fourierMultiplierL2 a ha`. -/
theorem shiftInvariant_eq_fourierMultiplierL2 (A : CircleTwoL2 →L[ℂ] CircleTwoL2)
    (hshift : ∀ (φ : AddCircle (2 : ℝ)) (f : CircleTwoL2),
      A (circleTwoShift φ f) = circleTwoShift φ (A f)) :
    let a : ℤ → ℂ := fun k ↦ circleTwoFourierBasis.repr (A (circleTwoFourierBasis k)) k
    ∃ ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C, A = fourierMultiplierL2 a ha := by
  intro a
  have hdiag : ∀ k : ℤ, A (circleTwoFourierBasis k) = a k • circleTwoFourierBasis k := fun k ↦ by
    apply circleTwoFourierBasis.repr.injective
    ext l
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
      lp.single_apply]
    by_cases hlk : l = k
    · subst hlk; simp [a]
    · rw [Pi.single_eq_of_ne hlk, mul_zero]
      have hne : l - k ≠ 0 := sub_ne_zero.mpr hlk
      set φ : AddCircle (2 : ℝ) := (((2 : ℝ) / 2 / (l - k : ℤ) : ℝ) : AddCircle (2 : ℝ))
      have hcomm := congrArg (fun g : CircleTwoL2 ↦ circleTwoFourierBasis.repr g l)
        (hshift φ (circleTwoFourierBasis k))
      rw [circleTwoShift_basis, map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        circleTwoShift_repr] at hcomm
      have hneg : @fourier (2 : ℝ) (l - k) φ = -1 := by
        have hhalf :=
          fourier_add_half_inv_index (T := (2 : ℝ)) hne (by norm_num) (0 : AddCircle (2 : ℝ))
        simpa [φ, fourier_eval_zero] using hhalf
      have hratio : @fourier (2 : ℝ) l φ = -@fourier (2 : ℝ) k φ := by
        have hadd : l = (l - k) + k := by ring
        conv_lhs => rw [hadd, fourier_add, hneg]
        ring
      rw [hratio] at hcomm
      have hfz : @fourier (2 : ℝ) k φ ≠ 0 := by
        rw [fourier_apply]
        exact Circle.coe_ne_zero _
      have hdouble : @fourier (2 : ℝ) k φ *
          (2 * circleTwoFourierBasis.repr (A (circleTwoFourierBasis k)) l) = 0 := by
        linear_combination hcomm
      have h2 : (2 : ℂ) * circleTwoFourierBasis.repr (A (circleTwoFourierBasis k)) l = 0 :=
        (mul_eq_zero.mp hdouble).resolve_left hfz
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C := by
    refine ⟨‖A‖, fun k ↦ ?_⟩
    have hnorm_e : ‖circleTwoFourierBasis k‖ = 1 :=
      circleTwoFourierBasis.orthonormal.1 k
    calc ‖a k‖ = ‖A (circleTwoFourierBasis k)‖ := by
          rw [hdiag k, norm_smul, hnorm_e, mul_one]
      _ ≤ ‖A‖ * ‖circleTwoFourierBasis k‖ := A.le_opNorm _
      _ = ‖A‖ := by rw [hnorm_e, mul_one]
  refine ⟨ha, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  have h1 : HasSum
      (fun k : ℤ ↦ circleTwoFourierBasis.repr f k • A (circleTwoFourierBasis k)) (A f) := by
    simpa only [map_smul] using A.hasSum (circleTwoFourierBasis.hasSum_repr f)
  have h2 : HasSum
      (fun k : ℤ ↦ circleTwoFourierBasis.repr f k • A (circleTwoFourierBasis k))
      (fourierMultiplierL2 a ha f) := by
    have hsum := hasSum_fourierMultiplierL2 a ha f
    refine hsum.congr_fun fun k ↦ ?_
    rw [hdiag k, smul_smul, mul_comm]
  exact h1.unique h2

/-- Closed-form optimal wavenumber multiplier for continuous-space shift-invariant piDMD
(`Eq:circulantContSol`). -/
noncomputable def contOptMultiplier {m : Type*} [Fintype m]
    (XHat YHat : ℤ → m → ℂ) (k : ℤ) : ℂ :=
  (∑ j : m, YHat k j * star (XHat k j)) / ((∑ j : m, ‖XHat k j‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `contOptMultiplier`. -/
theorem contOptMultiplier_def {m : Type*} [Fintype m] (XHat YHat : ℤ → m → ℂ) :
    contOptMultiplier XHat YHat =
      fun k : ℤ ↦
        (∑ j : m, YHat k j * star (XHat k j)) / ((∑ j : m, ‖XHat k j‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `contOptMultiplier`. -/
@[simp]
theorem contOptMultiplier_apply {m : Type*} [Fintype m] (XHat YHat : ℤ → m → ℂ) (k : ℤ) :
    contOptMultiplier XHat YHat k =
      (∑ j : m, YHat k j * star (XHat k j)) / ((∑ j : m, ‖XHat k j‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Optimal Fourier multiplier `a_opt k` directly from snapshot functions `u v : m → CircleTwoL2`
(`Eq:circulantContSol`). -/
noncomputable def contOptMultiplierL2 {m : Type*} [Fintype m]
    (u v : m → CircleTwoL2) (k : ℤ) : ℂ :=
  contOptMultiplier
    (fun k j ↦ circleTwoFourierBasis.repr (u j) k)
    (fun k j ↦ circleTwoFourierBasis.repr (v j) k) k

/-- Definitional unfolding of `contOptMultiplierL2`. -/
theorem contOptMultiplierL2_def {m : Type*} [Fintype m] (u v : m → CircleTwoL2) :
    contOptMultiplierL2 u v =
      fun k : ℤ ↦
        (∑ j : m, circleTwoFourierBasis.repr (v j) k * star (circleTwoFourierBasis.repr (u j) k)) /
          ((∑ j : m, ‖circleTwoFourierBasis.repr (u j) k‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `contOptMultiplierL2`. -/
@[simp]
theorem contOptMultiplierL2_apply {m : Type*} [Fintype m] (u v : m → CircleTwoL2) (k : ℤ) :
    contOptMultiplierL2 u v k =
      (∑ j : m, circleTwoFourierBasis.repr (v j) k * star (circleTwoFourierBasis.repr (u j) k)) /
        ((∑ j : m, ‖circleTwoFourierBasis.repr (u j) k‖ ^ 2 : ℝ) : ℂ) := by
  rfl

private lemma hasSum_contPiDMD_residual {m : Type*} [Fintype m]
    (u v : m → CircleTwoL2) (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C) :
    HasSum
      (fun k : ℤ ↦
        ∑ j : m, ‖circleTwoFourierBasis.repr (v j) k -
          a k * circleTwoFourierBasis.repr (u j) k‖ ^ 2)
      (∑ j : m, ‖v j - fourierMultiplierL2 a ha (u j)‖ ^ 2) := by
  refine hasSum_sum fun j _ ↦ ?_
  have h := hasSum_sq_norm_repr_circleTwoL2 (v j - fourierMultiplierL2 a ha (u j))
  refine h.congr_fun fun k ↦ ?_
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, fourierMultiplierL2_repr]

private lemma summable_contPiDMD_opt_residual {m : Type*} [Fintype m]
    (u v : m → CircleTwoL2) :
    Summable (fun k : ℤ ↦
      ∑ j : m, ‖circleTwoFourierBasis.repr (v j) k -
        contOptMultiplierL2 u v k * circleTwoFourierBasis.repr (u j) k‖ ^ 2) := by
  have hv : Summable (fun k : ℤ ↦ ∑ j : m, ‖circleTwoFourierBasis.repr (v j) k‖ ^ 2) :=
    (hasSum_sum fun j _ ↦ hasSum_sq_norm_repr_circleTwoL2 (v j)).summable
  refine Summable.of_nonneg_of_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun k ↦ ?_) hv
  have hsq := row_sq_residual_complete_square
    (fun j : m ↦ circleTwoFourierBasis.repr (u j) k)
    (fun j : m ↦ circleTwoFourierBasis.repr (v j) k) 0
  dsimp only at hsq
  simp only [zero_mul, sub_zero, zero_sub, norm_neg] at hsq
  rw [← contOptMultiplierL2_apply] at hsq
  have hnn : 0 ≤ ‖contOptMultiplierL2 u v k‖ ^ 2 *
      ∑ j : m, ‖circleTwoFourierBasis.repr (u j) k‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Exact infinite-series wavenumber decoupling of the continuous-space shift-invariant piDMD
objective on full `L²(AddCircle 2)` (`Eq:circulantCont2`). -/
theorem contPiDMD_residual_decouple {m : Type*} [Fintype m]
    (u v : m → CircleTwoL2) (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C) :
    ∑ j : m, ‖v j - fourierMultiplierL2 a ha (u j)‖ ^ 2 =
      ∑' k : ℤ, ∑ j : m,
        ‖circleTwoFourierBasis.repr (v j) k -
          a k * circleTwoFourierBasis.repr (u j) k‖ ^ 2 :=
  (hasSum_contPiDMD_residual u v a ha).tsum_eq.symm

/-- Unconditional lower bound on full `L²(AddCircle 2)`: for any snapshots `u v : m → CircleTwoL2`
and any bounded multiplier `a : ℤ → ℂ`, the decoupled infinite series at `contOptMultiplierL2 u v`
lower-bounds the snapshot residual (`Eq:circulantContSol`). -/
theorem contPiDMD_optMultiplier_lower_bound {m : Type*} [Fintype m]
    (u v : m → CircleTwoL2) (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C) :
    ∑' k : ℤ, ∑ j : m,
        ‖circleTwoFourierBasis.repr (v j) k -
          contOptMultiplierL2 u v k * circleTwoFourierBasis.repr (u j) k‖ ^ 2 ≤
      ∑ j : m, ‖v j - fourierMultiplierL2 a ha (u j)‖ ^ 2 := by
  rw [contPiDMD_residual_decouple]
  refine (summable_contPiDMD_opt_residual u v).tsum_le_tsum (fun k ↦ ?_)
    (hasSum_contPiDMD_residual u v a ha).summable
  have hsq := row_sq_residual_complete_square
    (fun j : m ↦ circleTwoFourierBasis.repr (u j) k)
    (fun j : m ↦ circleTwoFourierBasis.repr (v j) k) (a k)
  dsimp only at hsq
  rw [← contOptMultiplierL2_apply] at hsq
  have hnn : 0 ≤ ‖a k - contOptMultiplierL2 u v k‖ ^ 2 *
      ∑ j : m, ‖circleTwoFourierBasis.repr (u j) k‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Exact global optimality on full `L²(AddCircle 2)`: whenever `contOptMultiplierL2 u v` is
bounded, `fourierMultiplierL2 (contOptMultiplierL2 u v) ha_opt` attains the global minimum of the
continuous-space shift-invariant piDMD objective over all bounded multipliers (`Eq:circulantCont`,
`Eq:circulantContSol`). -/
theorem contPiDMD_optMultiplier_minimizes {m : Type*} [Fintype m]
    (u v : m → CircleTwoL2)
    (ha_opt : ∃ C : ℝ, ∀ k : ℤ, ‖contOptMultiplierL2 u v k‖ ≤ C)
    (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C) :
    ∑ j : m, ‖v j - fourierMultiplierL2 (contOptMultiplierL2 u v) ha_opt (u j)‖ ^ 2 ≤
      ∑ j : m, ‖v j - fourierMultiplierL2 a ha (u j)‖ ^ 2 := by
  rw [contPiDMD_residual_decouple u v (contOptMultiplierL2 u v) ha_opt]
  exact contPiDMD_optMultiplier_lower_bound u v a ha

/-- Direct operator-level optimality (`Eq:circulantCont`, `Eq:circulantContSol`): whenever
`contOptMultiplierL2 u v` is bounded, `fourierMultiplierL2 (contOptMultiplierL2 u v) ha_opt`
minimizes the snapshot residual over EVERY bounded shift-invariant operator
`A : CircleTwoL2 →L[ℂ] CircleTwoL2`. -/
theorem contPiDMD_optMultiplier_minimizes_shiftInvariant {m : Type*} [Fintype m]
    (u v : m → CircleTwoL2)
    (ha_opt : ∃ C : ℝ, ∀ k : ℤ, ‖contOptMultiplierL2 u v k‖ ≤ C)
    (A : CircleTwoL2 →L[ℂ] CircleTwoL2)
    (hshift : ∀ (φ : AddCircle (2 : ℝ)) (f : CircleTwoL2),
      A (circleTwoShift φ f) = circleTwoShift φ (A f)) :
    ∑ j : m, ‖v j - fourierMultiplierL2 (contOptMultiplierL2 u v) ha_opt (u j)‖ ^ 2 ≤
      ∑ j : m, ‖v j - A (u j)‖ ^ 2 := by
  rcases shiftInvariant_eq_fourierMultiplierL2 A hshift with ⟨ha, hA⟩
  rw [hA]
  exact contPiDMD_optMultiplier_minimizes u v ha_opt _ ha

/-- Pointwise minimum-norm property on full `ℤ`: any bounded multiplier `a` attaining the minimum
`L²(AddCircle 2)` snapshot residual satisfies `‖contOptMultiplierL2 u v k‖ ≤ ‖a k‖` for every
wavenumber `k : ℤ` (`Eq:circulantContSol`). -/
theorem contPiDMD_optMultiplier_minNorm_pointwise {m : Type*} [Fintype m]
    (u v : m → CircleTwoL2) (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C)
    (hmin :
      ∑ j : m, ‖v j - fourierMultiplierL2 a ha (u j)‖ ^ 2 ≤
        ∑' k : ℤ, ∑ j : m,
          ‖circleTwoFourierBasis.repr (v j) k -
            contOptMultiplierL2 u v k * circleTwoFourierBasis.repr (u j) k‖ ^ 2)
    (k : ℤ) :
    ‖contOptMultiplierL2 u v k‖ ≤ ‖a k‖ := by
  let f₁ : ℤ → ℝ := fun l ↦
    ∑ j : m, ‖circleTwoFourierBasis.repr (v j) l -
      a l * circleTwoFourierBasis.repr (u j) l‖ ^ 2
  let f₀ : ℤ → ℝ := fun l ↦
    ∑ j : m, ‖circleTwoFourierBasis.repr (v j) l -
      contOptMultiplierL2 u v l * circleTwoFourierBasis.repr (u j) l‖ ^ 2
  let d : ℤ → ℝ := fun l ↦
    ‖a l - contOptMultiplierL2 u v l‖ ^ 2 *
      ∑ j : m, ‖circleTwoFourierBasis.repr (u j) l‖ ^ 2
  have hf₁ : Summable f₁ := (hasSum_contPiDMD_residual u v a ha).summable
  have hf₀ : Summable f₀ := summable_contPiDMD_opt_residual u v
  have hpoint : ∀ l : ℤ, d l = f₁ l - f₀ l := fun l ↦ by
    have hsq := row_sq_residual_complete_square
      (fun j : m ↦ circleTwoFourierBasis.repr (u j) l)
      (fun j : m ↦ circleTwoFourierBasis.repr (v j) l) (a l)
    dsimp only at hsq
    rw [← contOptMultiplierL2_apply] at hsq
    dsimp only [d, f₁, f₀]
    linarith
  have hd_sum : Summable d := by
    simpa only [← funext hpoint] using hf₁.sub hf₀
  have hd_nn : ∀ l : ℤ, 0 ≤ d l := fun _ ↦
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have htsum_le : ∑' l : ℤ, d l ≤ 0 := by
    have heq : ∑' l : ℤ, d l = (∑' l : ℤ, f₁ l) - ∑' l : ℤ, f₀ l := by
      simpa only [← funext hpoint] using hf₁.tsum_sub hf₀
    rw [contPiDMD_residual_decouple] at hmin
    linarith
  have htsum_eq : ∑' l : ℤ, d l = 0 :=
    le_antisymm htsum_le (tsum_nonneg hd_nn)
  have hzero : d k = 0 :=
    le_antisymm (htsum_eq ▸ hd_sum.le_tsum k fun l _ ↦ hd_nn l) (hd_nn k)
  rcases mul_eq_zero.mp hzero with hdiff | hden
  · rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))]
  · have hopt0 : contOptMultiplierL2 u v k = 0 := by
      rw [contOptMultiplierL2_apply, hden, Complex.ofReal_zero, div_zero]
    rw [hopt0, norm_zero]
    exact norm_nonneg _

/-- `ℓ²(ℤ)` minimum-norm property: among all `ℓ²(ℤ)` bounded multipliers attaining the minimum
`L²(AddCircle 2)` snapshot residual, `contOptMultiplierL2 u v` has minimum squared `ℓ²(ℤ)` norm
(`Eq:circulantContSol`). -/
theorem contPiDMD_optMultiplier_minNorm_tsum {m : Type*} [Fintype m]
    (u v : m → CircleTwoL2) (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ k : ℤ, ‖a k‖ ≤ C)
    (ha_l2 : Summable (fun k : ℤ ↦ ‖a k‖ ^ 2))
    (hmin :
      ∑ j : m, ‖v j - fourierMultiplierL2 a ha (u j)‖ ^ 2 ≤
        ∑' k : ℤ, ∑ j : m,
          ‖circleTwoFourierBasis.repr (v j) k -
            contOptMultiplierL2 u v k * circleTwoFourierBasis.repr (u j) k‖ ^ 2) :
    ∑' k : ℤ, ‖contOptMultiplierL2 u v k‖ ^ 2 ≤ ∑' k : ℤ, ‖a k‖ ^ 2 := by
  have hle : ∀ k : ℤ, ‖contOptMultiplierL2 u v k‖ ^ 2 ≤ ‖a k‖ ^ 2 := fun k ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (contPiDMD_optMultiplier_minNorm_pointwise u v a ha hmin k) 2
  have hopt_l2 : Summable (fun k : ℤ ↦ ‖contOptMultiplierL2 u v k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle ha_l2
  exact hopt_l2.tsum_le_tsum hle ha_l2

/-! ### Appendix A.4 (`Ap:circulantTLS`): Circulant Total Least Squares -/

/-- Squared Frobenius norm of a horizontally concatenated block matrix `[A B]` equals
`‖A‖ ^ 2 + ‖B‖ ^ 2` (`Eq:procrustesTLS`). -/
theorem frobenius_norm_sq_fromCols {𝕜 m n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n₁] [Fintype n₂] (A : Matrix m n₁ 𝕜) (B : Matrix m n₂ 𝕜) :
    ‖Matrix.fromCols A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_sum_type]
  rfl

/-- Unitary DFT equivalence of the circulant TLS constraint
(`Eq:procrustesTLS` ↔ `Eq:procrustesTLSCirc`). -/
theorem circulant_tls_constraint_iff {n : ℕ} {m : Type*} [NeZero n]
    (aHat : Fin n → ℂ) (X Y ΔX ΔY : Matrix (Fin n) m ℂ) :
    (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ) * (X + ΔX) = Y + ΔY ↔
      Matrix.diagonal aHat * ((fourierMatrix n)ᴴ * X + (fourierMatrix n)ᴴ * ΔX) =
        (fourierMatrix n)ᴴ * Y + (fourierMatrix n)ᴴ * ΔY := by
  constructor
  · intro h
    have h1 := congrArg (fun M ↦ (fourierMatrix n)ᴴ * M) h
    simp only [Matrix.mul_add] at h1
    simpa only [← Matrix.mul_assoc, fourierMatrix_conjTranspose_mul, Matrix.one_mul,
      Matrix.mul_add] using h1
  · intro h
    have h1 := congrArg (fun M ↦ fourierMatrix n * M) h
    have hlhs :
        fourierMatrix n *
            (Matrix.diagonal aHat * ((fourierMatrix n)ᴴ * X + (fourierMatrix n)ᴴ * ΔX)) =
          (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ) * (X + ΔX) := by
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    have hrhs :
        fourierMatrix n * ((fourierMatrix n)ᴴ * Y + (fourierMatrix n)ᴴ * ΔY) = Y + ΔY := by
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, fourierMatrix_mul_conjTranspose,
        Matrix.one_mul]
    rw [hlhs, hrhs] at h1
    exact h1

/-- Row-wise decoupling of the circulant TLS constraint into `n` independent wavenumber equations
(`Eq:procrustesTLSCirc`). -/
theorem circulant_tls_constraint_iff_rows {n : ℕ} {m : Type*} [NeZero n]
    (aHat : Fin n → ℂ) (X Y ΔX ΔY : Matrix (Fin n) m ℂ) :
    (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ) * (X + ΔX) = Y + ΔY ↔
      ∀ (j : Fin n) (k : m),
        aHat j * (((fourierMatrix n)ᴴ * X) j k + ((fourierMatrix n)ᴴ * ΔX) j k) =
          ((fourierMatrix n)ᴴ * Y) j k + ((fourierMatrix n)ᴴ * ΔY) j k := by
  rw [circulant_tls_constraint_iff]
  constructor
  · intro h j k
    simpa [Matrix.diagonal_mul] using congrArg (fun M : Matrix (Fin n) m ℂ ↦ M j k) h
  · intro h
    ext j k
    simpa [Matrix.diagonal_mul] using h j k

/-- Unitary DFT decoupling of the circulant TLS Frobenius objective
(`Eq:procrustesTLS` ↔ `Eq:procrustesTLSCirc`). -/
theorem circulant_tls_objective_eq {n : ℕ} {m : Type*} [NeZero n] [Fintype m]
    (ΔX ΔY : Matrix (Fin n) m ℂ) :
    ‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2 =
      ∑ j : Fin n,
        (∑ k : m, ‖((fourierMatrix n)ᴴ * ΔX) j k‖ ^ 2 +
          ∑ k : m, ‖((fourierMatrix n)ᴴ * ΔY) j k‖ ^ 2) := by
  have hU : (fourierMatrix n)ᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [fourierMatrix_conjTranspose]
    exact Matrix.dftMatrix_mem_unitaryGroup n
  rw [← frobenius_norm_sq_mul_unitary_left hU ΔX, ← frobenius_norm_sq_mul_unitary_left hU ΔY,
    frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.sum_add_distrib]

/-- Explicit minimum-norm perturbation `Δx` for `a * (x + Δx) = y + Δy`. -/
noncomputable def tlsOptDeltaX {m : Type*} (a : ℂ) (x y : m → ℂ) (k : m) : ℂ :=
  (star a / ((1 + ‖a‖ ^ 2 : ℝ) : ℂ)) * (y k - a * x k)

/-- Definitional unfolding of `tlsOptDeltaX`. -/
theorem tlsOptDeltaX_def {m : Type*} (a : ℂ) (x y : m → ℂ) :
    tlsOptDeltaX a x y =
      fun k : m ↦ (star a / ((1 + ‖a‖ ^ 2 : ℝ) : ℂ)) * (y k - a * x k) := by
  rfl

/-- Pointwise evaluation of `tlsOptDeltaX`. -/
@[simp]
theorem tlsOptDeltaX_apply {m : Type*} (a : ℂ) (x y : m → ℂ) (k : m) :
    tlsOptDeltaX a x y k = (star a / ((1 + ‖a‖ ^ 2 : ℝ) : ℂ)) * (y k - a * x k) := by
  rfl

/-- Explicit minimum-norm perturbation `Δy` for `a * (x + Δx) = y + Δy`. -/
noncomputable def tlsOptDeltaY {m : Type*} (a : ℂ) (x y : m → ℂ) (k : m) : ℂ :=
  -((1 / ((1 + ‖a‖ ^ 2 : ℝ) : ℂ)) * (y k - a * x k))

/-- Definitional unfolding of `tlsOptDeltaY`. -/
theorem tlsOptDeltaY_def {m : Type*} (a : ℂ) (x y : m → ℂ) :
    tlsOptDeltaY a x y =
      fun k : m ↦ -((1 / ((1 + ‖a‖ ^ 2 : ℝ) : ℂ)) * (y k - a * x k)) := by
  rfl

/-- Pointwise evaluation of `tlsOptDeltaY`. -/
@[simp]
theorem tlsOptDeltaY_apply {m : Type*} (a : ℂ) (x y : m → ℂ) (k : m) :
    tlsOptDeltaY a x y k = -((1 / ((1 + ‖a‖ ^ 2 : ℝ) : ℂ)) * (y k - a * x k)) := by
  rfl

private lemma complex_lagrange_tls_identity (a u v : ℂ) :
    ‖a * u - v‖ ^ 2 + ‖u + star a * v‖ ^ 2 = (1 + ‖a‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  repeat rw [← Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_sub, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul]
  have hstar : Complex.normSq (star a) = Complex.normSq a := by
    rw [Complex.star_def, Complex.normSq_conj]
  have hcross : (u * (starRingEnd ℂ) (star a * v)).re = (a * u * (starRingEnd ℂ) v).re := by
    simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    congr 1
    ring
  rw [hstar, hcross]
  ring

/-- Lower bound for the per-wavenumber scalar TLS perturbation cost: any feasible `(Δx, Δy)`
satisfying `a * (x + Δx) = y + Δy` has squared cost at least `‖y - a x‖² / (1 + ‖a‖²)`. -/
theorem scalar_tls_cost_le {m : Type*} [Fintype m] (a : ℂ) (x y Δx Δy : m → ℂ)
    (h : ∀ k : m, a * (x k + Δx k) = y k + Δy k) :
    (∑ k : m, ‖y k - a * x k‖ ^ 2) / (1 + ‖a‖ ^ 2) ≤
      (∑ k : m, ‖Δx k‖ ^ 2) + (∑ k : m, ‖Δy k‖ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ‖a‖ ^ 2 := by positivity
  rw [div_le_iff₀ hpos, mul_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hres : y k - a * x k = a * Δx k - Δy k := by linear_combination -(h k)
  rw [hres]
  linarith [complex_lagrange_tls_identity a (Δx k) (Δy k), sq_nonneg ‖Δx k + star a * Δy k‖]

/-- `(tlsOptDeltaX, tlsOptDeltaY)` satisfies `a * (x + Δx) = y + Δy`. -/
theorem scalar_tls_optPerturb_feasible {m : Type*} (a : ℂ) (x y : m → ℂ) (k : m) :
    a * (x k + tlsOptDeltaX a x y k) = y k + tlsOptDeltaY a x y k := by
  have hden : ((1 + ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hmul : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hcoeff :
      a * (star a / ((1 + ‖a‖ ^ 2 : ℝ) : ℂ)) + 1 / ((1 + ‖a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← mul_div_assoc, hmul, ← add_div, add_comm]
    have hnum : (1 : ℂ) + ((‖a‖ ^ 2 : ℝ) : ℂ) = ((1 + ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hnum, div_self hden]
  simp only [tlsOptDeltaX_apply, tlsOptDeltaY_apply]
  linear_combination (y k - a * x k) * hcoeff

/-- `(tlsOptDeltaX, tlsOptDeltaY)` attains the exact scalar TLS cost `‖y - a x‖² / (1 + ‖a‖²)`. -/
theorem scalar_tls_optPerturb_cost {m : Type*} [Fintype m] (a : ℂ) (x y : m → ℂ) :
    (∑ k : m, ‖tlsOptDeltaX a x y k‖ ^ 2) + (∑ k : m, ‖tlsOptDeltaY a x y k‖ ^ 2) =
      (∑ k : m, ‖y k - a * x k‖ ^ 2) / (1 + ‖a‖ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ‖a‖ ^ 2 := by positivity
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [tlsOptDeltaX_apply, tlsOptDeltaY_apply, norm_neg, norm_mul, norm_div, norm_star,
    norm_one, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  field_simp [hpos.ne']
  ring

/-- Complete decoupled circulant TLS optimality for fixed Fourier eigenvalues `aHat`
(`Eq:procrustesTLS` ↔ `Eq:procrustesTLSCirc`). -/
theorem circulant_tls_min_cost {n : ℕ} {m : Type*} [NeZero n] [Fintype m]
    (aHat : Fin n → ℂ) (X Y : Matrix (Fin n) m ℂ) :
    (∀ ΔX ΔY : Matrix (Fin n) m ℂ,
      (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ) * (X + ΔX) = Y + ΔY →
        ∑ j : Fin n,
          (∑ k : m,
            ‖((fourierMatrix n)ᴴ * Y) j k - aHat j * ((fourierMatrix n)ᴴ * X) j k‖ ^ 2) /
            (1 + ‖aHat j‖ ^ 2) ≤
          ‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2) ∧
    ∃ ΔX ΔY : Matrix (Fin n) m ℂ,
      (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ) * (X + ΔX) = Y + ΔY ∧
      ‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2 =
        ∑ j : Fin n,
          (∑ k : m,
            ‖((fourierMatrix n)ᴴ * Y) j k - aHat j * ((fourierMatrix n)ᴴ * X) j k‖ ^ 2) /
            (1 + ‖aHat j‖ ^ 2) := by
  set XHat := (fourierMatrix n)ᴴ * X
  set YHat := (fourierMatrix n)ᴴ * Y
  constructor
  · intro ΔX ΔY hfeas
    rw [circulant_tls_objective_eq]
    have hrows := (circulant_tls_constraint_iff_rows aHat X Y ΔX ΔY).mp hfeas
    exact Finset.sum_le_sum fun j _ ↦ scalar_tls_cost_le (aHat j) (XHat j) (YHat j)
      (((fourierMatrix n)ᴴ * ΔX) j) (((fourierMatrix n)ᴴ * ΔY) j) (hrows j)
  · let ΔXHat : Matrix (Fin n) m ℂ :=
      Matrix.of fun j k ↦ tlsOptDeltaX (aHat j) (XHat j) (YHat j) k
    let ΔYHat : Matrix (Fin n) m ℂ :=
      Matrix.of fun j k ↦ tlsOptDeltaY (aHat j) (XHat j) (YHat j) k
    have hinv : ∀ M : Matrix (Fin n) m ℂ, (fourierMatrix n)ᴴ * (fourierMatrix n * M) = M :=
      fun M ↦ by rw [← Matrix.mul_assoc, fourierMatrix_conjTranspose_mul, Matrix.one_mul]
    refine ⟨fourierMatrix n * ΔXHat, fourierMatrix n * ΔYHat, ?_, ?_⟩
    · rw [circulant_tls_constraint_iff_rows]
      intro j k
      rw [hinv ΔXHat, hinv ΔYHat]
      exact scalar_tls_optPerturb_feasible (aHat j) (XHat j) (YHat j) k
    · rw [circulant_tls_objective_eq, hinv ΔXHat, hinv ΔYHat]
      exact Finset.sum_congr rfl fun j _ ↦ scalar_tls_optPerturb_cost (aHat j) (XHat j) (YHat j)

/-- Smallest eigenvalue of the `2 × 2` Hermitian Gram matrix of `(x, y)` (the minimum squared TLS
cost for a single wavenumber row in `Eq:procrustesTLSCirc`). -/
noncomputable def scalarTLSMinVal {m : Type*} [Fintype m] (x y : m → ℂ) : ℝ :=
  ((∑ k : m, ‖x k‖ ^ 2) + (∑ k : m, ‖y k‖ ^ 2) -
    Real.sqrt (((∑ k : m, ‖x k‖ ^ 2) - (∑ k : m, ‖y k‖ ^ 2)) ^ 2 +
      4 * ‖∑ k : m, y k * star (x k)‖ ^ 2)) / 2

/-- Definitional unfolding of `scalarTLSMinVal`. -/
theorem scalarTLSMinVal_def {m : Type*} [Fintype m] (x y : m → ℂ) :
    scalarTLSMinVal x y =
      ((∑ k : m, ‖x k‖ ^ 2) + (∑ k : m, ‖y k‖ ^ 2) -
        Real.sqrt (((∑ k : m, ‖x k‖ ^ 2) - (∑ k : m, ‖y k‖ ^ 2)) ^ 2 +
          4 * ‖∑ k : m, y k * star (x k)‖ ^ 2)) / 2 := by
  rfl

private lemma sum_norm_sq_sub_mul_expand {m : Type*} [Fintype m] (x y : m → ℂ) (a : ℂ) :
    ∑ k : m, ‖y k - a * x k‖ ^ 2 =
      (∑ k : m, ‖y k‖ ^ 2) - 2 * (a * star (∑ k : m, y k * star (x k))).re +
        ‖a‖ ^ 2 * ∑ k : m, ‖x k‖ ^ 2 := by
  have hterm : ∀ k : m,
      ‖y k - a * x k‖ ^ 2 =
        ‖y k‖ ^ 2 - 2 * (a * star (y k * star (x k))).re + ‖a‖ ^ 2 * ‖x k‖ ^ 2 := fun k ↦ by
    repeat rw [← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_sub, Complex.normSq_mul]
    have hre : (y k * (starRingEnd ℂ) (a * x k)).re = (a * star (y k * star (x k))).re := by
      rw [← Complex.conj_re (y k * (starRingEnd ℂ) (a * x k))]
      simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      congr 1
      ring
    linarith [hre]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 2
  congr 1
  rw [star_sum, Finset.mul_sum, Complex.re_sum]

private lemma scalarTLS_gram_props (sx sy r : ℝ) :
    let D : ℝ := Real.sqrt ((sx - sy) ^ 2 + 4 * r ^ 2)
    let lam : ℝ := (sx + sy - D) / 2
    0 ≤ sx - lam ∧ 0 ≤ sy - lam ∧ (sx - lam) * (sy - lam) = r ^ 2 := by
  intro D lam
  have hlam : lam = (sx + sy - D) / 2 := rfl
  have hDsq : D ^ 2 = (sx - sy) ^ 2 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
  have hDge : |sx - sy| ≤ D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  refine ⟨by linarith [neg_abs_le (sx - sy)], by linarith [le_abs_self (sx - sy)], ?_⟩
  have hcalc : (sx - lam) * (sy - lam) = (D ^ 2 - (sx - sy) ^ 2) / 4 := by rw [hlam]; ring
  rw [hcalc, hDsq]
  ring

/-- Lower bound for the scalar TLS objective over all multipliers `a : ℂ`:
`scalarTLSMinVal x y ≤ ‖y - a x‖² / (1 + ‖a‖²)`. -/
theorem scalar_tls_rayleigh_lower_bound {m : Type*} [Fintype m] (x y : m → ℂ) (a : ℂ) :
    scalarTLSMinVal x y ≤ (∑ k : m, ‖y k - a * x k‖ ^ 2) / (1 + ‖a‖ ^ 2) := by
  set sx : ℝ := ∑ k : m, ‖x k‖ ^ 2
  set sy : ℝ := ∑ k : m, ‖y k‖ ^ 2
  set z : ℂ := ∑ k : m, y k * star (x k)
  set D : ℝ := Real.sqrt ((sx - sy) ^ 2 + 4 * ‖z‖ ^ 2)
  set lam : ℝ := (sx + sy - D) / 2
  rcases scalarTLS_gram_props sx sy ‖z‖ with ⟨h1, h2, hprod⟩
  change 0 ≤ sx - lam at h1
  change 0 ≤ sy - lam at h2
  change (sx - lam) * (sy - lam) = ‖z‖ ^ 2 at hprod
  have hpos : (0 : ℝ) < 1 + ‖a‖ ^ 2 := by positivity
  rw [scalarTLSMinVal_def, le_div_iff₀ hpos]
  change lam * (1 + ‖a‖ ^ 2) ≤ ∑ k : m, ‖y k - a * x k‖ ^ 2
  rw [sum_norm_sq_sub_mul_expand]
  have hre_le : (a * star z).re ≤ ‖a‖ * ‖z‖ := by
    calc (a * star z).re ≤ ‖a * star z‖ := Complex.re_le_norm _
      _ = ‖a‖ * ‖z‖ := by rw [norm_mul, norm_star]
  have hrt : Real.sqrt (sx - lam) * Real.sqrt (sy - lam) = ‖z‖ := by
    rw [← Real.sqrt_mul h1, hprod, Real.sqrt_sq (norm_nonneg z)]
  have hexp :
      (Real.sqrt (sx - lam) * ‖a‖ - Real.sqrt (sy - lam)) ^ 2 =
        (sx - lam) * ‖a‖ ^ 2 - 2 * ‖a‖ * ‖z‖ + (sy - lam) := by
    have hcalc :
        (Real.sqrt (sx - lam) * ‖a‖ - Real.sqrt (sy - lam)) ^ 2 =
          (Real.sqrt (sx - lam)) ^ 2 * ‖a‖ ^ 2 -
            2 * ‖a‖ * (Real.sqrt (sx - lam) * Real.sqrt (sy - lam)) +
              (Real.sqrt (sy - lam)) ^ 2 := by ring
    rw [hcalc, Real.sq_sqrt h1, Real.sq_sqrt h2, hrt]
  linarith [sq_nonneg (Real.sqrt (sx - lam) * ‖a‖ - Real.sqrt (sy - lam))]

/-- Generic attainment of the scalar TLS optimum (`Eq:procrustesTLSCirc`): whenever
`∑ y_k x_k^* ≠ 0` or `‖y‖² ≤ ‖x‖²`, an explicit multiplier attains `scalarTLSMinVal x y`. -/
theorem scalar_tls_rayleigh_attained {m : Type*} [Fintype m] (x y : m → ℂ)
    (hgen : (∑ k : m, y k * star (x k)) ≠ 0 ∨ ∑ k : m, ‖y k‖ ^ 2 ≤ ∑ k : m, ‖x k‖ ^ 2) :
    ∃ a : ℂ, (∑ k : m, ‖y k - a * x k‖ ^ 2) / (1 + ‖a‖ ^ 2) = scalarTLSMinVal x y := by
  set sx : ℝ := ∑ k : m, ‖x k‖ ^ 2
  set sy : ℝ := ∑ k : m, ‖y k‖ ^ 2
  set z : ℂ := ∑ k : m, y k * star (x k)
  set D : ℝ := Real.sqrt ((sx - sy) ^ 2 + 4 * ‖z‖ ^ 2)
  set lam : ℝ := (sx + sy - D) / 2
  rcases scalarTLS_gram_props sx sy ‖z‖ with ⟨h1, _, hprod⟩
  change 0 ≤ sx - lam at h1
  change (sx - lam) * (sy - lam) = ‖z‖ ^ 2 at hprod
  by_cases hα : sx - lam = 0
  · refine ⟨0, ?_⟩
    have hz0 : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← hprod, hα, zero_mul]))
    have hsy_le : sy ≤ sx := hgen.resolve_left (not_not.mpr hz0)
    have hD_eq : D = sx - sy := by
      simp only [D, hz0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact Real.sqrt_sq (sub_nonneg.mpr hsy_le)
    rw [scalarTLSMinVal_def]
    simp only [zero_mul, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, div_one]
    change sy = lam
    simp only [lam, hD_eq]
    ring
  · have hα_pos : 0 < sx - lam := lt_of_le_of_ne h1 (Ne.symm hα)
    refine ⟨z / ((sx - lam : ℝ) : ℂ), ?_⟩
    set a : ℂ := z / ((sx - lam : ℝ) : ℂ)
    have hpos : (0 : ℝ) < 1 + ‖a‖ ^ 2 := by positivity
    rw [scalarTLSMinVal_def, div_eq_iff hpos.ne']
    change ∑ k : m, ‖y k - a * x k‖ ^ 2 = lam * (1 + ‖a‖ ^ 2)
    rw [sum_norm_sq_sub_mul_expand]
    have ha_norm : ‖a‖ ^ 2 = ‖z‖ ^ 2 / (sx - lam) ^ 2 := by
      simp only [a, norm_div, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, div_pow]
    have ha_re : (a * star z).re = ‖z‖ ^ 2 / (sx - lam) := by
      have hmul : a * star z = ((‖z‖ ^ 2 / (sx - lam) : ℝ) : ℂ) := by
        simp only [a, div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj',
          Complex.ofReal_div, Complex.ofReal_pow]
      rw [hmul, Complex.ofReal_re]
    change sy - 2 * (a * star z).re + ‖a‖ ^ 2 * sx = lam * (1 + ‖a‖ ^ 2)
    rw [ha_re, ha_norm]
    field_simp [hα_pos.ne']
    nlinarith [hprod]

/-! ### Appendix A.4 (`Ap:circulantTLS`): DFT Noise Statistics -/

/-- Complex variance `Var_ℂ(Z) = Var(Re Z) + Var(Im Z)` (`appendices.tex:310,319`). -/
noncomputable def complexVar {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → ℂ) (ℙ : MeasureTheory.Measure Ω) : ℝ :=
  ProbabilityTheory.variance (fun ω ↦ (Z ω).re) ℙ +
    ProbabilityTheory.variance (fun ω ↦ (Z ω).im) ℙ

/-- Definitional unfolding of `complexVar`. -/
theorem complexVar_def {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → ℂ) (ℙ : MeasureTheory.Measure Ω) :
    complexVar Z ℙ =
      ProbabilityTheory.variance (fun ω ↦ (Z ω).re) ℙ +
        ProbabilityTheory.variance (fun ω ↦ (Z ω).im) ℙ := by
  rfl

/-- Hermitian complex covariance `Cov_ℂ(Z, W)` via real and imaginary components
(`appendices.tex:312`). -/
noncomputable def complexCov {Ω : Type*} [MeasurableSpace Ω]
    (Z W : Ω → ℂ) (ℙ : MeasureTheory.Measure Ω) : ℂ :=
  ((ProbabilityTheory.covariance (fun ω ↦ (Z ω).re) (fun ω ↦ (W ω).re) ℙ +
      ProbabilityTheory.covariance (fun ω ↦ (Z ω).im) (fun ω ↦ (W ω).im) ℙ : ℝ) : ℂ) +
    Complex.I *
      ((ProbabilityTheory.covariance (fun ω ↦ (Z ω).im) (fun ω ↦ (W ω).re) ℙ -
        ProbabilityTheory.covariance (fun ω ↦ (Z ω).re) (fun ω ↦ (W ω).im) ℙ : ℝ) : ℂ)

/-- Definitional unfolding of `complexCov`. -/
theorem complexCov_def {Ω : Type*} [MeasurableSpace Ω]
    (Z W : Ω → ℂ) (ℙ : MeasureTheory.Measure Ω) :
    complexCov Z W ℙ =
      ((ProbabilityTheory.covariance (fun ω ↦ (Z ω).re) (fun ω ↦ (W ω).re) ℙ +
          ProbabilityTheory.covariance (fun ω ↦ (Z ω).im) (fun ω ↦ (W ω).im) ℙ : ℝ) : ℂ) +
        Complex.I *
          ((ProbabilityTheory.covariance (fun ω ↦ (Z ω).im) (fun ω ↦ (W ω).re) ℙ -
            ProbabilityTheory.covariance (fun ω ↦ (Z ω).re) (fun ω ↦ (W ω).im) ℙ : ℝ) : ℂ) := by
  rfl

private lemma memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.MemLp (f i) 2 μ) :
    MeasureTheory.MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [hadd]
    exact h1.add h2

private lemma unitary_row_re_im_sq_sum {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    ∑ r : Fin n, ((U i r).re ^ 2 + (U i r).im ^ 2) = 1 := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hii := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i i).re) hUU
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hii
  rw [← hii]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma covariance_linearComb_whiteNoise {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {n : ℕ} {σSq : ℝ}
    (N : Fin n → Ω → ℝ) (hL2 : ∀ r, MeasureTheory.MemLp (N r) 2 ℙ)
    (hvar : ∀ r, ProbabilityTheory.variance (N r) ℙ = σSq)
    (hcov : ∀ r s, r ≠ s → ProbabilityTheory.covariance (N r) (N s) ℙ = 0)
    (a b : Fin n → ℝ) :
    ProbabilityTheory.covariance
      (fun ω ↦ ∑ r : Fin n, a r * N r ω) (fun ω ↦ ∑ s : Fin n, b s * N s ω) ℙ =
      (∑ r : Fin n, a r * b r) * σSq := by
  rw [ProbabilityTheory.covariance_fun_sum_fun_sum (fun r ↦ (hL2 r).const_mul (a r))
    (fun s ↦ (hL2 s).const_mul (b s)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      ProbabilityTheory.covariance_self (hL2 r).aemeasurable, hvar r]
    ring
  · intro s _ hsr
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      hcov r s (Ne.symm hsr), mul_zero, mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma covariance_linearComb_cross_zero {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {n : ℕ}
    (R S : Fin n → Ω → ℝ) (hRL2 : ∀ r, MeasureTheory.MemLp (R r) 2 ℙ)
    (hSL2 : ∀ s, MeasureTheory.MemLp (S s) 2 ℙ)
    (hRS : ∀ r s, ProbabilityTheory.covariance (R r) (S s) ℙ = 0)
    (a b : Fin n → ℝ) :
    ProbabilityTheory.covariance
      (fun ω ↦ ∑ r : Fin n, a r * R r ω) (fun ω ↦ ∑ s : Fin n, b s * S s ω) ℙ = 0 := by
  rw [ProbabilityTheory.covariance_fun_sum_fun_sum (fun r ↦ (hRL2 r).const_mul (a r))
    (fun s ↦ (hSL2 s).const_mul (b s))]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
    hRS r s, mul_zero, mul_zero]

private lemma variance_linearComb_whiteNoise {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {n : ℕ} {σSq : ℝ}
    (N : Fin n → Ω → ℝ) (hL2 : ∀ r, MeasureTheory.MemLp (N r) 2 ℙ)
    (hvar : ∀ r, ProbabilityTheory.variance (N r) ℙ = σSq)
    (hcov : ∀ r s, r ≠ s → ProbabilityTheory.covariance (N r) (N s) ℙ = 0)
    (a : Fin n → ℝ) :
    ProbabilityTheory.variance (fun ω ↦ ∑ r : Fin n, a r * N r ω) ℙ =
      (∑ r : Fin n, a r ^ 2) * σSq := by
  rw [ProbabilityTheory.variance_fun_sum (fun r ↦ (hL2 r).const_mul (a r)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      ProbabilityTheory.covariance_self (hL2 r).aemeasurable, hvar r]
    ring
  · intro s _ hsr
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      hcov r s (Ne.symm hsr), mul_zero, mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma re_sum_mul_ofReal {n : ℕ} (u : Fin n → ℂ) (x : Fin n → ℝ) :
    (∑ r : Fin n, u r * (x r : ℂ)).re = ∑ r : Fin n, (u r).re * x r := by
  simp [Complex.re_sum]

private lemma im_sum_mul_ofReal {n : ℕ} (u : Fin n → ℂ) (x : Fin n → ℝ) :
    (∑ r : Fin n, u r * (x r : ℂ)).im = ∑ r : Fin n, (u r).im * x r := by
  simp [Complex.im_sum]

/-- Every unit complex linear combination of uncorrelated equal-variance real noise preserves total
complex variance `σSq` (`appendices.tex:318-319`). -/
theorem complexVar_linearComb_whiteNoise {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {n : ℕ} {σSq : ℝ}
    (N : Fin n → Ω → ℝ) (hL2 : ∀ r, MeasureTheory.MemLp (N r) 2 ℙ)
    (hvar : ∀ r, ProbabilityTheory.variance (N r) ℙ = σSq)
    (hcov : ∀ r s, r ≠ s → ProbabilityTheory.covariance (N r) (N s) ℙ = 0)
    (u : Fin n → ℂ) (hu : ∑ r : Fin n, ‖u r‖ ^ 2 = 1) :
    complexVar (fun ω ↦ ∑ r : Fin n, u r * (N r ω : ℂ)) ℙ = σSq := by
  rw [complexVar_def]
  simp_rw [re_sum_mul_ofReal, im_sum_mul_ofReal]
  rw [variance_linearComb_whiteNoise N hL2 hvar hcov (fun r ↦ (u r).re),
    variance_linearComb_whiteNoise N hL2 hvar hcov (fun r ↦ (u r).im),
    ← add_mul, ← Finset.sum_add_distrib]
  have hnorm : ∑ r : Fin n, ((u r).re ^ 2 + (u r).im ^ 2) = 1 := by
    rw [← hu]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm, one_mul]

/-- Orthogonal complex linear combinations of uncorrelated equal-variance real noise have zero
Hermitian complex covariance. -/
theorem complexCov_linearComb_whiteNoise_orthogonal {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {n : ℕ} {σSq : ℝ}
    (N : Fin n → Ω → ℝ) (hL2 : ∀ r, MeasureTheory.MemLp (N r) 2 ℙ)
    (hvar : ∀ r, ProbabilityTheory.variance (N r) ℙ = σSq)
    (hcov : ∀ r s, r ≠ s → ProbabilityTheory.covariance (N r) (N s) ℙ = 0)
    (u v : Fin n → ℂ) (horth : ∑ r : Fin n, u r * star (v r) = 0) :
    complexCov (fun ω ↦ ∑ r : Fin n, u r * (N r ω : ℂ))
      (fun ω ↦ ∑ r : Fin n, v r * (N r ω : ℂ)) ℙ = 0 := by
  rw [complexCov_def]
  simp_rw [re_sum_mul_ofReal, im_sum_mul_ofReal]
  rw [covariance_linearComb_whiteNoise N hL2 hvar hcov (fun r ↦ (u r).re) (fun r ↦ (v r).re),
    covariance_linearComb_whiteNoise N hL2 hvar hcov (fun r ↦ (u r).im) (fun r ↦ (v r).im),
    covariance_linearComb_whiteNoise N hL2 hvar hcov (fun r ↦ (u r).im) (fun r ↦ (v r).re),
    covariance_linearComb_whiteNoise N hL2 hvar hcov (fun r ↦ (u r).re) (fun r ↦ (v r).im)]
  have hre0 : ∑ r : Fin n, ((u r).re * (v r).re + (u r).im * (v r).im) = 0 := by
    have h := congrArg Complex.re horth
    rw [Complex.re_sum, Complex.zero_re] at h
    simpa [Complex.star_def, Complex.mul_re] using h
  have him0 : ∑ r : Fin n, ((u r).im * (v r).re - (u r).re * (v r).im) = 0 := by
    have h := congrArg Complex.im horth
    rw [Complex.im_sum, Complex.zero_im] at h
    rw [← h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [← add_mul, ← Finset.sum_add_distrib, hre0, zero_mul, ← sub_mul, ← Finset.sum_sub_distrib,
    him0, zero_mul]
  simp

/-- DFT invariance of uncorrelated equal-variance measurement noise in circulant TLS
(`appendices.tex:309-320`): `R̃ = ℱᴴ R` and `S̃ = ℱᴴ S` satisfy
`Var_ℂ(R̃_i) = Var_ℂ(S̃_i) = σSq`, `Cov_ℂ(R̃_i, S̃_{i'}) = 0`, and zero cross-wavenumber covariance
for `i ≠ i'`. -/
theorem dft_circulantTLS_noise_invariance {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {n : ℕ} [NeZero n] {σSq : ℝ} (R S : Fin n → Ω → ℝ)
    (hRL2 : ∀ r, MeasureTheory.MemLp (R r) 2 ℙ) (hSL2 : ∀ r, MeasureTheory.MemLp (S r) 2 ℙ)
    (hRvar : ∀ r, ProbabilityTheory.variance (R r) ℙ = σSq)
    (hSvar : ∀ r, ProbabilityTheory.variance (S r) ℙ = σSq)
    (hRcov : ∀ r s, r ≠ s → ProbabilityTheory.covariance (R r) (R s) ℙ = 0)
    (hScov : ∀ r s, r ≠ s → ProbabilityTheory.covariance (S r) (S s) ℙ = 0)
    (hRScov : ∀ r s, ProbabilityTheory.covariance (R r) (S s) ℙ = 0) :
    let RTilde : Fin n → Ω → ℂ := fun i ω ↦ ∑ r : Fin n, (fourierMatrix n)ᴴ i r * (R r ω : ℂ)
    let STilde : Fin n → Ω → ℂ := fun i ω ↦ ∑ r : Fin n, (fourierMatrix n)ᴴ i r * (S r ω : ℂ)
    (∀ i : Fin n, complexVar (RTilde i) ℙ = σSq ∧ complexVar (STilde i) ℙ = σSq) ∧
    (∀ i i' : Fin n, i ≠ i' →
      complexCov (RTilde i) (RTilde i') ℙ = 0 ∧ complexCov (STilde i) (STilde i') ℙ = 0) ∧
    (∀ i i' : Fin n, complexCov (RTilde i) (STilde i') ℙ = 0) := by
  intro RTilde STilde
  have hrow_ip : ∀ i i' : Fin n,
      ∑ r : Fin n, (fourierMatrix n)ᴴ i r * star ((fourierMatrix n)ᴴ i' r) =
        if i = i' then 1 else 0 := fun i i' ↦ by
    have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i')
      (fourierMatrix_conjTranspose_mul n)
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    convert hmul using 1
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.conjTranspose_apply]
  have hunit : ∀ i : Fin n, ∑ r : Fin n, ‖(fourierMatrix n)ᴴ i r‖ ^ 2 = 1 := fun i ↦ by
    have h := congrArg Complex.re (hrow_ip i i)
    simp only [↓reduceIte, Complex.one_re, Complex.re_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  refine ⟨fun i ↦ ⟨complexVar_linearComb_whiteNoise R hRL2 hRvar hRcov _ (hunit i),
      complexVar_linearComb_whiteNoise S hSL2 hSvar hScov _ (hunit i)⟩,
    fun i i' hii' ↦ ?_, fun i i' ↦ ?_⟩
  · have horth : ∑ r : Fin n, (fourierMatrix n)ᴴ i r * star ((fourierMatrix n)ᴴ i' r) = 0 := by
      simpa [hii'] using hrow_ip i i'
    exact ⟨complexCov_linearComb_whiteNoise_orthogonal R hRL2 hRvar hRcov _ _ horth,
      complexCov_linearComb_whiteNoise_orthogonal S hSL2 hSvar hScov _ _ horth⟩
  · rw [complexCov_def]
    simp_rw [RTilde, STilde, re_sum_mul_ofReal, im_sum_mul_ofReal]
    rw [covariance_linearComb_cross_zero R S hRL2 hSL2 hRScov,
      covariance_linearComb_cross_zero R S hRL2 hSL2 hRScov,
      covariance_linearComb_cross_zero R S hRL2 hSL2 hRScov,
      covariance_linearComb_cross_zero R S hRL2 hSL2 hRScov]
    simp

/-- For any non-DC, non-Nyquist DFT mode (`j ≠ 0` and `2 * j ≠ n`), the sum of squares of the
entries in row `j` of `(fourierMatrix n)ᴴ` vanishes. -/
theorem dft_row_sq_sum_eq_zero {n : ℕ} [NeZero n] (j : Fin n)
    (hj0 : j.val ≠ 0) (hjhalf : 2 * j.val ≠ n) :
    ∑ r : Fin n, ((fourierMatrix n)ᴴ j r) ^ 2 = 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set w : ℂ := Complex.exp (-4 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ))
  have hterm : ∀ r : Fin n, ((fourierMatrix n)ᴴ j r) ^ 2 = (n : ℂ)⁻¹ * w ^ r.val := fun r ↦ by
    rw [fourierMatrix_conjTranspose, Matrix.dftMatrix_apply, mul_pow]
    have hsqrt : ((Real.sqrt n : ℂ)⁻¹) ^ 2 = (n : ℂ)⁻¹ := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
    rw [hsqrt, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ w ^ k)]
  have hw_ne : w ≠ 1 := by
    intro hw1
    rcases Complex.exp_eq_one_iff.mp hw1 with ⟨k, hk⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul : (-2 * (j.val : ℂ)) = (k : ℂ) * (n : ℂ) := by
      apply mul_right_cancel₀ h2piI
      linear_combination (div_eq_iff hn).mp hk
    have hint : (-2 * (j.val : ℤ)) = k * (n : ℤ) := by exact_mod_cast hmul
    have hlt : 2 * j.val < 2 * n := by omega
    have hpos : 0 < 2 * j.val := by omega
    have hk_eq : k = -1 := by
      have : k < 0 := by nlinarith
      have : -2 < k := by nlinarith
      omega
    rw [hk_eq] at hint
    omega
  have hwn : w ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (n : ℂ) * (-4 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ)) =
        ((-2 * (j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn]; push_cast; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [geom_sum_eq hw_ne, hwn, sub_self, zero_div, mul_zero]

/-- For real white noise `N` of variance `σSq`, every non-DC, non-Nyquist DFT mode splits variance
equally (`σSq / 2` each) between real and imaginary parts with zero real-imaginary covariance. -/
theorem dft_real_whiteNoise_re_im_split {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {n : ℕ} [NeZero n] {σSq : ℝ} (N : Fin n → Ω → ℝ)
    (hL2 : ∀ r, MeasureTheory.MemLp (N r) 2 ℙ)
    (hvar : ∀ r, ProbabilityTheory.variance (N r) ℙ = σSq)
    (hcov : ∀ r s, r ≠ s → ProbabilityTheory.covariance (N r) (N s) ℙ = 0)
    (j : Fin n) (hj0 : j.val ≠ 0) (hjhalf : 2 * j.val ≠ n) :
    let Z : Ω → ℂ := fun ω ↦ ∑ r : Fin n, (fourierMatrix n)ᴴ j r * (N r ω : ℂ)
    ProbabilityTheory.variance (fun ω ↦ (Z ω).re) ℙ = σSq / 2 ∧
    ProbabilityTheory.variance (fun ω ↦ (Z ω).im) ℙ = σSq / 2 ∧
    ProbabilityTheory.covariance (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) ℙ = 0 := by
  intro Z
  set u : Fin n → ℂ := fun r ↦ (fourierMatrix n)ᴴ j r
  have hsq0 : ∑ r : Fin n, (u r) ^ 2 = 0 := dft_row_sq_sum_eq_zero j hj0 hjhalf
  have hU : (fourierMatrix n)ᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [fourierMatrix_conjTranspose]
    exact Matrix.dftMatrix_mem_unitaryGroup n
  have hunit : ∑ r : Fin n, ((u r).re ^ 2 + (u r).im ^ 2) = 1 :=
    unitary_row_re_im_sq_sum hU j
  have hdiff0 : ∑ r : Fin n, ((u r).re ^ 2 - (u r).im ^ 2) = 0 := by
    have h := congrArg Complex.re hsq0
    rw [Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [sq, Complex.mul_re]
  have hcross0 : ∑ r : Fin n, (u r).re * (u r).im = 0 := by
    have h := congrArg Complex.im hsq0
    rw [Complex.im_sum, Complex.zero_im] at h
    have h2 : 2 * ∑ r : Fin n, (u r).re * (u r).im = 0 := by
      rw [Finset.mul_sum, ← h]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [sq, Complex.mul_im]; ring
    linarith
  rw [Finset.sum_add_distrib] at hunit
  rw [Finset.sum_sub_distrib] at hdiff0
  have hre : ∑ r : Fin n, (u r).re ^ 2 = 1 / 2 := by linarith
  have him : ∑ r : Fin n, (u r).im ^ 2 = 1 / 2 := by linarith
  simp_rw [Z, re_sum_mul_ofReal, im_sum_mul_ofReal]
  rw [variance_linearComb_whiteNoise N hL2 hvar hcov (fun r ↦ (u r).re),
    variance_linearComb_whiteNoise N hL2 hvar hcov (fun r ↦ (u r).im),
    covariance_linearComb_whiteNoise N hL2 hvar hcov (fun r ↦ (u r).re) (fun r ↦ (u r).im),
    hre, him, hcross0, zero_mul]
  exact ⟨by ring, by ring, rfl⟩

/-- For circularly symmetric complex white noise `N = N_R + i N_I`, EVERY row of ANY unitary
matrix `U` (including DC and Nyquist DFT rows) preserves componentwise variance `σSq` and zero
real-imaginary covariance. -/
theorem unitary_circular_whiteNoise_invariance {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {n : ℕ} {σSq : ℝ} (NR NI : Fin n → Ω → ℝ)
    (hRL2 : ∀ r, MeasureTheory.MemLp (NR r) 2 ℙ) (hIL2 : ∀ r, MeasureTheory.MemLp (NI r) 2 ℙ)
    (hRvar : ∀ r, ProbabilityTheory.variance (NR r) ℙ = σSq)
    (hIvar : ∀ r, ProbabilityTheory.variance (NI r) ℙ = σSq)
    (hRcov : ∀ r s, r ≠ s → ProbabilityTheory.covariance (NR r) (NR s) ℙ = 0)
    (hIcov : ∀ r s, r ≠ s → ProbabilityTheory.covariance (NI r) (NI s) ℙ = 0)
    (hRIcov : ∀ r s, ProbabilityTheory.covariance (NR r) (NI s) ℙ = 0)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    let Z : Ω → ℂ := fun ω ↦ ∑ r : Fin n, U i r * ((NR r ω : ℂ) + Complex.I * (NI r ω : ℂ))
    ProbabilityTheory.variance (fun ω ↦ (Z ω).re) ℙ = σSq ∧
    ProbabilityTheory.variance (fun ω ↦ (Z ω).im) ℙ = σSq ∧
    ProbabilityTheory.covariance (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) ℙ = 0 := by
  intro Z
  have hunit := unitary_row_re_im_sq_sum hU i
  let X1 : Ω → ℝ := fun ω ↦ ∑ r : Fin n, (U i r).re * NR r ω
  let X2 : Ω → ℝ := fun ω ↦ ∑ r : Fin n, (-(U i r).im) * NI r ω
  let Y1 : Ω → ℝ := fun ω ↦ ∑ r : Fin n, (U i r).im * NR r ω
  let Y2 : Ω → ℝ := fun ω ↦ ∑ r : Fin n, (U i r).re * NI r ω
  have hRe : (fun ω ↦ (Z ω).re) = X1 + X2 := by
    ext ω
    simp only [Z, X1, X2, Pi.add_apply, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]
    ring
  have hIm : (fun ω ↦ (Z ω).im) = Y1 + Y2 := by
    ext ω
    simp only [Z, Y1, Y2, Pi.add_apply, Complex.im_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]
    ring
  have hX1L2 := memLp_finset_sum_fun Finset.univ fun r _ ↦ (hRL2 r).const_mul (U i r).re
  have hX2L2 := memLp_finset_sum_fun Finset.univ fun r _ ↦ (hIL2 r).const_mul (-(U i r).im)
  have hY1L2 := memLp_finset_sum_fun Finset.univ fun r _ ↦ (hRL2 r).const_mul (U i r).im
  have hY2L2 := memLp_finset_sum_fun Finset.univ fun r _ ↦ (hIL2 r).const_mul (U i r).re
  have hIRcov : ∀ r s, ProbabilityTheory.covariance (NI r) (NR s) ℙ = 0 := fun r s ↦ by
    rw [ProbabilityTheory.covariance_comm, hRIcov s r]
  have hvar_add : ∀ (A B : Ω → ℝ), MeasureTheory.MemLp A 2 ℙ → MeasureTheory.MemLp B 2 ℙ →
      ProbabilityTheory.covariance A B ℙ = 0 →
      ProbabilityTheory.variance (A + B) ℙ =
        ProbabilityTheory.variance A ℙ + ProbabilityTheory.variance B ℙ := fun A B hA hB hAB ↦ by
    rw [← ProbabilityTheory.covariance_self (hA.add hB).aemeasurable,
      ProbabilityTheory.covariance_add_left hA hB (hA.add hB),
      ProbabilityTheory.covariance_add_right hA hA hB,
      ProbabilityTheory.covariance_add_right hB hA hB,
      ProbabilityTheory.covariance_self hA.aemeasurable,
      ProbabilityTheory.covariance_self hB.aemeasurable,
      ProbabilityTheory.covariance_comm B A, hAB, add_zero, zero_add]
  rw [hRe, hIm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hvar_add X1 X2 hX1L2 hX2L2 (covariance_linearComb_cross_zero NR NI hRL2 hIL2 hRIcov _ _),
      variance_linearComb_whiteNoise NR hRL2 hRvar hRcov,
      variance_linearComb_whiteNoise NI hIL2 hIvar hIcov, ← add_mul, ← Finset.sum_add_distrib]
    simp only [neg_sq]
    rw [hunit, one_mul]
  · rw [hvar_add Y1 Y2 hY1L2 hY2L2 (covariance_linearComb_cross_zero NR NI hRL2 hIL2 hRIcov _ _),
      variance_linearComb_whiteNoise NR hRL2 hRvar hRcov,
      variance_linearComb_whiteNoise NI hIL2 hIvar hIcov, ← add_mul, ← Finset.sum_add_distrib]
    have hunit' : ∑ r : Fin n, ((U i r).im ^ 2 + (U i r).re ^ 2) = 1 := by
      rw [← hunit]; exact Finset.sum_congr rfl fun r _ ↦ add_comm _ _
    rw [hunit', one_mul]
  · rw [ProbabilityTheory.covariance_add_left hX1L2 hX2L2 (hY1L2.add hY2L2),
      ProbabilityTheory.covariance_add_right hX1L2 hY1L2 hY2L2,
      ProbabilityTheory.covariance_add_right hX2L2 hY1L2 hY2L2,
      covariance_linearComb_cross_zero NR NI hRL2 hIL2 hRIcov _ _,
      covariance_linearComb_cross_zero NI NR hIL2 hRL2 hIRcov _ _, add_zero, zero_add,
      covariance_linearComb_whiteNoise NR hRL2 hRvar hRcov,
      covariance_linearComb_whiteNoise NI hIL2 hIvar hIcov, ← add_mul, ← Finset.sum_add_distrib]
    have hcancel : ∑ r : Fin n, ((U i r).re * (U i r).im + -(U i r).im * (U i r).re) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by ring
    rw [hcancel, zero_mul]

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness instantiating continuous-space Fourier piDMD on genuine infinite-support
`CircleTwoL2` snapshots (`Ap:nufft`), circulant total least-squares exact attainment
(`Ap:circulantTLS`), and non-DC/non-Nyquist DFT row square-sum vanishing on concrete nonzero
data. -/
theorem circulantFourierTLS_nonvacuous :
    (∃ u v : Fin 2 → CircleTwoL2,
      (∀ k : ℤ, circleTwoFourierBasis.repr (u 0) k ≠ 0) ∧
      contOptMultiplierL2 u v 0 = 2 ∧
      contOptMultiplierL2 u v 1 = 3 ∧
      ∃ ha_opt : ∃ C : ℝ, ∀ k : ℤ, ‖contOptMultiplierL2 u v k‖ ≤ C,
        ∑ j : Fin 2, ‖v j - fourierMultiplierL2 (contOptMultiplierL2 u v) ha_opt (u j)‖ ^ 2 = 0) ∧
    (∃ ΔX ΔY : Matrix (Fin 2) (Fin 2) ℂ,
      (fourierMatrix 2 * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℂ)) * (fourierMatrix 2)ᴴ) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ΔX) =
          ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) + ΔY ∧
      ‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2 = 1) ∧
    (∑ r : Fin 3, ((fourierMatrix 3)ᴴ ⟨1, by decide⟩ r) ^ 2 = 0) := by
  refine ⟨?_, ?_, dft_row_sq_sum_eq_zero (n := 3) ⟨1, by decide⟩ (by decide) (by decide)⟩
  · have hgeom : Summable (fun k : ℤ ↦ ((1 / 4 : ℝ)) ^ k.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨?_, ?_⟩
      · simpa using summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)
      · simpa using summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)
    have hmem : Memℓp (fun k : ℤ ↦ ((1 / 2 : ℂ)) ^ k.natAbs) 2 := by
      rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ENNReal).toReal)]
      simp only [ENNReal.toReal_ofNat]
      have hterm : ∀ k : ℤ, ‖((1 / 2 : ℂ)) ^ k.natAbs‖ ^ (2 : ℝ) = (1 / 4 : ℝ) ^ k.natAbs :=
        fun k ↦ by
          rw [norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Real.rpow_two,
            ← pow_mul, mul_comm, pow_mul]
          norm_num
      simpa only [hterm] using hgeom
    let u₀ : CircleTwoL2 :=
      circleTwoFourierBasis.repr.symm ⟨fun k : ℤ ↦ ((1 / 2 : ℂ)) ^ k.natAbs, hmem⟩
    let aTrue : ℤ → ℂ := fun k ↦ if Even k then (2 : ℂ) else (3 : ℂ)
    have haTrue : ∃ C : ℝ, ∀ k : ℤ, ‖aTrue k‖ ≤ C := ⟨3, fun k ↦ by
      dsimp only [aTrue]
      split_ifs <;> norm_num⟩
    let u : Fin 2 → CircleTwoL2 := fun j ↦ if j = 0 then u₀ else circleTwoFourierBasis 0
    let v : Fin 2 → CircleTwoL2 := fun j ↦ fourierMultiplierL2 aTrue haTrue (u j)
    have hu0_repr : ∀ k : ℤ, circleTwoFourierBasis.repr (u 0) k = ((1 / 2 : ℂ)) ^ k.natAbs :=
      fun k ↦ by
        simp only [u, ↓reduceIte, u₀, LinearIsometryEquiv.apply_symm_apply]
    have hu0_ne : ∀ k : ℤ, circleTwoFourierBasis.repr (u 0) k ≠ 0 := fun k ↦ by
      rw [hu0_repr k]
      exact pow_ne_zero _ (by norm_num)
    have hopt_eq : ∀ k : ℤ, contOptMultiplierL2 u v k = aTrue k := fun k ↦ by
      rw [contOptMultiplierL2_apply]
      have hnum :
          ∑ j : Fin 2,
            circleTwoFourierBasis.repr (v j) k * star (circleTwoFourierBasis.repr (u j) k) =
            aTrue k * ((∑ j : Fin 2, ‖circleTwoFourierBasis.repr (u j) k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [v]
        rw [fourierMultiplierL2_repr, mul_assoc, Complex.star_def, Complex.mul_conj',
          Complex.ofReal_pow]
      have hden_pos : (0 : ℝ) < ∑ j : Fin 2, ‖circleTwoFourierBasis.repr (u j) k‖ ^ 2 := by
        have h0 : 0 < ‖circleTwoFourierBasis.repr (u 0) k‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (hu0_ne k))
        have h1 : 0 ≤ ‖circleTwoFourierBasis.repr (u 1) k‖ ^ 2 := sq_nonneg _
        rw [Fin.sum_univ_two]
        linarith
      have hden_ne : ((∑ j : Fin 2, ‖circleTwoFourierBasis.repr (u j) k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hden_pos.ne'
      rw [hnum, mul_div_cancel_right₀ _ hden_ne]
    have haOpt : ∃ C : ℝ, ∀ k : ℤ, ‖contOptMultiplierL2 u v k‖ ≤ C := by
      rcases haTrue with ⟨C, hC⟩
      exact ⟨C, fun k ↦ by rw [hopt_eq k]; exact hC k⟩
    refine ⟨u, v, hu0_ne, ?_, ?_, haOpt, ?_⟩
    · rw [hopt_eq 0]; simp [aTrue]
    · rw [hopt_eq 1]; simp [aTrue]
    · rw [contPiDMD_residual_decouple]
      have hzero : ∀ k : ℤ,
          ∑ j : Fin 2,
            ‖circleTwoFourierBasis.repr (v j) k -
              contOptMultiplierL2 u v k * circleTwoFourierBasis.repr (u j) k‖ ^ 2 = 0 := fun k ↦ by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp only [v]
        rw [fourierMultiplierL2_repr, hopt_eq k, sub_self, norm_zero, zero_pow two_ne_zero]
      simp_rw [hzero]
      simp
  · rcases (circulant_tls_min_cost (fun _ : Fin 2 ↦ (1 : ℂ))
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).2 with
      ⟨ΔX, ΔY, hfeas, hcost⟩
    refine ⟨ΔX, ΔY, hfeas, ?_⟩
    rw [hcost]
    have hsub : ∀ j k : Fin 2,
        ((fourierMatrix 2)ᴴ * ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) j k -
          1 * ((fourierMatrix 2)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)) j k =
          (fourierMatrix 2)ᴴ j k := fun j k ↦ by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, one_mul]
      ring
    simp_rw [hsub, norm_one, one_pow]
    have hU : (fourierMatrix 2)ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [fourierMatrix_conjTranspose]
      exact Matrix.dftMatrix_mem_unitaryGroup 2
    have hnorm : ∑ j : Fin 2, ∑ k : Fin 2, ‖(fourierMatrix 2)ᴴ j k‖ ^ 2 = 2 := by
      rw [← frobenius_norm_sq_eq_sum]
      have h1 := frobenius_norm_sq_mul_unitary_left hU (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.mul_one] at h1
      rw [h1, frobenius_norm_sq_eq_sum]
      simp [Fin.sum_univ_two]
      norm_num
    rw [← Finset.sum_div, hnorm]
    norm_num

end

end Papers.arxiv_2112_04307
