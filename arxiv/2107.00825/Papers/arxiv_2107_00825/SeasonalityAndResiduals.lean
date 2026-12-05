module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mari Dahl Eggen, Kristina Rognlien Dahl,
   Sven Peter Näsholm, Steffen Mæland, "Stochastic modeling of stratospheric temperature",
   arXiv:2107.00825 (v1), https://arxiv.org/abs/2107.00825, DOI:
   https://doi.org/10.1007/s11004-021-09990-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.QuarticRouthHurwitz
public import PaperLib.Probability.Distributions.NormalInverseGaussian
public import PaperLib.Probability.LevyProcess.LinearLevyOU
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2107_00825.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Seasonality, Quartic Hurwitz Stability, Volatility Blending, and NIG Residuals

Formalization of Section 3 of *Stochastic modeling of stratospheric temperature*
(Mari Dahl Eggen, Kristina Rognlien Dahl, Sven Peter Näsholm, Steffen Mæland, `arXiv:2107.00825v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 3.2 (Seasonality function & Table 2)**: smoothness (`ContDiff ℝ ⊤` and `ContDiff ℝ 1`),
  compact-interval boundedness, exact 730-day Fourier periodicity plus linear trend, and the exact
  40-year stratospheric cooling value `-1.0512 K` of `table2Seasonality`.
* **Section 3.3 (Table 3 AR(4)/CAR(4), Hurwitz stability & long-run mean)**: exact `ar4ToCar4`
  evaluation on `table3Ar4` (comparing coordinates with `table3Car4`), quartic Routh–Hurwitz
  characterization of `(carMatrix α).IsHurwitzStable`, verification for both `table3Car4` and
  `ar4ToCar4 table3Ar4`, and exponential convergence of `E[S(t)] - Λ(t)` to `0` as `t → ∞` for a
  Hurwitz-stable CAR(4) process driven by a mean-zero Lévy process with `C¹` volatility.
* **Sections 3.1 & 3.4 (Residual variance, local variance & sigmoid-Fourier volatility)**:
  variance-vs-second-moment identities (`variance_eq_second_moment_sub_sq`,
  `variance_arResidual_eq_second_moment_sub_sq`), scaling to unit variance, nonnegativity and unique
  empirical-mean minimization of `localVariance`, window bounds and constancy for
  `localVarianceWindow`, analytic/monotonicity/asymptotic properties of `shiftedSigmoid`,
  `sigmoidBlend`, `seasonalVarFourier`, and `threeSeasonConnect`, and smoothness and positivity of
  the square-root volatility `t ↦ √(threeSeasonConnect f₁ f₂ f₃ t)`.
* **Section 3.4 (NIG residual scaling, moments, mixture & infinite divisibility)**: scaling law,
  zero-mean centering with exact positive variance, inverse-Gaussian normal variance–mean mixture
  representation, and convolution closure of `normalInvGaussianMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_00825

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.Operator ProbabilityTheory Topology

/-! ### 1. Seasonality Function Regularity, Boundedness, and 40-Year Cooling -/

section SeasonalityProperties

/-- The seasonality function `Λ(t)` is smooth (`ContDiff ℝ ⊤`, in particular `C^∞`). -/
theorem contDiff_seasonalityFunc {n : ℕ} (c₀ c₁ : ℝ) (cCos cSin : Fin n → ℝ) :
    ContDiff ℝ ⊤ (seasonalityFunc c₀ c₁ cCos cSin) := by
  rw [seasonalityFunc_def]
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ c₀ + c₁ * t) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hsum : ContDiff ℝ ⊤ (fun t : ℝ ↦ ∑ k : Fin n,
      (cCos k * Real.cos (((k.val : ℝ) + 1) * Real.pi * t / 365) +
        cSin k * Real.sin (((k.val : ℝ) + 1) * Real.pi * t / 365))) := by
    refine ContDiff.sum fun k _ ↦ ?_
    have harg : ContDiff ℝ ⊤ (fun t : ℝ ↦ ((k.val : ℝ) + 1) * Real.pi * t / 365) :=
      (contDiff_const.mul contDiff_id).div_const 365
    exact (contDiff_const.mul (Real.contDiff_cos.comp harg)).add
      (contDiff_const.mul (Real.contDiff_sin.comp harg))
  exact hlin.add hsum

/-- In particular, the seasonality function `Λ(t)` is continuously differentiable (`C¹`). -/
theorem contDiff_one_seasonalityFunc {n : ℕ} (c₀ c₁ : ℝ) (cCos cSin : Fin n → ℝ) :
    ContDiff ℝ 1 (seasonalityFunc c₀ c₁ cCos cSin) :=
  (contDiff_seasonalityFunc c₀ c₁ cCos cSin).of_le le_top

/-- The seasonality function `Λ(t)` is continuous on `ℝ`. -/
theorem continuous_seasonalityFunc {n : ℕ} (c₀ c₁ : ℝ) (cCos cSin : Fin n → ℝ) :
    Continuous (seasonalityFunc c₀ c₁ cCos cSin) :=
  (contDiff_seasonalityFunc c₀ c₁ cCos cSin).continuous

/-- Boundedness of the seasonality function `Λ(t)` on every compact interval `[0, T]`. -/
theorem bddOn_seasonalityFunc_Icc {n : ℕ} (c₀ c₁ : ℝ) (cCos cSin : Fin n → ℝ) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, |seasonalityFunc c₀ c₁ cCos cSin t| ≤ M := by
  refine ⟨|c₀| + |c₁| * max 0 T + ∑ k : Fin n, (|cCos k| + |cSin k|), ?_, fun t ht ↦ ?_⟩
  · have hsum : 0 ≤ ∑ k : Fin n, (|cCos k| + |cSin k|) :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    have hmax : 0 ≤ max (0 : ℝ) T := le_max_left 0 T
    positivity
  · rw [seasonalityFunc_apply]
    have hlin : |c₀ + c₁ * t| ≤ |c₀| + |c₁| * max 0 T := by
      calc |c₀ + c₁ * t| ≤ |c₀| + |c₁ * t| := abs_add_le c₀ (c₁ * t)
        _ = |c₀| + |c₁| * |t| := by rw [abs_mul]
        _ ≤ |c₀| + |c₁| * max 0 T := by
          gcongr
          rw [abs_of_nonneg ht.1]
          exact le_trans ht.2 (le_max_right 0 T)
    have htrig : |∑ k : Fin n,
        (cCos k * Real.cos (((k.val : ℝ) + 1) * Real.pi * t / 365) +
          cSin k * Real.sin (((k.val : ℝ) + 1) * Real.pi * t / 365))| ≤
        ∑ k : Fin n, (|cCos k| + |cSin k|) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
      calc |cCos k * Real.cos (((k.val : ℝ) + 1) * Real.pi * t / 365) +
            cSin k * Real.sin (((k.val : ℝ) + 1) * Real.pi * t / 365)|
          ≤ |cCos k * Real.cos (((k.val : ℝ) + 1) * Real.pi * t / 365)| +
              |cSin k * Real.sin (((k.val : ℝ) + 1) * Real.pi * t / 365)| := abs_add_le _ _
        _ = |cCos k| * |Real.cos (((k.val : ℝ) + 1) * Real.pi * t / 365)| +
              |cSin k| * |Real.sin (((k.val : ℝ) + 1) * Real.pi * t / 365)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |cCos k| * 1 + |cSin k| * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = |cCos k| + |cSin k| := by ring
    exact le_trans (abs_add_le _ _) (add_le_add hlin htrig)

/-- Shifting time by `730` days (two 365-day years) preserves the Fourier part of `Λ(t)` and
increments the linear trend by `730 * c₁`. -/
theorem seasonalityFunc_add_730 {n : ℕ} (c₀ c₁ : ℝ) (cCos cSin : Fin n → ℝ) (t : ℝ) :
    seasonalityFunc c₀ c₁ cCos cSin (t + 730) =
      seasonalityFunc c₀ c₁ cCos cSin t + 730 * c₁ := by
  simp only [seasonalityFunc_apply]
  have hsum :
      (∑ k : Fin n,
        (cCos k * Real.cos (((k.val : ℝ) + 1) * Real.pi * (t + 730) / 365) +
          cSin k * Real.sin (((k.val : ℝ) + 1) * Real.pi * (t + 730) / 365))) =
      ∑ k : Fin n,
        (cCos k * Real.cos (((k.val : ℝ) + 1) * Real.pi * t / 365) +
          cSin k * Real.sin (((k.val : ℝ) + 1) * Real.pi * t / 365)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : ((k.val : ℝ) + 1) * Real.pi * (t + 730) / 365 =
        ((k.val : ℝ) + 1) * Real.pi * t / 365 + ((k.val + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  rw [hsum]
  ring

/-- Shifting time by `m` two-year periods (`730 * m` days) changes `Λ(t)` by `730 * m * c₁`. -/
theorem seasonalityFunc_add_mul_730 {n : ℕ} (c₀ c₁ : ℝ) (cCos cSin : Fin n → ℝ) (t : ℝ) (m : ℕ) :
    seasonalityFunc c₀ c₁ cCos cSin (t + (m : ℝ) * 730) =
      seasonalityFunc c₀ c₁ cCos cSin t + (m : ℝ) * 730 * c₁ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hshift : t + ((m + 1 : ℕ) : ℝ) * 730 = (t + (m : ℝ) * 730) + 730 := by
      push_cast; ring
    rw [hshift, seasonalityFunc_add_730, ih]
    push_cast
    ring

/-- Over the 40-year (`14600`-day) dataset span, the fitted Table 2 seasonality function
decreases by exactly `-1.0512 K` (`-10512 / 10000 K`), matching the reported cooling of
approximately `1.05 K`. -/
theorem table2Seasonality_cooling_40yr (t : ℝ) :
    table2Seasonality (t + 14600) - table2Seasonality t = -10512 / 10000 := by
  rw [table2Seasonality_apply, table2Seasonality_apply]
  have h40 : t + (14600 : ℝ) = t + ((20 : ℕ) : ℝ) * 730 := by norm_num
  rw [h40, seasonalityFunc_add_mul_730, table2C1_def]
  norm_num

end SeasonalityProperties

/-! ### 2. Table 3 AR(4)/CAR(4) Parameters, Hurwitz Stability, and Long-Run Mean -/

section HurwitzStabilityAndLongRunMean

/-- Exact CAR(4) vector obtained from the rounded Table 3 AR(4) parameters `table3Ar4`. -/
theorem ar4ToCar4_table3Ar4 :
    ar4ToCar4 table3Ar4 = ![(245 / 100 : ℝ), 210 / 100, 57 / 100, 3 / 100] := by
  ext i
  fin_cases i <;> simp [table3Ar4_def] <;> norm_num

/-- Coordinates `0`, `1`, and `3` of `ar4ToCar4 table3Ar4` agree with `table3Car4`, while
coordinate `2` differs by the `0.01` rounding discrepancy (`0.57` vs `0.56`). -/
theorem ar4ToCar4_table3Ar4_vs_table3Car4 :
    ar4ToCar4 table3Ar4 0 = table3Car4 0 ∧
      ar4ToCar4 table3Ar4 1 = table3Car4 1 ∧
      ar4ToCar4 table3Ar4 2 - table3Car4 2 = 1 / 100 ∧
      ar4ToCar4 table3Ar4 3 = table3Car4 3 := by
  rw [ar4ToCar4_table3Ar4, table3Car4_def]
  norm_num

/-- Quartic Routh–Hurwitz characterization of Hurwitz stability for a `4 × 4` CAR(4)
companion matrix `carMatrix α`. -/
theorem isHurwitzStable_carMatrix_fin_four_iff (α : Fin 4 → ℝ) :
    (carMatrix α).IsHurwitzStable ↔
      0 < α 0 ∧ 0 < α 1 ∧ 0 < α 2 ∧ 0 < α 3 ∧
        α 2 < α 0 * α 1 ∧ α 2 ^ 2 + α 0 ^ 2 * α 3 < α 0 * α 1 * α 2 :=
  Matrix.isHurwitzStable_fin_four_iff_of_charpoly (charpoly_carMatrix_fin_four α)

/-- The fitted Table 3 CAR(4) companion matrix `carMatrix table3Car4` is Hurwitz stable
(all four eigenvalues have strictly negative real part). -/
theorem isHurwitzStable_carMatrix_table3Car4 : (carMatrix table3Car4).IsHurwitzStable := by
  rw [isHurwitzStable_carMatrix_fin_four_iff, table3Car4_def]
  norm_num

/-- The exact transformed CAR(4) companion matrix `carMatrix (ar4ToCar4 table3Ar4)` is also
Hurwitz stable. -/
theorem isHurwitzStable_carMatrix_ar4ToCar4_table3Ar4 :
    (carMatrix (ar4ToCar4 table3Ar4)).IsHurwitzStable := by
  rw [isHurwitzStable_carMatrix_fin_four_iff, ar4ToCar4_table3Ar4]
  norm_num

private lemma exp_matrix_congr {n : ℕ}
    {t₁ t₂ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ)}
    {tr₁ : @IsTopologicalRing (Matrix (Fin n) (Fin n) ℝ) t₁ _}
    {tr₂ : @IsTopologicalRing (Matrix (Fin n) (Fin n) ℝ) t₂ _}
    (ht : t₁ = t₂) (M : Matrix (Fin n) (Fin n) ℝ) :
    @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ) _ t₁ tr₁ M =
      @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ) _ t₂ tr₂ M := by
  subst ht; congr 1

private lemma matrix_exp_eq_linfty {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp M =
      @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ) _
        (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance M :=
  exp_matrix_congr (Matrix.linftyOpTopologicalSpace_eq _ _ _).symm M

private lemma linearPropagator_const_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    TauCeti.linearPropagator (fun _ ↦ A) t s = NormedSpace.exp ((t - s) • A) := by
  rw [matrix_exp_eq_linfty]
  exact TauCeti.linearPropagator_const A t s

private lemma integrable_intervalIntegral_of_prod_car {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {t₀ t : ℝ} {f : ℝ → Ω → Fin 4 → ℝ}
    (hf : Integrable (Function.uncurry f) ((volume.restrict (uIoc t₀ t)).prod P)) :
    Integrable (fun ω ↦ ∫ s in t₀..t, f s ω) P := by
  have hprod := hf.integral_prod_right
  rcases le_total t₀ t with hle | hle
  · refine hprod.congr (.of_forall fun ω ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    rw [intervalIntegral.integral_of_le hle, uIoc_of_le hle]
  · refine hprod.neg.congr (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.neg_apply, Function.uncurry_apply_pair]
    rw [intervalIntegral.integral_symm t t₀, intervalIntegral.integral_of_le hle, uIoc_of_ge hle]

private lemma integrable_linearLevyOUSol_const_car {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] (A : Matrix (Fin 4) (Fin 4) ℝ)
    {σ : ℝ → ℝ} {t : ℝ} (hσ : ContDiffOn ℝ 1 σ (uIcc 0 t)) (e : Fin 4 → ℝ)
    {L : ℝ → Ω → ℝ} (hL_int : ∀ ω, IntervalIntegrable (fun s ↦ L s ω) volume 0 t)
    (ht₀ : Integrable (L 0) P) (ht : Integrable (L t) P)
    (hFubini : Integrable
      (Function.uncurry fun s ω ↦
        L s ω • deriv (fun u ↦ NormedSpace.exp ((-u) • A) *ᵥ (σ u • e)) s)
      ((volume.restrict (uIoc 0 t)).prod P))
    {x₀ : Ω → Fin 4 → ℝ} (hx₀ : Integrable x₀ P) :
    Integrable (fun ω ↦ linearLevyOUSol (fun _ ↦ A)
      (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • e) (fun u ↦ L u ω) 0 s) (x₀ ω) 0 t) P := by
  let F : ℝ → Fin 4 → ℝ := fun u ↦ NormedSpace.exp ((-u) • A) *ᵥ (σ u • e)
  have hprop : ∀ u : ℝ, TauCeti.linearPropagator (fun _ ↦ A) 0 u = NormedSpace.exp ((-u) • A) := by
    intro u
    rw [linearPropagator_const_matrix, zero_sub]
  have hF_eq : (fun u ↦ TauCeti.linearPropagator (fun _ ↦ A) 0 u *ᵥ (σ u • e)) = F := by
    ext u i; simp [F, hprop]
  have hpath : ∀ ω, linearLevyOUSol (fun _ ↦ A)
      (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • e) (fun u ↦ L u ω) 0 s) (x₀ ω) 0 t =
      NormedSpace.exp (t • A) *ᵥ x₀ ω +
        NormedSpace.exp (t • A) *ᵥ itoLevyC1Integral F (fun u ↦ L u ω) 0 t := by
    intro ω
    have h := linearLevyOUSol_of_itoLevyC1Integral (A := fun _ ↦ A) continuous_const hσ e
      (hL_int ω) (x₀ ω)
    rw [linearPropagator_const_matrix, sub_zero, hF_eq] at h
    exact h
  simp_rw [hpath]
  have hint_ito : Integrable (fun ω ↦ itoLevyC1Integral F (fun u ↦ L u ω) 0 t) P := by
    simp_rw [itoLevyC1Integral_def]
    exact ((ht.smul_const (F t)).sub (ht₀.smul_const (F 0))).sub
      (integrable_intervalIntegral_of_prod_car hFubini)
  let M_clm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (NormedSpace.exp (t • A)))
  exact (M_clm.integrable_comp hx₀).add (M_clm.integrable_comp hint_ito)

private lemma hasDerivAt_exp_smul_mulVec (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) s := by
  let φ : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
  let φ_clm : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.mkContinuous φ ‖v‖
      (fun M ↦ (Matrix.linfty_opNorm_mulVec M v).trans_eq (mul_comm _ _))
  have h1 : HasDerivAt
      (fun u : ℝ ↦ @NormedSpace.exp (Matrix (Fin 4) (Fin 4) ℝ) _
        (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance (u • A))
      (A * @NormedSpace.exp (Matrix (Fin 4) (Fin 4) ℝ) _
        (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance (s • A)) s :=
    hasDerivAt_exp_smul_const' A s
  have hcomp : HasDerivAt (fun u : ℝ ↦ φ_clm (@NormedSpace.exp (Matrix (Fin 4) (Fin 4) ℝ) _
      (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance (u • A)))
      (φ_clm (A * @NormedSpace.exp (Matrix (Fin 4) (Fin 4) ℝ) _
        (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance (s • A))) s :=
    φ_clm.hasFDerivAt.comp_hasDerivAt s h1
  have hfn1 : (fun u : ℝ ↦ φ_clm (@NormedSpace.exp (Matrix (Fin 4) (Fin 4) ℝ) _
      (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance (u • A))) =
      fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ v := by
    ext u i
    simp_rw [← matrix_exp_eq_linfty]
    rfl
  have hfn2 : φ_clm (A * @NormedSpace.exp (Matrix (Fin 4) (Fin 4) ℝ) _
      (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance (s • A)) =
      A *ᵥ (NormedSpace.exp (s • A) *ᵥ v) := by
    change (A * @NormedSpace.exp (Matrix (Fin 4) (Fin 4) ℝ) _
      (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance (s • A)) *ᵥ v =
      A *ᵥ (NormedSpace.exp (s • A) *ᵥ v)
    rw [← matrix_exp_eq_linfty, Matrix.mulVec_mulVec]
  rwa [hfn1, hfn2] at hcomp

/-- Exact mean deviation formula for a constant-drift CAR(4) stratospheric temperature model
`S(t, ω) = Λ(t) + X(t, ω) 0` driven by a mean-zero Lévy process with `C¹` volatility:
`E[S(t)] - Λ(t) = (exp(t A) *ᵥ E[x₀]) 0`. -/
theorem integral_stratosphericTemp_sub_seasonality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α : Fin 4 → ℝ) (Λ : ℝ → ℝ)
    {σ : ℝ → ℝ} {t : ℝ} (hσ : ContDiffOn ℝ 1 σ (uIcc 0 t)) (e : Fin 4 → ℝ)
    {L : ℝ → Ω → ℝ} (hL_int : ∀ ω, IntervalIntegrable (fun s ↦ L s ω) volume 0 t)
    (hmean : ∀ s ∈ uIcc 0 t, ∫ ω, L s ω ∂P = 0)
    (ht₀ : Integrable (L 0) P) (ht : Integrable (L t) P)
    (hFubini : Integrable
      (Function.uncurry fun s ω ↦
        L s ω • deriv (fun u ↦ NormedSpace.exp ((-u) • carMatrix α) *ᵥ (σ u • e)) s)
      ((volume.restrict (uIoc 0 t)).prod P))
    {x₀ : Ω → Fin 4 → ℝ} (hx₀ : Integrable x₀ P) :
    let X : ℝ → Ω → Fin 4 → ℝ := fun τ ω ↦
      linearLevyOUSol (fun _ ↦ carMatrix α)
        (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • e) (fun u ↦ L u ω) 0 s) (x₀ ω) 0 τ
    (∫ ω, stratosphericTemp Λ (carProcess X) t ω ∂P) - Λ t =
      (NormedSpace.exp (t • carMatrix α) *ᵥ ∫ ω, x₀ ω ∂P) 0 := by
  intro X
  have hprop : ∀ u : ℝ, TauCeti.linearPropagator (fun _ ↦ carMatrix α) 0 u =
      NormedSpace.exp ((-u) • carMatrix α) := by
    intro u
    rw [linearPropagator_const_matrix, zero_sub]
  have hFubini' : Integrable
      (Function.uncurry fun s ω ↦
        L s ω • deriv (fun u ↦
          TauCeti.linearPropagator (fun _ ↦ carMatrix α) 0 u *ᵥ (σ u • e)) s)
      ((volume.restrict (uIoc 0 t)).prod P) := by
    have hfun : (fun u ↦ TauCeti.linearPropagator (fun _ ↦ carMatrix α) 0 u *ᵥ (σ u • e)) =
        fun u ↦ NormedSpace.exp ((-u) • carMatrix α) *ᵥ (σ u • e) := by
      ext u i; simp [hprop]
    rwa [hfun]
  have hX_int : Integrable (fun ω ↦ X t ω) P :=
    integrable_linearLevyOUSol_const_car (carMatrix α) hσ e hL_int ht₀ ht hFubini hx₀
  have hX0_int : Integrable (fun ω ↦ X t ω 0) P :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).integrable_comp hX_int
  have hX_mean : ∫ ω, X t ω ∂P = NormedSpace.exp (t • carMatrix α) *ᵥ ∫ ω, x₀ ω ∂P := by
    have h := integral_linearLevyOUSol_eq (A := fun _ ↦ carMatrix α) continuous_const
      hσ e hL_int hmean ht₀ ht hFubini' hx₀
    rwa [linearPropagator_const_matrix, sub_zero] at h
  have hS_int : ∫ ω, stratosphericTemp Λ (carProcess X) t ω ∂P =
      Λ t + (∫ ω, X t ω ∂P) 0 := by
    simp only [stratosphericTemp_apply, carProcess_apply]
    rw [integral_add (integrable_const (Λ t)) hX0_int, integral_const, probReal_univ, one_smul]
    congr 1
    have hproj : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0)
        (∫ ω, X t ω ∂P) = ∫ ω, (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 4 ↦ ℝ) 0) (X t ω) ∂P :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).integral_comp_comm
        hX_int).symm
    exact hproj.symm
  rw [hS_int, hX_mean, add_sub_cancel_left]

/-- Exponential decay bound and long-run mean convergence to `Λ(t)` for a Hurwitz-stable CAR(4)
stratospheric temperature model driven by a mean-zero Lévy process with `C¹` volatility:
there exist `K > 0, c > 0` such that `|E[S(t)] - Λ(t)| ≤ K * exp(-c * t)` for all `t ≥ 0`,
and consequently `E[S(t)] - Λ(t) → 0` as `t → ∞`. -/
theorem tendsto_integral_stratosphericTemp_sub_seasonality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin 4 → ℝ}
    (hH : (carMatrix α).IsHurwitzStable) (Λ : ℝ → ℝ)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (e : Fin 4 → ℝ)
    {L : ℝ → Ω → ℝ}
    (hL_int : ∀ ω t, 0 ≤ t → IntervalIntegrable (fun s ↦ L s ω) volume 0 t)
    (hmean : ∀ s, 0 ≤ s → ∫ ω, L s ω ∂P = 0)
    (hL_integrable : ∀ t, 0 ≤ t → Integrable (L t) P)
    (hFubini : ∀ t, 0 ≤ t → Integrable
      (Function.uncurry fun s ω ↦
        L s ω • deriv (fun u ↦ NormedSpace.exp ((-u) • carMatrix α) *ᵥ (σ u • e)) s)
      ((volume.restrict (Ioc 0 t)).prod P))
    {x₀ : Ω → Fin 4 → ℝ} (hx₀ : Integrable x₀ P) :
    let X : ℝ → Ω → Fin 4 → ℝ := fun τ ω ↦
      linearLevyOUSol (fun _ ↦ carMatrix α)
        (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • e) (fun u ↦ L u ω) 0 s) (x₀ ω) 0 τ
    (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
        |(∫ ω, stratosphericTemp Λ (carProcess X) t ω ∂P) - Λ t| ≤ K * Real.exp (-c * t)) ∧
      Tendsto (fun t ↦ (∫ ω, stratosphericTemp Λ (carProcess X) t ω ∂P) - Λ t) atTop (𝓝 0) := by
  intro X
  let v : Fin 4 → ℝ := ∫ ω, x₀ ω ∂P
  let traj : ℝ → Fin 4 → ℝ := fun s ↦ NormedSpace.exp (s • carMatrix α) *ᵥ v
  have htraj_deriv : ∀ s, HasDerivAt traj (carMatrix α *ᵥ traj s) s :=
    fun s ↦ hasDerivAt_exp_smul_mulVec (carMatrix α) v s
  have htraj_eq : ∀ t : ℝ, 0 ≤ t →
      (∫ ω, stratosphericTemp Λ (carProcess X) t ω ∂P) - Λ t = traj t 0 := by
    intro t ht
    have hFub : Integrable
        (Function.uncurry fun s ω ↦
          L s ω • deriv (fun u ↦ NormedSpace.exp ((-u) • carMatrix α) *ᵥ (σ u • e)) s)
        ((volume.restrict (uIoc 0 t)).prod P) := by
      rw [uIoc_of_le ht]
      exact hFubini t ht
    exact integral_stratosphericTemp_sub_seasonality α Λ hσ.contDiffOn e (fun ω ↦ hL_int ω t ht)
      (fun s hs ↦ hmean s (by rw [uIcc_of_le ht] at hs; exact hs.1))
      (hL_integrable 0 le_rfl) (hL_integrable t ht) hFub hx₀
  obtain ⟨K₀, c, hK₀, hc, hdecay⟩ := hH.exists_exp_decay
  have hbound : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      |(∫ ω, stratosphericTemp Λ (carProcess X) t ω ∂P) - Λ t| ≤ K * Real.exp (-c * t) := by
    refine ⟨K₀ * (‖v‖ + 1), c, by positivity, hc, fun t ht ↦ ?_⟩
    rw [htraj_eq t ht]
    have h0 : traj 0 = v := by simp [traj]
    calc |traj t 0| = ‖traj t 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖traj t‖ := norm_le_pi_norm (traj t) 0
      _ ≤ K₀ * Real.exp (-c * t) * ‖traj 0‖ := hdecay t ht traj htraj_deriv
      _ = K₀ * Real.exp (-c * t) * ‖v‖ := by rw [h0]
      _ ≤ K₀ * Real.exp (-c * t) * (‖v‖ + 1) := by gcongr; linarith
      _ = K₀ * (‖v‖ + 1) * Real.exp (-c * t) := by ring
  refine ⟨hbound, ?_⟩
  obtain ⟨K, c, _, hc, hle⟩ := hbound
  have hupper : Tendsto (fun t ↦ K * Real.exp (-c * t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul K
  exact squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun t ht ↦ by
    simpa [Real.norm_eq_abs] using hle t ht⟩) hupper

end HurwitzStabilityAndLongRunMean

/-! ### 3. Residual Variance Identities, Local Variance, and Sigmoid-Fourier Volatility -/

section ResidualVarianceAndLocalVariance

/-- Variance equals second raw moment minus squared mean (Eq. `eq:daily_variance`). -/
theorem variance_eq_second_moment_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : Ω → ℝ} (he : MemLp e 2 P) :
    variance e P = (∫ ω, e ω ^ 2 ∂P) - (∫ ω, e ω ∂P) ^ 2 := by
  simpa [Pi.pow_apply] using ProbabilityTheory.variance_eq_sub he

/-- AR(`p`) residual specialization of Eq. `eq:daily_variance`: for a stochastic AR(`p`)
process `X`, the daily residual variance equals `E[arResidual β X t ^ 2] - E[arResidual β X t] ^ 2`.
-/
theorem variance_arResidual_eq_second_moment_sub_sq {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (β : Fin p → ℝ) (X : ℤ → Ω → ℝ) (t : ℤ)
    (he : MemLp (fun ω ↦ arResidual β (fun s ↦ X s ω) t) 2 P) :
    variance (fun ω ↦ arResidual β (fun s ↦ X s ω) t) P =
      (∫ ω, arResidual β (fun s ↦ X s ω) t ^ 2 ∂P) -
        (∫ ω, arResidual β (fun s ↦ X s ω) t ∂P) ^ 2 :=
  variance_eq_second_moment_sub_sq he

/-- The second raw moment dominates the variance by the squared mean
`E[e²] - Var(e) = E[e]² ≥ 0` (justifying Eq. `eq:daily_variance_estimate`). -/
theorem variance_le_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : Ω → ℝ} (he : MemLp e 2 P) :
    0 ≤ (∫ ω, e ω ^ 2 ∂P) - variance e P := by
  rw [variance_eq_second_moment_sub_sq he, sub_sub_cancel]
  exact sq_nonneg _

/-- Equality `Var(e) = E[e²]` holds if and only if `E[e] = 0`. -/
theorem variance_eq_second_moment_iff_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ} (he : MemLp e 2 P) :
    variance e P = ∫ ω, e ω ^ 2 ∂P ↔ ∫ ω, e ω ∂P = 0 := by
  rw [variance_eq_second_moment_sub_sq he]
  constructor
  · intro h
    have hsq : (∫ ω, e ω ∂P) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro h
    simp [h]

/-- For a mean-zero square-integrable residual, `Var(e) = E[e²]`. -/
theorem variance_eq_second_moment_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ} (he : MemLp e 2 P)
    (hmean : ∫ ω, e ω ∂P = 0) :
    variance e P = ∫ ω, e ω ^ 2 ∂P :=
  (variance_eq_second_moment_iff_integral_eq_zero he).mpr hmean

/-- Multiplying the volatility-scaled residual `ε(t, ω) = e(t, ω) / σ(t, ω)` by nonzero `σ(t, ω)`
recovers the original residual `e(t, ω)` (Eqs. `eq:deseasonalized_residuals` and
`eq:res_with_seasonality_func`). -/
theorem scaledResidual_mul_cancel {Ω : Type*} (σ e : ℝ → Ω → ℝ) {t : ℝ} {ω : Ω}
    (hσ : σ t ω ≠ 0) :
    σ t ω * scaledResidual σ e t ω = e t ω := by
  rw [scaledResidual_apply]
  exact mul_div_cancel₀ (e t ω) hσ

/-- Dividing a random variable by a deterministic scalar `σ` scales its variance by `1 / σ²`. -/
theorem variance_div_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → ℝ) (σ : ℝ) :
    variance (fun ω ↦ e ω / σ) P = variance e P / σ ^ 2 := by
  simp_rw [div_eq_mul_inv]
  rw [ProbabilityTheory.variance_mul_const, inv_pow]

/-- Normalizing a residual with strictly positive variance by `σ = √(Var(e))` yields unit
variance `Var(e / σ) = 1`. -/
theorem variance_scaledResidual_eq_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : ℝ → Ω → ℝ) (t : ℝ) (hvar : 0 < variance (e t) P) :
    variance (fun ω ↦ scaledResidual (fun _ _ ↦ Real.sqrt (variance (e t) P)) e t ω) P = 1 := by
  simp only [scaledResidual_apply]
  rw [variance_div_const, Real.sq_sqrt hvar.le, div_self hvar.ne']

/-- Local variance is always nonnegative. -/
theorem localVariance_nonneg {m : ℕ} (x : Fin m → ℝ) (μ : ℝ) :
    0 ≤ localVariance x μ := by
  rw [localVariance_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- For a nonempty window (`m ≠ 0`), `localVariance x μ = 0` iff every entry equals `μ`. -/
theorem localVariance_eq_zero_iff {m : ℕ} (hm : m ≠ 0) (x : Fin m → ℝ) (μ : ℝ) :
    localVariance x μ = 0 ↔ ∀ i : Fin m, x i = μ := by
  rw [localVariance_apply]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hinv_ne : (1 / (m : ℝ)) ≠ 0 := one_div_ne_zero hm_pos.ne'
  rw [mul_eq_zero, or_iff_right hinv_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  constructor
  · intro h i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · intro h i _
    simp [h i]

/-- Parallel-axis identity for finite-window local variance:
`localVariance x μ = empiricalVar x + (μ - empiricalMean x) ^ 2` for `m ≠ 0`. -/
theorem localVariance_eq_empiricalVar_add_sq {m : ℕ} (hm : m ≠ 0) (x : Fin m → ℝ) (μ : ℝ) :
    localVariance x μ = empiricalVar x + (μ - empiricalMean x) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hzero : ∑ i : Fin m, (x i - empiricalMean x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, empiricalMean_apply]
    field_simp [hm_ne]
    ring
  have hsum : ∑ i : Fin m, (x i - μ) ^ 2 =
      (∑ i : Fin m, (x i - empiricalMean x) ^ 2) + (m : ℝ) * (μ - empiricalMean x) ^ 2 := by
    have hexp : ∀ i : Fin m, (x i - μ) ^ 2 =
        (x i - empiricalMean x) ^ 2 - 2 * (μ - empiricalMean x) * (x i - empiricalMean x) +
          (μ - empiricalMean x) ^ 2 := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [localVariance_apply, empiricalVar_apply, hsum, mul_add]
  congr 1
  field_simp [hm_ne]

/-- The empirical mean uniquely minimizes `localVariance x μ`:
`empiricalVar x ≤ localVariance x μ`, with equality iff `μ = empiricalMean x`. -/
theorem localVariance_ge_empiricalVar {m : ℕ} (hm : m ≠ 0) (x : Fin m → ℝ) (μ : ℝ) :
    empiricalVar x ≤ localVariance x μ ∧
      (localVariance x μ = empiricalVar x ↔ μ = empiricalMean x) := by
  rw [localVariance_eq_empiricalVar_add_sq hm x μ]
  refine ⟨le_add_of_nonneg_right (sq_nonneg _), ?_⟩
  constructor
  · intro h
    have hsq : (μ - empiricalMean x) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    simp [h]

/-- Symmetric window specialization `localVarianceWindow V n k` is always nonnegative. -/
theorem localVarianceWindow_nonneg (V : Fin 365 → ℝ) (n k : ℕ) :
    0 ≤ localVarianceWindow V n k := by
  rw [localVarianceWindow_def]
  exact localVariance_nonneg _ _

/-- For interior days (`1 ≤ n`, `n - 1 ≤ k`, `k + n ≤ 365`), the modulo-`365` wraparound in
`localVarianceWindow V n k` disappears and the window matches the exact symmetric `(2n - 1)`-point
local variance around day `k`. -/
theorem localVarianceWindow_eq_of_bounds (V : Fin 365 → ℝ) {n k : ℕ}
    (hn : 1 ≤ n) (hk_lo : n - 1 ≤ k) (hk_hi : k + n ≤ 365) :
    localVarianceWindow V n k =
      let w : Fin (2 * n - 1) → ℝ := fun i ↦ V ⟨k + i.val - (n - 1), by omega⟩
      localVariance w (empiricalMean w) := by
  rw [localVarianceWindow_def]
  dsimp only
  have hbound : ∀ i : Fin (2 * n - 1), k + i.val - (n - 1) < 365 := fun i ↦ by
    have _ := hk_lo
    omega
  have hw : (fun i : Fin (2 * n - 1) ↦
      V ⟨(k + i.val - (n - 1)) % 365, Nat.mod_lt _ (by decide)⟩) =
      fun i : Fin (2 * n - 1) ↦ V ⟨k + i.val - (n - 1), hbound i⟩ := by
    ext i
    congr 1
    ext
    exact Nat.mod_eq_of_lt (hbound i)
  rw [hw, empiricalMean_apply]

/-- On a constant daily variance sequence `V ≡ c`, `localVarianceWindow V n k` vanishes
for every nonempty window (`1 ≤ n`). -/
theorem localVarianceWindow_const (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    localVarianceWindow (fun _ ↦ c) n k = 0 := by
  rw [localVarianceWindow_def]
  dsimp only
  have hm_ne : 2 * n - 1 ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
  have hmean : (1 / ((2 * n - 1 : ℕ) : ℝ)) * ∑ _ : Fin (2 * n - 1), c = c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  rw [hmean]
  exact (localVariance_eq_zero_iff hm_ne (fun _ ↦ c) c).mpr fun _ ↦ rfl

end ResidualVarianceAndLocalVariance

/-! ### 4. Smooth Sigmoid–Fourier Three-Season Volatility Connector -/

section SigmoidAndVolatilityBlend

/-- The shifted and scaled logistic sigmoid `shiftedSigmoid a b` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_shiftedSigmoid (a b : ℝ) :
    ContDiff ℝ ⊤ (shiftedSigmoid a b) := by
  rw [shiftedSigmoid_def]
  exact contDiff_sigmoid.comp ((contDiff_id.sub contDiff_const).div_const b)

/-- The shifted sigmoid takes values strictly in `(0, 1)`. -/
theorem shiftedSigmoid_mem_Ioo (a b x : ℝ) :
    shiftedSigmoid a b x ∈ Ioo (0 : ℝ) 1 := by
  rw [shiftedSigmoid_def]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- At the transition center `x = a`, `shiftedSigmoid a b a = 1 / 2`. -/
theorem shiftedSigmoid_at_center (a b : ℝ) :
    shiftedSigmoid a b a = 1 / 2 := by
  rw [shiftedSigmoid_def]
  simp [Real.sigmoid_zero, one_div]

/-- For positive transition scale `b > 0`, `shiftedSigmoid a b` is strictly increasing. -/
theorem strictMono_shiftedSigmoid {a b : ℝ} (hb : 0 < b) :
    StrictMono (shiftedSigmoid a b) := by
  intro x y hxy
  rw [shiftedSigmoid_def]
  exact Real.sigmoid_strictMono (div_lt_div_of_pos_right (sub_lt_sub_right hxy a) hb)

/-- For `b > 0`, `shiftedSigmoid a b x → 1` as `x → +∞`. -/
theorem tendsto_shiftedSigmoid_atTop {a b : ℝ} (hb : 0 < b) :
    Tendsto (shiftedSigmoid a b) atTop (𝓝 1) := by
  rw [shiftedSigmoid_def]
  have hlin : Tendsto (fun x : ℝ ↦ (x - a) / b) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hb
  exact Real.tendsto_sigmoid_atTop.comp hlin

/-- For `b > 0`, `shiftedSigmoid a b x → 0` as `x → -∞`. -/
theorem tendsto_shiftedSigmoid_atBot {a b : ℝ} (hb : 0 < b) :
    Tendsto (shiftedSigmoid a b) atBot (𝓝 0) := by
  rw [shiftedSigmoid_def]
  have hlin : Tendsto (fun x : ℝ ↦ (x - a) / b) atBot atBot := by
    have hsub : Tendsto (fun x : ℝ ↦ x - a) atBot atBot :=
      tendsto_id.atBot_add tendsto_const_nhds
    simpa [div_eq_mul_inv] using hsub.atBot_mul_const (inv_pos.mpr hb)
  exact Real.tendsto_sigmoid_atBot.comp hlin

/-- Every two-harmonic seasonal variance Fourier series `seasonalVarFourier` is smooth. -/
theorem contDiff_seasonalVarFourier (f d₀ : ℝ) (dCos dSin : Fin 2 → ℝ) :
    ContDiff ℝ ⊤ (seasonalVarFourier f d₀ dCos dSin) := by
  rw [seasonalVarFourier_def]
  refine contDiff_const.add (ContDiff.sum fun k _ ↦ ?_)
  have harg : ContDiff ℝ ⊤ (fun t : ℝ ↦ f * ((k.val : ℝ) + 1) * Real.pi * t / 365) :=
    (contDiff_const.mul contDiff_id).div_const 365
  exact (contDiff_const.mul (Real.contDiff_cos.comp harg)).add
    (contDiff_const.mul (Real.contDiff_sin.comp harg))

/-- The sigmoid blend of two `C^m` functions is `C^m` on `ℝ`. -/
theorem contDiff_sigmoidBlend {m : WithTop ℕ∞} (a b : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ m f₁) (hf₂ : ContDiff ℝ m f₂) :
    ContDiff ℝ m (sigmoidBlend a b f₁ f₂) := by
  rw [sigmoidBlend_def]
  have hω : ContDiff ℝ m (shiftedSigmoid a b) := (contDiff_shiftedSigmoid a b).of_le le_top
  exact ((contDiff_const.sub hω).mul hf₁).add (hω.mul hf₂)

/-- The sigmoid blend of two functions `C^m` on `I` is `C^m` on `I`. -/
theorem contDiffOn_sigmoidBlend {m : WithTop ℕ∞} (a b : ℝ) {f₁ f₂ : ℝ → ℝ} {I : Set ℝ}
    (hf₁ : ContDiffOn ℝ m f₁ I) (hf₂ : ContDiffOn ℝ m f₂ I) :
    ContDiffOn ℝ m (sigmoidBlend a b f₁ f₂) I := by
  rw [sigmoidBlend_def]
  have hω : ContDiffOn ℝ m (shiftedSigmoid a b) I :=
    ((contDiff_shiftedSigmoid a b).of_le le_top).contDiffOn
  exact ((contDiffOn_const.sub hω).mul hf₁).add (hω.mul hf₂)

/-- The three-season variance connector of three `C^m` functions is `C^m` on `ℝ`. -/
theorem contDiff_threeSeasonConnect {m : WithTop ℕ∞} {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ m f₁) (hf₂ : ContDiff ℝ m f₂) (hf₃ : ContDiff ℝ m f₃) :
    ContDiff ℝ m (threeSeasonConnect f₁ f₂ f₃) := by
  rw [threeSeasonConnect_def]
  exact contDiff_sigmoidBlend 304 5 (contDiff_sigmoidBlend 120 2 hf₁ hf₂) hf₃

/-- The three-season variance connector of three functions `C^m` on `I` is `C^m` on `I`. -/
theorem contDiffOn_threeSeasonConnect {m : WithTop ℕ∞} {f₁ f₂ f₃ : ℝ → ℝ} {I : Set ℝ}
    (hf₁ : ContDiffOn ℝ m f₁ I) (hf₂ : ContDiffOn ℝ m f₂ I) (hf₃ : ContDiffOn ℝ m f₃ I) :
    ContDiffOn ℝ m (threeSeasonConnect f₁ f₂ f₃) I := by
  rw [threeSeasonConnect_def]
  exact contDiffOn_sigmoidBlend 304 5 (contDiffOn_sigmoidBlend 120 2 hf₁ hf₂) hf₃

/-- The sigmoid blend is a strict convex combination of `f₁ x` and `f₂ x`, hence stays within
`[min (f₁ x) (f₂ x), max (f₁ x) (f₂ x)]`. -/
theorem sigmoidBlend_mem_Icc_min_max (a b : ℝ) (f₁ f₂ : ℝ → ℝ) (x : ℝ) :
    min (f₁ x) (f₂ x) ≤ sigmoidBlend a b f₁ f₂ x ∧
      sigmoidBlend a b f₁ f₂ x ≤ max (f₁ x) (f₂ x) := by
  obtain ⟨hpos, hlt⟩ := shiftedSigmoid_mem_Ioo a b x
  have h1 : 0 ≤ 1 - shiftedSigmoid a b x := sub_nonneg.mpr hlt.le
  rw [sigmoidBlend_apply]
  constructor
  · calc min (f₁ x) (f₂ x)
        = (1 - shiftedSigmoid a b x) * min (f₁ x) (f₂ x) +
            shiftedSigmoid a b x * min (f₁ x) (f₂ x) := by ring
      _ ≤ (1 - shiftedSigmoid a b x) * f₁ x + shiftedSigmoid a b x * f₂ x := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
  · calc (1 - shiftedSigmoid a b x) * f₁ x + shiftedSigmoid a b x * f₂ x
        ≤ (1 - shiftedSigmoid a b x) * max (f₁ x) (f₂ x) +
            shiftedSigmoid a b x * max (f₁ x) (f₂ x) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max (f₁ x) (f₂ x) := by ring

/-- Pointwise strict positivity is preserved by `sigmoidBlend`. -/
theorem sigmoidBlend_pos_of_pos (a b : ℝ) {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : 0 < f₁ x) (h₂ : 0 < f₂ x) :
    0 < sigmoidBlend a b f₁ f₂ x := by
  obtain ⟨hpos, hlt⟩ := shiftedSigmoid_mem_Ioo a b x
  rw [sigmoidBlend_apply]
  have h1 : 0 < 1 - shiftedSigmoid a b x := sub_pos.mpr hlt
  positivity

/-- Pointwise strict positivity is preserved by `threeSeasonConnect`. -/
theorem threeSeasonConnect_pos_of_pos {f₁ f₂ f₃ : ℝ → ℝ} {t : ℝ}
    (h₁ : 0 < f₁ t) (h₂ : 0 < f₂ t) (h₃ : 0 < f₃ t) :
    0 < threeSeasonConnect f₁ f₂ f₃ t := by
  rw [threeSeasonConnect_apply]
  exact sigmoidBlend_pos_of_pos 304 5 (sigmoidBlend_pos_of_pos 120 2 h₁ h₂) h₃

/-- Whenever the connected three-season variance curve `threeSeasonConnect f₁ f₂ f₃` is
strictly positive on `I` (even if individual seasonal Fourier fits turn negative far outside their
active season), the square-root volatility `σ(t) = √(threeSeasonConnect f₁ f₂ f₃ t)` is `C^m` and
strictly positive on `I`. -/
theorem contDiff_sqrt_threeSeasonConnect_of_pos {m : WithTop ℕ∞} {f₁ f₂ f₃ : ℝ → ℝ} {I : Set ℝ}
    (hf₁ : ContDiffOn ℝ m f₁ I) (hf₂ : ContDiffOn ℝ m f₂ I) (hf₃ : ContDiffOn ℝ m f₃ I)
    (hpos : ∀ t ∈ I, 0 < threeSeasonConnect f₁ f₂ f₃ t) :
    ContDiffOn ℝ m (fun t ↦ Real.sqrt (threeSeasonConnect f₁ f₂ f₃ t)) I ∧
      ∀ t ∈ I, 0 < Real.sqrt (threeSeasonConnect f₁ f₂ f₃ t) :=
  ⟨(contDiffOn_threeSeasonConnect hf₁ hf₂ hf₃).sqrt fun t ht ↦ (hpos t ht).ne',
    fun t ht ↦ Real.sqrt_pos.mpr (hpos t ht)⟩

/-- If three smooth seasonal variance fits `f₁, f₂, f₃` are strictly positive on `I`, then the
resulting square-root volatility `σ(t) = √(threeSeasonConnect f₁ f₂ f₃ t)` is smooth (`C^∞`,
in fact `C^m` for any `m : WithTop ℕ∞`) and strictly positive on `I`. -/
theorem contDiff_sqrt_threeSeasonConnect {m : WithTop ℕ∞} {f₁ f₂ f₃ : ℝ → ℝ} {I : Set ℝ}
    (hf₁ : ContDiffOn ℝ m f₁ I) (hf₂ : ContDiffOn ℝ m f₂ I) (hf₃ : ContDiffOn ℝ m f₃ I)
    (hpos : ∀ t ∈ I, 0 < f₁ t ∧ 0 < f₂ t ∧ 0 < f₃ t) :
    ContDiffOn ℝ m (fun t ↦ Real.sqrt (threeSeasonConnect f₁ f₂ f₃ t)) I ∧
      ∀ t ∈ I, 0 < Real.sqrt (threeSeasonConnect f₁ f₂ f₃ t) :=
  contDiff_sqrt_threeSeasonConnect_of_pos hf₁ hf₂ hf₃ fun t ht ↦
    let ⟨h₁, h₂, h₃⟩ := hpos t ht
    threeSeasonConnect_pos_of_pos h₁ h₂ h₃

end SigmoidAndVolatilityBlend

/-! ### 5. NIG Residual Scaling, Moments, Mixture Representation, and Convolution Closure -/

section NIGResiduals

/-- Scaling a NIG-distributed residual `ε ~ NIG(α, β, μ, δ)` by a strictly positive deterministic
volatility `σ > 0` yields `σ * ε ~ NIG(α / σ, β / σ, σ * μ, σ * δ)`. -/
theorem hasLaw_scaled_nig_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {α β μ δ σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (normalInvGaussianMeasure α β μ δ) P) :
    HasLaw (fun ω ↦ σ * ε ω)
      (normalInvGaussianMeasure (α / σ) (β / σ) (σ * μ) (σ * δ)) P :=
  hasLaw_normalInvGaussianMeasure_const_mul hσ hε

/-- Positive scaling preserves the valid NIG parameter cone `|β| < α ∧ 0 < δ`, so the scaled
residual law is a probability measure. -/
theorem isProbabilityMeasure_scaled_nig_residual {α β μ δ σ : ℝ}
    (hαβ : |β| < α) (hδ : 0 < δ) (hσ : 0 < σ) :
    IsProbabilityMeasure (normalInvGaussianMeasure (α / σ) (β / σ) (σ * μ) (σ * δ)) := by
  refine isProbabilityMeasure_normalInvGaussianMeasure ?_ (mul_pos hσ hδ) (σ * μ)
  rw [abs_div, abs_of_pos hσ]
  exact div_lt_div_of_pos_right hαβ hσ

/-- A centered NIG residual (`μ = normalInvGaussianCenteredLoc α β δ`) has mean zero and exact
strictly positive variance `δ * α ^ 2 / (normalInvGaussianScaleGamma α β) ^ 3`. -/
theorem nig_residual_mean_zero_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ)
    (hε : HasLaw ε (normalInvGaussianMeasure α β (normalInvGaussianCenteredLoc α β δ) δ) P) :
    (∫ ω, ε ω ∂P = 0) ∧
      Var[ε; P] = δ * α ^ 2 / (normalInvGaussianScaleGamma α β) ^ 3 ∧
      0 < Var[ε; P] := by
  have hmean : ∫ ω, ε ω ∂P = 0 := by
    rw [integral_of_hasLaw_normalInvGaussianMeasure hαβ hδ hε, normalInvGaussianCenteredLoc_def]
    ring
  have hvar : Var[ε; P] = δ * α ^ 2 / (normalInvGaussianScaleGamma α β) ^ 3 :=
    variance_of_hasLaw_normalInvGaussianMeasure hαβ hδ hε
  have hα : 0 < α := lt_of_le_of_lt (abs_nonneg β) hαβ
  have hγ : 0 < normalInvGaussianScaleGamma α β := normalInvGaussianScaleGamma_pos hαβ
  refine ⟨hmean, hvar, ?_⟩
  rw [hvar]
  positivity

/-- Normal variance–mean mixture representation of the NIG law with an inverse-Gaussian mixing
distribution. -/
theorem nig_normal_variance_mean_mixture (α β μ δ : ℝ) :
    normalInvGaussianMeasure α β μ δ =
      (normalInvGaussianMixingMeasure α β δ).bind
        (fun z ↦ gaussianReal (μ + β * z) z.toNNReal) :=
  normalInvGaussianMeasure_eq_bind α β μ δ

/-- Convolution closure (infinite divisibility) of the NIG family with fixed tail-heaviness `α`
and skewness `β`, supporting NIG Lévy-process driving increments. -/
theorem nig_convolution_closure {α β δ₁ δ₂ : ℝ} (hαβ : |β| < α) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (μ₁ μ₂ : ℝ) :
    normalInvGaussianMeasure α β μ₁ δ₁ ∗ normalInvGaussianMeasure α β μ₂ δ₂ =
      normalInvGaussianMeasure α β (μ₁ + μ₂) (δ₁ + δ₂) :=
  normalInvGaussianMeasure_conv hαβ hδ₁ hδ₂ μ₁ μ₂

end NIGResiduals

end Papers.arxiv_2107_00825
