module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "Asymptotics of some integrals
   involving modified Bessel and hyper-Bessel functions", arXiv:2102.02663,
   https://arxiv.org/abs/2102.02663. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02663.Defs
public import Papers.arxiv_2102_02663.ModifiedBesselI

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 2 (Part 5): Asymptotic Expansion of `\hat{\mathcal{I}}_n` (`\ref{e34}`)

This module formalizes the `\hat{\mathcal{I}}_n` portion of Section 2 (`main.tex:177–193`) of
R. B. Paris, *Asymptotics of some integrals involving modified Bessel and hyper-Bessel functions*
(`arXiv:2102.02663`), generalizing the paper's stated parameter range `\nu \ge 0` to `-1 < \nu`:

1. The logarithmic phase `psiIHat`, its signed square-root `sqrtPhiHat`, and global inverse
   `invSqrtPhiHat`, together with analyticity, strict monotonicity, and the Watson-ready Laplace
   change-of-variables reduction `mathcalIHat_eq_integral_invSqrtPhiHat`.
2. Vanishing of odd Taylor coefficients of `(invSqrtPhiHat ν)'` at `0` and exact rational
   formulas for the even coefficients `exactSec2HatCoeffA` (`\hat{A}_0, \dots, \hat{A}_5`,
   `main.tex:185–188`; note that `main.tex:188` omits a closing `)` in the TeX numerator of
   `\hat{A}_5`, while the mathematical value matches).
3. All-orders (`hatMathcalI_asymptotic`) and explicit 6-term (`hatMathcalI_explicit`, `\ref{e34}`,
   `main.tex:192`) Poincaré expansions of `\hat{\mathcal{I}}_n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02663

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

/-! ### 1. Signed Square-Root Phase `\sqrt{\hat{\psi}(x)}` and Change of Variable -/

/-- Logarithmic phase `\hat{\psi}(x) = \log(\Gamma(1 + \nu) I_\nu(x) / (x / 2)^\nu)` for
`\hat{\mathcal{I}}_n` (`main.tex:179`). -/
def psiIHat (ν x : ℝ) : ℝ := Real.log (scaledBesselI ν x)

/-- Unfolds `psiIHat`. -/
theorem psiIHat_def : psiIHat = fun ν x ↦ Real.log (scaledBesselI ν x) := by rfl

/-- Pointwise evaluation of `psiIHat`. -/
@[simp, grind =]
theorem psiIHat_apply (ν x : ℝ) : psiIHat ν x = Real.log (scaledBesselI ν x) := by rfl

/-- Signed square-root phase
`\tau = \sqrt{\hat{\psi}(x)} = x \sqrt{\mathrm{dslope}(\hat{\phi}, 0)(x^2)}`
for `\hat{\mathcal{I}}_n` (`main.tex:179`). -/
def sqrtPhiHat (ν x : ℝ) : ℝ := x * Real.sqrt (dslope (phiHat ν) 0 (x ^ 2))

/-- Unfolds `sqrtPhiHat`. -/
theorem sqrtPhiHat_def :
    sqrtPhiHat = fun ν x ↦ x * Real.sqrt (dslope (phiHat ν) 0 (x ^ 2)) := by rfl

/-- Pointwise evaluation of `sqrtPhiHat`. -/
@[simp, grind =] theorem sqrtPhiHat_apply (ν x : ℝ) :
    sqrtPhiHat ν x = x * Real.sqrt (dslope (phiHat ν) 0 (x ^ 2)) := by rfl

/-- Origin value `sqrtPhiHat ν 0 = 0`. -/
theorem sqrtPhiHat_zero (ν : ℝ) : sqrtPhiHat ν 0 = 0 := by simp [sqrtPhiHat_apply]

/-- Oddness `sqrtPhiHat ν (-x) = -sqrtPhiHat ν x`. -/
theorem sqrtPhiHat_neg (ν x : ℝ) : sqrtPhiHat ν (-x) = -sqrtPhiHat ν x := by
  simp [sqrtPhiHat_apply, neg_mul]

private lemma dslope_phiHat_pos {ν : ℝ} (hν : -1 < ν) {v : ℝ} (hv : 0 ≤ v) :
    0 < dslope (phiHat ν) 0 v := by
  rcases eq_or_lt_of_le hv with rfl | hv0
  · rw [dslope_same, deriv_phiHat_zero hν]; exact inv_pos.mpr (by linarith)
  · rw [dslope_of_ne _ hv0.ne', slope_def_field, sub_zero, phiHat_zero hν, sub_zero]
    exact div_pos (phiHat_zero hν ▸ strictMonoOn_phiHat_Ici hν le_rfl hv0.le hv0) hv0

/-- Square identity `(sqrtPhiHat ν x) ^ 2 = psiIHat ν x` for `-1 < ν` and all `x : ℝ`. -/
theorem sqrtPhiHat_sq {ν : ℝ} (hν : -1 < ν) (x : ℝ) : (sqrtPhiHat ν x) ^ 2 = psiIHat ν x := by
  rw [sqrtPhiHat_apply, mul_pow, Real.sq_sqrt (dslope_phiHat_pos hν (sq_nonneg x)).le,
    psiIHat_apply, scaledBesselI_apply, ← phiHat_apply]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_pow two_ne_zero, zero_mul, phiHat_zero hν]
  · rw [dslope_of_ne _ (pow_ne_zero 2 hx0), slope_def_field, sub_zero, phiHat_zero hν, sub_zero]
    field_simp [pow_ne_zero 2 hx0]

/-- Formula `sqrtPhiHat ν x = Real.sqrt (phiHat ν (x ^ 2))` for `0 ≤ x` when `-1 < ν`. -/
theorem sqrtPhiHat_eq_sqrt_phiHat {ν x : ℝ} (hν : -1 < ν) (hx : 0 ≤ x) :
    sqrtPhiHat ν x = Real.sqrt (phiHat ν (x ^ 2)) := by
  have hsq : (sqrtPhiHat ν x) ^ 2 = phiHat ν (x ^ 2) := by
    simpa [psiIHat_apply, scaledBesselI_apply, phiHat_apply] using sqrtPhiHat_sq hν x
  rw [← hsq, Real.sqrt_sq (by rw [sqrtPhiHat_apply]; exact mul_nonneg hx (Real.sqrt_nonneg _))]

/-- Global real-analyticity of `sqrtPhiHat ν` for `-1 < ν`. -/
theorem analyticAt_sqrtPhiHat {ν : ℝ} (hν : -1 < ν) (x : ℝ) : AnalyticAt ℝ (sqrtPhiHat ν) x := by
  have hH : AnalyticAt ℝ (fun t : ℝ ↦
      Real.exp ((1 / 2 : ℝ) * Real.log (dslope (phiHat ν) 0 (t ^ 2)))) x :=
    (analyticAt_const.mul ((((analyticAt_phiHat hν (sq_nonneg x)).dslope 0).comp_of_eq
      ((analyticAt_id (𝕜 := ℝ) (E := ℝ)).pow 2) rfl).log
      (dslope_phiHat_pos hν (sq_nonneg x)))).rexp
  refine ((analyticAt_id (𝕜 := ℝ) (E := ℝ)).mul hH).congr (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.mul_apply, id_eq, sqrtPhiHat_apply, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (dslope_phiHat_pos hν (sq_nonneg t)), mul_comm (Real.log _) (1 / 2 : ℝ)]

/-- Global strict monotonicity of `sqrtPhiHat ν` on `ℝ` for `-1 < ν`. -/
theorem strictMono_sqrtPhiHat {ν : ℝ} (hν : -1 < ν) : StrictMono (sqrtPhiHat ν) := by
  have hnn : StrictMonoOn (sqrtPhiHat ν) (Set.Ici 0) := fun x hx y hy hxy ↦ by
    rw [sqrtPhiHat_eq_sqrt_phiHat hν hx, sqrtPhiHat_eq_sqrt_phiHat hν hy]
    refine Real.sqrt_lt_sqrt ?_
      (strictMonoOn_phiHat_Ici hν (sq_nonneg x) (sq_nonneg y) (by nlinarith [mem_Ici.mp hx]))
    rcases eq_or_lt_of_le (sq_nonneg x) with h0 | h0
    · rw [← h0, phiHat_zero hν]
    · exact (phiHat_zero hν ▸ strictMonoOn_phiHat_Ici hν le_rfl (sq_nonneg x) h0).le
  intro x y hxy; rcases le_or_gt 0 x with hx | hx
  · exact hnn hx (hx.trans hxy.le) hxy
  · rcases le_or_gt 0 y with hy | hy
    · have h1 : 0 < sqrtPhiHat ν (-x) :=
        sqrtPhiHat_zero ν ▸ hnn le_rfl (neg_pos.mpr hx).le (neg_pos.mpr hx)
      have h2 : 0 ≤ sqrtPhiHat ν y := sqrtPhiHat_zero ν ▸ hnn.monotoneOn le_rfl hy hy
      linarith [sqrtPhiHat_neg ν x]
    · linarith [hnn (neg_pos.mpr hy).le (neg_pos.mpr hx).le (neg_lt_neg hxy),
        sqrtPhiHat_neg ν x, sqrtPhiHat_neg ν y]

/-- Positivity of `deriv (sqrtPhiHat ν) x` on all of `ℝ` for `-1 < ν`. -/
theorem deriv_sqrtPhiHat_pos {ν : ℝ} (hν : -1 < ν) (x : ℝ) : 0 < deriv (sqrtPhiHat ν) x := by
  have hpos : ∀ y : ℝ, 0 < y → 0 < deriv (sqrtPhiHat ν) y := fun y hy ↦ by
    have hvp := phiHat_zero hν ▸ strictMonoOn_phiHat_Ici hν le_rfl (sq_nonneg y) (sq_pos_of_pos hy)
    have hloc : sqrtPhiHat ν =ᶠ[𝓝 y]
        fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * Real.log (phiHat ν (t ^ 2))) :=
      (eventually_of_mem (Ioi_mem_nhds hy)) fun t (ht : 0 < t) ↦ by
        have hpt :=
          phiHat_zero hν ▸ strictMonoOn_phiHat_Ici hν le_rfl (sq_nonneg t) (sq_pos_of_pos ht)
        rw [sqrtPhiHat_eq_sqrt_phiHat hν ht.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpt,
          mul_comm (Real.log _) (1 / 2 : ℝ)]
    have hφ2 : HasDerivAt (fun t : ℝ ↦ phiHat ν (t ^ 2))
        (deriv (phiHat ν) (y ^ 2) * (↑2 * y ^ (2 - 1))) y :=
      ((analyticAt_phiHat hν (sq_nonneg y)).differentiableAt.hasDerivAt.comp
        (h := fun t : ℝ ↦ t ^ 2) y (hasDerivAt_pow 2 y)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hloc.deriv_eq, (((hφ2.log hvp.ne').const_mul (1 / 2 : ℝ)).exp).deriv]
    have hdp := deriv_phiHat_pos hν (sq_nonneg y); positivity
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hd : HasDerivAt (sqrtPhiHat ν) (-(deriv (sqrtPhiHat ν) (-x) * (-1))) x :=
      (((analyticAt_sqrtPhiHat hν (-x)).differentiableAt.hasDerivAt.comp x
        (hasDerivAt_id x).neg).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp)
    rw [hd.deriv]; simp only [mul_neg, mul_one, neg_neg]; exact hpos (-x) (neg_pos.mpr hx)
  · have hH : DifferentiableAt ℝ
        (fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * Real.log (dslope (phiHat ν) 0 (t ^ 2)))) 0 :=
      (analyticAt_const.mul ((((analyticAt_phiHat hν (sq_nonneg 0)).dslope 0).comp_of_eq
        ((analyticAt_id (𝕜 := ℝ) (E := ℝ)).pow 2) rfl).log
        (dslope_phiHat_pos hν (sq_nonneg 0)))).rexp.differentiableAt
    rw [(((hasDerivAt_id (0 : ℝ)).mul hH.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply, id_eq]; rw [sqrtPhiHat_apply, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos (dslope_phiHat_pos hν (sq_nonneg t)),
          mul_comm (Real.log _) (1 / 2 : ℝ)])).deriv]; simp [Real.exp_pos]
  · exact hpos x hx

/-- Bijectivity onto `(0, ∞)`: `(sqrtPhiHat ν) '' Set.Ioi 0 = Set.Ioi 0` for `-1 < ν`. -/
theorem image_sqrtPhiHat_Ioi_zero {ν : ℝ} (hν : -1 < ν) :
    (sqrtPhiHat ν) '' Set.Ioi 0 = Set.Ioi 0 := by
  refine subset_antisymm
    (by rintro _ ⟨x, hx, rfl⟩; rw [mem_Ioi, ← sqrtPhiHat_zero ν]
        exact strictMono_sqrtPhiHat hν hx)
    fun τ (hτ : 0 < τ) ↦ ?_
  rcases (image_phiHat_Ioi_zero hν).symm.subset (sq_pos_of_pos hτ) with ⟨v, hv, hv_eq⟩
  exact ⟨Real.sqrt v, Real.sqrt_pos.mpr hv, by
    rw [sqrtPhiHat_eq_sqrt_phiHat hν (Real.sqrt_nonneg v), Real.sq_sqrt hv.le, hv_eq,
      Real.sqrt_sq hτ.le]⟩

/-- Global inverse `x(\tau)` of `\tau = \sqrt{\hat{\psi}(x)}`. -/
def invSqrtPhiHat (ν : ℝ) : ℝ → ℝ := Function.invFun (sqrtPhiHat ν)

/-- Unfolds `invSqrtPhiHat`. -/
theorem invSqrtPhiHat_def : invSqrtPhiHat = fun ν ↦ Function.invFun (sqrtPhiHat ν) := by rfl

/-- Pointwise evaluation of `invSqrtPhiHat`. -/
@[simp] theorem invSqrtPhiHat_apply (ν τ : ℝ) :
    invSqrtPhiHat ν τ = Function.invFun (sqrtPhiHat ν) τ := by rfl

/-- Left inverse `invSqrtPhiHat ν (sqrtPhiHat ν x) = x` for `-1 < ν`. -/
theorem invSqrtPhiHat_sqrtPhiHat {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    invSqrtPhiHat ν (sqrtPhiHat ν x) = x :=
  Function.leftInverse_invFun (strictMono_sqrtPhiHat hν).injective x

/-- Origin value `invSqrtPhiHat ν 0 = 0` for `-1 < ν`. -/
theorem invSqrtPhiHat_zero {ν : ℝ} (hν : -1 < ν) : invSqrtPhiHat ν 0 = 0 := by
  have h0 := invSqrtPhiHat_sqrtPhiHat hν 0; rwa [sqrtPhiHat_zero ν] at h0

/-- Right inverse `sqrtPhiHat ν (invSqrtPhiHat ν τ) = τ` for all `τ : ℝ` when `-1 < ν`. -/
theorem sqrtPhiHat_invSqrtPhiHat {ν : ℝ} (hν : -1 < ν) (τ : ℝ) :
    sqrtPhiHat ν (invSqrtPhiHat ν τ) = τ := by
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · rcases (image_sqrtPhiHat_Ioi_zero hν).symm.subset (neg_pos.mpr hτ) with ⟨x, _, hx_eq⟩
    refine Function.invFun_eq ⟨-x, ?_⟩; rw [sqrtPhiHat_neg, hx_eq, neg_neg]
  · rw [invSqrtPhiHat_zero hν, sqrtPhiHat_zero]
  · rcases (image_sqrtPhiHat_Ioi_zero hν).symm.subset hτ with ⟨x, _, rfl⟩
    exact Function.invFun_eq ⟨x, rfl⟩

/-- Oddness `invSqrtPhiHat ν (-τ) = -invSqrtPhiHat ν τ` for `-1 < ν`. -/
theorem invSqrtPhiHat_neg {ν : ℝ} (hν : -1 < ν) (τ : ℝ) :
    invSqrtPhiHat ν (-τ) = -invSqrtPhiHat ν τ := by
  apply (strictMono_sqrtPhiHat hν).injective
  rw [sqrtPhiHat_invSqrtPhiHat hν, sqrtPhiHat_neg, sqrtPhiHat_invSqrtPhiHat hν]

/-- Positivity `0 < invSqrtPhiHat ν τ` for `0 < τ` and `-1 < ν`. -/
theorem invSqrtPhiHat_pos {ν : ℝ} (hν : -1 < ν) {τ : ℝ} (hτ : 0 < τ) :
    0 < invSqrtPhiHat ν τ :=
  (strictMono_sqrtPhiHat hν).lt_iff_lt.mp
    (by rw [sqrtPhiHat_zero, sqrtPhiHat_invSqrtPhiHat hν]; exact hτ)

/-- Local analyticity of `invSqrtPhiHat ν` at `0` for `-1 < ν`. -/
theorem analyticAt_invSqrtPhiHat {ν : ℝ} (hν : -1 < ν) : AnalyticAt ℝ (invSqrtPhiHat ν) 0 := by
  have hψ := analyticAt_sqrtPhiHat hν 0
  have hψ' : deriv (sqrtPhiHat ν) 0 ≠ 0 := (deriv_sqrtPhiHat_pos hν 0).ne'
  have hg_an := hψ.analyticAt_localInverse hψ'; rw [sqrtPhiHat_zero] at hg_an
  have hg_right := hψ.hasStrictDerivAt.eventually_right_inverse hψ'
  rw [sqrtPhiHat_zero] at hg_right
  exact hg_an.congr (hg_right.mono fun _ hτ ↦
    ((congrArg (invSqrtPhiHat ν) hτ.symm).trans (invSqrtPhiHat_sqrtPhiHat hν _)).symm)

/-- Change-of-variable identity reducing `\hat{\mathcal{I}}_n` to a Watson-ready Laplace
integral. -/
theorem mathcalIHat_eq_integral_invSqrtPhiHat {ν : ℝ} (hν : -1 < ν) (n : ℝ) :
    (IntegrableOn (fun w : ℝ ↦ Real.exp (-n * w) *
        ((1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * deriv (invSqrtPhiHat ν) (w ^ (1 / 2 : ℝ))))
        (Set.Ioi 0) volume ↔ 0 < n) ∧
      mathcalIHat ν n = ∫ w in Set.Ioi (0 : ℝ), Real.exp (-n * w) *
        ((1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * deriv (invSqrtPhiHat ν) (w ^ (1 / 2 : ℝ))) := by
  have hcov := integrableOn_iff_and_integral_eq_inverse isOpen_Ioi
    ((strictMono_sqrtPhiHat hν).strictMonoOn (Set.Ioi 0)) (image_sqrtPhiHat_Ioi_zero hν)
    (fun x _ ↦ (analyticAt_sqrtPhiHat hν x).differentiableAt.hasDerivAt)
    (fun x _ ↦ deriv_sqrtPhiHat_pos hν x)
    (fun τ hτ ↦ invSqrtPhiHat_pos hν hτ) (fun τ _ ↦ sqrtPhiHat_invSqrtPhiHat hν τ)
    (fun x : ℝ ↦ Real.exp (-n * (sqrtPhiHat ν x) ^ 2))
  have hcongr_x : Set.EqOn (fun x : ℝ ↦ (mathcalIHatIntegrand ν x) ^ (-n))
      (fun x : ℝ ↦ Real.exp (-n * (sqrtPhiHat ν x) ^ 2)) (Set.Ioi 0) := fun x (hx : 0 < x) ↦ by
    dsimp only; rw [sqrtPhiHat_sq hν x, psiIHat_apply, ← scaledBesselI_eq_mathcalIHatIntegrand hx,
      Real.rpow_def_of_pos (scaledBesselI_pos hν x), mul_comm (-n)]
  have hcov_rpow := integral_Ioi_exp_neg_mul_rpow_mul two_pos n (deriv (invSqrtPhiHat ν))
  have hw_eq : Set.EqOn (fun w : ℝ ↦ Real.exp (-n * w) *
      ((2 : ℝ)⁻¹ * w ^ ((2 : ℝ)⁻¹ - 1) * deriv (invSqrtPhiHat ν) (w ^ (2 : ℝ)⁻¹)))
      (fun w : ℝ ↦ Real.exp (-n * w) *
        ((1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * deriv (invSqrtPhiHat ν) (w ^ (1 / 2 : ℝ))))
      (Set.Ioi 0) := fun _ _ ↦ by dsimp only; norm_num
  have hτ_eq : Set.EqOn (fun τ : ℝ ↦ deriv (invSqrtPhiHat ν) τ *
      Real.exp (-n * (sqrtPhiHat ν (invSqrtPhiHat ν τ)) ^ 2))
      (fun τ : ℝ ↦ Real.exp (-n * τ ^ (2 : ℝ)) * deriv (invSqrtPhiHat ν) τ) (Set.Ioi 0) :=
    fun _ _ ↦ by dsimp only; rw [sqrtPhiHat_invSqrtPhiHat hν, Real.rpow_two, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_congr_fun hw_eq measurableSet_Ioi, ← hcov_rpow.1,
      ← integrableOn_congr_fun hτ_eq measurableSet_Ioi, ← hcov.1,
      ← integrableOn_congr_fun hcongr_x measurableSet_Ioi]
    refine ⟨fun hint ↦ by_contra fun hn0 ↦ ?_, integrableOn_mathcalIHat hν⟩
    have hnot : ¬ IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (0 : ℝ)) volume := by
      rw [MeasureTheory.integrableOn_const_iff]; simp
    refine hnot (Integrable.mono' hint measurable_const.aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_one]; exact Real.one_le_rpow
      (scaledBesselI_eq_mathcalIHatIntegrand hx ▸ one_le_scaledBesselI hν x)
      (neg_nonneg.mpr (not_lt.mp hn0))
  · rw [mathcalIHat_apply, setIntegral_congr_fun measurableSet_Ioi hcongr_x, hcov.2,
      setIntegral_congr_fun measurableSet_Ioi hτ_eq, hcov_rpow.2]
    exact setIntegral_congr_fun measurableSet_Ioi hw_eq

/-! ### 2. Explicit Coefficients `\hat{A}_0, \dots, \hat{A}_5` and Taylor Extraction -/

/-- Exact rational coefficients `\hat{A}_0, \dots, \hat{A}_5` (`main.tex:185–188`) in
`(2 \sqrt{1 + \nu})^{-1} dx / d\tau = \sum_{k=0}^\infty \hat{A}_k \tau^{2k}`. -/
def exactSec2HatCoeffA (ν : ℝ) : ℕ → ℝ
  | 0 => 1 | 1 => 3 / (4 * (2 + ν))
  | 2 => -5 * (1 + 11 * ν) / (96 * (2 + ν) ^ 2 * (3 + ν))
  | 3 => -7 * (20 + 9 * ν - 17 * ν ^ 2) / (128 * (2 + ν) ^ 3 * (3 + ν) * (4 + ν))
  | 4 => (75404 + 262439 * ν + 182205 * ν ^ 2 - 28031 * ν ^ 3 - 19409 * ν ^ 4) /
      (10240 * (2 + ν) ^ 4 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν))
  | 5 => 11 * (127864 - 364742 * ν - 1417421 * ν ^ 2 - 966731 * ν ^ 3 +
      8605 * ν ^ 4 + 48361 * ν ^ 5) /
      (122880 * (2 + ν) ^ 5 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν) * (6 + ν))
  | _ => 0

/-- Unfolds `exactSec2HatCoeffA`. -/
theorem exactSec2HatCoeffA_def : exactSec2HatCoeffA = fun ν ↦ fun
    | 0 => 1 | 1 => 3 / (4 * (2 + ν))
    | 2 => -5 * (1 + 11 * ν) / (96 * (2 + ν) ^ 2 * (3 + ν))
    | 3 => -7 * (20 + 9 * ν - 17 * ν ^ 2) / (128 * (2 + ν) ^ 3 * (3 + ν) * (4 + ν))
    | 4 => (75404 + 262439 * ν + 182205 * ν ^ 2 - 28031 * ν ^ 3 - 19409 * ν ^ 4) /
        (10240 * (2 + ν) ^ 4 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν))
    | 5 => 11 * (127864 - 364742 * ν - 1417421 * ν ^ 2 - 966731 * ν ^ 3 +
        8605 * ν ^ 4 + 48361 * ν ^ 5) /
        (122880 * (2 + ν) ^ 5 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν) * (6 + ν))
    | _ => 0 := by rfl

/-- Pointwise evaluation of `exactSec2HatCoeffA`. -/
theorem exactSec2HatCoeffA_apply (ν : ℝ) (k : ℕ) : exactSec2HatCoeffA ν k = match k with
    | 0 => 1 | 1 => 3 / (4 * (2 + ν))
    | 2 => -5 * (1 + 11 * ν) / (96 * (2 + ν) ^ 2 * (3 + ν))
    | 3 => -7 * (20 + 9 * ν - 17 * ν ^ 2) / (128 * (2 + ν) ^ 3 * (3 + ν) * (4 + ν))
    | 4 => (75404 + 262439 * ν + 182205 * ν ^ 2 - 28031 * ν ^ 3 - 19409 * ν ^ 4) /
        (10240 * (2 + ν) ^ 4 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν))
    | 5 => 11 * (127864 - 364742 * ν - 1417421 * ν ^ 2 - 966731 * ν ^ 3 +
        8605 * ν ^ 4 + 48361 * ν ^ 5) /
        (122880 * (2 + ν) ^ 5 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν) * (6 + ν))
    | _ => 0 := by cases k <;> rfl

private lemma iteratedDeriv_comp_neg (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (fun y ↦ f (-y)) x = (-1 : ℝ) ^ k * iteratedDeriv k f (-x) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
    have hd : deriv (fun y ↦ f (-y)) = -(fun y ↦ deriv f (-y)) := by ext y; simp [deriv_comp_neg]
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd, iteratedDeriv_neg, ih (deriv f) x,
      pow_succ']; ring

/-- Vanishing of odd Taylor coefficients of `deriv (invSqrtPhiHat ν)` at `0`. -/
theorem iteratedDeriv_odd_deriv_invSqrtPhiHat_eq_zero {ν : ℝ} (hν : -1 < ν) (m : ℕ) :
    iteratedDeriv (2 * m + 1) (deriv (invSqrtPhiHat ν)) 0 = 0 := by
  have heven : (fun τ : ℝ ↦ deriv (invSqrtPhiHat ν) (-τ)) = deriv (invSqrtPhiHat ν) := by
    ext τ
    have h1 : -(fun y : ℝ ↦ invSqrtPhiHat ν (-y)) = invSqrtPhiHat ν := by
      ext y; rw [Pi.neg_apply, invSqrtPhiHat_neg hν, neg_neg]
    have h2 : deriv (-(fun y : ℝ ↦ invSqrtPhiHat ν (-y))) τ = deriv (invSqrtPhiHat ν) (-τ) := by
      rw [deriv.neg, deriv_comp_neg, neg_neg]
    rw [← h2, h1]
  have h := congrArg (fun g : ℝ → ℝ ↦ iteratedDeriv (2 * m + 1) g 0) heven
  rw [iteratedDeriv_comp_neg, neg_zero,
    show (-1 : ℝ) ^ (2 * m + 1) = -1 by simp [pow_add, pow_mul]] at h; linarith

/-- Exact even Taylor coefficients of `deriv (invSqrtPhiHat ν)` at `0` for `k < 6`
(`main.tex:182–188`). -/
theorem iteratedDeriv_deriv_invSqrtPhiHat_eq_exactSec2HatCoeffA {ν : ℝ} (hν : -1 < ν) {k : ℕ}
    (hk : k < 6) :
    iteratedDeriv (2 * k) (deriv (invSqrtPhiHat ν)) 0 / (((2 * k)! : ℕ) : ℝ) =
      2 * Real.sqrt (1 + ν) * exactSec2HatCoeffA ν k := by
  have h1 : 0 < 1 + ν := by linarith
  have hφ := analyticAt_phiHat hν le_rfl
  have hφ0 : phiHat ν 0 = 0 := phiHat_zero hν
  have hφ' : 0 < deriv (phiHat ν) 0 := deriv_phiHat_pos hν le_rfl
  let g₀ := hφ.hasStrictDerivAt.localInverse (phiHat ν) (deriv (phiHat ν) 0) 0 hφ'.ne'
  have hg₀_0 : g₀ 0 = 0 := by
    have h := (hφ.hasStrictDerivAt.eventually_left_inverse hφ'.ne').self_of_nhds; rwa [hφ0] at h
  obtain ⟨S₀, hS₀_an, hS₀_pos, hS₀_sq_near, hhat_sub_poly⟩ :=
    phiHat_localInverse_sqrt_series hν hφ hφ'.ne'
  have hhat_sub : (fun w : ℝ ↦ S₀ w + 2 * w * deriv S₀ w -
      ∑ j ∈ Finset.range 6, exactSec2HatCoeffA ν j * w ^ j) =O[𝓝 0] (fun w ↦ w ^ 6) :=
    hhat_sub_poly.congr_left fun w ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        exactSec2HatCoeffA]
      ring
  let x₁ : ℝ → ℝ := fun τ ↦ 2 * Real.sqrt (1 + ν) * τ * S₀ (τ ^ 2)
  have hsq_ten : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have hx₁_eq_inv : invSqrtPhiHat ν =ᶠ[𝓝 (0 : ℝ)] x₁ := by
    have hφ_right := hφ.hasStrictDerivAt.eventually_right_inverse hφ'.ne'; rw [hφ0] at hφ_right
    refine ((hsq_ten.eventually hS₀_sq_near).and
      ((hsq_ten.eventually hS₀_pos).and (hsq_ten.eventually hφ_right))).mono
      fun τ ⟨hSsq, hSpos, hright⟩ ↦ ?_
    have hSsq' : S₀ (τ ^ 2) ^ 2 = (4 * (1 + ν))⁻¹ * dslope g₀ 0 (τ ^ 2) := hSsq
    have hx1_sq : (x₁ τ) ^ 2 = g₀ (τ ^ 2) := by
      rcases eq_or_ne τ 0 with rfl | hτ0
      · simp [x₁, hg₀_0]
      · dsimp only [x₁]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1.le, hSsq',
          dslope_of_ne _ (pow_ne_zero 2 hτ0), slope_def_field, sub_zero, hg₀_0]
        field_simp [h1.ne', pow_ne_zero 2 hτ0]; ring
    have hsqrt_eq : sqrtPhiHat ν (x₁ τ) = τ := by
      have hsq : (sqrtPhiHat ν (x₁ τ)) ^ 2 = τ ^ 2 := by
        rw [sqrtPhiHat_sq hν, psiIHat_apply, scaledBesselI_apply, ← phiHat_apply, hx1_sq, hright]
      have hprod : 0 ≤ sqrtPhiHat ν (x₁ τ) * τ := by
        rw [sqrtPhiHat_apply, show x₁ τ * Real.sqrt (dslope (phiHat ν) 0 (x₁ τ ^ 2)) * τ =
            τ ^ 2 * (2 * Real.sqrt (1 + ν) * S₀ (τ ^ 2) *
              Real.sqrt (dslope (phiHat ν) 0 (x₁ τ ^ 2))) by dsimp only [x₁]; ring]
        exact mul_nonneg (sq_nonneg τ) (mul_nonneg (mul_nonneg (by positivity) hSpos.le)
          (Real.sqrt_nonneg _))
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · rw [h] at hprod; have : τ = 0 := by nlinarith [sq_nonneg τ]
        rw [h, this, neg_zero]
    exact (congrArg (invSqrtPhiHat ν) hsqrt_eq.symm).trans (invSqrtPhiHat_sqrtPhiHat hν _)
  have hx₁_deriv : ∀ᶠ τ in 𝓝 (0 : ℝ),
      deriv x₁ τ = 2 * Real.sqrt (1 + ν) * (S₀ (τ ^ 2) + 2 * τ ^ 2 * deriv S₀ (τ ^ 2)) :=
    (hsq_ten.eventually hS₀_an.eventually_analyticAt).mono fun τ hτ ↦ by
      have hd1 := hτ.differentiableAt.hasDerivAt.comp
        (h := fun t : ℝ ↦ t ^ 2) τ (hasDerivAt_pow 2 τ)
      have hx₁_d : HasDerivAt x₁
          (2 * Real.sqrt (1 + ν) * 1 * S₀ (τ ^ 2) +
            2 * Real.sqrt (1 + ν) * τ * (deriv S₀ (τ ^ 2) * (↑2 * τ ^ (2 - 1)))) τ :=
        (((hasDerivAt_id τ).const_mul (2 * Real.sqrt (1 + ν))).mul hd1).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rw [hx₁_d.deriv]; ring
  let P := ∑ j ∈ Finset.range 6,
    Polynomial.C (2 * Real.sqrt (1 + ν) * exactSec2HatCoeffA ν j) * Polynomial.X ^ (2 * j)
  have hbig : (fun τ : ℝ ↦ deriv (invSqrtPhiHat ν) τ - P.eval τ) =O[𝓝 0] (fun τ ↦ τ ^ 12) :=
    ((hhat_sub.comp_tendsto hsq_ten).const_mul_left (2 * Real.sqrt (1 + ν))).congr'
      (((Filter.EventuallyEq.deriv hx₁_eq_inv).and hx₁_deriv).mono fun τ ⟨hd1, hd2⟩ ↦ by
        have hev : P.eval τ = ∑ j ∈ Finset.range 6,
            (2 * Real.sqrt (1 + ν) * exactSec2HatCoeffA ν j) * τ ^ (2 * j) := by
          simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
        dsimp only [Function.comp_apply]; rw [hd1, hd2, hev, mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul]; ring)
      (Eventually.of_forall fun τ ↦ by dsimp only [Function.comp_apply]; ring)
  rw [analyticAt_coeff_eq_of_sub_eval_isBigO (analyticAt_invSqrtPhiHat hν).deriv hbig (2 * k)
    (by omega)]
  have hcoeff : P.coeff (2 * k) = ∑ j ∈ Finset.range 6,
      (Polynomial.C (2 * Real.sqrt (1 + ν) * exactSec2HatCoeffA ν j) *
        Polynomial.X ^ (2 * j)).coeff (2 * k) := by
    simp [P]
  rw [hcoeff]; simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hj)
    fun h ↦ (h (Finset.mem_range.mpr hk)).elim]; simp

/-! ### 3. Asymptotic Expansions of `\hat{\mathcal{I}}_n` (`\ref{e34}`, `main.tex:192`) -/

private lemma isBigO_pow_mul_continuous {K : ℕ} {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    (fun x : ℝ ↦ x ^ K * g x) =O[𝓝 0] (fun x ↦ x ^ K) := by
  simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ K) (𝓝 0)).mul
    (Asymptotics.isBigO_const_of_tendsto hg.tendsto one_ne_zero)

private lemma sum_range_two_mul_even (M : ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 * M), (if Even j then a j else 0) =
      ∑ k ∈ Finset.range M, a (2 * k) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : Even (2 * M) := ⟨M, by ring⟩
    have h2 : ¬Even (2 * M + 1) := Nat.not_even_iff_odd.mpr ⟨M, rfl⟩
    simp [h1, h2]

/-- **All-orders Poincaré expansion of `\hat{\mathcal{I}}_n` (`\ref{e34}`, `main.tex:192`)**. -/
theorem hatMathcalI_asymptotic {ν : ℝ} (hν : -1 < ν) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (n : ℝ) ↦ n ^ (-(k + 1 / 2 : ℝ))) (mathcalIHat ν)
      (fun k ↦ (1 / 2 : ℝ) * (iteratedDeriv (2 * k) (deriv (invSqrtPhiHat ν)) 0 /
        (((2 * k)! : ℕ) : ℝ)) * Real.Gamma (k + 1 / 2 : ℝ)) := by
  rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]; intro M
  let f : ℝ → ℝ := fun w ↦
    (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * deriv (invSqrtPhiHat ν) (w ^ (1 / 2 : ℝ))
  let p : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 / 2
  let c : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) *
    (iteratedDeriv (2 * k) (deriv (invSqrtPhiHat ν)) 0 / (((2 * k)! : ℕ) : ℝ))
  have hint : IntegrableOn (fun w : ℝ ↦ Real.exp (-1 * w) * f w) (Set.Ioi 0) volume :=
    (mathcalIHat_eq_integral_invSqrtPhiHat hν 1).1.mpr zero_lt_one
  have hf_exp : (fun w : ℝ ↦ f w - ∑ k ∈ Finset.range M, c k * w ^ (p k - 1)) =O[𝓝[>] 0]
      (fun w ↦ w ^ (p M - 1)) := by
    obtain ⟨G, hGa, hG⟩ := AnalyticAt.exists_eventuallyEq_sum_add_pow_mul
      ((analyticAt_invSqrtPhiHat hν).deriv) (2 * M)
    have hG_big : (fun τ : ℝ ↦ deriv (invSqrtPhiHat ν) τ - ∑ k ∈ Finset.range M,
        (iteratedDeriv (2 * k) (deriv (invSqrtPhiHat ν)) 0 / (((2 * k)! : ℕ) : ℝ)) *
          τ ^ (2 * k)) =O[𝓝 0] (fun τ ↦ τ ^ (2 * M)) := by
      refine (isBigO_pow_mul_continuous hGa.continuousAt).congr' (hG.mono fun τ hτ ↦ ?_)
        EventuallyEq.rfl
      have hite : ∀ j ∈ Finset.range (2 * M),
          (τ ^ j / (j ! : ℝ)) • iteratedDeriv j (deriv (invSqrtPhiHat ν)) 0 =
            if Even j then (iteratedDeriv j (deriv (invSqrtPhiHat ν)) 0 / (j ! : ℝ)) * τ ^ j
            else 0 := fun j _ ↦ by
        by_cases hj : Even j
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, smul_eq_mul]; ring
        · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hj
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
            iteratedDeriv_odd_deriv_invSqrtPhiHat_eq_zero hν m, smul_zero]
      have heven : ∑ j ∈ Finset.range (2 * M),
          (τ ^ j / (j ! : ℝ)) • iteratedDeriv j (deriv (invSqrtPhiHat ν)) 0 =
          ∑ k ∈ Finset.range M,
            (iteratedDeriv (2 * k) (deriv (invSqrtPhiHat ν)) 0 / (((2 * k)! : ℕ) : ℝ)) *
              τ ^ (2 * k) := by
        rw [Finset.sum_congr rfl hite, sum_range_two_mul_even M
          (fun j ↦ (iteratedDeriv j (deriv (invSqrtPhiHat ν)) 0 / (j ! : ℝ)) * τ ^ j)]
      dsimp only; rw [hτ, smul_eq_mul, heven, add_sub_cancel_left]
    have hsqrt_ten : Tendsto (fun w : ℝ ↦ w ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
          nhdsWithin_le_nhds
    refine ((Asymptotics.isBigO_refl (fun w : ℝ ↦ w ^ (-(1 / 2 : ℝ))) (𝓝[>] 0)).mul
      ((hG_big.comp_tendsto hsqrt_ten).const_mul_left (1 / 2 : ℝ))).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
      dsimp only [f, c, p, Function.comp_apply]
      rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hpow : (w ^ (1 / 2 : ℝ)) ^ (2 * k) * w ^ (-(1 / 2 : ℝ)) =
          w ^ ((k : ℝ) + 1 / 2 - 1) := by
        rw [← Real.rpow_natCast (w ^ (1 / 2 : ℝ)) (2 * k), ← Real.rpow_mul hw.le,
          ← Real.rpow_add hw]; congr 1; push_cast; ring
      rw [← hpow]; ring
    · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
      dsimp only [p, Function.comp_apply]
      rw [← Real.rpow_natCast (w ^ (1 / 2 : ℝ)) (2 * M), ← Real.rpow_mul hw.le,
        ← Real.rpow_add hw]; congr 1; push_cast; ring
  exact (hasPoincareExpansion_rpow_laplace_Ioi (p := p) (c := c) (M := M) (σ₀ := 1)
    (by norm_num [p]) (fun _ _ h ↦ by dsimp only [p]; linarith [Nat.cast_lt (α := ℝ).mpr h])
    hint hf_exp).congr_left
    (Eventually.of_forall fun n ↦ (mathcalIHat_eq_integral_invSqrtPhiHat hν n).2.symm)

/-- Order-`6` Poincaré expansion of `\hat{\mathcal{I}}_n` in terms of `exactSec2HatCoeffA ν k`. -/
theorem hatMathcalI_hasPoincareExpansion_six {ν : ℝ} (hν : -1 < ν) :
    Asymptotics.HasPoincareExpansion atTop (fun k (n : ℝ) ↦ n ^ (-(k + 1 / 2 : ℝ)))
      (mathcalIHat ν)
      (fun k ↦ (1 + ν) ^ (1 / 2 : ℝ) * exactSec2HatCoeffA ν k * Real.Gamma (k + 1 / 2 : ℝ)) 6 := by
  have h6 := Asymptotics.hasPoincareExpansion_iff.mp
    ((Asymptotics.hasAllOrdersPoincareExpansion_iff.mp (hatMathcalI_asymptotic hν)) 6)
  rw [Asymptotics.hasPoincareExpansion_iff]
  refine h6.congr_left fun n ↦ congrArg (mathcalIHat ν n - ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hex := iteratedDeriv_deriv_invSqrtPhiHat_eq_exactSec2HatCoeffA hν (Finset.mem_range.mp hk)
  simp only [smul_eq_mul, hex, ← Real.sqrt_eq_rpow]; ring

/-- **Explicit 6-term asymptotic expansion (`\ref{e34}`, `main.tex:185–192`) of
`\hat{\mathcal{I}}_n`**. -/
theorem hatMathcalI_explicit {ν : ℝ} (hν : -1 < ν) :
    (fun n : ℝ ↦ mathcalIHat ν n - (1 + ν) ^ (1 / 2 : ℝ) * (
        Real.Gamma (1 / 2 : ℝ) * n ^ (-(1 / 2 : ℝ)) +
        3 / (4 * (2 + ν)) * Real.Gamma (3 / 2 : ℝ) * n ^ (-(3 / 2 : ℝ)) -
        5 * (1 + 11 * ν) / (96 * (2 + ν) ^ 2 * (3 + ν)) *
          Real.Gamma (5 / 2 : ℝ) * n ^ (-(5 / 2 : ℝ)) -
        7 * (20 + 9 * ν - 17 * ν ^ 2) / (128 * (2 + ν) ^ 3 * (3 + ν) * (4 + ν)) *
          Real.Gamma (7 / 2 : ℝ) * n ^ (-(7 / 2 : ℝ)) +
        (75404 + 262439 * ν + 182205 * ν ^ 2 - 28031 * ν ^ 3 - 19409 * ν ^ 4) /
          (10240 * (2 + ν) ^ 4 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν)) *
          Real.Gamma (9 / 2 : ℝ) * n ^ (-(9 / 2 : ℝ)) +
        11 * (127864 - 364742 * ν - 1417421 * ν ^ 2 - 966731 * ν ^ 3 +
          8605 * ν ^ 4 + 48361 * ν ^ 5) /
          (122880 * (2 + ν) ^ 5 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν) * (6 + ν)) *
          Real.Gamma (11 / 2 : ℝ) * n ^ (-(11 / 2 : ℝ))))
      =O[atTop] (fun n : ℝ ↦ n ^ (-(13 / 2 : ℝ))) := by
  refine (Asymptotics.hasPoincareExpansion_iff.mp
    (hatMathcalI_hasPoincareExpansion_six hν)).congr' (Eventually.of_forall fun n ↦ by
      dsimp only; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        smul_eq_mul, exactSec2HatCoeffA_apply]; norm_num; ring)
    (Eventually.of_forall fun _ ↦ by dsimp only; norm_num)

end Papers.arxiv_2102_02663

end
