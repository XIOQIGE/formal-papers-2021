module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Non-Existence and
   Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model", arXiv:2103.16661,
   https://arxiv.org/abs/2103.16661, DOI: https://doi.org/10.1103/PhysRevD.103.124045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16661.RankineHugoniot
public import Papers.arxiv_2103_16661.CausalityAppendix

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Desingularized `(v, w)` ODE, Barriers, and Time-Reparametrization Lift

Desingularized planar ODE infrastructure for the Case 1 disproof of the literal misprinted strict
causality condition `(1.14)` (`IsLiteralStrictlyCausal`) at `(η, μ, ν) = (3 / 4, 1, 1 / 100)`
across all shock parameters `qt ∈ (3 / 4, 1)` of `arXiv:2103.16661`:

* **Regular `(v, w)` coordinates & vector field `literalX`**: `uVel`, `wEq`, `vwPhi`, `literalX1`,
  `literalX2`, `literalX`, determinant polynomial `literalDetPoly`, and the exact algebraic lifting
  identity connecting `B2 (3 / 4) 1 (1 / 100)` along `vwPhi` to `F2`, yielding the
  time-reparametrization theorem `isDissipationProfile2_of_literalX_integralCurve`.
* **`(S, Δw)` factorizations & lower barrier**: exact factorizations `literalX1_eq_factor` and
  `literalX2_eq_factor`, equilibrium vanishing at `(vPlus qt, wEq (vPlus qt))` and
  `(vMinus qt, wEq (vMinus qt))`, and positivity of the lower barrier normal derivative along
  `w = wEq v` (`literalX2_sub_lowerSlope_pos`).
* **Upper barrier `wUpper` & inward-pointing bounds**: exact verification of `literalX1 < 0` on
  the wedge `wEq v ≤ w ≤ wUpper qt v` and `literalX2 - upperSlope * literalX1 < 0` along
  `w = wUpper qt v` in both parameter regimes (`qt ≤ 999 / 1000` and `qt > 999 / 1000`).

## Source correspondence

`TWRFD_v270321.tex` (§1 `(1.14)` L180–182, §3 L424–496 & L588–673).
-/

public section

namespace Papers.arxiv_2103_16661

open Filter Matrix Set Topology intervalIntegral

private lemma neg_of_mul_neg_of_pos_left {c x : ℝ} (hc : 0 < c) (h : c * x < 0) : x < 0 := by
  by_contra hle; push Not at hle; linarith [mul_nonneg hc.le hle]

/-! ### 1. Desingularized `(v, w)` Coordinates, Vector Field, and Exact ODE Lift -/

section DesingularizedODE

/-- Hyperbolic velocity component `u(v) = √(1 + v²)` on `ℝ`. -/
noncomputable def uVel (v : ℝ) : ℝ := Real.sqrt (1 + v ^ 2)

theorem uVel_def (v : ℝ) : uVel v = Real.sqrt (1 + v ^ 2) := by rfl
theorem uVel_pos (v : ℝ) : 0 < uVel v := by rw [uVel_def]; exact Real.sqrt_pos.mpr (by positivity)
@[simp] theorem uVel_sq (v : ℝ) : uVel v ^ 2 = 1 + v ^ 2 := by
  rw [uVel_def, Real.sq_sqrt (by positivity)]
theorem uVel_ge_one (v : ℝ) : 1 ≤ uVel v := by
  rw [uVel_def, Real.one_le_sqrt]; linarith [sq_nonneg v]

theorem hasDerivAt_uVel (v : ℝ) : HasDerivAt uVel (v / uVel v) v := by
  have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) ((2 * v) / (2 * uVel v)) v := by
    simpa [uVel_def] using ((hasDerivAt_pow 2 v).const_add 1).sqrt (by positivity)
  refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (uVel_def x).symm)).congr_deriv ?_
  field_simp [(uVel_pos v).ne']

theorem contDiff_uVel : ContDiff ℝ 1 uVel := by
  rw [show uVel = fun v : ℝ ↦ Real.sqrt (1 + v ^ 2) from funext uVel_def]
  exact (by fun_prop : ContDiff ℝ 1 fun v : ℝ ↦ 1 + v ^ 2).sqrt fun v ↦ by positivity

/-- Equilibrium curve `w₀(v) = (4 v² + 1) / 3` (`T¹¹ = 1`). -/
noncomputable def wEq (v : ℝ) : ℝ := (4 * v ^ 2 + 1) / 3
theorem wEq_def (v : ℝ) : wEq v = (4 * v ^ 2 + 1) / 3 := by rfl
theorem wEq_pos (v : ℝ) : 0 < wEq v := by rw [wEq_def]; positivity
theorem hasDerivAt_wEq (v : ℝ) : HasDerivAt wEq ((8 / 3 : ℝ) * v) v :=
  ((((hasDerivAt_pow 2 v).const_mul 4).add_const 1).div_const 3 |>.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (wEq_def x).symm)).congr_deriv (by ring)
theorem contDiff_wEq : ContDiff ℝ 1 wEq := by
  rw [show wEq = fun v : ℝ ↦ (4 * v ^ 2 + 1) / 3 from funext wEq_def]; fun_prop

/-- Coordinate embedding `Φ(v, w) = w^(1/4) (√(1 + v²), v)` into `TauCeti.futureCone ℝ`. -/
noncomputable def vwPhi (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 ^ (1 / 4 : ℝ) * uVel p.1, p.2 ^ (1 / 4 : ℝ) * p.1)
theorem vwPhi_def (p : ℝ × ℝ) :
    vwPhi p = (p.2 ^ (1 / 4 : ℝ) * uVel p.1, p.2 ^ (1 / 4 : ℝ) * p.1) := by rfl
theorem vwPhi_eq_stateFromUV {v w : ℝ} (hw : 0 < w) :
    vwPhi (v, w) = stateFromUV (w ^ (-(1 / 4 : ℝ))) v := by
  rw [vwPhi_def, stateFromUV_def, Real.rpow_neg hw.le, inv_inv, uVel_def]
theorem vwPhi_mem_futureCone {v w : ℝ} (hw : 0 < w) : vwPhi (v, w) ∈ TauCeti.futureCone ℝ := by
  rw [vwPhi_eq_stateFromUV hw]; exact stateFromUV_mem_futureCone (Real.rpow_pos_of_pos hw _) v
theorem theta2_vwPhi {v w : ℝ} (hw : 0 < w) : theta2 (vwPhi (v, w)) = w ^ (-(1 / 4 : ℝ)) := by
  rw [vwPhi_eq_stateFromUV hw, theta2_stateFromUV (Real.rpow_pos_of_pos hw _) v]
theorem velUV_vwPhi {v w : ℝ} (hw : 0 < w) : velUV (vwPhi (v, w)) = (uVel v, v) := by
  rw [vwPhi_eq_stateFromUV hw, velUV_stateFromUV (Real.rpow_pos_of_pos hw _) v, uVel_def]
theorem vwPhi_vMinus {qt : ℝ} : vwPhi (vMinus qt, wEq (vMinus qt)) = psiMinus qt := by
  rw [vwPhi_eq_stateFromUV (wEq_pos _), psiMinus_def, h1Curve_def]
  congr 1; rw [theta1_def, inv_one, one_mul, wEq_def]; ring_nf
theorem vwPhi_vPlus {qt : ℝ} : vwPhi (vPlus qt, wEq (vPlus qt)) = psiPlus qt := by
  rw [vwPhi_eq_stateFromUV (wEq_pos _), psiPlus_def, h1Curve_def]
  congr 1; rw [theta1_def, inv_one, one_mul, wEq_def]; ring_nf

theorem contDiffOn_vwPhi : ContDiffOn ℝ 1 vwPhi {p : ℝ × ℝ | 0 < p.2} := by
  rw [show vwPhi = fun p : ℝ × ℝ ↦ (p.2 ^ (1 / 4 : ℝ) * uVel p.1, p.2 ^ (1 / 4 : ℝ) * p.1)
    from funext vwPhi_def]
  have hrpow : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.2 ^ (1 / 4 : ℝ)) {p : ℝ × ℝ | 0 < p.2} :=
    ContDiffOn.rpow_const_of_ne contDiff_snd.contDiffOn fun _ hp ↦ ne_of_gt hp
  exact (hrpow.mul (contDiff_uVel.comp contDiff_fst).contDiffOn).prodMk
    (hrpow.mul contDiff_fst.contDiffOn)

private lemma hasFDerivAt_vwPhi {v w : ℝ} (hw : 0 < w) :
    HasFDerivAt vwPhi
      (((w ^ (1 / 4 : ℝ) * (v / uVel v)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / 4 : ℝ) * w ^ (-(3 / 4 : ℝ)) * uVel v) •
          ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((w ^ (1 / 4 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / 4 : ℝ) * w ^ (-(3 / 4 : ℝ)) * v) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (v, w) := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (v, w))
  have hu := (hasDerivAt_uVel v).comp_hasFDerivAt (v, w) hfst
  have hr1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) ((1 / 4 : ℝ) * w ^ (-(3 / 4 : ℝ))) w :=
    (Real.hasDerivAt_rpow_const (Or.inl hw.ne')).congr_deriv (by norm_num)
  have hr := hr1.comp_hasFDerivAt (v, w) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (v, w)))
  rw [show vwPhi = fun p : ℝ × ℝ ↦ (p.2 ^ (1 / 4 : ℝ) * uVel p.1, p.2 ^ (1 / 4 : ℝ) * p.1)
    from funext vwPhi_def]
  refine ((hr.mul hu).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)).prodMk
    ((hr.mul hfst).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)) <;>
    · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]; ring

/-- First component `X₁(q₀, v, w)` of the desingularized `(v, w)` ODE at `(3/4, 1, 1/100)`. -/
noncomputable def literalX1 (q0 v w : ℝ) : ℝ :=
  uVel v * (uVel v * (1 - 2 * v ^ 2) / 300 +
    w * (q0 * v * ((1202 / 100 : ℝ) * v ^ 2 + 302 / 100) -
      uVel v * ((1202 / 100 : ℝ) * v ^ 2 + 1 / 100)))
theorem literalX1_def (q0 v w : ℝ) :
    literalX1 q0 v w = uVel v * (uVel v * (1 - 2 * v ^ 2) / 300 +
      w * (q0 * v * ((1202 / 100 : ℝ) * v ^ 2 + 302 / 100) -
        uVel v * ((1202 / 100 : ℝ) * v ^ 2 + 1 / 100))) := by rfl

/-- Second component `X₂(q₀, v, w)` of the desingularized `(v, w)` ODE at `(3/4, 1, 1/100)`. -/
noncomputable def literalX2 (q0 v w : ℝ) : ℝ :=
  4 * w * (v * (301 / 100 + (298 / 100 : ℝ) * v ^ 2) / 3 +
    w * ((302 / 100 : ℝ) * q0 * uVel v * v ^ 2 -
      v * ((302 / 100 : ℝ) * v ^ 2 + 301 / 100)))
theorem literalX2_def (q0 v w : ℝ) :
    literalX2 q0 v w = 4 * w * (v * (301 / 100 + (298 / 100 : ℝ) * v ^ 2) / 3 +
      w * ((302 / 100 : ℝ) * q0 * uVel v * v ^ 2 -
        v * ((302 / 100 : ℝ) * v ^ 2 + 301 / 100))) := by rfl

/-- Desingularized planar `C¹` vector field `X(q₀, (v, w))`. -/
noncomputable def literalX (q0 : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (literalX1 q0 p.1 p.2, literalX2 q0 p.1 p.2)
theorem literalX_def (q0 : ℝ) (p : ℝ × ℝ) :
    literalX q0 p = (literalX1 q0 p.1 p.2, literalX2 q0 p.1 p.2) := by rfl

theorem contDiff_literalX (q0 : ℝ) : ContDiff ℝ 1 (literalX q0) := by
  have hu : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ uVel p.1) := contDiff_uVel.comp contDiff_fst
  have hx1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ literalX1 q0 p.1 p.2) := by
    simp only [literalX1_def]; fun_prop
  have hx2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ literalX2 q0 p.1 p.2) := by
    simp only [literalX2_def]; fun_prop
  exact hx1.prodMk hx2
theorem continuous_literalX (q0 : ℝ) : Continuous (literalX q0) := (contDiff_literalX q0).continuous
theorem locallyLipschitzOn_literalX (q0 : ℝ) : LocallyLipschitzOn univ (literalX q0) := fun z _ ↦ by
  obtain ⟨K, U, hU, hK⟩ := (contDiff_literalX q0).contDiffAt.exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Negative determinant polynomial `D(v) = -det B2(3/4, 1, 1/100)(Φ(v, w))`. -/
noncomputable def literalDetPoly (v : ℝ) : ℝ :=
  (301 / 100 : ℝ) ^ 2 * v ^ 2 * (1 + v ^ 2) -
    (1 / 100 : ℝ) * v ^ 2 * (9 * v ^ 2 + (1 + v ^ 2) / 100)
theorem literalDetPoly_def (v : ℝ) :
    literalDetPoly v = (301 / 100 : ℝ) ^ 2 * v ^ 2 * (1 + v ^ 2) -
      (1 / 100 : ℝ) * v ^ 2 * (9 * v ^ 2 + (1 + v ^ 2) / 100) := by rfl
theorem literalDetPoly_eq (v : ℝ) : literalDetPoly v = v ^ 2 * (897 * v ^ 2 + 906) / 100 := by
  rw [literalDetPoly_def]; ring
theorem literalDetPoly_pos {v : ℝ} (hv : v ≠ 0) : 0 < literalDetPoly v := by
  rw [literalDetPoly_eq]; have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv; positivity
theorem literalDetPoly_ge_one {v : ℝ} (hv : (34 / 100 : ℝ) ≤ v) : 1 ≤ literalDetPoly v := by
  rw [literalDetPoly_eq]
  have : (34 / 100 : ℝ) ^ 2 ≤ v ^ 2 := by nlinarith
  nlinarith

theorem neg_det_B2_vwPhi (v : ℝ) {w : ℝ} (hw : 0 < w) :
    -(B2 (3 / 4) 1 (1 / 100) (vwPhi (v, w))).det = literalDetPoly v := by
  rw [B2_det_eq_poly (3 / 4) 1 (1 / 100) (vwPhi_mem_futureCone hw), velUV_vwPhi hw,
    detB4Coeff_def, detB2Coeff_def, detB0Coeff_def, etaTilde_def, literalDetPoly_eq]
  dsimp only; ring

private lemma B2_mul_vwTangent_eq (q0 v w : ℝ) (hw : 0 < w) :
    let X1 := literalX1 q0 v w; let X2 := literalX2 q0 v w
    let d0 := w * (v / uVel v) * X1 + (1 / 4 : ℝ) * uVel v * X2
    let d1 := w * X1 + (1 / 4 : ℝ) * v * X2
    B2 (3 / 4) 1 (1 / 100) (vwPhi (v, w)) *ᵥ ![d0, d1] =
      (w * literalDetPoly v) •
        ![(3 * q0 * w - 4 * uVel v * v) / 3, (4 * v ^ 2 + 1 - 3 * w) / 3] := by
  intro X1 X2 d0 d1
  have huv := velUV_vwPhi (v := v) hw; have hu2 := uVel_sq v
  have hu3 : uVel v ^ 3 = uVel v * (1 + v ^ 2) := by rw [pow_succ, hu2]; ring
  have hu4 : uVel v ^ 4 = (1 + v ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu2]
  have hu5 : uVel v ^ 5 = uVel v * (1 + v ^ 2) ^ 2 := by rw [pow_succ, hu4]; ring
  have hu6 : uVel v ^ 6 = (1 + v ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hu2]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, B2_00, B2_01, B2_10, B2_11,
      huv, etaTilde_def, Pi.smul_apply, smul_eq_mul, literalDetPoly_eq] <;>
    dsimp only [d0, d1, X1, X2] <;> rw [literalX1_def, literalX2_def] <;>
    field_simp [(uVel_pos v).ne'] <;> ring_nf <;> simp only [hu2, hu3, hu4, hu5, hu6] <;> ring

/-- **Time-reparametrization ODE lift**: any global integral curve `γ` of
`literalX ((Real.sqrt qt)⁻¹)` with `γ.1 ≥ 34 / 100`, `γ.2 ≥ 45 / 100`,
`γ(-∞) = (vMinus qt, wEq (vMinus qt))`, and `γ(+∞) = (vPlus qt, wEq (vPlus qt))` lifts to a
`C¹` 1+1D dissipation profile between `psiMinus qt` and `psiPlus qt` at `(3/4, 1, 1/100)`. -/
theorem isDissipationProfile2_of_literalX_integralCurve {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    {γ : ℝ → ℝ × ℝ}
    (hγ_ode : ∀ τ : ℝ, HasDerivAt γ (literalX ((Real.sqrt qt)⁻¹) (γ τ)) τ)
    (hγ_v : ∀ τ : ℝ, (34 / 100 : ℝ) ≤ (γ τ).1) (hγ_w : ∀ τ : ℝ, (45 / 100 : ℝ) ≤ (γ τ).2)
    (hγ_bot : Tendsto γ atBot (𝓝 (vMinus qt, wEq (vMinus qt))))
    (hγ_top : Tendsto γ atTop (𝓝 (vPlus qt, wEq (vPlus qt)))) :
    ∃ ψhat : ℝ → ℝ × ℝ, IsDissipationProfile2 (3 / 4) 1 (1 / 100)
      (psiMinus qt) (psiPlus qt) ψhat := by
  let q0 : ℝ := (Real.sqrt qt)⁻¹
  have hγ_cd : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.mpr
    ⟨fun τ ↦ (hγ_ode τ).differentiableAt, by
      rw [show deriv γ = fun τ ↦ literalX q0 (γ τ) from funext fun τ ↦ (hγ_ode τ).deriv]
      exact (continuous_literalX q0).comp
        (continuous_iff_continuousAt.mpr fun τ ↦ (hγ_ode τ).continuousAt)⟩
  let rate : ℝ → ℝ := fun τ ↦ (γ τ).2 ^ (5 / 4 : ℝ) * literalDetPoly (γ τ).1
  have hγ_cont : Continuous γ := hγ_cd.continuous
  have hrate_cont : Continuous rate := by
    have h1 : Continuous fun τ ↦ (γ τ).2 ^ (5 / 4 : ℝ) :=
      (continuous_snd.comp hγ_cont).rpow_const fun τ ↦ Or.inl (by have := hγ_w τ; dsimp; linarith)
    have h2 : Continuous fun τ ↦ literalDetPoly (γ τ).1 := by
      simp only [literalDetPoly_eq]; fun_prop
    exact h1.mul h2
  let cRate : ℝ := (45 / 100 : ℝ) ^ (5 / 4 : ℝ)
  have hcRate_pos : 0 < cRate := Real.rpow_pos_of_pos (by norm_num) _
  have hrate_ge : ∀ τ : ℝ, cRate ≤ rate τ := fun τ ↦ by
    simpa [cRate, rate] using mul_le_mul (Real.rpow_le_rpow (by norm_num) (hγ_w τ) (by norm_num))
      (literalDetPoly_ge_one (hγ_v τ)) zero_le_one (Real.rpow_nonneg (by linarith [hγ_w τ]) _)
  have hrate_pos : ∀ τ : ℝ, 0 < rate τ := fun τ ↦ hcRate_pos.trans_le (hrate_ge τ)
  let sFun : ℝ → ℝ := fun τ ↦ ∫ t in (0 : ℝ)..τ, rate t
  have hsFun_deriv : ∀ τ : ℝ, HasDerivAt sFun (rate τ) τ := fun τ ↦
    integral_hasDerivAt_right (hrate_cont.intervalIntegrable 0 τ)
      (hrate_cont.stronglyMeasurableAtFilter _ _) hrate_cont.continuousAt
  have h_int {a b : ℝ} (hab : a ≤ b) : (b - a) * cRate ≤ ∫ t in a..b, rate t := by
    have hconst : (b - a) * cRate = ∫ _ in a..b, cRate := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hrate_cont.intervalIntegrable a b) fun t _ ↦ hrate_ge t
  have hsFun_bot : Tendsto sFun atBot atBot := Filter.tendsto_atBot.mpr fun B ↦
    Filter.eventually_atBot.mpr ⟨min (B / cRate) 0, fun τ hτ ↦ by
      have h1 := h_int (hτ.trans (min_le_right _ _))
      have h2 := mul_le_mul_of_nonneg_left (hτ.trans (min_le_left _ _)) hcRate_pos.le
      rw [mul_div_cancel₀ _ hcRate_pos.ne'] at h2
      have hsym : sFun τ = -∫ t in τ..0, rate t := by
        dsimp [sFun]; exact intervalIntegral.integral_symm τ 0
      linarith⟩
  have hsFun_top : Tendsto sFun atTop atTop := Filter.tendsto_atTop.mpr fun B ↦
    Filter.eventually_atTop.mpr ⟨max (B / cRate) 0, fun τ hτ ↦ by
      have h1 : (τ - 0) * cRate ≤ sFun τ := h_int ((le_max_right _ _).trans hτ)
      have h2 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hτ) hcRate_pos.le
      rw [mul_div_cancel₀ _ hcRate_pos.ne'] at h2; linarith⟩
  have hsFun_surj : Function.Surjective sFun := fun y ↦ by
    obtain ⟨a₀, ha₀⟩ := (tendsto_atBot.mp hsFun_bot y).exists_forall_of_atBot
    obtain ⟨b₀, hb₀⟩ := (tendsto_atTop.mp hsFun_top y).exists_forall_of_atTop
    have hcont : ContinuousOn sFun (Icc (min a₀ b₀) (max a₀ b₀)) :=
      (continuous_iff_continuousAt.mpr fun τ ↦ (hsFun_deriv τ).continuousAt).continuousOn
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc ((min_le_left a₀ b₀).trans (le_max_left a₀ b₀))
      hcont ⟨ha₀ _ (min_le_left _ _), hb₀ _ (le_max_right _ _)⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := (strictMono_of_deriv_pos fun τ ↦ by
    rw [(hsFun_deriv τ).deriv]; exact hrate_pos τ).orderIsoOfSurjective sFun hsFun_surj
  let τFun : ℝ → ℝ := e.symm
  have hτ_deriv : ∀ s : ℝ, HasDerivAt τFun (rate (τFun s))⁻¹ s := fun s ↦
    (hsFun_deriv (τFun s)).of_local_left_inverse e.symm.continuous.continuousAt
      (hrate_pos (τFun s)).ne' (Eventually.of_forall e.apply_symm_apply)
  have hτ_cd : ContDiff ℝ 1 τFun := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hτ_deriv s).differentiableAt, by
      rw [show deriv τFun = fun s ↦ (rate (τFun s))⁻¹ from funext fun s ↦ (hτ_deriv s).deriv]
      exact (hrate_cont.comp e.symm.continuous).inv₀ fun s ↦ (hrate_pos (τFun s)).ne'⟩
  let ψhat : ℝ → ℝ × ℝ := fun s ↦ vwPhi (γ (τFun s))
  have hcont_vw (p : ℝ × ℝ) (hp : 0 < p.2) : ContinuousAt vwPhi p :=
    contDiffOn_vwPhi.continuousOn.continuousAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds hp)
  refine ⟨ψhat, ?_⟩; rw [isDissipationProfile2_def]
  refine ⟨contDiffOn_vwPhi.comp_contDiff (hγ_cd.comp hτ_cd)
      fun s ↦ by dsimp; linarith [hγ_w (τFun s)],
    fun s ↦ vwPhi_mem_futureCone (by linarith [hγ_w (τFun s)]), fun s ↦ ?_,
    (vwPhi_vMinus ▸ (hcont_vw _ (wEq_pos _)).tendsto.comp (hγ_bot.comp (Filter.tendsto_atBot.mpr
      fun T ↦ Filter.eventually_atBot.mpr
        ⟨sFun T, fun _ hs ↦ (e.symm.monotone hs).trans_eq (e.symm_apply_apply T)⟩))),
    (vwPhi_vPlus ▸ (hcont_vw _ (wEq_pos _)).tendsto.comp (hγ_top.comp (Filter.tendsto_atTop.mpr
      fun T ↦ Filter.eventually_atTop.mpr
        ⟨sFun T, fun _ hs ↦ (e.symm_apply_apply T).symm.trans_le (e.symm.monotone hs)⟩)))⟩
  let τ : ℝ := τFun s; let v : ℝ := (γ τ).1; let w : ℝ := (γ τ).2
  have hw : 0 < w := by dsimp [w]; linarith [hγ_w τ]
  have hD : literalDetPoly v ≠ 0 := (literalDetPoly_pos (by dsimp [v]; linarith [hγ_v τ])).ne'
  have hγ_s : HasDerivAt (fun t ↦ γ (τFun t)) ((rate τ)⁻¹ • literalX q0 (v, w)) s := by
    simpa [τ, v, w, Prod.eta, Function.comp_def] using (hγ_ode (τFun s)).scomp s (hτ_deriv s)
  have hcomp_ψ := (hasFDerivAt_vwPhi hw).comp_hasDerivAt s hγ_s
  have hw_14 : w ^ (1 / 4 : ℝ) = w * w ^ (-(3 / 4 : ℝ)) := by
    conv_rhs => lhs; rw [← Real.rpow_one w]
    rw [← Real.rpow_add hw]; norm_num
  have hcoeff : (rate τ)⁻¹ * w ^ (-(3 / 4 : ℝ)) = (w ^ 2 * literalDetPoly v)⁻¹ := by
    rw [show rate τ = w ^ (5 / 4 : ℝ) * literalDetPoly v from rfl, mul_inv, mul_right_comm,
      ← Real.rpow_neg hw.le, ← Real.rpow_add hw,
      show (-(5 / 4 : ℝ)) + (-(3 / 4 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hw.le, Real.rpow_natCast, mul_inv]
  let d0 : ℝ := w * (v / uVel v) * literalX1 q0 v w + (1 / 4 : ℝ) * uVel v * literalX2 q0 v w
  let d1 : ℝ := w * literalX1 q0 v w + (1 / 4 : ℝ) * v * literalX2 q0 v w
  have hd1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ψhat s)).comp_hasDerivAt s
    hcomp_ψ).deriv
  have hd2 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ψhat s)).comp_hasDerivAt s
    hcomp_ψ).deriv
  have hvec : ![deriv (fun t ↦ (ψhat t).1) s, deriv (fun t ↦ (ψhat t).2) s] =
      (w ^ 2 * literalDetPoly v)⁻¹ • ![d0, d1] := by
    ext i; fin_cases i
    · change deriv (Prod.fst ∘ ψhat) s = _; rw [hd1]
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.prod_apply, add_apply, smul_apply, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, literalX_def]; rw [hw_14, ← hcoeff]; dsimp [d0]; ring
    · change deriv (Prod.snd ∘ ψhat) s = _; rw [hd2]
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.prod_apply, add_apply, smul_apply, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, literalX_def]; rw [hw_14, ← hcoeff]; dsimp [d1]; ring
  have hLHS : B2 (3 / 4) 1 (1 / 100) (ψhat s) *ᵥ
      ![deriv (fun t ↦ (ψhat t).1) s, deriv (fun t ↦ (ψhat t).2) s] =
      w⁻¹ • ![(3 * q0 * w - 4 * uVel v * v) / 3, (4 * v ^ 2 + 1 - 3 * w) / 3] := by
    rw [show ψhat s = vwPhi (v, w) from by simp [ψhat, τ, v, w], hvec, Matrix.mulVec_smul,
      B2_mul_vwTangent_eq q0 v w hw, smul_smul]; congr 1; field_simp [hw.ne', hD]
  have hth4 : (w ^ (-(1 / 4 : ℝ))) ^ 4 = w⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num [Real.rpow_neg_one]
  have hfl_s : stressFlux2 (ψhat s) =
      ((4 / 3 : ℝ) * w⁻¹ * uVel v * v, ((4 / 3 : ℝ) * v ^ 2 + 1 / 3) * w⁻¹) := by
    rw [show ψhat s = stateFromUV (w ^ (-(1 / 4 : ℝ))) v
        from by simp [ψhat, τ, v, w, vwPhi_eq_stateFromUV hw],
      stressFlux2_stateFromUV (Real.rpow_pos_of_pos hw _) v, hth4, uVel_def]
  rw [hLHS, stressFlux2_psiMinus hqt]
  ext i; fin_cases i <;> simp [F2_fst, F2_snd, hfl_s] <;> field_simp [hw.ne']; ring

end DesingularizedODE

/-! ### 2. `(S, Δw)` Factorizations, Equilibria, and Lower Barrier -/

section FactorizationsAndLowerBarrier

/-- Vertical displacement `Δw = w - w₀(v)` above the equilibrium curve `wEq`. -/
noncomputable def deltaW (v w : ℝ) : ℝ := w - wEq v
theorem deltaW_def (v w : ℝ) : deltaW v w = w - wEq v := by rfl

/-- Rankine–Hugoniot residual `S(q₀, v) = 4 u(v) v - q₀ (4 v² + 1)`. -/
noncomputable def shockS (q0 v : ℝ) : ℝ := 4 * uVel v * v - q0 * (4 * v ^ 2 + 1)
theorem shockS_def (q0 v : ℝ) : shockS q0 v = 4 * uVel v * v - q0 * (4 * v ^ 2 + 1) := by rfl

theorem literalX1_eq_factor (q0 v w : ℝ) :
    100 * (4 * v ^ 2 + 1) * literalX1 q0 v w =
      uVel v * (deltaW v w * uVel v * (2 * v ^ 2 - 1) -
        w * v * (1202 * v ^ 2 + 302) * shockS q0 v) := by
  rw [literalX1_def, deltaW_def, wEq_def, shockS_def]; ring

theorem literalX2_eq_factor (q0 v w : ℝ) :
    (4 * v ^ 2 + 1) * literalX2 q0 v w =
      -4 * w * ((302 / 100 : ℝ) * uVel v * v ^ 2 * w * shockS q0 v +
        deltaW v w * v * ((298 / 100 : ℝ) * v ^ 2 + 301 / 100)) := by
  have hu2 := uVel_sq v
  rw [literalX2_def, deltaW_def, wEq_def, shockS_def]; ring_nf; simp only [hu2]; ring

theorem literalX2_sub_lowerSlope_literalX1 (q0 v : ℝ) :
    literalX2 q0 v (wEq v) - (8 / 3 : ℝ) * v * literalX1 q0 v (wEq v) =
      uVel v * v ^ 2 * (1196 * v ^ 2 + 302) / 225 * shockS q0 v := by
  have hu2 := uVel_sq v
  rw [literalX1_def, literalX2_def, wEq_def, shockS_def]; ring_nf; simp only [hu2]; ring

private lemma rhPoly_factor_vw {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) (w : ℝ) :
    (4 * w + 1) ^ 2 - 16 * qt * w * (1 + w) =
      16 * (1 - qt) * (w - vPlus qt ^ 2) * (w - vMinus qt ^ 2) := by
  have h1 : 1 - qt ≠ 0 := sub_ne_zero.mpr hqt.2.ne'
  rw [vPlus_sq hqt, vMinus_sq hqt]
  have hid : 16 * (1 - qt) * w ^ 2 - 16 * (1 - qt) * (vPlusSq qt + vMinusSq qt) * w +
      16 * (1 - qt) * (vPlusSq qt * vMinusSq qt) = (4 * w + 1) ^ 2 - 16 * qt * w * (1 + w) := by
    rw [vPlusSq_add_vMinusSq hqt, vPlusSq_mul_vMinusSq hqt]; field_simp [h1]; ring
  rw [← hid]; ring

theorem shockS_eq_factor {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) {v : ℝ} (hv : 0 ≤ v) :
    let q0 := (Real.sqrt qt)⁻¹
    shockS q0 v = 16 * (1 - qt) / qt * (v + vPlus qt) * (vMinus qt + v) *
      (v - vPlus qt) * (vMinus qt - v) / (4 * uVel v * v + q0 * (4 * v ^ 2 + 1)) := by
  intro q0; have hqt_pos : 0 < qt := by linarith [hqt.1]
  have hq0 : 0 < q0 := inv_pos.mpr (Real.sqrt_pos.mpr hqt_pos)
  have hu := uVel_pos v; have hden : 0 < 4 * uVel v * v + q0 * (4 * v ^ 2 + 1) := by positivity
  refine (eq_div_iff hden.ne').mpr ?_
  have hq0_sq : q0 ^ 2 = qt⁻¹ := by dsimp [q0]; rw [inv_pow, Real.sq_sqrt hqt_pos.le]
  rw [shockS_def, show (4 * uVel v * v - q0 * (4 * v ^ 2 + 1)) * (4 * uVel v * v +
    q0 * (4 * v ^ 2 + 1)) = 16 * uVel v ^ 2 * v ^ 2 - q0 ^ 2 * (4 * v ^ 2 + 1) ^ 2 by ring,
    uVel_sq v, hq0_sq]
  have h1 := rhPoly_factor_vw hqt (v ^ 2)
  rw [show 16 * (1 + v ^ 2) * v ^ 2 - qt⁻¹ * (4 * v ^ 2 + 1) ^ 2 =
    -qt⁻¹ * ((4 * v ^ 2 + 1) ^ 2 - 16 * qt * v ^ 2 * (1 + v ^ 2)) by field_simp [hqt_pos.ne']; ring,
    h1]; field_simp [hqt_pos.ne']; ring

theorem shockS_pos_of_mem_Ioo {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt)) : 0 < shockS ((Real.sqrt qt)⁻¹) v := by
  have hv_pos : 0 < v := (vPlus_pos hqt).trans hv.1; have hu := uVel_pos v
  rw [shockS_eq_factor hqt hv_pos.le]
  have h1m : 0 < 1 - qt := sub_pos.mpr hqt.2; have hqt_pos : 0 < qt := by linarith [hqt.1]
  have hv1 := sub_pos.mpr hv.1; have hv2 := sub_pos.mpr hv.2
  have hvp := vPlus_pos hqt; have hvm := vMinus_pos hqt; positivity

theorem shockS_vPlus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    shockS ((Real.sqrt qt)⁻¹) (vPlus qt) = 0 := by simp [shockS_eq_factor hqt (vPlus_pos hqt).le]

theorem shockS_vMinus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    shockS ((Real.sqrt qt)⁻¹) (vMinus qt) = 0 := by simp [shockS_eq_factor hqt (vMinus_pos hqt).le]

private lemma literalX_eq_zero_of_shockS {q0 v : ℝ} (hS : shockS q0 v = 0) :
    literalX q0 (v, wEq v) = 0 := by
  have h1 := literalX1_eq_factor q0 v (wEq v); have h2 := literalX2_eq_factor q0 v (wEq v)
  rw [deltaW_def, sub_self, hS] at h1 h2
  simp only [zero_mul, mul_zero, sub_zero, add_zero] at h1 h2
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left (by positivity))
    ((mul_eq_zero.mp h2).resolve_left (by positivity))

theorem literalX_vPlus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    literalX ((Real.sqrt qt)⁻¹) (vPlus qt, wEq (vPlus qt)) = 0 :=
  literalX_eq_zero_of_shockS (shockS_vPlus hqt)

theorem literalX_vMinus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    literalX ((Real.sqrt qt)⁻¹) (vMinus qt, wEq (vMinus qt)) = 0 :=
  literalX_eq_zero_of_shockS (shockS_vMinus hqt)

theorem literalX2_sub_lowerSlope_pos {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt)) :
    0 < literalX2 ((Real.sqrt qt)⁻¹) v (wEq v) -
      (8 / 3 : ℝ) * v * literalX1 ((Real.sqrt qt)⁻¹) v (wEq v) := by
  rw [literalX2_sub_lowerSlope_literalX1]
  have hv_pos := (vPlus_pos hqt).trans hv.1; have hu := uVel_pos v
  have hS := shockS_pos_of_mem_Ioo hqt hv; positivity

end FactorizationsAndLowerBarrier

/-! ### 3. Upper Barrier, Wedge Negativity of `X₁`, and Upper Inward Bound -/

section UpperBarrierAndBounds

/-- Linear upper barrier slope `(4 / 3) (v_- + v_+)`. -/
noncomputable def upperSlope (qt : ℝ) : ℝ := (4 / 3 : ℝ) * (vMinus qt + vPlus qt)
theorem upperSlope_def (qt : ℝ) : upperSlope qt = (4 / 3 : ℝ) * (vMinus qt + vPlus qt) := by rfl
theorem upperSlope_pos {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : 0 < upperSlope qt := by
  rw [upperSlope_def]; have := vMinus_pos hqt; have := vPlus_pos hqt; positivity

/-- Upper secant `w_L(v) = w₀(v_+) + slope * (v - v_+)` joining `(v_+, w_+)` to `(v_-, w_-)`. -/
noncomputable def wUpper (qt v : ℝ) : ℝ := wEq (vPlus qt) + upperSlope qt * (v - vPlus qt)
theorem wUpper_def (qt v : ℝ) :
    wUpper qt v = wEq (vPlus qt) + upperSlope qt * (v - vPlus qt) := by rfl
theorem wUpper_sub_wEq (qt v : ℝ) :
    wUpper qt v - wEq v = (4 / 3 : ℝ) * (v - vPlus qt) * (vMinus qt - v) := by
  simp only [wUpper_def, upperSlope_def, wEq_def]; ring
theorem wUpper_at_vPlus (qt : ℝ) : wUpper qt (vPlus qt) = wEq (vPlus qt) := by
  rw [wUpper_def, sub_self, mul_zero, add_zero]
theorem wUpper_at_vMinus (qt : ℝ) : wUpper qt (vMinus qt) = wEq (vMinus qt) := by
  have h := wUpper_sub_wEq qt (vMinus qt); rw [sub_self, mul_zero] at h; linarith
theorem wEq_lt_wUpper_of_mem_Ioo {qt : ℝ} {v : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt)) :
    wEq v < wUpper qt v := by
  have := wUpper_sub_wEq qt v; nlinarith [sub_pos.mpr hv.1, sub_pos.mpr hv.2]
theorem wEq_le_wUpper_of_mem_Icc {qt : ℝ} {v : ℝ} (hv : v ∈ Icc (vPlus qt) (vMinus qt)) :
    wEq v ≤ wUpper qt v := by
  have := wUpper_sub_wEq qt v; nlinarith [sub_nonneg.mpr hv.1, sub_nonneg.mpr hv.2]
theorem hasDerivAt_wUpper (qt v : ℝ) : HasDerivAt (wUpper qt) (upperSlope qt) v :=
  ((((hasDerivAt_id' v).sub_const (vPlus qt)).const_mul (upperSlope qt)).const_add
    (wEq (vPlus qt)) |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
      (wUpper_def qt x).symm)).congr_deriv (mul_one _)
theorem vPlus_gt_3535 {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : (3535 / 10000 : ℝ) < vPlus qt := by
  have h1 := eighth_lt_vPlusSq hqt; rw [← vPlus_sq hqt] at h1; nlinarith [vPlus_pos hqt]
theorem vPlus_lt_354 {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) (h999 : (999 / 1000 : ℝ) < qt) :
    vPlus qt < (354 / 1000 : ℝ) := by
  have h1 : 0 < 2 * qt - 1 := by linarith [hqt.1]
  have h2 : 0 ≤ qt * (4 * qt - 3) := by nlinarith [hqt.1]
  have hrad : (997 / 1000 : ℝ) < Real.sqrt (qt * (4 * qt - 3)) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hsq : vPlus qt ^ 2 < (354 / 1000 : ℝ) ^ 2 := by
    rw [vPlus_sq hqt, vPlusSq_eq_inv hqt, inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
  nlinarith [vPlus_pos hqt]

theorem vPlus_mul_vMinus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    vPlus qt * vMinus qt = 1 / (4 * Real.sqrt (1 - qt)) := by
  have hvp := vPlus_pos hqt; have hvm := vMinus_pos hqt; have h1m : 0 < 1 - qt := sub_pos.mpr hqt.2
  refine (pow_left_inj₀ (mul_pos hvp hvm).le (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
  rw [mul_pow, vPlus_sq hqt, vMinus_sq hqt, vPlusSq_mul_vMinusSq hqt, div_pow, one_pow, mul_pow,
    Real.sq_sqrt h1m.le]; ring

private lemma sixteen_mul_one_sub_mul_vProd {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    16 * (1 - qt) * vPlus qt ^ 2 * vMinus qt ^ 2 = 1 := by
  have h1m : 0 < 1 - qt := sub_pos.mpr hqt.2
  rw [vPlus_sq hqt, vMinus_sq hqt, mul_assoc (16 * (1 - qt)), vPlusSq_mul_vMinusSq hqt]
  field_simp [h1m.ne']

private lemma inv_vPlus_add_inv_vMinus_sq {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    (1 / vPlus qt + 1 / vMinus qt) ^ 2 = 8 * (2 * qt - 1 + Real.sqrt (1 - qt)) := by
  have hvp := vPlus_pos hqt; have hvm := vMinus_pos hqt; have h1m : 0 < 1 - qt := sub_pos.mpr hqt.2
  have hinv : (vPlus qt * vMinus qt)⁻¹ = 4 * Real.sqrt (1 - qt) := by
    rw [vPlus_mul_vMinus hqt, one_div, inv_inv]
  rw [show (1 / vPlus qt + 1 / vMinus qt) ^ 2 = (vPlus qt ^ 2 + vMinus qt ^ 2) /
      (vPlus qt ^ 2 * vMinus qt ^ 2) + 2 * (vPlus qt * vMinus qt)⁻¹ by
      field_simp [hvp.ne', hvm.ne']; ring,
    vPlus_sq hqt, vMinus_sq hqt, vPlusSq_add_vMinusSq hqt, vPlusSq_mul_vMinusSq hqt, hinv]
  field_simp [h1m.ne']; ring

private lemma F1_le_ten {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    (1 / vPlus qt + 1 / vMinus qt) ^ 2 / Real.sqrt qt ≤ 10 := by
  have hqt_pos : 0 < qt := by linarith [hqt.1]
  have hrt := Real.sqrt_pos.mpr hqt_pos
  have hr : Real.sqrt (1 - qt) ^ 2 = 1 - qt := Real.sq_sqrt (sub_pos.mpr hqt.2).le
  rcases le_or_gt qt (81 / 100 : ℝ) with hle | hgt
  · have : Real.sqrt qt ≤ 9 / 10 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    have : (8 * Real.sqrt (1 - qt)) ^ 2 ≤ (8 - 5 * qt) ^ 2 := by rw [mul_pow, hr]; nlinarith [hqt.1]
    have h11 : (1 / vPlus qt + 1 / vMinus qt) ^ 2 ≤ 11 * qt := by
      rw [inv_vPlus_add_inv_vMinus_sq hqt]; nlinarith [Real.sqrt_nonneg (1 - qt)]
    have h2 : 11 * qt / Real.sqrt qt = 11 * Real.sqrt qt := by
      have := Real.sq_sqrt hqt_pos.le; field_simp [hrt.ne']; linarith
    exact (div_le_div_of_nonneg_right h11 hrt.le).trans_eq h2 |>.trans (by linarith)
  · have h9 : (1 / vPlus qt + 1 / vMinus qt) ^ 2 ≤ 9 := by
      rw [inv_vPlus_add_inv_vMinus_sq hqt]; nlinarith [sq_nonneg (Real.sqrt (1 - qt) - 1 / 4)]
    have hrt_ge : 9 / 10 ≤ Real.sqrt qt := (Real.le_sqrt (by norm_num) hqt_pos.le).mpr (by linarith)
    exact (div_le_div_of_nonneg_right h9 hrt.le).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrt_ge).trans_eq (by norm_num))

private lemma F1_le_of_lt {qt rB qB B : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) (hrB : 0 ≤ rB)
    (hqB : 0 < qB) (hr1m : 1 - qt ≤ rB ^ 2) (hq_ge : qB ^ 2 ≤ qt) (hB : 8 * (1 + rB) / qB ≤ B) :
    (1 / vPlus qt + 1 / vMinus qt) ^ 2 / Real.sqrt qt ≤ B := by
  have hqt_pos : 0 < qt := by linarith [hqt.1]
  have : Real.sqrt (1 - qt) ≤ rB := (Real.sqrt_le_iff).mpr ⟨hrB, hr1m⟩
  have hnum : (1 / vPlus qt + 1 / vMinus qt) ^ 2 ≤ 8 * (1 + rB) := by
    rw [inv_vPlus_add_inv_vMinus_sq hqt]; linarith [hqt.2]
  have hrt_q : qB ≤ Real.sqrt qt := (Real.le_sqrt hqB.le hqt_pos.le).mpr hq_ge
  exact (div_le_div_of_nonneg_right hnum (Real.sqrt_pos.mpr hqt_pos).le).trans
    ((div_le_div_of_nonneg_left (by positivity) hqB hrt_q).trans hB)

private lemma F2_le {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    (1 / vPlus qt + 1 / vMinus qt) * (4 - 1 / (vPlus qt * vMinus qt)) / Real.sqrt qt ≤ 23 / 2 := by
  have hqt_pos : 0 < qt := by linarith [hqt.1]
  set r := Real.sqrt (1 - qt); have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hqt.2)
  have hr_lt : r < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hqt.1])
  have hr_sq : r ^ 2 = 1 - qt := Real.sq_sqrt (sub_pos.mpr hqt.2).le
  have hfac : 4 - 1 / (vPlus qt * vMinus qt) = 4 * (1 - r) := by
    rw [vPlus_mul_vMinus hqt, one_div_one_div]; ring
  have hnn : 0 ≤ (1 / vPlus qt + 1 / vMinus qt) * (4 - 1 / (vPlus qt * vMinus qt)) /
      Real.sqrt qt := by
    rw [hfac]; have := vPlus_pos hqt; have := vMinus_pos hqt
    have := Real.sqrt_pos.mpr hqt_pos; have : 0 < 1 - r := by linarith
    positivity
  refine (pow_le_pow_iff_left₀ hnn (by norm_num) (by norm_num : 2 ≠ 0)).mp ?_
  rw [div_pow, mul_pow, inv_vPlus_add_inv_vMinus_sq hqt, hfac, Real.sq_sqrt hqt_pos.le,
    div_le_iff₀ hqt_pos, show Real.sqrt (1 - qt) = r from rfl,
    show qt = 1 - r ^ 2 by linarith [hr_sq]]
  have hpoly : 128 * (1 + 2 * r) * (1 - r) ^ 2 ≤ 128 * (1 + r) := by
    have : (1 + r) - (1 + 2 * r) * (1 - r) ^ 2 = r * (1 + r * (3 - 2 * r)) := by ring
    nlinarith [show 0 ≤ r * (1 + r * (3 - 2 * r)) by nlinarith]
  have h1 := mul_le_mul_of_nonneg_left hpoly (by linarith : 0 ≤ 1 - r)
  have hfac_lhs : 8 * (2 * (1 - r ^ 2) - 1 + r) * (4 * (1 - r)) ^ 2 =
      (1 - r) * (128 * (1 + 2 * r) * (1 - r) ^ 2) := by ring
  nlinarith

theorem literalX1_neg_on_wUpper {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt)) :
    literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v) < 0 := by
  let q0 : ℝ := (Real.sqrt qt)⁻¹; let wL : ℝ := wUpper qt v
  have hqt_pos : 0 < qt := by linarith [hqt.1]
  have hvp := vPlus_pos hqt; have hvm := vMinus_pos hqt
  have hv_pos := hvp.trans hv.1; have hu_pos := uVel_pos v
  have hwL_gt : wEq v < wL := wEq_lt_wUpper_of_mem_Ioo hv
  have hwL_pos : 0 < wL := (wEq_pos v).trans hwL_gt
  have hS_pos := shockS_pos_of_mem_Ioo hqt hv
  refine neg_of_mul_neg_of_pos_left (by positivity : 0 < 100 * (4 * v ^ 2 + 1)) ?_
  rw [literalX1_eq_factor]; refine mul_neg_of_pos_of_neg hu_pos ?_
  by_cases hv2 : 2 * v ^ 2 - 1 ≤ 0
  · rw [deltaW_def]; change (wL - wEq v) * uVel v * (2 * v ^ 2 - 1) -
      wL * v * (1202 * v ^ 2 + 302) * shockS q0 v < 0
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_pos.mpr hwL_gt).le hu_pos.le) hv2
    have : 0 < wL * v * (1202 * v ^ 2 + 302) * shockS q0 v := by positivity
    linarith
  · push Not at hv2
    have hdwL : deltaW v wL = (4 / 3 : ℝ) * (v - vPlus qt) * (vMinus qt - v) := by
      rw [deltaW_def]; exact wUpper_sub_wEq qt v
    have hq0_pos : 0 < q0 := inv_pos.mpr (Real.sqrt_pos.mpr hqt_pos)
    have hDenS_lt : 4 * uVel v * v + q0 * (4 * v ^ 2 + 1) < 8 * uVel v * v := by
      rw [shockS_def] at hS_pos; linarith
    have hDenS_pos : 0 < 4 * uVel v * v + q0 * (4 * v ^ 2 + 1) := by positivity
    have h1m : 0 < 1 - qt := sub_pos.mpr hqt.2; have h16 := sixteen_mul_one_sub_mul_vProd hqt
    have hv1 := sub_pos.mpr hv.1; have hv2' := sub_pos.mpr hv.2
    have hprod_pos : 0 < (v - vPlus qt) * (vMinus qt - v) := mul_pos hv1 hv2'
    have hden_pos : 0 < 8 * qt * vPlus qt ^ 2 * vMinus qt ^ 2 := by positivity
    have hden_le : 8 * qt * vPlus qt ^ 2 * vMinus qt ^ 2 < 4 * vMinus qt ^ 2 := by
      have : vPlus qt ^ 2 < 1 / 2 := by rw [vPlus_sq hqt]; exact vPlusSq_lt_half hqt
      exact mul_lt_mul_of_pos_right (by nlinarith [hqt.2, sq_pos_of_pos hvp]) (sq_pos_of_pos hvm)
    have hkey : 32 * v * vMinus qt ≤ 1202 * wL := by
      by_cases hratio : vMinus qt ≤ 10 * v
      · have hwL_v2 : (4 / 3 : ℝ) * v ^ 2 < wL := by rw [wEq_def] at hwL_gt; linarith
        nlinarith only [hwL_v2, hratio, hv_pos, hv2]
      · push Not at hratio
        have hvm2_gt : 50 < vMinus qt ^ 2 := by nlinarith only [hratio, hv_pos, hvm, hv2]
        have hv7 : 7 / 10 < v := by nlinarith only [hv2, hv_pos]
        have h1m_lt : 1 - qt < 1 / 100 := by
          have hvp2_ge : 1 / 8 < vPlus qt ^ 2 := by rw [vPlus_sq hqt]; exact eighth_lt_vPlusSq hqt
          nlinarith only [h16, h1m, mul_lt_mul'' hvp2_ge hvm2_gt (by norm_num) (by norm_num)]
        have hvp_lt_half : vPlus qt < 1 / 2 := by
          have : 0 < 2 * qt - 1 := by linarith only [hqt.1]
          have : 0 ≤ qt * (4 * qt - 3) := by nlinarith only [hqt.1]
          have hrad : (9 / 10 : ℝ) < Real.sqrt (qt * (4 * qt - 3)) :=
            (Real.lt_sqrt (by norm_num)).mpr (by nlinarith only [h1m_lt])
          have : vPlus qt ^ 2 < 1 / 4 := by
            rw [vPlus_sq hqt, vPlusSq_eq_inv hqt, inv_lt_iff_one_lt_mul₀ (by positivity)]
            linarith only [h1m_lt, hrad]
          nlinarith only [this, hvp]
        have h3 := mul_lt_mul (by linarith : (2 / 7 : ℝ) * v < v - vPlus qt)
          (by linarith : (9 / 10 : ℝ) * vMinus qt ≤ vMinus qt - v) (by positivity) hv1.le
        nlinarith only [wUpper_sub_wEq qt v, h3, wEq_pos v, hv_pos, hvm]
    have hvv_prod : v * vMinus qt < (v + vPlus qt) * (vMinus qt + v) := by nlinarith
    have h8 : 8 * v ^ 4 * (8 * qt * vPlus qt ^ 2 * vMinus qt ^ 2) <
        wL * (1202 * v ^ 2 + 302) * (v + vPlus qt) * (vMinus qt + v) := by
      have h_a : 8 * v ^ 4 * (8 * qt * vPlus qt ^ 2 * vMinus qt ^ 2) <
          (1202 * wL) * (v ^ 2 * v * vMinus qt) :=
        ((mul_lt_mul_of_pos_left hden_le (by positivity)).trans_eq (by ring)).trans_le
          (mul_le_mul_of_nonneg_right hkey (by positivity))
      have h_c := mul_le_mul (by nlinarith [hwL_pos] : wL * (1202 * v ^ 2) ≤
        wL * (1202 * v ^ 2 + 302)) hvv_prod.le (by positivity) (by positivity)
      linarith only [h_a, h_c]
    have hLHS_ub : (4 / 3 : ℝ) * uVel v ^ 2 * (2 * v ^ 2 - 1) < 8 * v ^ 4 := by
      rw [uVel_sq v]; nlinarith only [hv2, sq_nonneg v]
    have hS_lb : (v - vPlus qt) * (vMinus qt - v) * (v + vPlus qt) * (vMinus qt + v) /
        (8 * qt * vPlus qt ^ 2 * vMinus qt ^ 2 * uVel v * v) < shockS q0 v := by
      have hid : (16 * (1 - qt) / qt * (v + vPlus qt) * (vMinus qt + v) * (v - vPlus qt) *
            (vMinus qt - v)) / (8 * uVel v * v) =
          (v - vPlus qt) * (vMinus qt - v) * (v + vPlus qt) * (vMinus qt + v) /
            (8 * qt * vPlus qt ^ 2 * vMinus qt ^ 2 * uVel v * v) := by
        calc _ = (v - vPlus qt) * (vMinus qt - v) * (v + vPlus qt) * (vMinus qt + v) *
              (16 * (1 - qt) * vPlus qt ^ 2 * vMinus qt ^ 2) /
              (8 * qt * vPlus qt ^ 2 * vMinus qt ^ 2 * uVel v * v) := by
              field_simp [hqt_pos.ne', hu_pos.ne', hv_pos.ne', hvp.ne', hvm.ne']
          _ = _ := by rw [h16, mul_one]
      rw [shockS_eq_factor hqt hv_pos.le, ← hid]
      exact div_lt_div_of_pos_left (by positivity) hDenS_pos hDenS_lt
    have h2 : (4 / 3 : ℝ) * (v - vPlus qt) * (vMinus qt - v) * uVel v * (2 * v ^ 2 - 1) <
        wL * v * (1202 * v ^ 2 + 302) * ((v - vPlus qt) * (vMinus qt - v) * (v + vPlus qt) *
          (vMinus qt + v) / (8 * qt * vPlus qt ^ 2 * vMinus qt ^ 2 * uVel v * v)) := by
      have hlt := mul_lt_mul_of_pos_right (hLHS_ub.trans ((lt_div_iff₀ hden_pos).mpr h8))
        (div_pos hprod_pos hu_pos)
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlt ?_) <;>
        field_simp [hu_pos.ne', hv_pos.ne', hqt_pos.ne', hvp.ne', hvm.ne']
    have h1 := mul_lt_mul_of_pos_left hS_lb (show 0 < wL * v * (1202 * v ^ 2 + 302) by positivity)
    change deltaW v wL * uVel v * (2 * v ^ 2 - 1) - wL * v * (1202 * v ^ 2 + 302) * shockS q0 v < 0
    rw [hdwL]; linarith [h2.trans h1]

theorem literalX1_neg_on_wEq {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt)) :
    literalX1 ((Real.sqrt qt)⁻¹) v (wEq v) < 0 := by
  refine neg_of_mul_neg_of_pos_left (by positivity : 0 < 100 * (4 * v ^ 2 + 1)) ?_
  rw [literalX1_eq_factor, deltaW_def, sub_self, zero_mul, zero_mul, zero_sub, mul_neg]
  have := uVel_pos v; have := wEq_pos v; have := (vPlus_pos hqt).trans hv.1
  have := shockS_pos_of_mem_Ioo hqt hv; exact neg_lt_zero.mpr (by positivity)

theorem literalX1_neg_on_wedge {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    {v w : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt)) (hw : w ∈ Icc (wEq v) (wUpper qt v)) :
    literalX1 ((Real.sqrt qt)⁻¹) v w < 0 := by
  let q0 := (Real.sqrt qt)⁻¹; let w0 := wEq v; let wL := wUpper qt v
  have h0 := literalX1_neg_on_wEq hqt hv; have hL := literalX1_neg_on_wUpper hqt hv
  rcases eq_or_lt_of_le hw.1 with rfl | hgt
  · exact h0
  · have haff : (wL - w0) * literalX1 q0 v w =
        (wL - w) * literalX1 q0 v w0 + (w - w0) * literalX1 q0 v wL := by
      simp only [literalX1_def]; ring
    exact neg_of_mul_neg_of_pos_left (sub_pos.mpr (wEq_lt_wUpper_of_mem_Ioo hv))
      (by nlinarith [hw.2, hgt, h0, hL])

private lemma upperBarrier_diff_identity {qt : ℝ} (v : ℝ) :
    let q0 := (Real.sqrt qt)⁻¹; let wL := wUpper qt v; let slope := upperSlope qt
    300 * (4 * v ^ 2 + 1) * (literalX2 q0 v wL - slope * literalX1 q0 v wL) =
      3 * wL * uVel v * v *
          ((4 / 3 : ℝ) * (vMinus qt + vPlus qt) * (302 - 6 * v ^ 2) +
            (1208 / 3 : ℝ) * v * (4 * vMinus qt * vPlus qt - 1)) * shockS q0 v -
        deltaW v wL * (4 * wL * v * (894 * v ^ 2 + 903) +
          3 * slope * (1 + v ^ 2) * (2 * v ^ 2 - 1)) := by
  intro q0 wL slope
  have hL : wL = (4 * v ^ 2 + 1) / 3 + (4 / 3 : ℝ) * (v - vPlus qt) * (vMinus qt - v) := by
    have := wUpper_sub_wEq qt v; rw [wEq_def] at this; dsimp [wL]; linarith
  have hmain : 300 * (4 * v ^ 2 + 1) * (literalX2 q0 v wL - slope * literalX1 q0 v wL) =
      3 * wL * uVel v * v * (slope * (1202 * v ^ 2 + 302) - 1208 * v * wL) * shockS q0 v -
        deltaW v wL * (4 * wL * v * (894 * v ^ 2 + 903) +
          3 * slope * uVel v ^ 2 * (2 * v ^ 2 - 1)) := by
    linear_combination 300 * literalX2_eq_factor q0 v wL - 3 * slope * literalX1_eq_factor q0 v wL
  have hC : slope * (1202 * v ^ 2 + 302) - 1208 * v * wL =
      (4 / 3 : ℝ) * (vMinus qt + vPlus qt) * (302 - 6 * v ^ 2) +
        (1208 / 3 : ℝ) * v * (4 * vMinus qt * vPlus qt - 1) := by
    rw [hL, show slope = (4 / 3 : ℝ) * (vMinus qt + vPlus qt) from rfl]; ring
  rw [hmain, hC, uVel_sq v]

private lemma upperBarrier_S_upper {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt))
    (hC : 0 ≤ (4 / 3 : ℝ) * (vMinus qt + vPlus qt) * (302 - 6 * v ^ 2) +
      (1208 / 3 : ℝ) * v * (4 * vMinus qt * vPlus qt - 1)) :
    let q0 := (Real.sqrt qt)⁻¹; let wL := wUpper qt v
    3 * wL * uVel v * v *
        ((4 / 3 : ℝ) * (vMinus qt + vPlus qt) * (302 - 6 * v ^ 2) +
          (1208 / 3 : ℝ) * v * (4 * vMinus qt * vPlus qt - 1)) * shockS q0 v ≤
      (v - vPlus qt) * (vMinus qt - v) * (wL * uVel v * v / (4 * v ^ 2 + 1)) * v *
        (4 * (302 - 6 * v ^ 2) * ((1 / vPlus qt + 1 / vMinus qt) ^ 2 / Real.sqrt qt) +
          1208 * v * ((1 / vPlus qt + 1 / vMinus qt) *
            (4 - 1 / (vPlus qt * vMinus qt)) / Real.sqrt qt)) := by
  intro q0 wL; have hqt_pos : 0 < qt := by linarith [hqt.1]
  have hrt_q := Real.sqrt_pos.mpr hqt_pos; have hvp := vPlus_pos hqt; have hvm := vMinus_pos hqt
  have hv_pos := hvp.trans hv.1; have hu_pos := uVel_pos v
  have hwL_pos : 0 < wL := (wEq_pos v).trans (wEq_lt_wUpper_of_mem_Ioo hv)
  have hS_pos := shockS_pos_of_mem_Ioo hqt hv
  have hDen_ge : 2 * q0 * (4 * v ^ 2 + 1) < 4 * uVel v * v + q0 * (4 * v ^ 2 + 1) := by
    rw [shockS_def] at hS_pos; linarith
  have h1m : 0 < 1 - qt := sub_pos.mpr hqt.2; have h16 := sixteen_mul_one_sub_mul_vProd hqt
  have hv1 := (sub_pos.mpr hv.1).le; have hv2 := (sub_pos.mpr hv.2).le
  have hprod_lt : (v + vPlus qt) * (vMinus qt + v) < 2 * v * (vMinus qt + vPlus qt) := by
    linarith [mul_pos (sub_pos.mpr hv.1) (sub_pos.mpr hv.2)]
  have hq0_pos : 0 < q0 := inv_pos.mpr hrt_q
  have hq0_qt : 2 * q0 * (4 * v ^ 2 + 1) * qt = 2 * Real.sqrt qt * (4 * v ^ 2 + 1) := by
    dsimp [q0]; have := Real.sq_sqrt hqt_pos.le; field_simp [hrt_q.ne']; linarith
  have hnum_le : 16 * (1 - qt) * (v + vPlus qt) * (vMinus qt + v) * (v - vPlus qt) *
        (vMinus qt - v) ≤ 16 * (1 - qt) * (2 * v * (vMinus qt + vPlus qt)) *
        (v - vPlus qt) * (vMinus qt - v) := by
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 16 * (1 - qt)) hv1) hv2]
  have hS_ub : shockS q0 v ≤ (v - vPlus qt) * (vMinus qt - v) * (2 * v * (vMinus qt + vPlus qt)) /
      (2 * Real.sqrt qt * (4 * v ^ 2 + 1) * vPlus qt ^ 2 * vMinus qt ^ 2) := by
    rw [shockS_eq_factor hqt hv_pos.le, show (16 * (1 - qt) / qt * (v + vPlus qt) *
        (vMinus qt + v) * (v - vPlus qt) * (vMinus qt - v)) /
        (4 * uVel v * v + q0 * (4 * v ^ 2 + 1)) = (16 * (1 - qt) * (v + vPlus qt) *
        (vMinus qt + v) * (v - vPlus qt) * (vMinus qt - v)) /
        (qt * (4 * uVel v * v + q0 * (4 * v ^ 2 + 1))) by field_simp [hqt_pos.ne']]
    refine (div_le_div₀ (by positivity) hnum_le (by positivity)
      (mul_le_mul_of_nonneg_left hDen_ge.le hqt_pos.le)).trans_eq ?_
    rw [mul_comm qt, hq0_qt]
    calc (16 * (1 - qt) * (2 * v * (vMinus qt + vPlus qt)) * (v - vPlus qt) * (vMinus qt - v)) /
          (2 * Real.sqrt qt * (4 * v ^ 2 + 1)) =
        (v - vPlus qt) * (vMinus qt - v) * (2 * v * (vMinus qt + vPlus qt)) *
          (16 * (1 - qt) * vPlus qt ^ 2 * vMinus qt ^ 2) /
          (2 * Real.sqrt qt * (4 * v ^ 2 + 1) * vPlus qt ^ 2 * vMinus qt ^ 2) := by
          field_simp [hrt_q.ne', hvp.ne', hvm.ne']
      _ = _ := by rw [h16, mul_one]
  refine (mul_le_mul_of_nonneg_left hS_ub (by positivity)).trans_eq ?_
  field_simp [hrt_q.ne', hvp.ne', hvm.ne']

private lemma uVel_le_one_add_half_sq (v : ℝ) : uVel v ≤ 1 + v ^ 2 / 2 := by
  have : uVel v ^ 2 ≤ (1 + v ^ 2 / 2) ^ 2 := by rw [uVel_sq v]; nlinarith [sq_nonneg (v ^ 2)]
  nlinarith [uVel_pos v]

private lemma upperBarrier_core {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt))
    {F1b M : ℝ} (hF1b : (1 / vPlus qt + 1 / vMinus qt) ^ 2 / Real.sqrt qt ≤ F1b)
    (hM : 4 * upperSlope qt * (1 + v ^ 2) * max (1 - 2 * v ^ 2) 0 ≤ M * wUpper qt v * v)
    (hpoly : 1 ≤ (4 * v ^ 2 + 1) * ((16 / 3 : ℝ) * (894 * v ^ 2 + 903) - M) -
      (1 + v ^ 2 / 2) * v * (1208 * F1b + 1208 * (23 / 2) * v)) :
    300 * (4 * v ^ 2 + 1) * (literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
        upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v)) ≤
      -(v - vPlus qt) * (vMinus qt - v) * (wUpper qt v * v / (4 * v ^ 2 + 1)) := by
  let q0 := (Real.sqrt qt)⁻¹; let wL := wUpper qt v; let slope := upperSlope qt
  set F1 := (1 / vPlus qt + 1 / vMinus qt) ^ 2 / Real.sqrt qt
  set F2v := (1 / vPlus qt + 1 / vMinus qt) * (4 - 1 / (vPlus qt * vMinus qt)) / Real.sqrt qt
  set C := (4 / 3 : ℝ) * (vMinus qt + vPlus qt) * (302 - 6 * v ^ 2) +
    (1208 / 3 : ℝ) * v * (4 * vMinus qt * vPlus qt - 1)
  rw [upperBarrier_diff_identity v]
  change 3 * wL * uVel v * v * C * shockS q0 v - deltaW v wL * (4 * wL * v * (894 * v ^ 2 + 903) +
      3 * slope * (1 + v ^ 2) * (2 * v ^ 2 - 1)) ≤
    -(v - vPlus qt) * (vMinus qt - v) * (wL * v / (4 * v ^ 2 + 1))
  have hvp := vPlus_pos hqt; have hvm := vMinus_pos hqt; have hv_pos := hvp.trans hv.1
  have hu := uVel_pos v; have hprod_pos : 0 < (v - vPlus qt) * (vMinus qt - v) :=
    mul_pos (sub_pos.mpr hv.1) (sub_pos.mpr hv.2)
  have hwL : 0 < wL := (wEq_pos v).trans (wEq_lt_wUpper_of_mem_Ioo hv)
  have hdwL : deltaW v wL = (4 / 3 : ℝ) * (v - vPlus qt) * (vMinus qt - v) := by
    rw [deltaW_def]; exact wUpper_sub_wEq qt v
  have hdwL_pos : 0 < deltaW v wL := by rw [hdwL, mul_assoc]; positivity
  have hslope := upperSlope_pos hqt; have hS_pos := shockS_pos_of_mem_Ioo hqt hv
  have h4vpvm : 0 < 4 * vMinus qt * vPlus qt - 1 := by
    have hr := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hqt.1] : 1 - qt < (1 / 2 : ℝ) ^ 2)
    have hr_pos : 0 < Real.sqrt (1 - qt) := Real.sqrt_pos.mpr (sub_pos.mpr hqt.2)
    rw [mul_assoc, mul_comm (vMinus qt), vPlus_mul_vMinus hqt]
    exact sub_pos.mpr (by field_simp [hr_pos.ne']; linarith)
  have hgap_ge : (v - vPlus qt) * (vMinus qt - v) * (wL * v / (4 * v ^ 2 + 1)) ≤
      deltaW v wL * (4 * wL * v * (894 * v ^ 2 + 903)) := by
    have h1 : (4 * v ^ 2 + 1)⁻¹ ≤ (16 / 3 : ℝ) * (894 * v ^ 2 + 903) :=
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg v])).trans (by linarith [sq_nonneg v])
    calc (v - vPlus qt) * (vMinus qt - v) * (wL * v / (4 * v ^ 2 + 1))
        = (v - vPlus qt) * (vMinus qt - v) * wL * v * (4 * v ^ 2 + 1)⁻¹ := by ring
      _ ≤ (v - vPlus qt) * (vMinus qt - v) * wL * v * ((16 / 3 : ℝ) * (894 * v ^ 2 + 903)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = deltaW v wL * (4 * wL * v * (894 * v ^ 2 + 903)) := by rw [hdwL]; ring
  have close_neg (ht1 : 3 * wL * uVel v * v * C * shockS q0 v < 0) (h302 : 302 - 6 * v ^ 2 < 0) :
      3 * wL * uVel v * v * C * shockS q0 v - deltaW v wL * (4 * wL * v * (894 * v ^ 2 + 903) +
        3 * slope * (1 + v ^ 2) * (2 * v ^ 2 - 1)) ≤
      -(v - vPlus qt) * (vMinus qt - v) * (wL * v / (4 * v ^ 2 + 1)) := by
    have : 0 < 2 * v ^ 2 - 1 := by linarith
    have : 0 ≤ deltaW v wL * (3 * slope * (1 + v ^ 2) * (2 * v ^ 2 - 1)) := by positivity
    linarith
  by_cases hC : 0 ≤ C
  · have hSub : 3 * wL * uVel v * v * C * shockS q0 v ≤ (v - vPlus qt) * (vMinus qt - v) *
        (wL * uVel v * v / (4 * v ^ 2 + 1)) * v * (4 * (302 - 6 * v ^ 2) * F1 + 1208 * v * F2v) :=
      upperBarrier_S_upper hqt hv hC
    have hF2v := F2_le hqt; have hrt_q := Real.sqrt_pos.mpr (by linarith [hqt.1] : 0 < qt)
    have hF1_pos : 0 < F1 := by dsimp [F1]; positivity
    have hF2v_nn : 0 ≤ F2v := by
      have : 0 < 4 - 1 / (vPlus qt * vMinus qt) := by
        rw [sub_pos, div_lt_iff₀ (mul_pos hvp hvm)]; linarith
      dsimp [F2v]; positivity
    by_cases hbr_nn : 0 ≤ 4 * (302 - 6 * v ^ 2) * F1 + 1208 * v * F2v
    · have hbrack : 4 * (302 - 6 * v ^ 2) * F1 + 1208 * v * F2v ≤
          1208 * F1b + 1208 * (23 / 2) * v := by
        have := mul_le_mul_of_nonneg_left hF2v (show 0 ≤ 1208 * v by positivity)
        nlinarith [sq_nonneg v, hF1_pos]
      have huv_le := mul_le_mul (uVel_le_one_add_half_sq v) hbrack hbr_nn (by positivity)
      have h1 := mul_le_mul_of_nonneg_left huv_le (show 0 ≤ (v - vPlus qt) * (vMinus qt - v) *
        (wL * v / (4 * v ^ 2 + 1)) * v by positivity)
      have h2 := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ (v - vPlus qt) * (vMinus qt - v) *
        (wL * v / (4 * v ^ 2 + 1)) by positivity)
      have h_can : (v - vPlus qt) * (vMinus qt - v) * (wL * v / (4 * v ^ 2 + 1)) *
            ((4 * v ^ 2 + 1) * ((16 / 3 : ℝ) * (894 * v ^ 2 + 903) - M) -
              (1 + v ^ 2 / 2) * v * (1208 * F1b + 1208 * (23 / 2) * v)) =
          (v - vPlus qt) * (vMinus qt - v) * (wL * v) *
            ((16 / 3 : ℝ) * (894 * v ^ 2 + 903) - M) -
          (v - vPlus qt) * (vMinus qt - v) * (wL * v / (4 * v ^ 2 + 1)) * v *
            ((1 + v ^ 2 / 2) * (1208 * F1b + 1208 * (23 / 2) * v)) := by
        field_simp [show (4 * v ^ 2 + 1 : ℝ) ≠ 0 by positivity]
      rw [mul_one, h_can] at h2
      have hM_bound : -(4 * slope * (1 + v ^ 2) * (2 * v ^ 2 - 1)) ≤ M * wL * v := by
        have := mul_le_mul_of_nonneg_left (le_max_left (1 - 2 * v ^ 2) 0)
          (show 0 ≤ 4 * slope * (1 + v ^ 2) by positivity); linarith
      have hMp := mul_le_mul_of_nonneg_left hM_bound hprod_pos.le
      rw [hdwL]; linear_combination hSub + h1 + h2 + hMp
    · push Not at hbr_nn
      exact close_neg (hSub.trans_lt (mul_neg_of_pos_of_neg (by positivity) hbr_nn))
        (by nlinarith [show 0 ≤ 1208 * v * F2v by positivity])
  · push Not at hC
    exact close_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hC) hS_pos)
      (by have : 0 < (1208 / 3 : ℝ) * v * (4 * vMinus qt * vPlus qt - 1) := by positivity
          dsimp [C] at hC; nlinarith [add_pos hvm hvp])

private lemma one_add_sq_mul_max_le_one (v : ℝ) : (1 + v ^ 2) * max (1 - 2 * v ^ 2) 0 ≤ 1 := by
  by_cases h : 1 - 2 * v ^ 2 ≤ 0
  · rw [max_eq_right h, mul_zero]; exact zero_le_one
  · push Not at h; rw [max_eq_left h.le]; nlinarith [sq_nonneg v, sq_nonneg (v ^ 2)]

private lemma upperBarrier_ge_one_gap {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt)) (hv1 : 1 ≤ v) :
    300 * (4 * v ^ 2 + 1) * (literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
        upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v)) ≤
      -(v - vPlus qt) * (vMinus qt - v) * (wUpper qt v * v / (4 * v ^ 2 + 1)) := by
  have hM : 4 * upperSlope qt * (1 + v ^ 2) * max (1 - 2 * v ^ 2) 0 ≤ 0 * wUpper qt v * v := by
    rw [max_eq_right (by nlinarith : 1 - 2 * v ^ 2 ≤ 0)]; norm_num
  refine upperBarrier_core hqt hv (F1_le_ten hqt) hM ?_
  let t := v - 1; have ht : 0 ≤ t := sub_nonneg.mpr hv1
  have hid : (4 * v ^ 2 + 1) * ((16 / 3 : ℝ) * (894 * v ^ 2 + 903) - 0) -
      (1 + v ^ 2 / 2) * v * (1208 * 10 + 1208 * (23 / 2) * v) =
      8962 + 38584 * t + 64776 * t ^ 2 + 42464 * t ^ 3 + 12126 * t ^ 4 := by dsimp [t]; ring
  rw [hid]; nlinarith [sq_nonneg t, pow_nonneg ht 3, pow_nonneg ht 4]

private lemma vMinus_lt_of_le {qt B : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) (hB : 0 < B)
    (hsq : 1 / (2 * (1 - qt)) ≤ B ^ 2) : vMinus qt < B := by
  have h1m : 0 < 1 - qt := sub_pos.mpr hqt.2
  have hrad := (Real.sqrt_lt' one_pos).mpr
    (by norm_num; nlinarith [hqt.1, hqt.2] : qt * (4 * qt - 3) < 1 ^ 2)
  have hvm_sq : vMinus qt ^ 2 < 1 / (2 * (1 - qt)) := by
    rw [vMinus_sq hqt, vMinusSq_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hqt.2]
  nlinarith [vMinus_pos hqt]

private lemma upperBarrier_case1_gap {qt : ℝ} (hqt : qt ∈ Ioc (3 / 4 : ℝ) (999 / 1000))
    {v : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt)) :
    300 * (4 * v ^ 2 + 1) * (literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
        upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v)) ≤
      -(v - vPlus qt) * (vMinus qt - v) * (wUpper qt v * v / (4 * v ^ 2 + 1)) := by
  have hqt_o : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hqt.1, hqt.2.trans_lt (by norm_num)⟩
  rcases le_or_gt 1 v with hv1 | _
  · exact upperBarrier_ge_one_gap hqt_o hv hv1
  · have hv35 : (35 / 100 : ℝ) < v :=
      (by linarith [vPlus_gt_3535 hqt_o] : (35 / 100 : ℝ) < vPlus qt).trans hv.1
    have hvp2 : (1 / 8 : ℝ) < vPlus qt ^ 2 := by
      rw [vPlus_sq hqt_o]; exact eighth_lt_vPlusSq hqt_o
    have hwL_gt : (1 / 2 : ℝ) < wUpper qt v :=
      (by rw [wEq_def]; nlinarith [hv.1, vPlus_pos hqt_o, hvp2] : (1 / 2 : ℝ) < wEq v).trans
        (wEq_lt_wUpper_of_mem_Ioo hv)
    have hvp_lt : vPlus qt < (71 / 100 : ℝ) := by
      have h1 := vPlusSq_lt_half hqt_o; rw [← vPlus_sq hqt_o] at h1; nlinarith [vPlus_pos hqt_o]
    have hM_step {B M : ℝ} (hvm_lt : vMinus qt < B)
        (hBM : 4 * ((4 / 3 : ℝ) * (B + 71 / 100)) ≤ M * (1 / 2) * (35 / 100)) :
        4 * upperSlope qt * (1 + v ^ 2) * max (1 - 2 * v ^ 2) 0 ≤ M * wUpper qt v * v := by
      have hslope_pos := upperSlope_pos hqt_o
      have h1 : 4 * upperSlope qt * ((1 + v ^ 2) * max (1 - 2 * v ^ 2) 0) ≤ 4 * upperSlope qt :=
        mul_le_of_le_one_right (by positivity) (one_add_sq_mul_max_le_one v)
      rw [← mul_assoc] at h1
      have hsl : upperSlope qt < (4 / 3 : ℝ) * (B + 71 / 100) := by rw [upperSlope_def]; linarith
      have hBpos : 0 < (4 / 3 : ℝ) * (B + 71 / 100) := by linarith [vMinus_pos hqt_o]
      have hM_nn : 0 ≤ M := by nlinarith
      have := mul_le_mul (mul_le_mul_of_nonneg_left hwL_gt.le hM_nn) hv35.le
        (by norm_num) (mul_nonneg hM_nn (by linarith)); linarith
    by_cases h99 : qt ≤ (99 / 100 : ℝ)
    · refine upperBarrier_core hqt_o hv (F1_le_ten hqt_o)
        (hM_step (vMinus_lt_of_le hqt_o (by norm_num : (0 : ℝ) < 71 / 10)
          (by rw [div_le_iff₀ (by linarith)]; linarith)) (M := 280) (by norm_num)) ?_
      nlinarith [sq_nonneg (v ^ 2 - (1510 / 6063 : ℝ) * v - 1 / 5),
        sq_nonneg (v - 50353215 / 99420044 : ℝ)]
    · push Not at h99
      refine upperBarrier_core hqt_o hv
        (F1_le_of_lt (rB := 1 / 10) (qB := 99 / 100) (B := 9) hqt_o (by norm_num) (by norm_num)
          (by linarith) (by nlinarith) (by norm_num))
        (hM_step (vMinus_lt_of_le hqt_o (by norm_num : (0 : ℝ) < 224 / 10)
          (by rw [div_le_iff₀ (by linarith [hqt.2])]; linarith [hqt.2])) (M := 840) (by norm_num))
        ?_
      nlinarith [sq_nonneg (v ^ 2 - (453 / 2021 : ℝ) * v - 1 / 5),
        sq_nonneg (v - 10070643 / 18561487 : ℝ)]

private lemma upperBarrier_case2_gap {qt : ℝ} (hqt : qt ∈ Ioo (999 / 1000 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Ico (37 / 100 : ℝ) (vMinus qt)) :
    300 * (4 * v ^ 2 + 1) * (literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
        upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v)) ≤
      -(v - vPlus qt) * (vMinus qt - v) * (wUpper qt v * v / (4 * v ^ 2 + 1)) := by
  have hqt_o : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [hqt.1], hqt.2⟩
  have hvp_lt := vPlus_lt_354 hqt_o hqt.1
  have hv_ioo : v ∈ Ioo (vPlus qt) (vMinus qt) := ⟨by linarith [hv.1], hv.2⟩
  rcases le_or_gt 1 v with hv1 | _
  · exact upperBarrier_ge_one_gap hqt_o hv_ioo hv1
  · have hslope_pos := upperSlope_pos hqt_o
    have hwL_lb : (16 / 1000 : ℝ) * upperSlope qt < wUpper qt v := by
      rw [wUpper_def]; have := wEq_pos (vPlus qt); nlinarith [hv.1]
    have hM : 4 * upperSlope qt * (1 + v ^ 2) * max (1 - 2 * v ^ 2) 0 ≤
        750 * wUpper qt v * v := by
      have h1 : 4 * upperSlope qt * ((1 + v ^ 2) * max (1 - 2 * v ^ 2) 0) ≤ 4 * upperSlope qt :=
        mul_le_of_le_one_right (by positivity) (one_add_sq_mul_max_le_one v)
      rw [← mul_assoc] at h1
      have := mul_le_mul (by linarith : 750 * ((16 / 1000 : ℝ) * upperSlope qt) ≤ 750 * wUpper qt v)
        hv.1 (by norm_num) (by linarith); linarith
    refine upperBarrier_core hqt_o hv_ioo
      (F1_le_of_lt (rB := 1 / 31) (qB := 999 / 1000) (B := 17 / 2) hqt_o (by norm_num) (by norm_num)
        (by linarith [hqt.1]) (by nlinarith [hqt.1]) (by norm_num)) hM ?_
    nlinarith [sq_nonneg (v ^ 2 - (2567 / 12126 : ℝ) * v - 1 / 5),
      sq_nonneg (v - 342401862 / 694030507 : ℝ)]

theorem literalX2_sub_upperSlope_literalX1_le_gap {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Ioo (max (vPlus qt) (37 / 100 : ℝ)) (vMinus qt)) :
    literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
        upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v) ≤
      -(v - vPlus qt) * (vMinus qt - v) * (wUpper qt v * v / (300 * (4 * v ^ 2 + 1) ^ 2)) := by
  have h1 : literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
      upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v) =
      (300 * (4 * v ^ 2 + 1))⁻¹ * (300 * (4 * v ^ 2 + 1) *
        (literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
          upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v))) := by
    field_simp [show (300 * (4 * v ^ 2 + 1) : ℝ) ≠ 0 by positivity]
  have hgap : 300 * (4 * v ^ 2 + 1) * (literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
      upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v)) ≤
      -(v - vPlus qt) * (vMinus qt - v) * (wUpper qt v * v / (4 * v ^ 2 + 1)) := by
    by_cases h999 : qt ≤ (999 / 1000 : ℝ)
    · exact upperBarrier_case1_gap ⟨hqt.1, h999⟩ ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩
    · exact upperBarrier_case2_gap ⟨lt_of_not_ge h999, hqt.2⟩
        ⟨(le_max_right _ _).trans hv.1.le, hv.2⟩
  rw [h1]; refine (mul_le_mul_of_nonneg_left hgap (by positivity)).trans_eq ?_
  field_simp [show (4 * v ^ 2 + 1 : ℝ) ≠ 0 by positivity]

theorem literalX2_sub_upperSlope_literalX1_neg_case1 {qt : ℝ}
    (hqt : qt ∈ Ioc (3 / 4 : ℝ) (999 / 1000)) {v : ℝ} (hv : v ∈ Ioo (vPlus qt) (vMinus qt)) :
    literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
      upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v) < 0 := by
  have hqt_o : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hqt.1, hqt.2.trans_lt (by norm_num)⟩
  have := (vPlus_pos hqt_o).trans hv.1; have := (wEq_pos v).trans (wEq_lt_wUpper_of_mem_Ioo hv)
  have := sub_pos.mpr hv.1; have := sub_pos.mpr hv.2
  exact neg_of_mul_neg_of_pos_left (by positivity : 0 < 300 * (4 * v ^ 2 + 1))
    ((upperBarrier_case1_gap hqt hv).trans_lt (by rw [neg_mul, neg_mul, neg_lt_zero]; positivity))

theorem literalX2_sub_upperSlope_literalX1_neg_case2 {qt : ℝ}
    (hqt : qt ∈ Ioo (999 / 1000 : ℝ) 1) {v : ℝ} (hv : v ∈ Ico (37 / 100 : ℝ) (vMinus qt)) :
    literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
      upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v) < 0 := by
  have hqt_o : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [hqt.1], hqt.2⟩
  have hv_ioo : v ∈ Ioo (vPlus qt) (vMinus qt) :=
    ⟨by linarith [vPlus_lt_354 hqt_o hqt.1, hv.1], hv.2⟩
  have := (wEq_pos v).trans (wEq_lt_wUpper_of_mem_Ioo hv_ioo)
  have := sub_pos.mpr hv_ioo.1; have := sub_pos.mpr hv.2; have : 0 < v := by linarith [hv.1]
  exact neg_of_mul_neg_of_pos_left (by positivity : 0 < 300 * (4 * v ^ 2 + 1))
    ((upperBarrier_case2_gap hqt hv).trans_lt (by rw [neg_mul, neg_mul, neg_lt_zero]; positivity))

end UpperBarrierAndBounds

end Papers.arxiv_2103_16661
