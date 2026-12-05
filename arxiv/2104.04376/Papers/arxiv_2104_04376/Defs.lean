module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao,
"Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter",
arXiv:2104.04376 (v1), https://arxiv.org/abs/2104.04376.
Original paper copyright (c) 2021 Stefan Bilbao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import TauCeti.Dynamics.Flow.OfLipschitz

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Nonlinear Moog Voltage-Controlled Filter: System Definition, Global Flow, and Lyapunov Criteria

This module formalizes the autonomous nonlinear Moog ladder / voltage-controlled filter (VCF)
system on `EuclideanSpace ℝ (Fin 4)` together with the five Lyapunov stability conditions
`(C1)`, `(C2)`, `(C3)`, `(C3)'`, and `(C4)` from Section 1 of Stefan Bilbao,
*Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter* (`arXiv:2104.04376v1`).

## Main declarations

- `Papers.arxiv_2104_04376.moogAlpha`: resonance parameter $\alpha(r) = \sqrt{2}\, r^{1/4}$,
  with `Papers.arxiv_2104_04376.moogAlpha_pow_four` ($\alpha^4 = 4r$ for $r \ge 0$) and boundary
  equivalences for $\alpha \le 1$, $\alpha < \sqrt{2}$, and $\alpha \le \sqrt{2}$.
- `Papers.arxiv_2104_04376.moogVCFOfAlpha`, `Papers.arxiv_2104_04376.moogVCF`,
  `Papers.arxiv_2104_04376.moogVCFLipConst`, `Papers.arxiv_2104_04376.moogVCFFlowOfAlpha`, and
  `Papers.arxiv_2104_04376.moogVCFFlow`: the 4-state nonlinear Moog VCF vector field on
  `EuclideanSpace ℝ (Fin 4)`, smoothness (`Papers.arxiv_2104_04376.contDiff_moogVCF`), global
  Lipschitz continuity (`Papers.arxiv_2104_04376.lipschitzWith_moogVCF`), and canonical global
  flow.
- `Papers.arxiv_2104_04376.IsLyapunovC1`, `Papers.arxiv_2104_04376.IsLyapunovC2`,
  `Papers.arxiv_2104_04376.IsLyapunovC3`, `Papers.arxiv_2104_04376.IsLyapunovC3Prime`,
  `Papers.arxiv_2104_04376.IsLyapunovC4`: canonical Lyapunov conditions `(C1)`–`(C4)` and
  sublevel boundedness (`Papers.arxiv_2104_04376.IsLyapunovC4.isBounded_sublevel`).

## Source correspondence

From `arxiv_techreport_vcf.tex` (Section 1, ``):
- `\eqref{MoogVCF}` (lines 60–75): `Papers.arxiv_2104_04376.moogAlpha`,
  `Papers.arxiv_2104_04376.moogVCFOfAlpha`, `Papers.arxiv_2104_04376.moogVCF`,
  `Papers.arxiv_2104_04376.moogVCFFlow`.
- Conditions `(C1)`–`(C4)` (lines 76–90): `Papers.arxiv_2104_04376.IsLyapunovC1`,
  `Papers.arxiv_2104_04376.IsLyapunovC2`, `Papers.arxiv_2104_04376.IsLyapunovC3`,
  `Papers.arxiv_2104_04376.IsLyapunovC3Prime`, `Papers.arxiv_2104_04376.IsLyapunovC4`.

## Formalization notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2104_04376

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### Resonance Parameter `α(r) = √2 * r ^ (1 / 4)` -/

section ResonanceParameter

/-- The resonance parameter $\alpha(r) = \sqrt{2}\, r^{1/4}$ governing the nonlinear Moog VCF
feedback gain $\alpha^4 = 4r$. -/
noncomputable def moogAlpha (r : ℝ) : ℝ :=
  Real.sqrt 2 * r ^ ((1 : ℝ) / 4)

/-- Definitional equation for `Papers.arxiv_2104_04376.moogAlpha`. -/
theorem moogAlpha_def (r : ℝ) : moogAlpha r = Real.sqrt 2 * r ^ ((1 : ℝ) / 4) := by rfl

@[simp, grind =]
theorem moogAlpha_zero : moogAlpha 0 = 0 := by
  simp [moogAlpha_def]

@[simp, grind =]
theorem moogAlpha_one : moogAlpha 1 = Real.sqrt 2 := by
  simp [moogAlpha_def]

/-- Nonnegativity of `Papers.arxiv_2104_04376.moogAlpha r` for `0 ≤ r`. -/
theorem moogAlpha_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ moogAlpha r := by
  rw [moogAlpha_def]
  exact mul_nonneg (Real.sqrt_nonneg 2) (Real.rpow_nonneg hr _)

/-- Strict positivity of `Papers.arxiv_2104_04376.moogAlpha r` for `0 < r`. -/
theorem moogAlpha_pos {r : ℝ} (hr : 0 < r) : 0 < moogAlpha r := by
  rw [moogAlpha_def]
  exact mul_pos (Real.sqrt_pos.mpr two_pos) (Real.rpow_pos_of_pos hr _)

/-- Positivity characterization of `Papers.arxiv_2104_04376.moogAlpha r` for `0 ≤ r`. -/
@[simp, grind =]
theorem moogAlpha_pos_iff {r : ℝ} (hr : 0 ≤ r) : 0 < moogAlpha r ↔ 0 < r := by
  constructor
  · intro h
    by_contra hnot
    have hr0 : r = 0 := le_antisymm (not_lt.mp hnot) hr
    simp [hr0] at h
  · exact moogAlpha_pos

/-- Fourth-power identity `moogAlpha r ^ 4 = 4 * r` for `0 ≤ r`. -/
@[simp, grind =]
theorem moogAlpha_pow_four {r : ℝ} (hr : 0 ≤ r) : moogAlpha r ^ 4 = 4 * r := by
  rw [moogAlpha_def, mul_pow]
  have hsq2 : Real.sqrt 2 ^ 4 = 4 := by
    calc
      Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]
      _ = 4 := by norm_num
  have hr4 : (r ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    norm_num
  rw [hsq2, hr4]

/-- Upper bound `moogAlpha r ≤ √2 ↔ r ≤ 1` for `0 ≤ r`. -/
theorem moogAlpha_le_sqrt_two_iff {r : ℝ} (hr : 0 ≤ r) : moogAlpha r ≤ Real.sqrt 2 ↔ r ≤ 1 := by
  have h1 : 0 ≤ moogAlpha r := moogAlpha_nonneg hr
  have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [← pow_le_pow_iff_left₀ h1 h2 (by norm_num : 4 ≠ 0), moogAlpha_pow_four hr]
  have hsq2 : Real.sqrt 2 ^ 4 = 4 := by
    calc
      Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]
      _ = 4 := by norm_num
  rw [hsq2]
  constructor <;> intro h <;> linarith

/-- Strict upper bound `moogAlpha r < √2 ↔ r < 1` for `0 ≤ r`. -/
theorem moogAlpha_lt_sqrt_two_iff {r : ℝ} (hr : 0 ≤ r) : moogAlpha r < Real.sqrt 2 ↔ r < 1 := by
  have h1 : 0 ≤ moogAlpha r := moogAlpha_nonneg hr
  have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [← pow_lt_pow_iff_left₀ h1 h2 (by norm_num : 4 ≠ 0), moogAlpha_pow_four hr]
  have hsq2 : Real.sqrt 2 ^ 4 = 4 := by
    calc
      Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]
      _ = 4 := by norm_num
  rw [hsq2]
  constructor <;> intro h <;> linarith

/-- Case-I boundary equivalence `moogAlpha r ≤ 1 ↔ r ≤ 1 / 4` for `0 ≤ r`. -/
theorem moogAlpha_le_one_iff {r : ℝ} (hr : 0 ≤ r) : moogAlpha r ≤ 1 ↔ r ≤ 1 / 4 := by
  have h1 : 0 ≤ moogAlpha r := moogAlpha_nonneg hr
  rw [← pow_le_pow_iff_left₀ h1 zero_le_one (by norm_num : 4 ≠ 0), moogAlpha_pow_four hr, one_pow]
  constructor <;> intro h <;> linarith

end ResonanceParameter

/-! ### Nonlinear Moog VCF Vector Field and Global Flow -/

section VectorFieldAndFlow

/-- The nonlinear Moog voltage-controlled filter vector field parametrized by cutoff `ω₀` and
resonance scaling `α`, acting on `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def moogVCFOfAlpha (ω₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![ω₀ * (-Real.tanh (x 0) - Real.tanh (α ^ 4 * x 3)),
      ω₀ * (-Real.tanh (x 1) + Real.tanh (x 0)),
      ω₀ * (-Real.tanh (x 2) + Real.tanh (x 1)),
      ω₀ * (-Real.tanh (x 3) + Real.tanh (x 2))]

/-- Definitional equation for `Papers.arxiv_2104_04376.moogVCFOfAlpha`. -/
theorem moogVCFOfAlpha_def (ω₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogVCFOfAlpha ω₀ α x =
      WithLp.toLp 2
        ![ω₀ * (-Real.tanh (x 0) - Real.tanh (α ^ 4 * x 3)),
          ω₀ * (-Real.tanh (x 1) + Real.tanh (x 0)),
          ω₀ * (-Real.tanh (x 2) + Real.tanh (x 1)),
          ω₀ * (-Real.tanh (x 3) + Real.tanh (x 2))] := by rfl

@[simp, grind =]
theorem moogVCFOfAlpha_apply_zero (ω₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogVCFOfAlpha ω₀ α x 0 = ω₀ * (-Real.tanh (x 0) - Real.tanh (α ^ 4 * x 3)) := by rfl

@[simp, grind =]
theorem moogVCFOfAlpha_apply_one (ω₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogVCFOfAlpha ω₀ α x 1 = ω₀ * (-Real.tanh (x 1) + Real.tanh (x 0)) := by rfl

@[simp, grind =]
theorem moogVCFOfAlpha_apply_two (ω₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogVCFOfAlpha ω₀ α x 2 = ω₀ * (-Real.tanh (x 2) + Real.tanh (x 1)) := by rfl

@[simp, grind =]
theorem moogVCFOfAlpha_apply_three (ω₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogVCFOfAlpha ω₀ α x 3 = ω₀ * (-Real.tanh (x 3) + Real.tanh (x 2)) := by rfl

@[simp, grind =]
theorem moogVCFOfAlpha_zero (ω₀ α : ℝ) : moogVCFOfAlpha ω₀ α 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The nonlinear Moog voltage-controlled filter vector field parametrized by cutoff `ω₀` and
resonance parameter `r` (`α = √2 * r ^ (1 / 4)`). -/
noncomputable def moogVCF (ω₀ r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  moogVCFOfAlpha ω₀ (moogAlpha r) x

/-- Definitional equation for `Papers.arxiv_2104_04376.moogVCF`. -/
theorem moogVCF_def (ω₀ r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogVCF ω₀ r x = moogVCFOfAlpha ω₀ (moogAlpha r) x := by rfl

@[simp, grind =]
theorem moogVCF_zero (ω₀ r : ℝ) : moogVCF ω₀ r 0 = 0 := by
  simp [moogVCF_def]

@[simp, grind =]
theorem moogVCF_apply_zero (ω₀ r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogVCF ω₀ r x 0 = ω₀ * (-Real.tanh (x 0) - Real.tanh (moogAlpha r ^ 4 * x 3)) := by rfl

@[simp, grind =]
theorem moogVCF_apply_one (ω₀ r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogVCF ω₀ r x 1 = ω₀ * (-Real.tanh (x 1) + Real.tanh (x 0)) := by rfl

@[simp, grind =]
theorem moogVCF_apply_two (ω₀ r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogVCF ω₀ r x 2 = ω₀ * (-Real.tanh (x 2) + Real.tanh (x 1)) := by rfl

@[simp, grind =]
theorem moogVCF_apply_three (ω₀ r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogVCF ω₀ r x 3 = ω₀ * (-Real.tanh (x 3) + Real.tanh (x 2)) := by rfl

private def coordCLM (j : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ where
  toFun v := v j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ j

/-- Smoothness (`C^∞`) of `Papers.arxiv_2104_04376.moogVCFOfAlpha ω₀ α`. -/
theorem contDiff_moogVCFOfAlpha {n : WithTop ℕ∞} (ω₀ α : ℝ) :
    ContDiff ℝ n (moogVCFOfAlpha ω₀ α) := by
  rw [show moogVCFOfAlpha ω₀ α =
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearMap ∘
        fun x : EuclideanSpace ℝ (Fin 4) ↦
          ![ω₀ * (-Real.tanh (x 0) - Real.tanh (α ^ 4 * x 3)),
            ω₀ * (-Real.tanh (x 1) + Real.tanh (x 0)),
            ω₀ * (-Real.tanh (x 2) + Real.tanh (x 1)),
            ω₀ * (-Real.tanh (x 3) + Real.tanh (x 2))] from rfl]
  refine (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  have hc (j : Fin 4) : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) ↦ x j :=
    (coordCLM j).contDiff
  fin_cases i
  · exact contDiff_const.mul ((Real.contDiff_tanh.comp (hc 0)).neg.sub
      (Real.contDiff_tanh.comp (contDiff_const.mul (hc 3))))
  · exact contDiff_const.mul ((Real.contDiff_tanh.comp (hc 1)).neg.add
      (Real.contDiff_tanh.comp (hc 0)))
  · exact contDiff_const.mul ((Real.contDiff_tanh.comp (hc 2)).neg.add
      (Real.contDiff_tanh.comp (hc 1)))
  · exact contDiff_const.mul ((Real.contDiff_tanh.comp (hc 3)).neg.add
      (Real.contDiff_tanh.comp (hc 2)))

/-- Continuity of `Papers.arxiv_2104_04376.moogVCFOfAlpha ω₀ α`. -/
@[continuity, fun_prop]
theorem continuous_moogVCFOfAlpha (ω₀ α : ℝ) : Continuous (moogVCFOfAlpha ω₀ α) :=
  (contDiff_moogVCFOfAlpha (n := 0) ω₀ α).continuous

/-- Smoothness (`C^∞`) of `Papers.arxiv_2104_04376.moogVCF ω₀ r`. -/
theorem contDiff_moogVCF {n : WithTop ℕ∞} (ω₀ r : ℝ) : ContDiff ℝ n (moogVCF ω₀ r) :=
  contDiff_moogVCFOfAlpha ω₀ (moogAlpha r)

/-- Continuity of `Papers.arxiv_2104_04376.moogVCF ω₀ r`. -/
@[continuity, fun_prop]
theorem continuous_moogVCF (ω₀ r : ℝ) : Continuous (moogVCF ω₀ r) :=
  continuous_moogVCFOfAlpha ω₀ (moogAlpha r)

private lemma abs_tanh_sub_tanh_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hlip : LipschitzWith 1 Real.tanh := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (Real.hasDerivAt_tanh t).differentiableAt)
      fun t ↦ ?_
    rw [Real.deriv_tanh, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (sq_pos_of_pos (Real.cosh_pos t)))]
    exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh t]) (sq_nonneg _)
  simpa [Real.dist_eq] using hlip.dist_le_mul a b

/-- Explicit global Lipschitz constant `2 * |ω₀| * (2 + α ^ 4)` for
`Papers.arxiv_2104_04376.moogVCFOfAlpha`. -/
noncomputable def moogVCFLipConst (ω₀ α : ℝ) : ℝ≥0 :=
  ⟨2 * |ω₀| * (2 + α ^ 4), by positivity⟩

/-- Definitional equation for `Papers.arxiv_2104_04376.moogVCFLipConst`. -/
theorem moogVCFLipConst_def (ω₀ α : ℝ) :
    (moogVCFLipConst ω₀ α : ℝ) = 2 * |ω₀| * (2 + α ^ 4) := by rfl

/-- Global Lipschitz continuity of `Papers.arxiv_2104_04376.moogVCFOfAlpha ω₀ α` on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem lipschitzWith_moogVCFOfAlpha (ω₀ α : ℝ) :
    LipschitzWith (moogVCFLipConst ω₀ α) (moogVCFOfAlpha ω₀ α) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hcoord : ∀ j : Fin 4, |x j - y j| ≤ ‖x - y‖ := fun j ↦ by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
  have hstep : ∀ a b c d : ℝ,
      |ω₀ * (-Real.tanh a + Real.tanh b) - ω₀ * (-Real.tanh c + Real.tanh d)| ≤
        |ω₀| * (|a - c| + |b - d|) := fun a b c d ↦ by
    have hdiff : ω₀ * (-Real.tanh a + Real.tanh b) - ω₀ * (-Real.tanh c + Real.tanh d) =
        ω₀ * (-(Real.tanh a - Real.tanh c) + (Real.tanh b - Real.tanh d)) := by ring
    rw [hdiff, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ω₀)
    calc
      |-(Real.tanh a - Real.tanh c) + (Real.tanh b - Real.tanh d)|
          ≤ |-(Real.tanh a - Real.tanh c)| + |Real.tanh b - Real.tanh d| := abs_add_le _ _
      _ = |Real.tanh a - Real.tanh c| + |Real.tanh b - Real.tanh d| := by rw [abs_neg]
      _ ≤ |a - c| + |b - d| := add_le_add (abs_tanh_sub_tanh_le a c) (abs_tanh_sub_tanh_le b d)
  have h0 : |moogVCFOfAlpha ω₀ α x 0 - moogVCFOfAlpha ω₀ α y 0| ≤
      |ω₀| * (2 + α ^ 4) * ‖x - y‖ := by
    have hdiff : moogVCFOfAlpha ω₀ α x 0 - moogVCFOfAlpha ω₀ α y 0 =
        ω₀ * (-(Real.tanh (x 0) - Real.tanh (y 0)) -
          (Real.tanh (α ^ 4 * x 3) - Real.tanh (α ^ 4 * y 3))) := by
      simp [moogVCFOfAlpha_apply_zero]; ring
    rw [hdiff, abs_mul]
    have hpow4 : 0 ≤ α ^ 4 := by positivity
    calc
      |ω₀| * |-(Real.tanh (x 0) - Real.tanh (y 0)) -
          (Real.tanh (α ^ 4 * x 3) - Real.tanh (α ^ 4 * y 3))|
          ≤ |ω₀| * (|-(Real.tanh (x 0) - Real.tanh (y 0))| +
              |Real.tanh (α ^ 4 * x 3) - Real.tanh (α ^ 4 * y 3)|) := by
            refine mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg ω₀)
      _ = |ω₀| * (|Real.tanh (x 0) - Real.tanh (y 0)| +
            |Real.tanh (α ^ 4 * x 3) - Real.tanh (α ^ 4 * y 3)|) := by
            rw [abs_neg]
      _ ≤ |ω₀| * (|x 0 - y 0| + |α ^ 4 * x 3 - α ^ 4 * y 3|) := by
            refine mul_le_mul_of_nonneg_left
              (add_le_add (abs_tanh_sub_tanh_le _ _) (abs_tanh_sub_tanh_le _ _)) (abs_nonneg ω₀)
      _ = |ω₀| * (|x 0 - y 0| + α ^ 4 * |x 3 - y 3|) := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hpow4]
      _ ≤ |ω₀| * (‖x - y‖ + α ^ 4 * ‖x - y‖) := by
            gcongr <;> exact hcoord _
      _ ≤ |ω₀| * (2 + α ^ 4) * ‖x - y‖ := by
            have h12 : 1 + α ^ 4 ≤ 2 + α ^ 4 := by linarith
            calc
              |ω₀| * (‖x - y‖ + α ^ 4 * ‖x - y‖) = |ω₀| * (1 + α ^ 4) * ‖x - y‖ := by ring
              _ ≤ |ω₀| * (2 + α ^ 4) * ‖x - y‖ := by gcongr
  have h1 : |moogVCFOfAlpha ω₀ α x 1 - moogVCFOfAlpha ω₀ α y 1| ≤
      |ω₀| * (2 + α ^ 4) * ‖x - y‖ := by
    calc
      |moogVCFOfAlpha ω₀ α x 1 - moogVCFOfAlpha ω₀ α y 1|
          ≤ |ω₀| * (|x 1 - y 1| + |x 0 - y 0|) := hstep _ _ _ _
      _ ≤ |ω₀| * (‖x - y‖ + ‖x - y‖) := by gcongr <;> exact hcoord _
      _ = |ω₀| * 2 * ‖x - y‖ := by ring
      _ ≤ |ω₀| * (2 + α ^ 4) * ‖x - y‖ := by gcongr; linarith [show (0 : ℝ) ≤ α ^ 4 by positivity]
  have h2 : |moogVCFOfAlpha ω₀ α x 2 - moogVCFOfAlpha ω₀ α y 2| ≤
      |ω₀| * (2 + α ^ 4) * ‖x - y‖ := by
    calc
      |moogVCFOfAlpha ω₀ α x 2 - moogVCFOfAlpha ω₀ α y 2|
          ≤ |ω₀| * (|x 2 - y 2| + |x 1 - y 1|) := hstep _ _ _ _
      _ ≤ |ω₀| * (‖x - y‖ + ‖x - y‖) := by gcongr <;> exact hcoord _
      _ = |ω₀| * 2 * ‖x - y‖ := by ring
      _ ≤ |ω₀| * (2 + α ^ 4) * ‖x - y‖ := by gcongr; linarith [show (0 : ℝ) ≤ α ^ 4 by positivity]
  have h3 : |moogVCFOfAlpha ω₀ α x 3 - moogVCFOfAlpha ω₀ α y 3| ≤
      |ω₀| * (2 + α ^ 4) * ‖x - y‖ := by
    calc
      |moogVCFOfAlpha ω₀ α x 3 - moogVCFOfAlpha ω₀ α y 3|
          ≤ |ω₀| * (|x 3 - y 3| + |x 2 - y 2|) := hstep _ _ _ _
      _ ≤ |ω₀| * (‖x - y‖ + ‖x - y‖) := by gcongr <;> exact hcoord _
      _ = |ω₀| * 2 * ‖x - y‖ := by ring
      _ ≤ |ω₀| * (2 + α ^ 4) * ‖x - y‖ := by gcongr; linarith [show (0 : ℝ) ≤ α ^ 4 by positivity]
  let C : ℝ := |ω₀| * (2 + α ^ 4) * ‖x - y‖
  have hC : 0 ≤ C := by positivity
  have hall : ∀ i : Fin 4, ‖(moogVCFOfAlpha ω₀ α x - moogVCFOfAlpha ω₀ α y) i‖ ^ 2 ≤ C ^ 2 := by
    intro i
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    fin_cases i <;> assumption
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ i : Fin 4, ‖(moogVCFOfAlpha ω₀ α x - moogVCFOfAlpha ω₀ α y) i‖ ^ 2
        ≤ ∑ _i : Fin 4, C ^ 2 := Finset.sum_le_sum fun i _ ↦ hall i
    _ = 4 * C ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (↑(moogVCFLipConst ω₀ α) * ‖x - y‖) ^ 2 := by
        rw [moogVCFLipConst_def]
        dsimp [C]
        ring

/-- Global Lipschitz continuity of `Papers.arxiv_2104_04376.moogVCF ω₀ r` on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem lipschitzWith_moogVCF (ω₀ r : ℝ) :
    LipschitzWith (moogVCFLipConst ω₀ (moogAlpha r)) (moogVCF ω₀ r) :=
  lipschitzWith_moogVCFOfAlpha ω₀ (moogAlpha r)

/-- Canonical global flow `Flow ℝ (EuclideanSpace ℝ (Fin 4))` generated by
`Papers.arxiv_2104_04376.moogVCFOfAlpha`. -/
noncomputable def moogVCFFlowOfAlpha (ω₀ α : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 4)) :=
  TauCeti.flowOfLipschitz (moogVCFOfAlpha ω₀ α) (lipschitzWith_moogVCFOfAlpha ω₀ α)

/-- Definitional equation for `Papers.arxiv_2104_04376.moogVCFFlowOfAlpha`. -/
theorem moogVCFFlowOfAlpha_def (ω₀ α : ℝ) :
    moogVCFFlowOfAlpha ω₀ α =
      TauCeti.flowOfLipschitz (moogVCFOfAlpha ω₀ α) (lipschitzWith_moogVCFOfAlpha ω₀ α) := by
  rfl

/-- Canonical global flow `Flow ℝ (EuclideanSpace ℝ (Fin 4))` generated by
`Papers.arxiv_2104_04376.moogVCF`. -/
noncomputable def moogVCFFlow (ω₀ r : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 4)) :=
  moogVCFFlowOfAlpha ω₀ (moogAlpha r)

/-- Definitional equation for `Papers.arxiv_2104_04376.moogVCFFlow`. -/
theorem moogVCFFlow_def (ω₀ r : ℝ) :
    moogVCFFlow ω₀ r = moogVCFFlowOfAlpha ω₀ (moogAlpha r) := by rfl

/-- Every orbit of `Papers.arxiv_2104_04376.moogVCFFlowOfAlpha` solves the ODE `\dot{x} = f(x)`
everywhere on `ℝ`. -/
theorem hasDerivAt_moogVCFFlowOfAlpha (ω₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    HasDerivAt (fun s ↦ moogVCFFlowOfAlpha ω₀ α s x₀)
      (moogVCFOfAlpha ω₀ α (moogVCFFlowOfAlpha ω₀ α t x₀)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_moogVCFOfAlpha ω₀ α) x₀ t

/-- Every orbit of `Papers.arxiv_2104_04376.moogVCFFlow` solves `\dot{x} = moogVCF ω₀ r x`
everywhere on `ℝ`. -/
theorem hasDerivAt_moogVCFFlow (ω₀ r : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    HasDerivAt (fun s ↦ moogVCFFlow ω₀ r s x₀) (moogVCF ω₀ r (moogVCFFlow ω₀ r t x₀)) t :=
  hasDerivAt_moogVCFFlowOfAlpha ω₀ (moogAlpha r) x₀ t

/-- Every global solution of `\dot{x} = moogVCF ω₀ r x` coincides with the canonical flow orbit
through `x 0`. -/
theorem eq_moogVCFFlow_of_hasDerivAt {ω₀ r : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t, HasDerivAt x (moogVCF ω₀ r (x t)) t) (t : ℝ) :
    x t = moogVCFFlow ω₀ r t (x 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_moogVCF ω₀ r) hx t

/-- The origin `0` is an equilibrium of `Papers.arxiv_2104_04376.moogVCFFlow`. -/
@[simp]
theorem moogVCFFlow_zero_state (ω₀ r t : ℝ) : moogVCFFlow ω₀ r t 0 = 0 :=
  (TauCeti.forall_flowOfLipschitz_eq_self_iff (lipschitzWith_moogVCF ω₀ r) 0).2
    (moogVCF_zero ω₀ r) t

end VectorFieldAndFlow

/-! ### Lyapunov Conditions `(C1)`–`(C4)` -/

section LyapunovConditions

/-- Condition `(C1)`: `V 0 = 0`. -/
def IsLyapunovC1 {E : Type*} [Zero E] (V : E → ℝ) : Prop :=
  V 0 = 0

/-- Definitional equation for `Papers.arxiv_2104_04376.IsLyapunovC1`. -/
theorem isLyapunovC1_def {E : Type*} [Zero E] (V : E → ℝ) :
    IsLyapunovC1 V = (V 0 = 0) := by rfl

@[simp, grind =]
theorem isLyapunovC1_iff {E : Type*} [Zero E] {V : E → ℝ} :
    IsLyapunovC1 V ↔ V 0 = 0 := by rfl

/-- Condition `(C2)`: `V x > 0` for all `x ≠ 0`. -/
def IsLyapunovC2 {E : Type*} [Zero E] (V : E → ℝ) : Prop :=
  ∀ x : E, x ≠ 0 → 0 < V x

/-- Definitional equation for `Papers.arxiv_2104_04376.IsLyapunovC2`. -/
theorem isLyapunovC2_def {E : Type*} [Zero E] (V : E → ℝ) :
    IsLyapunovC2 V = (∀ x : E, x ≠ 0 → 0 < V x) := by rfl

@[simp, grind =]
theorem isLyapunovC2_iff {E : Type*} [Zero E] {V : E → ℝ} :
    IsLyapunovC2 V ↔ ∀ x : E, x ≠ 0 → 0 < V x := by rfl

/-- Condition `(C3)`: directional derivative `(fderiv ℝ V x) (f x) ≤ 0` for all `x ≠ 0`. -/
def IsLyapunovC3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (V : E → ℝ) : Prop :=
  ∀ x : E, x ≠ 0 → (fderiv ℝ V x) (f x) ≤ 0

/-- Definitional equation for `Papers.arxiv_2104_04376.IsLyapunovC3`. -/
theorem isLyapunovC3_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (V : E → ℝ) :
    IsLyapunovC3 f V = (∀ x : E, x ≠ 0 → (fderiv ℝ V x) (f x) ≤ 0) := by rfl

@[simp, grind =]
theorem isLyapunovC3_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {V : E → ℝ} :
    IsLyapunovC3 f V ↔ ∀ x : E, x ≠ 0 → (fderiv ℝ V x) (f x) ≤ 0 := by rfl

/-- Condition `(C3)'`: strict descent `(fderiv ℝ V x) (f x) < 0` for all `x ≠ 0`. -/
def IsLyapunovC3Prime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (V : E → ℝ) : Prop :=
  ∀ x : E, x ≠ 0 → (fderiv ℝ V x) (f x) < 0

/-- Definitional equation for `Papers.arxiv_2104_04376.IsLyapunovC3Prime`. -/
theorem isLyapunovC3Prime_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (V : E → ℝ) :
    IsLyapunovC3Prime f V = (∀ x : E, x ≠ 0 → (fderiv ℝ V x) (f x) < 0) := by rfl

@[simp, grind =]
theorem isLyapunovC3Prime_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {V : E → ℝ} :
    IsLyapunovC3Prime f V ↔ ∀ x : E, x ≠ 0 → (fderiv ℝ V x) (f x) < 0 := by rfl

/-- Strict Lyapunov descent `(C3)'` implies non-strict Lyapunov descent `(C3)`. -/
theorem IsLyapunovC3Prime.isLyapunovC3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {V : E → ℝ} (h : IsLyapunovC3Prime f V) : IsLyapunovC3 f V :=
  fun x hx ↦ (h x hx).le

/-- Condition `(C4)`: radial unboundedness, `V x → ∞` as `‖x‖ → ∞`. -/
def IsLyapunovC4 {E : Type*} [NormedAddCommGroup E] (V : E → ℝ) : Prop :=
  Tendsto V (Bornology.cobounded E) atTop

/-- Definitional equation for `Papers.arxiv_2104_04376.IsLyapunovC4`. -/
theorem isLyapunovC4_def {E : Type*} [NormedAddCommGroup E] (V : E → ℝ) :
    IsLyapunovC4 V = Tendsto V (Bornology.cobounded E) atTop := by rfl

@[simp, grind =]
theorem isLyapunovC4_iff {E : Type*} [NormedAddCommGroup E] {V : E → ℝ} :
    IsLyapunovC4 V ↔ Tendsto V (Bornology.cobounded E) atTop := by rfl

/-- Quantitative norm characterization of radial unboundedness `(C4)`. -/
theorem isLyapunovC4_iff_forall_exists_norm_le {E : Type*} [NormedAddCommGroup E] {V : E → ℝ} :
    IsLyapunovC4 V ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ V x := by
  rw [isLyapunovC4_iff, (Filter.hasBasis_cobounded_norm (E := E)).tendsto_iff atTop_basis]
  simp

/-- Every sublevel set `{x | V x ≤ c}` of a radially unbounded function `V` is bounded. -/
theorem IsLyapunovC4.isBounded_sublevel {E : Type*} [NormedAddCommGroup E]
    {V : E → ℝ} (hV : IsLyapunovC4 V) (c : ℝ) :
    Bornology.IsBounded {x : E | V x ≤ c} := by
  obtain ⟨R, hR⟩ := isLyapunovC4_iff_forall_exists_norm_le.mp hV (c + 1)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max R 0, fun x hx ↦ ?_⟩
  by_contra hnot
  have hRx : R ≤ ‖x‖ := le_trans (le_max_left R 0) (not_le.mp hnot).le
  have h1 : c + 1 ≤ V x := hR x hRx
  have h2 : V x ≤ c := hx
  linarith

end LyapunovConditions

end Papers.arxiv_2104_04376
