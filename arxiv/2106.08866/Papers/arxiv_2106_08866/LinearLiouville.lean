module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii V. Kurta, "A Liouville comparison
   principle for solutions of semilinear elliptic second-order partial differential
   inequalities", arXiv:2106.08866 (v1), https://arxiv.org/abs/2106.08866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08866.LiouvilleTheorems
public import Papers.arxiv_2106_08866.SharpSolutions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Linear Liouville Comparison Theorems (`Theorems 7--8`)

This module formalizes Theorems 7 and 8 (`q = 1`) of `arXiv:2106.08866v1` together with
a smooth uniformly elliptic counterexample documenting the typographical exponent `-2` printed on
the nonlinear difference integral in `(30)`.

## Main declarations

* `Papers.arxiv_2106_08866.theorem_7`: repaired Theorem 7 under strict inequality `v < u` a.e.
* `Papers.arxiv_2106_08866.theorem_7_density_zero`: sharp asymptotic density-zero theorem under
  the nonstrict inequality `u \ge v` a.e.
* `Papers.arxiv_2106_08866.theorem_8`: literal Theorem 8 (`n \ge 2`, `q = 1`, `\sigma > -2`,
  `u \ge v` a.e.) proved unconditionally via annular iteration and dominated convergence.
* `Papers.arxiv_2106_08866.caccioppoli_q_gt_zero_literal_counterexample`: smooth uniformly
  elliptic counterexample refuting the literal `(w + \varepsilon)^{-2}` exponent in `(30)`.

## Source correspondence

* `main.tex` (`arXiv:2106.08866v1`), Sections 2--3 (Theorems 7--8
  and their proofs).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2106_08866

/-! ### Theorems 7 and 8 (`q = 1`) -/

/-- **Theorem 7** (`\label{thm7}`, repaired with `v < u` a.e.): for `q = 1`, if
`\liminf_{R \to \infty} \mathrm{cap}_{L,2}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R;
\mathbb{R}^n) R^{-n} = 0`, then there is no entire solution `(u, v)` with `v < u` almost
everywhere (generalizing the paper's `n \ge 2` standing assumption to all `n : \mathbb{N}`). -/
theorem theorem_7 {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a)
    (hcap : Filter.liminf (fun R : ℝ ↦
      eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ *
        ENNReal.ofReal (R ^ (-(n : ℝ)))) Filter.atTop = 0)
    {u v : WLqLoc a ha 1} (hsol : IsEntireSolution a ha 1 u v)
    (huv : ∀ᵐ x ∂volume, v x < u x) : False := by
  let V₁ : ℝ := (volume (ball (0 : E n) 1)).toReal
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E n) zero_lt_one).ne' measure_ball_lt_top.ne
  have hV₁_eq : ENNReal.ofReal V₁ = volume (ball (0 : E n) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  let c : ℝ := V₁ * (2 : ℝ) ^ (-(n : ℝ))
  have hc_pos : 0 < c := by positivity
  have hlim_lt : Filter.liminf (fun R : ℝ ↦
      eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ *
        ENNReal.ofReal (R ^ (-(n : ℝ)))) Filter.atTop < ENNReal.ofReal (c / 8) := by
    rw [hcap]; exact ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨R_seq, _, _, hR_ge, hR_lt⟩ := exists_seq_lt_of_liminf_lt hlim_lt
  let R := R_seq 0
  have hR_pos : 0 < R := zero_lt_one.trans_le (hR_ge 0)
  have hfin := eCondenserCap_concentric_lt_top ha two_pos (half_pos hR_pos) (half_lt_self hR_pos)
  have hmeas := caccioppoli_q_eq_one_measure_of_ae_lt ha hsol huv hR_pos hfin
  have hmeas_mul : volume (ball (0 : E n) (R / 2)) * ENNReal.ofReal (R ^ (-(n : ℝ))) ≤
      4 * (eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ *
        ENNReal.ofReal (R ^ (-(n : ℝ)))) := by
    have h4 : ENNReal.ofReal
          (4 * condenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ) =
        (4 : ℝ≥0∞) * eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ := by
      rw [condenserCap_def, ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_toReal hfin.ne]
      norm_num
    rw [h4] at hmeas
    exact (mul_le_mul_of_nonneg_right hmeas bot_le).trans_eq (mul_assoc _ _ _)
  have hlhs :
      volume (ball (0 : E n) (R / 2)) * ENNReal.ofReal (R ^ (-(n : ℝ))) = ENNReal.ofReal c := by
    rw [Measure.addHaar_ball_of_pos volume (0 : E n) (half_pos hR_pos),
      finrank_euclideanSpace_fin, ← hV₁_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [c]
    rw [mul_comm ((R / 2) ^ n) V₁, mul_assoc V₁, mul_comm ((R / 2) ^ n) (R ^ (-(n : ℝ)))]
    congr 1
    rw [← Real.rpow_natCast (R / 2), Real.div_rpow hR_pos.le zero_le_two, div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two]
    calc R ^ (-(n : ℝ)) * (R ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ)))
        = (R ^ (-(n : ℝ)) * R ^ (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) := by ring
      _ = (2 : ℝ) ^ (-(n : ℝ)) := by
          rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hrhs : (4 : ℝ≥0∞) * (eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ *
      ENNReal.ofReal (R ^ (-(n : ℝ)))) < ENNReal.ofReal (c / 2) := by
    have h4eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have hlt : (eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ *
        ENNReal.ofReal (R ^ (-(n : ℝ)))) * 4 < ENNReal.ofReal (c / 8) * 4 :=
      ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) (hR_lt 0)
    rw [mul_comm _ (4 : ℝ≥0∞), mul_comm _ (4 : ℝ≥0∞)] at hlt
    refine hlt.trans_eq ?_
    rw [h4eq, ← ENNReal.ofReal_mul zero_le_four]; congr 1; ring
  have hcontr : ENNReal.ofReal c < ENNReal.ofReal (c / 2) := hlhs ▸ hmeas_mul.trans_lt hrhs
  linarith [(ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hcontr]

/-- Sharp density-zero consequence of Theorem 7 under the literal nonstrict hypothesis `u \ge v`
a.e.: `\liminf_{R \to \infty} \mathrm{vol}(\{x \in B_{R/2} \mid v(x) < u(x)\}) R^{-n} = 0`. -/
theorem theorem_7_density_zero {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a)
    (hcap : Filter.liminf (fun R : ℝ ↦
      eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ *
        ENNReal.ofReal (R ^ (-(n : ℝ)))) Filter.atTop = 0)
    {u v : WLqLoc a ha 1} (hsol : IsEntireSolution a ha 1 u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u) :
    Filter.liminf (fun R : ℝ ↦
      volume {x ∈ ball (0 : E n) (R / 2) | v x < u x} *
        ENNReal.ofReal (R ^ (-(n : ℝ)))) Filter.atTop = 0 := by
  refine le_antisymm ?_ bot_le
  have hle : ∀ᶠ R : ℝ in Filter.atTop,
      volume {x ∈ ball (0 : E n) (R / 2) | v x < u x} * ENNReal.ofReal (R ^ (-(n : ℝ))) ≤
        (4 : ℝ≥0∞) * (eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ *
          ENNReal.ofReal (R ^ (-(n : ℝ)))) := by
    refine eventually_atTop.2 ⟨1, fun R hR ↦ ?_⟩
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    have hfin := eCondenserCap_concentric_lt_top ha two_pos (half_pos hR_pos) (half_lt_self hR_pos)
    have hmeas := caccioppoli_q_eq_one_measure ha hsol huv hR_pos hfin
    rw [condenserCap_def, ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_toReal hfin.ne,
      show ENNReal.ofReal 4 = 4 by norm_num] at hmeas
    exact (mul_le_mul_of_nonneg_right hmeas bot_le).trans_eq (mul_assoc _ _ _)
  calc Filter.liminf (fun R : ℝ ↦
        volume {x ∈ ball (0 : E n) (R / 2) | v x < u x} *
          ENNReal.ofReal (R ^ (-(n : ℝ)))) Filter.atTop
      ≤ Filter.liminf (fun R : ℝ ↦
          (4 : ℝ≥0∞) * (eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ *
            ENNReal.ofReal (R ^ (-(n : ℝ))))) Filter.atTop :=
        Filter.liminf_le_liminf hle
    _ = (4 : ℝ≥0∞) * Filter.liminf (fun R : ℝ ↦
          eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ *
            ENNReal.ofReal (R ^ (-(n : ℝ)))) Filter.atTop :=
        ENNReal.liminf_const_mul_of_ne_top (by norm_num)
    _ = 0 := by rw [hcap, mul_zero]

private theorem shell_rpow_step_q1 {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {A σ R₀ R r₁ r₂ ν : ℝ} (hA : 0 < A) (hR₀ : R₀ ≤ 2 * R)
    (hbound : ∀ R' : ℝ, R₀ ≤ R' → ∀ x ∈ ball (0 : E n) R' \ ball (0 : E n) (R' / 2),
      ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 ≤ A * R' ^ (-2 * σ))
    (hr₁ : 0 < r₁) (hRr₁ : R ≤ r₁) (hr12 : r₁ < r₂) (hr₂R : r₂ ≤ 2 * R)
    (hνlo : (1 / 2 : ℝ) ≤ ν) (hνhi : ν < 1) {u v : WLqLoc a ha 1}
    (hsol : IsEntireSolution a ha 1 u v) (huv : (v : E n → ℝ) ≤ᵐ[volume] u) :
    ∫ x in ball (0 : E n) r₁, (max (u x - v x) 0) ^ (1 - ν) ≤
      (2 * (Real.sqrt A * (2 * R) ^ (-σ) * (n : ℝ)) / (r₂ - r₁) ^ 2) *
        ∫ x in ball (0 : E n) r₂ \ ball (0 : E n) r₁, (max (u x - v x) 0) ^ (1 - ν) := by
  have hφ := isCapAdmissible_radialShellCutoff (n := n) hr12
  have h2R_pos : 0 < 2 * R := by linarith
  let K : ℝ := Real.sqrt A * (2 * R) ^ (-σ) * (n : ℝ)
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h2R_pos.le _)) (Nat.cast_nonneg _)
  let Cwgf : ℝ := K * (r₂ - r₁)⁻¹ ^ 2
  have hCwgf0 : 0 ≤ Cwgf := by positivity
  have hν0 : 0 < ν := by linarith
  have h1ν0 : 0 < 1 - ν := by linarith
  have h1ν_le : 1 - ν ≤ max (1 : ℝ) 1 := by linarith [le_max_left (1 : ℝ) 1]
  let w (x : E n) : ℝ := max (u x - v x) 0
  let ε (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hε0 (m : ℕ) : 0 < ε m := by positivity
  have hεT : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstep_m (m : ℕ) :
      ∫ x, w x * (w x + ε m) ^ (-ν) * (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ) ≤
        (1 / ν) * Cwgf *
          ∫ x in ball (0 : E n) r₂ \ ball (0 : E n) r₁, (w x + ε m) ^ (1 - ν) := by
    have hE_int : Integrable (fun x ↦ wLqLocEnergyDensity (u - v) x *
        (w x + ε m) ^ (-ν - 1) * (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ)) volume :=
      integrable_mul_cap_rpow two_pos hφ
        (integrableOn_energyDensity_mul_shift u v (hε0 m) (by linarith) r₂)
    have hps_int : IntegrableOn (fun x ↦ (w x + ε m) ^ (1 - ν)) (ball (0 : E n) r₂) volume := by
      have hfin : Fact (volume (ball (0 : E n) r₂) < ⊤) := ⟨measure_ball_lt_top⟩
      refine (((integrableOn_posDiff_rpow u v h1ν0.le h1ν_le r₂).add
        (integrable_const ((ε m) ^ (1 - ν)))).const_mul (2 ^ (1 - ν))).mono'
        (aestronglyMeasurable_posDiff_add_rpow u v (ε m) (1 - ν)).restrict
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg
          (Real.rpow_nonneg (by linarith [le_max_right (u x - v x) 0, hε0 m]) _),
        Pi.add_apply]
      have hle2 : w x + ε m ≤ 2 * max (w x) (ε m) := by
        rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
      refine (Real.rpow_le_rpow
        (by linarith [le_max_right (u x - v x) 0, hε0 m]) hle2 h1ν0.le).trans ?_
      rw [Real.mul_rpow zero_le_two (le_max_of_le_right (hε0 m).le)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
      rcases le_total (w x) (ε m) with hwm | hwm
      · rw [max_eq_right hwm]; exact le_add_of_nonneg_left (Real.rpow_nonneg (le_max_right _ _) _)
      · rw [max_eq_left hwm]; exact le_add_of_nonneg_right (Real.rpow_nonneg (hε0 m).le _)
    have hwgf0 := weightedGradFun_zero_ae_compl_annulus a hr₁ hr12 hφ
    have hB_eq : (fun x ↦ ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 *
          (w x + ε m) ^ (1 - ν)) =ᵐ[volume]
        (ball (0 : E n) r₂ \ ball (0 : E n) r₁).indicator
          (fun x ↦ ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 * (w x + ε m) ^ (1 - ν)) :=
      hwgf0.mono fun x hx ↦ by
        dsimp only
        by_cases hm : x ∈ ball (0 : E n) r₂ \ ball (0 : E n) r₁
        · rw [indicator_of_mem hm]
        · rw [indicator_of_notMem hm, hx hm, norm_zero, sq, zero_mul, zero_mul]
    have hB_ann_int : IntegrableOn
        (fun x ↦ ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 * (w x + ε m) ^ (1 - ν))
        (ball (0 : E n) r₂ \ ball (0 : E n) r₁) volume := by
      refine ((hps_int.mono_set sdiff_subset).const_mul Cwgf).mono'
        (((aestronglyMeasurable_weightedGradFun ha (radialShellCutoff r₁ r₂)).norm.pow 2).mul
          (aestronglyMeasurable_posDiff_add_rpow u v (ε m) (1 - ν))).restrict ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball),
        ae_restrict_of_ae (norm_sq_wgf_radialShellCutoff_le ha hA hR₀ hbound hr₁ hRr₁
          hr12 hr₂R)] with x hxm hx
      have hps0 : 0 ≤ (w x + ε m) ^ (1 - ν) :=
        Real.rpow_nonneg (by linarith [le_max_right (u x - v x) 0, hε0 m]) _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hps0)]
      dsimp only [Cwgf, K]
      exact mul_le_mul_of_nonneg_right (hx hxm) hps0
    have hB_int : Integrable
        (fun x ↦ ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 * (w x + ε m) ^ (1 - ν))
        volume :=
      ((integrable_indicator_iff (measurableSet_ball.diff measurableSet_ball)).2 hB_ann_int).congr
        hB_eq.symm
    have hdom := (hE_int.const_mul ν).add (hB_int.const_mul (1 / ν))
    have hpt (x : E n) : |2 * (⟪wLqLocWeightedGrad (u - v) x,
          weightedGradFun a (radialShellCutoff r₁ r₂) x⟫_ℝ *
          (w x + ε m) ^ (-ν) * (radialShellCutoff r₁ r₂ x) ^ ((2 : ℝ) - 1))| ≤
        ν * (wLqLocEnergyDensity (u - v) x * (w x + ε m) ^ (-ν - 1) *
          (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ)) +
        (1 / ν) * (‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 *
          (w x + ε m) ^ (1 - ν)) := by
      have hwp : 0 < w x + ε m := by linarith [le_max_right (u x - v x) 0, hε0 m]
      have hφ1 : (radialShellCutoff r₁ r₂ x) ^ ((2 : ℝ) - 1) = radialShellCutoff r₁ r₂ x := by
        norm_num
      rw [hφ1, abs_mul, abs_of_nonneg zero_le_two, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hwp.le _), abs_of_nonneg (hφ.nonneg x)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (Real.rpow_nonneg hwp.le _))
        (hφ.nonneg x)) zero_le_two).trans ?_
      let X := ‖wLqLocWeightedGrad (u - v) x‖ * (w x + ε m) ^ ((-ν - 1) / 2) *
        radialShellCutoff r₁ r₂ x
      let Y := ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ * (w x + ε m) ^ ((1 - ν) / 2)
      have hX2 : X ^ 2 = wLqLocEnergyDensity (u - v) x * (w x + ε m) ^ (-ν - 1) *
          (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ) := by
        have hexpX : (-ν - 1) / 2 * ((2 : ℕ) : ℝ) = -ν - 1 := by simp
        dsimp only [X]
        rw [wLqLocEnergyDensity_def, mul_pow, mul_pow, ← Real.rpow_natCast ((w x + ε m) ^ _),
          ← Real.rpow_mul hwp.le, hexpX, ← Real.rpow_natCast (radialShellCutoff r₁ r₂ x) 2]
        simp only [Nat.cast_ofNat]
      have hY2 : Y ^ 2 =
          ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 * (w x + ε m) ^ (1 - ν) := by
        have hexpY : (1 - ν) / 2 * ((2 : ℕ) : ℝ) = 1 - ν := by simp
        dsimp only [Y]
        rw [mul_pow, ← Real.rpow_natCast ((w x + ε m) ^ _), ← Real.rpow_mul hwp.le, hexpY]
      have hXY : X * Y = ‖wLqLocWeightedGrad (u - v) x‖ *
          ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ *
          (w x + ε m) ^ (-ν) * radialShellCutoff r₁ r₂ x := by
        calc X * Y = (‖wLqLocWeightedGrad (u - v) x‖ *
              ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖) *
              ((w x + ε m) ^ ((-ν - 1) / 2) * (w x + ε m) ^ ((1 - ν) / 2)) *
              radialShellCutoff r₁ r₂ x := by
                dsimp only [X, Y]; ring
          _ = _ := by rw [← Real.rpow_add hwp, show (-ν - 1) / 2 + (1 - ν) / 2 = -ν by ring]
      have hid : (Real.sqrt ν * X - (1 / Real.sqrt ν) * Y) ^ 2 =
          ν * X ^ 2 - 2 * (X * Y) + (1 / ν) * Y ^ 2 := by
        field_simp [(Real.sqrt_pos.2 hν0).ne', hν0.ne']; rw [Real.sq_sqrt hν0.le]; ring
      have hsq := sq_nonneg (Real.sqrt ν * X - (1 / Real.sqrt ν) * Y)
      rw [hid, hX2, hY2, hXY] at hsq
      linarith
    have hrhs_meas : AEStronglyMeasurable (fun x ↦ 2 * (⟪wLqLocWeightedGrad (u - v) x,
        weightedGradFun a (radialShellCutoff r₁ r₂) x⟫_ℝ * (w x + ε m) ^ (-ν) *
        (radialShellCutoff r₁ r₂ x) ^ ((2 : ℝ) - 1))) volume :=
      aestronglyMeasurable_const.mul
        ((((aestronglyMeasurable_wLqLocWeightedGrad (u - v)).inner
          (aestronglyMeasurable_weightedGradFun ha (radialShellCutoff r₁ r₂))).mul
          (aestronglyMeasurable_posDiff_add_rpow u v (ε m) (-ν))).mul
          ((Real.continuous_rpow_const (by norm_num)).comp
            (continuous_of_isCapAdmissible_concentric hφ)).aestronglyMeasurable)
    have hrhs_le : 2 * ∫ x, ⟪wLqLocWeightedGrad (u - v) x,
          weightedGradFun a (radialShellCutoff r₁ r₂) x⟫_ℝ *
          (w x + ε m) ^ (-ν) * (radialShellCutoff r₁ r₂ x) ^ ((2 : ℝ) - 1) ≤
        ν * (∫ x, wLqLocEnergyDensity (u - v) x * (w x + ε m) ^ (-ν - 1) *
          (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ)) +
        (1 / ν) * ∫ x, ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 *
          (w x + ε m) ^ (1 - ν) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hE_int.const_mul ν) (hB_int.const_mul (1 / ν))]
      exact integral_mono (hdom.mono' hrhs_meas (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using hpt x)) hdom (fun x ↦ (le_abs_self _).trans (hpt x))
    have hcacc := lipschitz_caccioppoli_step ha one_pos hsol huv hν0.le le_rfl (hε0 m) hφ
    have hlin : ∫ x, w x * (w x + ε m) ^ (-ν) * (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ) =
        ∫ x, (signedRpow 1 (u x) - signedRpow 1 (v x)) * (w x + ε m) ^ (-ν) *
          (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ) :=
      integral_congr_ae (huv.mono fun x hx ↦ by
        simp only [signedRpow_one, w, max_eq_left (sub_nonneg.2 hx)])
    have hB_ann_le :
        ∫ x, ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 * (w x + ε m) ^ (1 - ν) ≤
          Cwgf * ∫ x in ball (0 : E n) r₂ \ ball (0 : E n) r₁, (w x + ε m) ^ (1 - ν) := by
      rw [← setIntegral_annulus_eq_integral (r := r₁) (R := r₂)
          (hwgf0.mono fun x hx hn ↦ by rw [hx hn, norm_zero, sq, zero_mul, zero_mul]),
        ← integral_const_mul]
      refine integral_mono_ae hB_ann_int ((hps_int.mono_set sdiff_subset).const_mul Cwgf) ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball),
        ae_restrict_of_ae (norm_sq_wgf_radialShellCutoff_le ha hA hR₀ hbound hr₁ hRr₁
          hr12 hr₂R)] with x hxm hx
      have hps0 : 0 ≤ (w x + ε m) ^ (1 - ν) :=
        Real.rpow_nonneg (by linarith [le_max_right (u x - v x) 0, hε0 m]) _
      dsimp only [Cwgf, K]
      exact mul_le_mul_of_nonneg_right (hx hxm) hps0
    rw [hlin]
    dsimp only [w] at hrhs_le hB_ann_le ⊢
    have hcomb := (add_le_add_iff_left (ν * ∫ x, wLqLocEnergyDensity (u - v) x *
      (max (u x - v x) 0 + ε m) ^ (-ν - 1) * radialShellCutoff r₁ r₂ x ^ (2 : ℝ))).1
        (hcacc.trans hrhs_le)
    calc ∫ x, (signedRpow 1 (u x) - signedRpow 1 (v x)) *
          (max (u x - v x) 0 + ε m) ^ (-ν) * radialShellCutoff r₁ r₂ x ^ (2 : ℝ)
        ≤ (1 / ν) * ∫ x, ‖weightedGradFun a (radialShellCutoff r₁ r₂) x‖ ^ 2 *
          (max (u x - v x) 0 + ε m) ^ (1 - ν) := hcomb
      _ ≤ (1 / ν) * (Cwgf *
          ∫ x in ball (0 : E n) r₂ \ ball (0 : E n) r₁, (max (u x - v x) 0 + ε m) ^ (1 - ν)) :=
          mul_le_mul_of_nonneg_left hB_ann_le (by positivity)
      _ = (1 / ν) * Cwgf *
          ∫ x in ball (0 : E n) r₂ \ ball (0 : E n) r₁, (max (u x - v x) 0 + ε m) ^ (1 - ν) := by
          ring
  have hlim_lhs : Tendsto (fun m ↦ ∫ x, w x * (w x + ε m) ^ (-ν) *
        (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ)) atTop
      (𝓝 (∫ x, w x ^ (1 - ν) * (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ))) := by
    have hdom_l : Integrable (fun x ↦ w x ^ (1 - ν) * (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ))
        volume :=
      integrable_mul_cap_rpow two_pos hφ (integrableOn_posDiff_rpow u v h1ν0.le h1ν_le r₂)
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ w x ^ (1 - ν) * (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ))
      (fun m ↦ (((aestronglyMeasurable_posDiff u v).mul
        (aestronglyMeasurable_posDiff_add_rpow u v (ε m) (-ν))).mul
        ((Real.continuous_rpow_const zero_le_two).comp
          (continuous_of_isCapAdmissible_concentric hφ)).aestronglyMeasurable)) hdom_l ?_ ?_
    · refine fun m ↦ Eventually.of_forall fun x ↦ ?_
      have hw0 : 0 ≤ w x := le_max_right _ _
      have hwp : 0 < w x + ε m := by linarith [hε0 m]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw0 (Real.rpow_nonneg hwp.le _))
        (Real.rpow_nonneg (hφ.nonneg x) _))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hφ.nonneg x) _)
      rcases eq_or_lt_of_le hw0 with h0 | hwpos
      · simp [← h0, Real.zero_rpow h1ν0.ne']
      · have h1 := Real.rpow_le_rpow_of_nonpos hwpos
          (show w x ≤ w x + ε m from by linarith [hε0 m]) (by linarith : -ν ≤ 0)
        calc w x * (w x + ε m) ^ (-ν)
            ≤ w x * w x ^ (-ν) := mul_le_mul_of_nonneg_left h1 hwpos.le
          _ = w x ^ (1 - ν) := by
              nth_rw 1 [← Real.rpow_one (w x)]
              rw [← Real.rpow_add hwpos, show (1 : ℝ) + -ν = 1 - ν by ring]
    · refine Eventually.of_forall fun x ↦ ?_
      rcases eq_or_lt_of_le (le_max_right (u x - v x) 0 : 0 ≤ w x) with h0 | hwpos
      · rw [show w x = 0 from h0.symm]
        simp only [zero_mul, Real.zero_rpow h1ν0.ne']
        exact tendsto_const_nhds
      · have hpt := (Real.continuousAt_rpow_const (w x + 0) (-ν)
          (Or.inl (by linarith))).tendsto.comp (tendsto_const_nhds.add hεT)
        rw [add_zero] at hpt
        have ht := ((tendsto_const_nhds (x := w x)).mul hpt).mul
          (tendsto_const_nhds (x := (radialShellCutoff r₁ r₂ x) ^ (2 : ℝ)))
        have hw1 : w x * w x ^ (-ν) = w x ^ (1 - ν) := by
          nth_rw 1 [← Real.rpow_one (w x)]
          rw [← Real.rpow_add hwpos, show (1 : ℝ) + -ν = 1 - ν by ring]
        simpa only [Function.comp_def, hw1] using ht
  have hlim_rhs :
      Tendsto (fun m ↦ ∫ x in ball (0 : E n) r₂ \ ball (0 : E n) r₁, (w x + ε m) ^ (1 - ν))
        atTop (𝓝 (∫ x in ball (0 : E n) r₂ \ ball (0 : E n) r₁, w x ^ (1 - ν))) := by
    have hdom_r : IntegrableOn (fun x ↦ (w x + 1) ^ (1 - ν)) (ball (0 : E n) r₂ \ ball (0 : E n) r₁)
        volume := by
      have hfin : Fact (volume (ball (0 : E n) r₂) < ⊤) := ⟨measure_ball_lt_top⟩
      refine (IntegrableOn.mono_set (((integrableOn_posDiff_rpow u v h1ν0.le h1ν_le r₂).add
        (integrable_const (1 : ℝ))).const_mul (2 ^ (1 - ν))) sdiff_subset).mono'
        (aestronglyMeasurable_posDiff_add_rpow u v 1 (1 - ν)).restrict
        (Eventually.of_forall fun x ↦ ?_)
      have hwp1 : 0 < w x + 1 := by linarith [le_max_right (u x - v x) 0]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hwp1.le _), Pi.add_apply]
      have hle2 : w x + 1 ≤ 2 * max (w x) 1 := by
        rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
      refine (Real.rpow_le_rpow hwp1.le hle2 h1ν0.le).trans ?_
      rw [Real.mul_rpow zero_le_two (le_max_of_le_right zero_le_one)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
      rcases le_total (w x) 1 with hw1 | hw1
      · rw [max_eq_right hw1, Real.one_rpow]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (le_max_right _ _) _)
      · rw [max_eq_left hw1]; exact le_add_of_nonneg_right (by norm_num)
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (w x + 1) ^ (1 - ν))
      (fun m ↦ (aestronglyMeasurable_posDiff_add_rpow u v (ε m) (1 - ν)).restrict) hdom_r ?_ ?_
    · refine fun m ↦ Eventually.of_forall fun x ↦ ?_
      have he1 : ε m ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [Real.norm_of_nonneg
        (Real.rpow_nonneg (by linarith [le_max_right (u x - v x) 0, hε0 m]) _)]
      exact Real.rpow_le_rpow
        (by linarith [le_max_right (u x - v x) 0, hε0 m]) (by linarith) h1ν0.le
    · refine Eventually.of_forall fun x ↦ ?_
      simpa only [Function.comp_def, add_zero] using
        ((Real.continuous_rpow_const h1ν0.le).continuousAt.tendsto.comp
          (tendsto_const_nhds.add hεT))
  have h1ν_bound := le_of_tendsto_of_tendsto hlim_lhs (tendsto_const_nhds.mul hlim_rhs)
    (Eventually.of_forall hstep_m)
  have hball_le := setIntegral_ball_le_mul_cap two_pos hφ
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (le_max_right _ _) _)
    (integrableOn_posDiff_rpow u v h1ν0.le h1ν_le r₂)
  have hν_coeff : 1 / ν * Cwgf ≤ 2 * K / (r₂ - r₁) ^ 2 := by
    have h12 : 1 / ν ≤ 2 := by
      rw [one_div, inv_le_comm₀ hν0 zero_lt_two]; linarith
    calc (1 / ν) * Cwgf ≤ 2 * Cwgf := mul_le_mul_of_nonneg_right h12 hCwgf0
      _ = 2 * K / (r₂ - r₁) ^ 2 := by dsimp only [Cwgf]; rw [inv_pow]; ring
  have hrhs_nn : 0 ≤ ∫ x in ball (0 : E n) r₂ \ ball (0 : E n) r₁, w x ^ (1 - ν) :=
    setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun x _ ↦
      Real.rpow_nonneg (le_max_right _ _) _
  exact (hball_le.trans h1ν_bound).trans (mul_le_mul_of_nonneg_right hν_coeff hrhs_nn)

private theorem shell_measure_step_q1 {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {A σ R₀ R r₁ r₂ : ℝ} (hA : 0 < A) (hR₀ : R₀ ≤ 2 * R)
    (hbound : ∀ R' : ℝ, R₀ ≤ R' → ∀ x ∈ ball (0 : E n) R' \ ball (0 : E n) (R' / 2),
      ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 ≤ A * R' ^ (-2 * σ))
    (hr₁ : 0 < r₁) (hRr₁ : R ≤ r₁) (hr12 : r₁ < r₂) (hr₂R : r₂ ≤ 2 * R)
    {u v : WLqLoc a ha 1} (hsol : IsEntireSolution a ha 1 u v) (huv : (v : E n → ℝ) ≤ᵐ[volume] u) :
    let S : Set (E n) := {x : E n | v x < u x}
    (volume (ball (0 : E n) r₁ ∩ S)).toReal ≤
      (2 * (Real.sqrt A * (2 * R) ^ (-σ) * (n : ℝ)) / (r₂ - r₁) ^ 2) *
        ((volume (ball (0 : E n) r₂ ∩ S)).toReal - (volume (ball (0 : E n) r₁ ∩ S)).toReal) := by
  intro S
  let w (x : E n) : ℝ := max (u x - v x) 0
  let α (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
  have hα_pos (k : ℕ) : 0 < α k := by positivity
  have hα_le1 (k : ℕ) : α k ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hαT : Tendsto α atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let u' : E n → ℝ := (aestronglyMeasurable_wLqLoc u).mk u
  let v' : E n → ℝ := (aestronglyMeasurable_wLqLoc v).mk v
  have hu' : (u : E n → ℝ) =ᵐ[volume] u' := (aestronglyMeasurable_wLqLoc u).ae_eq_mk
  have hv' : (v : E n → ℝ) =ᵐ[volume] v' := (aestronglyMeasurable_wLqLoc v).ae_eq_mk
  let S' : Set (E n) := {x : E n | v' x < u' x}
  have hS'_meas : MeasurableSet S' :=
    measurableSet_lt (aestronglyMeasurable_wLqLoc v).measurable_mk
      (aestronglyMeasurable_wLqLoc u).measurable_mk
  have hvol_eq (T : Set (E n)) : volume (T ∩ S) = volume (T ∩ S') :=
    measure_congr (ae_eq_set.2
      ⟨measure_mono_null (fun x ⟨⟨hxT, hs⟩, hns⟩ ↦ by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hns ⟨hxT, by simpa only [S, S', Set.mem_ofPred_eq, ← h.1, ← h.2] using hs⟩)
        (measure_union_null (ae_iff.1 hu') (ae_iff.1 hv')),
       measure_mono_null (fun x ⟨⟨hxT, hs⟩, hns⟩ ↦ by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hns ⟨hxT, by simpa only [S, S', Set.mem_ofPred_eq, h.1, h.2] using hs⟩)
        (measure_union_null (ae_iff.1 hu') (ae_iff.1 hv'))⟩)
  have hlim_set (T : Set (E n)) (hTr : T ⊆ ball (0 : E n) r₂) (hTvol : volume T < ⊤) :
      Tendsto (fun k ↦ ∫ x in T, w x ^ α k) atTop (𝓝 ((volume (T ∩ S)).toReal)) := by
    have hdom_w : IntegrableOn (fun x ↦ 1 + w x) T volume := by
      have hfin : Fact (volume T < ⊤) := ⟨hTvol⟩
      exact (integrable_const 1).add ((integrableOn_posDiff_rpow u v zero_le_one
        (le_max_left 1 1) r₂).mono_set hTr |>.congr (Eventually.of_forall fun _ ↦ Real.rpow_one _))
    have hS_ind_ae : S.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume] S'.indicator (fun _ ↦ (1 : ℝ)) :=
      hu'.mp (hv'.mono fun x hvx hux ↦ by
        by_cases hs : v x < u x
        · have hs' : v' x < u' x := by simpa only [← hux, ← hvx] using hs
          rw [indicator_of_mem hs, indicator_of_mem hs']
        · have hs' : ¬v' x < u' x := by simpa only [← hux, ← hvx] using hs
          rw [indicator_of_notMem hs, indicator_of_notMem hs'])
    have hlim_ind : Tendsto (fun k ↦ ∫ x in T, w x ^ α k) atTop
        (𝓝 (∫ x in T, S'.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ 1 + w x)
        (fun k ↦ ((aestronglyMeasurable_posDiff u v).aemeasurable.pow_const
          (α k)).aestronglyMeasurable.restrict)
        hdom_w (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
      · have hw0 : 0 ≤ w x := le_max_right _ _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hw0 _)]
        rcases le_or_gt (w x) 1 with hw1 | hw1
        · exact (Real.rpow_le_one hw0 hw1 (hα_pos k).le).trans (le_add_of_nonneg_right hw0)
        · exact ((Real.rpow_le_rpow_of_exponent_le hw1.le (hα_le1 k)).trans_eq
            (Real.rpow_one _)).trans (le_add_of_nonneg_left zero_le_one)
      · filter_upwards [ae_restrict_of_ae hS_ind_ae] with x hxs
        rw [← hxs]
        by_cases hxS : x ∈ S
        · have hwpos : 0 < w x := by simp only [w, lt_max_iff, sub_pos]; exact Or.inl hxS
          rw [indicator_of_mem hxS]
          have hexp : (fun k ↦ w x ^ α k) = fun k ↦ Real.exp (Real.log (w x) * α k) := by
            ext k; exact Real.rpow_def_of_pos hwpos _
          rw [hexp]
          have hmul := (tendsto_const_nhds (x := Real.log (w x))).mul hαT
          rw [mul_zero] at hmul
          simpa only [Function.comp_def, Real.exp_zero] using
            (Real.continuous_exp.tendsto 0).comp hmul
        · have hwx0 : w x = 0 := max_eq_right (sub_nonpos.2 (not_lt.1 hxS))
          rw [indicator_of_notMem hxS, hwx0]
          simpa only [Real.zero_rpow (hα_pos _).ne'] using tendsto_const_nhds (x := (0 : ℝ))
    have heq_ind : ∫ x in T, S'.indicator (fun _ ↦ (1 : ℝ)) x = (volume (T ∩ S)).toReal := by
      rw [setIntegral_indicator hS'_meas, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, hvol_eq]
    exact heq_ind ▸ hlim_ind
  have hstep_k (k : ℕ) :
      ∫ x in ball (0 : E n) r₁, w x ^ α k ≤
        (2 * (Real.sqrt A * (2 * R) ^ (-σ) * (n : ℝ)) / (r₂ - r₁) ^ 2) *
          ∫ x in ball (0 : E n) r₂ \ ball (0 : E n) r₁, w x ^ α k := by
    let ν := 1 - α k
    have h1ν : 1 - ν = α k := by dsimp only [ν]; ring
    have hνlo : (1 / 2 : ℝ) ≤ ν := by
      dsimp only [ν, α]
      have h12 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le zero_lt_two (by linarith)
      linarith
    have hνhi : ν < 1 := by dsimp only [ν]; linarith [hα_pos k]
    simpa only [h1ν] using
      shell_rpow_step_q1 ha hA hR₀ hbound hr₁ hRr₁ hr12 hr₂R hνlo hνhi hsol huv
  have hL := hlim_set (ball (0 : E n) r₁) (ball_subset_ball hr12.le) measure_ball_lt_top
  have hR := hlim_set (ball (0 : E n) r₂ \ ball (0 : E n) r₁) sdiff_subset
    (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top)
  have hvol_diff : (volume ((ball (0 : E n) r₂ \ ball (0 : E n) r₁) ∩ S)).toReal =
      (volume (ball (0 : E n) r₂ ∩ S)).toReal - (volume (ball (0 : E n) r₁ ∩ S)).toReal := by
    rw [hvol_eq, hvol_eq, hvol_eq]
    have hunion : (ball (0 : E n) r₁ ∩ S') ∪ ((ball (0 : E n) r₂ \ ball (0 : E n) r₁) ∩ S') =
        ball (0 : E n) r₂ ∩ S' := by
      ext x; constructor
      · rintro (⟨hx, hs⟩ | ⟨⟨hx, _⟩, hs⟩)
        · exact ⟨ball_subset_ball hr12.le hx, hs⟩
        · exact ⟨hx, hs⟩
      · rintro ⟨hx, hs⟩
        by_cases h1 : x ∈ ball (0 : E n) r₁
        · exact Or.inl ⟨h1, hs⟩
        · exact Or.inr ⟨⟨hx, h1⟩, hs⟩
    have hdisj : Disjoint (ball (0 : E n) r₁ ∩ S') ((ball (0 : E n) r₂ \ ball (0 : E n) r₁) ∩ S') :=
      disjoint_left.2 fun _ ⟨h1, _⟩ ⟨⟨_, h2⟩, _⟩ ↦ h2 h1
    have hm2 : MeasurableSet ((ball (0 : E n) r₂ \ ball (0 : E n) r₁) ∩ S') :=
      (measurableSet_ball.diff measurableSet_ball).inter hS'_meas
    have hadd : volume (ball (0 : E n) r₂ ∩ S') =
        volume (ball (0 : E n) r₁ ∩ S') +
          volume ((ball (0 : E n) r₂ \ ball (0 : E n) r₁) ∩ S') := by
      rw [← hunion]; exact measure_union hdisj hm2
    have hf1 : volume (ball (0 : E n) r₁ ∩ S') < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top
    have hf2 : volume ((ball (0 : E n) r₂ \ ball (0 : E n) r₁) ∩ S') < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_left)
        (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top)
    rw [hadd, ENNReal.toReal_add hf1.ne hf2.ne]
    ring
  rw [← hvol_diff]
  exact le_of_tendsto_of_tendsto hL (tendsto_const_nhds.mul hR) (Eventually.of_forall hstep_k)

/-- **Theorem 8** (`\label{thm8}`): for `n \ge 2`, `q = 1`, and coefficients satisfying `(11)`
with `A > 0` and `\sigma > -2`, every entire solution `(u, v)` of `Lu + u \le Lv + v` satisfying
`u \ge v` a.e. obeys `u = v` a.e. -/
theorem theorem_8 {n : ℕ} (hn : 2 ≤ n) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {A σ : ℝ} (hA : 0 < A)
    (hdec : HasCoeffDecay a A σ) (hσ : -2 < σ)
    {u v : WLqLoc a ha 1} (hsol : IsEntireSolution a ha 1 u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u) :
    (u : E n → ℝ) =ᵐ[volume] v := by
  by_contra hne
  let S : Set (E n) := {x : E n | v x < u x}
  let V (r : ℝ) : ℝ := (volume (ball (0 : E n) r ∩ S)).toReal
  have hS_pos : ∃ Rstar : ℝ, 0 < Rstar ∧ 0 < V Rstar := by
    by_contra hnone
    push Not at hnone
    have hnull_k (k : ℕ) : volume (ball (0 : E n) ((k : ℝ) + 1) ∩ S) = 0 := by
      have h0 : V ((k : ℝ) + 1) = 0 :=
        le_antisymm (hnone ((k : ℝ) + 1) (by positivity)) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _ |>.1 h0).resolve_right
        (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne
    have hS_sub : S ⊆ ⋃ k : ℕ, ball (0 : E n) ((k : ℝ) + 1) ∩ S := fun x hx ↦
      mem_iUnion.2 ⟨Nat.floor ‖x‖, ⟨mem_ball_zero_iff.2 (Nat.lt_floor_add_one ‖x‖), hx⟩⟩
    have hS0 : volume S = 0 := measure_mono_null hS_sub (measure_iUnion_null hnull_k)
    have hule : (u : E n → ℝ) ≤ᵐ[volume] v := by
      rw [EventuallyLE, ae_iff]
      convert hS0 using 2
      ext x; simp [S]
    exact hne (huv.mp (hule.mono fun _ h1 h2 ↦ le_antisymm h1 h2))
  obtain ⟨Rstar, hRstar, hVRstar⟩ := hS_pos
  have hV_mono : Monotone V := fun r₁ r₂ hle ↦ ENNReal.toReal_mono
    (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne
    (measure_mono (inter_subset_inter_left S (ball_subset_ball hle)))
  obtain ⟨R₀, hR₀, hbound⟩ := hdec
  let M₀ : ℝ := 2 * (Real.sqrt A * (2 : ℝ) ^ (-σ) * (n : ℝ))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM₀_pos : 0 < M₀ := by positivity
  let α : ℝ := (σ + 2) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let V₁ : ℝ := (volume (ball (0 : E n) 1)).toReal
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E n) zero_lt_one).ne' measure_ball_lt_top.ne
  let c : ℝ := Real.log 2 / (2 * Real.sqrt M₀)
  have hc_pos : 0 < c := div_pos (Real.log_pos one_lt_two) (by positivity)
  let C_rhs : ℝ := (2 : ℝ) ^ n * V₁ / V Rstar
  have hC_rhs_pos : 0 < C_rhs := by positivity
  let m : ℕ := Nat.ceil ((n : ℝ) / α) + 1
  have hm_gt : (n : ℝ) < (m : ℝ) * α := by
    have hm1 : (n : ℝ) / α + 1 ≤ m := by
      have hceil : (n : ℝ) / α ≤ Nat.ceil ((n : ℝ) / α) := Nat.le_ceil _
      push_cast [m]; linarith
    calc (n : ℝ) = ((n : ℝ) / α) * α := by field_simp [hα_pos.ne']
      _ < ((n : ℝ) / α + 1) * α := mul_lt_mul_of_pos_right (lt_add_one _) hα_pos
      _ ≤ (m : ℝ) * α := mul_le_mul_of_nonneg_right hm1 hα_pos.le
  have hexp_gap : 0 < (m : ℝ) * α - n := sub_pos.2 hm_gt
  let Kbig : ℝ := C_rhs * (Nat.factorial m : ℝ) / c ^ m + 1
  let R : ℝ := max (max (R₀ / 2) (max Rstar 1))
    (max ((2 * Real.sqrt M₀) ^ (1 / α)) (Kbig ^ (1 / ((m : ℝ) * α - n))))
  have hR_ge1 : 1 ≤ R :=
    (le_max_right Rstar 1).trans ((le_max_right (R₀ / 2) _).trans (le_max_left _ _))
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hR₀_le : R₀ ≤ 2 * R := by
    have h : R₀ / 2 ≤ R := (le_max_left (R₀ / 2) (max Rstar 1)).trans (le_max_left _ _)
    linarith
  have hRstar_le : Rstar ≤ R :=
    (le_max_left Rstar 1).trans ((le_max_right (R₀ / 2) _).trans (le_max_left _ _))
  have hR_half_ge2 : 2 ≤ R ^ α / Real.sqrt M₀ := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hM₀_pos)]
    have hpow : ((2 * Real.sqrt M₀) ^ (1 / α)) ^ α ≤ R ^ α :=
      Real.rpow_le_rpow (by positivity)
        ((le_max_left ((2 * Real.sqrt M₀) ^ (1 / α)) _).trans (le_max_right _ _)) hα_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hpow
    exact hpow
  let N : ℕ := Nat.floor (R ^ α / Real.sqrt M₀)
  have hN2 : 2 ≤ N := Nat.le_floor hR_half_ge2
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_le : (N : ℝ) ≤ R ^ α / Real.sqrt M₀ := Nat.floor_le (by positivity)
  have hN_ge : R ^ α / (2 * Real.sqrt M₀) ≤ (N : ℝ) := by
    have hlt : R ^ α / Real.sqrt M₀ - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    have h1 : 1 ≤ R ^ α / (2 * Real.sqrt M₀) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (Real.sqrt_pos.2 hM₀_pos)] at hR_half_ge2
      linarith
    have hsub : R ^ α / (2 * Real.sqrt M₀) =
        R ^ α / Real.sqrt M₀ - R ^ α / (2 * Real.sqrt M₀) := by ring
    dsimp only [N] at hlt ⊢
    linarith
  let rad (k : ℕ) : ℝ := R + (k : ℝ) * (R / N)
  have hM_mul_eq : 2 * (Real.sqrt A * (2 * R) ^ (-σ) * (n : ℝ)) = M₀ * R ^ (-σ) := by
    rw [Real.mul_rpow zero_le_two hR_pos.le]; dsimp only [M₀]; ring
  have hshell_le : M₀ * R ^ (-σ) / (R / N) ^ 2 ≤ 1 := by
    have hNsq : (N : ℝ) ^ 2 ≤ (R ^ α) ^ 2 / M₀ := by
      have h1 := pow_le_pow_left₀ hN_pos.le hN_le 2
      rwa [div_pow, Real.sq_sqrt hM₀_pos.le] at h1
    have hRa2 : (R ^ α) ^ 2 = R ^ (σ + 2) := by
      rw [← Real.rpow_natCast (R ^ α), ← Real.rpow_mul hR_pos.le]
      congr 1; dsimp only [α]; norm_num
    rw [hRa2] at hNsq
    have hprod : M₀ * (N : ℝ) ^ 2 ≤ R ^ (σ + 2) :=
      mul_comm M₀ ((N : ℝ) ^ 2) ▸ (le_div_iff₀ hM₀_pos).1 hNsq
    have hid : M₀ * R ^ (-σ) / (R / N) ^ 2 = (M₀ * (N : ℝ) ^ 2) / R ^ (σ + 2) := by
      have hsub : R ^ (-σ) / R ^ 2 = (R ^ (σ + 2))⁻¹ := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_sub hR_pos, ← Real.rpow_neg hR_pos.le]
        congr 1; norm_num; ring
      rw [div_pow, div_div_eq_mul_div]
      calc M₀ * R ^ (-σ) * (N : ℝ) ^ 2 / R ^ 2
          = M₀ * (N : ℝ) ^ 2 * (R ^ (-σ) / R ^ 2) := by ring
        _ = M₀ * (N : ℝ) ^ 2 * (R ^ (σ + 2))⁻¹ := by rw [hsub]
        _ = M₀ * (N : ℝ) ^ 2 / R ^ (σ + 2) := by ring
    rw [hid]
    exact (div_le_one (Real.rpow_pos_of_pos hR_pos _)).2 hprod
  have hdoubling : ∀ k ≤ N, (2 : ℝ) ^ k * V R ≤ V (rad k) := by
    intro k hk
    induction k with
    | zero => simp [rad]
    | succ k ih =>
      have hkN : k < N := hk
      have hkr : R ≤ rad k := by
        dsimp only [rad]
        linarith [mul_nonneg (Nat.cast_nonneg k) (div_nonneg hR_pos.le hN_pos.le)]
      have hrad_lt : rad k < rad (k + 1) := by
        dsimp only [rad]; push_cast; linarith [div_pos hR_pos hN_pos]
      have hrad_hi : rad (k + 1) ≤ 2 * R := by
        dsimp only [rad]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
        calc R + ((k + 1 : ℕ) : ℝ) * (R / N)
            ≤ R + (N : ℝ) * (R / N) := by gcongr
          _ = 2 * R := by field_simp [hN_pos.ne']; ring
      have hdiff_rad : rad (k + 1) - rad k = R / N := by
        dsimp only [rad]; push_cast; ring
      have hst := shell_measure_step_q1 ha hA hR₀_le hbound (hR_pos.trans_le hkr) hkr hrad_lt
        hrad_hi hsol huv
      change V (rad k) ≤
          (2 * (Real.sqrt A * (2 * R) ^ (-σ) * (n : ℝ)) / (rad (k + 1) - rad k) ^ 2) *
            (V (rad (k + 1)) - V (rad k)) at hst
      rw [hM_mul_eq, hdiff_rad] at hst
      have hV0 : 0 ≤ V (rad (k + 1)) - V (rad k) := sub_nonneg.2 (hV_mono hrad_lt.le)
      have h2le : 2 * V (rad k) ≤ V (rad (k + 1)) := by
        have h1 : V (rad k) ≤ 1 * (V (rad (k + 1)) - V (rad k)) :=
          hst.trans (mul_le_mul_of_nonneg_right hshell_le hV0)
        linarith
      calc (2 : ℝ) ^ (k + 1) * V R = 2 * ((2 : ℝ) ^ k * V R) := by ring
        _ ≤ 2 * V (rad k) := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) zero_le_two
        _ ≤ V (rad (k + 1)) := h2le
  have hrad_N : rad N = 2 * R := by dsimp only [rad]; field_simp [hN_pos.ne']; ring
  have hV2R_lo : (2 : ℝ) ^ N * V Rstar ≤ V (2 * R) :=
    (mul_le_mul_of_nonneg_left (hV_mono hRstar_le) (by positivity)).trans
      (hrad_N ▸ hdoubling N le_rfl)
  have hV2R_hi : V (2 * R) ≤ (2 : ℝ) ^ n * V₁ * R ^ n := by
    have hsub_vol : volume (ball (0 : E n) (2 * R) ∩ S) ≤ volume (ball (0 : E n) (2 * R)) :=
      measure_mono inter_subset_left
    have hto := ENNReal.toReal_mono measure_ball_lt_top.ne hsub_vol
    rw [Measure.addHaar_ball_of_pos volume (0 : E n) (by linarith),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      mul_pow] at hto
    exact hto.trans_eq (by ring)
  have h2N_le : (2 : ℝ) ^ N ≤ C_rhs * R ^ n := by
    have h1 := hV2R_lo.trans hV2R_hi
    calc (2 : ℝ) ^ N = ((2 : ℝ) ^ N * V Rstar) / V Rstar := by field_simp [hVRstar.ne']
      _ ≤ ((2 : ℝ) ^ n * V₁ * R ^ n) / V Rstar := div_le_div_of_nonneg_right h1 hVRstar.le
      _ = C_rhs * R ^ n := by dsimp only [C_rhs]; ring
  have hexp_le_2N : Real.exp (c * R ^ α) ≤ (2 : ℝ) ^ N := by
    have hexp_eq : Real.exp (c * R ^ α) = (2 : ℝ) ^ (R ^ α / (2 * Real.sqrt M₀)) := by
      rw [Real.rpow_def_of_pos two_pos]; congr 1; dsimp only [c]; ring
    rw [hexp_eq, ← Real.rpow_natCast (2 : ℝ) N]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hN_ge
  have hpoly_le : (c * R ^ α) ^ m / (Nat.factorial m : ℝ) ≤ C_rhs * R ^ n :=
    (Real.pow_div_factorial_le_exp (c * R ^ α)
      (mul_nonneg hc_pos.le (Real.rpow_nonneg hR_pos.le α)) m).trans
      (hexp_le_2N.trans h2N_le)
  have hgap_le : R ^ ((m : ℝ) * α - n) ≤ C_rhs * (Nat.factorial m : ℝ) / c ^ m := by
    have hpow_eq : (R ^ α) ^ m / R ^ n = R ^ ((m : ℝ) * α - n) := by
      rw [← Real.rpow_natCast (R ^ α) m, ← Real.rpow_natCast R n, ← Real.rpow_mul hR_pos.le,
        ← Real.rpow_sub hR_pos, mul_comm α (m : ℝ)]
    have hfac_pos : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
    have hRn : 0 < R ^ n := pow_pos hR_pos n
    have h1 : c ^ m * ((R ^ α) ^ m / (Nat.factorial m : ℝ)) ≤ C_rhs * R ^ n := by
      simpa only [mul_pow, mul_div_assoc] using hpoly_le
    have h2 : c ^ m * R ^ ((m : ℝ) * α - n) ≤ C_rhs * (Nat.factorial m : ℝ) := by
      rw [← hpow_eq]
      calc c ^ m * ((R ^ α) ^ m / R ^ n)
          = (c ^ m * ((R ^ α) ^ m / (Nat.factorial m : ℝ))) / R ^ n *
              (Nat.factorial m : ℝ) := by field_simp [hfac_pos.ne', hRn.ne']
        _ ≤ (C_rhs * R ^ n) / R ^ n * (Nat.factorial m : ℝ) := by gcongr
        _ = C_rhs * (Nat.factorial m : ℝ) := by field_simp [hRn.ne']
    exact (le_div_iff₀ (pow_pos hc_pos m)).2 (by linarith)
  have hR_gap : Kbig ≤ R ^ ((m : ℝ) * α - n) := by
    have hbase : Kbig ^ (1 / ((m : ℝ) * α - n)) ≤ R :=
      (le_max_right ((2 * Real.sqrt M₀) ^ (1 / α)) _).trans (le_max_right _ _)
    have hpow := Real.rpow_le_rpow (by positivity) hbase hexp_gap.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_gap.ne', Real.rpow_one] at hpow
  linarith

/-! ### Compiling counterexample for the literal `(w + ε)^{-2}` typo in `(30)` -/

/-- Compiling counterexample on smooth uniformly elliptic coefficients (`n = 2`, `q = 1`,
`a = weightCoeff (-4)`) showing that the literal `(30)` inequality with exponent `-2`
on `(w + \varepsilon)^{-2}` fails as `\varepsilon = \delta \to 0^+`. -/
theorem caccioppoli_q_gt_zero_literal_counterexample :
    ∃ (a : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (ha : IsNonnegEllipticCoeff a)
      (u v : WLqLoc a ha 1) (R ε : ℝ),
      0 < R ∧ 0 < ε ∧ IsEntireSolution a ha 1 u v ∧
      (∀ x : E 2, v x < u x) ∧
      eCondenserCap a 2 (closedBall (0 : E 2) (R / 2)) (ball (0 : E 2) R)ᶜ < ⊤ ∧
      2 * (∫ x in ball (0 : E 2) R \ ball (0 : E 2) (R / 2),
          wLqLocEnergyDensity (u - v) x * (max (u x - v x) 0 + ε) ^ (-2 : ℝ)) ^ (1 / 2 : ℝ) *
        (condenserCap a 2 (closedBall (0 : E 2) (R / 2)) (ball (0 : E 2) R)ᶜ) ^ (1 / 2 : ℝ) <
        ∫ x in ball (0 : E 2) (R / 2),
          (signedRpow 1 (u x) - signedRpow 1 (v x)) * (max (u x - v x) 0 + ε) ^ (-2 : ℝ) := by
  let a : E 2 → Matrix (Fin 2) (Fin 2) ℝ := weightCoeff (n := 2) (-4)
  let ha : IsNonnegEllipticCoeff a := isNonnegEllipticCoeff_weightCoeff 2 (-4)
  let u₀ : E 2 → ℝ := radialPow (-2⁻¹ : ℝ)
  have hu₀_cd : ContDiff ℝ ∞ u₀ := contDiff_radialPow (-2⁻¹ : ℝ)
  have hsol_base : ∀ x : E 2, weightedLaplacian (-4) u₀ x + u₀ x ≤ 0 := by
    have hμ : (-4 : ℝ) ≤ -2 - 1 / (2 : ℝ) ∧ 1 / (2 * (2 : ℝ)) ≤ (1 / 2 : ℝ) ∧
        (1 / 2 : ℝ) ≤ -(-4 + 2) / 2 := by norm_num
    simpa [u₀] using example7_ineq (n := 2) le_rfl (σ := -4) (μ := 1 / 2) (by norm_num) (Or.inl hμ)
  let Q₁ : Opens (E 2) := ⟨ball (0 : E 2) 3, isOpen_ball⟩
  have hcQ : IsPreconnected (Q₁ : Set (E 2)) := (convex_ball 0 3).isPreconnected
  have hbQ : Bornology.IsBounded (Q₁ : Set (E 2)) := isBounded_ball
  have hnQ : (Q₁ : Set (E 2)).Nonempty := ⟨0, mem_ball_self (by norm_num)⟩
  have hK : IsCompact (closedBall (0 : E 2) 2) := isCompact_closedBall 0 2
  obtain ⟨Ma, hMa⟩ := ha.locallyBounded (closedBall 0 2) hK
  obtain ⟨Du, hDu⟩ := hK.exists_bound_of_continuousOn
    (hu₀_cd.continuous_fderiv (by simp)).continuousOn
  let E_max : ℝ := (2 : ℝ) ^ 2 * max Ma 0 * max Du 0 ^ 2
  have hE_max0 : 0 ≤ E_max := by positivity
  have hcap_fin : eCondenserCap a 2 (closedBall (0 : E 2) 1) (ball (0 : E 2) 2)ᶜ < ⊤ :=
    eCondenserCap_concentric_lt_top ha two_pos one_pos one_lt_two
  let C_cap : ℝ := condenserCap a 2 (closedBall (0 : E 2) 1) (ball (0 : E 2) 2)ᶜ
  have hC_cap0 : 0 ≤ C_cap := condenserCap_nonneg _ _ _ _
  have hvol1_pos : 0 < (volume (ball (0 : E 2) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E 2) zero_lt_one).ne' measure_ball_lt_top.ne
  have hvol2_pos : 0 ≤ (volume (ball (0 : E 2) 2)).toReal := ENNReal.toReal_nonneg
  let L_ub : ℝ :=
    2 * (E_max * (volume (ball (0 : E 2) 2)).toReal) ^ (1 / 2 : ℝ) * C_cap ^ (1 / 2 : ℝ)
  have hL_ub0 : 0 ≤ L_ub := by positivity
  let c₀ : ℝ := (Real.sqrt 2)⁻¹ / 4 * (volume (ball (0 : E 2) 1)).toReal
  have hc₀_pos : 0 < c₀ := by positivity
  let δ : ℝ := c₀ / (L_ub + 1)
  have hδ_pos : 0 < δ := by positivity
  let f : E 2 → ℝ := fun x ↦ δ * u₀ x
  have hf_cd : ContDiff ℝ ∞ f := contDiff_const.mul hu₀_cd
  let u : WLqLoc a ha 1 := WLqLoc.ofContDiff ha 1 f hf_cd
  refine ⟨a, ha, u, 0, 2, δ, two_pos, hδ_pos, ?_, ?_, ?_, ?_⟩
  · have h0_eq : (0 : WLqLoc a ha 1) = WLqLoc.ofContDiff ha 1 (fun _ ↦ 0) contDiff_const := by
      refine WLqLoc.ext (fun _ ↦ rfl) fun Q hc hb hn ↦ ?_
      apply WLq.ext <;> apply Lp.ext
      · have h0 : ((0 : WLqLoc a ha 1).localRep Q hc hb hn) = 0 := rfl
        rw [h0, map_zero]
        filter_upwards [Lp.coeFn_zero ℝ (qHatENN 1) (volume.restrict (Q : Set (E 2))),
          WLq.val_ofContDiff_ae ha 1 hb (fun _ ↦ 0) contDiff_const] with x h1 h2
        change ((0 : Lp ℝ (qHatENN 1) (volume.restrict (Q : Set (E 2)))) : E 2 → ℝ) x =
          ((WLq.val (WLq.ofContDiff ha 1 hb (fun _ ↦ 0) contDiff_const) : E 2 → ℝ)) x
        rw [h1, h2]; rfl
      · have h0 : ((0 : WLqLoc a ha 1).localRep Q hc hb hn) = 0 := rfl
        rw [h0, map_zero]
        filter_upwards [Lp.coeFn_zero (E 2) 2 (volume.restrict (Q : Set (E 2))),
          WLq.weightedGrad_ofContDiff_ae ha 1 hb (fun _ ↦ 0) contDiff_const] with x h1 h2
        change ((0 : Lp (E 2) 2 (volume.restrict (Q : Set (E 2)))) : E 2 → E 2) x =
          ((WLq.weightedGrad (WLq.ofContDiff ha 1 hb (fun _ ↦ 0) contDiff_const) : E 2 → E 2)) x
        rw [h1, h2, weightedGradFun_const]; rfl
    rw [h0_eq]
    refine isEntireSolution_of_weightedLaplacian_le (-4) 1 zero_lt_one f (fun _ ↦ 0) hf_cd
      contDiff_const fun x ↦ ?_
    have hzero : weightedLaplacian (-4) (fun _ : E 2 ↦ (0 : ℝ)) x + signedRpow 1 0 = 0 := by
      simp [weightedLaplacian_def]
    rw [hzero, signedRpow_one]
    calc weightedLaplacian (-4) f x + f x
        = δ * (weightedLaplacian (-4) u₀ x + u₀ x) := by
          rw [weightedLaplacian_const_mul (-4) δ (hu₀_cd.of_le (by norm_num)) x]
          dsimp only [f]; ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (hsol_base x)
  · intro x
    simp only [u, f, u₀, WLqLoc.coe_ofContDiff, WLqLoc.coe_zero, Pi.zero_apply]
    exact mul_pos hδ_pos (radialPow_pos (-2⁻¹ : ℝ) x)
  · simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hcap_fin
  · rw [show (2 : ℝ) / 2 = 1 by norm_num]
    have h_en_ae :
        (fun x ↦ wLqLocEnergyDensity (u - 0) x *
          (max (u x - (0 : WLqLoc a ha 1) x) 0 + δ) ^ (-2 : ℝ))
        =ᵐ[volume.restrict (ball (0 : E 2) 2)]
        fun x ↦ energyDensity a u₀ x * (u₀ x + 1) ^ (-2 : ℝ) := by
      rw [sub_zero]
      have hsubQ : ball (0 : E 2) 2 ⊆ (Q₁ : Set (E 2)) := ball_subset_ball (by norm_num)
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hsubQ)
          (wLqLocWeightedGrad_ae_eq u hcQ hbQ hnQ),
        ae_mono (Measure.restrict_mono_set volume hsubQ)
          (WLq.weightedGrad_ofContDiff_ae ha 1 hbQ f hf_cd),
        ae_restrict_of_ae (norm_sq_toEuclideanCLM_sqrtCoeff_ae ha)] with x h1 h2 hsq
      have hrep : u.localRep Q₁ hcQ hbQ hnQ = WLq.ofContDiff ha 1 hbQ f hf_cd := rfl
      rw [hrep] at h1
      change wLqLocWeightedGrad u x =
        (WLq.weightedGrad (WLq.ofContDiff ha 1 hbQ f hf_cd) : E 2 → E 2) x at h1
      change (WLq.weightedGrad (WLq.ofContDiff ha 1 hbQ f hf_cd) : E 2 → E 2) x =
        weightedGradFun a f x at h2
      have hwg_eq : wLqLocEnergyDensity u x = energyDensity a f x := by
        rw [wLqLocEnergyDensity_def, h1, h2, weightedGradFun_def, hsq, energyDensity_def]; rfl
      have hfd_f : ∀ i : Fin 2, fderiv ℝ f x (EuclideanSpace.single i 1) =
          δ * fderiv ℝ u₀ x (EuclideanSpace.single i 1) := fun i ↦ by
        change fderiv ℝ (fun y ↦ δ * u₀ y) x _ = _
        rw [fderiv_const_mul ((hu₀_cd.differentiable (by simp)) x)]; simp
      have hen_f : energyDensity a f x = δ ^ 2 * energyDensity a u₀ x := by
        simp only [energyDensity_def, hfd_f, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hw_eq : max (u x - (0 : WLqLoc a ha 1) x) 0 + δ = δ * (u₀ x + 1) := by
        simp only [u, f, WLqLoc.coe_ofContDiff, WLqLoc.coe_zero, Pi.zero_apply, sub_zero]
        rw [max_eq_left (mul_nonneg hδ_pos.le (radialPow_pos _ x).le)]; ring
      have hu₀_pos : 0 < u₀ x := radialPow_pos (-2⁻¹ : ℝ) x
      have hpow_eq : (δ * (u₀ x + 1)) ^ (-2 : ℝ) = δ ^ (-2 : ℝ) * (u₀ x + 1) ^ (-2 : ℝ) :=
        Real.mul_rpow hδ_pos.le (by linarith)
      have hδ_cancel : δ ^ 2 * δ ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ_pos]; norm_num
      rw [hwg_eq, hen_f, hw_eq, hpow_eq]
      calc (δ ^ 2 * energyDensity a u₀ x) * (δ ^ (-2 : ℝ) * (u₀ x + 1) ^ (-2 : ℝ))
          = (δ ^ 2 * δ ^ (-2 : ℝ)) * (energyDensity a u₀ x * (u₀ x + 1) ^ (-2 : ℝ)) := by ring
        _ = energyDensity a u₀ x * (u₀ x + 1) ^ (-2 : ℝ) := by rw [hδ_cancel, one_mul]
    have h_en_ub : ∀ x ∈ ball (0 : E 2) 2,
        energyDensity a u₀ x * (u₀ x + 1) ^ (-2 : ℝ) ≤ E_max := by
      intro x hx
      have hxK : x ∈ closedBall (0 : E 2) 2 := ball_subset_closedBall hx
      have hu₀_pos : 0 < u₀ x := radialPow_pos (-2⁻¹ : ℝ) x
      have hpow1 : (u₀ x + 1) ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have hed_ub : energyDensity a u₀ x ≤ E_max := by
        rw [energyDensity_def]
        have hd_le : ∀ k : Fin 2, |fderiv ℝ u₀ x (EuclideanSpace.single k 1)| ≤ max Du 0 :=
          fun k ↦ by
            have h1 : ‖fderiv ℝ u₀ x (EuclideanSpace.single k 1)‖ ≤
                ‖fderiv ℝ u₀ x‖ * ‖EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
            have h2 : ‖EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
            rw [Real.norm_eq_abs, h2, mul_one] at h1
            exact h1.trans ((hDu x hxK).trans (le_max_left _ _))
        calc ∑ i : Fin 2, ∑ j : Fin 2, a x i j * (fderiv ℝ u₀ x (EuclideanSpace.single i 1)) *
              (fderiv ℝ u₀ x (EuclideanSpace.single j 1))
            ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, max Ma 0 * max Du 0 ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                calc a x i j * fderiv ℝ u₀ x (EuclideanSpace.single i 1) *
                        fderiv ℝ u₀ x (EuclideanSpace.single j 1)
                    ≤ |a x i j * fderiv ℝ u₀ x (EuclideanSpace.single i 1) *
                        fderiv ℝ u₀ x (EuclideanSpace.single j 1)| := le_abs_self _
                  _ = |a x i j| * |fderiv ℝ u₀ x (EuclideanSpace.single i 1)| *
                        |fderiv ℝ u₀ x (EuclideanSpace.single j 1)| := by
                      rw [abs_mul, abs_mul]
                  _ ≤ max Ma 0 * max Du 0 * max Du 0 :=
                      mul_le_mul (mul_le_mul ((hMa x hxK i j).trans (le_max_left _ _)) (hd_le i)
                        (abs_nonneg _) (le_max_right _ _)) (hd_le j) (abs_nonneg _)
                        (mul_nonneg (le_max_right _ _) (le_max_right _ _))
                  _ = max Ma 0 * max Du 0 ^ 2 := by ring
          _ = E_max := by simp [E_max]; ring
      by_cases hed0 : 0 ≤ energyDensity a u₀ x
      · exact (mul_le_of_le_one_right hed0 hpow1).trans hed_ub
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hed0) (by positivity)).trans hE_max0
    have h_ann_le : ∫ x in ball (0 : E 2) 2 \ ball (0 : E 2) 1,
        wLqLocEnergyDensity (u - 0) x * (max (u x - (0 : WLqLoc a ha 1) x) 0 + δ) ^ (-2 : ℝ) ≤
        E_max * (volume (ball (0 : E 2) 2)).toReal := by
      have hball_int : IntegrableOn (fun x ↦ wLqLocEnergyDensity (u - 0) x *
          (max (u x - (0 : WLqLoc a ha 1) x) 0 + δ) ^ (-2 : ℝ)) (ball (0 : E 2) 2) volume :=
        caccioppoli_q_gt_zero_integrable_H u 0 hδ_pos 2
      have hmono_set := setIntegral_mono_set hball_int (Eventually.of_forall fun x ↦ mul_nonneg
        (wLqLocEnergyDensity_nonneg _ x)
        (Real.rpow_nonneg (by linarith [le_max_right (u x - (0 : WLqLoc a ha 1) x) 0]) _))
        (sdiff_subset (s := ball (0 : E 2) 2) (t := ball (0 : E 2) 1)).eventuallySubset
      have hfin2 : Fact (volume (ball (0 : E 2) 2) < ⊤) := ⟨measure_ball_lt_top⟩
      have hle_const : ∫ x in ball (0 : E 2) 2, wLqLocEnergyDensity (u - 0) x *
          (max (u x - (0 : WLqLoc a ha 1) x) 0 + δ) ^ (-2 : ℝ) ≤
          ∫ _x in ball (0 : E 2) 2, E_max := by
        rw [integral_congr_ae h_en_ae]
        exact setIntegral_mono_on (hball_int.congr h_en_ae) (integrable_const E_max)
          measurableSet_ball h_en_ub
      have hc_val :
          ∫ _x in ball (0 : E 2) 2, E_max = E_max * (volume (ball (0 : E 2) 2)).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      exact hmono_set.trans (hle_const.trans_eq hc_val)
    have hL_le : 2 * (∫ x in ball (0 : E 2) 2 \ ball (0 : E 2) 1,
        wLqLocEnergyDensity (u - 0) x * (max (u x - (0 : WLqLoc a ha 1) x) 0 + δ) ^ (-2 : ℝ)) ^
          (1 / 2 : ℝ) * C_cap ^ (1 / 2 : ℝ) ≤ L_ub := by
      have hnn : 0 ≤ ∫ x in ball (0 : E 2) 2 \ ball (0 : E 2) 1,
          wLqLocEnergyDensity (u - 0) x * (max (u x - (0 : WLqLoc a ha 1) x) 0 + δ) ^ (-2 : ℝ) :=
        setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun x _ ↦ mul_nonneg
          (wLqLocEnergyDensity_nonneg _ x)
          (Real.rpow_nonneg (by linarith [le_max_right (u x - (0 : WLqLoc a ha 1) x) 0]) _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hnn h_ann_le (by norm_num)) zero_le_two) (Real.rpow_nonneg hC_cap0 _)
    have hR_ge : L_ub + 1 ≤ ∫ x in ball (0 : E 2) 1,
        (signedRpow 1 (u x) - signedRpow 1 ((0 : WLqLoc a ha 1) x)) *
          (max (u x - (0 : WLqLoc a ha 1) x) 0 + δ) ^ (-2 : ℝ) := by
      have hfin1 : Fact (volume (ball (0 : E 2) 1) < ⊤) := ⟨measure_ball_lt_top⟩
      have heq_r : (fun x ↦ (signedRpow 1 (u x) - signedRpow 1 ((0 : WLqLoc a ha 1) x)) *
          (max (u x - (0 : WLqLoc a ha 1) x) 0 + δ) ^ (-2 : ℝ)) =
          fun x ↦ δ⁻¹ * (u₀ x * (u₀ x + 1) ^ (-2 : ℝ)) := by
        ext x
        have hu₀_pos : 0 < u₀ x := radialPow_pos (-2⁻¹ : ℝ) x
        simp only [u, f, WLqLoc.coe_ofContDiff, WLqLoc.coe_zero, Pi.zero_apply, signedRpow_one,
          signedRpow_zero, sub_zero]
        rw [max_eq_left (mul_nonneg hδ_pos.le hu₀_pos.le),
          show δ * u₀ x + δ = δ * (u₀ x + 1) by ring,
          Real.mul_rpow hδ_pos.le (by linarith),
          show δ ^ (-2 : ℝ) = δ⁻¹ * δ⁻¹ by
            rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hδ_pos, Real.rpow_neg_one]]
        field_simp [hδ_pos.ne']
      have hlow_pt :
          ∀ x ∈ ball (0 : E 2) 1, (Real.sqrt 2)⁻¹ / 4 ≤ u₀ x * (u₀ x + 1) ^ (-2 : ℝ) := by
        intro x hx
        have hu₀_pos : 0 < u₀ x := radialPow_pos (-2⁻¹ : ℝ) x
        have h1x : 1 + ‖x‖ ^ 2 ≤ 2 := by
          have := mem_ball_zero_iff.1 hx
          nlinarith [norm_nonneg x]
        have hu₀_lo : (Real.sqrt 2)⁻¹ ≤ u₀ x := by
          dsimp only [u₀]
          rw [radialPow_def, show (-2⁻¹ : ℝ) = -(1 / 2 : ℝ) by norm_num,
            Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
          exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt h1x)
        have hu₀_hi : u₀ x ≤ 1 := by
          dsimp only [u₀]
          rw [radialPow_def]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
        have hden : 1 / 4 ≤ (u₀ x + 1) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by linarith),
            Real.rpow_two, show (1 : ℝ) / 4 = (2 ^ 2)⁻¹ by norm_num]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        calc (Real.sqrt 2)⁻¹ / 4 = (Real.sqrt 2)⁻¹ * (1 / 4) := by ring
          _ ≤ u₀ x * (u₀ x + 1) ^ (-2 : ℝ) :=
              mul_le_mul hu₀_lo hden (by positivity) hu₀_pos.le
      have hint_r : IntegrableOn (fun x ↦ δ⁻¹ * (u₀ x * (u₀ x + 1) ^ (-2 : ℝ)))
          (ball (0 : E 2) 1) volume := by
        have hcont : Continuous (fun x : E 2 ↦ δ⁻¹ * (u₀ x * (u₀ x + 1) ^ (-2 : ℝ))) :=
          continuous_const.mul (hu₀_cd.continuous.mul
            ((hu₀_cd.continuous.add continuous_const).rpow_const fun x ↦
              Or.inl (add_pos (radialPow_pos (-2⁻¹ : ℝ) x) zero_lt_one).ne'))
        exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
          ball_subset_closedBall
      have hint_m : ∫ x in ball (0 : E 2) 1, δ⁻¹ * ((Real.sqrt 2)⁻¹ / 4) ≤
          ∫ x in ball (0 : E 2) 1, δ⁻¹ * (u₀ x * (u₀ x + 1) ^ (-2 : ℝ)) :=
        setIntegral_mono_on (integrable_const _) hint_r measurableSet_ball
          fun x hx ↦ mul_le_mul_of_nonneg_left (hlow_pt x hx) (inv_nonneg.2 hδ_pos.le)
      have hval : ∫ _x in ball (0 : E 2) 1, δ⁻¹ * ((Real.sqrt 2)⁻¹ / 4) = L_ub + 1 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        dsimp only [δ, c₀]
        field_simp [hδ_pos.ne', hvol1_pos.ne']
      rw [heq_r]; linarith
    linarith

end Papers.arxiv_2106_08866
