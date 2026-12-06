module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank den Hollander, Maarten Markering,
   "Breaking of ensemble equivalence for dense random graphs under a single constraint",
   arXiv:2107.04351, https://arxiv.org/abs/2107.04351, DOI:
   https://doi.org/10.1017/jpr.2022.127. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2107_04351.ConvexMinorant

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.Inverse

/-!
# Real Analyticity and Strict Monotonicity of Coexistence Curves

Real analyticity and implicit differentiation of the coexistence densities `tOne` and `tTwo` on
`(kZero, ∞)` via the real-analytic implicit function theorem, together with strict monotonicity
of `tTwo` (`` of `arXiv:2107.04351`), all proved under standard Lean axioms.

## Main declarations

- `coexistenceSystem`, `jFunKDeriv`, `jFunKDerivX`, `analyticAt_coexistenceSystem`
- `analyticAt_tOne`, `analyticAt_tTwo`, `hasDerivAt_tOne`, `hasDerivAt_tTwo`, `deriv_tOne_neg`
- `deriv_tTwo_pos`, `strictMonoOn_tTwo`
-/

public section

namespace Papers.arxiv_2107_04351

open Set Filter
open scoped Topology Asymptotics

/-! ### Common Helpers -/

private theorem hk_gt1 {k : ℝ} (hk : kZero < k) : 1 < k := lt_trans kZero_spec.1 hk
private theorem hk_pos {k : ℝ} (hk : kZero < k) : 0 < k := lt_trans zero_lt_one (hk_gt1 hk)
private theorem rpow_k_inv {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) : (u ^ k) ^ (1 / k) = u := by
  rw [← Real.rpow_mul hu, mul_one_div_cancel hk.ne', Real.rpow_one]
private theorem rpow_inv_k {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) : (x ^ (1 / k)) ^ k = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hk.ne', Real.rpow_one]
private theorem rpow_inv_mem_Ioo {k x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ^ (1 / k) ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_lt_one hx.1.le hx.2 (one_div_pos.mpr hk)⟩
private theorem qOne_mem_Ioo01 {k : ℝ} (hk : kZero < k) : qOne k ∈ Ioo (0 : ℝ) 1 := by
  have hc := qOne_qTwo_chain hk
  exact ⟨by linarith [hc.1], by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
    hc.2.2.2.2.2]⟩
private theorem qTwo_mem_Ioo01 {k : ℝ} (hk : kZero < k) : qTwo k ∈ Ioo (0 : ℝ) 1 := by
  have hc := qOne_qTwo_chain hk
  exact ⟨by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1], hc.2.2.2.2.2⟩
private theorem tOne_mem_Ioo01 {k : ℝ} (hk : kZero < k) : tOne k ∈ Ioo (0 : ℝ) 1 := by
  have ht := tOne_tTwo_chain hk
  exact ⟨lt_trans (Real.rpow_pos_of_pos (by norm_num) k) ht.1, ht.2.1.trans ht.2.2⟩
private theorem tTwo_mem_Ioo01 {k : ℝ} (hk : kZero < k) : tTwo k ∈ Ioo (0 : ℝ) 1 := by
  have ht := tOne_tTwo_chain hk
  exact ⟨(tOne_mem_Ioo01 hk).1.trans ht.2.1, ht.2.2⟩
private theorem phiFun_qOne {k : ℝ} (hk : kZero < k) : phiFun k (qOne k) = thetaHat k := by
  rw [qOne_def]
  exact phiFun_uOneBranch hk ⟨(thetaHat_pos hk).le, (thetaHat_mem_Ioo hk).2.le⟩
private theorem phiFun_qTwo {k : ℝ} (hk : kZero < k) : phiFun k (qTwo k) = thetaHat k := by
  rw [qTwo_def]; exact phiFun_uTwoBranch hk (thetaHat_mem_Ioo hk).1.le

private theorem analyticAt_rpow_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {z : E} (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) (hpos : 0 < f z) :
    AnalyticAt ℝ (fun w ↦ f w ^ g w) z := by
  have hcongr : (fun w ↦ Real.exp (Real.log (f w) * g w)) =ᶠ[𝓝 z] fun w ↦ f w ^ g w := by
    filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hpos)] with w hw
    exact (Real.rpow_def_of_pos hw (g w)).symm
  have hlog : AnalyticAt ℝ (fun w ↦ Real.log (f w)) z :=
    (analyticAt_log hpos).comp (g := Real.log) hf
  exact ((hlog.mul hg).rexp').congr hcongr

private theorem analyticAt_bernoulliEntropy {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℝ bernoulliEntropy u := by
  rw [funext bernoulliEntropy_def]
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hlog1 : AnalyticAt ℝ (fun v : ℝ ↦ Real.log (1 - v)) u :=
    (analyticAt_log h1u).comp (g := Real.log) (analyticAt_const.sub analyticAt_id)
  exact analyticAt_const.mul ((analyticAt_id.mul (analyticAt_log hu.1)).add
    ((analyticAt_const.sub analyticAt_id).mul hlog1))

private theorem analyticAt_phiFun_prod {k u : ℝ} (hk : 0 < k) (hu : u ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ phiFun p.1 p.2) (k, u) := by
  rw [show (fun p : ℝ × ℝ ↦ phiFun p.1 p.2) = fun p ↦
    Real.log (p.2 / (1 - p.2)) / (2 * p.1 * p.2 ^ (p.1 - 1)) by
      funext p; exact phiFun_def p.1 p.2]
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hq : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2 / (1 - p.2)) (k, u) :=
    analyticAt_snd.div (analyticAt_const.sub analyticAt_snd) h1u.ne'
  have hnum : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.log (p.2 / (1 - p.2))) (k, u) :=
    (analyticAt_log (div_pos hu.1 h1u)).comp_of_eq hq rfl
  have hden : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ 2 * p.1 * p.2 ^ (p.1 - 1)) (k, u) :=
    (analyticAt_const.mul analyticAt_fst).mul
      (analyticAt_rpow_of_pos analyticAt_snd (analyticAt_fst.sub analyticAt_const) hu.1)
  exact hnum.div hden (mul_pos (mul_pos two_pos hk) (Real.rpow_pos_of_pos hu.1 _)).ne'

/-! ### 1. Analyticity and Implicit Differentiation of `tOne` and `tTwo` -/

/-- Coexistence system `(J_k'(x) - J_k'(y), J_k'(x) x - J_k'(y) y + J_k(y) - J_k(x))`. -/
noncomputable def coexistenceSystem (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (phiFun p.1 (p.2.1 ^ (1 / p.1)) - phiFun p.1 (p.2.2 ^ (1 / p.1)),
   phiFun p.1 (p.2.1 ^ (1 / p.1)) * p.2.1 - phiFun p.1 (p.2.2 ^ (1 / p.1)) * p.2.2 +
     jFun p.1 p.2.2 - jFun p.1 p.2.1)

/-- Definitional unfolding of `coexistenceSystem`. -/
theorem coexistenceSystem_def (p : ℝ × ℝ × ℝ) :
    coexistenceSystem p =
      (phiFun p.1 (p.2.1 ^ (1 / p.1)) - phiFun p.1 (p.2.2 ^ (1 / p.1)),
       phiFun p.1 (p.2.1 ^ (1 / p.1)) * p.2.1 - phiFun p.1 (p.2.2 ^ (1 / p.1)) * p.2.2 +
         jFun p.1 p.2.2 - jFun p.1 p.2.1) := by rfl

/-- Partial derivative `∂J_k / ∂k (x) = -(1 / (2k)) u log u log (u / (1 - u))` for
`u = x ^ (1 / k)`. -/
noncomputable def jFunKDeriv (k x : ℝ) : ℝ :=
  -(1 / (2 * k)) * x ^ (1 / k) * Real.log (x ^ (1 / k)) *
    Real.log (x ^ (1 / k) / (1 - x ^ (1 / k)))

/-- Definitional unfolding of `jFunKDeriv`. -/
theorem jFunKDeriv_def (k x : ℝ) :
    jFunKDeriv k x = -(1 / (2 * k)) * x ^ (1 / k) * Real.log (x ^ (1 / k)) *
      Real.log (x ^ (1 / k) / (1 - x ^ (1 / k))) := by rfl

/-- Mixed partial derivative `∂(J_k') / ∂k (x) = ∂(jFunKDeriv k) / ∂x (x)`. -/
noncomputable def jFunKDerivX (k x : ℝ) : ℝ :=
  (1 / (2 * k ^ 2)) * (-(Real.log (x ^ (1 / k)) + 1) *
    Real.log (x ^ (1 / k) / (1 - x ^ (1 / k))) -
      Real.log (x ^ (1 / k)) / (1 - x ^ (1 / k))) / (x ^ (1 / k)) ^ (k - 1)

/-- Definitional unfolding of `jFunKDerivX`. -/
theorem jFunKDerivX_def (k x : ℝ) :
    jFunKDerivX k x = (1 / (2 * k ^ 2)) * (-(Real.log (x ^ (1 / k)) + 1) *
      Real.log (x ^ (1 / k) / (1 - x ^ (1 / k))) -
        Real.log (x ^ (1 / k)) / (1 - x ^ (1 / k))) / (x ^ (1 / k)) ^ (k - 1) := by rfl

/-- `coexistenceSystem` is real analytic at every `(k, (x, y))` with `k > 0` and
`x, y ∈ (0, 1)`. -/
theorem analyticAt_coexistenceSystem {k x y : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : AnalyticAt ℝ coexistenceSystem (k, (x, y)) := by
  have hk_a : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) (k, (x, y)) := analyticAt_fst
  have hx_a : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (k, (x, y)) :=
    analyticAt_fst.comp analyticAt_snd
  have hy_a : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (k, (x, y)) :=
    analyticAt_snd.comp analyticAt_snd
  have hu : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ (1 / p.1)) (k, (x, y)) :=
    analyticAt_rpow_of_pos hx_a (analyticAt_const.div hk_a hk.ne') hx.1
  have hv : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ (1 / p.1)) (k, (x, y)) :=
    analyticAt_rpow_of_pos hy_a (analyticAt_const.div hk_a hk.ne') hy.1
  have hphi_u : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ phiFun p.1 (p.2.1 ^ (1 / p.1))) (k, (x, y)) :=
    (analyticAt_phiFun_prod hk (rpow_inv_mem_Ioo hk hx)).comp_of_eq (hk_a.prod hu) rfl
  have hphi_v : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ phiFun p.1 (p.2.2 ^ (1 / p.1))) (k, (x, y)) :=
    (analyticAt_phiFun_prod hk (rpow_inv_mem_Ioo hk hy)).comp_of_eq (hk_a.prod hv) rfl
  have hj_u : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ jFun p.1 p.2.1) (k, (x, y)) := by
    rw [show (fun p : ℝ × ℝ × ℝ ↦ jFun p.1 p.2.1) = fun p ↦ bernoulliEntropy (p.2.1 ^ (1 / p.1))
      by funext p; exact jFun_def p.1 p.2.1]
    exact AnalyticAt.comp (g := bernoulliEntropy)
      (analyticAt_bernoulliEntropy (rpow_inv_mem_Ioo hk hx)) hu
  have hj_v : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ jFun p.1 p.2.2) (k, (x, y)) := by
    rw [show (fun p : ℝ × ℝ × ℝ ↦ jFun p.1 p.2.2) = fun p ↦ bernoulliEntropy (p.2.2 ^ (1 / p.1))
      by funext p; exact jFun_def p.1 p.2.2]
    exact AnalyticAt.comp (g := bernoulliEntropy)
      (analyticAt_bernoulliEntropy (rpow_inv_mem_Ioo hk hy)) hv
  rw [funext coexistenceSystem_def]
  exact (hphi_u.sub hphi_v).prod
    ((((hphi_u.mul hx_a).sub (hphi_v.mul hy_a)).add hj_v).sub hj_u)

private theorem coexistenceSystem_tOne_tTwo {k : ℝ} (hk : kZero < k) :
    coexistenceSystem (k, (tOne k, tTwo k)) = (0, 0) := by
  rw [coexistenceSystem_def, tOne_rpow_inv hk, tTwo_rpow_inv hk, phiFun_qOne hk, phiFun_qTwo hk]
  ext
  · simp
  · dsimp only; linarith [jFun_common_tangent hk]

private theorem hasFDerivAt_coexistenceSystem_snd {k x y : ℝ} (hk : 0 < k)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ coexistenceSystem (k, p))
      (((jFunDeriv2 k x) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (jFunDeriv2 k y) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((x * jFunDeriv2 k x) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (y * jFunDeriv2 k y) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, y) := by
  rw [show (fun p : ℝ × ℝ ↦ coexistenceSystem (k, p)) = fun p ↦
    (phiFun k (p.1 ^ (1 / k)) - phiFun k (p.2 ^ (1 / k)),
     phiFun k (p.1 ^ (1 / k)) * p.1 - phiFun k (p.2 ^ (1 / k)) * p.2 +
       jFun k p.2 - jFun k p.1) by funext p; exact coexistenceSystem_def (k, p)]
  have hpx := (hasDerivAt_jFun_deriv hk hx).comp_hasFDerivAt (x, y) (hasFDerivAt_fst (𝕜 := ℝ))
  have hpy := (hasDerivAt_jFun_deriv hk hy).comp_hasFDerivAt (x, y) (hasFDerivAt_snd (𝕜 := ℝ))
  have hjx := (hasDerivAt_jFun hk hx).comp_hasFDerivAt (x, y) (hasFDerivAt_fst (𝕜 := ℝ))
  have hjy := (hasDerivAt_jFun hk hy).comp_hasFDerivAt (x, y) (hasFDerivAt_snd (𝕜 := ℝ))
  have h1 := hpx.sub hpy
  have h2 := (((hpx.mul (hasFDerivAt_fst (𝕜 := ℝ))).sub
    (hpy.mul (hasFDerivAt_snd (𝕜 := ℝ)))).add hjy).sub hjx
  refine h1.prodMk ?_
  have h2' : HasFDerivAt
      (fun p : ℝ × ℝ ↦ phiFun k (p.1 ^ (1 / k)) * p.1 - phiFun k (p.2 ^ (1 / k)) * p.2 +
        jFun k p.2 - jFun k p.1)
      ((x * jFunDeriv2 k x) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (y * jFunDeriv2 k y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    convert h2 using 1
    · funext p; rfl
    · apply ContinuousLinearMap.ext; intro p
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]
      ring
  exact h2'

private theorem isInvertible_coexistenceJac {a b x y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hxy : x ≠ y) :
    (((a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((x * a) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (y * b) • ContinuousLinearMap.snd ℝ ℝ ℝ))).IsInvertible := by
  set L := ((a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((x * a) • ContinuousLinearMap.fst ℝ ℝ ℝ - (y * b) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  set d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  set M := (((y / (d * a)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (1 / (d * a)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((x / (d * b)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (1 / (d * b)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  refine ⟨ContinuousLinearEquiv.equivOfInverse L M (fun p ↦ ?_) (fun p ↦ ?_), rfl⟩
  · ext <;> simp [L, M] <;> field_simp [ha, hb, hd] <;> dsimp only [d] <;> ring
  · ext <;> simp [L, M] <;> field_simp [ha, hb, hd] <;> dsimp only [d] <;> ring

private theorem coexistenceSystem_unique_eq {k x y : ℝ} (hk : kZero < k)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hu_lo : 1 / 2 < x ^ (1 / k)) (hu_hi : x ^ (1 / k) < (k - 1) / k)
    (hv_lo : (k - 1) / k < y ^ (1 / k)) (hwu : 0 < wFun k (x ^ (1 / k)))
    (hwv : 0 < wFun k (y ^ (1 / k))) (hzero : coexistenceSystem (k, (x, y)) = (0, 0)) :
    (x, y) = (tOne k, tTwo k) := by
  have hk0 := hk_pos hk; have hk1 := hk_gt1 hk
  set u := x ^ (1 / k); set v := y ^ (1 / k)
  have hu01 := rpow_inv_mem_Ioo hk0 hx; have hv01 := rpow_inv_mem_Ioo hk0 hy
  have hua1 : u < aOne k := by
    by_contra hge; push Not at hge
    have hle : wFun k u ≤ wFun k (aOne k) :=
      (strictAntiOn_wFun hk1).antitoneOn ⟨by linarith [(aOne_mem_Ioo hk).1], (aOne_mem_Ioo hk).2.le⟩
        ⟨hu01.1, hu_hi.le⟩ hge
    rw [wFun_aOne hk] at hle; linarith
  have ha2v : aTwo k < v := by
    by_contra hle; push Not at hle
    have hge : wFun k v ≤ wFun k (aTwo k) :=
      (strictMonoOn_wFun hk1).monotoneOn ⟨hv_lo.le, hv01.2⟩
        ⟨(aTwo_mem_Ioo hk).1.le, (aTwo_mem_Ioo hk).2⟩ hle
    rw [wFun_aTwo hk] at hge; linarith
  rw [coexistenceSystem_def, Prod.mk.injEq] at hzero
  set θ := phiFun k u
  have hphieq : phiFun k v = θ := by linarith [hzero.1]
  have hθpos : 0 < θ := phiFun_pos hk0 ⟨hu_lo, hu01.2⟩
  have hu_eq : u = uOneBranch θ k := (uOneBranch_phiFun hk ⟨hu_lo.le, hua1.le⟩).symm
  have hv_eq : v = uTwoBranch θ k := by
    rw [← hphieq]; exact (uTwoBranch_phiFun hk ⟨ha2v.le, hv01.2⟩).symm
  have hlt_uv : u < v := lt_trans hua1 (lt_trans (aOne_lt_aTwo hk) ha2v)
  have hl_eq : lFun θ k u = lFun θ k v := by
    rw [lFun_def, lFun_def, rpow_inv_k hk0 hx.1.le, rpow_inv_k hk0 hy.1.le,
      ← jFun_def, ← jFun_def]
    linarith [hzero.2, show phiFun k v * y = θ * y by rw [hphieq]]
  have hθ_eq : θ = thetaHat k := by
    rcases lt_trichotomy θ (thetaHat k) with hlt | heq | hgt
    · have huMax : IsLMax θ k u := (isLMax_iff_of_lt_thetaHat hk hθpos.le hlt).mpr hu_eq
      have hvMax : IsLMax θ k v := (isLMax_def _ _ _).mpr ⟨Ioo_subset_Icc_self hv01, fun w hw ↦
        hl_eq ▸ ((isLMax_def _ _ _).mp huMax).2 w hw⟩
      have := (isLMax_iff_of_lt_thetaHat hk hθpos.le hlt).mp hvMax
      linarith [hu_eq]
    · exact heq
    · have hvMax : IsLMax θ k v := (isLMax_iff_of_gt_thetaHat hk hgt).mpr hv_eq
      have huMax : IsLMax θ k u := (isLMax_def _ _ _).mpr ⟨Ioo_subset_Icc_self hu01, fun w hw ↦
        hl_eq.symm ▸ ((isLMax_def _ _ _).mp hvMax).2 w hw⟩
      have := (isLMax_iff_of_gt_thetaHat hk hgt).mp huMax
      linarith [hv_eq]
  rw [hθ_eq, ← qOne_def] at hu_eq; rw [hθ_eq, ← qTwo_def] at hv_eq
  ext
  · rw [tOne_def, ← hu_eq, rpow_inv_k hk0 hx.1.le]
  · rw [tTwo_def, ← hv_eq, rpow_inv_k hk0 hy.1.le]

private theorem analyticAt_tOne_prod_tTwo {k : ℝ} (hk : kZero < k) :
    AnalyticAt ℝ (fun s ↦ (tOne s, tTwo s)) k := by
  have hk0 := hk_pos hk; have hx0 := tOne_mem_Ioo01 hk; have hy0 := tTwo_mem_Ioo01 hk
  have hf := analyticAt_coexistenceSystem hk0 hx0 hy0
  have dfu := hf.hasStrictFDerivAt
  have hJac_eq : fderiv ℝ coexistenceSystem (k, (tOne k, tTwo k)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      ((jFunDeriv2 k (tOne k)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (jFunDeriv2 k (tTwo k)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((tOne k * jFunDeriv2 k (tOne k)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (tTwo k * jFunDeriv2 k (tTwo k)) • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (dfu.hasFDerivAt.comp (tOne k, tTwo k) (hasFDerivAt_prodMk_right k (tOne k, tTwo k))).unique
      (hasFDerivAt_coexistenceSystem_snd hk0 hx0 hy0)
  have hinv : (fderiv ℝ coexistenceSystem (k, (tOne k, tTwo k)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hJac_eq]
    exact isInvertible_coexistenceJac (jFun_deriv2_tOne_pos hk).ne' (jFun_deriv2_tTwo_pos hk).ne'
      (tOne_tTwo_chain hk).2.1.ne
  set ψ := dfu.implicitFunctionOfProdDomain hinv
  have hψ_an : AnalyticAt ℝ ψ k := dfu.analyticAt_implicitFunctionOfProdDomain hinv hf
  have hψ_t : Tendsto ψ (𝓝 k) (𝓝 (tOne k, tTwo k)) := dfu.tendsto_implicitFunctionOfProdDomain hinv
  have hψ_zero : ∀ᶠ s in 𝓝 k, coexistenceSystem (s, ψ s) = (0, 0) := by
    filter_upwards [dfu.eventually_apply_implicitFunctionOfProdDomain hinv] with s hs
    rwa [coexistenceSystem_tOne_tTwo hk] at hs
  have hψ1 : Tendsto (fun s ↦ (ψ s).1) (𝓝 k) (𝓝 (tOne k)) :=
    continuous_fst.continuousAt.tendsto.comp hψ_t
  have hψ2 : Tendsto (fun s ↦ (ψ s).2) (𝓝 k) (𝓝 (tTwo k)) :=
    continuous_snd.continuousAt.tendsto.comp hψ_t
  have hu_t : Tendsto (fun s ↦ (ψ s).1 ^ (1 / s)) (𝓝 k) (𝓝 (qOne k)) := by
    rw [← tOne_rpow_inv hk]
    exact hψ1.rpow (tendsto_const_nhds.div tendsto_id hk0.ne') (Or.inl hx0.1.ne')
  have hv_t : Tendsto (fun s ↦ (ψ s).2 ^ (1 / s)) (𝓝 k) (𝓝 (qTwo k)) := by
    rw [← tTwo_rpow_inv hk]
    exact hψ2.rpow (tendsto_const_nhds.div tendsto_id hk0.ne') (Or.inl hy0.1.ne')
  have hcrit_t : Tendsto (fun s : ℝ ↦ (s - 1) / s) (𝓝 k) (𝓝 ((k - 1) / k)) :=
    (tendsto_id.sub tendsto_const_nhds).div tendsto_id hk0.ne'
  have hw_cont : ∀ {u₀ : ℝ}, u₀ ∈ Ioo (0 : ℝ) 1 →
      ContinuousAt (fun p : ℝ × ℝ ↦ wFun p.1 p.2) (k, u₀) := fun {u₀} hu₀ ↦ by
    have h1u : 1 - u₀ ≠ 0 := (sub_pos.mpr hu₀.2).ne'
    rw [show (fun p : ℝ × ℝ ↦ wFun p.1 p.2) = fun p ↦
      1 / (1 - p.2) - (p.1 - 1) * Real.log (p.2 / (1 - p.2)) by funext p; exact wFun_def p.1 p.2]
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_snd) h1u).sub
      ((continuousAt_fst.sub continuousAt_const).mul
        ((continuousAt_snd.div (continuousAt_const.sub continuousAt_snd) h1u).log
          (div_ne_zero hu₀.1.ne' h1u)))
  have hwu_t : Tendsto (fun s ↦ wFun s ((ψ s).1 ^ (1 / s))) (𝓝 k) (𝓝 (wFun k (qOne k))) :=
    (hw_cont (qOne_mem_Ioo01 hk)).tendsto.comp (tendsto_id.prodMk_nhds hu_t)
  have hwv_t : Tendsto (fun s ↦ wFun s ((ψ s).2 ^ (1 / s))) (𝓝 k) (𝓝 (wFun k (qTwo k))) :=
    (hw_cont (qTwo_mem_Ioo01 hk)).tendsto.comp (tendsto_id.prodMk_nhds hv_t)
  have hc := qOne_qTwo_chain hk
  have heq : ψ =ᶠ[𝓝 k] fun s ↦ (tOne s, tTwo s) := by
    filter_upwards [Ioi_mem_nhds hk, hψ1.eventually (Ioo_mem_nhds hx0.1 hx0.2),
      hψ2.eventually (Ioo_mem_nhds hy0.1 hy0.2), hu_t.eventually (Ioi_mem_nhds hc.1),
      (hcrit_t.sub hu_t).eventually (Ioi_mem_nhds (sub_pos.mpr (hc.2.1.trans hc.2.2.1))),
      (hv_t.sub hcrit_t).eventually (Ioi_mem_nhds (sub_pos.mpr (hc.2.2.2.1.trans hc.2.2.2.2.1))),
      hwu_t.eventually (Ioi_mem_nhds (wFun_pos_of_lt_aOne hk ⟨(qOne_mem_Ioo01 hk).1, hc.2.1⟩)),
      hwv_t.eventually (Ioi_mem_nhds (wFun_pos_of_gt_aTwo hk ⟨hc.2.2.2.2.1, hc.2.2.2.2.2⟩)),
      hψ_zero] with s hs hx hy hu1 hu2 hv1 hwu hwv hz
    exact coexistenceSystem_unique_eq hs hx hy hu1 (sub_pos.mp hu2) (sub_pos.mp hv1) hwu hwv hz
  exact hψ_an.congr heq

/-- The lower coexistence density `tOne` is real analytic on `(kZero, ∞)`. -/
theorem analyticAt_tOne {k : ℝ} (hk : kZero < k) : AnalyticAt ℝ tOne k :=
  analyticAt_fst.comp (analyticAt_tOne_prod_tTwo hk)

/-- The upper coexistence density `tTwo` is real analytic on `(kZero, ∞)`. -/
theorem analyticAt_tTwo {k : ℝ} (hk : kZero < k) : AnalyticAt ℝ tTwo k :=
  analyticAt_snd.comp (analyticAt_tOne_prod_tTwo hk)

private theorem hasFDerivAt_rpow_inv_pair {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ (1 / p.1))
      ((-(x ^ (1 / k) * Real.log (x ^ (1 / k)) / k)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / (k * (x ^ (1 / k)) ^ (k - 1))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (k, x) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 : ℝ) / p.1)
      ((-(1 / k ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (k, x) := by
    convert (hasDerivAt_inv hk.ne').comp_hasFDerivAt (k, x) (hasFDerivAt_fst (𝕜 := ℝ)) using 1
    · funext p; simp [one_div]
    · apply ContinuousLinearMap.ext; intro p; simp [one_div, sq]
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := (k, x))).rpow h1 hx
  convert h using 1
  have hu : 0 < x ^ (1 / k) := Real.rpow_pos_of_pos hx _
  have hlog : Real.log (x ^ (1 / k)) = Real.log x / k := by
    rw [Real.log_rpow hx]; ring
  have hpow : x ^ (1 / k - 1) = ((x ^ (1 / k)) ^ (k - 1))⁻¹ := by
    rw [← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]; congr 1; field_simp [hk.ne']; ring
  apply ContinuousLinearMap.ext; intro p
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, hlog, hpow]
  field_simp [hk.ne', (Real.rpow_pos_of_pos hu _).ne']
  ring

private theorem hasFDerivAt_jFun_pair {k x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ jFun p.1 p.2)
      ((jFunKDeriv k x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (phiFun k (x ^ (1 / k))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (k, x) := by
  have hu := rpow_inv_mem_Ioo hk hx
  rw [show (fun p : ℝ × ℝ ↦ jFun p.1 p.2) = bernoulliEntropy ∘ fun p : ℝ × ℝ ↦ p.2 ^ (1 / p.1) by
    funext p; exact jFun_def p.1 p.2]
  convert (hasDerivAt_bernoulliEntropy hu).comp_hasFDerivAt (k, x)
    (hasFDerivAt_rpow_inv_pair hk hx.1) using 1
  apply ContinuousLinearMap.ext; intro p
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, jFunKDeriv_def, phiFun_def]
  field_simp [hk.ne', (Real.rpow_pos_of_pos hu.1 _).ne']

private theorem hasDerivAt_log_odds {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x))) (1 / (u * (1 - u))) u := by
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have hq : HasDerivAt (fun x : ℝ ↦ x / (1 - x)) (1 / (1 - u) ^ 2) u := by
    convert (hasDerivAt_id' u).fun_div ((hasDerivAt_const u 1).fun_sub (hasDerivAt_id' u))
      h1u using 1; ring
  convert hq.log (div_ne_zero hu.1.ne' h1u) using 1; field_simp [hu.1.ne', h1u]

private theorem hasFDerivAt_phiFun_pair {k x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ phiFun p.1 (p.2 ^ (1 / p.1)))
      ((jFunKDerivX k x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (jFunDeriv2 k x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (k, x) := by
  have hu := rpow_inv_mem_Ioo hk hx; set u := x ^ (1 / k)
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have heq : (fun p : ℝ × ℝ ↦ phiFun p.1 (p.2 ^ (1 / p.1))) =ᶠ[𝓝 (k, x)]
      fun p ↦ (p.2 ^ (1 / p.1) * Real.log (p.2 ^ (1 / p.1) / (1 - p.2 ^ (1 / p.1)))) *
        (2 * p.1 * p.2)⁻¹ := by
    filter_upwards [IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_Ioi) ⟨hk, hx.1⟩] with p hp
    have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
    have hpu : 0 < p.2 ^ (1 / p.1) := Real.rpow_pos_of_pos hp2 _
    have hpow : (p.2 ^ (1 / p.1)) ^ (p.1 - 1) = p.2 / p.2 ^ (1 / p.1) := by
      rw [← Real.rpow_mul hp2.le, show (1 / p.1) * (p.1 - 1) = 1 - 1 / p.1 by
        field_simp [hp1.ne'], Real.rpow_sub hp2, Real.rpow_one]
    rw [phiFun_def, hpow, ← div_eq_mul_inv]; field_simp [hp1.ne', hp2.ne', hpu.ne']
  have hdu := hasFDerivAt_rpow_inv_pair hk hx.1
  have hdl := (hasDerivAt_log_odds hu).comp_hasFDerivAt (k, x) hdu
  have hnum := hdu.mul hdl
  have hden := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (k, x))).const_mul (2 : ℝ)).mul
    (hasFDerivAt_snd (𝕜 := ℝ))
  have hden_inv := (hasDerivAt_inv (mul_pos (mul_pos two_pos hk) hx.1).ne').comp_hasFDerivAt
    (k, x) hden
  have hq := (hnum.mul hden_inv).congr_of_eventuallyEq heq
  convert hq using 1
  have hx_eq : x = u ^ k := (rpow_inv_k hk hx.1.le).symm
  have hu_pow : u ^ k = u * u ^ (k - 1) := by
    calc u ^ k = u ^ (1 + (k - 1)) := by ring_nf
      _ = u * u ^ (k - 1) := by rw [Real.rpow_add hu.1, Real.rpow_one]
  have hu2 : u ^ (2 * k - 1) = u * (u ^ (k - 1)) ^ 2 := by
    calc u ^ (2 * k - 1) = u ^ (1 + (k - 1) * 2) := by ring_nf
      _ = u * u ^ ((k - 1) * (2 : ℕ)) := by rw [Real.rpow_add hu.1, Real.rpow_one]; norm_cast
      _ = u * (u ^ (k - 1)) ^ 2 := by rw [Real.rpow_mul hu.1.le, Real.rpow_natCast]
  apply ContinuousLinearMap.ext; intro p
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Function.comp_apply, Pi.mul_apply, jFunKDerivX_def, jFunDeriv2_def, wFun_def]
  rw [show x ^ (1 / k) = u from rfl, hx_eq, hu_pow, hu2]
  field_simp [hk.ne', hu.1.ne', h1u, (Real.rpow_pos_of_pos hu.1 _).ne']
  ring

private theorem hasDerivAt_jFunKDeriv {k x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (jFunKDeriv k) (jFunKDerivX k x) x := by
  have hu := rpow_inv_mem_Ioo hk hx; set u := x ^ (1 / k)
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have hh : HasDerivAt (fun v : ℝ ↦ -v * Real.log v * Real.log (v / (1 - v)))
      (-(Real.log u + 1) * Real.log (u / (1 - u)) - Real.log u / (1 - u)) u := by
    have h1 : HasDerivAt (fun v : ℝ ↦ -v * Real.log v) (-(Real.log u + 1)) u := by
      convert (hasDerivAt_id' u).neg.fun_mul (Real.hasDerivAt_log hu.1.ne') using 1
      simp only [Pi.neg_apply]; field_simp [hu.1.ne']; ring
    convert h1.fun_mul (hasDerivAt_log_odds hu) using 1; field_simp [hu.1.ne', h1u]; ring
  rw [show jFunKDeriv k = fun y ↦ (1 / (2 * k)) *
      ((fun v : ℝ ↦ -v * Real.log v * Real.log (v / (1 - v))) ∘ fun z : ℝ ↦ z ^ (1 / k)) y by
    funext y; simp only [Function.comp_apply]; rw [jFunKDeriv_def]; ring]
  convert (hh.comp x (Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl hx.1.ne'))).const_mul
    (1 / (2 * k)) using 1
  have hpow : x ^ (1 / k - 1) = ((x ^ (1 / k)) ^ (k - 1))⁻¹ := by
    rw [← Real.rpow_mul hx.1.le, ← Real.rpow_neg hx.1.le]; congr 1; field_simp [hk.ne']; ring
  rw [jFunKDerivX_def, hpow]
  change _ = _
  rw [show x ^ (1 / k) = u from rfl]
  field_simp [hk.ne', h1u, (Real.rpow_pos_of_pos hu.1 _).ne']

private theorem deriv_tOne_tTwo_eqns {k : ℝ} (hk : kZero < k) :
    jFunDeriv2 k (tOne k) * deriv tOne k =
        (jFunKDeriv k (tTwo k) - jFunKDeriv k (tOne k)) / (tTwo k - tOne k) -
          jFunKDerivX k (tOne k) ∧
      jFunDeriv2 k (tTwo k) * deriv tTwo k =
        (jFunKDeriv k (tTwo k) - jFunKDeriv k (tOne k)) / (tTwo k - tOne k) -
          jFunKDerivX k (tTwo k) := by
  have hk0 := hk_pos hk; have hx0 := tOne_mem_Ioo01 hk; have hy0 := tTwo_mem_Ioo01 hk
  have ht1 := (analyticAt_tOne hk).differentiableAt.hasDerivAt
  have ht2 := (analyticAt_tTwo hk).differentiableAt.hasDerivAt
  have hp1 := ((hasFDerivAt_phiFun_pair hk0 hx0).comp k
    ((hasDerivAt_id' k).hasFDerivAt.prodMk ht1.hasFDerivAt)).hasDerivAt
  have hp2 := ((hasFDerivAt_phiFun_pair hk0 hy0).comp k
    ((hasDerivAt_id' k).hasFDerivAt.prodMk ht2.hasFDerivAt)).hasDerivAt
  have hj1 := ((hasFDerivAt_jFun_pair hk0 hx0).comp k
    ((hasDerivAt_id' k).hasFDerivAt.prodMk ht1.hasFDerivAt)).hasDerivAt
  have hj2 := ((hasFDerivAt_jFun_pair hk0 hy0).comp k
    ((hasDerivAt_id' k).hasFDerivAt.prodMk ht2.hasFDerivAt)).hasDerivAt
  have heq1 : (fun s ↦ phiFun s (tOne s ^ (1 / s)) - phiFun s (tTwo s ^ (1 / s))) =ᶠ[𝓝 k] 0 := by
    filter_upwards [Ioi_mem_nhds hk] with s hs
    change phiFun s (tOne s ^ (1 / s)) - phiFun s (tTwo s ^ (1 / s)) = 0
    rw [tOne_rpow_inv hs, tTwo_rpow_inv hs, phiFun_qOne hs, phiFun_qTwo hs, sub_self]
  have heq2 : (fun s ↦ phiFun s (tOne s ^ (1 / s)) * tOne s -
      phiFun s (tTwo s ^ (1 / s)) * tTwo s + jFun s (tTwo s) - jFun s (tOne s)) =ᶠ[𝓝 k] 0 := by
    filter_upwards [Ioi_mem_nhds hk] with s hs
    simpa [coexistenceSystem_def] using congrArg Prod.snd (coexistenceSystem_tOne_tTwo hs)
  have hd1 := (hp1.sub hp2).congr_of_eventuallyEq heq1.symm |>.unique (hasDerivAt_const k (0 : ℝ))
  have hd2 := ((((hp1.mul ht1).sub (hp2.mul ht2)).add hj2).sub hj1).congr_of_eventuallyEq
    heq2.symm |>.unique (hasDerivAt_const k (0 : ℝ))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, one_mul, mul_one, Function.comp_apply] at hd1 hd2
  have hne : tTwo k - tOne k ≠ 0 := (sub_pos.mpr (tOne_tTwo_chain hk).2.1).ne'
  set A := jFunKDerivX k (tOne k) + jFunDeriv2 k (tOne k) * deriv tOne k
  have hAB : jFunKDerivX k (tTwo k) + jFunDeriv2 k (tTwo k) * deriv tTwo k = A := by linarith
  have hA : A = (jFunKDeriv k (tTwo k) - jFunKDeriv k (tOne k)) / (tTwo k - tOne k) := by
    rw [eq_div_iff hne]
    linear_combination -hd2 - tTwo k * hAB
  exact ⟨by linarith [hA], by linarith [hA, hAB]⟩

/-- Implicit derivative formula for `tOne` on `(kZero, ∞)`. -/
theorem hasDerivAt_tOne {k : ℝ} (hk : kZero < k) :
    HasDerivAt tOne (((jFunKDeriv k (tTwo k) - jFunKDeriv k (tOne k)) / (tTwo k - tOne k) -
      jFunKDerivX k (tOne k)) / jFunDeriv2 k (tOne k)) k := by
  have hd := (analyticAt_tOne hk).differentiableAt.hasDerivAt
  convert hd using 1
  rw [← (deriv_tOne_tTwo_eqns hk).1, mul_div_cancel_left₀ _ (jFun_deriv2_tOne_pos hk).ne']

/-- Implicit derivative formula for `tTwo` on `(kZero, ∞)`. -/
theorem hasDerivAt_tTwo {k : ℝ} (hk : kZero < k) :
    HasDerivAt tTwo (((jFunKDeriv k (tTwo k) - jFunKDeriv k (tOne k)) / (tTwo k - tOne k) -
      jFunKDerivX k (tTwo k)) / jFunDeriv2 k (tTwo k)) k := by
  have hd := (analyticAt_tTwo hk).differentiableAt.hasDerivAt
  convert hd using 1
  rw [← (deriv_tOne_tTwo_eqns hk).2, mul_div_cancel_left₀ _ (jFun_deriv2_tTwo_pos hk).ne']

/-- For `k > kZero`, `deriv tOne k < 0`. -/
theorem deriv_tOne_neg {k : ℝ} (hk : kZero < k) : deriv tOne k < 0 := by
  have hk0 := hk_pos hk; have hx0 := tOne_mem_Ioo01 hk; have hq1 := qOne_mem_Ioo01 hk
  have hq_eq : qOne =ᶠ[𝓝 k] (fun p : ℝ × ℝ ↦ p.2 ^ (1 / p.1)) ∘ fun s ↦ (s, tOne s) := by
    filter_upwards [Ioi_mem_nhds hk] with s hs; exact (tOne_rpow_inv hs).symm
  have ht1 := (analyticAt_tOne hk).differentiableAt.hasDerivAt
  have hq_diff : DifferentiableAt ℝ qOne k := by
    have hcomp := (hasFDerivAt_rpow_inv_pair hk0 hx0.1).comp k
      ((hasDerivAt_id' k).hasFDerivAt.prodMk ht1.hasFDerivAt)
    exact hcomp.differentiableAt.congr_of_eventuallyEq hq_eq
  have hq_nonpos : deriv qOne k ≤ 0 := by
    have hslope := hq_diff.hasDerivAt.tendsto_slope_zero_right
    refine le_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hle : qOne (k + h) ≤ qOne k :=
      (strictAntiOn_qOne hk (lt_trans hk (lt_add_of_pos_right k hh))
        (lt_add_of_pos_right k hh)).le
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.le) (sub_nonpos.mpr hle)
  have ht_eq : tOne =ᶠ[𝓝 k] fun s ↦ qOne s ^ s :=
    Filter.Eventually.of_forall fun s ↦ tOne_def s
  have hdt :=
    ((hq_diff.hasDerivAt.rpow (hasDerivAt_id' k) hq1.1).congr_of_eventuallyEq ht_eq).deriv
  rw [hdt]
  have hlog_neg : Real.log (qOne k) < 0 := Real.log_neg hq1.1 hq1.2
  have hterm1 : k * qOne k ^ (k - 1) * deriv qOne k ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk0.le (Real.rpow_nonneg hq1.1.le _)) hq_nonpos
  have hterm2 : qOne k ^ k * Real.log (qOne k) < 0 :=
    mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hq1.1 k) hlog_neg
  linarith

/-! ### 2. Strict Monotonicity of `tTwo` on `(kZero, ∞)` -/

private theorem deriv_tTwo_pos_of_le_eight {k : ℝ} (hk : kZero < k) (hk8 : k ≤ 8) :
    0 < deriv tTwo k := by
  have hk0 := hk_pos hk; have hk4 : 4 < k := lt_trans kZero_gt_four hk
  have ht := tOne_tTwo_chain hk
  have hpsi_anti : StrictAntiOn (fun u : ℝ ↦
      (-(Real.log u + 1) * Real.log (u / (1 - u)) - Real.log u / (1 - u)) / u ^ (k - 1))
      (Ioo (1 / 2) 1) := by
    have hcont : ContinuousOn (fun u : ℝ ↦
        (-(Real.log u + 1) * Real.log (u / (1 - u)) - Real.log u / (1 - u)) / u ^ (k - 1))
        (Ioo (1 / 2) 1) := fun u hu ↦ by
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
      exact (((((continuousAt_id.log hu0).add continuousAt_const).neg.mul
        ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1u).log
          (div_ne_zero hu0 h1u))).sub
        ((continuousAt_id.log hu0).div (continuousAt_const.sub continuousAt_id) h1u)).div
        (continuousAt_id.rpow continuousAt_const (Or.inl hu0))
        (Real.rpow_pos_of_pos (show 0 < u by linarith [hu.1]) _).ne').continuousWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) hcont fun u hu ↦ ?_
    rw [interior_Ioo] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, hu.2⟩
    have hd1 : HasDerivAt (fun v : ℝ ↦ -(Real.log v + 1)) (-(1 / u)) u := by
      convert ((Real.hasDerivAt_log hu0.ne').add_const (1 : ℝ)).neg using 1; simp [one_div]
    have hd2 : HasDerivAt (fun v : ℝ ↦ Real.log v / (1 - v))
        ((1 - u + u * Real.log u) / (u * (1 - u) ^ 2)) u := by
      convert (Real.hasDerivAt_log hu0.ne').fun_div
        ((hasDerivAt_const u 1).fun_sub (hasDerivAt_id' u)) h1u.ne' using 1
      field_simp [hu0.ne', h1u.ne']; ring
    have hd_num := (hd1.fun_mul (hasDerivAt_log_odds hu01)).fun_sub hd2
    have hd_all := hd_num.fun_div (Real.hasDerivAt_rpow_const (p := k - 1) (Or.inl hu0.ne'))
      (Real.rpow_pos_of_pos hu0 (k - 1)).ne'
    rw [hd_all.deriv]
    have hpow1 : u ^ (k - 1) = u ^ k / u := by rw [Real.rpow_sub hu0, Real.rpow_one]
    have hpow2 : u ^ (k - 1 - 1) = u ^ k / (u * u) := by
      rw [Real.rpow_sub hu0, Real.rpow_one, hpow1, div_div]
    have hnum_eq :
        (((-(1 / u) * Real.log (u / (1 - u)) + -(Real.log u + 1) * (1 / (u * (1 - u))) -
            (1 - u + u * Real.log u) / (u * (1 - u) ^ 2)) * u ^ (k - 1) -
          (-(Real.log u + 1) * Real.log (u / (1 - u)) - Real.log u / (1 - u)) *
            ((k - 1) * u ^ (k - 1 - 1))) / (u ^ (k - 1)) ^ 2) =
        (((k - 1) * (1 + Real.log u) - 1) * Real.log (u / (1 - u)) +
          ((k - 2) * Real.log u - 2 - u * Real.log u / (1 - u)) / (1 - u)) / u ^ k := by
      rw [hpow1, hpow2]; field_simp [hu0.ne', h1u.ne', (Real.rpow_pos_of_pos hu0 k).ne']; ring
    rw [hnum_eq]
    refine div_neg_of_neg_of_pos ?_ (Real.rpow_pos_of_pos hu0 k)
    have hlogu_neg : Real.log u < 0 := Real.log_neg hu0 hu.2
    have hlog_odds_pos : 0 < Real.log (u / (1 - u)) :=
      Real.log_pos ((one_lt_div h1u).mpr (by linarith [hu.1]))
    have hterm1 : ((k - 1) * (1 + Real.log u) - 1) * Real.log (u / (1 - u)) <
        (k - 2) * Real.log (u / (1 - u)) :=
      mul_lt_mul_of_pos_right (by nlinarith) hlog_odds_pos
    have hinv_u : -(u * Real.log u / (1 - u)) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hu0)
      rw [one_div, Real.log_inv] at h
      rw [show -(u * Real.log u / (1 - u)) = (-u * Real.log u) / (1 - u) by ring, div_le_one h1u]
      nlinarith [mul_inv_cancel₀ hu0.ne', mul_le_mul_of_nonneg_left h hu0.le]
    have hlogu_le : Real.log u ≤ -(1 - u) := by
      linarith [Real.log_le_sub_one_of_pos hu0]
    have hterm2 : ((k - 2) * Real.log u - 2 - u * Real.log u / (1 - u)) / (1 - u) ≤
        -(k - 2) - 1 / (1 - u) := by
      rw [show -(k - 2) - 1 / (1 - u) = (-(k - 2) * (1 - u) - 1) / (1 - u) by
        field_simp [h1u.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith) h1u.le
    set t := 1 / (1 - u)
    have ht_gt2 : 2 < t := by
      dsimp only [t]; rw [lt_div_iff₀ h1u]; linarith [hu.1]
    have hodds_t : u / (1 - u) = t - 1 := by dsimp only [t]; field_simp [h1u.ne']; ring
    have hlog6 : Real.log 6 < 2 := by
      have hexp : (6 : ℝ) < Real.exp 2 := by
        rw [show Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
        calc (6 : ℝ) < (2.7 : ℝ) ^ (2 : ℕ) := by norm_num
          _ < (Real.exp 1) ^ (2 : ℕ) := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9])
              (by norm_num) (by norm_num)
      linarith [Real.log_lt_log (by norm_num) hexp, Real.log_exp 2]
    have hlogt : Real.log (t - 1) ≤ (t - 1) / 6 + Real.log 6 - 1 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < (t - 1) / 6 by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at h; linarith
    rw [hodds_t] at hterm1 ⊢
    nlinarith
  obtain ⟨c, hcIoo, hcmvt⟩ := exists_hasDerivAt_eq_slope (jFunKDeriv k) (jFunKDerivX k) ht.2.1
    (fun x hx ↦ (hasDerivAt_jFunKDeriv hk0 ⟨(tOne_mem_Ioo01 hk).1.trans_le hx.1,
      hx.2.trans_lt ht.2.2⟩).continuousAt.continuousWithinAt)
    fun x hx ↦ hasDerivAt_jFunKDeriv hk0 ⟨(tOne_mem_Ioo01 hk).1.trans hx.1, hx.2.trans ht.2.2⟩
  have hc_lt : jFunKDerivX k (tTwo k) < jFunKDerivX k c := by
    have hinv : 0 < 1 / k := one_div_pos.mpr hk0
    have hcu : c ^ (1 / k) ∈ Ioo (1 / 2 : ℝ) 1 :=
      ⟨(qOne_qTwo_chain hk).1.trans (tOne_rpow_inv hk ▸ Real.rpow_lt_rpow (tOne_mem_Ioo01 hk).1.le
        hcIoo.1 hinv), Real.rpow_lt_one ((tOne_mem_Ioo01 hk).1.trans hcIoo.1).le
        (hcIoo.2.trans ht.2.2) hinv⟩
    have htu : tTwo k ^ (1 / k) ∈ Ioo (1 / 2 : ℝ) 1 := by
      rw [tTwo_rpow_inv hk]
      have hq := qOne_qTwo_chain hk
      exact ⟨by linarith [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1], hq.2.2.2.2.2⟩
    have hlt_u := Real.rpow_lt_rpow ((tOne_mem_Ioo01 hk).1.trans hcIoo.1).le hcIoo.2 hinv
    rw [jFunKDerivX_def, jFunKDerivX_def, mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (hpsi_anti hcu htu hlt_u)
      (one_div_pos.mpr (mul_pos two_pos (sq_pos_of_pos hk0)))
  have hmul := (deriv_tOne_tTwo_eqns hk).2
  rw [← hcmvt] at hmul
  have hpos : 0 < jFunDeriv2 k (tTwo k) * deriv tTwo k := by linarith
  exact pos_of_mul_pos_right hpos (jFun_deriv2_tTwo_pos hk).le

private theorem negMulLog_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ -x * Real.log x) (Ioc 0 (1 / Real.exp 1)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -x * Real.log x) (Ioc 0 (1 / Real.exp 1)) := fun x hx ↦
    ((continuousAt_id.neg).mul (continuousAt_id.log hx.1.ne')).continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hd : HasDerivAt (fun y : ℝ ↦ -y * Real.log y) (-(Real.log x + 1)) x := by
    convert (hasDerivAt_id' x).neg.fun_mul (Real.hasDerivAt_log hx.1.ne') using 1
    simp only [Pi.neg_apply]; field_simp [hx.1.ne']; ring
  rw [hd.deriv]
  have hlt := Real.log_lt_log hx.1 hx.2
  rw [one_div, Real.log_inv, Real.log_exp] at hlt; linarith

private theorem qOne_lt_three_fifths_of_ge_eight {k : ℝ} (hk8 : 8 ≤ k) :
    qOne k < 3 / 5 := by
  have hk : kZero < k := lt_of_lt_of_le (lt_trans kZero_bounds.2 (by norm_num)) hk8
  have hlog32 : (2 / 5 : ℝ) < Real.log (3 / 2) := by
    have hexp : Real.exp 2 < (3 / 2 : ℝ) ^ (5 : ℕ) := by
      rw [show Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
      calc (Real.exp 1) ^ (2 : ℕ) < (2.72 : ℝ) ^ (2 : ℕ) :=
            pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
        _ < (3 / 2 : ℝ) ^ (5 : ℕ) := by norm_num
    have h := Real.log_lt_log (Real.exp_pos 2) hexp
    rw [Real.log_exp, Real.log_pow] at h; push_cast at h; linarith
  have hw35 : wFun k (3 / 5) < 0 := by
    rw [wFun_def, show (1 : ℝ) - 3 / 5 = 2 / 5 by norm_num,
      show (3 / 5 : ℝ) / (2 / 5) = 3 / 2 by norm_num, show (1 : ℝ) / (2 / 5) = 5 / 2 by norm_num]
    nlinarith
  have ha1 : aOne k < 3 / 5 := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, wFun_aOne hk] at hw35; linarith
    · linarith [wFun_pos_of_lt_aOne hk ⟨by norm_num, hlt⟩]
  exact (qOne_qTwo_chain hk).2.1.trans ha1

private theorem nine_tenths_lt_qTwo_of_ge_eight {k : ℝ} (hk8 : 8 ≤ k) :
    9 / 10 < qTwo k := by
  have hk : kZero < k := lt_of_lt_of_le (lt_trans kZero_bounds.2 (by norm_num)) hk8
  have hlog9 : (2 : ℝ) < Real.log 9 := by
    have hexp : Real.exp 2 < 9 := by
      rw [show Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
      calc (Real.exp 1) ^ (2 : ℕ) < (2.72 : ℝ) ^ (2 : ℕ) :=
            pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
        _ < 9 := by norm_num
    linarith [Real.log_lt_log (Real.exp_pos 2) hexp, Real.log_exp 2]
  have hw910 : wFun k (9 / 10) < 0 := by
    rw [wFun_def, show (1 : ℝ) - 9 / 10 = 1 / 10 by norm_num,
      show (9 / 10 : ℝ) / (1 / 10) = 9 by norm_num, show (1 : ℝ) / (1 / 10) = 10 by norm_num]
    nlinarith
  have ha2 : 9 / 10 < aTwo k := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, wFun_aTwo hk] at hw910; linarith
    · linarith [wFun_pos_of_gt_aTwo hk ⟨hlt, by norm_num⟩]
  exact ha2.trans (qOne_qTwo_chain hk).2.2.2.2.1

private theorem thetaHat_mul_one_sub_tOne_lt {k : ℝ} (hk : kZero < k) :
    thetaHat k * (1 - tOne k) < Real.log 2 / 2 := by
  have hmax := ((isLMax_def _ _ _).mp ((isLMax_iff_of_eq_thetaHat hk).mpr (Or.inl (qOne_def k)))).2
    1 (by norm_num)
  rw [lFun_one, lFun_def, ← tOne_def] at hmax
  have hI : -(Real.log 2 / 2) < bernoulliEntropy (qOne k) :=
    bernoulliEntropy_half ▸ strictMonoOn_bernoulliEntropy (by norm_num)
      ⟨(qOne_qTwo_chain hk).1.le, (qOne_mem_Ioo01 hk).2.le⟩ (qOne_qTwo_chain hk).1
  linarith

private theorem deriv_tTwo_pos_of_ge_eight {k : ℝ} (hk8 : 8 ≤ k) : 0 < deriv tTwo k := by
  have hk : kZero < k := lt_of_lt_of_le (lt_trans kZero_bounds.2 (by norm_num)) hk8
  have hk0 := hk_pos hk; have hθ := thetaHat_pos hk
  have ht := tOne_tTwo_chain hk; have ht1 := tOne_mem_Ioo01 hk; have ht2 := tTwo_mem_Ioo01 hk
  have hq1 := qOne_mem_Ioo01 hk; have hq2 := qTwo_mem_Ioo01 hk
  have hg_eq : ∀ {t q : ℝ}, 0 < t → t ^ (1 / k) = q → phiFun k q = thetaHat k →
      jFunKDeriv k t = (thetaHat k / k) * (-t * Real.log t) := fun {t q} htp htr hqp ↦ by
    have hqpos : 0 < q := htr ▸ Real.rpow_pos_of_pos htp _
    have hqp' : Real.log (q / (1 - q)) = 2 * k * thetaHat k * q ^ (k - 1) := by
      rw [← hqp, phiFun_def]; field_simp [hk0.ne', (Real.rpow_pos_of_pos hqpos _).ne']
    have hlogq : Real.log q = Real.log t / k := by
      rw [← htr, Real.log_rpow htp]; ring
    have hqpow : q * q ^ (k - 1) = t := by
      rw [← Real.rpow_one_add' hqpos.le (by linarith), show 1 + (k - 1) = k by ring,
        ← htr, rpow_inv_k hk0 htp.le]
    rw [jFunKDeriv_def, htr, hqp', hlogq]
    calc -(1 / (2 * k)) * q * (Real.log t / k) * (2 * k * thetaHat k * q ^ (k - 1))
        = (thetaHat k / k) * (-(q * q ^ (k - 1)) * Real.log t) := by field_simp [hk0.ne']
      _ = (thetaHat k / k) * (-t * Real.log t) := by rw [hqpow]
  have hlog9 : (2 : ℝ) < Real.log 9 := by
    have hexp : Real.exp 2 < 9 := by
      rw [show Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
      calc (Real.exp 1) ^ (2 : ℕ) < (2.72 : ℝ) ^ (2 : ℕ) :=
            pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
        _ < 9 := by norm_num
    linarith [Real.log_lt_log (Real.exp_pos 2) hexp, Real.log_exp 2]
  have hq2_910 : 9 / 10 < qTwo k := nine_tenths_lt_qTwo_of_ge_eight hk8
  have h1q2 : 0 < 1 - qTwo k := sub_pos.mpr hq2.2
  have hodds2 : 2 < Real.log (qTwo k / (1 - qTwo k)) :=
    lt_trans hlog9 (Real.log_lt_log (by norm_num)
      (by rw [lt_div_iff₀ h1q2]; linarith))
  have hg2' : jFunKDerivX k (tTwo k) = (thetaHat k / k) *
      (-(Real.log (qTwo k) + 1) -
        Real.log (qTwo k) / ((1 - qTwo k) * Real.log (qTwo k / (1 - qTwo k)))) := by
    have hqp : Real.log (qTwo k / (1 - qTwo k)) =
        2 * k * thetaHat k * qTwo k ^ (k - 1) := by
      rw [← phiFun_qTwo hk, phiFun_def]; field_simp [hk0.ne', (Real.rpow_pos_of_pos hq2.1 _).ne']
    rw [jFunKDerivX_def, tTwo_rpow_inv hk, hqp]
    field_simp [hk0.ne', hθ.ne', h1q2.ne', (Real.rpow_pos_of_pos hq2.1 _).ne']
  have hq1_35 : qOne k < 3 / 5 := qOne_lt_three_fifths_of_ge_eight hk8
  have ht1_50 : tOne k < 1 / 50 := by
    rw [tOne_def]
    calc qOne k ^ k < (3 / 5 : ℝ) ^ k := Real.rpow_lt_rpow hq1.1.le hq1_35 hk0
      _ ≤ (3 / 5 : ℝ) ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk8
      _ = (3 / 5 : ℝ) ^ (8 : ℕ) := Real.rpow_natCast _ 8
      _ < 1 / 50 := by norm_num
  have hlog50 : Real.log 50 < 4 := by
    have hexp : (50 : ℝ) < Real.exp 4 := by
      rw [show Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
      calc (50 : ℝ) < (2.7 : ℝ) ^ (4 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (4 : ℕ) := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9])
            (by norm_num) (by norm_num)
    linarith [Real.log_lt_log (by norm_num) hexp, Real.log_exp 4]
  have h1_50_le : (1 / 50 : ℝ) ≤ 1 / Real.exp 1 :=
    one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hneg_t1 : -tOne k * Real.log (tOne k) < 2 / 25 := by
    have hlt := negMulLog_strictMonoOn ⟨ht1.1, ht1_50.le.trans h1_50_le⟩
      ⟨by norm_num, h1_50_le⟩ ht1_50
    dsimp only at hlt; rw [one_div, Real.log_inv] at hlt; linarith
  have hθ_ub : thetaHat k < 9 / 25 := by
    have h := thetaHat_mul_one_sub_tOne_lt hk
    nlinarith [Real.log_two_lt_d9]
  have hlog10 : Real.log 10 < 3 := by
    have hexp : (10 : ℝ) < Real.exp 3 := by
      rw [show Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
      calc (10 : ℝ) < (2.7 : ℝ) ^ (3 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (3 : ℕ) := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9])
            (by norm_num) (by norm_num)
    linarith [Real.log_lt_log (by norm_num) hexp, Real.log_exp 3]
  have hI910 : -(1 / 5 : ℝ) < bernoulliEntropy (9 / 10) := by
    rw [bernoulliEntropy_def, show (1 : ℝ) - 9 / 10 = 1 / 10 by norm_num]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
    rw [show (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv,
      show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hθt2 : (7 / 50 : ℝ) < thetaHat k * tTwo k := by
    have hmax := ((isLMax_def _ _ _).mp ((isLMax_iff_of_eq_thetaHat hk).mpr
      (Or.inr (qTwo_def k)))).2 (1 / 2) (by norm_num)
    rw [lFun_half, lFun_def, ← tTwo_def] at hmax
    have hI := strictMonoOn_bernoulliEntropy (by norm_num) ⟨by linarith, hq2.2.le⟩ hq2_910
    have hpos_half : 0 < thetaHat k * (1 / 2 : ℝ) ^ k :=
      mul_pos hθ (Real.rpow_pos_of_pos (by norm_num) k)
    linarith [Real.log_two_gt_d9]
  have ht2_sub_t1 : (9 / 25 : ℝ) < tTwo k - tOne k := by nlinarith
  have hA : (1 / 3 : ℝ) < 1 + Real.log (qTwo k) +
      Real.log (qTwo k) / ((1 - qTwo k) * Real.log (qTwo k / (1 - qTwo k))) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hq2.1)
    rw [Real.log_inv] at h1
    have hlog_lb : -((1 - qTwo k) / qTwo k) ≤ Real.log (qTwo k) := by
      have : 1 / qTwo k - 1 = (1 - qTwo k) / qTwo k := by field_simp [hq2.1.ne']
      rw [one_div] at this; linarith
    have hlog_gt : -(1 / 9 : ℝ) < Real.log (qTwo k) := by
      have : (1 - qTwo k) / qTwo k < 1 / 9 := by rw [div_lt_div_iff₀ hq2.1 (by norm_num)]; linarith
      linarith
    have hq2_div : -(5 / 9 : ℝ) <
        Real.log (qTwo k) / ((1 - qTwo k) * Real.log (qTwo k / (1 - qTwo k))) := by
      have hden_pos : 0 < (1 - qTwo k) * Real.log (qTwo k / (1 - qTwo k)) :=
        mul_pos h1q2 (by linarith)
      have hstep1 : -(1 / (qTwo k * Real.log (qTwo k / (1 - qTwo k)))) ≤
          Real.log (qTwo k) / ((1 - qTwo k) * Real.log (qTwo k / (1 - qTwo k))) := by
        have hpos_ql : 0 < qTwo k * Real.log (qTwo k / (1 - qTwo k)) :=
          mul_pos hq2.1 (by linarith)
        rw [← neg_div, div_le_div_iff₀ hpos_ql hden_pos]
        have : -((1 - qTwo k) * Real.log (qTwo k / (1 - qTwo k))) ≤
            Real.log (qTwo k) * (qTwo k * Real.log (qTwo k / (1 - qTwo k))) := by
          have hm := mul_le_mul_of_nonneg_left hlog_lb hpos_ql.le
          have heq : qTwo k * Real.log (qTwo k / (1 - qTwo k)) * -((1 - qTwo k) / qTwo k) =
              -((1 - qTwo k) * Real.log (qTwo k / (1 - qTwo k))) := by
            field_simp [hq2.1.ne']
          linarith
        linarith
      have hstep2 : (9 / 5 : ℝ) < qTwo k * Real.log (qTwo k / (1 - qTwo k)) := by nlinarith
      have hstep3 : 1 / (qTwo k * Real.log (qTwo k / (1 - qTwo k))) < 5 / 9 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    linarith
  have hratio : (-tOne k * Real.log (tOne k)) / (tTwo k - tOne k) < 2 / 9 := by
    rw [div_lt_iff₀ (sub_pos.mpr ht.2.1)]; nlinarith
  have hmul := (deriv_tOne_tTwo_eqns hk).2
  rw [hg_eq ht2.1 (tTwo_rpow_inv hk) (phiFun_qTwo hk),
    hg_eq ht1.1 (tOne_rpow_inv hk) (phiFun_qOne hk), hg2'] at hmul
  have hpos_t2 : 0 < -tTwo k * Real.log (tTwo k) :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht2.1) (Real.log_neg ht2.1 ht2.2)
  have hrhs_pos : 0 < jFunDeriv2 k (tTwo k) * deriv tTwo k := by
    rw [hmul, show ((thetaHat k / k) * (-tTwo k * Real.log (tTwo k)) -
        (thetaHat k / k) * (-tOne k * Real.log (tOne k))) / (tTwo k - tOne k) -
        (thetaHat k / k) * (-(Real.log (qTwo k) + 1) -
          Real.log (qTwo k) / ((1 - qTwo k) * Real.log (qTwo k / (1 - qTwo k)))) =
        (thetaHat k / k) * ((-tTwo k * Real.log (tTwo k)) / (tTwo k - tOne k) +
          (1 + Real.log (qTwo k) +
            Real.log (qTwo k) / ((1 - qTwo k) * Real.log (qTwo k / (1 - qTwo k))) -
            (-tOne k * Real.log (tOne k)) / (tTwo k - tOne k))) by ring]
    exact mul_pos (div_pos hθ hk0) (add_pos (div_pos hpos_t2 (sub_pos.mpr ht.2.1)) (by linarith))
  exact pos_of_mul_pos_right hrhs_pos (jFun_deriv2_tTwo_pos hk).le

/-- For every `k > kZero`, `0 < deriv tTwo k`. -/
theorem deriv_tTwo_pos {k : ℝ} (hk : kZero < k) : 0 < deriv tTwo k :=
  (le_or_gt k 8).elim (deriv_tTwo_pos_of_le_eight hk) fun hgt ↦ deriv_tTwo_pos_of_ge_eight hgt.le

/-- The upper coexistence subgraph density `tTwo` is strictly increasing on `(kZero, ∞)`. -/
theorem strictMonoOn_tTwo : StrictMonoOn tTwo (Ioi kZero) :=
  strictMonoOn_of_deriv_pos (convex_Ioi kZero)
    (fun _ hk ↦ (analyticAt_tTwo hk).continuousAt.continuousWithinAt)
    fun _ hk ↦ deriv_tTwo_pos (by rwa [interior_Ioi] at hk)

end Papers.arxiv_2107_04351
