module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05073.ClusterFunctions
public import Papers.arxiv_2104_05073.IsingMagnetization
public import Papers.arxiv_2104_05073.StripGeometry
public import Papers.arxiv_2104_05073.StripKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Errata Counterexamples and Exact Identities for `arXiv:2104.05073v1`

This module formalizes genuine-carrier counterexamples and exact repaired identities for the
errata identified in Alessio Squarcini, *"Multipoint correlation functions at phase separation.
Exact results from field theory"*, `arXiv:2104.05073v1` (`multipoint.tex`), complementing the
counterexamples already proved in `SubleadingCorrections`, `TripletCorrelations`, and
`TripletCollinearAndPotts`, all under standard Lean axioms.

## Main declarations

* Lemma `lemma` (`multipoint.tex`, lines 899–902): `blockFun_zero_not_tendsto_zero_atBot`,
  `blockFun_one_two_not_tendsto_zero_atBot`.
* Sec. 4.1 (`(11042021_1928)`, line 2085): `isingMagOrderInvR_ne_omitted_prefactor`.
* Appendix A (`multipoint.tex`, lines 2414, 2471, 2477–2478, 2485, 2504):
  `precisionMatrixB_superdiag_ne_zero`, `precisionMatrixB_zeroed_superdiag_mul_inv_ne_one`,
  `normFactorN_eq_det_corrMatrix`, `normFactorN_ne_kappa_num`,
  `chi_mulVec_corrMatrix_ne_quadFormB`, `spectralFunctional_one_ne_exp_chi_corrMatrix`,
  `passageProb_eq_prod_div_kappa_mul_gaussianPDF`, `passageProb_ne_kappa_num`,
  `spectralFunctional_one_ne_kappa_num`, `integral_printedPassageProb_ne_one`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  Sec. 2.2 (``, lines 899–902), Sec. 4.1 (`(11042021_1928)`, line 2085), and
  Appendix A (lines 2409–2416, 2471, `(30012021_0947)` lines 2477–2478, `(30012021_0950)` line
  2485, normalization integral line 2504).

## Formalization Notes

* Every theorem in this file witnesses a concrete discrepancy in `arXiv:2104.05073v1` (alongside
  `spinConnectedSubleading_two_ne_unsigned_eta_sum`, `interfacePairCorrelator_ne_unscaled_arcsin`,
  `probSubleadingCorrelator_symmetricTriplet_zero_ne_halved`, `tripletCorrelator_potts_ne_negated`,
  and `tripletCorrelator_potts_boundary_ne_alt_signs` in their respective section modules).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Matrix Topology

namespace Papers.arxiv_2104_05073

private def errataConfigOne : StripConfig 1 where
  R := 4
  m := 1
  x := ![1]
  y := ![1]
  hR := by norm_num
  hm := by norm_num
  hy_top _ := by norm_num
  hy_strictAnti := fun i j hij => by fin_cases i; fin_cases j; cases hij
  hy_bot _ := by norm_num

private def errataConfigTwo : StripConfig 2 where
  R := 4
  m := 1
  x := ![1, 0]
  y := ![1, -1]
  hR := by norm_num
  hm := by norm_num
  hy_top _ := by norm_num
  hy_strictAnti := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  hy_bot _ := by norm_num

private lemma errataConfigOne_tau0 : errataConfigOne.tau 0 = 1 / 2 := by
  simp [StripConfig.tau_def, rescaledY_def, errataConfigOne]; norm_num

private lemma errataConfigOne_kappa_sq : kappaFactor (errataConfigOne.tau 0) ^ 2 = 3 / 4 := by
  rw [kappaFactor_sq (by rw [errataConfigOne_tau0]; norm_num), errataConfigOne_tau0]; norm_num

private lemma errataConfigTwo_tau0 : errataConfigTwo.tau 0 = 1 / 2 := by
  simp [StripConfig.tau_def, rescaledY_def, errataConfigTwo]; norm_num

private lemma errataConfigTwo_tau1 : errataConfigTwo.tau 1 = -(1 / 2) := by
  simp [StripConfig.tau_def, rescaledY_def, errataConfigTwo]; norm_num

private lemma errataConfigTwo_eta0_sq : errataConfigTwo.eta 0 ^ 2 = 1 / 2 := by
  have hx0 : errataConfigTwo.x 0 = 1 := rfl
  have hlam2 : corrScale errataConfigTwo.R errataConfigTwo.m ^ 2 = 2 := by
    rw [corrScale_sq errataConfigTwo.hR.le errataConfigTwo.hm.le]; norm_num [errataConfigTwo]
  rw [StripConfig.eta_def, rescaledX_def, hx0, div_pow, one_pow, hlam2]

private lemma errataConfigTwo_chi_corr :
    errataConfigTwo.chi ⬝ᵥ errataConfigTwo.corrMatrix.mulVec errataConfigTwo.chi = 2 / 3 := by
  have hκ0 : kappaFactor (errataConfigTwo.tau 0) ^ 2 = 3 / 4 := by
    rw [kappaFactor_sq (by rw [errataConfigTwo_tau0]; norm_num), errataConfigTwo_tau0]; norm_num
  have hχ1 : errataConfigTwo.chi 1 = 0 := by
    have hx1 : errataConfigTwo.x 1 = 0 := rfl
    simp [StripConfig.chi_def, chiVar_def, rescaledX_def, hx1]
  have hχ0_sq : errataConfigTwo.chi 0 ^ 2 = 2 / 3 := by
    have hch : errataConfigTwo.chi 0 =
        errataConfigTwo.eta 0 / kappaFactor (errataConfigTwo.tau 0) := rfl
    rw [hch, div_pow, errataConfigTwo_eta0_sq, hκ0]; norm_num
  have hR00 : errataConfigTwo.corrMatrix 0 0 = 1 := by
    simp [StripConfig.corrMatrix_def, bridgeCorrMatrix_def,
      bridgeCorrCoeff_self (errataConfigTwo.abs_tau_lt_one 0)]
  simp only [dotProduct, Fin.sum_univ_two, hχ1, zero_mul, mul_zero, add_zero, Matrix.mulVec]
  rw [hR00, one_mul, ← sq, hχ0_sq]

private lemma errataConfigTwo_quadFormB :
    quadFormB errataConfigTwo.eta errataConfigTwo.tau = 3 / 4 := by
  have hd0 : deltaTau errataConfigTwo.tau 0 = 1 / 2 := by
    simp [deltaTau_def, tauAug_def, errataConfigTwo_tau0]; norm_num
  have hd1 : deltaTau errataConfigTwo.tau 1 = 1 := by
    simp [deltaTau_def, tauAug_def, errataConfigTwo_tau0, errataConfigTwo_tau1]; norm_num
  have hd2 : deltaTau errataConfigTwo.tau 2 = 1 / 2 := by
    simp [deltaTau_def, tauAug_def, errataConfigTwo_tau1]; norm_num
  have hη1 : errataConfigTwo.eta 1 = 0 := by
    have hx1 : errataConfigTwo.x 1 = 0 := rfl
    simp [StripConfig.eta_def, rescaledX_def, hx1]
  rw [quadFormB_def, Fin.sum_univ_three, hd0, hd1, hd2]
  have h0 : etaAug errataConfigTwo.eta (Fin.castSucc (0 : Fin 3)) = 0 := rfl
  have h1 : etaAug errataConfigTwo.eta (Fin.succ (0 : Fin 3)) = errataConfigTwo.eta 0 := rfl
  have h1' : etaAug errataConfigTwo.eta (Fin.castSucc (1 : Fin 3)) = errataConfigTwo.eta 0 := rfl
  have h2 : etaAug errataConfigTwo.eta (Fin.succ (1 : Fin 3)) = errataConfigTwo.eta 1 := rfl
  have h2' : etaAug errataConfigTwo.eta (Fin.castSucc (2 : Fin 3)) = errataConfigTwo.eta 1 := rfl
  have h3 : etaAug errataConfigTwo.eta (Fin.succ (2 : Fin 3)) = 0 := rfl
  rw [h0, h1, h1', h2, h2', h3, hη1, sub_zero, zero_sub, zero_sub, neg_sq,
    errataConfigTwo_eta0_sq]
  norm_num

/-! ### 1. Block-Function Limit Lemma (`multipoint.tex`, lines 899–902) -/

section BlockLimitErrata

/-- Counterexample to Lemma `lemma` (`multipoint.tex`, lines 899–902) for `p = 0`: `blockFun 0`
equals `1` identically, so its `x_j → -∞` limit is `1 ≠ 0` on every `StripConfig (n + 1)`. -/
theorem blockFun_zero_not_tendsto_zero_atBot {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    ¬ Tendsto
      (fun t => blockFun 0 (n + 1) c.corrMatrix (Function.update (fun k => √2 * c.chi k) j t))
      atBot (𝓝 0) := by
  simp_rw [blockFun_zero]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Counterexample to Lemma `lemma` (`multipoint.tex`, lines 899–902) for `1 ≤ p < n`: for `p = 1`
and `n = 2` on a genuine `StripConfig 2` with `x₁ = 0`, `blockFun 1 2` converges to
`blockFun 1 1 = 1 / 2 ≠ 0` as `x₂ → -∞`. -/
theorem blockFun_one_two_not_tendsto_zero_atBot :
    ∃ c : StripConfig 2,
      ¬ Tendsto
        (fun t => blockFun 1 2 c.corrMatrix (Function.update (fun j => √2 * c.chi j) 1 t))
        atBot (𝓝 0) := by
  let c : StripConfig 2 := uniformStripConfig 2 4 1 (by norm_num) (by norm_num) ![0, 0]
  refine ⟨c, fun hzero => ?_⟩
  have hlim := tendsto_blockFun_atBot 1 (1 : Fin 2) c.corrMatrix_posSemidef
    (fun j => √2 * c.chi j)
  have heq := tendsto_nhds_unique hlim hzero
  have hS00 : (c.corrMatrix.submatrix (removeIdx 1) (removeIdx 1)) 0 0 = 1 := by
    simp [StripConfig.corrMatrix_def, bridgeCorrMatrix_def,
      bridgeCorrCoeff_self (c.abs_tau_lt_one (removeIdx 1 0))]
  have hx0 : c.x (removeIdx 1 0) = 0 := by simp [c, uniformStripConfig_def, removeIdx_def]
  have hz0 : ((fun j => √2 * c.chi j) ∘ removeIdx 1) 0 = 0 := by
    simp [Function.comp_apply, StripConfig.chi_def, chiVar_def, rescaledX_def, hx0]
  rw [blockFun_self, gaussianCDF_finOne _ hS00, hz0, zero_div, TauCeti.Real.erf_zero, add_zero]
    at heq
  norm_num at heq

end BlockLimitErrata

/-! ### 2. `O(R⁻¹)` Ising Magnetization Prefactor (`(11042021_1928)`, line 2085) -/

section IsingMagnetizationErratum

/-- Counterexample to `(11042021_1928)` (`multipoint.tex`, line 2085): omitting `1 / (√π * κ ^ 2)`
disagrees with `isingMagOrderInvR` on a non-degenerate `StripConfig 1` (`x = 1`, `y = 1`, `R = 4`).
-/
theorem isingMagOrderInvR_ne_omitted_prefactor :
    ∃ (c : StripConfig 1) (M f₂ : ℝ),
      isingMagOrderInvR M f₂ c ≠
        M * TauCeti.Real.erf (c.chi 0) +
          M / (c.m * c.R) * (2 / 3 + 4 * f₂ * (1 + c.tau 0 ^ 2)) *
            c.chi 0 * Real.exp (-(c.chi 0) ^ 2) := by
  refine ⟨errataConfigOne, 1, 0, fun heq => ?_⟩
  rw [isingMagOrderInvR_def] at heq
  have hχ_pos : 0 < errataConfigOne.chi 0 := by
    have hx : errataConfigOne.x 0 = 1 := rfl
    have hlam : 0 < corrScale errataConfigOne.R errataConfigOne.m :=
      corrScale_pos errataConfigOne.hR errataConfigOne.hm
    have hκ : 0 < kappaFactor (errataConfigOne.tau 0) :=
      kappaFactor_pos (errataConfigOne.abs_tau_lt_one 0)
    rw [StripConfig.chi_def, chiVar_def, rescaledX_def, ← StripConfig.tau_def, hx]
    exact div_pos (div_pos one_pos hlam) hκ
  have hdiff :
      (1 / (√Real.pi * kappaFactor (errataConfigOne.tau 0) ^ 2) - 1) *
        ((2 / 3 : ℝ) / (errataConfigOne.m * errataConfigOne.R) *
          errataConfigOne.chi 0 * Real.exp (-(errataConfigOne.chi 0) ^ 2)) = 0 := by
    linear_combination heq
  have hsqrt_pi : (3 / 2 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hden : 1 < √Real.pi * kappaFactor (errataConfigOne.tau 0) ^ 2 := by
    rw [errataConfigOne_kappa_sq]; linarith
  have hfac1 : 1 / (√Real.pi * kappaFactor (errataConfigOne.tau 0) ^ 2) - 1 ≠ 0 :=
    sub_ne_zero.mpr (div_lt_one (by positivity) |>.mpr hden |>.ne)
  have hR_pos : 0 < errataConfigOne.R := errataConfigOne.hR
  have hm_pos : 0 < errataConfigOne.m := errataConfigOne.hm
  have hexp_pos : 0 < Real.exp (-(errataConfigOne.chi 0) ^ 2) := Real.exp_pos _
  have hfac2 : (2 / 3 : ℝ) / (errataConfigOne.m * errataConfigOne.R) *
      errataConfigOne.chi 0 * Real.exp (-(errataConfigOne.chi 0) ^ 2) ≠ 0 :=
    ne_of_gt (by positivity)
  exact mul_ne_zero hfac1 hfac2 hdiff

end IsingMagnetizationErratum

/-! ### 3. Appendix A Errata (`multipoint.tex`, lines 2414, 2471, 2477–2478, 2485, 2504) -/

section AppendixAErrata

/-- Along any genuine `StripConfig (n + 2)`, every superdiagonal entry `(B)_{i, i + 1}` is
strictly negative (nonzero), contradicting the printed `0, j ≥ i + 1` branch condition on
`multipoint.tex`, line 2414 (which should read `j ≥ i + 2`). -/
theorem precisionMatrixB_superdiag_ne_zero {n : ℕ} (c : StripConfig (n + 2)) (i : Fin (n + 1)) :
    precisionMatrixB c.tau i.castSucc i.succ ≠ 0 := by
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ (i := i)
  have hne : i.castSucc ≠ i.succ := hlt.ne
  have hval : i.castSucc.val + 1 = i.succ.val := by simp
  rw [precisionMatrixB_def, Matrix.of_apply]
  simp only [hne, ↓reduceIte, hval, true_or, max_eq_right hlt.le]
  have hd_pos : 0 < deltaTau c.tau i.succ.castSucc :=
    deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot _
  exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero hd_pos.ne'))

/-- Zeroing out the `j = i + 1` entry of `precisionMatrixB` (applying `j ≥ i + 1` on line 2414)
breaks `B * B⁻¹ = 1` on every `StripConfig 2`. -/
theorem precisionMatrixB_zeroed_superdiag_mul_inv_ne_one (c : StripConfig 2) :
    let Bzero : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then precisionMatrixB c.tau i j
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        if i.val + 1 ≤ j.val then 0 else precisionMatrixB c.tau i j
      else 0
    Bzero * invPrecisionMatrixB c.tau ≠ 1 := by
  intro Bzero heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) heq
  have hinv := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0)
    (precisionMatrixB_mul_inv c.tau c.tau_top c.tau_strictAnti c.tau_bot)
  have h00_diff : ((Bzero - precisionMatrixB c.tau) * invPrecisionMatrixB c.tau) 0 0 = 0 := by
    rw [Matrix.sub_mul, Matrix.sub_apply, h00, hinv, sub_self]
  have hBz00 : Bzero 0 0 = precisionMatrixB c.tau 0 0 := by simp [Bzero]
  have hBz01 : Bzero 0 1 = 0 := by simp [Bzero]
  have hsum : ((Bzero - precisionMatrixB c.tau) * invPrecisionMatrixB c.tau) 0 0 =
      -(precisionMatrixB c.tau 0 1) * invPrecisionMatrixB c.tau 1 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.sub_apply, hBz00, hBz01,
      sub_self, zero_mul, zero_add, zero_sub]
  rw [hsum, neg_mul, neg_eq_zero] at h00_diff
  have hB01 : precisionMatrixB c.tau 0 1 ≠ 0 := precisionMatrixB_superdiag_ne_zero c 0
  have hτ0_lt : c.tau 0 < 1 := c.tau_top two_pos
  have hτ1_gt : -1 < c.tau 1 := c.tau_bot two_pos
  have hτ_le : c.tau 1 ≤ c.tau 0 := (c.tau_strictAnti (by decide : (0 : Fin 2) < 1)).le
  have hinv10 : invPrecisionMatrixB c.tau 1 0 ≠ 0 := by
    rw [invPrecisionMatrixB_def, Matrix.of_apply, max_eq_right hτ_le, min_eq_left hτ_le]
    exact mul_ne_zero (sub_pos.mpr hτ0_lt).ne' (by linarith)
  exact mul_ne_zero hB01 hinv10 h00_diff

private lemma finset_prod_kappa_rpow {n : ℕ} (c : StripConfig n) :
    (∏ j : Fin n, (kappaFactor (c.tau j) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) =
      ∏ j : Fin n, kappaFactor (c.tau j) := by
  have hk_pos : ∀ j : Fin n, 0 < kappaFactor (c.tau j) := fun j =>
    kappaFactor_pos (c.abs_tau_lt_one j)
  have hinv_nn : ∀ j : Fin n, 0 ≤ (kappaFactor (c.tau j) ^ 2)⁻¹ := fun j =>
    inv_nonneg.mpr (sq_nonneg _)
  induction Finset.univ (α := Fin n) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hinv_nn a) (Finset.prod_nonneg fun i _ => hinv_nn i), ih,
      Real.inv_rpow (sq_nonneg _), ← Real.rpow_neg (sq_nonneg _), neg_neg,
      ← Real.rpow_natCast (kappaFactor (c.tau a)) 2, ← Real.rpow_mul (hk_pos a).le]
    norm_num

private lemma finset_prod_delta_rpow {n : ℕ} (c : StripConfig n) :
    (∏ j : Fin (n + 1), deltaTau c.tau j) ^ (-(1 / 2 : ℝ)) =
      ∏ j : Fin (n + 1), (deltaTau c.tau j) ^ (-(1 / 2 : ℝ)) := by
  have hd_pos : ∀ j : Fin (n + 1), 0 < deltaTau c.tau j := fun j =>
    deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot j
  induction Finset.univ (α := Fin (n + 1)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hd_pos a).le (Finset.prod_nonneg fun i _ => (hd_pos i).le), ih]

/-- Exact identity repairing line 2471 of `multipoint.tex`: because `(det R)⁻¹/²` carries
`∏ κ_j` in the numerator, `N_n` equals `(2π)^(-n/2) / √(det R) * ∏ (√2 / κ_j)` (with `κ_j` in
the denominator). -/
theorem normFactorN_eq_det_corrMatrix {n : ℕ} (c : StripConfig n) :
    normFactorN c.tau =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) / √c.corrMatrix.det *
        ∏ j : Fin n, √2 / kappaFactor (c.tau j) := by
  have hk_pos : ∀ j : Fin n, 0 < kappaFactor (c.tau j) := fun j =>
    kappaFactor_pos (c.abs_tau_lt_one j)
  have hd_pos : ∀ j : Fin (n + 1), 0 < deltaTau c.tau j := fun j =>
    deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot j
  have hdet_pos : 0 < c.corrMatrix.det := c.corrMatrix_posDef.det_pos
  have hdet_inv_sqrt : (√c.corrMatrix.det)⁻¹ =
      (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) * (∏ j : Fin n, kappaFactor (c.tau j)) *
        ∏ j : Fin (n + 1), (deltaTau c.tau j) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet_pos.le, StripConfig.corrMatrix_def,
      bridgeCorrMatrix_det c.tau c.tau_top c.tau_strictAnti c.tau_bot]
    have h1 : 0 ≤ (2 : ℝ) ^ ((n : ℤ) - 1) := by positivity
    have h2 : 0 ≤ ∏ j : Fin n, (kappaFactor (c.tau j) ^ 2)⁻¹ :=
      Finset.prod_nonneg fun j _ => inv_nonneg.mpr (sq_nonneg _)
    have h3 : 0 ≤ ∏ j : Fin (n + 1), deltaTau c.tau j :=
      Finset.prod_nonneg fun j _ => (hd_pos j).le
    rw [Real.mul_rpow (mul_nonneg h1 h2) h3, Real.mul_rpow h1 h2,
      finset_prod_kappa_rpow c, finset_prod_delta_rpow c,
      ← Real.rpow_intCast (2 : ℝ) ((n : ℤ) - 1), ← Real.rpow_mul two_pos.le]
    congr 2; congr 1; push_cast; ring
  have hprod_split : (∏ j : Fin n, √2 / kappaFactor (c.tau j)) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * (∏ j : Fin n, kappaFactor (c.tau j))⁻¹ := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul two_pos.le]
    congr 1; congr 1; ring
  have hconst : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) *
      (2 : ℝ) ^ ((n : ℝ) / 2) =
      2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) := by
    have h2l : (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) =
        (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have h2pi_r : (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ))) := by
      rw [show -(n + 1 : ℝ) / 2 = -(n : ℝ) / 2 + -(1 / 2 : ℝ) by ring,
        Real.rpow_add (by positivity),
        Real.mul_rpow (z := -(1 / 2 : ℝ)) two_pos.le Real.pi_pos.le]
    have h2r : (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
            (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add two_pos]; norm_num
    have hpir : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add Real.pi_pos]; norm_num
    rw [h2pi_r, Real.sqrt_eq_rpow]
    linear_combination
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * (h2l - h2r) -
      2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(n : ℝ) / 2) * hpir
  have hK_ne : (∏ j : Fin n, kappaFactor (c.tau j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (hk_pos j).ne'
  rw [div_eq_mul_inv, hdet_inv_sqrt, hprod_split, normFactorN_def]
  calc
    2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) *
        ∏ j : Fin (n + 1), deltaTau c.tau j ^ (-(1 / 2 : ℝ))
      = ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) *
            (2 : ℝ) ^ ((n : ℝ) / 2)) *
          ((∏ j : Fin n, kappaFactor (c.tau j)) * (∏ j : Fin n, kappaFactor (c.tau j))⁻¹) *
          ∏ j : Fin (n + 1), deltaTau c.tau j ^ (-(1 / 2 : ℝ)) := by
        rw [hconst, mul_inv_cancel₀ hK_ne, mul_one]
    _ = (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          ((2 : ℝ) ^ (-((n : ℝ) - 1) / 2) * (∏ j : Fin n, kappaFactor (c.tau j)) *
            ∏ j : Fin (n + 1), deltaTau c.tau j ^ (-(1 / 2 : ℝ))) *
          ((2 : ℝ) ^ ((n : ℝ) / 2) * (∏ j : Fin n, kappaFactor (c.tau j))⁻¹) := by
        ring

/-- Counterexample to the normalization formula `N_n` printed on `multipoint.tex`, line 2471:
placing `κ_j` in the numerator disagrees with `normFactorN` when `τ ≠ 0`. -/
theorem normFactorN_ne_kappa_num :
    ∃ c : StripConfig 1,
      normFactorN c.tau ≠
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) / √c.corrMatrix.det *
          ∏ j : Fin 1, √2 * kappaFactor (c.tau j) := by
  refine ⟨errataConfigOne, fun heq => ?_⟩
  rw [normFactorN_eq_det_corrMatrix errataConfigOne, Fin.prod_univ_one, Fin.prod_univ_one] at heq
  simp only [Nat.cast_one] at heq
  have hpi : (2 * Real.pi) ^ (-(1 : ℝ) / 2) / √errataConfigOne.corrMatrix.det ≠ 0 := by
    have hdet : 0 < errataConfigOne.corrMatrix.det := errataConfigOne.corrMatrix_posDef.det_pos
    positivity
  have hfac := mul_left_cancel₀ hpi heq
  have hκ_pos : 0 < kappaFactor (errataConfigOne.tau 0) :=
    kappaFactor_pos (errataConfigOne.abs_tau_lt_one 0)
  have hκ2_eq : kappaFactor (errataConfigOne.tau 0) ^ 2 = 1 := by
    have h1 := congrArg (· / √2) hfac
    have h2 : (kappaFactor (errataConfigOne.tau 0))⁻¹ = kappaFactor (errataConfigOne.tau 0) := by
      field_simp [Real.sqrt_ne_zero'.mpr two_pos] at h1 ⊢
      linarith
    calc
      kappaFactor (errataConfigOne.tau 0) ^ 2
        = kappaFactor (errataConfigOne.tau 0) * kappaFactor (errataConfigOne.tau 0) := sq _
      _ = kappaFactor (errataConfigOne.tau 0) * (kappaFactor (errataConfigOne.tau 0))⁻¹ := by
        rw [h2]
      _ = 1 := mul_inv_cancel₀ hκ_pos.ne'
  linarith [errataConfigOne_kappa_sq, hκ2_eq]

/-- Counterexample to the Gaussian exponent `χ^T · R · χ` in `(30012021_0947)` (`multipoint.tex`,
line 2477): on a genuine `StripConfig 2`, `χ^T · R · χ = 2 / 3 ≠ 3 / 4 = quadFormB η τ`. -/
theorem chi_mulVec_corrMatrix_ne_quadFormB :
    ∃ c : StripConfig 2, c.chi ⬝ᵥ c.corrMatrix.mulVec c.chi ≠ quadFormB c.eta c.tau := by
  refine ⟨errataConfigTwo, ?_⟩
  rw [errataConfigTwo_chi_corr, errataConfigTwo_quadFormB]
  norm_num

/-- Disproof of the first equality in `(30012021_0947)` (`multipoint.tex`, line 2477) using
`exp (-χ^T · R · χ)` in place of `exp (-B_n)` and `κ_j` in the numerator. -/
theorem spectralFunctional_one_ne_exp_chi_corrMatrix :
    ∃ c : StripConfig 2,
      spectralFunctional c.eta c.tau (fun _ => 1) ≠
        (((2 * Real.pi) ^ (-(2 : ℝ) / 2) / √c.corrMatrix.det *
            (∏ j : Fin 2, √2 * kappaFactor (c.tau j)) *
            Real.exp (-(c.chi ⬝ᵥ c.corrMatrix.mulVec c.chi)) : ℝ) : ℂ) := by
  refine ⟨errataConfigTwo, fun heq => ?_⟩
  rw [spectralFunctional_one errataConfigTwo.eta errataConfigTwo.tau errataConfigTwo.tau_top
    errataConfigTwo.tau_strictAnti errataConfigTwo.tau_bot,
    normFactorN_eq_det_corrMatrix errataConfigTwo] at heq
  have hreal := Complex.ofReal_injective heq
  have hκ0 : kappaFactor (errataConfigTwo.tau 0) ^ 2 = 3 / 4 := by
    rw [kappaFactor_sq (by rw [errataConfigTwo_tau0]; norm_num), errataConfigTwo_tau0]; norm_num
  have hκ1 : kappaFactor (errataConfigTwo.tau 1) ^ 2 = 3 / 4 := by
    rw [kappaFactor_sq (by rw [errataConfigTwo_tau1]; norm_num), errataConfigTwo_tau1]; norm_num
  have hpre : (∏ j : Fin 2, √2 / kappaFactor (errataConfigTwo.tau j)) =
      16 / 9 * ∏ j : Fin 2, √2 * kappaFactor (errataConfigTwo.tau j) := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have hk0_pos : 0 < kappaFactor (errataConfigTwo.tau 0) :=
      kappaFactor_pos (errataConfigTwo.abs_tau_lt_one 0)
    have hk1_pos : 0 < kappaFactor (errataConfigTwo.tau 1) :=
      kappaFactor_pos (errataConfigTwo.abs_tau_lt_one 1)
    field_simp [hk0_pos.ne', hk1_pos.ne']
    nlinarith [hκ0, hκ1]
  have hdet : 0 < errataConfigTwo.corrMatrix.det := errataConfigTwo.corrMatrix_posDef.det_pos
  have hk_prod_pos : 0 < ∏ j : Fin 2, √2 * kappaFactor (errataConfigTwo.tau j) :=
    Finset.prod_pos fun j _ =>
      mul_pos (Real.sqrt_pos.mpr two_pos) (kappaFactor_pos (errataConfigTwo.abs_tau_lt_one j))
  have hc_pos : 0 < (2 * Real.pi) ^ (-(2 : ℝ) / 2) / √errataConfigTwo.corrMatrix.det *
      ∏ j : Fin 2, √2 * kappaFactor (errataConfigTwo.tau j) := by positivity
  rw [hpre] at hreal
  have hexp_eq :
      16 / 9 * Real.exp (-quadFormB errataConfigTwo.eta errataConfigTwo.tau) =
        Real.exp (-(errataConfigTwo.chi ⬝ᵥ
          errataConfigTwo.corrMatrix.mulVec errataConfigTwo.chi)) :=
    mul_left_cancel₀ hc_pos.ne' (by linear_combination hreal)
  rw [errataConfigTwo_chi_corr, errataConfigTwo_quadFormB] at hexp_eq
  have hexp_sub : Real.exp (1 / 12 : ℝ) = 16 / 9 := by
    have hpos : 0 < Real.exp (-(3 / 4 : ℝ)) := Real.exp_pos _
    rw [show (1 / 12 : ℝ) = -(2 / 3 : ℝ) - -(3 / 4 : ℝ) by norm_num, Real.exp_sub, ← hexp_eq]
    field_simp [hpos.ne']
  have hexp_neg : (11 / 12 : ℝ) ≤ (Real.exp (1 / 12 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
  rw [hexp_sub] at hexp_neg
  norm_num at hexp_neg

/-- Exact repaired form of `(30012021_0950)`: `κ_j` appears in the denominator
`∏ j, √2 / (κ_j * λ)` multiplying the multivariate normal density `Π_n(√2 χ | R)`. -/
theorem passageProb_eq_prod_div_kappa_mul_gaussianPDF {n : ℕ} (c : StripConfig n) :
    passageProb c =
      (∏ j : Fin n, √2 / (kappaFactor (c.tau j) * corrScale c.R c.m)) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix
          (WithLp.toLp 2 fun j => √2 * c.chi j) := by
  rw [passageProb_def]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul two_pos.le,
    mul_comm (corrScale c.R c.m ^ n)]
  congr 1; congr 1; ring

/-- Counterexample to `(30012021_0950)` (`multipoint.tex`, line 2485): putting `κ_j` in the
numerator disagrees pointwise with `passageProb` when `τ ≠ 0`. -/
theorem passageProb_ne_kappa_num :
    ∃ c : StripConfig 1,
      passageProb c ≠
        (∏ j : Fin 1, √2 * kappaFactor (c.tau j) / corrScale c.R c.m) *
          TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix
            (WithLp.toLp 2 fun j => √2 * c.chi j) := by
  refine ⟨errataConfigOne, fun heq => ?_⟩
  rw [passageProb_eq_prod_div_kappa_mul_gaussianPDF errataConfigOne] at heq
  have hpdf_pos :
      0 < TauCeti.Probability.multivariateGaussianPDFReal 0 errataConfigOne.corrMatrix
        (WithLp.toLp 2 fun j => √2 * errataConfigOne.chi j) :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos
      errataConfigOne.corrMatrix_posDef.det_pos 0 _
  have hfac := mul_right_cancel₀ hpdf_pos.ne' heq
  simp only [Fin.prod_univ_one] at hfac
  have hκ_pos : 0 < kappaFactor (errataConfigOne.tau 0) :=
    kappaFactor_pos (errataConfigOne.abs_tau_lt_one 0)
  have hlam_pos : 0 < corrScale errataConfigOne.R errataConfigOne.m :=
    corrScale_pos errataConfigOne.hR errataConfigOne.hm
  have hκ2_eq : kappaFactor (errataConfigOne.tau 0) ^ 2 = 1 := by
    field_simp [hκ_pos.ne', hlam_pos.ne', Real.sqrt_ne_zero'.mpr two_pos] at hfac
    linarith [sq (kappaFactor (errataConfigOne.tau 0))]
  linarith [errataConfigOne_kappa_sq, hκ2_eq]

/-- Counterexample to the second equality in `(30012021_0947)` (`multipoint.tex`, line 2478):
`Lbag 1 Rbag ≠ λ^n * P_n^{printed}` when `κ_j` sits in the numerator. -/
theorem spectralFunctional_one_ne_kappa_num :
    ∃ c : StripConfig 1,
      spectralFunctional c.eta c.tau (fun _ => 1) ≠
        ((corrScale c.R c.m ^ 1 *
            ((∏ j : Fin 1, √2 * kappaFactor (c.tau j) / corrScale c.R c.m) *
              TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix
                (WithLp.toLp 2 fun j => √2 * c.chi j)) : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := passageProb_ne_kappa_num
  refine ⟨c, fun heq => hc ?_⟩
  rw [spectralFunctional_one_eq_passageProb c] at heq
  exact mul_left_cancel₀ (pow_ne_zero 1 (corrScale_pos c.hR c.hm).ne')
    (Complex.ofReal_injective heq)

/-- Disproof of the normalization check on `multipoint.tex`, line 2504 for the printed formula
`(30012021_0950)`: with `κ_j` in the numerator, integrating over `ℝ` yields `κ^2 = 3 / 4 ≠ 1`. -/
theorem integral_printedPassageProb_ne_one :
    ∃ c : StripConfig 1,
      (∫ u : Fin 1 → ℝ,
        (∏ j : Fin 1, √2 * kappaFactor ({ c with x := u }.tau j) / corrScale c.R c.m) *
          TauCeti.Probability.multivariateGaussianPDFReal 0 { c with x := u }.corrMatrix
            (WithLp.toLp 2 fun j => √2 * { c with x := u }.chi j)) ≠ 1 := by
  refine ⟨errataConfigOne, ?_⟩
  have hfn : ∀ u : Fin 1 → ℝ,
      (∏ j : Fin 1, √2 * kappaFactor ({ errataConfigOne with x := u }.tau j) /
          corrScale errataConfigOne.R errataConfigOne.m) *
        TauCeti.Probability.multivariateGaussianPDFReal 0
          { errataConfigOne with x := u }.corrMatrix
          (WithLp.toLp 2 fun j => √2 * { errataConfigOne with x := u }.chi j) =
      kappaFactor (errataConfigOne.tau 0) ^ 2 * passageProb { errataConfigOne with x := u } := by
    intro u
    rw [passageProb_eq_prod_div_kappa_mul_gaussianPDF { errataConfigOne with x := u }]
    have hτ : ({ errataConfigOne with x := u }.tau 0) = errataConfigOne.tau 0 := rfl
    have hlam_ne : corrScale errataConfigOne.R errataConfigOne.m ≠ 0 :=
      (corrScale_pos errataConfigOne.hR errataConfigOne.hm).ne'
    have hκ_ne : kappaFactor (errataConfigOne.tau 0) ≠ 0 :=
      (kappaFactor_pos (errataConfigOne.abs_tau_lt_one 0)).ne'
    simp only [Fin.prod_univ_one, hτ]
    change _ * _ = _ * ((_ / (_ * _)) * _)
    rw [← mul_assoc]
    congr 1
    field_simp [hlam_ne, hκ_ne]
  simp_rw [hfn, MeasureTheory.integral_const_mul, integral_passageProb_eq_one errataConfigOne,
    mul_one, errataConfigOne_kappa_sq]
  norm_num

end AppendixAErrata

end Papers.arxiv_2104_05073
