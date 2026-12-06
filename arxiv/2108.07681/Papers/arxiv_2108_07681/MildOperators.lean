module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tuan Nguyen, Nguyen Anh Tuan, Chao
   Yang, "Global well-posedness for fractional Sobolev-Galpern type equations",
   arXiv:2108.07681, https://arxiv.org/abs/2108.07681, DOI:
   https://doi.org/10.3934/dcds.2021206. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07681.SpecialFunctions
public import Papers.arxiv_2108_07681.DirichletScale

import Mathlib.Analysis.MeanInequalitiesPow
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Spectral Mild Solution Operators, Linear Estimates, and Duhamel Regularity

Formalization of the spectral mild solution operators $\mathscr{S}(t)$ and $\mathscr{R}(t)$, the
modal Laplace-transform derivation, Lemma 2.5 (operator-norm decay estimates), and $\alpha$-Hölder
regularity and dominated convergence for Duhamel integrals from Sections 2.2, 3, and 4 of
Nguyen–Tuan–Yang (`arXiv:2108.07681v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Real RealInnerProductSpace Topology

/-! ### Section 1: Diagonal Multipliers and Mild Solution Operators `opS`, `opRNeg`, `opRPos` -/

section SpectralOperators

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma rpow_le_one_add {x r : ℝ} (hx : 0 ≤ x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    x ^ r ≤ 1 + x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hr0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hr1).trans (by rw [Real.rpow_one]; linarith)

private lemma inv_one_add_le_rpow_neg {x r : ℝ} (hx : 0 < x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + x)⁻¹ ≤ x ^ (-r) := by
  rw [Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx r) (rpow_le_one_add hx.le hr0 hr1)

private lemma summable_lp_sq (f : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun k ↦ (f k) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma memℓp_mul_of_bounded {c : ℕ → ℝ} {M : ℝ} (hc : ∀ k, |c k| ≤ M)
    (f : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (fun k ↦ c k * f k) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((summable_lp_sq f).mul_left (M ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  have hk := abs_le.mp (hc k)
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) (by linarith)) (sq_nonneg _)

private lemma norm_lpDiag_bound {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hc : ∀ k, |c k| ≤ M)
    (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖(⟨fun k ↦ c k * f k, memℓp_mul_of_bounded hc f⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ M * ‖f‖ := by
  let g : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ c k * f k, memℓp_mul_of_bounded hc f⟩
  have hsq : ‖g‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) g
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h1 h2
    rw [h1, mul_pow, h2, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_lp_sq g)
      ((summable_lp_sq f).mul_left (M ^ 2))
    change (c k * f k) ^ 2 ≤ M ^ 2 * (f k) ^ 2
    rw [mul_pow]
    have hk := abs_le.mp (hc k)
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) (by linarith)) (sq_nonneg _)
  rw [← abs_of_nonneg (norm_nonneg g), ← abs_of_nonneg (mul_nonneg hM (norm_nonneg f))]
  exact sq_le_sq.mp hsq

private def lpDiag (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, |c k| ≤ M) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ c k * f k, memℓp_mul_of_bounded hc f⟩
      map_add' := fun f g ↦ by ext k; simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun r f ↦ by
        ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    M
    (norm_lpDiag_bound hM hc)

private lemma lpDiag_apply (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, |c k| ≤ M)
    (f : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    lpDiag c M hM hc f k = c k * f k := by
  rw [lpDiag, LinearMap.mkContinuous_apply]
  rfl

private lemma norm_lpDiag_apply_le (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, |c k| ≤ M)
    (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖lpDiag c M hM hc f‖ ≤ M * ‖f‖ := by
  rw [lpDiag, LinearMap.mkContinuous_apply]
  exact norm_lpDiag_bound hM hc f

private def scaleDiag (S : DirichletSpectrum Ω) {s ν : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν)
    (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, |c k| ≤ M) :
    DScale S s →L[ℝ] DScale S ν :=
  have : CompleteSpace (DScale S s) := completeSpace_dScale S hs
  have : CompleteSpace (DScale S ν) := completeSpace_dScale S hν
  (dScaleHilbertBasis S hν).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lpDiag c M hM hc).comp
      (dScaleHilbertBasis S hs).repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma repr_scaleDiag_apply (S : DirichletSpectrum Ω) {s ν : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν)
    (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, |c k| ≤ M) (u : DScale S s) (k : ℕ) :
    (dScaleHilbertBasis S hν).repr (scaleDiag S hs hν c M hM hc u) k =
      c k * (dScaleHilbertBasis S hs).repr u k := by
  rw [scaleDiag, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (dScaleHilbertBasis S hν).repr
      ((dScaleHilbertBasis S hν).repr.symm (lpDiag c M hM hc ((dScaleHilbertBasis S hs).repr u)))
      k = _
  rw [LinearIsometryEquiv.apply_symm_apply, lpDiag_apply]

private lemma norm_scaleDiag_apply_le (S : DirichletSpectrum Ω) {s ν : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν)
    (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, |c k| ≤ M) (u : DScale S s) :
    ‖scaleDiag S hs hν c M hM hc u‖ ≤ M * ‖u‖ := by
  rw [scaleDiag, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ‖(dScaleHilbertBasis S hν).repr.symm
      (lpDiag c M hM hc ((dScaleHilbertBasis S hs).repr u))‖ ≤ M * ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  exact (norm_lpDiag_apply_le c M hM hc _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

private lemma memℓp_dNegScaleToLp (S : DirichletSpectrum Ω) (μ : ℝ) (w : DNegScale S μ) :
    Memℓp (fun k : ℕ ↦ (S.kappa k) ^ (-μ / 2) * w (dScaleBasisVec S μ k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine (dNegScale_summable S μ w).congr fun k ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Real.rpow_two ((S.kappa k) ^ (-μ / 2)), ← Real.rpow_mul (S.kappa_all_pos k).le,
    show -μ / 2 * 2 = -μ by ring]

private lemma norm_dNegScaleToLp_eq (S : DirichletSpectrum Ω) {μ : ℝ} (hμ : 0 ≤ μ)
    (w : DNegScale S μ) :
    ‖(⟨fun k : ℕ ↦ (S.kappa k) ^ (-μ / 2) * w (dScaleBasisVec S μ k),
      memℓp_dNegScaleToLp S μ w⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ = ‖w‖ := by
  have hsq : ‖(⟨fun k : ℕ ↦ (S.kappa k) ^ (-μ / 2) * w (dScaleBasisVec S μ k),
      memℓp_dNegScaleToLp S μ w⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 = ‖w‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (⟨fun k : ℕ ↦ (S.kappa k) ^ (-μ / 2) * w (dScaleBasisVec S μ k),
        memℓp_dNegScaleToLp S μ w⟩ : lp (fun _ : ℕ ↦ ℝ) 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h1
    rw [h1, norm_sq_dNegScale S hμ w]
    refine tsum_congr fun k ↦ ?_
    rw [mul_pow, ← Real.rpow_two ((S.kappa k) ^ (-μ / 2)),
      ← Real.rpow_mul (S.kappa_all_pos k).le, show -μ / 2 * 2 = -μ by ring]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg w)).mp hsq

private def dNegScaleToLp (S : DirichletSpectrum Ω) {μ : ℝ} (hμ : 0 ≤ μ) :
    DNegScale S μ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun w : DNegScale S μ ↦
        (⟨fun k ↦ (S.kappa k) ^ (-μ / 2) * w (dScaleBasisVec S μ k),
          memℓp_dNegScaleToLp S μ w⟩ : lp (fun _ : ℕ ↦ ℝ) 2)
      map_add' := fun w₁ w₂ ↦ by
        apply lp.ext; funext k
        simp only [FunLike.coe_add, Pi.add_apply, lp.coeFn_add, mul_add]
      map_smul' := fun r w ↦ by
        apply lp.ext; funext k
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_smul,
          RingHom.id_apply]
        ring }
    1
    (fun w ↦ by rw [one_mul]; exact (norm_dNegScaleToLp_eq S hμ w).le)

private lemma dNegScaleToLp_apply (S : DirichletSpectrum Ω) {μ : ℝ} (hμ : 0 ≤ μ)
    (w : DNegScale S μ) (k : ℕ) :
    dNegScaleToLp S hμ w k = (S.kappa k) ^ (-μ / 2) * w (dScaleBasisVec S μ k) := by
  rw [dNegScaleToLp, LinearMap.mkContinuous_apply]
  rfl

private lemma norm_dNegScaleToLp_apply (S : DirichletSpectrum Ω) {μ : ℝ} (hμ : 0 ≤ μ)
    (w : DNegScale S μ) :
    ‖dNegScaleToLp S hμ w‖ = ‖w‖ := by
  rw [dNegScaleToLp, LinearMap.mkContinuous_apply]
  exact norm_dNegScaleToLp_eq S hμ w

private def dNegScaleDiag (S : DirichletSpectrum Ω) {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ)
    (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, |c k| ≤ M) :
    DNegScale S μ →L[ℝ] DScale S ν :=
  have : CompleteSpace (DScale S ν) := completeSpace_dScale S hν
  (dScaleHilbertBasis S hν).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lpDiag c M hM hc).comp (dNegScaleToLp S hμ))

private lemma repr_dNegScaleDiag_apply (S : DirichletSpectrum Ω) {ν μ : ℝ} (hν : 0 ≤ ν)
    (hμ : 0 ≤ μ) (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, |c k| ≤ M)
    (w : DNegScale S μ) (k : ℕ) :
    (dScaleHilbertBasis S hν).repr (dNegScaleDiag S hν hμ c M hM hc w) k =
      c k * ((S.kappa k) ^ (-μ / 2) * w (dScaleBasisVec S μ k)) := by
  rw [dNegScaleDiag, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (dScaleHilbertBasis S hν).repr
      ((dScaleHilbertBasis S hν).repr.symm (lpDiag c M hM hc (dNegScaleToLp S hμ w))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply, lpDiag_apply, dNegScaleToLp_apply]

private lemma norm_dNegScaleDiag_apply_le (S : DirichletSpectrum Ω) {ν μ : ℝ} (hν : 0 ≤ ν)
    (hμ : 0 ≤ μ) (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, |c k| ≤ M)
    (w : DNegScale S μ) :
    ‖dNegScaleDiag S hν hμ c M hM hc w‖ ≤ M * ‖w‖ := by
  rw [dNegScaleDiag, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ‖(dScaleHilbertBasis S hν).repr.symm (lpDiag c M hM hc (dNegScaleToLp S hμ w))‖ ≤ M * ‖w‖
  rw [LinearIsometryEquiv.norm_map]
  exact (norm_lpDiag_apply_le c M hM hc _).trans_eq (by rw [norm_dNegScaleToLp_apply])

private def mlNegConst (α β : ℝ) : ℝ :=
  if h : 0 < α ∧ α < 1 then
    (mittagLeffler_neg_abs_le h.1 (h.2.trans one_lt_two) β).choose
  else 1

private lemma mlNegConst_pos (α β : ℝ) : 0 < mlNegConst α β := by
  dsimp only [mlNegConst]
  split_ifs with h
  · exact (mittagLeffler_neg_abs_le h.1 (h.2.trans one_lt_two) β).choose_spec.1
  · exact one_pos

private lemma abs_mittagLeffler_neg_le {α β x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    |Real.mittagLeffler α β (-x)| ≤ mlNegConst α β / (1 + x) := by
  dsimp only [mlNegConst]
  split_ifs with h
  · exact (mittagLeffler_neg_abs_le h.1 (h.2.trans one_lt_two) β).choose_spec.2 x hx
  · exact absurd ⟨hα0, hα1⟩ h

private lemma abs_mittagLefflerOne_neg_le {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    |Real.mittagLefflerOne α (-x)| ≤ mlNegConst α 1 / (1 + x) := by
  rw [Real.mittagLefflerOne_def]
  exact abs_mittagLeffler_neg_le hα0 hα1 hx

private lemma opS_mult_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (t : ℝ) (k : ℕ) :
    |Real.mittagLefflerOne α (-S.kappa k * (max t 0) ^ α / (1 + S.kappa k))| ≤
      mlNegConst α 1 := by
  have hk := S.kappa_all_pos k
  have hx : 0 ≤ S.kappa k * (max t 0) ^ α / (1 + S.kappa k) :=
    div_nonneg (mul_nonneg hk.le (Real.rpow_nonneg (le_max_right t 0) α)) (by positivity)
  rw [show -S.kappa k * (max t 0) ^ α / (1 + S.kappa k) =
      -(S.kappa k * (max t 0) ^ α / (1 + S.kappa k)) by ring]
  exact (abs_mittagLefflerOne_neg_le hα0 hα1 hx).trans
    (div_le_self (mlNegConst_pos α 1).le (by linarith))

private lemma opRNeg_bound_nonneg (α t : ℝ) :
    0 ≤ if t ≤ 0 then 0 else mlNegConst α α * t ^ (α - 1) := by
  split_ifs with ht
  · exact le_rfl
  · exact mul_nonneg (mlNegConst_pos α α).le (Real.rpow_nonneg (lt_of_not_ge ht).le _)

private lemma opRNeg_mult_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (t : ℝ) (k : ℕ) :
    |if t ≤ 0 then 0 else (S.kappa k ^ (r / 2) / (1 + S.kappa k)) *
      (t ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k)))| ≤
      if t ≤ 0 then 0 else mlNegConst α α * t ^ (α - 1) := by
  split_ifs with ht
  · simp
  · have htpos : 0 < t := lt_of_not_ge ht
    have hk := S.kappa_all_pos k
    have hpow : S.kappa k ^ (r / 2) / (1 + S.kappa k) ≤ 1 :=
      (div_le_one (by positivity)).mpr (rpow_le_one_add hk.le (by linarith) (by linarith))
    have hpow_nn : 0 ≤ S.kappa k ^ (r / 2) / (1 + S.kappa k) := by positivity
    have hx : 0 ≤ S.kappa k * t ^ α / (1 + S.kappa k) := by positivity
    have hml : |Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k))| ≤
        mlNegConst α α := by
      rw [show -S.kappa k * t ^ α / (1 + S.kappa k) =
          -(S.kappa k * t ^ α / (1 + S.kappa k)) by ring]
      exact (abs_mittagLeffler_neg_le hα0 hα1 hx).trans
        (div_le_self (mlNegConst_pos α α).le (by linarith))
    rw [abs_mul, abs_of_nonneg hpow_nn, abs_mul, abs_of_nonneg (Real.rpow_nonneg htpos.le _)]
    calc (S.kappa k ^ (r / 2) / (1 + S.kappa k)) *
          (t ^ (α - 1) * |Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k))|)
        ≤ 1 * (t ^ (α - 1) * mlNegConst α α) := by gcongr
      _ = mlNegConst α α * t ^ (α - 1) := by ring

/-- Spectral solution operator $\mathscr{S}(t) : D^\nu(\Omega) \to D^\nu(\Omega)$ acting
diagonally on the Dirichlet eigenbasis by $E_\alpha(-\theta_k (\max(t, 0))^\alpha / (1 +
\theta_k))$. -/
def opS {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (t : ℝ) : DScale S ν →L[ℝ] DScale S ν :=
  scaleDiag S hν hν
    (fun k ↦ Real.mittagLefflerOne α (-S.kappa k * (max t 0) ^ α / (1 + S.kappa k)))
    (mlNegConst α 1) (mlNegConst_pos α 1).le (opS_mult_bound hα0 hα1 S t)

/-- Spectral basis coordinate formula for `opS`. -/
theorem repr_opS_apply {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) (u : DScale S ν) (k : ℕ) :
    (dScaleHilbertBasis S hν).repr (opS hα0 hα1 S hν t u) k =
      Real.mittagLefflerOne α (-S.kappa k * (max t 0) ^ α / (1 + S.kappa k)) *
        (dScaleHilbertBasis S hν).repr u k :=
  repr_scaleDiag_apply S hν hν _ _ _ _ u k

/-- $L^2(\Omega)$-eigenbasis coordinate formula for `opS`. -/
theorem opS_val_repr {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) (u : DScale S ν) (k : ℕ) :
    S.basis.repr (opS hα0 hα1 S hν t u).val k =
      Real.mittagLefflerOne α (-S.kappa k * (max t 0) ^ α / (1 + S.kappa k)) *
        S.basis.repr u.val k := by
  have h := repr_opS_apply hα0 hα1 S hν t u k
  rw [dScaleHilbertBasis_repr_apply, dScaleHilbertBasis_repr_apply] at h
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos (S.kappa_all_pos k) _).ne' (by linarith [h])

/-- For $t \le 0$, $\mathscr{S}(t)$ reduces to the identity operator on $D^\nu(\Omega)$. -/
theorem opS_of_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : t ≤ 0) :
    opS hα0 hα1 S hν t = ContinuousLinearMap.id ℝ (DScale S ν) := by
  apply ContinuousLinearMap.ext; intro u
  apply HilbertBasis.HilbertScale.ext; apply S.basis.repr.injective; apply lp.ext; funext k
  rw [opS_val_repr, max_eq_right ht, Real.zero_rpow hα0.ne']
  simp [Real.mittagLefflerOne_zero]

/-- At $t = 0$, $\mathscr{S}(0) = \mathrm{Id}_{D^\nu(\Omega)}$. -/
@[simp]
theorem opS_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν : ℝ} (hν : 0 ≤ ν) :
    opS hα0 hα1 S hν 0 = ContinuousLinearMap.id ℝ (DScale S ν) :=
  opS_of_nonpos hα0 hα1 S hν le_rfl

/-- Spectral Duhamel operator $\mathscr{R}(t) : D^{-\mu}(\Omega) \to D^\nu(\Omega)$ for
$\nu, \mu \ge 0$ with $\nu + \mu \le 2$, equal to $0$ for $t \le 0$ and acting on dual modes by
$\frac{t^{\alpha - 1}}{1 + \theta_k} E_{\alpha,\alpha}\!\left(\frac{-\theta_k t^\alpha}{1 +
\theta_k}\right)$ for $t > 0$. -/
def opRNeg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω) {ν μ : ℝ}
    (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) (t : ℝ) :
    DNegScale S μ →L[ℝ] DScale S ν :=
  dNegScaleDiag S hν hμ
    (fun k ↦ if t ≤ 0 then 0 else (S.kappa k ^ ((ν + μ) / 2) / (1 + S.kappa k)) *
      (t ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k))))
    (if t ≤ 0 then 0 else mlNegConst α α * t ^ (α - 1))
    (opRNeg_bound_nonneg α t)
    (opRNeg_mult_bound hα0 hα1 S (add_nonneg hν hμ) hsum t)

/-- Spectral basis coordinate formula for `opRNeg`. -/
theorem repr_opRNeg_apply {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) (t : ℝ) (w : DNegScale S μ)
    (k : ℕ) :
    (dScaleHilbertBasis S hν).repr (opRNeg hα0 hα1 S hν hμ hsum t w) k =
      (if t ≤ 0 then 0 else (S.kappa k ^ ((ν + μ) / 2) / (1 + S.kappa k)) *
        (t ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k)))) *
          ((S.kappa k) ^ (-μ / 2) * w (dScaleBasisVec S μ k)) := by
  dsimp only [opRNeg]
  exact repr_dNegScaleDiag_apply S hν hμ _ _ _ _ w k

/-- For $t \le 0$, $\mathscr{R}(t) = 0$. -/
theorem opRNeg_of_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) {t : ℝ} (ht : t ≤ 0) :
    opRNeg hα0 hα1 S hν hμ hsum t = 0 := by
  apply ContinuousLinearMap.ext; intro w
  apply (dScaleHilbertBasis S hν).repr.injective; apply lp.ext; funext k
  rw [repr_opRNeg_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), zero_mul]
  simp only [zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]

/-- At $t = 0$, $\mathscr{R}(0) = 0$. -/
@[simp]
theorem opRNeg_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) :
    opRNeg hα0 hα1 S hν hμ hsum 0 = 0 :=
  opRNeg_of_nonpos hα0 hα1 S hν hμ hsum le_rfl

/-- $L^2(\Omega)$-eigenbasis coordinate formula for `opRNeg`. -/
theorem opRNeg_val_repr {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) (t : ℝ) (w : DNegScale S μ)
    (k : ℕ) :
    S.basis.repr (opRNeg hα0 hα1 S hν hμ hsum t w).val k =
      (if t ≤ 0 then 0 else (1 / (1 + S.kappa k)) *
        (t ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k)))) *
          w (dScaleBasisVec S μ k) := by
  have h := repr_opRNeg_apply hα0 hα1 S hν hμ hsum t w k
  rw [dScaleHilbertBasis_repr_apply] at h
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos (S.kappa_all_pos k) (ν / 2)).ne'
  rw [h]
  split_ifs with ht
  · simp
  · have hadd : (S.kappa k) ^ ((ν + μ) / 2) * (S.kappa k) ^ (-μ / 2) = (S.kappa k) ^ (ν / 2) := by
      rw [← Real.rpow_add (S.kappa_all_pos k)]; congr 1; ring
    linear_combination (1 / (1 + S.kappa k)) *
      (t ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k))) *
      w (dScaleBasisVec S μ k) * hadd

/-- Compatibility of `opRNeg` with the $L^2(\Omega) \hookrightarrow D^{-\mu}(\Omega)$ pairing
`lpTwoToDNegScale`. -/
theorem opRNeg_lpTwoToDNegScale_val_repr {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    (t : ℝ) (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (k : ℕ) :
    S.basis.repr (opRNeg hα0 hα1 S hν hμ hsum t (lpTwoToDNegScale S hμ v)).val k =
      (if t ≤ 0 then 0 else (1 / (1 + S.kappa k)) *
        (t ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k)))) *
          S.basis.repr v k := by
  rw [opRNeg_val_repr, lpTwoToDNegScale_apply, dScaleBasisVec_val, real_inner_comm,
    S.basis.repr_apply_apply]

/-- Spectral Duhamel operator $\mathscr{R}(t) : D^s(\Omega) \to D^\nu(\Omega)$ for
$0 \le s \le \nu$ with $\nu - s \le 2$. -/
def opRPos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω) {s ν : ℝ}
    (hs : 0 ≤ s) (hsn : s ≤ ν) (hdiff : ν - s ≤ 2) (t : ℝ) :
    DScale S s →L[ℝ] DScale S ν :=
  scaleDiag S hs (hs.trans hsn)
    (fun k ↦ if t ≤ 0 then 0 else (S.kappa k ^ ((ν - s) / 2) / (1 + S.kappa k)) *
      (t ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k))))
    (if t ≤ 0 then 0 else mlNegConst α α * t ^ (α - 1))
    (opRNeg_bound_nonneg α t)
    (opRNeg_mult_bound hα0 hα1 S (sub_nonneg.mpr hsn) hdiff t)

/-- Spectral basis coordinate formula for `opRPos`. -/
theorem repr_opRPos_apply {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {s ν : ℝ} (hs : 0 ≤ s) (hsn : s ≤ ν) (hdiff : ν - s ≤ 2) (t : ℝ) (u : DScale S s)
    (k : ℕ) :
    (dScaleHilbertBasis S (hs.trans hsn)).repr (opRPos hα0 hα1 S hs hsn hdiff t u) k =
      (if t ≤ 0 then 0 else (S.kappa k ^ ((ν - s) / 2) / (1 + S.kappa k)) *
        (t ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k)))) *
          (dScaleHilbertBasis S hs).repr u k := by
  dsimp only [opRPos]
  exact repr_scaleDiag_apply S hs (hs.trans hsn) _ _ _ _ u k

/-- For $t \le 0$, `opRPos` vanishes. -/
theorem opRPos_of_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {s ν : ℝ} (hs : 0 ≤ s) (hsn : s ≤ ν) (hdiff : ν - s ≤ 2) {t : ℝ} (ht : t ≤ 0) :
    opRPos hα0 hα1 S hs hsn hdiff t = 0 := by
  apply ContinuousLinearMap.ext; intro u
  apply (dScaleHilbertBasis S (hs.trans hsn)).repr.injective; apply lp.ext; funext k
  rw [repr_opRPos_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), zero_mul]
  simp only [zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]

/-- At $t = 0$, `opRPos` vanishes. -/
@[simp]
theorem opRPos_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {s ν : ℝ} (hs : 0 ≤ s) (hsn : s ≤ ν) (hdiff : ν - s ≤ 2) :
    opRPos hα0 hα1 S hs hsn hdiff 0 = 0 :=
  opRPos_of_nonpos hα0 hα1 S hs hsn hdiff le_rfl

/-- $L^2(\Omega)$-eigenbasis coordinate formula for `opRPos`. -/
theorem opRPos_val_repr {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {s ν : ℝ} (hs : 0 ≤ s) (hsn : s ≤ ν) (hdiff : ν - s ≤ 2) (t : ℝ) (u : DScale S s)
    (k : ℕ) :
    S.basis.repr (opRPos hα0 hα1 S hs hsn hdiff t u).val k =
      (if t ≤ 0 then 0 else (1 / (1 + S.kappa k)) *
        (t ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k)))) *
          S.basis.repr u.val k := by
  have h := repr_opRPos_apply hα0 hα1 S hs hsn hdiff t u k
  rw [dScaleHilbertBasis_repr_apply, dScaleHilbertBasis_repr_apply] at h
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos (S.kappa_all_pos k) (ν / 2)).ne'
  rw [h]
  split_ifs with ht
  · simp
  · have hadd : (S.kappa k) ^ ((ν - s) / 2) * (S.kappa k) ^ (s / 2) = (S.kappa k) ^ (ν / 2) := by
      rw [← Real.rpow_add (S.kappa_all_pos k)]; congr 1; ring
    linear_combination (1 / (1 + S.kappa k)) *
      (t ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * t ^ α / (1 + S.kappa k))) *
      S.basis.repr u.val k * hadd

/-- Compatibility between `opRPos` and `opRNeg` via `lpTwoToDNegScale`. -/
theorem opRPos_eq_opRNeg_lpTwoToDNegScale {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) {s ν μ : ℝ} (hs : 0 ≤ s) (hsn : s ≤ ν) (hdiff : ν - s ≤ 2)
    (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) (t : ℝ) (u : DScale S s) :
    opRPos hα0 hα1 S hs hsn hdiff t u =
      opRNeg hα0 hα1 S (hs.trans hsn) hμ hsum t (lpTwoToDNegScale S hμ u.val) := by
  apply HilbertBasis.HilbertScale.ext; apply S.basis.repr.injective; apply lp.ext; funext k
  rw [opRPos_val_repr, opRNeg_lpTwoToDNegScale_val_repr]

end SpectralOperators

/-! ### Section 2: Lemma 2.5 (`Linear estimate`) -/

section LinearEstimate

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Uniform operator-norm constant $C_1 = M_1 (1 + \theta_0^{-1})$ for $\mathscr{S}(t)$ in
Lemma 2.5(i), independent of $\nu \ge 0$ and $\mu \in [0, 1]$. -/
def opSBound (α : ℝ) (S : DirichletSpectrum Ω) : ℝ :=
  mlNegConst α 1 * (1 + (S.kappa 0)⁻¹)

/-- Positivity of `opSBound`. -/
theorem opSBound_pos (α : ℝ) (S : DirichletSpectrum Ω) : 0 < opSBound α S := by
  rw [opSBound]
  exact mul_pos (mlNegConst_pos α 1) (by positivity [S.kappa_pos])

/-- Global nonexpansive bound $\|\mathscr{S}(t) u\|_{D^\nu} \le C_1 \|u\|_{D^\nu}$ for all
$t \in \mathbb{R}$. -/
theorem norm_opS_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) (u : DScale S ν) :
    ‖opS hα0 hα1 S hν t u‖ ≤ opSBound α S * ‖u‖ := by
  have h1 : ‖opS hα0 hα1 S hν t u‖ ≤ mlNegConst α 1 * ‖u‖ :=
    norm_scaleDiag_apply_le S hν hν _ _ (mlNegConst_pos α 1).le (opS_mult_bound hα0 hα1 S t) u
  have hle : mlNegConst α 1 ≤ opSBound α S := by
    rw [opSBound]
    exact le_mul_of_one_le_right (mlNegConst_pos α 1).le
      (by linarith [inv_pos.mpr S.kappa_pos])
  exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg u))

/-- Operator-norm bound $\|\mathscr{S}(t)\|_{\mathscr{L}(D^\nu)} \le C_1$ for all $t \in
\mathbb{R}$. -/
theorem opNorm_opS_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) :
    ‖opS hα0 hα1 S hν t‖ ≤ opSBound α S :=
  ContinuousLinearMap.opNorm_le_bound _ (opSBound_pos α S).le (norm_opS_le hα0 hα1 S hν t)

/-- Time-decay bound $\|\mathscr{S}(t) u\|_{D^\nu} \le C_1 t^{-\alpha \mu} \|u\|_{D^\nu}$ for
$t > 0$ and $\mu \in [0, 1]$ (Lemma 2.5(i)). -/
theorem norm_opS_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {t : ℝ} (ht : 0 < t)
    (u : DScale S ν) :
    ‖opS hα0 hα1 S hν t u‖ ≤ opSBound α S * t ^ (-α * μ) * ‖u‖ := by
  have hmult : ∀ k : ℕ,
      |Real.mittagLefflerOne α (-S.kappa k * (max t 0) ^ α / (1 + S.kappa k))| ≤
        opSBound α S * t ^ (-α * μ) := fun k ↦ by
    have hk := S.kappa_all_pos k
    have hx_pos : 0 < S.kappa k * t ^ α / (1 + S.kappa k) := by positivity
    rw [max_eq_left ht.le, show -S.kappa k * t ^ α / (1 + S.kappa k) =
        -(S.kappa k * t ^ α / (1 + S.kappa k)) by ring]
    have hml := abs_mittagLefflerOne_neg_le hα0 hα1 hx_pos.le
    have hinv := inv_one_add_le_rpow_neg hx_pos hμ0 hμ1
    have hinv_eq : (S.kappa k * t ^ α / (1 + S.kappa k)) ^ (-μ) =
        ((1 + S.kappa k) / S.kappa k) ^ μ * t ^ (-α * μ) := by
      rw [show S.kappa k * t ^ α / (1 + S.kappa k) =
          (S.kappa k / (1 + S.kappa k)) * t ^ α by ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le α),
        ← Real.rpow_mul ht.le, mul_neg, neg_mul α μ]
      congr 1
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have hratio_le : ((1 + S.kappa k) / S.kappa k) ^ μ ≤ 1 + (S.kappa 0)⁻¹ := by
      have h1 : (1 + S.kappa k) / S.kappa k ≤ 1 + (S.kappa 0)⁻¹ := by
        rw [add_div, div_self hk.ne', one_div, add_comm, add_le_add_iff_left]
        exact inv_anti₀ S.kappa_pos (S.kappa_zero_le k)
      have hge1 : 1 ≤ 1 + (S.kappa 0)⁻¹ := by linarith [inv_pos.mpr S.kappa_pos]
      calc ((1 + S.kappa k) / S.kappa k) ^ μ
          ≤ (1 + (S.kappa 0)⁻¹) ^ μ := Real.rpow_le_rpow (by positivity) h1 hμ0
        _ ≤ (1 + (S.kappa 0)⁻¹) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hμ1
        _ = 1 + (S.kappa 0)⁻¹ := Real.rpow_one _
    have hml_nn : 0 ≤ mlNegConst α 1 := (mlNegConst_pos α 1).le
    calc |Real.mittagLefflerOne α (-(S.kappa k * t ^ α / (1 + S.kappa k)))|
        ≤ mlNegConst α 1 * (1 + S.kappa k * t ^ α / (1 + S.kappa k))⁻¹ := by
          simpa [div_eq_mul_inv] using hml
      _ ≤ mlNegConst α 1 * (S.kappa k * t ^ α / (1 + S.kappa k)) ^ (-μ) :=
          mul_le_mul_of_nonneg_left hinv hml_nn
      _ = mlNegConst α 1 * (((1 + S.kappa k) / S.kappa k) ^ μ * t ^ (-α * μ)) := by rw [hinv_eq]
      _ ≤ mlNegConst α 1 * ((1 + (S.kappa 0)⁻¹) * t ^ (-α * μ)) := by gcongr
      _ = opSBound α S * t ^ (-α * μ) := by rw [opSBound]; ring
  have hM_nn : 0 ≤ opSBound α S * t ^ (-α * μ) :=
    mul_nonneg (opSBound_pos α S).le (Real.rpow_nonneg ht.le _)
  have heq : opS hα0 hα1 S hν t u = scaleDiag S hν hν
      (fun k ↦ Real.mittagLefflerOne α (-S.kappa k * (max t 0) ^ α / (1 + S.kappa k)))
      (opSBound α S * t ^ (-α * μ)) hM_nn hmult u := by
    apply (dScaleHilbertBasis S hν).repr.injective; apply lp.ext; funext k
    rw [repr_opS_apply, repr_scaleDiag_apply]
  rw [heq]
  exact norm_scaleDiag_apply_le S hν hν _ _ hM_nn hmult u

/-- Operator-norm decay bound $\|\mathscr{S}(t)\|_{\mathscr{L}(D^\nu)} \le C_1 t^{-\alpha\mu}$
for $t > 0$ and $\mu \in [0, 1]$. -/
theorem opNorm_opS_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖opS hα0 hα1 S hν t‖ ≤ opSBound α S * t ^ (-α * μ) :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (opSBound_pos α S).le (Real.rpow_nonneg ht.le _))
    (norm_opS_rpow_le hα0 hα1 S hν hμ0 hμ1 ht)

/-- Lemma 2.5(i) (`Linear estimate`): for $0 < \alpha < 1$, $\nu \ge 0$, and $0 \le \mu \le 1$,
there exists $C_1 > 0$ such that $\|\mathscr{S}(t)\|_{\mathscr{L}(D^\nu(\Omega))} \le
C_1 t^{-\alpha\mu}$ for all $t > 0$. -/
theorem lemma2_5_i {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∃ C₁ > 0, ∀ {t : ℝ}, 0 < t → ‖opS hα0 hα1 S hν t‖ ≤ C₁ * t ^ (-α * μ) :=
  ⟨opSBound α S, opSBound_pos α S, fun ht ↦ opNorm_opS_rpow_le hα0 hα1 S hν hμ0 hμ1 ht⟩

/-- Uniform operator-norm constant $C_2$ for $\mathscr{R}(t)$ in Lemma 2.5(ii), independent of
$\Omega$, $S$, $\nu$, $\mu$, and $s$. -/
def opRBound (α : ℝ) : ℝ :=
  mlNegConst α α

/-- Positivity of `opRBound`. -/
theorem opRBound_pos (α : ℝ) : 0 < opRBound α :=
  mlNegConst_pos α α

/-- Operator action estimate $\|\mathscr{R}(t) w\|_{D^\nu} \le C_2 t^{\alpha - 1} \|w\|_{D^{-\mu}}$
for $t > 0$ and $\nu, \mu \ge 0$ with $\nu + \mu \le 2$ (Lemma 2.5(ii), dual source case). -/
theorem norm_opRNeg_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) {t : ℝ} (ht : 0 < t)
    (w : DNegScale S μ) :
    ‖opRNeg hα0 hα1 S hν hμ hsum t w‖ ≤ opRBound α * t ^ (α - 1) * ‖w‖ := by
  have h := norm_dNegScaleDiag_apply_le S hν hμ _ _ (opRNeg_bound_nonneg α t)
    (opRNeg_mult_bound hα0 hα1 S (add_nonneg hν hμ) hsum t) w
  change ‖opRNeg hα0 hα1 S hν hμ hsum t w‖ ≤ _ at h
  split_ifs at h with hle
  · exact absurd ht (not_lt.mpr hle)
  · exact h

/-- Operator-norm estimate $\|\mathscr{R}(t)\|_{\mathscr{L}(D^{-\mu}, D^\nu)} \le C_2 t^{\alpha -
1}$ for $t > 0$. -/
theorem opNorm_opRNeg_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) {t : ℝ} (ht : 0 < t) :
    ‖opRNeg hα0 hα1 S hν hμ hsum t‖ ≤ opRBound α * t ^ (α - 1) :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (opRBound_pos α).le (Real.rpow_nonneg ht.le _))
    (norm_opRNeg_le hα0 hα1 S hν hμ hsum ht)

/-- Operator action estimate $\|\mathscr{R}(t) u\|_{D^\nu} \le C_2 t^{\alpha - 1} \|u\|_{D^s}$
for $t > 0$ and $0 \le s \le \nu$ with $\nu - s \le 2$ (Lemma 2.5(ii), positive scale case). -/
theorem norm_opRPos_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {s ν : ℝ} (hs : 0 ≤ s) (hsn : s ≤ ν) (hdiff : ν - s ≤ 2) {t : ℝ} (ht : 0 < t)
    (u : DScale S s) :
    ‖opRPos hα0 hα1 S hs hsn hdiff t u‖ ≤ opRBound α * t ^ (α - 1) * ‖u‖ := by
  have h := norm_scaleDiag_apply_le S hs (hs.trans hsn) _ _ (opRNeg_bound_nonneg α t)
    (opRNeg_mult_bound hα0 hα1 S (sub_nonneg.mpr hsn) hdiff t) u
  change ‖opRPos hα0 hα1 S hs hsn hdiff t u‖ ≤ _ at h
  split_ifs at h with hle
  · exact absurd ht (not_lt.mpr hle)
  · exact h

/-- Operator-norm estimate $\|\mathscr{R}(t)\|_{\mathscr{L}(D^s, D^\nu)} \le C_2 t^{\alpha - 1}$
for $t > 0$. -/
theorem opNorm_opRPos_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {s ν : ℝ} (hs : 0 ≤ s) (hsn : s ≤ ν) (hdiff : ν - s ≤ 2) {t : ℝ} (ht : 0 < t) :
    ‖opRPos hα0 hα1 S hs hsn hdiff t‖ ≤ opRBound α * t ^ (α - 1) :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (opRBound_pos α).le (Real.rpow_nonneg ht.le _))
    (norm_opRPos_le hα0 hα1 S hs hsn hdiff ht)

/-- Lemma 2.5(ii) (`Linear estimate`): there exists a universal constant $C_2 > 0$ depending only
on $\alpha \in (0, 1)$ such that $\|\mathscr{R}(t)\|_{\mathscr{L}(D^{\nu - \nu^*}(\Omega),
D^\nu(\Omega))} \le C_2 t^{\alpha - 1}$ for all $t > 0$, both in the dual regime $D^{-\mu} \to
D^\nu$ ($\nu + \mu \le 2$) and the positive-scale regime $D^s \to D^\nu$ ($\nu - s \le 2$). -/
theorem lemma2_5_ii {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω) :
    ∃ C₂ > 0,
      (∀ {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) {t : ℝ}, 0 < t →
        ‖opRNeg hα0 hα1 S hν hμ hsum t‖ ≤ C₂ * t ^ (α - 1)) ∧
      (∀ {s ν : ℝ} (hs : 0 ≤ s) (hsn : s ≤ ν) (hdiff : ν - s ≤ 2) {t : ℝ}, 0 < t →
        ‖opRPos hα0 hα1 S hs hsn hdiff t‖ ≤ C₂ * t ^ (α - 1)) :=
  ⟨opRBound α, opRBound_pos α,
    fun {_ _} hν hμ hsum {_} ht ↦ opNorm_opRNeg_le hα0 hα1 S hν hμ hsum ht,
    fun {_ _} hs hsn hdiff {_} ht ↦ opNorm_opRPos_le hα0 hα1 S hs hsn hdiff ht⟩

end LinearEstimate

/-! ### Section 3: Modal Laplace-Transform Derivation of the Mild Solution -/

section ModalLaplace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma integrableOn_exp_neg_mul_prabhakarIntegral_zero {α ω s : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hs : 0 < s) (hω : |ω| < s ^ α)
    (hh : IntegrableOn (fun r : ℝ ↦ Real.exp (-s * r) * h r) (Set.Ioi 0)) :
    IntegrableOn
      (fun r : ℝ ↦ Real.exp (-s * r) * MeasureTheory.prabhakarIntegral α α ω 1 0 h r)
      (Set.Ioi 0) := by
  have hc := MeasureTheory.integrableOn_cexp_neg_mul_complexPrabhakarIntegral_zero
    (ρ := (α : ℂ)) (μ := (α : ℂ)) (ω := (ω : ℂ)) (γ := 1) (s := (s : ℂ))
    (f := fun r ↦ (h r : ℂ)) (by simpa using hα) (by simpa using hα) (by simpa using hs)
    (by
      rw [Complex.ofReal_im, abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one,
        Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, Complex.ofReal_re]
      exact hω)
    (IntegrableOn.congr_fun hh.ofReal (fun r _ ↦ by
      simp only [Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_neg])
      measurableSet_Ioi)
  refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hc) (fun r _ ↦ ?_)
    measurableSet_Ioi
  rw [Complex.reCLM_apply, show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm,
    ← Complex.ofReal_prabhakarIntegral α α ω 1 0 h r, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Modal Laplace derivation of the mild solution formula: for each Dirichlet eigenmode $k$,
any Laplace-transformable solution $u_k$ of the scalar fractional Sobolev–Galpern ODE
$(1 + \theta_k) D_t^\alpha u_k(t) + \theta_k u_k(t) = h_k(t)$ on $(0, \infty)$ satisfies the
spectral Duhamel representation for all $t \ge 0$. -/
theorem laplace_mild_mode_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (k : ℕ) {u_k h_k : ℝ → ℝ}
    (hu_cont : ContinuousOn u_k (Set.Ici 0)) (hu_diff : DifferentiableOn ℝ u_k (Set.Ioi 0))
    (hh_cont : ContinuousOn h_k (Set.Ici 0)) {s₀ : ℝ} (hs₀ : 1 ≤ s₀)
    (hu_int : ∀ s ≥ s₀, IntegrableOn (fun t ↦ Real.exp (-s * t) * u_k t) (Set.Ioi 0))
    (hdu_int : ∀ s ≥ s₀, IntegrableOn (fun t ↦ Real.exp (-s * t) * deriv u_k t) (Set.Ioi 0))
    (hh_int : ∀ s ≥ s₀, IntegrableOn (fun t ↦ Real.exp (-s * t) * h_k t) (Set.Ioi 0))
    (heq : ∀ t ∈ Set.Ioi (0 : ℝ),
      (1 + S.kappa k) * MeasureTheory.caputoDeriv α 0 u_k t + S.kappa k * u_k t = h_k t)
    {t : ℝ} (ht : 0 ≤ t) :
    u_k t =
      Real.mittagLefflerOne α (-S.kappa k * t ^ α / (1 + S.kappa k)) * u_k 0 +
        ∫ τ in (0 : ℝ)..t,
          ((t - τ) ^ (α - 1) / (1 + S.kappa k)) *
            Real.mittagLeffler α α (-S.kappa k * (t - τ) ^ α / (1 + S.kappa k)) * h_k τ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow hα0.ne', mul_zero, zero_div, Real.mittagLefflerOne_zero, one_mul,
      intervalIntegral.integral_same, add_zero]
  set θ : ℝ := S.kappa k
  set d₁ : ℝ := 1 + θ
  set ω : ℝ := -θ / d₁
  have hθ : 0 < θ := S.kappa_all_pos k
  have hd₁ : 0 < d₁ := by dsimp only [d₁]; positivity
  have hω_abs : |ω| < 1 := by
    dsimp only [ω]
    rw [abs_div, abs_neg, abs_of_pos hθ, abs_of_pos hd₁, div_lt_one hd₁]
    dsimp only [d₁]
    linarith
  let v : ℝ → ℝ := fun r ↦
    Real.mittagLefflerOne α (ω * r ^ α) * u_k 0 +
      d₁⁻¹ * MeasureTheory.prabhakarIntegral α α ω 1 0 h_k r
  have hv_eq : ∀ {r : ℝ}, 0 ≤ r → v r =
      Real.mittagLefflerOne α (-θ * r ^ α / d₁) * u_k 0 +
        ∫ τ in (0 : ℝ)..r, ((r - τ) ^ (α - 1) / d₁) *
          Real.mittagLeffler α α (-θ * (r - τ) ^ α / d₁) * h_k τ := fun {r} hr ↦ by
    dsimp only [v]
    rw [MeasureTheory.prabhakarIntegral_eq_intervalIntegral hr,
      ← intervalIntegral.integral_const_mul]
    congr 1
    · rw [show ω * r ^ α = -θ * r ^ α / d₁ by dsimp only [ω]; ring]
    · refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [smul_eq_mul, Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
        show ω * (r - τ) ^ α = -θ * (r - τ) ^ α / d₁ by dsimp only [ω]; ring]
      ring
  have hv_cont : ContinuousOn v (Set.Ioi 0) := by
    have h1 : Continuous fun r : ℝ ↦ Real.mittagLefflerOne α (ω * r ^ α) * u_k 0 :=
      ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))).mul
          continuous_const
    have h2 : ContinuousOn (fun r : ℝ ↦ d₁⁻¹ * MeasureTheory.prabhakarIntegral α α ω 1 0 h_k r)
        (Set.Ioi 0) := by
      intro x (hx : 0 < x)
      have hprab := MeasureTheory.continuousOn_prabhakarIntegral (ω := ω) (γ := 1) hα0 hα0
        (by linarith : (0 : ℝ) ≤ x + 1) (hh_cont.mono Icc_subset_Ici_self)
      have hnhds : Icc (0 : ℝ) (x + 1) ∈ 𝓝 x :=
        mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Icc_self
      exact ((hprab.continuousAt hnhds).const_mul d₁⁻¹).continuousWithinAt
    exact h1.continuousOn.add h2
  have hv_int : ∀ s ≥ s₀, IntegrableOn (fun r ↦ Real.exp (-s * r) * v r) (Set.Ioi 0) := by
    intro s hs
    have hs_pos : 0 < s := by linarith
    have hω_s : |ω| < s ^ α := hω_abs.trans_le (Real.one_le_rpow (hs₀.trans hs) hα0.le)
    have h1 : IntegrableOn
        (fun r ↦ Real.exp (-s * r) * (Real.mittagLefflerOne α (ω * r ^ α) * u_k 0))
        (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        ((Real.integrableOn_exp_neg_mul_mittagLefflerOne hα0 hs_pos hω_s).mul_const (u_k 0))
        (fun r _ ↦ by ring) measurableSet_Ioi
    have h2 : IntegrableOn
        (fun r ↦ Real.exp (-s * r) * (d₁⁻¹ * MeasureTheory.prabhakarIntegral α α ω 1 0 h_k r))
        (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_prabhakarIntegral_zero hα0 hs_pos hω_s
          (hh_int s hs)).const_mul d₁⁻¹)
        (fun r _ ↦ by ring) measurableSet_Ioi
    exact IntegrableOn.congr_fun (h1.add h2)
      (fun r _ ↦ by dsimp only [v, Pi.add_apply]; ring) measurableSet_Ioi
  have hlap : ∀ s ≥ s₀,
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(s * r)) * u_k r =
        ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(s * r)) * v r := by
    intro s hs
    have hs_pos : 0 < s := by linarith
    have hω_s : |ω| < s ^ α := hω_abs.trans_le (Real.one_le_rpow (hs₀.trans hs) hα0.le)
    have hD_pos : 0 < d₁ * s ^ α + θ := by positivity
    have hcap_int : IntegrableOn
        (fun r ↦ Real.exp (-s * r) * MeasureTheory.caputoDeriv α 0 u_k r) (Set.Ioi 0) := by
      refine IntegrableOn.congr_fun
        (((hh_int s hs).const_mul d₁⁻¹).sub ((hu_int s hs).const_mul (θ * d₁⁻¹)))
        (fun r hr ↦ ?_) measurableSet_Ioi
      have hr_eq := heq r hr
      dsimp only [Pi.sub_apply]
      have hcap_r : MeasureTheory.caputoDeriv α 0 u_k r = d₁⁻¹ * (h_k r - θ * u_k r) := by
        rw [eq_inv_mul_iff_mul_eq₀ hd₁.ne']
        dsimp only [θ, d₁] at hr_eq ⊢
        linarith
      rw [hcap_r]
      ring
    have hode_lap :
        d₁ * LaplaceTransform.realLaplaceTransform (MeasureTheory.caputoDeriv α 0 u_k) s +
          θ * LaplaceTransform.realLaplaceTransform u_k s =
          LaplaceTransform.realLaplaceTransform h_k s := by
      simp only [LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul]
      rw [← integral_add (hcap_int.const_mul d₁) ((hu_int s hs).const_mul θ)]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr_eq := heq r hr
      dsimp only [θ, d₁] at hr_eq ⊢
      linear_combination Real.exp (-s * r) * hr_eq
    rw [realLaplaceTransform_caputoDeriv hα0 hα1 hs_pos hu_cont hu_diff
      (hu_int s hs) (hdu_int s hs)] at hode_lap
    have hu_lap : LaplaceTransform.realLaplaceTransform u_k s =
        (d₁ * s ^ (α - 1) / (d₁ * s ^ α + θ)) * u_k 0 +
          (1 / (d₁ * s ^ α + θ)) * LaplaceTransform.realLaplaceTransform h_k s := by
      field_simp [hD_pos.ne']
      linear_combination hode_lap
    have hml_lap :
        LaplaceTransform.realLaplaceTransform (fun r ↦ Real.mittagLefflerOne α (ω * r ^ α)) s =
          d₁ * s ^ (α - 1) / (d₁ * s ^ α + θ) := by
      rw [LaplaceTransform.realLaplaceTransform_mittagLefflerOne hα0 hs_pos hω_s]
      dsimp only [ω]
      have hsub_ne : s ^ α - (-θ) / d₁ ≠ 0 := by rw [neg_div, sub_neg_eq_add]; positivity
      have hD' : s ^ α * d₁ + θ ≠ 0 := by positivity
      field_simp [hd₁.ne', hD_pos.ne', hD', hsub_ne]
      ring
    have hpr_lap :
        d₁⁻¹ * LaplaceTransform.realLaplaceTransform
            (MeasureTheory.prabhakarIntegral α α ω 1 0 h_k) s =
          (1 / (d₁ * s ^ α + θ)) * LaplaceTransform.realLaplaceTransform h_k s := by
      rw [LaplaceTransform.realLaplaceTransform_prabhakarIntegral hα0 hα0 hs_pos hω_s
        (hh_int s hs), Real.rpow_neg_one]
      have hsα : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs_pos α).ne'
      have h1 : 1 - ω * s ^ (-α) ≠ 0 := by
        rw [Real.rpow_neg hs_pos.le, ← div_eq_mul_inv, sub_ne_zero]
        exact ((div_lt_one (Real.rpow_pos_of_pos hs_pos α)).mpr
          ((le_abs_self ω).trans_lt hω_s)).ne'
      rw [Real.rpow_neg hs_pos.le]
      dsimp only [ω]
      field_simp [hd₁.ne', hsα, hD_pos.ne', h1]
      ring
    have hv_lap : LaplaceTransform.realLaplaceTransform v s =
        (d₁ * s ^ (α - 1) / (d₁ * s ^ α + θ)) * u_k 0 +
          (1 / (d₁ * s ^ α + θ)) * LaplaceTransform.realLaplaceTransform h_k s := by
      rw [← hml_lap, ← hpr_lap]
      simp only [LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul,
        ← integral_mul_const]
      have h1 : IntegrableOn
          (fun r ↦ Real.exp (-s * r) * Real.mittagLefflerOne α (ω * r ^ α) * u_k 0)
          (Set.Ioi 0) :=
        (Real.integrableOn_exp_neg_mul_mittagLefflerOne hα0 hs_pos hω_s).mul_const (u_k 0)
      have h2 : IntegrableOn
          (fun r ↦ d₁⁻¹ * (Real.exp (-s * r) * MeasureTheory.prabhakarIntegral α α ω 1 0 h_k r))
          (Set.Ioi 0) :=
        (integrableOn_exp_neg_mul_prabhakarIntegral_zero hα0 hs_pos hω_s (hh_int s hs)).const_mul
          d₁⁻¹
      rw [← integral_add h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [v]
      ring
    have huv_lap : LaplaceTransform.realLaplaceTransform u_k s =
        LaplaceTransform.realLaplaceTransform v s := hu_lap.trans hv_lap.symm
    simpa only [LaplaceTransform.realLaplaceTransform_def, neg_mul] using huv_lap
  have heq_Ioi := eq_of_laplace_eq_of_continuousOn (hu_cont.mono Ioi_subset_Ici_self) hv_cont
    (by simpa only [neg_mul] using hu_int s₀ le_rfl)
    (by simpa only [neg_mul] using hv_int s₀ le_rfl) hlap
  exact (heq_Ioi ht_pos).trans (hv_eq ht)

/-- Operator-coordinate bridge for `laplace_mild_mode_eq`: if the $k$-th Dirichlet mode of
$u(t) \in D^\nu(\Omega)$ and dual forcing $h(t) \in D^{-\mu}(\Omega)$ satisfies the scalar
fractional Sobolev–Galpern ODE, then the $k$-th coordinate of $u(t)$ equals the $k$-th coordinate
of $\mathscr{S}(t) u(0) + \int_0^t \mathscr{R}(t - \tau) h(\tau)\,d\tau$. -/
theorem laplace_mild_mode_eq_repr {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) (k : ℕ)
    {u : ℝ → DScale S ν} {h : ℝ → DNegScale S μ}
    (hu_cont : ContinuousOn (fun t ↦ S.basis.repr (u t).val k) (Set.Ici 0))
    (hu_diff : DifferentiableOn ℝ (fun t ↦ S.basis.repr (u t).val k) (Set.Ioi 0))
    (hh_cont : ContinuousOn (fun t ↦ h t (dScaleBasisVec S μ k)) (Set.Ici 0))
    {s₀ : ℝ} (hs₀ : 1 ≤ s₀)
    (hu_int : ∀ s ≥ s₀,
      IntegrableOn (fun t ↦ Real.exp (-s * t) * S.basis.repr (u t).val k) (Set.Ioi 0))
    (hdu_int : ∀ s ≥ s₀,
      IntegrableOn (fun t ↦ Real.exp (-s * t) * deriv (fun r ↦ S.basis.repr (u r).val k) t)
        (Set.Ioi 0))
    (hh_int : ∀ s ≥ s₀,
      IntegrableOn (fun t ↦ Real.exp (-s * t) * h t (dScaleBasisVec S μ k)) (Set.Ioi 0))
    (heq : ∀ t ∈ Set.Ioi (0 : ℝ),
      (1 + S.kappa k) * MeasureTheory.caputoDeriv α 0 (fun r ↦ S.basis.repr (u r).val k) t +
        S.kappa k * S.basis.repr (u t).val k = h t (dScaleBasisVec S μ k))
    {t : ℝ} (ht : 0 ≤ t) :
    S.basis.repr (u t).val k =
      S.basis.repr (opS hα0 hα1 S hν t (u 0)).val k +
        ∫ τ in (0 : ℝ)..t,
          S.basis.repr (opRNeg hα0 hα1 S hν hμ hsum (t - τ) (h τ)).val k := by
  rw [laplace_mild_mode_eq hα0 hα1 S k hu_cont hu_diff hh_cont hs₀ hu_int hdu_int hh_int heq ht,
    opS_val_repr, max_eq_left ht]
  congr 1
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  rw [opRNeg_val_repr]
  split_ifs with hle
  · exact absurd (sub_pos.mpr hτ.2) (not_lt.mpr hle)
  · ring

end ModalLaplace

/-! ### Section 4: $\alpha$-Hölder Continuity and Duhamel Integral Regularity -/

section HolderAndDuhamel

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma opS_diff_mult_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (k : ℕ) :
    |Real.mittagLefflerOne α (-S.kappa k * t₂ ^ α / (1 + S.kappa k)) -
        Real.mittagLefflerOne α (-S.kappa k * t₁ ^ α / (1 + S.kappa k))| ≤
      (mlNegConst α α / α) * (t₂ - t₁) ^ α := by
  set a : ℝ := S.kappa k / (1 + S.kappa k)
  have hk := S.kappa_all_pos k
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  have ha_le : a ≤ 1 := by dsimp only [a]; exact (div_le_one (by positivity)).mpr (by linarith)
  let f : ℝ → ℝ := fun r ↦ Real.mittagLefflerOne α (-a * r ^ α)
  let f' : ℝ → ℝ := fun r ↦ -a * r ^ (α - 1) * Real.mittagLeffler α α (-a * r ^ α)
  have hcont : ContinuousOn f (Set.Icc t₁ t₂) :=
    ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))).continuousOn
  have hderiv : ∀ r ∈ Set.Ioo t₁ t₂, HasDerivAt f (f' r) r := fun r hr ↦
    hasDerivAt_mittagLefflerOne_neg_rpow hα0 (ht₁.trans_lt hr.1)
  have hint : IntervalIntegrable f' volume t₁ t₂ := by
    have hcont_g : ContinuousOn (fun r : ℝ ↦ -a * Real.mittagLeffler α α (-a * r ^ α))
        (Set.uIcc t₁ t₂) := by
      rw [Set.uIcc_of_le ht₁₂]
      exact (continuous_const.mul ((Real.contDiff_mittagLeffler hα0 α).continuous.comp
        (continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)))).continuousOn
    have hrpow : IntervalIntegrable (fun r : ℝ ↦ r ^ (α - 1)) volume t₁ t₂ :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
    exact (hrpow.continuousOn_mul hcont_g).congr_ae
      (Eventually.of_forall fun r ↦ by dsimp only [f']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hcont hderiv hint
  have hsub_eq : Real.mittagLefflerOne α (-S.kappa k * t₂ ^ α / (1 + S.kappa k)) -
      Real.mittagLefflerOne α (-S.kappa k * t₁ ^ α / (1 + S.kappa k)) =
      ∫ r in t₁..t₂, f' r := by
    rw [hftc]; dsimp only [f, a]; congr 2 <;> ring
  rw [hsub_eq]
  have hbd : ∀ r ∈ Set.Icc t₁ t₂, ‖f' r‖ ≤ mlNegConst α α * r ^ (α - 1) := fun r hr ↦ by
    rcases eq_or_lt_of_le (ht₁.trans hr.1) with rfl | hr_pos
    · dsimp only [f']
      rw [Real.zero_rpow (by linarith : α - 1 ≠ 0), mul_zero, zero_mul, norm_zero, mul_zero]
    · have hx_nn : 0 ≤ a * r ^ α := mul_nonneg ha_nn (Real.rpow_nonneg hr_pos.le α)
      have hml : |Real.mittagLeffler α α (-a * r ^ α)| ≤ mlNegConst α α := by
        rw [show -a * r ^ α = -(a * r ^ α) by ring]
        exact (abs_mittagLeffler_neg_le hα0 hα1 hx_nn).trans
          (div_le_self (mlNegConst_pos α α).le (by linarith))
      rw [Real.norm_eq_abs]
      dsimp only [f']
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha_nn,
        abs_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
      calc a * r ^ (α - 1) * |Real.mittagLeffler α α (-a * r ^ α)|
          ≤ 1 * r ^ (α - 1) * mlNegConst α α := by gcongr
        _ = mlNegConst α α * r ^ (α - 1) := by ring
  have hint_bd : IntervalIntegrable (fun r : ℝ ↦ mlNegConst α α * r ^ (α - 1)) volume t₁ t₂ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul _
  have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm ht₁₂).trans
    (intervalIntegral.integral_mono_on ht₁₂ hint.norm hint_bd hbd)
  have hrpow_int : ∫ r in t₁..t₂, mlNegConst α α * r ^ (α - 1) =
      (mlNegConst α α / α) * (t₂ ^ α - t₁ ^ α) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < α - 1)),
      show α - 1 + 1 = α by ring]
    ring
  have hrpow_sub : t₂ ^ α - t₁ ^ α ≤ (t₂ - t₁) ^ α := by
    have hle := Real.rpow_add_le_add_rpow ht₁ (sub_nonneg.mpr ht₁₂) hα0.le hα1.le
    rw [add_sub_cancel] at hle
    linarith
  rw [Real.norm_eq_abs] at hnorm_le
  exact (hnorm_le.trans_eq hrpow_int).trans
    (mul_le_mul_of_nonneg_left hrpow_sub (div_nonneg (mlNegConst_pos α α).le hα0.le))

/-- $\alpha$-Hölder continuity estimate for $\mathscr{S}(t)$ on $[0, \infty)$:
there exists $C > 0$ (depending only on $\alpha$) such that
$\|\mathscr{S}(t_2) u - \mathscr{S}(t_1) u\|_{D^\nu} \le C (t_2 - t_1)^\alpha \|u\|_{D^\nu}$
for all $0 \le t_1 \le t_2$ and $u \in D^\nu(\Omega)$. -/
theorem norm_opS_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ C > 0, ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → ∀ (u : DScale S ν),
      ‖opS hα0 hα1 S hν t₂ u - opS hα0 hα1 S hν t₁ u‖ ≤ C * (t₂ - t₁) ^ α * ‖u‖ := by
  refine ⟨mlNegConst α α / α, div_pos (mlNegConst_pos α α) hα0,
    fun {t₁ t₂} ht₁ ht₁₂ u ↦ ?_⟩
  have hM_nn : 0 ≤ (mlNegConst α α / α) * (t₂ - t₁) ^ α :=
    mul_nonneg (div_nonneg (mlNegConst_pos α α).le hα0.le)
      (Real.rpow_nonneg (sub_nonneg.mpr ht₁₂) α)
  have hmult := opS_diff_mult_bound hα0 hα1 S ht₁ ht₁₂
  have heq : opS hα0 hα1 S hν t₂ u - opS hα0 hα1 S hν t₁ u =
      scaleDiag S hν hν
        (fun k ↦ Real.mittagLefflerOne α (-S.kappa k * t₂ ^ α / (1 + S.kappa k)) -
          Real.mittagLefflerOne α (-S.kappa k * t₁ ^ α / (1 + S.kappa k)))
        ((mlNegConst α α / α) * (t₂ - t₁) ^ α) hM_nn hmult u := by
    apply (dScaleHilbertBasis S hν).repr.injective; apply lp.ext; funext k
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_opS_apply, repr_opS_apply,
      repr_scaleDiag_apply, max_eq_left (ht₁.trans ht₁₂), max_eq_left ht₁, sub_mul]
  rw [heq]
  exact norm_scaleDiag_apply_le S hν hν _ _ hM_nn hmult u

/-- Strong continuity of $t \mapsto \mathscr{S}(t) u$ on $\mathbb{R}$ for every
$u \in D^\nu(\Omega)$. -/
theorem continuous_opS_apply {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν : ℝ} (hν : 0 ≤ ν) (u : DScale S ν) :
    Continuous (fun t : ℝ ↦ opS hα0 hα1 S hν t u) := by
  obtain ⟨C, _, hbd⟩ := norm_opS_sub_le hα0 hα1 S hν
  have hop_max : (fun t : ℝ ↦ opS hα0 hα1 S hν t u) =
      (fun t : ℝ ↦ opS hα0 hα1 S hν t u) ∘ (fun t : ℝ ↦ max t 0) := funext fun t ↦ by
    rcases le_total t 0 with ht | ht
    · rw [Function.comp_apply, max_eq_right ht, opS_of_nonpos hα0 hα1 S hν ht, opS_zero]
    · rw [Function.comp_apply, max_eq_left ht]
  have hcont_nonneg : ContinuousOn (fun t : ℝ ↦ opS hα0 hα1 S hν t u) (Set.Ici 0) := by
    intro t₀ (ht₀ : 0 ≤ t₀)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun t : ℝ ↦ C * |t - t₀| ^ α * ‖u‖) (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ C * |t - t₀| ^ α * ‖u‖) (𝓝 t₀)
          (𝓝 (C * |t₀ - t₀| ^ α * ‖u‖)) :=
        ((continuous_const.mul ((continuous_abs.comp
          (continuous_id.sub continuous_const)).rpow_const
            fun _ ↦ Or.inr hα0.le)).mul continuous_const).continuousAt.tendsto
      rw [sub_self, abs_zero, Real.zero_rpow hα0.ne', mul_zero, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hbd ht₀ hle u
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hbd ht hle u
  rw [hop_max]
  exact hcont_nonneg.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0

private lemma opRNeg_diff_mult_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (k : ℕ) :
    |(S.kappa k ^ (r / 2) / (1 + S.kappa k)) *
        (r₂ ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * r₂ ^ α / (1 + S.kappa k))) -
      (S.kappa k ^ (r / 2) / (1 + S.kappa k)) *
        (r₁ ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * r₁ ^ α / (1 + S.kappa k)))| ≤
      (mlNegConst α (α - 1) / (1 - α)) * (r₁ ^ (α - 1) - r₂ ^ (α - 1)) := by
  have hk := S.kappa_all_pos k
  have hpow_nn : 0 ≤ S.kappa k ^ (r / 2) / (1 + S.kappa k) := by positivity
  have hpow_le : S.kappa k ^ (r / 2) / (1 + S.kappa k) ≤ 1 :=
    (div_le_one (by positivity)).mpr (rpow_le_one_add hk.le (by linarith) (by linarith))
  set a : ℝ := S.kappa k / (1 + S.kappa k)
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  let g : ℝ → ℝ := fun τ ↦ τ ^ (α - 1) * Real.mittagLeffler α α (-a * τ ^ α)
  let g' : ℝ → ℝ := fun τ ↦ τ ^ (α - 2) * Real.mittagLeffler α (α - 1) (-a * τ ^ α)
  have hcont : ContinuousOn g (Set.Icc r₁ r₂) :=
    (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Set.Icc r₁ r₂) ↦
        Or.inl (hr₁.trans_le hτ.1).ne').mul
      ((Real.contDiff_mittagLeffler hα0 α).continuous.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))).continuousOn
  have hderiv : ∀ τ ∈ Set.Ioo r₁ r₂, HasDerivAt g (g' τ) τ := fun τ hτ ↦
    hasDerivAt_rpow_mul_mittagLeffler_neg_rpow hα0 (hr₁.trans hτ.1)
  have hint : IntervalIntegrable g' volume r₁ r₂ :=
    ContinuousOn.intervalIntegrable_of_Icc hr₁₂
      ((continuousOn_id.rpow_const fun τ (hτ : τ ∈ Set.Icc r₁ r₂) ↦
          Or.inl (hr₁.trans_le hτ.1).ne').mul
        ((Real.contDiff_mittagLeffler hα0 (α - 1)).continuous.comp
          (continuous_const.mul
            (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))).continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr₁₂ hcont hderiv hint
  have hbd : ∀ τ ∈ Set.Icc r₁ r₂, ‖g' τ‖ ≤ mlNegConst α (α - 1) * τ ^ (α - 2) := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := hr₁.trans_le hτ.1
    have hx_nn : 0 ≤ a * τ ^ α := mul_nonneg ha_nn (Real.rpow_nonneg hτ_pos.le α)
    have hml : |Real.mittagLeffler α (α - 1) (-a * τ ^ α)| ≤ mlNegConst α (α - 1) := by
      rw [show -a * τ ^ α = -(a * τ ^ α) by ring]
      exact (abs_mittagLeffler_neg_le hα0 hα1 hx_nn).trans
        (div_le_self (mlNegConst_pos α (α - 1)).le (by linarith))
    rw [Real.norm_eq_abs]; dsimp only [g']
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hτ_pos.le _)]
    calc τ ^ (α - 2) * |Real.mittagLeffler α (α - 1) (-a * τ ^ α)|
        ≤ τ ^ (α - 2) * mlNegConst α (α - 1) :=
          mul_le_mul_of_nonneg_left hml (Real.rpow_nonneg hτ_pos.le _)
      _ = mlNegConst α (α - 1) * τ ^ (α - 2) := by ring
  have hnot0 : (0 : ℝ) ∉ [[r₁, r₂]] := by
    rw [uIcc_of_le hr₁₂]; exact fun h0 ↦ absurd h0.1 (not_le.mpr hr₁)
  have hint_bd : IntervalIntegrable (fun τ : ℝ ↦ mlNegConst α (α - 1) * τ ^ (α - 2))
      volume r₁ r₂ :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hnot0)).const_mul _
  have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm hr₁₂).trans
    (intervalIntegral.integral_mono_on hr₁₂ hint.norm hint_bd hbd)
  have hrpow_int : ∫ τ in r₁..r₂, mlNegConst α (α - 1) * τ ^ (α - 2) =
      (mlNegConst α (α - 1) / (1 - α)) * (r₁ ^ (α - 1) - r₂ ^ (α - 1)) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by intro h; linarith, hnot0⟩), show α - 2 + 1 = α - 1 by ring]
    have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    have hne' : α - 1 ≠ 0 := by linarith
    field_simp [hne, hne']; ring
  have hdiff_le : |g r₂ - g r₁| ≤
      (mlNegConst α (α - 1) / (1 - α)) * (r₁ ^ (α - 1) - r₂ ^ (α - 1)) := by
    rw [← hftc, ← Real.norm_eq_abs]; exact hnorm_le.trans_eq hrpow_int
  have hfac :
      (S.kappa k ^ (r / 2) / (1 + S.kappa k)) *
          (r₂ ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * r₂ ^ α / (1 + S.kappa k))) -
        (S.kappa k ^ (r / 2) / (1 + S.kappa k)) *
          (r₁ ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * r₁ ^ α / (1 + S.kappa k))) =
      (S.kappa k ^ (r / 2) / (1 + S.kappa k)) * (g r₂ - g r₁) := by
    dsimp only [g, a]; ring_nf
  rw [hfac, abs_mul, abs_of_nonneg hpow_nn]
  calc (S.kappa k ^ (r / 2) / (1 + S.kappa k)) * |g r₂ - g r₁|
      ≤ 1 * ((mlNegConst α (α - 1) / (1 - α)) * (r₁ ^ (α - 1) - r₂ ^ (α - 1))) :=
        mul_le_mul hpow_le hdiff_le (abs_nonneg _) zero_le_one
    _ = (mlNegConst α (α - 1) / (1 - α)) * (r₁ ^ (α - 1) - r₂ ^ (α - 1)) := one_mul _

/-- Operator-norm continuity modulus for $\mathscr{R}(r)$ on $(0, \infty)$:
there exists $C' > 0$ (depending only on $\alpha$) such that
$\|\mathscr{R}(r_2) - \mathscr{R}(r_1)\|_{\mathscr{L}(D^{-\mu}, D^\nu)} \le
C' (r_1^{\alpha - 1} - r_2^{\alpha - 1})$ for all $0 < r_1 \le r_2$. -/
theorem opNorm_opRNeg_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) :
    ∃ C' > 0, ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      ‖opRNeg hα0 hα1 S hν hμ hsum r₂ - opRNeg hα0 hα1 S hν hμ hsum r₁‖ ≤
        C' * (r₁ ^ (α - 1) - r₂ ^ (α - 1)) := by
  let C' : ℝ := mlNegConst α (α - 1) / (1 - α)
  have hC'_pos : 0 < C' := div_pos (mlNegConst_pos α (α - 1)) (sub_pos.mpr hα1)
  refine ⟨C', hC'_pos, fun {r₁ r₂} hr₁ hr₁₂ ↦ ?_⟩
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hM_nn : 0 ≤ C' * (r₁ ^ (α - 1) - r₂ ^ (α - 1)) :=
    mul_nonneg hC'_pos.le (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hr₁ hr₁₂ (by linarith)))
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun w ↦ ?_
  let c : ℕ → ℝ := fun k ↦
    (S.kappa k ^ ((ν + μ) / 2) / (1 + S.kappa k)) *
      (r₂ ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * r₂ ^ α / (1 + S.kappa k))) -
    (S.kappa k ^ ((ν + μ) / 2) / (1 + S.kappa k)) *
      (r₁ ^ (α - 1) * Real.mittagLeffler α α (-S.kappa k * r₁ ^ α / (1 + S.kappa k)))
  have hmult : ∀ k, |c k| ≤ C' * (r₁ ^ (α - 1) - r₂ ^ (α - 1)) :=
    opRNeg_diff_mult_bound hα0 hα1 S (add_nonneg hν hμ) hsum hr₁ hr₁₂
  have heq : (opRNeg hα0 hα1 S hν hμ hsum r₂ - opRNeg hα0 hα1 S hν hμ hsum r₁) w =
      dNegScaleDiag S hν hμ c (C' * (r₁ ^ (α - 1) - r₂ ^ (α - 1))) hM_nn hmult w := by
    apply (dScaleHilbertBasis S hν).repr.injective; apply lp.ext; funext k
    rw [sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
      repr_opRNeg_apply, repr_opRNeg_apply, repr_dNegScaleDiag_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd hr₂ (not_lt.mpr h)),
      ite_eq_right_iff.mpr (fun h ↦ absurd hr₁ (not_lt.mpr h)), sub_mul]
  rw [heq]
  exact norm_dNegScaleDiag_apply_le S hν hμ c _ hM_nn hmult w

/-- Operator-norm continuity of $r \mapsto \mathscr{R}(r)$ on $(0, \infty)$. -/
theorem continuousOn_opRNeg_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) :
    ContinuousOn (opRNeg hα0 hα1 S hν hμ hsum) (Set.Ioi 0) := by
  obtain ⟨C', _, hbd⟩ := opNorm_opRNeg_sub_le hα0 hα1 S hν hμ hsum
  intro r₀ (hr₀ : 0 < r₀)
  refine ContinuousAt.continuousWithinAt (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  have hlim : Tendsto (fun r : ℝ ↦ C' * |r ^ (α - 1) - r₀ ^ (α - 1)|) (𝓝 r₀) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ C' * |r ^ (α - 1) - r₀ ^ (α - 1)|) r₀ :=
      continuousAt_const.mul (ContinuousAt.abs
        ((continuousAt_id.rpow_const (Or.inl hr₀.ne')).sub continuousAt_const))
    simpa using hcont.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ioi_mem_nhds hr₀] with r (hr : 0 < r)
  rcases le_total r₀ r with hle | hle
  · have hle' : r ^ (α - 1) ≤ r₀ ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hr₀ hle (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hle'), neg_sub]
    exact hbd hr₀ hle
  · have hle' : r₀ ^ (α - 1) ≤ r ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hr hle (by linarith)
    rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hle')]
    exact hbd hr hle

/-- The Duhamel integral operator
$(\mathcal{D}_{\mathscr{R}} g)(t) = \int_0^t \mathscr{R}(t - \tau) g(\tau)\,d\tau$
mapping $g : \mathbb{R} \to D^{-\mu}(\Omega)$ to $D^\nu(\Omega)$ ($\nu, \mu \ge 0$,
$\nu + \mu \le 2$). -/
def duhamelOpR {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    (g : ℝ → DNegScale S μ) (t : ℝ) : DScale S ν :=
  ∫ τ in (0 : ℝ)..t, opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g τ)

/-- Definitional unfolding of `duhamelOpR`. -/
theorem duhamelOpR_def {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    (g : ℝ → DNegScale S μ) (t : ℝ) :
    duhamelOpR hα0 hα1 S hν hμ hsum g t =
      ∫ τ in (0 : ℝ)..t, opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g τ) :=
  duhamelOpR.eq_1 hα0 hα1 S hν hμ hsum g t

/-- For $t \le 0$, the Duhamel integral `duhamelOpR` vanishes. -/
theorem duhamelOpR_of_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    (g : ℝ → DNegScale S μ) {t : ℝ} (ht : t ≤ 0) :
    duhamelOpR hα0 hα1 S hν hμ hsum g t = 0 := by
  rw [duhamelOpR_def, intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
  have hzero : ∫ τ in Set.Ioc t 0, opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g τ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    rw [opRNeg_of_nonpos hα0 hα1 S hν hμ hsum (sub_nonpos.mpr hτ.1.le), zero_apply]
  rw [hzero, neg_zero]

/-- At $t = 0$, `duhamelOpR` vanishes. -/
@[simp]
theorem duhamelOpR_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2) (g : ℝ → DNegScale S μ) :
    duhamelOpR hα0 hα1 S hν hμ hsum g 0 = 0 :=
  duhamelOpR_of_nonpos hα0 hα1 S hν hμ hsum g le_rfl

private lemma intervalIntegrable_sub_rpow {α : ℝ} (hα0 : 0 < α) (t a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (α - 1)) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := t - a) (b := t - b)
    (by linarith : -1 < α - 1)).comp_sub_left t
  simpa only [sub_sub_cancel] using h

private lemma integral_sub_rpow {α : ℝ} (hα0 : 0 < α) (t a b : ℝ) :
    ∫ τ in a..b, (t - τ) ^ (α - 1) = ((t - a) ^ α - (t - b) ^ α) / α := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) t,
    integral_rpow (Or.inl (by linarith : -1 < α - 1)), show α - 1 + 1 = α by ring]

private lemma norm_opRNeg_sub_apply_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    {t τ B : ℝ} (hτt : τ ≤ t) {w : DNegScale S μ} (hw : ‖w‖ ≤ B) :
    ‖opRNeg hα0 hα1 S hν hμ hsum (t - τ) w‖ ≤ opRBound α * B * (t - τ) ^ (α - 1) := by
  rcases eq_or_lt_of_le hτt with rfl | hlt
  · simp [opRNeg_zero, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
  · have hpos : 0 < t - τ := sub_pos.mpr hlt
    calc ‖opRNeg hα0 hα1 S hν hμ hsum (t - τ) w‖
        ≤ opRBound α * (t - τ) ^ (α - 1) * ‖w‖ :=
          norm_opRNeg_le hα0 hα1 S hν hμ hsum hpos w
      _ ≤ opRBound α * (t - τ) ^ (α - 1) * B :=
          mul_le_mul_of_nonneg_left hw
            (mul_nonneg (opRBound_pos α).le (Real.rpow_nonneg hpos.le _))
      _ = opRBound α * B * (t - τ) ^ (α - 1) := by ring

private lemma intervalIntegrable_opRNeg_apply_on {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    {T B a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (htT : t ≤ T)
    {g : ℝ → DNegScale S μ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 T)))
    (hg_bdd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖g τ‖ ≤ B) :
    IntervalIntegrable (fun τ ↦ opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g τ)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas_Ioo : AEStronglyMeasurable
      (fun τ ↦ opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g τ)) (volume.restrict (Set.Ioo a b)) := by
    have hA_cont : ContinuousOn (fun τ : ℝ ↦ opRNeg hα0 hα1 S hν hμ hsum (t - τ))
        (Set.Ioo a b) :=
      (continuousOn_opRNeg_Ioi hα0 hα1 S hν hμ hsum).comp
        (continuous_const.sub continuous_id).continuousOn fun τ hτ ↦ sub_pos.mpr (hτ.2.trans_le hbt)
    have hA_meas : AEStronglyMeasurable (fun τ : ℝ ↦ opRNeg hα0 hα1 S hν hμ hsum (t - τ))
        (volume.restrict (Set.Ioo a b)) :=
      hA_cont.aestronglyMeasurable measurableSet_Ioo
    have hg_sub : AEStronglyMeasurable g (volume.restrict (Set.Ioo a b)) :=
      hg_meas.mono_measure (Measure.restrict_mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha (hbt.trans htT))) le_rfl)
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂ hA_meas hg_sub
  have hmeas : AEStronglyMeasurable
      (fun τ ↦ opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g τ)) (volume.restrict (Set.Ioc a b)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hrpow_int : IntegrableOn (fun τ : ℝ ↦ opRBound α * B * (t - τ) ^ (α - 1))
      (Set.Ioc a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_sub_rpow hα0 t a b)).const_mul _
  refine hrpow_int.mono' hmeas ?_
  have hae : ∀ᵐ τ ∂volume.restrict (Set.Ioc a b), τ ∈ Set.Ioo a b := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae] with τ hτ
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) T := ⟨ha.trans hτ.1.le, hτ.2.le.trans (hbt.trans htT)⟩
  exact norm_opRNeg_sub_apply_le hα0 hα1 S hν hμ hsum (hτ.2.le.trans hbt) (hg_bdd τ hτ_mem)

/-- Interval integrability of the Duhamel integrand $\tau \mapsto \mathscr{R}(t - \tau) g(\tau)$ on
$[0, t]$ for any bounded `AEStronglyMeasurable` $g$ on $[0, T]$. -/
theorem intervalIntegrable_opRNeg_apply {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    {T B t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {g : ℝ → DNegScale S μ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 T)))
    (hg_bdd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖g τ‖ ≤ B) :
    IntervalIntegrable (fun τ ↦ opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g τ)) volume 0 t :=
  intervalIntegrable_opRNeg_apply_on hα0 hα1 S hν hμ hsum le_rfl ht le_rfl htT hg_meas hg_bdd

/-- Pointwise norm estimate for the difference of two Duhamel integrals:
$\|\mathcal{D}_{\mathscr{R}} g_1(t) - \mathcal{D}_{\mathscr{R}} g_2(t)\|_{D^\nu} \le
C_2 \int_0^t (t - \tau)^{\alpha - 1} \|g_1(\tau) - g_2(\tau)\|_{D^{-\mu}}\,d\tau$. -/
theorem norm_duhamelOpR_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    {T B₁ B₂ t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {g₁ g₂ : ℝ → DNegScale S μ}
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Set.Icc 0 T)))
    (hg₁_bdd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖g₁ τ‖ ≤ B₁)
    (hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (Set.Icc 0 T)))
    (hg₂_bdd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖g₂ τ‖ ≤ B₂) :
    ‖duhamelOpR hα0 hα1 S hν hμ hsum g₁ t - duhamelOpR hα0 hα1 S hν hμ hsum g₂ t‖ ≤
      opRBound α * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * ‖g₁ τ - g₂ τ‖ := by
  have hint₁ := intervalIntegrable_opRNeg_apply hα0 hα1 S hν hμ hsum ht htT hg₁_meas hg₁_bdd
  have hint₂ := intervalIntegrable_opRNeg_apply hα0 hα1 S hν hμ hsum ht htT hg₂_meas hg₂_bdd
  have hint_sub := intervalIntegrable_opRNeg_apply hα0 hα1 S hν hμ hsum ht htT
    (hg₁_meas.sub hg₂_meas) fun τ hτ ↦
      (norm_sub_le _ _).trans (add_le_add (hg₁_bdd τ hτ) (hg₂_bdd τ hτ))
  have hsub_meas : AEStronglyMeasurable (fun τ ↦ (t - τ) ^ (α - 1) * ‖g₁ τ - g₂ τ‖)
      (volume.restrict (Set.Ioc 0 t)) := by
    have hrpow := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (intervalIntegrable_sub_rpow hα0 t 0 t)).1
    have hg_diff := ((hg₁_meas.sub hg₂_meas).norm).mono_measure
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl htT)) le_rfl)
    exact hrpow.mul hg_diff
  have hint_rhs : IntervalIntegrable (fun τ ↦ opRBound α * ((t - τ) ^ (α - 1) * ‖g₁ τ - g₂ τ‖))
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have hbd_int : IntegrableOn (fun τ : ℝ ↦ opRBound α * (B₁ + B₂) * (t - τ) ^ (α - 1))
        (Set.Ioc 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
        (intervalIntegrable_sub_rpow hα0 t 0 t)).const_mul _
    refine hbd_int.mono' (hsub_meas.const_mul (opRBound α)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans htT⟩
    have hnorm : ‖g₁ τ - g₂ τ‖ ≤ B₁ + B₂ :=
      (norm_sub_le _ _).trans (add_le_add (hg₁_bdd τ hτ_mem) (hg₂_bdd τ hτ_mem))
    have hnn_pow : 0 ≤ (t - τ) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _
    rw [Real.norm_of_nonneg (mul_nonneg (opRBound_pos α).le (mul_nonneg hnn_pow (norm_nonneg _)))]
    calc opRBound α * ((t - τ) ^ (α - 1) * ‖g₁ τ - g₂ τ‖)
        ≤ opRBound α * ((t - τ) ^ (α - 1) * (B₁ + B₂)) := by gcongr; exact (opRBound_pos α).le
      _ = opRBound α * (B₁ + B₂) * (t - τ) ^ (α - 1) := by ring
  rw [duhamelOpR_def, duhamelOpR_def, ← intervalIntegral.integral_sub hint₁ hint₂]
  have hsub_op : (fun τ ↦ opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g₁ τ) -
      opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g₂ τ)) =
      fun τ ↦ opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g₁ τ - g₂ τ) :=
    funext fun τ ↦ ((opRNeg hα0 hα1 S hν hμ hsum (t - τ)).map_sub (g₁ τ) (g₂ τ)).symm
  rw [hsub_op]
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
  have hmono : (∫ τ in (0 : ℝ)..t, ‖opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g₁ τ - g₂ τ)‖) ≤
      ∫ τ in (0 : ℝ)..t, opRBound α * ((t - τ) ^ (α - 1) * ‖g₁ τ - g₂ τ‖) := by
    refine intervalIntegral.integral_mono_on ht hint_sub.norm hint_rhs fun τ hτ ↦ ?_
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · rw [sub_self, opRNeg_zero, zero_apply, norm_zero, Real.zero_rpow (by linarith : α - 1 ≠ 0),
        zero_mul, mul_zero]
    · have h := norm_opRNeg_le hα0 hα1 S hν hμ hsum (sub_pos.mpr hlt) (g₁ τ - g₂ τ)
      linarith [h]
  exact hmono.trans_eq (intervalIntegral.integral_const_mul _ _)

/-- Norm bound $\|\mathcal{D}_{\mathscr{R}} g(t)\|_{D^\nu} \le (C_2 B / \alpha) t^\alpha$ for
bounded `AEStronglyMeasurable` $g$ on $[0, T]$. -/
theorem norm_duhamelOpR_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    {T B t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {g : ℝ → DNegScale S μ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 T)))
    (hg_bdd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖g τ‖ ≤ B) :
    ‖duhamelOpR hα0 hα1 S hν hμ hsum g t‖ ≤ (opRBound α * B / α) * t ^ α := by
  have hint := intervalIntegrable_opRNeg_apply hα0 hα1 S hν hμ hsum ht htT hg_meas hg_bdd
  have hint_bd : IntervalIntegrable (fun τ : ℝ ↦ opRBound α * B * (t - τ) ^ (α - 1)) volume 0 t :=
    (intervalIntegrable_sub_rpow hα0 t 0 t).const_mul _
  rw [duhamelOpR_def]
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
  refine (intervalIntegral.integral_mono_on ht hint.norm hint_bd fun τ hτ ↦
    norm_opRNeg_sub_apply_le hα0 hα1 S hν hμ hsum hτ.2
      (hg_bdd τ ⟨hτ.1, hτ.2.trans htT⟩)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_sub_rpow hα0 t 0 t, sub_zero, sub_self,
    Real.zero_rpow hα0.ne', sub_zero]
  ring

/-- $\alpha$-Hölder continuity estimate for the Duhamel integral `duhamelOpR`:
for bounded `AEStronglyMeasurable` $g$ on $[0, T]$, there exists $H > 0$ (depending only on
$\alpha$) such that
$\|\mathcal{D}_{\mathscr{R}} g(t_2) - \mathcal{D}_{\mathscr{R}} g(t_1)\|_{D^\nu} \le
H B (t_2 - t_1)^\alpha$ for all $0 \le t_1 \le t_2 \le T$. -/
theorem norm_duhamelOpR_sub_apply_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    {T B : ℝ} {g : ℝ → DNegScale S μ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 T)))
    (hg_bdd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖g τ‖ ≤ B) :
    ∃ H > 0, ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      ‖duhamelOpR hα0 hα1 S hν hμ hsum g t₂ - duhamelOpR hα0 hα1 S hν hμ hsum g t₁‖ ≤
        H * B * (t₂ - t₁) ^ α := by
  obtain ⟨C', hC'_pos, hdiff⟩ := opNorm_opRNeg_sub_le hα0 hα1 S hν hμ hsum
  refine ⟨(C' + opRBound α) / α, div_pos (add_pos hC'_pos (opRBound_pos α)) hα0,
    fun {t₁ t₂} ht₁ ht₁₂ ht₂T ↦ ?_⟩
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hg_bdd 0 ⟨le_rfl, ht₁.trans (ht₁₂.trans ht₂T)⟩)
  have hI_01_t2 := intervalIntegrable_opRNeg_apply_on hα0 hα1 S hν hμ hsum le_rfl ht₁ ht₁₂ ht₂T
    hg_meas hg_bdd
  have hI_12_t2 := intervalIntegrable_opRNeg_apply_on hα0 hα1 S hν hμ hsum ht₁ ht₁₂ le_rfl ht₂T
    hg_meas hg_bdd
  have hI_01_t1 := intervalIntegrable_opRNeg_apply_on hα0 hα1 S hν hμ hsum le_rfl ht₁ le_rfl
    (ht₁₂.trans ht₂T) hg_meas hg_bdd
  have hsplit : duhamelOpR hα0 hα1 S hν hμ hsum g t₂ - duhamelOpR hα0 hα1 S hν hμ hsum g t₁ =
      (∫ τ in (0 : ℝ)..t₁,
        (opRNeg hα0 hα1 S hν hμ hsum (t₂ - τ) (g τ) -
          opRNeg hα0 hα1 S hν hμ hsum (t₁ - τ) (g τ))) +
        ∫ τ in t₁..t₂, opRNeg hα0 hα1 S hν hμ hsum (t₂ - τ) (g τ) := by
    rw [duhamelOpR_def, duhamelOpR_def, ← intervalIntegral.integral_add_adjacent_intervals
      hI_01_t2 hI_12_t2, intervalIntegral.integral_sub hI_01_t2 hI_01_t1]
    abel
  have hbd_tail : ‖∫ τ in t₁..t₂, opRNeg hα0 hα1 S hν hμ hsum (t₂ - τ) (g τ)‖ ≤
      (opRBound α / α) * B * (t₂ - t₁) ^ α := by
    have hint_bd : IntervalIntegrable (fun τ : ℝ ↦ opRBound α * B * (t₂ - τ) ^ (α - 1))
        volume t₁ t₂ := (intervalIntegrable_sub_rpow hα0 t₂ t₁ t₂).const_mul _
    refine ((intervalIntegral.norm_integral_le_integral_norm ht₁₂).trans
      (intervalIntegral.integral_mono_on ht₁₂ hI_12_t2.norm hint_bd fun τ hτ ↦
        norm_opRNeg_sub_apply_le hα0 hα1 S hν hμ hsum hτ.2
          (hg_bdd τ ⟨ht₁.trans hτ.1, hτ.2.trans ht₂T⟩))).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_sub_rpow hα0 t₂ t₁ t₂, sub_self,
      Real.zero_rpow hα0.ne', sub_zero]
    ring
  have hbd_head : ‖∫ τ in (0 : ℝ)..t₁,
        (opRNeg hα0 hα1 S hν hμ hsum (t₂ - τ) (g τ) -
          opRNeg hα0 hα1 S hν hμ hsum (t₁ - τ) (g τ))‖ ≤
      (C' / α) * B * (t₂ - t₁) ^ α := by
    let phi : ℝ → ℝ := fun τ ↦ C' * B * ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1))
    have hphi_int : IntervalIntegrable phi volume 0 t₁ :=
      ((intervalIntegrable_sub_rpow hα0 t₁ 0 t₁).sub
        (intervalIntegrable_sub_rpow hα0 t₂ 0 t₁)).const_mul _
    have hmono : (∫ τ in (0 : ℝ)..t₁,
          ‖opRNeg hα0 hα1 S hν hμ hsum (t₂ - τ) (g τ) -
            opRNeg hα0 hα1 S hν hμ hsum (t₁ - τ) (g τ)‖) ≤
        ∫ τ in (0 : ℝ)..t₁, phi τ := by
      rw [intervalIntegral.integral_of_le ht₁, intervalIntegral.integral_of_le ht₁,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁).mp
          (hI_01_t2.sub hI_01_t1).norm).mono_set Ioo_subset_Ioc_self)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁).mp hphi_int).mono_set
          Ioo_subset_Ioc_self)
        measurableSet_Ioo fun τ hτ ↦ ?_
      have hr₁ : 0 < t₁ - τ := sub_pos.mpr hτ.2
      have hr₁₂ : t₁ - τ ≤ t₂ - τ := sub_le_sub_right ht₁₂ τ
      have hclm := ContinuousLinearMap.le_opNorm
        (opRNeg hα0 hα1 S hν hμ hsum (t₂ - τ) - opRNeg hα0 hα1 S hν hμ hsum (t₁ - τ)) (g τ)
      rw [sub_apply] at hclm
      calc ‖opRNeg hα0 hα1 S hν hμ hsum (t₂ - τ) (g τ) -
              opRNeg hα0 hα1 S hν hμ hsum (t₁ - τ) (g τ)‖
          ≤ ‖opRNeg hα0 hα1 S hν hμ hsum (t₂ - τ) -
              opRNeg hα0 hα1 S hν hμ hsum (t₁ - τ)‖ * ‖g τ‖ := hclm
        _ ≤ (C' * ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1))) * B :=
            mul_le_mul (hdiff hr₁ hr₁₂) (hg_bdd τ ⟨hτ.1.le, hτ.2.le.trans (ht₁₂.trans ht₂T)⟩)
              (norm_nonneg _) (mul_nonneg hC'_pos.le
                (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hr₁ hr₁₂ (by linarith))))
        _ = phi τ := by dsimp only [phi]; ring
    have heval : (∫ τ in (0 : ℝ)..t₁, phi τ) =
        (C' / α) * B * (t₁ ^ α + (t₂ - t₁) ^ α - t₂ ^ α) := by
      dsimp only [phi]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (intervalIntegrable_sub_rpow hα0 t₁ 0 t₁)
          (intervalIntegrable_sub_rpow hα0 t₂ 0 t₁),
        integral_sub_rpow hα0 t₁ 0 t₁, integral_sub_rpow hα0 t₂ 0 t₁,
        sub_zero, sub_zero, sub_self, Real.zero_rpow hα0.ne', sub_zero]
      ring
    have hrpow_le : t₁ ^ α + (t₂ - t₁) ^ α - t₂ ^ α ≤ (t₂ - t₁) ^ α := by
      have h12 : t₁ ^ α ≤ t₂ ^ α := Real.rpow_le_rpow ht₁ ht₁₂ hα0.le
      linarith
    exact (intervalIntegral.norm_integral_le_integral_norm ht₁).trans
      (hmono.trans ((heval).le.trans
        (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (div_nonneg hC'_pos.le hα0.le) hB))))
  rw [hsplit]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (C' / α) * B * (t₂ - t₁) ^ α + (opRBound α / α) * B * (t₂ - t₁) ^ α :=
        add_le_add hbd_head hbd_tail
    _ = ((C' + opRBound α) / α) * B * (t₂ - t₁) ^ α := by ring

/-- Continuity of $t \mapsto \mathcal{D}_{\mathscr{R}} g(t)$ on $[0, T]$ in $D^\nu(\Omega)$
for any bounded `AEStronglyMeasurable` $g$ on $[0, T]$. -/
theorem continuousOn_duhamelOpR {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    {T B : ℝ} {g : ℝ → DNegScale S μ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 T)))
    (hg_bdd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖g τ‖ ≤ B) :
    ContinuousOn (duhamelOpR hα0 hα1 S hν hμ hsum g) (Set.Icc 0 T) := by
  obtain ⟨H, _, hbd⟩ := norm_duhamelOpR_sub_apply_le hα0 hα1 S hν hμ hsum hg_meas hg_bdd
  intro t₀ ht₀
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun t : ℝ ↦ H * B * |t - t₀| ^ α) (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ H * B * |t - t₀| ^ α) (𝓝 t₀)
        (𝓝 (H * B * |t₀ - t₀| ^ α)) :=
      (continuous_const.mul ((continuous_abs.comp
        (continuous_id.sub continuous_const)).rpow_const
          fun _ ↦ Or.inr hα0.le)).continuousAt.tendsto
    rw [sub_self, abs_zero, Real.zero_rpow hα0.ne', mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  rcases le_total t₀ t with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hbd ht₀.1 hle ht.2
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact hbd ht.1 hle ht₀.2

/-- Dominated convergence theorem for the Duhamel integral `duhamelOpR`: if $(g_n)$ is uniformly
bounded and `AEStronglyMeasurable` on $[0, T]$ and converges pointwise on $[0, T]$ to $g$, then
$\mathcal{D}_{\mathscr{R}} g_n(t) \to \mathcal{D}_{\mathscr{R}} g(t)$ in $D^\nu(\Omega)$ for
every $t \in [0, T]$. -/
theorem tendsto_duhamelOpR_of_dominated {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    {T B : ℝ} {gₙ : ℕ → ℝ → DNegScale S μ} {g : ℝ → DNegScale S μ}
    (hgₙ_meas : ∀ n, AEStronglyMeasurable (gₙ n) (volume.restrict (Set.Icc 0 T)))
    (hgₙ_bdd : ∀ n, ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖gₙ n τ‖ ≤ B)
    (hlim : ∀ τ ∈ Set.Icc (0 : ℝ) T, Tendsto (fun n ↦ gₙ n τ) atTop (𝓝 (g τ)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Tendsto (fun n ↦ duhamelOpR hα0 hα1 S hν hμ hsum (gₙ n) t) atTop
      (𝓝 (duhamelOpR hα0 hα1 S hν hμ hsum g t)) := by
  have : CompleteSpace (DScale S ν) := completeSpace_dScale S hν
  simp only [duhamelOpR_def, intervalIntegral.integral_of_le ht.1]
  let bound : ℝ → ℝ := fun τ ↦ opRBound α * B * (t - τ) ^ (α - 1)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioc 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      ((intervalIntegrable_sub_rpow hα0 t 0 t).const_mul _)
  have hmeas_n : ∀ n, AEStronglyMeasurable
      (fun τ ↦ opRNeg hα0 hα1 S hν hμ hsum (t - τ) (gₙ n τ))
      (volume.restrict (Set.Ioc 0 t)) := fun n ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      (intervalIntegrable_opRNeg_apply hα0 hα1 S hν hμ hsum ht.1 ht.2 (hgₙ_meas n)
        (hgₙ_bdd n))).1
  have h_bd : ∀ n, ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 t),
      ‖opRNeg hα0 hα1 S hν hμ hsum (t - τ) (gₙ n τ)‖ ≤ bound τ := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact norm_opRNeg_sub_apply_le hα0 hα1 S hν hμ hsum hτ.2
      (hgₙ_bdd n τ ⟨hτ.1.le, hτ.2.trans ht.2⟩)
  have h_lim : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 t),
      Tendsto (fun n ↦ opRNeg hα0 hα1 S hν hμ hsum (t - τ) (gₙ n τ)) atTop
        (𝓝 (opRNeg hα0 hα1 S hν hμ hsum (t - τ) (g τ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact ((opRNeg hα0 hα1 S hν hμ hsum (t - τ)).continuous.tendsto (g τ)).comp
      (hlim τ ⟨hτ.1.le, hτ.2.trans ht.2⟩)
  exact MeasureTheory.tendsto_integral_of_dominated_convergence bound hmeas_n hbound_int h_bd h_lim

end HolderAndDuhamel

end Papers.arxiv_2108_07681
