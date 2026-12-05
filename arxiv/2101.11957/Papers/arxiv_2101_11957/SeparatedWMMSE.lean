/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Xu, Bruno Clerckx, Jianyun
   Zhang, "Multi-Antenna Joint Radar and Communications: Precoder Optimization and Weighted
   Sum-Rate vs Probing Power Tradeoff", arXiv:2101.11957 (v1), https://arxiv.org/abs/2101.11957,
   DOI: https://doi.org/10.1109/ACCESS.2020.3025156. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2101_11957.SystemModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# WMMSE-SDP Reformulation and Algorithm 1 for Separated RadCom

This module formalizes the Weighted Minimized Mean Square Error (WMMSE) and semidefinite
programming (SDP) reformulation for the separated-deployment multi-antenna joint
radar–communication (RadCom) transmission optimization problem, together with the alternating
WMMSE-SDP algorithm, following Section IV.A of Chengcheng Xu, Bruno Clerckx, and Jianyun Zhang,
*Multi-Antenna Joint Radar and Communications: Precoder Optimization and Weighted Sum-Rate vs
Probing Power Tradeoff* (`arXiv:2101.11957v1`).

## Main declarations

* **MSE, MMSE equalizers, and base-2 rate–WMMSE duality**:
  `Papers.arxiv_2101_11957.sepTotalRxPower`, `Papers.arxiv_2101_11957.one_le_sepTotalRxPower`,
  `Papers.arxiv_2101_11957.sepTotalRxPower_pos`,
  `Papers.arxiv_2101_11957.sepTotalRxPower_eq_sepInterfNoise_add`,
  `Papers.arxiv_2101_11957.sepMSE`, `Papers.arxiv_2101_11957.sepMMSEEqualizer`,
  `Papers.arxiv_2101_11957.sepMinMSE`, `Papers.arxiv_2101_11957.isLeast_range_sepMSE`,
  `Papers.arxiv_2101_11957.sepMSE_eq_sepMinMSE_iff`, `Papers.arxiv_2101_11957.sepMinMSE_pos`,
  `Papers.arxiv_2101_11957.sepMinMSE_le_one`,
  `Papers.arxiv_2101_11957.sepSINR_eq_inv_sepMinMSE_sub_one`,
  `Papers.arxiv_2101_11957.sepRate_eq_neg_logb_sepMinMSE`,
  `Papers.arxiv_2101_11957.sepAugWMSE`, `Papers.arxiv_2101_11957.sepOptWeightLogb`,
  `Papers.arxiv_2101_11957.isLeast_sepAugWMSE`, `Papers.arxiv_2101_11957.sepAugWMSEScaled`,
  `Papers.arxiv_2101_11957.isLeast_sepAugWMSEScaled`, `Papers.arxiv_2101_11957.sepWMMSEObj`,
  `Papers.arxiv_2101_11957.isMaxOn_sepObjective_iff_isMinOn_sepWMMSEObj`,
  `Papers.arxiv_2101_11957.isMaxOn_sepObjective_of_isMinOn_sepWMMSEObj`.
* **Probing-power complement matrix, SDP convexity, and Algorithm 1**:
  `Papers.arxiv_2101_11957.steeringComplementMat`,
  `Papers.arxiv_2101_11957.isHermitian_steeringComplementMat`,
  `Papers.arxiv_2101_11957.posSemidef_steeringComplementMat`,
  `Papers.arxiv_2101_11957.steeringComplementMat_mulVec_self`,
  `Papers.arxiv_2101_11957.steeringComplementMat_ula_eq`,
  `Papers.arxiv_2101_11957.re_trace_steeringComplementMat_mul`,
  `Papers.arxiv_2101_11957.sepSDPObj`, `Papers.arxiv_2101_11957.sepSDPObj_eq_on_trace_eq`,
  `Papers.arxiv_2101_11957.convex_sepFeasibleSet`, `Papers.arxiv_2101_11957.convexOn_sepSDPObj`,
  `Papers.arxiv_2101_11957.exists_isMinOn_sepSDPObj`, `Papers.arxiv_2101_11957.wmmseSdpStep`,
  `Papers.arxiv_2101_11957.wmmseSdpIter`, `Papers.arxiv_2101_11957.isSepFeasible_wmmseSdpIter`,
  `Papers.arxiv_2101_11957.sepPenalizedObjective`,
  `Papers.arxiv_2101_11957.sepPenalizedObjective_wmmseSdpIter_le_succ`.
* **Discrepancy and refutation witnesses**:
  `Papers.arxiv_2101_11957.erratum_sepAugWMSE_inv_not_min`,
  `Papers.arxiv_2101_11957.erratum_sepWMMSE_div_two_infeasible`,
  `Papers.arxiv_2101_11957.erratum_sepWMMSE_ineq_not_equiv`.

## Source correspondence

Anchored to `access.tex` (`arXiv:2101.11957v1`), Section IV.A:

* Received power, MSE, MMSE equalizer, and MMSE (Eqs. (11)–(13)): `sepTotalRxPower`, `sepMSE`,
  `sepMMSEEqualizer`, `sepMinMSE`, `isLeast_range_sepMSE`, `sepSINR_eq_inv_sepMinMSE_sub_one`,
  `sepRate_eq_neg_logb_sepMinMSE`.
* Augmented WMSE and optimal weights (Eqs. (14)–(15)): `sepAugWMSE`, `sepOptWeightLogb`,
  `isLeast_sepAugWMSE`, `sepAugWMSEScaled`, `isLeast_sepAugWMSEScaled`.
* Joint WMMSE reformulation (Eq. (16)): `sepWMMSEObj`,
  `isMaxOn_sepObjective_iff_isMinOn_sepWMMSEObj`,
  `isMaxOn_sepObjective_of_isMinOn_sepWMMSEObj`.
* Probing-power complement matrix and SDP subproblem (Eqs. (17)–(18), Algorithm 1):
  `steeringComplementMat`, `posSemidef_steeringComplementMat`, `steeringComplementMat_ula_eq`,
  `re_trace_steeringComplementMat_mul`, `sepSDPObj`, `sepSDPObj_eq_on_trace_eq`,
  `convex_sepFeasibleSet`, `convexOn_sepSDPObj`, `exists_isMinOn_sepSDPObj`, `wmmseSdpStep`,
  `wmmseSdpIter`, `sepPenalizedObjective_wmmseSdpIter_le_succ`.

## Formalization notes

All items below concern compiled text in `access.tex` (`arXiv:2101.11957v1`), Section IV.A, and
are established under standard Lean axioms:

1. **Base-2 factor in augmented WMSE optimality (Eqs. (14)–(15))**: Section IV.A defines
   $\xi_k = w_k \varepsilon_k - \log_2(w_k)$ and states $\min_{w_k, g_k} \xi_k = 1 - R_k^S$
   (Eq. (14)) attained at $w_k^* = (\varepsilon_k^{\mathrm{MMSE}})^{-1}$ (Eq. (15)).
   Differentiating $\xi_k$ with respect to $w_k$ yields
   $w_k^* = (\varepsilon_k^{\mathrm{MMSE}} \ln 2)^{-1}$ (`sepOptWeightLogb`) and minimum
   $(\ln 2)^{-1} + \log_2(\ln 2) - R_k^S$ (`isLeast_sepAugWMSE`). The value $1 - R_k^S$ at
   $(\varepsilon_k^{\mathrm{MMSE}})^{-1}$ corresponds instead to the rescaled augmented WMSE
   `(w * ε - Real.log w - 1) / Real.log 2 + 1` (`sepAugWMSEScaled`, `isLeast_sepAugWMSEScaled`).
   Witnessed by `erratum_sepAugWMSE_inv_not_min`.
2. **Factor `Ntr / 2` in constraint (Eq. (16b))**: The intermediate WMMSE problem Eq. (16b) in
   Section IV.A writes $\mathrm{diag}(\mathbf{R}_{\mathrm{x}}) = P_{\mathrm{r}} \mathbf{1} /
   (N_{\mathrm{tr}} / 2)$ in place of the radar per-antenna power constraint
   $\mathrm{diag}(\mathbf{R}_{\mathrm{x}}) = P_{\mathrm{r}} \mathbf{1} / N_{\mathrm{tr}}$ from
   Eq. (9b) and Eq. (18). Witnessed by `erratum_sepWMMSE_div_two_infeasible`.
3. **Refutation of trace-inequality equivalence in the SDP reformulation (Eqs. (17)–(18))**:
   In Eq. (17), substituting $N_{\mathrm{tc}} \mathrm{tr}(\mathbf{P} \mathbf{P}^H)$ in place of
   $N_{\mathrm{tc}} P_{\mathrm{c}}$ and dropping the constant $-N_{\mathrm{tc}} P_{\mathrm{c}}$
   in Eq. (18) produces `sepSDPObj = sepWMMSEObj + Ntc * tr(P Pᴴ)` rather than a constant shift
   `sepWMMSEObj + Ntc * Pc`, agreeing up to a constant only on the non-convex boundary
   $\mathrm{tr}(\mathbf{P} \mathbf{P}^H) = P_{\mathrm{c}}$ (`sepSDPObj_eq_on_trace_eq`). Under
   the convex inequality constraint $\mathrm{tr}(\mathbf{P} \mathbf{P}^H) \le P_{\mathrm{c}}$, a
   global minimizer of `sepSDPObj` can fail to maximize `sepObjective`, and strictly suboptimal
   precoders can achieve strictly smaller `sepSDPObj` values. Witnessed by
   `erratum_sepWMMSE_ineq_not_equiv`.
-/

public section

namespace Papers.arxiv_2101_11957

open Matrix PaperLib
open scoped ComplexConjugate ComplexOrder

/-! ### Private matrix, trace, and convexity helpers -/

section Helpers

private theorem trace_mul_vecMulVec_eq {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    (A * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ A *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem trace_vecMulVec_mul_eq {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (A : Matrix ι ι ℂ) :
    (Matrix.vecMulVec v (star v) * A).trace = star v ⬝ᵥ A *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem re_trace_vecMulVec_mul_eq_hermQuadForm {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (A : Matrix ι ι ℂ) :
    ((Matrix.vecMulVec v (star v) * A).trace).re = Matrix.hermQuadForm A v := by
  rw [trace_vecMulVec_mul_eq, Matrix.hermQuadForm_def, RCLike.re_to_complex]

private theorem real_smul_eq_coe_smul {ι : Type*} (r : ℝ) (x : ι → ℂ) :
    r • x = (r : ℂ) • x := by ext i; simp [Complex.real_smul]

private theorem mat_real_smul_eq_coe_smul {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    r • M = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]

private theorem hermQuadForm_convex_comb_le {ι : Type*} [Fintype ι] {Z : Matrix ι ι ℂ}
    (hZ : Z.PosSemidef) (u v : ι → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Matrix.hermQuadForm Z (a • u + b • v) ≤
      a * Matrix.hermQuadForm Z u + b * Matrix.hermQuadForm Z v := by
  rw [real_smul_eq_coe_smul a u, real_smul_eq_coe_smul b v]
  have hstar : star ((a : ℂ) • u + (b : ℂ) • v) = (a : ℂ) • star u + (b : ℂ) • star v := by
    ext i; simp [star_add, star_mul, Complex.conj_ofReal, mul_comm]
  have hmul : Z *ᵥ ((a : ℂ) • u + (b : ℂ) • v) = (a : ℂ) • (Z *ᵥ u) + (b : ℂ) • (Z *ᵥ v) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
  have hcross : (star v ⬝ᵥ Z *ᵥ u).re = (star u ⬝ᵥ Z *ᵥ v).re := by
    rw [← hZ.isHermitian.star_dotProduct_mulVec_comm u v, RCLike.star_def, Complex.conj_re]
  have hm : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z ↦ by simp [Complex.mul_re]
  have hmul3 : ∀ (r s : ℝ) (z : ℂ), ((r : ℂ) * ((s : ℂ) * z)).re = r * s * z.re :=
    fun r s z ↦ by rw [← mul_assoc, ← Complex.ofReal_mul, hm]
  have hexp : Matrix.hermQuadForm Z ((a : ℂ) • u + (b : ℂ) • v) =
      a ^ 2 * Matrix.hermQuadForm Z u + 2 * a * b * (star u ⬝ᵥ Z *ᵥ v).re +
        b ^ 2 * Matrix.hermQuadForm Z v := by
    simp only [Matrix.hermQuadForm_def, hstar, hmul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_add, RCLike.re_to_complex,
      Complex.add_re, hmul3, hcross]
    ring
  have hsub := hZ.hermQuadForm_nonneg (u - v)
  rw [hZ.isHermitian.hermQuadForm_sub_vec u v, RCLike.re_to_complex] at hsub
  have hdiff : a * Matrix.hermQuadForm Z u + b * Matrix.hermQuadForm Z v -
      Matrix.hermQuadForm Z ((a : ℂ) • u + (b : ℂ) • v) =
      a * b * (Matrix.hermQuadForm Z u - 2 * (star u ⬝ᵥ Z *ᵥ v).re +
        Matrix.hermQuadForm Z v) := by
    rw [hexp]; calc _ = (a + b) * (a * Matrix.hermQuadForm Z u + b * Matrix.hermQuadForm Z v) -
        (a ^ 2 * Matrix.hermQuadForm Z u + 2 * a * b * (star u ⬝ᵥ Z *ᵥ v).re +
          b ^ 2 * Matrix.hermQuadForm Z v) := by rw [hab, one_mul]
      _ = _ := by ring
  linarith [mul_nonneg (mul_nonneg ha hb) hsub]

private theorem normSq_dotProduct_convex_comb_le {ι : Type*} [Fintype ι] (c u v : ι → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖star c ⬝ᵥ (a • u + b • v)‖ ^ 2 ≤ a * ‖star c ⬝ᵥ u‖ ^ 2 + b * ‖star c ⬝ᵥ v‖ ^ 2 := by
  rw [real_smul_eq_coe_smul a u, real_smul_eq_coe_smul b v, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have htri : ‖(a : ℂ) * (star c ⬝ᵥ u) + (b : ℂ) * (star c ⬝ᵥ v)‖ ≤
      a * ‖star c ⬝ᵥ u‖ + b * ‖star c ⬝ᵥ v‖ :=
    (norm_add_le _ _).trans_eq (by simp [abs_of_nonneg ha, abs_of_nonneg hb])
  have hsq : (a * ‖star c ⬝ᵥ u‖ + b * ‖star c ⬝ᵥ v‖) ^ 2 ≤
      a * ‖star c ⬝ᵥ u‖ ^ 2 + b * ‖star c ⬝ᵥ v‖ ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖star c ⬝ᵥ u‖ - ‖star c ⬝ᵥ v‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq

private theorem continuous_colNormSq {m n : Type*} [Fintype m] (v : m → ℂ) (k : n) :
    Continuous (fun P : Matrix m n ℂ ↦ ‖star v ⬝ᵥ (fun i ↦ P i k)‖ ^ 2) :=
  ((continuous_const.dotProduct (continuous_pi fun i ↦
    (continuous_apply k).comp ((continuous_apply i).comp continuous_id))).norm).pow 2

private theorem continuous_hermQuadForm {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    Continuous (fun A : Matrix ι ι ℂ ↦ Matrix.hermQuadForm A x) := by
  simp_rw [Matrix.hermQuadForm_def]
  change Continuous (fun A : Matrix ι ι ℂ ↦ Complex.re (star x ⬝ᵥ A *ᵥ x))
  exact Complex.continuous_re.comp
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

end Helpers

/-! ### MSE, MMSE equalizers, and rate–WMMSE duality (Section IV.A) -/

section RateWMMSE

/-- Total received signal-plus-interference-plus-noise power `Tₖ` at user `k` in the separated
deployment: `∑ j, |hₖᴴ pⱼ|² + fₖᴴ Rₓ fₖ + 1`. -/
noncomputable def sepTotalRxPower {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) : ℝ :=
  (∑ j : Fin K, ‖star (h k) ⬝ᵥ (fun i ↦ P i j)‖ ^ 2) + Matrix.hermQuadForm Rx (f k) + 1

/-- Definitional formula for `sepTotalRxPower`. -/
theorem sepTotalRxPower_def {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) :
    sepTotalRxPower h f P Rx k =
      (∑ j : Fin K, ‖star (h k) ⬝ᵥ (fun i ↦ P i j)‖ ^ 2) + Matrix.hermQuadForm Rx (f k) + 1 :=
  by rw [sepTotalRxPower]

/-- Trace-form identity `((Rx * (f k) (f k)ᴴ).trace).re = hermQuadForm Rx (f k)`. -/
theorem re_trace_mul_vecMulVec_eq_hermQuadForm_radar {Ntr : ℕ}
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (v : Fin Ntr → ℂ) :
    ((Rx * Matrix.vecMulVec v (star v)).trace).re = Matrix.hermQuadForm Rx v := by
  rw [trace_mul_vecMulVec_eq, Matrix.hermQuadForm_def, RCLike.re_to_complex]

/-- For positive semidefinite `Rx`, `sepTotalRxPower` is at least `1`. -/
theorem one_le_sepTotalRxPower {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    1 ≤ sepTotalRxPower h f P Rx k := by
  rw [sepTotalRxPower_def]
  have h1 : 0 ≤ ∑ j : Fin K, ‖star (h k) ⬝ᵥ (fun i ↦ P i j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [hRx.hermQuadForm_nonneg (f k)]

/-- For positive semidefinite `Rx`, `sepTotalRxPower` is strictly positive. -/
theorem sepTotalRxPower_pos {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    0 < sepTotalRxPower h f P Rx k :=
  lt_of_lt_of_le zero_lt_one (one_le_sepTotalRxPower h f P hRx k)

/-- Decomposition `sepTotalRxPower = sepInterfNoise + |hₖᴴ pₖ|²`. -/
theorem sepTotalRxPower_eq_sepInterfNoise_add {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) :
    sepTotalRxPower h f P Rx k =
      sepInterfNoise h f P Rx k + ‖star (h k) ⬝ᵥ (fun i ↦ P i k)‖ ^ 2 := by
  rw [sepTotalRxPower_def, sepInterfNoise_def,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ ‖star (h k) ⬝ᵥ (fun i ↦ P i j)‖ ^ 2)
      (Finset.mem_univ k)]
  ring

/-- Mean square error `εₖ` at user `k` for scalar equalizer `g` in the separated deployment. -/
noncomputable def sepMSE {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) (g : ℂ) : ℝ :=
  Optimization.mmseAffine (sepTotalRxPower h f P Rx k) (star (h k) ⬝ᵥ fun i ↦ P i k) g

/-- Definitional formula for `sepMSE`. -/
theorem sepMSE_def {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) (g : ℂ) :
    sepMSE h f P Rx k g =
      Optimization.mmseAffine (sepTotalRxPower h f P Rx k) (star (h k) ⬝ᵥ fun i ↦ P i k) g :=
  by rw [sepMSE]

/-- MMSE-optimal scalar linear equalizer `gₖ^{MMSE} = pₖᴴ hₖ Tₖ⁻¹` for user `k`. -/
noncomputable def sepMMSEEqualizer {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) : ℂ :=
  Optimization.mmseOptEqualizer (sepTotalRxPower h f P Rx k) (star (h k) ⬝ᵥ fun i ↦ P i k)

/-- Definitional formula for `sepMMSEEqualizer`. -/
theorem sepMMSEEqualizer_def {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) :
    sepMMSEEqualizer h f P Rx k =
      Optimization.mmseOptEqualizer (sepTotalRxPower h f P Rx k) (star (h k) ⬝ᵥ fun i ↦ P i k) :=
  by rw [sepMMSEEqualizer]

/-- Minimum MSE `εₖ^{MMSE} = (Tₖ - |hₖᴴ pₖ|²) / Tₖ` at user `k` in the separated deployment. -/
noncomputable def sepMinMSE {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) : ℝ :=
  Optimization.mmseMin (sepTotalRxPower h f P Rx k) (star (h k) ⬝ᵥ fun i ↦ P i k)

/-- Definitional formula for `sepMinMSE`. -/
theorem sepMinMSE_def {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) :
    sepMinMSE h f P Rx k =
      Optimization.mmseMin (sepTotalRxPower h f P Rx k) (star (h k) ⬝ᵥ fun i ↦ P i k) :=
  by rw [sepMinMSE]

/-- Evaluating `sepMSE` at `sepMMSEEqualizer` attains `sepMinMSE` for PSD `Rx`. -/
@[simp]
theorem sepMSE_mmseOptEqualizer {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    sepMSE h f P Rx k (sepMMSEEqualizer h f P Rx k) = sepMinMSE h f P Rx k :=
  Optimization.mmseAffine_mmseOptEqualizer (sepTotalRxPower_pos h f P hRx k).ne' _

/-- For PSD `Rx`, `sepMinMSE` lower-bounds `sepMSE` for every equalizer `g`. -/
theorem sepMinMSE_le_sepMSE {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) (g : ℂ) :
    sepMinMSE h f P Rx k ≤ sepMSE h f P Rx k g :=
  Optimization.mmseMin_le_mmseAffine (sepTotalRxPower_pos h f P hRx k) _ g

/-- For PSD `Rx`, `sepMinMSE` is the least element of the range of `g ↦ sepMSE h f P Rx k g`. -/
theorem isLeast_range_sepMSE {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    IsLeast (Set.range (sepMSE h f P Rx k)) (sepMinMSE h f P Rx k) :=
  Optimization.isLeast_range_mmseAffine (sepTotalRxPower_pos h f P hRx k) _

/-- For PSD `Rx`, `sepMSE` attains `sepMinMSE` iff `g = sepMMSEEqualizer`. -/
theorem sepMSE_eq_sepMinMSE_iff {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) (g : ℂ) :
    sepMSE h f P Rx k g = sepMinMSE h f P Rx k ↔ g = sepMMSEEqualizer h f P Rx k :=
  Optimization.mmseAffine_eq_mmseMin_iff (sepTotalRxPower_pos h f P hRx k) _ g

/-- For positive semidefinite `Rx`, `sepMinMSE` is strictly positive. -/
theorem sepMinMSE_pos {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    0 < sepMinMSE h f P Rx k := by
  refine Optimization.mmseMin_pos_of_normSq_lt ?_
  rw [sepTotalRxPower_eq_sepInterfNoise_add]
  linarith [one_le_sepInterfNoise h f P hRx k]

/-- For positive semidefinite `Rx`, `sepMinMSE` is at most `1`. -/
theorem sepMinMSE_le_one {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    sepMinMSE h f P Rx k ≤ 1 :=
  Optimization.mmseMin_le_one (sepTotalRxPower_pos h f P hRx k) _

/-- Exact SINR–MMSE identity `γₖ^S = (εₖ^{MMSE})⁻¹ - 1` for positive semidefinite `Rx`. -/
theorem sepSINR_eq_inv_sepMinMSE_sub_one {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    sepSINR h f P Rx k = (sepMinMSE h f P Rx k)⁻¹ - 1 := by
  rw [sepSINR_def, sepMinMSE_def, sepTotalRxPower_eq_sepInterfNoise_add,
    add_comm (sepInterfNoise h f P Rx k)]
  exact Optimization.sinr_eq_inv_mmseMin_sub_one (star (h k) ⬝ᵥ fun i ↦ P i k)
    (sepInterfNoise_pos h f P hRx k)

/-- Exact rate–MMSE identity `Rₖ^S = -\log₂(εₖ^{MMSE})` for positive semidefinite `Rx`. -/
theorem sepRate_eq_neg_logb_sepMinMSE {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    sepRate h f P Rx k = -Real.logb 2 (sepMinMSE h f P Rx k) := by
  rw [sepRate_def, sepSINR_def, sepMinMSE_def, sepTotalRxPower_eq_sepInterfNoise_add,
    add_comm (sepInterfNoise h f P Rx k)]
  exact Optimization.logb_one_add_sinr_eq_neg_logb_mmseMin one_lt_two
    (star (h k) ⬝ᵥ fun i ↦ P i k) (sepInterfNoise_pos h f P hRx k)

/-- Literal base-2 augmented weighted MSE `ξₖ(w, g) = w * εₖ(g) - \log₂(w)` at user `k`. -/
noncomputable def sepAugWMSE {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) (w : ℝ) (g : ℂ) : ℝ :=
  Optimization.wmseLogb 2 w (sepMSE h f P Rx k g)

/-- Definitional formula for `sepAugWMSE`. -/
theorem sepAugWMSE_def {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) (w : ℝ) (g : ℂ) :
    sepAugWMSE h f P Rx k w g = Optimization.wmseLogb 2 w (sepMSE h f P Rx k g) :=
  by rw [sepAugWMSE]

/-- Optimal positive MSE weight `(εₖ^{MMSE} * \mathrm{log} 2)⁻¹` for `sepAugWMSE`. -/
noncomputable def sepOptWeightLogb {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) : ℝ :=
  (sepMinMSE h f P Rx k * Real.log 2)⁻¹

/-- Definitional formula for `sepOptWeightLogb`. -/
theorem sepOptWeightLogb_def {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) :
    sepOptWeightLogb h f P Rx k = (sepMinMSE h f P Rx k * Real.log 2)⁻¹ :=
  by rw [sepOptWeightLogb]

/-- For positive semidefinite `Rx`, `sepOptWeightLogb` is strictly positive. -/
theorem sepOptWeightLogb_pos {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    0 < sepOptWeightLogb h f P Rx k := by
  rw [sepOptWeightLogb_def]
  exact inv_pos.mpr (mul_pos (sepMinMSE_pos h f P hRx k) (Real.log_pos one_lt_two))

/-- Lower bound for `sepAugWMSE` over `0 < w` and `g : ℂ` when `Rx` is positive semidefinite. -/
theorem le_sepAugWMSE {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K)
    {w : ℝ} (hw : 0 < w) (g : ℂ) :
    (Real.log 2)⁻¹ + Real.logb 2 (Real.log 2) - sepRate h f P Rx k ≤
      sepAugWMSE h f P Rx k w g := by
  have h1 := Optimization.inv_log_add_logb_le_wmseLogb one_lt_two hw (sepMinMSE_pos h f P hRx k)
  have h2 : Optimization.wmseLogb 2 w (sepMinMSE h f P Rx k) ≤ sepAugWMSE h f P Rx k w g := by
    rw [sepAugWMSE_def, Optimization.wmseLogb_def, Optimization.wmseLogb_def]
    linarith [mul_le_mul_of_nonneg_left (sepMinMSE_le_sepMSE h f P hRx k g) hw.le]
  rw [sepRate_eq_neg_logb_sepMinMSE h f P hRx k]; linarith

/-- Evaluating `sepAugWMSE` at `(sepOptWeightLogb, sepMMSEEqualizer)` attains its minimum value. -/
@[simp]
theorem sepAugWMSE_opt {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    sepAugWMSE h f P Rx k (sepOptWeightLogb h f P Rx k) (sepMMSEEqualizer h f P Rx k) =
      (Real.log 2)⁻¹ + Real.logb 2 (Real.log 2) - sepRate h f P Rx k := by
  have hmin := (Optimization.wmseLogb_eq_min_iff one_lt_two (sepOptWeightLogb_pos h f P hRx k)
    (sepMinMSE_pos h f P hRx k)).2 (sepOptWeightLogb_def h f P Rx k)
  rw [sepAugWMSE_def, sepMSE_mmseOptEqualizer h f P hRx k, hmin,
    sepRate_eq_neg_logb_sepMinMSE h f P hRx k]
  ring

/-- Characterization of optimality in `sepAugWMSE` for `0 < w` and PSD `Rx`. -/
theorem sepAugWMSE_eq_min_iff {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K)
    {w : ℝ} (hw : 0 < w) (g : ℂ) :
    sepAugWMSE h f P Rx k w g =
        (Real.log 2)⁻¹ + Real.logb 2 (Real.log 2) - sepRate h f P Rx k ↔
      w = sepOptWeightLogb h f P Rx k ∧ g = sepMMSEEqualizer h f P Rx k := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; exact sepAugWMSE_opt h f P hRx k⟩
  have h1 := Optimization.inv_log_add_logb_le_wmseLogb one_lt_two hw (sepMinMSE_pos h f P hRx k)
  have h2 : Optimization.wmseLogb 2 w (sepMinMSE h f P Rx k) ≤ sepAugWMSE h f P Rx k w g := by
    rw [sepAugWMSE_def, Optimization.wmseLogb_def, Optimization.wmseLogb_def]
    linarith [mul_le_mul_of_nonneg_left (sepMinMSE_le_sepMSE h f P hRx k g) hw.le]
  rw [sepRate_eq_neg_logb_sepMinMSE h f P hRx k] at heq
  have hw_eq : Optimization.wmseLogb 2 w (sepMinMSE h f P Rx k) =
      (Real.log 2)⁻¹ + Real.logb 2 (Real.log 2) + Real.logb 2 (sepMinMSE h f P Rx k) := by
    linarith
  have hmse_eq : w * sepMinMSE h f P Rx k = w * sepMSE h f P Rx k g := by
    rw [sepAugWMSE_def, Optimization.wmseLogb_def] at heq
    rw [Optimization.wmseLogb_def] at hw_eq; linarith
  refine ⟨?_, ?_⟩
  · rw [sepOptWeightLogb_def]
    exact (Optimization.wmseLogb_eq_min_iff one_lt_two hw (sepMinMSE_pos h f P hRx k)).1 hw_eq
  · rw [← sepMSE_eq_sepMinMSE_iff h f P hRx k g]
    exact ((mul_left_cancel₀ hw.ne') hmse_eq).symm

/-- For PSD `Rx`, `sepAugWMSE` achieves its least value over `(0, ∞) × ℂ` at
`(sepOptWeightLogb, sepMMSEEqualizer)`. -/
theorem isLeast_sepAugWMSE {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    IsLeast
      ((fun p : ℝ × ℂ ↦ sepAugWMSE h f P Rx k p.1 p.2) '' (Set.Ioi 0 ×ˢ Set.univ))
      ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2) - sepRate h f P Rx k) :=
  ⟨⟨(sepOptWeightLogb h f P Rx k, sepMMSEEqualizer h f P Rx k),
    ⟨sepOptWeightLogb_pos h f P hRx k, Set.mem_univ _⟩, sepAugWMSE_opt h f P hRx k⟩,
    by rintro _ ⟨⟨w, g⟩, ⟨hw, _⟩, rfl⟩; exact le_sepAugWMSE h f P hRx k hw g⟩

/-- Rescaled augmented WMSE `(w * εₖ - \mathrm{log} w - 1) / \mathrm{log} 2 + 1`, whose minimum
over `w > 0` and `g : ℂ` equals `1 - Rₖ^S` at `w = (εₖ^{MMSE})⁻¹` and `g = gₖ^{MMSE}`. -/
noncomputable def sepAugWMSEScaled {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) (w : ℝ) (g : ℂ) : ℝ :=
  (w * sepMSE h f P Rx k g - Real.log w - 1) / Real.log 2 + 1

/-- Definitional formula for `sepAugWMSEScaled`. -/
theorem sepAugWMSEScaled_def {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) (w : ℝ) (g : ℂ) :
    sepAugWMSEScaled h f P Rx k w g =
      (w * sepMSE h f P Rx k g - Real.log w - 1) / Real.log 2 + 1 :=
  by rw [sepAugWMSEScaled]

/-- Lower bound `1 - sepRate ≤ sepAugWMSEScaled` over `0 < w` and `g : ℂ` when `Rx` is PSD. -/
theorem le_sepAugWMSEScaled {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K)
    {w : ℝ} (hw : 0 < w) (g : ℂ) :
    1 - sepRate h f P Rx k ≤ sepAugWMSEScaled h f P Rx k w g := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := Optimization.one_add_log_le_wmseNat hw (sepMinMSE_pos h f P hRx k)
  have h2 : Optimization.wmseNat w (sepMinMSE h f P Rx k) ≤
      Optimization.wmseNat w (sepMSE h f P Rx k g) := by
    rw [Optimization.wmseNat_def, Optimization.wmseNat_def]
    linarith [mul_le_mul_of_nonneg_left (sepMinMSE_le_sepMSE h f P hRx k g) hw.le]
  simp only [Optimization.wmseNat_def] at h1 h2
  have h4 := div_le_div_of_nonneg_right (show Real.log (sepMinMSE h f P Rx k) ≤
    w * sepMSE h f P Rx k g - Real.log w - 1 by linarith) hlog2.le
  rw [← Real.logb, ← neg_neg (Real.logb 2 (sepMinMSE h f P Rx k)),
    ← sepRate_eq_neg_logb_sepMinMSE h f P hRx k] at h4
  rw [sepAugWMSEScaled_def]; linarith

/-- Evaluating `sepAugWMSEScaled` at `((sepMinMSE)⁻¹, sepMMSEEqualizer)` attains `1 - sepRate`. -/
@[simp]
theorem sepAugWMSEScaled_opt {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    sepAugWMSEScaled h f P Rx k (sepMinMSE h f P Rx k)⁻¹ (sepMMSEEqualizer h f P Rx k) =
      1 - sepRate h f P Rx k := by
  have hm := sepMinMSE_pos h f P hRx k
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [sepAugWMSEScaled_def, sepMSE_mmseOptEqualizer h f P hRx k,
    inv_mul_cancel₀ hm.ne', Real.log_inv, sepRate_eq_neg_logb_sepMinMSE h f P hRx k, Real.logb]
  field_simp; ring

/-- For PSD `Rx`, `sepAugWMSEScaled` achieves its least value `1 - sepRate` over `(0, ∞) × ℂ`
at `((sepMinMSE)⁻¹, sepMMSEEqualizer)`. -/
theorem isLeast_sepAugWMSEScaled {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    IsLeast
      ((fun p : ℝ × ℂ ↦ sepAugWMSEScaled h f P Rx k p.1 p.2) '' (Set.Ioi 0 ×ˢ Set.univ))
      (1 - sepRate h f P Rx k) :=
  ⟨⟨((sepMinMSE h f P Rx k)⁻¹, sepMMSEEqualizer h f P Rx k),
    ⟨inv_pos.mpr (sepMinMSE_pos h f P hRx k), Set.mem_univ _⟩, sepAugWMSEScaled_opt h f P hRx k⟩,
    by rintro _ ⟨⟨w, g⟩, ⟨hw, _⟩, rfl⟩; exact le_sepAugWMSEScaled h f P hRx k hw g⟩

/-- Joint WMMSE variational objective for the separated deployment:
`ρ * ∑ k, μₖ ξₖ(P, Rₓ, wₖ, gₖ) - a₂ᴴ P Pᴴ a₂ - a₁ᴴ Rₓ a₁`. -/
noncomputable def sepWMMSEObj {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (w : Fin K → ℝ) (g : Fin K → ℂ) : ℝ :=
  ρ * (∑ k : Fin K, μ k * sepAugWMSE h f P Rx k (w k) (g k)) -
    sepCommProbingPower a₂ P - sepRadarProbingPower a₁ Rx

/-- Definitional formula for `sepWMMSEObj`. -/
theorem sepWMMSEObj_def {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (w : Fin K → ℝ) (g : Fin K → ℂ) :
    sepWMMSEObj ρ μ h f a₁ a₂ P Rx w g =
      ρ * (∑ k : Fin K, μ k * sepAugWMSE h f P Rx k (w k) (g k)) -
        sepCommProbingPower a₂ P - sepRadarProbingPower a₁ Rx :=
  by rw [sepWMMSEObj]

/-- Evaluating `sepWMMSEObj` at `(sepOptWeightLogb, sepMMSEEqualizer)` recovers `-sepObjective` up
to the constant `ρ * ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2)) * ∑ k, μₖ`. -/
theorem sepWMMSEObj_opt_eq {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) :
    sepWMMSEObj ρ μ h f a₁ a₂ P Rx (sepOptWeightLogb h f P Rx) (sepMMSEEqualizer h f P Rx) =
      ρ * ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2)) * (∑ k : Fin K, μ k) -
        sepObjective ρ μ h f a₁ a₂ P Rx := by
  rw [sepWMMSEObj_def, sepObjective_def, sepWSR_def, sepProbingPower_def]
  have hsum : ∑ k : Fin K, μ k *
        sepAugWMSE h f P Rx k (sepOptWeightLogb h f P Rx k) (sepMMSEEqualizer h f P Rx k) =
      ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2)) * (∑ k : Fin K, μ k) -
        ∑ k : Fin K, μ k * sepRate h f P Rx k := by
    simp_rw [sepAugWMSE_opt h f P hRx, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      mul_comm ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2))]
  rw [hsum]; ring

/-- Global lower bound relating `sepWMMSEObj` and `-sepObjective` for `0 ≤ ρ`, `0 ≤ μ`,
PSD `Rx`, and positive weights `w`. -/
theorem le_sepWMMSEObj {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k) (hRx : Rx.PosSemidef)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (g : Fin K → ℂ) :
    ρ * ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2)) * (∑ k : Fin K, μ k) -
        sepObjective ρ μ h f a₁ a₂ P Rx ≤
      sepWMMSEObj ρ μ h f a₁ a₂ P Rx w g := by
  rw [← sepWMMSEObj_opt_eq ρ μ h f a₁ a₂ P hRx, sepWMMSEObj_def, sepWMMSEObj_def]
  have hsum : ∑ k : Fin K, μ k *
        sepAugWMSE h f P Rx k (sepOptWeightLogb h f P Rx k) (sepMMSEEqualizer h f P Rx k) ≤
      ∑ k : Fin K, μ k * sepAugWMSE h f P Rx k (w k) (g k) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (by rw [sepAugWMSE_opt h f P hRx k]; exact le_sepAugWMSE h f P hRx k (hw k) (g k)) (hμ k)
  linarith [mul_le_mul_of_nonneg_left hsum hρ]

/-- Any feasible minimizer `(P, Rx, w, g)` of `sepWMMSEObj` yields a feasible maximizer `(P, Rx)`
of `sepObjective`. -/
theorem isMaxOn_sepObjective_of_isMinOn_sepWMMSEObj {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (Pr Pc : ℝ) (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k)
    {P : Matrix (Fin Ntc) (Fin K) ℂ} {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    {w : Fin K → ℝ} {g : Fin K → ℂ} (hfeas : IsSepFeasible Ntr Ntc K Pr Pc P Rx)
    (hw : ∀ k, 0 < w k)
    (hmin : IsMinOn (fun z : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ×
          (Fin K → ℝ) × (Fin K → ℂ) ↦
          sepWMMSEObj ρ μ h f a₁ a₂ z.1 z.2.1 z.2.2.1 z.2.2.2)
        {z | IsSepFeasible Ntr Ntc K Pr Pc z.1 z.2.1 ∧ ∀ k, 0 < z.2.2.1 k} (P, Rx, w, g)) :
    IsMaxOn (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
        sepObjective ρ μ h f a₁ a₂ x.1 x.2)
      {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} (P, Rx) := fun x hx_feas ↦ by
  change sepObjective ρ μ h f a₁ a₂ x.1 x.2 ≤ sepObjective ρ μ h f a₁ a₂ P Rx
  have hx_psd := (isSepFeasible_iff.mp hx_feas).2.2
  have hle := hmin (⟨hx_feas, fun k ↦ sepOptWeightLogb_pos h f x.1 hx_psd k⟩ :
    (x.1, x.2, sepOptWeightLogb h f x.1 x.2, sepMMSEEqualizer h f x.1 x.2) ∈
      {z | IsSepFeasible Ntr Ntc K Pr Pc z.1 z.2.1 ∧ ∀ k, 0 < z.2.2.1 k})
  change sepWMMSEObj ρ μ h f a₁ a₂ P Rx w g ≤ sepWMMSEObj ρ μ h f a₁ a₂ x.1 x.2
      (sepOptWeightLogb h f x.1 x.2) (sepMMSEEqualizer h f x.1 x.2) at hle
  rw [sepWMMSEObj_opt_eq ρ μ h f a₁ a₂ x.1 hx_psd] at hle
  linarith [le_sepWMMSEObj h f a₁ a₂ P hρ hμ (isSepFeasible_iff.mp hfeas).2.2 hw g]

/-- Equivalence between maximizing `sepObjective` over `IsSepFeasible` and minimizing
`sepWMMSEObj` over feasible `(P, Rx, w, g)` with positive weights `w`. -/
theorem isMaxOn_sepObjective_iff_isMinOn_sepWMMSEObj {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (Pr Pc : ℝ) (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k)
    {P : Matrix (Fin Ntc) (Fin K) ℂ} {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hfeas : IsSepFeasible Ntr Ntc K Pr Pc P Rx) :
    IsMaxOn (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
        sepObjective ρ μ h f a₁ a₂ x.1 x.2)
        {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} (P, Rx) ↔
      IsMinOn (fun z : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ×
          (Fin K → ℝ) × (Fin K → ℂ) ↦
          sepWMMSEObj ρ μ h f a₁ a₂ z.1 z.2.1 z.2.2.1 z.2.2.2)
        {z | IsSepFeasible Ntr Ntc K Pr Pc z.1 z.2.1 ∧ ∀ k, 0 < z.2.2.1 k}
        (P, Rx, sepOptWeightLogb h f P Rx, sepMMSEEqualizer h f P Rx) := by
  have hRx := (isSepFeasible_iff.mp hfeas).2.2
  refine ⟨fun hmax z ⟨hz_feas, hz_w⟩ ↦ ?_,
    isMaxOn_sepObjective_of_isMinOn_sepWMMSEObj h f a₁ a₂ Pr Pc hρ hμ hfeas
      (fun k ↦ sepOptWeightLogb_pos h f P hRx k)⟩
  change sepWMMSEObj ρ μ h f a₁ a₂ P Rx (sepOptWeightLogb h f P Rx) (sepMMSEEqualizer h f P Rx) ≤
    sepWMMSEObj ρ μ h f a₁ a₂ z.1 z.2.1 z.2.2.1 z.2.2.2
  rw [sepWMMSEObj_opt_eq ρ μ h f a₁ a₂ P hRx]
  have hobj : sepObjective ρ μ h f a₁ a₂ z.1 z.2.1 ≤ sepObjective ρ μ h f a₁ a₂ P Rx :=
    hmax (show (z.1, z.2.1) ∈ {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} from hz_feas)
  linarith [le_sepWMMSEObj h f a₁ a₂ z.1 hρ hμ (isSepFeasible_iff.mp hz_feas).2.2 hz_w z.2.2.2]

end RateWMMSE

/-! ### Probing-power complement matrix `Z(θm)` and SDP subproblem -/

section SDPRelaxation

/-- Probing-power complement matrix `Z = ‖a₂‖₂² I - a₂ a₂ᴴ` for steering vector `a₂`. -/
noncomputable def steeringComplementMat {Ntc : ℕ} (a₂ : Fin Ntc → ℂ) :
    Matrix (Fin Ntc) (Fin Ntc) ℂ :=
  ((∑ i, ‖a₂ i‖ ^ 2 : ℝ) : ℂ) • 1 - Matrix.vecMulVec a₂ (star a₂)

/-- Definitional formula for `steeringComplementMat`. -/
theorem steeringComplementMat_def {Ntc : ℕ} (a₂ : Fin Ntc → ℂ) :
    steeringComplementMat a₂ =
      ((∑ i, ‖a₂ i‖ ^ 2 : ℝ) : ℂ) • 1 - Matrix.vecMulVec a₂ (star a₂) :=
  by rw [steeringComplementMat]

/-- The probing-power complement matrix `steeringComplementMat a₂` is Hermitian. -/
theorem isHermitian_steeringComplementMat {Ntc : ℕ} (a₂ : Fin Ntc → ℂ) :
    (steeringComplementMat a₂).IsHermitian :=
  Matrix.isHermitian_normSq_smul_one_sub_vecMulVec a₂

/-- The probing-power complement matrix `steeringComplementMat a₂` is positive semidefinite. -/
theorem posSemidef_steeringComplementMat {Ntc : ℕ} (a₂ : Fin Ntc → ℂ) :
    (steeringComplementMat a₂).PosSemidef :=
  Matrix.posSemidef_normSq_smul_one_sub_vecMulVec a₂

/-- The steering vector `a₂` lies in the kernel of `steeringComplementMat a₂`. -/
@[simp]
theorem steeringComplementMat_mulVec_self {Ntc : ℕ} (a₂ : Fin Ntc → ℂ) :
    steeringComplementMat a₂ *ᵥ a₂ = 0 := by
  rw [steeringComplementMat_def, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec]
  have hdot : star a₂ ⬝ᵥ a₂ = ((∑ i, ‖a₂ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl
  rw [hdot, op_smul_eq_smul, sub_self]

/-- For `ulaSteeringComm Ntr Ntc δ θm`, `steeringComplementMat` equals `Ntc I - a₂ a₂ᴴ`. -/
theorem steeringComplementMat_ula_eq (Ntr Ntc : ℕ) (δ θm : ℝ) :
    steeringComplementMat (ulaSteeringComm Ntr Ntc δ θm) =
      ((Ntc : ℝ) : ℂ) • 1 -
        Matrix.vecMulVec (ulaSteeringComm Ntr Ntc δ θm) (star (ulaSteeringComm Ntr Ntc δ θm)) := by
  rw [steeringComplementMat_def, sum_normSq_ulaSteeringComm]

/-- Trace identity `Re tr(Z P Pᴴ) = ‖a₂‖₂² Re tr(P Pᴴ) - a₂ᴴ P Pᴴ a₂`. -/
theorem re_trace_steeringComplementMat_mul {Ntc K : ℕ} (a₂ : Fin Ntc → ℂ)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    ((steeringComplementMat a₂ * (P * Pᴴ)).trace).re =
      (∑ i, ‖a₂ i‖ ^ 2) * ((P * Pᴴ).trace).re - sepCommProbingPower a₂ P := by
  rw [steeringComplementMat_def, sub_mul, Matrix.trace_sub, Complex.sub_re,
    smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    re_trace_vecMulVec_mul_eq_hermQuadForm, sepCommProbingPower_def]

/-- Column-wise quadratic-form decomposition of `Re tr(Z P Pᴴ)`. -/
theorem re_trace_steeringComplementMat_mul_eq_sum_col {Ntc K : ℕ} (a₂ : Fin Ntc → ℂ)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    ((steeringComplementMat a₂ * (P * Pᴴ)).trace).re =
      ∑ k : Fin K, Matrix.hermQuadForm (steeringComplementMat a₂) (fun i ↦ P i k) := by
  rw [re_trace_steeringComplementMat_mul, re_trace_mul_conjTranspose_eq_sum_normSq,
    sepCommProbingPower_eq_sum_col]
  have hterm : ∀ k : Fin K,
      Matrix.hermQuadForm (steeringComplementMat a₂) (fun i ↦ P i k) =
        (∑ i, ‖a₂ i‖ ^ 2) * (∑ i, ‖P i k‖ ^ 2) - ‖star a₂ ⬝ᵥ (fun i ↦ P i k)‖ ^ 2 := fun k ↦ by
    rw [steeringComplementMat_def, ← mat_real_smul_eq_coe_smul, Matrix.hermQuadForm_sub,
      Matrix.hermQuadForm_smul, Matrix.hermQuadForm_one, Matrix.hermQuadForm_vecMulVec_self_star]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm]

/-- For every communication steering vector `a₂` and precoder `P`, `0 ≤ Re tr(Z P Pᴴ)`. -/
theorem re_trace_steeringComplementMat_mul_nonneg {Ntc K : ℕ} (a₂ : Fin Ntc → ℂ)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    0 ≤ ((steeringComplementMat a₂ * (P * Pᴴ)).trace).re := by
  rw [re_trace_steeringComplementMat_mul_eq_sum_col]
  exact Finset.sum_nonneg fun k _ ↦
    (posSemidef_steeringComplementMat a₂).hermQuadForm_nonneg (fun i ↦ P i k)

/-- Convex SDP subproblem objective
`ρ ∑ k, μₖ ξₖ(P, Rₓ, wₖ, gₖ) + Re tr(Z(θm) P Pᴴ) - a₁ᴴ Rₓ a₁`. -/
noncomputable def sepSDPObj {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (w : Fin K → ℝ) (g : Fin K → ℂ) : ℝ :=
  ρ * (∑ k : Fin K, μ k * sepAugWMSE h f P Rx k (w k) (g k)) +
    ((steeringComplementMat a₂ * (P * Pᴴ)).trace).re - sepRadarProbingPower a₁ Rx

/-- Definitional formula for `sepSDPObj`. -/
theorem sepSDPObj_def {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (w : Fin K → ℝ) (g : Fin K → ℂ) :
    sepSDPObj ρ μ h f a₁ a₂ P Rx w g =
      ρ * (∑ k : Fin K, μ k * sepAugWMSE h f P Rx k (w k) (g k)) +
        ((steeringComplementMat a₂ * (P * Pᴴ)).trace).re - sepRadarProbingPower a₁ Rx :=
  by rw [sepSDPObj]

/-- General relation `sepSDPObj = sepWMMSEObj + ‖a₂‖₂² * Re tr(P Pᴴ)`. -/
theorem sepSDPObj_eq_sepWMMSEObj_add {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (w : Fin K → ℝ) (g : Fin K → ℂ) :
    sepSDPObj ρ μ h f a₁ a₂ P Rx w g =
      sepWMMSEObj ρ μ h f a₁ a₂ P Rx w g + (∑ i, ‖a₂ i‖ ^ 2) * ((P * Pᴴ).trace).re := by
  rw [sepSDPObj_def, sepWMMSEObj_def, re_trace_steeringComplementMat_mul]; ring

/-- When `Re tr(P Pᴴ) = Pc`, `sepSDPObj` and `sepWMMSEObj` differ by `(∑ i, ‖a₂ i‖²) * Pc`. -/
theorem sepSDPObj_eq_on_trace_eq {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (w : Fin K → ℝ) (g : Fin K → ℂ) {Pc : ℝ}
    (htr : ((P * Pᴴ).trace).re = Pc) :
    sepSDPObj ρ μ h f a₁ a₂ P Rx w g =
      sepWMMSEObj ρ μ h f a₁ a₂ P Rx w g + (∑ i, ‖a₂ i‖ ^ 2) * Pc := by
  rw [sepSDPObj_eq_sepWMMSEObj_add, htr]

/-- The separated deployment feasible set is convex in
`Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ`. -/
theorem convex_sepFeasibleSet (Ntr Ntc K : ℕ) (Pr Pc : ℝ) :
    Convex ℝ
      {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ |
        IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} := by
  rintro ⟨P₁, Rx₁⟩ h₁ ⟨P₂, Rx₂⟩ h₂ a b ha hb hab
  rcases isSepFeasible_iff.mp h₁ with ⟨hdiag₁, htr₁, hpsd₁⟩
  rcases isSepFeasible_iff.mp h₂ with ⟨hdiag₂, htr₂, hpsd₂⟩
  dsimp only at hdiag₁ htr₁ hpsd₁ hdiag₂ htr₂ hpsd₂
  refine isSepFeasible_iff.mpr ⟨fun i ↦ ?_, ?_, ?_⟩
  · change (a • Rx₁ + b • Rx₂) i i = ((Pr / (Ntr : ℝ) : ℝ) : ℂ)
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hdiag₁ i, hdiag₂ i]
    calc (a : ℂ) * ((Pr / (Ntr : ℝ) : ℝ) : ℂ) + (b : ℂ) * ((Pr / (Ntr : ℝ) : ℝ) : ℂ)
        = (((a + b : ℝ) : ℂ)) * ((Pr / (Ntr : ℝ) : ℝ) : ℂ) := by push_cast; ring
      _ = ((Pr / (Ntr : ℝ) : ℝ) : ℂ) := by rw [hab, Complex.ofReal_one, one_mul]
  · change (((a • P₁ + b • P₂) * (a • P₁ + b • P₂)ᴴ).trace).re ≤ Pc
    rw [re_trace_mul_conjTranspose_eq_sum_normSq]
    have hterm : ∀ i k, ‖(a • P₁ + b • P₂) i k‖ ^ 2 ≤ a * ‖P₁ i k‖ ^ 2 + b * ‖P₂ i k‖ ^ 2 :=
      fun i k ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        have htri : ‖(a : ℂ) * P₁ i k + (b : ℂ) * P₂ i k‖ ≤ a * ‖P₁ i k‖ + b * ‖P₂ i k‖ :=
          (norm_add_le _ _).trans_eq (by simp [abs_of_nonneg ha, abs_of_nonneg hb])
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
          (by nlinarith [mul_nonneg ha hb, sq_nonneg (‖P₁ i k‖ - ‖P₂ i k‖)])
    calc ∑ i : Fin Ntc, ∑ k : Fin K, ‖(a • P₁ + b • P₂) i k‖ ^ 2
        ≤ ∑ i : Fin Ntc, ∑ k : Fin K, (a * ‖P₁ i k‖ ^ 2 + b * ‖P₂ i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hterm i k
      _ = a * ((P₁ * P₁ᴴ).trace).re + b * ((P₂ * P₂ᴴ).trace).re := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← re_trace_mul_conjTranspose_eq_sum_normSq]
      _ ≤ (a + b) * Pc := by
          nlinarith [mul_le_mul_of_nonneg_left htr₁ ha, mul_le_mul_of_nonneg_left htr₂ hb]
      _ = Pc := by rw [hab, one_mul]
  · change (a • Rx₁ + b • Rx₂).PosSemidef
    rw [mat_real_smul_eq_coe_smul a Rx₁, mat_real_smul_eq_coe_smul b Rx₂]
    exact (hpsd₁.smul (RCLike.ofReal_nonneg.mpr ha)).add
      (hpsd₂.smul (RCLike.ofReal_nonneg.mpr hb))

private theorem sepMSE_convex_comb_le {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P₁ P₂ : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx₁ Rx₂ : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) (g : ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sepMSE h f (a • P₁ + b • P₂) (a • Rx₁ + b • Rx₂) k g ≤
      a * sepMSE h f P₁ Rx₁ k g + b * sepMSE h f P₂ Rx₂ k g := by
  simp only [sepMSE_def, Optimization.mmseAffine_def, sepTotalRxPower_def, RCLike.re_to_complex,
    Matrix.hermQuadForm_add, Matrix.hermQuadForm_smul]
  have hsumT : ∑ j : Fin K, ‖star (h k) ⬝ᵥ (fun i ↦ (a • P₁ + b • P₂) i j)‖ ^ 2 ≤
      a * (∑ j : Fin K, ‖star (h k) ⬝ᵥ (fun i ↦ P₁ i j)‖ ^ 2) +
        b * (∑ j : Fin K, ‖star (h k) ⬝ᵥ (fun i ↦ P₂ i j)‖ ^ 2) := by
    have hcol : ∀ j : Fin K, ‖star (h k) ⬝ᵥ (fun i ↦ (a • P₁ + b • P₂) i j)‖ ^ 2 ≤
        a * ‖star (h k) ⬝ᵥ (fun i ↦ P₁ i j)‖ ^ 2 +
          b * ‖star (h k) ⬝ᵥ (fun i ↦ P₂ i j)‖ ^ 2 := fun j ↦ by
      rw [show (fun i ↦ (a • P₁ + b • P₂) i j) =
        a • (fun i ↦ P₁ i j) + b • (fun i ↦ P₂ i j) from funext fun i ↦ by simp]
      exact normSq_dotProduct_convex_comb_le (h k) _ _ ha hb hab
    calc _ ≤ ∑ j : Fin K, (a * ‖star (h k) ⬝ᵥ (fun i ↦ P₁ i j)‖ ^ 2 +
              b * ‖star (h k) ⬝ᵥ (fun i ↦ P₂ i j)‖ ^ 2) := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin : (g * (star (h k) ⬝ᵥ (fun i ↦ (a • P₁ + b • P₂) i k))).re =
      a * (g * (star (h k) ⬝ᵥ (fun i ↦ P₁ i k))).re +
        b * (g * (star (h k) ⬝ᵥ (fun i ↦ P₂ i k))).re := by
    rw [show (fun i ↦ (a • P₁ + b • P₂) i k) =
      (a : ℂ) • (fun i ↦ P₁ i k) + (b : ℂ) • (fun i ↦ P₂ i k) from funext fun i ↦ by
        simp [Complex.real_smul]]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show g * ((a : ℂ) * (star (h k) ⬝ᵥ fun i ↦ P₁ i k) +
          (b : ℂ) * (star (h k) ⬝ᵥ fun i ↦ P₂ i k)) =
        (a : ℂ) * (g * (star (h k) ⬝ᵥ fun i ↦ P₁ i k)) +
          (b : ℂ) * (g * (star (h k) ⬝ᵥ fun i ↦ P₂ i k)) by ring, Complex.add_re]
    simp [Complex.mul_re]
  have hmulT := mul_le_mul_of_nonneg_left hsumT (sq_nonneg ‖g‖)
  rw [mul_add, mul_left_comm (‖g‖ ^ 2) a, mul_left_comm (‖g‖ ^ 2) b] at hmulT
  have hg1 : a * ‖g‖ ^ 2 + b * ‖g‖ ^ 2 = ‖g‖ ^ 2 := by
    calc _ = (a + b) * ‖g‖ ^ 2 := by ring
      _ = ‖g‖ ^ 2 := by rw [hab, one_mul]
  have hrem : ‖g‖ ^ 2 * (a * Rx₁.hermQuadForm (f k) + b * Rx₂.hermQuadForm (f k)) -
      2 * (a * (g * star (h k) ⬝ᵥ fun i ↦ P₁ i k).re +
        b * (g * star (h k) ⬝ᵥ fun i ↦ P₂ i k).re) =
      a * (‖g‖ ^ 2 * Rx₁.hermQuadForm (f k) - 2 * (g * star (h k) ⬝ᵥ fun i ↦ P₁ i k).re) +
      b * (‖g‖ ^ 2 * Rx₂.hermQuadForm (f k) - 2 * (g * star (h k) ⬝ᵥ fun i ↦ P₂ i k).re) := by
    ring
  simp only [mul_add, mul_sub, mul_one]; linarith

/-- For fixed `w ≥ 0`, `g`, `ρ ≥ 0`, and `μ ≥ 0`, the SDP subproblem objective `sepSDPObj` is
convex on `{x | x.2.PosSemidef}`. -/
theorem convexOn_sepSDPObj {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) {w : Fin K → ℝ} (g : Fin K → ℂ)
    (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k) (hw : ∀ k, 0 ≤ w k) :
    ConvexOn ℝ
      {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ | x.2.PosSemidef}
      (fun x ↦ sepSDPObj ρ μ h f a₁ a₂ x.1 x.2 w g) := by
  refine ⟨fun ⟨_, Rx₁⟩ h₁ ⟨_, Rx₂⟩ h₂ a b ha hb _ ↦ ?_,
    fun ⟨P₁, Rx₁⟩ _ ⟨P₂, Rx₂⟩ _ a b ha hb hab ↦ ?_⟩
  · change (a • Rx₁ + b • Rx₂).PosSemidef
    rw [mat_real_smul_eq_coe_smul a Rx₁, mat_real_smul_eq_coe_smul b Rx₂]
    exact (h₁.smul (RCLike.ofReal_nonneg.mpr ha)).add (h₂.smul (RCLike.ofReal_nonneg.mpr hb))
  · change sepSDPObj ρ μ h f a₁ a₂ (a • P₁ + b • P₂) (a • Rx₁ + b • Rx₂) w g ≤
      a * sepSDPObj ρ μ h f a₁ a₂ P₁ Rx₁ w g + b * sepSDPObj ρ μ h f a₁ a₂ P₂ Rx₂ w g
    have hZ : ((steeringComplementMat a₂ *
          ((a • P₁ + b • P₂) * (a • P₁ + b • P₂)ᴴ)).trace).re ≤
        a * ((steeringComplementMat a₂ * (P₁ * P₁ᴴ)).trace).re +
          b * ((steeringComplementMat a₂ * (P₂ * P₂ᴴ)).trace).re := by
      simp_rw [re_trace_steeringComplementMat_mul_eq_sum_col, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show (fun i ↦ (a • P₁ + b • P₂) i k) =
        a • (fun i ↦ P₁ i k) + b • (fun i ↦ P₂ i k) from funext fun i ↦ by simp]
      exact hermQuadForm_convex_comb_le (posSemidef_steeringComplementMat a₂) _ _ ha hb hab
    have hpow : sepRadarProbingPower a₁ (a • Rx₁ + b • Rx₂) =
        a * sepRadarProbingPower a₁ Rx₁ + b * sepRadarProbingPower a₁ Rx₂ := by
      simp only [sepRadarProbingPower_def, Matrix.hermQuadForm_add, Matrix.hermQuadForm_smul]
    have haug : ∀ k : Fin K,
        sepAugWMSE h f (a • P₁ + b • P₂) (a • Rx₁ + b • Rx₂) k (w k) (g k) ≤
          a * sepAugWMSE h f P₁ Rx₁ k (w k) (g k) +
            b * sepAugWMSE h f P₂ Rx₂ k (w k) (g k) := fun k ↦ by
      simp only [sepAugWMSE_def, Optimization.wmseLogb_def]
      have hmk := mul_le_mul_of_nonneg_left
        (sepMSE_convex_comb_le h f P₁ P₂ Rx₁ Rx₂ k (g k) ha hb hab) (hw k)
      rw [mul_add, mul_left_comm (w k) a, mul_left_comm (w k) b] at hmk
      have hlog : a * Real.logb 2 (w k) + b * Real.logb 2 (w k) = Real.logb 2 (w k) := by
        calc _ = (a + b) * Real.logb 2 (w k) := by ring
          _ = Real.logb 2 (w k) := by rw [hab, one_mul]
      linarith
    have hsum : ∑ k : Fin K, μ k *
          sepAugWMSE h f (a • P₁ + b • P₂) (a • Rx₁ + b • Rx₂) k (w k) (g k) ≤
        a * (∑ k : Fin K, μ k * sepAugWMSE h f P₁ Rx₁ k (w k) (g k)) +
          b * (∑ k : Fin K, μ k * sepAugWMSE h f P₂ Rx₂ k (w k) (g k)) :=
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (haug k) (hμ k)).trans_eq (by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun k _ ↦ by ring)
    have hwsr := mul_le_mul_of_nonneg_left hsum hρ
    rw [mul_add, mul_left_comm ρ a, mul_left_comm ρ b] at hwsr
    simp only [sepSDPObj_def]; linarith

private theorem continuous_sepSDPObj {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (w : Fin K → ℝ) (g : Fin K → ℂ) :
    Continuous (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
      sepSDPObj ρ μ h f a₁ a₂ x.1 x.2 w g) := by
  have haug : ∀ k : Fin K, Continuous
      (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
        sepAugWMSE h f x.1 x.2 k (w k) (g k)) := fun k ↦ by
    simp_rw [sepAugWMSE_def, Optimization.wmseLogb_def, sepMSE_def, Optimization.mmseAffine_def,
      sepTotalRxPower_def]
    have hT := ((continuous_finsetSum (Finset.univ : Finset (Fin K)) fun j _ ↦
      (continuous_colNormSq (n := Fin K) (h k) j).comp continuous_fst).add
      ((continuous_hermQuadForm (f k)).comp continuous_snd)).add (continuous_const (y := (1 : ℝ)))
    have hre : Continuous
        (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
          RCLike.re (g k * (star (h k) ⬝ᵥ fun i ↦ x.1 i k))) :=
      Complex.continuous_re.comp (continuous_const.mul (continuous_const.dotProduct
        (continuous_pi fun i ↦ (continuous_apply k).comp
          ((continuous_apply i).comp continuous_fst))))
    exact (continuous_const.mul
      (((continuous_const.mul hT).sub (continuous_const.mul hre)).add continuous_const)).sub
      continuous_const
  have hZ : Continuous
      (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
        ((steeringComplementMat a₂ * (x.1 * x.1ᴴ)).trace).re) :=
    Complex.continuous_re.comp ((continuous_const.matrix_mul
      (continuous_fst.matrix_mul continuous_fst.matrix_conjTranspose)).matrix_trace)
  simp_rw [sepSDPObj_def, sepRadarProbingPower_def]
  exact ((continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul (haug k))).add hZ).sub ((continuous_hermQuadForm a₁).comp continuous_snd)

/-- For fixed `(w, g)` and `0 ≤ Pr`, `0 ≤ Pc`, `sepSDPObj` attains a global minimum on the
separated feasible set. -/
theorem exists_isMinOn_sepSDPObj {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (w : Fin K → ℝ) (g : Fin K → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc) :
    ∃ x ∈ {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ |
        IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2},
      IsMinOn (fun x ↦ sepSDPObj ρ μ h f a₁ a₂ x.1 x.2 w g)
        {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} x :=
  (isCompact_sepFeasible Ntr Ntc K Pr Pc).exists_isMinOn
    ⟨(0, ((Pr / (Ntr : ℝ) : ℝ) : ℂ) • 1), isSepFeasible_zero_smul_one hPr hPc⟩
    (continuous_sepSDPObj ρ μ h f a₁ a₂ w g).continuousOn

end SDPRelaxation

/-! ### Alternating WMMSE-SDP algorithm and monotonicity -/

section Algorithm1

/-- Single alternating WMMSE-SDP iteration step: given `(P, Rx)`, update `(w*, g*)` via
`(sepOptWeightLogb, sepMMSEEqualizer)` and select a global minimizer of `sepSDPObj` on the
separated feasible set. -/
noncomputable def wmmseSdpStep {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc)
    (x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ) :
    Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ :=
  Classical.choose (exists_isMinOn_sepSDPObj ρ μ h f a₁ a₂
    (sepOptWeightLogb h f x.1 x.2) (sepMMSEEqualizer h f x.1 x.2) hPr hPc)

/-- The output of `wmmseSdpStep` is always feasible for the separated problem. -/
theorem isSepFeasible_wmmseSdpStep {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc)
    (x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ) :
    IsSepFeasible Ntr Ntc K Pr Pc (wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x).1
      (wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x).2 :=
  (Classical.choose_spec (exists_isMinOn_sepSDPObj ρ μ h f a₁ a₂
    (sepOptWeightLogb h f x.1 x.2) (sepMMSEEqualizer h f x.1 x.2) hPr hPc)).1

/-- The output of `wmmseSdpStep` minimizes the anchored SDP objective on the feasible set. -/
theorem isMinOn_wmmseSdpStep {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc)
    (x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ) :
    IsMinOn (fun y ↦ sepSDPObj ρ μ h f a₁ a₂ y.1 y.2
        (sepOptWeightLogb h f x.1 x.2) (sepMMSEEqualizer h f x.1 x.2))
      {y | IsSepFeasible Ntr Ntc K Pr Pc y.1 y.2} (wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x) :=
  (Classical.choose_spec (exists_isMinOn_sepSDPObj ρ μ h f a₁ a₂
    (sepOptWeightLogb h f x.1 x.2) (sepMMSEEqualizer h f x.1 x.2) hPr hPc)).2

/-- Sequence of iterates produced by the alternating WMMSE-SDP algorithm from `x₀`. -/
noncomputable def wmmseSdpIter {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc)
    (x₀ : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ) (t : ℕ) :
    Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ :=
  Nat.rec x₀ (fun _ prev ↦ wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc prev) t

/-- Base step of `wmmseSdpIter`. -/
@[simp]
theorem wmmseSdpIter_zero {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc)
    (x₀ : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ) :
    wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ 0 = x₀ := by rw [wmmseSdpIter]; rfl

/-- Recursive step of `wmmseSdpIter`. -/
@[simp]
theorem wmmseSdpIter_succ {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc)
    (x₀ : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ) (t : ℕ) :
    wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ (t + 1) =
      wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc (wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ t) := by
  rw [wmmseSdpIter, wmmseSdpIter]

/-- Every iterate of `wmmseSdpIter` from a feasible starting point `x₀` remains feasible. -/
theorem isSepFeasible_wmmseSdpIter {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc)
    {x₀ : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hx₀ : IsSepFeasible Ntr Ntc K Pr Pc x₀.1 x₀.2) (t : ℕ) :
    IsSepFeasible Ntr Ntc K Pr Pc (wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ t).1
      (wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ t).2 := by
  cases t with
  | zero => rw [wmmseSdpIter_zero]; exact hx₀
  | succ t => rw [wmmseSdpIter_succ]; exact isSepFeasible_wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc _

/-- Penalized separated objective `sepObjective - ‖a₂‖₂² Re tr(P Pᴴ)`. -/
noncomputable def sepPenalizedObjective {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) : ℝ :=
  sepObjective ρ μ h f a₁ a₂ P Rx - (∑ i : Fin Ntc, ‖a₂ i‖ ^ 2) * ((P * Pᴴ).trace).re

/-- Definitional formula for `sepPenalizedObjective`. -/
theorem sepPenalizedObjective_def {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) :
    sepPenalizedObjective ρ μ h f a₁ a₂ P Rx =
      sepObjective ρ μ h f a₁ a₂ P Rx - (∑ i : Fin Ntc, ‖a₂ i‖ ^ 2) * ((P * Pᴴ).trace).re :=
  by rw [sepPenalizedObjective]

private theorem sepSDPObj_opt_eq_const_sub_penalized {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) :
    sepSDPObj ρ μ h f a₁ a₂ P Rx (sepOptWeightLogb h f P Rx) (sepMMSEEqualizer h f P Rx) =
      ρ * ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2)) * (∑ k : Fin K, μ k) -
        sepPenalizedObjective ρ μ h f a₁ a₂ P Rx := by
  rw [sepSDPObj_eq_sepWMMSEObj_add, sepWMMSEObj_opt_eq ρ μ h f a₁ a₂ P hRx,
    sepPenalizedObjective_def]
  ring

private theorem const_sub_penalized_le_sepSDPObj {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k) (hRx : Rx.PosSemidef)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (g : Fin K → ℂ) :
    ρ * ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2)) * (∑ k : Fin K, μ k) -
        sepPenalizedObjective ρ μ h f a₁ a₂ P Rx ≤
      sepSDPObj ρ μ h f a₁ a₂ P Rx w g := by
  rw [sepSDPObj_eq_sepWMMSEObj_add, sepPenalizedObjective_def]
  linarith [le_sepWMMSEObj h f a₁ a₂ P hρ hμ hRx hw g]

/-- Majorization–minimization surrogate witness: up to a constant shift, the anchored SDP
subproblem objective majorizes `-sepPenalizedObjective` on the separated feasible set. -/
theorem isMajorizerOn_sepSDPObj {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (Pr Pc : ℝ) (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k) :
    Optimization.IsMajorizerOn
      (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
        ρ * ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2)) * (∑ k : Fin K, μ k) -
          sepPenalizedObjective ρ μ h f a₁ a₂ x.1 x.2)
      (fun y x ↦ sepSDPObj ρ μ h f a₁ a₂ y.1 y.2
        (sepOptWeightLogb h f x.1 x.2) (sepMMSEEqualizer h f x.1 x.2))
      {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} := by
  rw [Optimization.isMajorizerOn_iff]; intro x hx
  have hx_psd := (isSepFeasible_iff.mp hx).2.2
  exact ⟨sepSDPObj_opt_eq_const_sub_penalized ρ μ h f a₁ a₂ x.1 hx_psd, fun y hy ↦
    const_sub_penalized_le_sepSDPObj h f a₁ a₂ y.1 hρ hμ (isSepFeasible_iff.mp hy).2.2
      (fun k ↦ sepOptWeightLogb_pos h f x.1 hx_psd k) (sepMMSEEqualizer h f x.1 x.2)⟩

/-- Single-step monotonicity of `sepPenalizedObjective` under `wmmseSdpStep`. -/
theorem sepPenalizedObjective_wmmseSdpStep_le {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc) (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k)
    {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hx : IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2) :
    sepPenalizedObjective ρ μ h f a₁ a₂ x.1 x.2 ≤
      sepPenalizedObjective ρ μ h f a₁ a₂
        (wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x).1
        (wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x).2 := by
  have hmaj := isMajorizerOn_sepSDPObj h f a₁ a₂ Pr Pc hρ hμ
  linarith [hmaj.le_of_isMinOn hx (isSepFeasible_wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x)
    (isMinOn_wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x)]

/-- Global monotonicity of `sepPenalizedObjective` along the entire `wmmseSdpIter` trajectory. -/
theorem monotone_sepPenalizedObjective_wmmseSdpIter {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc) (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k)
    {x₀ : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hx₀ : IsSepFeasible Ntr Ntc K Pr Pc x₀.1 x₀.2) :
    Monotone (fun t ↦ sepPenalizedObjective ρ μ h f a₁ a₂
      (wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ t).1
      (wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ t).2) := by
  have hmaj := isMajorizerOn_sepSDPObj h f a₁ a₂ Pr Pc hρ hμ
  have hant := hmaj.antitone_of_isMinOn (isSepFeasible_wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc hx₀)
    (fun t ↦ by rw [wmmseSdpIter_succ]; exact isMinOn_wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc _)
  intro t₁ t₂ ht; linarith [hant ht]

/-- Successive-step monotonicity `sepPenalizedObjective(t) ≤ sepPenalizedObjective(t + 1)` along
`wmmseSdpIter`. -/
theorem sepPenalizedObjective_wmmseSdpIter_le_succ {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc) (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k)
    {x₀ : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hx₀ : IsSepFeasible Ntr Ntc K Pr Pc x₀.1 x₀.2) (t : ℕ) :
    sepPenalizedObjective ρ μ h f a₁ a₂ (wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ t).1
        (wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ t).2 ≤
      sepPenalizedObjective ρ μ h f a₁ a₂ (wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ (t + 1)).1
        (wmmseSdpIter ρ μ h f a₁ a₂ hPr hPc x₀ (t + 1)).2 :=
  monotone_sepPenalizedObjective_wmmseSdpIter h f a₁ a₂ hPr hPc hρ hμ hx₀ (Nat.le_succ t)

/-- Whenever communication transmit power does not decrease across `wmmseSdpStep` (e.g. when both
iterates saturate `Pc`), `sepObjective` itself is nondecreasing. -/
theorem sepObjective_wmmseSdpStep_le_of_trace_le {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc) (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k)
    {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hx : IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2)
    (htr : ((x.1 * x.1ᴴ).trace).re ≤
      (((wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x).1 *
        (wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x).1ᴴ).trace).re) :
    sepObjective ρ μ h f a₁ a₂ x.1 x.2 ≤
      sepObjective ρ μ h f a₁ a₂
        (wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x).1
        (wmmseSdpStep ρ μ h f a₁ a₂ hPr hPc x).2 := by
  have hpen := sepPenalizedObjective_wmmseSdpStep_le h f a₁ a₂ hPr hPc hρ hμ hx
  rw [sepPenalizedObjective_def, sepPenalizedObjective_def] at hpen
  have ha₂ : 0 ≤ ∑ i : Fin Ntc, ‖a₂ i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left htr ha₂]

end Algorithm1

/-! ### Source discrepancy counterexamples -/

section Errata

/-- Counterexample demonstrating that `(sepMinMSE)⁻¹` is strictly suboptimal for the literal
base-2 augmented WMSE `sepAugWMSE`: at `Ntr = 1, Ntc = 1, K = 1, Pr = 1, Pc = 1`, with `h = 1`,
`f = 1`, `P = 0`, and `Rx = 1`, the true optimal weight `(Real.log 2)⁻¹` achieves a strictly smaller
value than `(sepMinMSE)⁻¹`. -/
theorem erratum_sepAugWMSE_inv_not_min :
    let h : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let f : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    IsSepFeasible 1 1 1 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 ∧
      sepAugWMSE h f (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 0 (Real.log 2)⁻¹ 0 <
        sepAugWMSE h f (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 0
          (sepMinMSE h f (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 0)⁻¹ 0 := by
  intro h f
  have hfeas : IsSepFeasible 1 1 1 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
    simpa using isSepFeasible_zero_smul_one (Ntr := 1) (Ntc := 1) (K := 1) (Pr := 1) (Pc := 1)
      zero_le_one zero_le_one
  have hT : sepTotalRxPower h f (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 0 = 2 := by
    simp [sepTotalRxPower_def, f, Matrix.hermQuadForm_one]; norm_num
  have hm : sepMinMSE h f (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 0 = 1 := by
    simp [sepMinMSE_def, Optimization.mmseMin_def, hT]
  have he : sepMSE h f (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 0 0 = 1 := by
    simp [sepMSE_def, Optimization.mmseAffine_def, hT]
  refine ⟨hfeas, ?_⟩
  rw [sepAugWMSE_def, sepAugWMSE_def, he, hm, inv_one]
  exact Optimization.wmseLogb_two_inv_not_min

/-- Counterexample demonstrating that `diag(Rx) = Pr / (Ntr / 2)` is incompatible with
`diag(Rx) = Pr / Ntr` at `Ntr = 2`, `Pr = 1`. -/
theorem erratum_sepWMMSE_div_two_infeasible :
    ¬ ∃ Rx : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i : Fin 2, Rx i i = ((1 / (2 : ℝ) : ℝ) : ℂ)) ∧
        (∀ i : Fin 2, Rx i i = ((1 / ((2 : ℝ) / 2) : ℝ) : ℂ)) := by
  rintro ⟨Rx, h1, h2⟩
  have heq : ((1 / (2 : ℝ) : ℝ) : ℂ) = ((1 / ((2 : ℝ) / 2) : ℝ) : ℂ) := (h1 0).symm.trans (h2 0)
  norm_num [Complex.ext_iff] at heq

private theorem erratum_p2_eval (a₁ : Fin 1 → ℂ) (a₂ : Fin 2 → ℂ)
    (ha₁ : Matrix.hermQuadForm (1 : Matrix (Fin 1) (Fin 1) ℂ) a₁ = 1)
    (ha₂ : a₂ = fun _ ↦ 1) :
    let h : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, -1]
    let f : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let P₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of (fun i _ ↦ if i = 0 then (1 : ℂ) else 0)
    ((P₂ * P₂ᴴ).trace).re = 1 ∧
      sepPenalizedObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₂ 1 =
        (1 / 4 : ℝ) * Real.logb 2 (3 / 2) ∧
      sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₂ 1 =
        (1 / 4 : ℝ) * Real.logb 2 (3 / 2) + 2 := by
  intro h f P₂
  have htr : ((P₂ * P₂ᴴ).trace).re = 1 := by
    rw [re_trace_mul_conjTranspose_eq_sum_normSq]; simp [P₂, Fin.sum_univ_two]
  have hsig : ‖star (h 0) ⬝ᵥ (fun i ↦ P₂ i 0)‖ ^ 2 = 1 := by simp [P₂, h, dotProduct]
  have hrate : sepRate h f P₂ 1 0 = Real.logb 2 (3 / 2) := by
    have hint : sepInterfNoise h f P₂ 1 0 = 2 := by
      simp [sepInterfNoise_def, f, Matrix.hermQuadForm_one]; norm_num
    rw [sepRate_def, sepSINR_def, hint, hsig]; norm_num
  have hpow : sepCommProbingPower a₂ P₂ = 1 := by
    rw [sepCommProbingPower_eq_sum_col]; simp [P₂, ha₂, dotProduct]
  have ha2_norm : ∑ i : Fin 2, ‖a₂ i‖ ^ 2 = 2 := by simp [ha₂]
  have hobj : sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₂ 1 =
      (1 / 4 : ℝ) * Real.logb 2 (3 / 2) + 2 := by
    rw [sepObjective_def, sepWSR_def, sepProbingPower_def, sepRadarProbingPower_def, ha₁, hpow]
    simp [hrate]; ring
  refine ⟨htr, ?_, hobj⟩
  rw [sepPenalizedObjective_def, hobj, ha2_norm, htr]; ring

private theorem erratum_penalized_le_one (a₁ : Fin 1 → ℂ) (a₂ : Fin 2 → ℂ)
    (ha₁ : Matrix.hermQuadForm (1 : Matrix (Fin 1) (Fin 1) ℂ) a₁ = 1) (ha₂ : a₂ = fun _ ↦ 1)
    {P : Matrix (Fin 2) (Fin 1) ℂ} {Rx : Matrix (Fin 1) (Fin 1) ℂ}
    (hfeas : IsSepFeasible 1 2 1 1 10 P Rx) :
    sepPenalizedObjective (1 / 4) (fun _ ↦ 1) (fun _ ↦ ![1, -1]) (fun _ _ ↦ 1) a₁ a₂ P Rx ≤
      1 := by
  rcases isSepFeasible_iff.mp hfeas with ⟨hdiag, _, _⟩
  have hRx_eq : Rx = 1 := by ext i j; fin_cases i; fin_cases j; simpa using hdiag 0
  subst hRx_eq
  set h : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, -1]
  set f : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
  set Rx₀ : Matrix (Fin 1) (Fin 1) ℂ := 1
  change sepPenalizedObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P Rx₀ ≤ 1
  set z : ℝ := ‖star (h 0) ⬝ᵥ (fun i ↦ P i 0)‖ ^ 2
  have hZ_eq : ((steeringComplementMat a₂ * (P * Pᴴ)).trace).re = z := by
    rw [re_trace_steeringComplementMat_mul, re_trace_mul_conjTranspose_eq_sum_normSq,
      sepCommProbingPower_eq_sum_col]
    have hpar : ‖P 0 0 + P 1 0‖ ^ 2 + ‖P 0 0 - P 1 0‖ ^ 2 = 2 * (‖P 0 0‖ ^ 2 + ‖P 1 0‖ ^ 2) := by
      simp only [← RCLike.normSq_eq_def', RCLike.normSq_apply, RCLike.re_to_complex,
        RCLike.im_to_complex, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    have ha2_norm : ∑ i : Fin 2, ‖a₂ i‖ ^ 2 = 2 := by simp [ha₂]
    have htrP : ∑ i : Fin 2, ∑ k : Fin 1, ‖P i k‖ ^ 2 = ‖P 0 0‖ ^ 2 + ‖P 1 0‖ ^ 2 := by
      simp [Fin.sum_univ_two]
    have hcomm : ∑ k : Fin 1, ‖star a₂ ⬝ᵥ (fun i ↦ P i k)‖ ^ 2 = ‖P 0 0 + P 1 0‖ ^ 2 := by
      simp [ha₂, dotProduct, Fin.sum_univ_two]
    have hsig : z = ‖P 0 0 - P 1 0‖ ^ 2 := by
      simp [z, h, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    rw [ha2_norm, htrP, hcomm, hsig]; linarith
  have hrate_eq : sepRate h f P Rx₀ 0 = Real.logb 2 (1 + z / 2) := by
    have hint : sepInterfNoise h f P Rx₀ 0 = 2 := by
      simp [sepInterfNoise_def, f, Rx₀, Matrix.hermQuadForm_one]; norm_num
    rw [sepRate_def, sepSINR_def, hint]
  have hpen_eq : sepPenalizedObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P Rx₀ =
      (1 / 4 : ℝ) * Real.logb 2 (1 + z / 2) + 1 - z := by
    rw [sepPenalizedObjective_def, sepObjective_def, sepWSR_def, sepProbingPower_def,
      sepRadarProbingPower_def, show Rx₀ = 1 from rfl, ha₁]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    rw [hrate_eq]; linarith [hZ_eq, re_trace_steeringComplementMat_mul a₂ P]
  rw [hpen_eq]
  have hz_nn : 0 ≤ z := sq_nonneg _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log (1 + z / 2) ≤ z / 2 := by
    simpa [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + z / 2)
  have hdiv : Real.log (1 + z / 2) / Real.log 2 ≤ (z / 2) / Real.log 2 :=
    div_le_div_of_nonneg_right hlog_le hlog2_pos.le
  have hz2 : (z / 2) / Real.log 2 ≤ z := (div_le_iff₀ hlog2_pos).mpr
    (by nlinarith [lt_trans (by norm_num : (1 / 2 : ℝ) < 0.6931471803) Real.log_two_gt_d9])
  rw [Real.logb]; linarith

/-- Counterexample demonstrating that under `tr(P Pᴴ) ≤ Pc`, `sepSDPObj` is not equivalent to
maximizing `sepObjective`: with valid ULA steering vectors at `Ntr = 1, Ntc = 2, K = 1, δ = 1/2,
θm = 0, Pr = 1, Pc = 10, ρ = 1/4, μ = 1`, `h = ![1, -1]`, `f = 1`, the point
`(0, 1, sepOptWeightLogb, sepMMSEEqualizer)` is feasible and globally minimizes `sepSDPObj` over
all feasible `(P, Rx, w, g)`, whereas `P₁ = √5 • col(a₂)` satisfies `sepObjective = 21 > 1`, and
`P₂ = [1, 0]ᵀ` achieves both strictly larger `sepSDPObj` and strictly larger `sepObjective`. -/
theorem erratum_sepWMMSE_ineq_not_equiv :
    let a₁ := ulaSteeringRadar 1 (1 / 2) 0
    let a₂ := ulaSteeringComm 1 2 (1 / 2) 0
    let h : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, -1]
    let f : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let P₀ : Matrix (Fin 2) (Fin 1) ℂ := 0
    let Rx₀ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let P₁ : Matrix (Fin 2) (Fin 1) ℂ := (Real.sqrt 5 : ℂ) • Matrix.of (fun i _ ↦ a₂ i)
    let P₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of (fun i _ ↦ if i = 0 then (1 : ℂ) else 0)
    let w₀ := sepOptWeightLogb h f P₀ Rx₀; let g₀ := sepMMSEEqualizer h f P₀ Rx₀
    let w₁ := sepOptWeightLogb h f P₁ Rx₀; let g₁ := sepMMSEEqualizer h f P₁ Rx₀
    let w₂ := sepOptWeightLogb h f P₂ Rx₀; let g₂ := sepMMSEEqualizer h f P₂ Rx₀
    IsSepFeasible 1 2 1 1 10 P₀ Rx₀ ∧ (∀ k, 0 < w₀ k) ∧
    IsSepFeasible 1 2 1 1 10 P₁ Rx₀ ∧ (∀ k, 0 < w₁ k) ∧
    IsSepFeasible 1 2 1 1 10 P₂ Rx₀ ∧ (∀ k, 0 < w₂ k) ∧
    (∀ P Rx w g, IsSepFeasible 1 2 1 1 10 P Rx → (∀ k, 0 < w k) →
      sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ w₀ g₀ ≤
        sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P Rx w g) ∧
    sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ w₀ g₀ =
      sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₁ Rx₀ w₁ g₁ ∧
    sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ = 1 ∧
    sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₁ Rx₀ = 21 ∧
    sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ <
      sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₁ Rx₀ ∧
    sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ w₀ g₀ <
      sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₂ Rx₀ w₂ g₂ ∧
    sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ <
      sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₂ Rx₀ := by
  intro a₁ a₂ h f P₀ Rx₀ P₁ P₂ w₀ g₀ w₁ g₁ w₂ g₂
  have ha₁ : Matrix.hermQuadForm (1 : Matrix (Fin 1) (Fin 1) ℂ) a₁ = 1 := by
    rw [Matrix.hermQuadForm_one]; dsimp only [a₁]
    exact (sum_normSq_ulaSteeringRadar 1 (1 / 2) 0).trans Nat.cast_one
  have ha₂ : a₂ = fun _ ↦ 1 := by ext i; simp [a₂, ulaSteeringComm_apply]
  have hP0 : P₀ = 0 := rfl; have hRx0 : Rx₀ = 1 := rfl
  have hfeas₀ : IsSepFeasible 1 2 1 1 10 P₀ Rx₀ := by
    simpa [hP0, hRx0] using isSepFeasible_zero_smul_one (Ntr := 1) (Ntc := 2) (K := 1)
      (Pr := 1) (Pc := 10) zero_le_one (by norm_num)
  have h0_split := isSepFeasible_iff.mp hfeas₀
  have hw₀ : ∀ k, 0 < w₀ k := fun k ↦ sepOptWeightLogb_pos h f P₀ h0_split.2.2 k
  have hP₁_tr : ((P₁ * P₁ᴴ).trace).re = 10 := by
    rw [re_trace_mul_conjTranspose_eq_sum_normSq]
    simp only [P₁, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ha₂, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hfeas₁ : IsSepFeasible 1 2 1 1 10 P₁ Rx₀ :=
    isSepFeasible_iff.mpr ⟨h0_split.1, hP₁_tr.le, h0_split.2.2⟩
  have hw₁ : ∀ k, 0 < w₁ k := fun k ↦
    sepOptWeightLogb_pos h f P₁ (isSepFeasible_iff.mp hfeas₁).2.2 k
  obtain ⟨hP₂_tr, hpen₂, hobj₂⟩ := erratum_p2_eval a₁ a₂ ha₁ ha₂
  have hfeas₂ : IsSepFeasible 1 2 1 1 10 P₂ Rx₀ :=
    isSepFeasible_iff.mpr ⟨h0_split.1, by linarith, h0_split.2.2⟩
  have hw₂ : ∀ k, 0 < w₂ k := fun k ↦
    sepOptWeightLogb_pos h f P₂ (isSepFeasible_iff.mp hfeas₂).2.2 k
  have hobj₀ : sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ = 1 := by
    rw [hP0, hRx0, sepObjective_def, sepWSR_def, sepProbingPower_def, sepRadarProbingPower_def,
      ha₁]
    simp [sepRate_def, sepSINR_def, sepCommProbingPower_def]
  have hpen₀ : sepPenalizedObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ = 1 := by
    rw [sepPenalizedObjective_def, hobj₀, hP0]; simp
  have heq0 :=
    sepSDPObj_opt_eq_const_sub_penalized (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ h0_split.2.2
  have hmin₀ : ∀ P Rx w g, IsSepFeasible 1 2 1 1 10 P Rx → (∀ k, 0 < w k) →
      sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ w₀ g₀ ≤
        sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P Rx w g := fun P Rx w g hfeas hw ↦ by
    have hlow := const_sub_penalized_le_sepSDPObj h f a₁ a₂ P
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (fun _ ↦ zero_le_one) (isSepFeasible_iff.mp hfeas).2.2 hw g
    have hpen_le := erratum_penalized_le_one a₁ a₂ ha₁ ha₂ hfeas
    change sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀
        (sepOptWeightLogb h f P₀ Rx₀) (sepMMSEEqualizer h f P₀ Rx₀) ≤ _
    rw [heq0, hpen₀]; linarith
  have hobj₁ : sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₁ Rx₀ = 21 := by
    have hsig₁ : star (h 0) ⬝ᵥ (fun i ↦ P₁ i 0) = 0 := by
      simp [P₁, h, ha₂, dotProduct, Fin.sum_univ_two]
    have hr1 : sepRate h f P₁ 1 0 = 0 := by rw [sepRate_def, sepSINR_def, hsig₁]; simp
    have hpow₁ : sepCommProbingPower a₂ P₁ = 20 := by
      rw [sepCommProbingPower_eq_sum_col]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hdot : star a₂ ⬝ᵥ (fun i ↦ P₁ i 0) = ((2 * Real.sqrt 5 : ℝ) : ℂ) := by
        simp only [P₁, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ha₂, dotProduct,
          Fin.sum_univ_two, Pi.star_apply, star_one, one_mul]; push_cast; ring
      rw [hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    rw [hRx0, sepObjective_def, sepWSR_def, sepProbingPower_def, sepRadarProbingPower_def, ha₁,
      hpow₁]
    simp [hr1]; norm_num
  have hsdp₁ : sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ w₀ g₀ =
      sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₁ Rx₀ w₁ g₁ := by
    have heq1 := sepSDPObj_opt_eq_const_sub_penalized (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₁
      (isSepFeasible_iff.mp hfeas₁).2.2
    have hpen₁ : sepPenalizedObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₁ Rx₀ = 1 := by
      have ha2_norm : ∑ i : Fin 2, ‖a₂ i‖ ^ 2 = 2 := by simp [ha₂]
      rw [sepPenalizedObjective_def, hobj₁, ha2_norm, hP₁_tr]; norm_num
    change sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ _ _ =
      sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₁ Rx₀ _ _
    rw [heq0, heq1, hpen₀, hpen₁]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_3_2_pos : 0 < Real.logb 2 (3 / 2) := by
    rw [Real.logb]; exact div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hlog_3_2_lt : Real.logb 2 (3 / 2) < 1 := by
    rw [Real.logb, div_lt_one hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hsdp₂ : sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ w₀ g₀ <
      sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₂ Rx₀ w₂ g₂ := by
    have heq2 := sepSDPObj_opt_eq_const_sub_penalized (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₂
      (isSepFeasible_iff.mp hfeas₂).2.2
    change sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₀ Rx₀ _ _ <
      sepSDPObj (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₂ Rx₀ _ _
    rw [heq0, heq2, hpen₀, hRx0, hpen₂]; linarith
  have hobj₂' : sepObjective (1 / 4) (fun _ ↦ 1) h f a₁ a₂ P₂ Rx₀ =
      (1 / 4 : ℝ) * Real.logb 2 (3 / 2) + 2 := by rw [hRx0]; exact hobj₂
  exact ⟨hfeas₀, hw₀, hfeas₁, hw₁, hfeas₂, hw₂, hmin₀, hsdp₁, hobj₀, hobj₁, by linarith,
    hsdp₂, by linarith⟩

end Errata

end Papers.arxiv_2101_11957
