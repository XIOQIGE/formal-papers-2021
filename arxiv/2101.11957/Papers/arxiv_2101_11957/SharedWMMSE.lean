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
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Quadratic
public import Papers.arxiv_2101_11957.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# WMMSE-MM Algorithm and Closed-Form Majorization for Shared RadCom

This module formalizes the WMMSE reformulation, column-major precoder vectorization, spectral
majorization, closed-form Cauchy–Schwarz update, and two-loop WMMSE–MM algorithm for the shared
joint radar-communication (RadCom) deployment under standard Lean axioms, following Section IV.B
of Chengcheng Xu, Bruno Clerckx, and Jianyun Zhang, *Multi-Antenna Joint Radar and Communications:
Precoder Optimization and Weighted Sum-Rate vs Probing Power Tradeoff* (`arXiv:2101.11957v1`).

## Main declarations

* **Shared WMMSE reformulation**: `sharedTotalRxPower`, `one_le_sharedTotalRxPower`, `sharedMSE`,
  `sharedMMSEEqualizer`, `sharedMinMSE`, `isLeast_range_sharedMSE`,
  `sharedSINR_eq_inv_sharedMinMSE_sub_one`, `sharedRate_eq_neg_logb_sharedMinMSE`,
  `sharedAugWMSE`, `sharedOptWeightLogb`, `isLeast_sharedAugWMSE`, `sharedAugWMSEScaled`,
  `isLeast_sharedAugWMSEScaled`, `sharedWMMSEObj`, `sharedObjective_eq_wmmse` (all in
  `Papers.arxiv_2101_11957`).
* **Vectorization, selection matrices, and quadratic form**: `vecPrecoder`, `matPrecoder`,
  `selectionMat`, `selectionMat_mulVec_vecPrecoder`, `sharedVecFeasibleSet`,
  `vecPrecoder_mem_sharedVecFeasibleSet_iff`, `sum_normSq_eq_of_mem_sharedVecFeasibleSet`,
  `sharedQuadMat`, `isHermitian_sharedQuadMat`, `sharedLinVec`, `sharedQuadObj`,
  `sharedQuadObj_eq_wmmseObj`.
* **Discrepancy counterexamples**: `erratum_sharedQuadObj_missing_rho`,
  `erratum_sharedLinVec_missing_conj`.
* **Majorization and closed-form MM solution**: `lemma1_hermitian_quad_maj`, `sharedMaxEig`,
  `sharedMajorant`, `isMajorizerOn_sharedMajorant`, `mmLinearVec`,
  `sharedMajorant_eq_sub_two_re_dotProduct`, `antennaSliceVec`, `realFormVec`,
  `re_dotProduct_eq_sum_realFormVec`, `mem_sharedVecFeasibleSet_iff_realFormVec`,
  `normSq_realFormVec_eq`, `cauchy_schwarz_mm_bound`, `mmClosedFormUpdate`,
  `mmClosedFormUpdate_mem_sharedVecFeasibleSet`, `isMaxOn_mmClosedFormUpdate`,
  `isMinOn_sharedMajorant_mmClosedFormUpdate`, `sharedQuadObj_mmClosedFormUpdate_le`.
* **Algorithm 2 and outer-loop monotonicity**: `wmmseMmInnerStep`, `wmmseMmInnerIter`,
  `wmmseMmOuterStep`, `wmmseMmOuterIter`, `isSharedFeasible_wmmseMmOuterIter`,
  `sharedObjective_wmmseMmOuterIter_le`, `monotone_sharedObjective_wmmseMmOuterIter`.

## Source correspondence

Anchored to `access.tex` (`arXiv:2101.11957v1`), Section IV.B:

* Eqs. (19)–(21): `sharedTotalRxPower`, `sharedMSE`,
  `sharedMMSEEqualizer`, `sharedMinMSE`, `sharedAugWMSE`, `sharedOptWeightLogb`,
  `sharedAugWMSEScaled`, `isLeast_range_sharedMSE`, `sharedSINR_eq_inv_sharedMinMSE_sub_one`,
  `sharedRate_eq_neg_logb_sharedMinMSE`, `isLeast_sharedAugWMSE`, `isLeast_sharedAugWMSEScaled`,
  `sharedWMMSEObj`, `sharedObjective_eq_wmmse`.
* Eqs. (22)–(25): `vecPrecoder`, `matPrecoder`, `selectionMat`,
  `sharedVecFeasibleSet`, `sharedQuadMat`, `sharedLinVec`, `sharedQuadObj`,
  `sharedQuadObj_eq_wmmseObj`.
* Lemma 1 and Eqs. (26)–(30): `lemma1_hermitian_quad_maj`, `sharedMaxEig`, `sharedMajorant`,
  `isMajorizerOn_sharedMajorant`, `mmLinearVec`, `sharedMajorant_eq_sub_two_re_dotProduct`.
* Eqs. (31)–(37) and Algorithm 2: `antennaSliceVec`,
  `realFormVec`, `re_dotProduct_eq_sum_realFormVec`, `mem_sharedVecFeasibleSet_iff_realFormVec`,
  `normSq_realFormVec_eq`, `cauchy_schwarz_mm_bound`, `mmClosedFormUpdate`,
  `mmClosedFormUpdate_mem_sharedVecFeasibleSet`, `isMaxOn_mmClosedFormUpdate`,
  `isMinOn_sharedMajorant_mmClosedFormUpdate`, `sharedQuadObj_mmClosedFormUpdate_le`,
  `wmmseMmInnerStep`, `wmmseMmInnerIter`, `wmmseMmOuterStep`, `wmmseMmOuterIter`,
  `isSharedFeasible_wmmseMmOuterIter`, `sharedObjective_wmmseMmOuterIter_le`,
  `monotone_sharedObjective_wmmseMmOuterIter`.

## Formalization notes

All items below are anchored to `access.tex` (`arXiv:2101.11957v1`):

1. **Base-2 augmented WMSE weight (eq. (21), referencing eqs. (14)–(15))**:
   When the augmented WMSE is defined with a base-2 logarithm as
   $\zeta_k = \check{w}_k \varepsilon_k - \log_2(\check{w}_k)$ (`sharedAugWMSE`), the first-order
   optimality condition gives $\check{w}_k^* = (\varepsilon_k^{\mathrm{MMSE}} \ln 2)^{-1}$
   (`sharedOptWeightLogb`) with minimum value $(\ln 2)^{-1} + \log_2(\ln 2) - R_k^J$
   (`isLeast_sharedAugWMSE`), rather than $\check{w}_k^* = (\varepsilon_k^{\mathrm{MMSE}})^{-1}$
   and $1 - R_k^J$ (compare `PaperLib.Optimization.wmseLogb_two_inv_not_min`). Keeping the
   unshifted weight $(\varepsilon_k^{\mathrm{MMSE}})^{-1}$ corresponds to scaling the
   natural-logarithm WMMSE by $(\ln 2)^{-1}$ (`sharedAugWMSEScaled`).
2. **Missing regularization parameter $\rho$ in vectorized objective (`access.tex`, eq. (23))**:
   Eq. (23) writes the linear term of $f(\mathbf{p}_{\mathrm{v}})$ as
   $-2\mathfrak{R}\{\sum_k \mu_k \check{w}_k \check{g}_k \check{\mathbf{h}}_k^H
   \mathbf{D}_{\mathrm{p},k} \mathbf{p}_{\mathrm{v}}\}$,
   omitting the factor $\rho$ from eq. (19) as well as the $\mathbf{p}_{\mathrm{v}}$-independent
   term $-\rho \sum_k \mu_k \log_2(\check{w}_k)$. Theorem `erratum_sharedQuadObj_missing_rho` gives
   a feasible 1-antenna 1-user counterexample with $\rho = 2$ and $w_0 = 1$ (where
   $\log_2 w_0 = 0$), showing that the expression without $\rho$ disagrees with eq. (19).
3. **Missing $\rho$ and missing complex conjugation in $\mathbf{q}$ (`access.tex`, Section IV.B,
   following eq. (27))**: The definition following eq. (27) writes
   $\mathbf{q} = \sum_k \mu_k \check{w}_k \check{g}_k
   \mathbf{D}_{\mathrm{p},k}^H \check{\mathbf{h}}_k$,
   omitting both $\rho$ and conjugation on $\check{g}_k$; the corrected vector matching eq. (19) is
   $\mathbf{q}_{\mathrm{rep}} = \sum_k \rho \mu_k \check{w}_k \overline{\check{g}_k}
   \mathbf{D}_{\mathrm{p},k}^H \check{\mathbf{h}}_k$
   (`sharedLinVec`). Theorem `erratum_sharedLinVec_missing_conj` gives a feasible 1-antenna
   1-user counterexample with $\check{g}_0 = i$ and $\mathbf{p}_{\mathrm{v}} = [i]$ where omitting
   conjugation flips the sign of the real part ($1 \neq -1$).
-/

public section

namespace Papers.arxiv_2101_11957

open Matrix PaperLib
open scoped ComplexConjugate ComplexOrder MatrixOrder

/-! ### Shared WMMSE reformulation -/

section SharedWMMSE

/-- Total received signal-plus-interference-plus-noise power
`\check{T}_k = \sum_{j} |\check{h}_k^H \check{p}_j|^2 + 1` at user `k`. -/
noncomputable def sharedTotalRxPower {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : ℝ :=
  (∑ j : Fin K, ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i j)‖ ^ 2) + 1

/-- Definitional formula for `sharedTotalRxPower`. -/
theorem sharedTotalRxPower_def {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedTotalRxPower hcheck Pcheck k =
      (∑ j : Fin K, ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i j)‖ ^ 2) + 1 := by rw [sharedTotalRxPower]

/-- `sharedTotalRxPower` at user `k` is always at least `1`. -/
theorem one_le_sharedTotalRxPower {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    1 ≤ sharedTotalRxPower hcheck Pcheck k := by
  rw [sharedTotalRxPower_def]
  have hnn : 0 ≤ ∑ j : Fin K, ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- `sharedTotalRxPower` at user `k` is strictly positive. -/
theorem sharedTotalRxPower_pos {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    0 < sharedTotalRxPower hcheck Pcheck k :=
  lt_of_lt_of_le zero_lt_one (one_le_sharedTotalRxPower hcheck Pcheck k)

/-- Splitting `sharedTotalRxPower` into signal power and `sharedInterfNoise`. -/
theorem sharedTotalRxPower_eq_normSq_add_sharedInterfNoise {Nt K : ℕ}
    (hcheck : Fin K → Fin Nt → ℂ) (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedTotalRxPower hcheck Pcheck k =
      ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i k)‖ ^ 2 + sharedInterfNoise hcheck Pcheck k := by
  rw [sharedTotalRxPower_def, sharedInterfNoise_def, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i j)‖ ^ 2) (Finset.mem_univ k), add_assoc]

/-- Mean square error `\varepsilon_k` at user `k` under linear equalizer `g`. -/
noncomputable def sharedMSE {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) (g : ℂ) : ℝ :=
  Optimization.mmseAffine (sharedTotalRxPower hcheck Pcheck k)
    (star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i k)) g

/-- Definitional formula for `sharedMSE`. -/
theorem sharedMSE_def {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) (g : ℂ) :
    sharedMSE hcheck Pcheck k g = ‖g‖ ^ 2 * sharedTotalRxPower hcheck Pcheck k -
      2 * RCLike.re (g * (star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i k))) + 1 := by
  rw [sharedMSE, Optimization.mmseAffine_def]

/-- MMSE-optimal scalar equalizer `\check{g}_k^* = \check{p}_k^H \check{h}_k (\check{T}_k)^{-1}`
at user `k`. -/
noncomputable def sharedMMSEEqualizer {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : ℂ :=
  Optimization.mmseOptEqualizer (sharedTotalRxPower hcheck Pcheck k)
    (star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i k))

/-- Definitional formula for `sharedMMSEEqualizer`. -/
theorem sharedMMSEEqualizer_def {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedMMSEEqualizer hcheck Pcheck k =
      star (star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i k)) /
        (sharedTotalRxPower hcheck Pcheck k : ℂ) := by
  rw [sharedMMSEEqualizer, Optimization.mmseOptEqualizer_def]; rfl

/-- Minimum MSE `\varepsilon_k^{\mathrm{MMSE}}` at user `k`. -/
noncomputable def sharedMinMSE {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : ℝ :=
  Optimization.mmseMin (sharedTotalRxPower hcheck Pcheck k)
    (star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i k))

/-- Definitional formula for `sharedMinMSE`. -/
theorem sharedMinMSE_def {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedMinMSE hcheck Pcheck k =
      (sharedTotalRxPower hcheck Pcheck k - ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i k)‖ ^ 2) /
        sharedTotalRxPower hcheck Pcheck k := by rw [sharedMinMSE, Optimization.mmseMin_def]

/-- Expression of `sharedMinMSE` as `sharedInterfNoise / sharedTotalRxPower`. -/
theorem sharedMinMSE_eq_interfNoise_div {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedMinMSE hcheck Pcheck k =
      sharedInterfNoise hcheck Pcheck k / sharedTotalRxPower hcheck Pcheck k := by
  rw [sharedMinMSE_def, sharedTotalRxPower_eq_normSq_add_sharedInterfNoise, add_sub_cancel_left]

/-- `sharedMinMSE` is strictly positive. -/
theorem sharedMinMSE_pos {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : 0 < sharedMinMSE hcheck Pcheck k := by
  rw [sharedMinMSE_eq_interfNoise_div]
  exact div_pos (sharedInterfNoise_pos hcheck Pcheck k) (sharedTotalRxPower_pos hcheck Pcheck k)

/-- `sharedMinMSE` is at most `1`. -/
theorem sharedMinMSE_le_one {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : sharedMinMSE hcheck Pcheck k ≤ 1 :=
  Optimization.mmseMin_le_one (sharedTotalRxPower_pos hcheck Pcheck k) _

/-- Evaluating `sharedMSE` at `sharedMMSEEqualizer` attains `sharedMinMSE`. -/
@[simp]
theorem sharedMSE_sharedMMSEEqualizer {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedMSE hcheck Pcheck k (sharedMMSEEqualizer hcheck Pcheck k) =
      sharedMinMSE hcheck Pcheck k :=
  Optimization.mmseAffine_mmseOptEqualizer (sharedTotalRxPower_pos hcheck Pcheck k).ne' _

/-- `sharedMinMSE` is the least element of the range of `g ↦ sharedMSE hcheck Pcheck k g`. -/
theorem isLeast_range_sharedMSE {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    IsLeast (Set.range (sharedMSE hcheck Pcheck k)) (sharedMinMSE hcheck Pcheck k) :=
  Optimization.isLeast_range_mmseAffine (sharedTotalRxPower_pos hcheck Pcheck k) _

/-- Exact relation between shared SINR and minimum MSE: `\gamma_k^J = (\varepsilon_k)^{-1} - 1`.
-/
theorem sharedSINR_eq_inv_sharedMinMSE_sub_one {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedSINR hcheck Pcheck k = (sharedMinMSE hcheck Pcheck k)⁻¹ - 1 := by
  rw [sharedSINR_def, sharedMinMSE, sharedTotalRxPower_eq_normSq_add_sharedInterfNoise]
  exact Optimization.sinr_eq_inv_mmseMin_sub_one _ (sharedInterfNoise_pos hcheck Pcheck k)

/-- Exact relation between achievable rate and minimum MSE:
`R_k^J = -\mathrm{log}_2(\varepsilon_k^{\mathrm{MMSE}})`. -/
theorem sharedRate_eq_neg_logb_sharedMinMSE {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedRate hcheck Pcheck k = -Real.logb 2 (sharedMinMSE hcheck Pcheck k) := by
  rw [sharedRate_def, sharedSINR_def, sharedMinMSE,
    sharedTotalRxPower_eq_normSq_add_sharedInterfNoise]
  exact Optimization.logb_one_add_sinr_eq_neg_logb_mmseMin one_lt_two _
    (sharedInterfNoise_pos hcheck Pcheck k)

/-- Base-2 augmented weighted MSE objective `w * sharedMSE - \mathrm{log}_2 w`. -/
noncomputable def sharedAugWMSE {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) (w : ℝ) (g : ℂ) : ℝ :=
  Optimization.wmseLogb 2 w (sharedMSE hcheck Pcheck k g)

/-- Definitional formula for `sharedAugWMSE`. -/
theorem sharedAugWMSE_def {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) (w : ℝ) (g : ℂ) :
    sharedAugWMSE hcheck Pcheck k w g = w * sharedMSE hcheck Pcheck k g - Real.logb 2 w := by
  rw [sharedAugWMSE, Optimization.wmseLogb_def]

/-- Exact base-2 optimal weight `(\varepsilon_k^{\mathrm{MMSE}} \ln 2)^{-1}` minimizing
`sharedAugWMSE` over `w > 0`. -/
noncomputable def sharedOptWeightLogb {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : ℝ :=
  (sharedMinMSE hcheck Pcheck k * Real.log 2)⁻¹

/-- Definitional formula for `sharedOptWeightLogb`. -/
theorem sharedOptWeightLogb_def {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedOptWeightLogb hcheck Pcheck k = (sharedMinMSE hcheck Pcheck k * Real.log 2)⁻¹ := by
  rw [sharedOptWeightLogb]

/-- `sharedOptWeightLogb` is strictly positive. -/
theorem sharedOptWeightLogb_pos {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : 0 < sharedOptWeightLogb hcheck Pcheck k := by
  rw [sharedOptWeightLogb_def]
  exact inv_pos.mpr (mul_pos (sharedMinMSE_pos hcheck Pcheck k) (Real.log_pos one_lt_two))

/-- Value of `sharedAugWMSE` at `(sharedOptWeightLogb, sharedMMSEEqualizer)`. -/
theorem sharedAugWMSE_opt {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedAugWMSE hcheck Pcheck k (sharedOptWeightLogb hcheck Pcheck k)
        (sharedMMSEEqualizer hcheck Pcheck k) =
      (Real.log 2)⁻¹ + Real.logb 2 (Real.log 2) - sharedRate hcheck Pcheck k := by
  rw [sharedAugWMSE, sharedMSE_sharedMMSEEqualizer, sharedOptWeightLogb_def]
  have hmin := (Optimization.wmseLogb_eq_min_iff one_lt_two
    (sharedOptWeightLogb_pos hcheck Pcheck k) (sharedMinMSE_pos hcheck Pcheck k)).mpr rfl
  rw [sharedOptWeightLogb_def] at hmin; rw [hmin, sharedRate_eq_neg_logb_sharedMinMSE]; ring

/-- Global lower bound on `sharedAugWMSE` for every `w > 0` and `g : ℂ`. -/
theorem sharedAugWMSE_ge {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) {w : ℝ} (hw : 0 < w) (g : ℂ) :
    (Real.log 2)⁻¹ + Real.logb 2 (Real.log 2) - sharedRate hcheck Pcheck k ≤
      sharedAugWMSE hcheck Pcheck k w g := by
  have hmse : sharedMinMSE hcheck Pcheck k ≤ sharedMSE hcheck Pcheck k g :=
    (isLeast_range_sharedMSE hcheck Pcheck k).2 ⟨g, rfl⟩
  have hlog := Optimization.inv_log_add_logb_le_wmseLogb one_lt_two hw
    (sharedMinMSE_pos hcheck Pcheck k)
  rw [sharedRate_eq_neg_logb_sharedMinMSE, sub_neg_eq_add]
  refine hlog.trans ?_
  rw [sharedAugWMSE_def, Optimization.wmseLogb_def]
  linarith [mul_le_mul_of_nonneg_left hmse hw.le]

/-- Exact minimum characterization for `sharedAugWMSE` over `(w, g) ∈ (0, ∞) × ℂ`. -/
theorem isLeast_sharedAugWMSE {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    IsLeast
      ((fun p : ℝ × ℂ ↦ sharedAugWMSE hcheck Pcheck k p.1 p.2) '' (Set.Ioi 0 ×ˢ Set.univ))
      ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2) - sharedRate hcheck Pcheck k) := by
  refine ⟨⟨(sharedOptWeightLogb hcheck Pcheck k, sharedMMSEEqualizer hcheck Pcheck k),
    ⟨sharedOptWeightLogb_pos hcheck Pcheck k, Set.mem_univ _⟩,
    sharedAugWMSE_opt hcheck Pcheck k⟩, ?_⟩
  rintro y ⟨⟨w, g⟩, ⟨hw, _⟩, rfl⟩; exact sharedAugWMSE_ge hcheck Pcheck k hw g

/-- Natural-logarithm scaled augmented WMSE `(ln 2)⁻¹ * (w * sharedMSE - ln w)`, matching the
unshifted weight `(sharedMinMSE)⁻¹` and the `- sharedRate` rate term. -/
noncomputable def sharedAugWMSEScaled {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) (w : ℝ) (g : ℂ) : ℝ :=
  (Real.log 2)⁻¹ * Optimization.wmseNat w (sharedMSE hcheck Pcheck k g)

/-- Definitional formula for `sharedAugWMSEScaled`. -/
theorem sharedAugWMSEScaled_def {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) (w : ℝ) (g : ℂ) :
    sharedAugWMSEScaled hcheck Pcheck k w g =
      (Real.log 2)⁻¹ * (w * sharedMSE hcheck Pcheck k g - Real.log w) := by
  rw [sharedAugWMSEScaled, Optimization.wmseNat_def]

/-- Exact minimum characterization for `sharedAugWMSEScaled` over `(w, g) ∈ (0, ∞) × ℂ`,
attained at `w = (sharedMinMSE)⁻¹` and `g = sharedMMSEEqualizer`. -/
theorem isLeast_sharedAugWMSEScaled {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    IsLeast
      ((fun p : ℝ × ℂ ↦ sharedAugWMSEScaled hcheck Pcheck k p.1 p.2) '' (Set.Ioi 0 ×ˢ Set.univ))
      ((Real.log 2)⁻¹ - sharedRate hcheck Pcheck k) := by
  have hLb : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm : 0 < sharedMinMSE hcheck Pcheck k := sharedMinMSE_pos hcheck Pcheck k
  have hw0 : 0 < (sharedMinMSE hcheck Pcheck k)⁻¹ := inv_pos.mpr hm
  have hval : (Real.log 2)⁻¹ - sharedRate hcheck Pcheck k =
      (Real.log 2)⁻¹ * (1 + Real.log (sharedMinMSE hcheck Pcheck k)) := by
    rw [sharedRate_eq_neg_logb_sharedMinMSE, Real.logb, sub_neg_eq_add]; field_simp
  refine ⟨⟨((sharedMinMSE hcheck Pcheck k)⁻¹, sharedMMSEEqualizer hcheck Pcheck k),
    ⟨hw0, Set.mem_univ _⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [sharedAugWMSEScaled_def, ← Optimization.wmseNat_def, sharedMSE_sharedMMSEEqualizer,
      (Optimization.wmseNat_eq_one_add_log_iff hw0 hm).mpr rfl, hval]
  · rintro y ⟨⟨w, g⟩, ⟨hw, _⟩, rfl⟩
    dsimp only
    have hmse : sharedMinMSE hcheck Pcheck k ≤ sharedMSE hcheck Pcheck k g :=
      (isLeast_range_sharedMSE hcheck Pcheck k).2 ⟨g, rfl⟩
    have hnat := Optimization.one_add_log_le_wmseNat hw hm
    have hwmse : Optimization.wmseNat w (sharedMinMSE hcheck Pcheck k) ≤
        Optimization.wmseNat w (sharedMSE hcheck Pcheck k g) := by
      rw [Optimization.wmseNat_def, Optimization.wmseNat_def]
      linarith [mul_le_mul_of_nonneg_left hmse hw.le]
    rw [hval, sharedAugWMSEScaled_def, ← Optimization.wmseNat_def]
    exact mul_le_mul_of_nonneg_left (hnat.trans hwmse) (inv_nonneg.mpr hLb.le)

/-- Joint WMMSE objective `\rho \sum_k \mu_k sharedAugWMSE - sharedProbingPower`. -/
noncomputable def sharedWMMSEObj {Nt K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (w : Fin K → ℝ) (g : Fin K → ℂ) : ℝ :=
  ρ * (∑ k : Fin K, μ k * sharedAugWMSE hcheck Pcheck k (w k) (g k)) -
    sharedProbingPower a Pcheck

/-- Definitional formula for `sharedWMMSEObj`. -/
theorem sharedWMMSEObj_def {Nt K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (w : Fin K → ℝ) (g : Fin K → ℂ) :
    sharedWMMSEObj ρ μ hcheck a Pcheck w g =
      ρ * (∑ k : Fin K, μ k * sharedAugWMSE hcheck Pcheck k (w k) (g k)) -
        sharedProbingPower a Pcheck := by rw [sharedWMMSEObj]

/-- Constant offset relating `sharedWMMSEObj` at optimal `(w, g)` to `sharedObjective`. -/
theorem sharedWMMSEObj_opt {Nt K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) :
    sharedWMMSEObj ρ μ hcheck a Pcheck (sharedOptWeightLogb hcheck Pcheck)
        (sharedMMSEEqualizer hcheck Pcheck) =
      ρ * (∑ k : Fin K, μ k * ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2))) -
        sharedObjective ρ μ hcheck a Pcheck := by
  rw [sharedWMMSEObj_def, sharedObjective_def, sharedWSR_def]
  simp_rw [sharedAugWMSE_opt, mul_sub, Finset.sum_sub_distrib, mul_sub]; ring

/-- Global lower bound on `sharedWMMSEObj` over positive weights `w` and equalizers `g`. -/
theorem sharedWMMSEObj_ge {Nt K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (g : Fin K → ℂ) :
    ρ * (∑ k : Fin K, μ k * ((Real.log 2)⁻¹ + Real.logb 2 (Real.log 2))) -
        sharedObjective ρ μ hcheck a Pcheck ≤
      sharedWMMSEObj ρ μ hcheck a Pcheck w g := by
  rw [← sharedWMMSEObj_opt ρ μ hcheck a Pcheck, sharedWMMSEObj_def, sharedWMMSEObj_def]
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ hρ) _
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ k)
  rw [sharedAugWMSE_opt]
  exact sharedAugWMSE_ge hcheck Pcheck k (hw k) (g k)

/-- Equivalence between maximizing `sharedObjective` over `IsSharedFeasible` and minimizing
the repaired WMMSE objective `sharedWMMSEObj` over `IsSharedFeasible × {w | ∀ k, 0 < w k} × ℂ^K`.
-/
theorem sharedObjective_eq_wmmse {Nt K : ℕ} {ρ Pt : ℝ} {μ : Fin K → ℝ}
    {hcheck : Fin K → Fin Nt → ℂ} {a : Fin Nt → ℂ} (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k)
    (Popt : Matrix (Fin Nt) (Fin K) ℂ) :
    IsMaxOn (sharedObjective ρ μ hcheck a) {P | IsSharedFeasible Nt K Pt P} Popt ↔
      IsMinOn
        (fun x : Matrix (Fin Nt) (Fin K) ℂ × (Fin K → ℝ) × (Fin K → ℂ) ↦
          sharedWMMSEObj ρ μ hcheck a x.1 x.2.1 x.2.2)
        {x | IsSharedFeasible Nt K Pt x.1 ∧ ∀ k, 0 < x.2.1 k}
        (Popt, sharedOptWeightLogb hcheck Popt, sharedMMSEEqualizer hcheck Popt) := by
  constructor
  · intro hmax x hx
    change sharedWMMSEObj ρ μ hcheck a Popt (sharedOptWeightLogb hcheck Popt)
        (sharedMMSEEqualizer hcheck Popt) ≤
      sharedWMMSEObj ρ μ hcheck a x.1 x.2.1 x.2.2
    rw [sharedWMMSEObj_opt]
    have hobj : sharedObjective ρ μ hcheck a x.1 ≤ sharedObjective ρ μ hcheck a Popt := hmax hx.1
    have hlb := sharedWMMSEObj_ge hρ hμ hcheck a x.1 hx.2 x.2.2
    linarith
  · intro hmin P hP
    have hmem : (P, sharedOptWeightLogb hcheck P, sharedMMSEEqualizer hcheck P) ∈
        {x : Matrix (Fin Nt) (Fin K) ℂ × (Fin K → ℝ) × (Fin K → ℂ) |
          IsSharedFeasible Nt K Pt x.1 ∧ ∀ k, 0 < x.2.1 k} :=
      ⟨hP, fun k ↦ sharedOptWeightLogb_pos hcheck P k⟩
    have hle := hmin hmem
    change sharedWMMSEObj ρ μ hcheck a Popt (sharedOptWeightLogb hcheck Popt)
          (sharedMMSEEqualizer hcheck Popt) ≤
        sharedWMMSEObj ρ μ hcheck a P (sharedOptWeightLogb hcheck P)
          (sharedMMSEEqualizer hcheck P) at hle
    rw [sharedWMMSEObj_opt, sharedWMMSEObj_opt] at hle
    change sharedObjective ρ μ hcheck a P ≤ sharedObjective ρ μ hcheck a Popt
    linarith

/-- Any feasible minimizer `(Popt, wopt, gopt)` of `sharedWMMSEObj` yields a maximizer `Popt`
of `sharedObjective` on `IsSharedFeasible`. -/
theorem isMaxOn_sharedObjective_of_isMinOn_sharedWMMSEObj {Nt K : ℕ} {ρ Pt : ℝ} {μ : Fin K → ℝ}
    {hcheck : Fin K → Fin Nt → ℂ} {a : Fin Nt → ℂ} (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k)
    {Popt : Matrix (Fin Nt) (Fin K) ℂ} {wopt : Fin K → ℝ} {gopt : Fin K → ℂ}
    (hwopt : ∀ k, 0 < wopt k)
    (hmin : IsMinOn
      (fun x : Matrix (Fin Nt) (Fin K) ℂ × (Fin K → ℝ) × (Fin K → ℂ) ↦
        sharedWMMSEObj ρ μ hcheck a x.1 x.2.1 x.2.2)
      {x | IsSharedFeasible Nt K Pt x.1 ∧ ∀ k, 0 < x.2.1 k}
      (Popt, wopt, gopt)) :
    IsMaxOn (sharedObjective ρ μ hcheck a) {P | IsSharedFeasible Nt K Pt P} Popt := by
  intro P hP
  have hmem : (P, sharedOptWeightLogb hcheck P, sharedMMSEEqualizer hcheck P) ∈
      {x : Matrix (Fin Nt) (Fin K) ℂ × (Fin K → ℝ) × (Fin K → ℂ) |
        IsSharedFeasible Nt K Pt x.1 ∧ ∀ k, 0 < x.2.1 k} :=
    ⟨hP, fun k ↦ sharedOptWeightLogb_pos hcheck P k⟩
  have hle := hmin hmem
  change sharedWMMSEObj ρ μ hcheck a Popt wopt gopt ≤
      sharedWMMSEObj ρ μ hcheck a P (sharedOptWeightLogb hcheck P)
        (sharedMMSEEqualizer hcheck P) at hle
  rw [sharedWMMSEObj_opt] at hle
  have hlb := sharedWMMSEObj_ge hρ hμ hcheck a Popt hwopt gopt
  change sharedObjective ρ μ hcheck a P ≤ sharedObjective ρ μ hcheck a Popt
  linarith

end SharedWMMSE

/-! ### Vectorization, selection matrices, and quadratic form -/

section Vectorization

/-- Column-major vectorization linear equivalence `vec(\check{P})` mapping `Matrix (Fin Nt)
(Fin K) ℂ` to `Fin (K * Nt) → ℂ` via `finProdFinEquiv`. -/
@[expose]
def vecPrecoder {Nt K : ℕ} : Matrix (Fin Nt) (Fin K) ℂ ≃ₗ[ℂ] (Fin (K * Nt) → ℂ) where
  toFun P idx := P (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1
  invFun pv := Matrix.of fun i k ↦ pv (finProdFinEquiv (k, i))
  left_inv P := by ext i k; simp
  right_inv pv := by ext idx; exact congrArg pv (finProdFinEquiv.apply_symm_apply idx)
  map_add' P₁ P₂ := by ext idx; simp
  map_smul' c P := by ext idx; simp

/-- Matrix-reshaping inverse equivalence `mat(p_{\mathrm{v}}) = vecPrecoder.symm`. -/
@[expose]
def matPrecoder {Nt K : ℕ} : (Fin (K * Nt) → ℂ) ≃ₗ[ℂ] Matrix (Fin Nt) (Fin K) ℂ :=
  vecPrecoder.symm

/-- Entrywise evaluation of `vecPrecoder`. -/
@[simp, grind =]
theorem vecPrecoder_apply {Nt K : ℕ} (Pcheck : Matrix (Fin Nt) (Fin K) ℂ)
    (idx : Fin (K * Nt)) :
    vecPrecoder Pcheck idx = Pcheck (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1 :=
  rfl

/-- Evaluating `vecPrecoder` at `finProdFinEquiv (k, i)` yields `Pcheck i k`. -/
theorem vecPrecoder_finProdFinEquiv {Nt K : ℕ} (Pcheck : Matrix (Fin Nt) (Fin K) ℂ)
    (k : Fin K) (i : Fin Nt) :
    vecPrecoder Pcheck (finProdFinEquiv (k, i)) = Pcheck i k := by
  simp [vecPrecoder_apply]

/-- Entrywise evaluation of `matPrecoder`. -/
@[simp, grind =]
theorem matPrecoder_apply {Nt K : ℕ} (pv : Fin (K * Nt) → ℂ) (i : Fin Nt) (k : Fin K) :
    matPrecoder pv i k = pv (finProdFinEquiv (k, i)) := rfl

/-- Round-trip identity `vecPrecoder (matPrecoder pv) = pv`. -/
@[simp]
theorem vecPrecoder_matPrecoder {Nt K : ℕ} (pv : Fin (K * Nt) → ℂ) :
    vecPrecoder (matPrecoder pv) = pv := vecPrecoder.apply_symm_apply pv

/-- Round-trip identity `matPrecoder (vecPrecoder Pcheck) = Pcheck`. -/
@[simp]
theorem matPrecoder_vecPrecoder {Nt K : ℕ} (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) :
    matPrecoder (vecPrecoder Pcheck) = Pcheck := vecPrecoder.symm_apply_apply Pcheck

/-- Selection matrix `D_{p,k}` extracting the `k`-th user's precoder column from `p_{\mathrm{v}}`.
-/
@[expose]
def selectionMat {Nt K : ℕ} (k : Fin K) : Matrix (Fin Nt) (Fin (K * Nt)) ℂ :=
  Matrix.of fun i idx ↦ if idx = finProdFinEquiv (k, i) then 1 else 0

/-- Entrywise evaluation of `selectionMat`. -/
@[simp, grind =]
theorem selectionMat_apply {Nt K : ℕ} (k : Fin K) (i : Fin Nt) (idx : Fin (K * Nt)) :
    selectionMat k i idx = if idx = finProdFinEquiv (k, i) then 1 else 0 := rfl

/-- Applying `selectionMat k` extracts the `k`-th column of `matPrecoder pv`. -/
@[simp]
theorem selectionMat_mulVec_apply {Nt K : ℕ} (k : Fin K) (pv : Fin (K * Nt) → ℂ) (i : Fin Nt) :
    (selectionMat k *ᵥ pv) i = pv (finProdFinEquiv (k, i)) := by
  simp [Matrix.mulVec, dotProduct, selectionMat_apply]

/-- Applying `selectionMat k` to `vecPrecoder Pcheck` recovers column `\check{p}_k`. -/
@[simp]
theorem selectionMat_mulVec_vecPrecoder {Nt K : ℕ} (k : Fin K)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) :
    selectionMat k *ᵥ vecPrecoder Pcheck = fun i ↦ Pcheck i k := by
  ext i; simp [selectionMat_mulVec_apply]

private theorem selectionMat_mulVec_eq_col {Nt K : ℕ} (k : Fin K) (pv : Fin (K * Nt) → ℂ) :
    selectionMat k *ᵥ pv = fun i ↦ matPrecoder pv i k := by
  ext i; simp [selectionMat_mulVec_apply]

private theorem dotProduct_star_selectionMat_conjTranspose_mulVec {Nt K : ℕ} (k : Fin K)
    (u : Fin Nt → ℂ) (pv : Fin (K * Nt) → ℂ) :
    star ((selectionMat k)ᴴ *ᵥ u) ⬝ᵥ pv = star u ⬝ᵥ (selectionMat k *ᵥ pv) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

private theorem hermQuadForm_conjTranspose_selectionMat_mul {Nt K : ℕ} (k : Fin K)
    (A : Matrix (Fin Nt) (Fin Nt) ℂ) (pv : Fin (K * Nt) → ℂ) :
    Matrix.hermQuadForm ((selectionMat k)ᴴ * A * selectionMat k) pv =
      Matrix.hermQuadForm A (selectionMat k *ᵥ pv) := by
  rw [Matrix.hermQuadForm_def, Matrix.hermQuadForm_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose (selectionMat k),
    ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

private theorem hermQuadForm_ofReal_smul {ι : Type*} [Fintype ι] (r : ℝ)
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    Matrix.hermQuadForm ((r : ℂ) • A) x = r * Matrix.hermQuadForm A x :=
  Matrix.hermQuadForm_coe_smul r A x

/-- Vectorized per-antenna power feasible set `\mathcal{P}` defined via `selectionMat`. -/
def sharedVecFeasibleSet (Nt K : ℕ) (Pt : ℝ) : Set (Fin (K * Nt) → ℂ) :=
  {pv | ∀ i : Fin Nt,
    (∑ k : Fin K, Matrix.vecMulVec (selectionMat k *ᵥ pv) (star (selectionMat k *ᵥ pv))) i i =
      ((Pt / (Nt : ℝ) : ℝ) : ℂ)}

/-- Unfolding equivalence for `sharedVecFeasibleSet`. -/
theorem mem_sharedVecFeasibleSet_iff {Nt K : ℕ} {Pt : ℝ} {pv : Fin (K * Nt) → ℂ} :
    pv ∈ sharedVecFeasibleSet Nt K Pt ↔
      ∀ i : Fin Nt,
        (∑ k : Fin K,
          Matrix.vecMulVec (selectionMat k *ᵥ pv) (star (selectionMat k *ᵥ pv))) i i =
          ((Pt / (Nt : ℝ) : ℝ) : ℂ) := by rw [sharedVecFeasibleSet]; rfl

/-- Equivalence between `pv ∈ sharedVecFeasibleSet` and `IsSharedFeasible` on `matPrecoder pv`. -/
theorem mem_sharedVecFeasibleSet_iff_isSharedFeasible {Nt K : ℕ} {Pt : ℝ}
    {pv : Fin (K * Nt) → ℂ} :
    pv ∈ sharedVecFeasibleSet Nt K Pt ↔ IsSharedFeasible Nt K Pt (matPrecoder pv) := by
  rw [mem_sharedVecFeasibleSet_iff, isSharedFeasible_iff]
  refine forall_congr' fun i ↦ ?_
  have hsum :
      (∑ k : Fin K, Matrix.vecMulVec (selectionMat k *ᵥ pv) (star (selectionMat k *ᵥ pv))) i i =
        (matPrecoder pv * (matPrecoder pv)ᴴ) i i := by
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.vecMulVec_apply, selectionMat_mulVec_apply, matPrecoder_apply]
  rw [hsum]

/-- `vecPrecoder Pcheck ∈ sharedVecFeasibleSet Nt K Pt ↔ IsSharedFeasible Nt K Pt Pcheck`. -/
@[simp]
theorem vecPrecoder_mem_sharedVecFeasibleSet_iff {Nt K : ℕ} {Pt : ℝ}
    {Pcheck : Matrix (Fin Nt) (Fin K) ℂ} :
    vecPrecoder Pcheck ∈ sharedVecFeasibleSet Nt K Pt ↔ IsSharedFeasible Nt K Pt Pcheck := by
  rw [mem_sharedVecFeasibleSet_iff_isSharedFeasible, matPrecoder_vecPrecoder]

/-- For `0 < Nt`, every `pv ∈ sharedVecFeasibleSet Nt K Pt` satisfies `\sum_{idx} \|pv idx\|^2 =
Pt`. -/
theorem sum_normSq_eq_of_mem_sharedVecFeasibleSet {Nt K : ℕ} {Pt : ℝ} (hNt : 0 < Nt)
    {pv : Fin (K * Nt) → ℂ} (hpv : pv ∈ sharedVecFeasibleSet Nt K Pt) :
    ∑ idx : Fin (K * Nt), ‖pv idx‖ ^ 2 = Pt := by
  have hfeas := mem_sharedVecFeasibleSet_iff_isSharedFeasible.mp hpv
  have htr := re_trace_eq_of_isSharedFeasible hNt hfeas
  rw [re_trace_mul_conjTranspose_eq_sum_normSq] at htr
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  simpa [matPrecoder_apply] using htr

/-- Hermitian quadratic matrix `Q` in the vectorized WMMSE–MM objective. -/
noncomputable def sharedQuadMat {Nt K : ℕ} (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pt : ℝ) :
    Matrix (Fin (K * Nt)) (Fin (K * Nt)) ℂ :=
  (∑ j : Fin K,
    (selectionMat j)ᴴ *
      (∑ k : Fin K,
        ((ρ * μ k * w k * ‖g k‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (hcheck k) (star (hcheck k))) *
      selectionMat j) +
    ∑ k' : Fin K,
      (((ρ * μ k' * w k' / Pt * (‖g k'‖ ^ 2 + 1) : ℝ) : ℂ) •
          (1 : Matrix (Fin (K * Nt)) (Fin (K * Nt)) ℂ) -
        (selectionMat k')ᴴ * Matrix.vecMulVec a (star a) * selectionMat k')

/-- Definitional formula for `sharedQuadMat`. -/
theorem sharedQuadMat_def {Nt K : ℕ} (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pt : ℝ) :
    sharedQuadMat ρ μ w g hcheck a Pt =
      (∑ j : Fin K,
        (selectionMat j)ᴴ *
          (∑ k : Fin K,
            ((ρ * μ k * w k * ‖g k‖ ^ 2 : ℝ) : ℂ) •
              Matrix.vecMulVec (hcheck k) (star (hcheck k))) *
          selectionMat j) +
        ∑ k' : Fin K,
          (((ρ * μ k' * w k' / Pt * (‖g k'‖ ^ 2 + 1) : ℝ) : ℂ) •
              (1 : Matrix (Fin (K * Nt)) (Fin (K * Nt)) ℂ) -
            (selectionMat k')ᴴ * Matrix.vecMulVec a (star a) * selectionMat k') := by
  rw [sharedQuadMat]

private theorem isHermitian_conjTranspose_mul_mul {m n : Type*} [Fintype m]
    (D : Matrix m n ℂ) {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (Dᴴ * A * D).IsHermitian := by
  rw [IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

private theorem isHermitian_finset_sum {ι α : Type*} (s : Finset ι)
    (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `sharedQuadMat` is always Hermitian for real `ρ`, `μ`, `w`, and `Pt`. -/
theorem isHermitian_sharedQuadMat {Nt K : ℕ} (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pt : ℝ) :
    (sharedQuadMat ρ μ w g hcheck a Pt).IsHermitian := by
  rw [sharedQuadMat_def]
  have hinner :
      (∑ k : Fin K,
        ((ρ * μ k * w k * ‖g k‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (hcheck k) (star (hcheck k))).IsHermitian :=
    isHermitian_finset_sum _ _ fun k _ ↦
      (Matrix.isHermitian_vecMulVec_self_star (hcheck k)).smul
        (RCLike.im_eq_zero_iff_isSelfAdjoint.mp (RCLike.ofReal_im _))
  refine (isHermitian_finset_sum _ _ fun j _ ↦
    isHermitian_conjTranspose_mul_mul (selectionMat j) hinner).add ?_
  exact isHermitian_finset_sum _ _ fun k' _ ↦
    (Matrix.isHermitian_one.smul
      (RCLike.im_eq_zero_iff_isSelfAdjoint.mp (RCLike.ofReal_im _))).sub
      (isHermitian_conjTranspose_mul_mul (selectionMat k')
        (Matrix.isHermitian_vecMulVec_self_star a))

/-- Repaired linear coefficient vector `q_{\mathrm{rep}} = \sum_k \rho \mu_k w_k \overline{g_k}
D_{p,k}^H \check{h}_k`. -/
noncomputable def sharedLinVec {Nt K : ℕ} (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ)
    (hcheck : Fin K → Fin Nt → ℂ) : Fin (K * Nt) → ℂ :=
  ∑ k : Fin K, (((ρ * μ k * w k : ℝ) : ℂ) * star (g k)) • ((selectionMat k)ᴴ *ᵥ hcheck k)

/-- Definitional formula for `sharedLinVec`. -/
theorem sharedLinVec_def {Nt K : ℕ} (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ)
    (hcheck : Fin K → Fin Nt → ℂ) :
    sharedLinVec ρ μ w g hcheck =
      ∑ k : Fin K, (((ρ * μ k * w k : ℝ) : ℂ) * star (g k)) • ((selectionMat k)ᴴ *ᵥ hcheck k) :=
  by rw [sharedLinVec]

private theorem re_star_sharedLinVec_dotProduct {Nt K : ℕ} (ρ : ℝ) (μ w : Fin K → ℝ)
    (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (pv : Fin (K * Nt) → ℂ) :
    RCLike.re (star (sharedLinVec ρ μ w g hcheck) ⬝ᵥ pv) =
      ∑ k : Fin K, ρ * μ k * w k *
        RCLike.re (g k * (star (hcheck k) ⬝ᵥ (selectionMat k *ᵥ pv))) := by
  rw [sharedLinVec_def, star_sum, sum_dotProduct, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_smul, smul_dotProduct, smul_eq_mul, star_mul, star_star, Complex.star_def,
    Complex.conj_ofReal, mul_comm (g k), mul_assoc]
  rw [dotProduct_star_selectionMat_conjTranspose_mulVec]
  change (((ρ * μ k * w k : ℝ) : ℂ) * (g k * (star (hcheck k) ⬝ᵥ (selectionMat k *ᵥ pv)))).re = _
  simp [Complex.mul_re]

/-- Vectorized quadratic objective `f(p_{\mathrm{v}}) = p_{\mathrm{v}}^H Q p_{\mathrm{v}} -
2 \mathrm{Re}(q_{\mathrm{rep}}^H p_{\mathrm{v}})`. -/
noncomputable def sharedQuadObj {Nt K : ℕ} (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pt : ℝ) (pv : Fin (K * Nt) → ℂ) : ℝ :=
  Matrix.hermQuadForm (sharedQuadMat ρ μ w g hcheck a Pt) pv -
    2 * RCLike.re (star (sharedLinVec ρ μ w g hcheck) ⬝ᵥ pv)

/-- Definitional formula for `sharedQuadObj`. -/
theorem sharedQuadObj_def {Nt K : ℕ} (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pt : ℝ) (pv : Fin (K * Nt) → ℂ) :
    sharedQuadObj ρ μ w g hcheck a Pt pv =
      Matrix.hermQuadForm (sharedQuadMat ρ μ w g hcheck a Pt) pv -
        2 * RCLike.re (star (sharedLinVec ρ μ w g hcheck) ⬝ᵥ pv) := by rw [sharedQuadObj]

private theorem hermQuadForm_sum {ι α : Type*} [Fintype α] (s : Finset ι)
    (f : ι → Matrix α α ℂ) (x : α → ℂ) :
    Matrix.hermQuadForm (∑ i ∈ s, f i) x = ∑ i ∈ s, Matrix.hermQuadForm (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Matrix.hermQuadForm_add, ih]

/-- On `sharedVecFeasibleSet Nt K Pt` (`0 < Nt`, `0 < Pt`), `sharedQuadObj` minus
`\rho \sum_k \mu_k \log_2(w_k)` equals the repaired WMMSE objective `sharedWMMSEObj` at
`matPrecoder pv`. -/
theorem sharedQuadObj_eq_wmmseObj {Nt K : ℕ} (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) {Pt : ℝ} (hNt : 0 < Nt) (hPt : 0 < Pt)
    {pv : Fin (K * Nt) → ℂ} (hpv : pv ∈ sharedVecFeasibleSet Nt K Pt) :
    sharedQuadObj ρ μ w g hcheck a Pt pv - ρ * ∑ k : Fin K, μ k * Real.logb 2 (w k) =
      sharedWMMSEObj ρ μ hcheck a (matPrecoder pv) w g := by
  have hnormSq := sum_normSq_eq_of_mem_sharedVecFeasibleSet hNt hpv
  have hquad1 :
      Matrix.hermQuadForm
          (∑ j : Fin K,
            (selectionMat j)ᴴ *
              (∑ k : Fin K,
                ((ρ * μ k * w k * ‖g k‖ ^ 2 : ℝ) : ℂ) •
                  Matrix.vecMulVec (hcheck k) (star (hcheck k))) *
              selectionMat j) pv =
        ∑ k : Fin K, ρ * μ k * w k * ‖g k‖ ^ 2 *
          ∑ j : Fin K, ‖star (hcheck k) ⬝ᵥ (fun i ↦ matPrecoder pv i j)‖ ^ 2 := by
    rw [hermQuadForm_sum]
    calc
      ∑ j : Fin K,
          Matrix.hermQuadForm
            ((selectionMat j)ᴴ *
              (∑ k : Fin K,
                ((ρ * μ k * w k * ‖g k‖ ^ 2 : ℝ) : ℂ) •
                  Matrix.vecMulVec (hcheck k) (star (hcheck k))) *
              selectionMat j) pv
          = ∑ j : Fin K, ∑ k : Fin K, ρ * μ k * w k * ‖g k‖ ^ 2 *
              ‖star (hcheck k) ⬝ᵥ (fun i ↦ matPrecoder pv i j)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hermQuadForm_conjTranspose_selectionMat_mul, hermQuadForm_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hermQuadForm_ofReal_smul, Matrix.hermQuadForm_vecMulVec_self_star,
              selectionMat_mulVec_eq_col]
      _ = ∑ k : Fin K, ∑ j : Fin K, ρ * μ k * w k * ‖g k‖ ^ 2 *
            ‖star (hcheck k) ⬝ᵥ (fun i ↦ matPrecoder pv i j)‖ ^ 2 := Finset.sum_comm
      _ = ∑ k : Fin K, ρ * μ k * w k * ‖g k‖ ^ 2 *
            ∑ j : Fin K, ‖star (hcheck k) ⬝ᵥ (fun i ↦ matPrecoder pv i j)‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  have hquad2 :
      Matrix.hermQuadForm
          (∑ k' : Fin K,
            (((ρ * μ k' * w k' / Pt * (‖g k'‖ ^ 2 + 1) : ℝ) : ℂ) •
                (1 : Matrix (Fin (K * Nt)) (Fin (K * Nt)) ℂ) -
              (selectionMat k')ᴴ * Matrix.vecMulVec a (star a) * selectionMat k')) pv =
        (∑ k : Fin K, ρ * μ k * w k * (‖g k‖ ^ 2 + 1)) -
          sharedProbingPower a (matPrecoder pv) := by
    rw [hermQuadForm_sum]
    simp_rw [Matrix.hermQuadForm_sub]
    rw [Finset.sum_sub_distrib, sharedProbingPower_eq_sum_col]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hermQuadForm_ofReal_smul, Matrix.hermQuadForm_one, hnormSq]; field_simp [hPt.ne']
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hermQuadForm_conjTranspose_selectionMat_mul, Matrix.hermQuadForm_vecMulVec_self_star,
        selectionMat_mulVec_eq_col]
  have hrearr (A B C D P : ℝ) : A + (B - P) - C - D = (A + B - C - D) - P := by ring
  rw [sharedQuadObj_def, sharedQuadMat_def, Matrix.hermQuadForm_add, hquad1, hquad2,
    re_star_sharedLinVec_dotProduct, sharedWMMSEObj_def]
  simp_rw [sharedAugWMSE_def, sharedMSE_def, sharedTotalRxPower_def, selectionMat_mulVec_eq_col,
    Finset.mul_sum]
  rw [hrearr, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpull :
      ∑ j : Fin K, ρ * μ k * w k * ‖g k‖ ^ 2 *
          ‖star (hcheck k) ⬝ᵥ (fun i ↦ matPrecoder pv i j)‖ ^ 2 =
        ρ * μ k * w k * ‖g k‖ ^ 2 *
          ∑ j : Fin K, ‖star (hcheck k) ⬝ᵥ (fun i ↦ matPrecoder pv i j)‖ ^ 2 :=
    (Finset.mul_sum _ _ _).symm
  rw [hpull]
  ring

end Vectorization

/-! ### Source discrepancy counterexamples -/

section Errata

/-- Counterexample showing that omitting the regularization parameter `ρ` from the linear term
of the vectorized quadratic objective fails to match the WMMSE objective on
`sharedVecFeasibleSet` (even when `w = 1`, where `\log_2(w) = 0`). -/
theorem erratum_sharedQuadObj_missing_rho :
    let Nt : ℕ := 1
    let K : ℕ := 1
    let Pt : ℝ := 1
    let ρ : ℝ := 2
    let μ : Fin K → ℝ := fun _ ↦ 1
    let w : Fin K → ℝ := fun _ ↦ 1
    let g : Fin K → ℂ := fun _ ↦ 1
    let hcheck : Fin K → Fin Nt → ℂ := fun _ _ ↦ 1
    let a : Fin Nt → ℂ := fun _ ↦ 1
    let pv : Fin (K * Nt) → ℂ := fun _ ↦ 1
    pv ∈ sharedVecFeasibleSet Nt K Pt ∧
      Matrix.hermQuadForm (sharedQuadMat ρ μ w g hcheck a Pt) pv -
          2 * RCLike.re (∑ k : Fin K,
            ((μ k * w k : ℝ) : ℂ) * g k * (star (hcheck k) ⬝ᵥ (selectionMat k *ᵥ pv))) -
          ρ * ∑ k : Fin K, μ k * Real.logb 2 (w k) ≠
        sharedWMMSEObj ρ μ hcheck a (matPrecoder pv) w g := by
  dsimp only
  have hmul : selectionMat (Nt := 1) (K := 1) 0 *ᵥ (fun _ : Fin (1 * 1) ↦ (1 : ℂ)) =
      fun _ ↦ 1 := by ext i; rw [selectionMat_mulVec_apply]
  have hpv : (fun _ : Fin (1 * 1) ↦ (1 : ℂ)) ∈ sharedVecFeasibleSet 1 1 1 := by
    intro i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [Matrix.sum_apply, Fin.sum_univ_one, Matrix.vecMulVec_apply, hmul]; simp
  refine ⟨hpv, ?_⟩
  have hQ :
      Matrix.hermQuadForm
          (sharedQuadMat (Nt := 1) (K := 1) 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (fun _ _ ↦ 1) (fun _ ↦ 1) 1)
          (fun _ : Fin (1 * 1) ↦ 1) = 5 := by
    rw [sharedQuadMat_def, Matrix.hermQuadForm_add, hermQuadForm_sum, hermQuadForm_sum]
    simp only [Fin.sum_univ_one, Matrix.hermQuadForm_sub, hermQuadForm_ofReal_smul,
      Matrix.hermQuadForm_one, hermQuadForm_conjTranspose_selectionMat_mul,
      Matrix.hermQuadForm_vecMulVec_self_star, hmul]
    simp [dotProduct]; norm_num
  have hlin :
      RCLike.re (∑ k : Fin 1,
        ((1 * (1 : ℝ) : ℝ) : ℂ) * 1 *
          (star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ (selectionMat k *ᵥ fun _ ↦ 1))) = 1 := by
    rw [Fin.sum_univ_one, hmul]; simp [dotProduct]
  have hmat : matPrecoder (Nt := 1) (K := 1) (fun _ ↦ 1) =
      Matrix.of (fun _ _ ↦ (1 : ℂ)) := by ext i j; rw [matPrecoder_apply]; rfl
  have hwmmse :
      sharedWMMSEObj 2 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1)
          (matPrecoder (Nt := 1) (K := 1) fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
    rw [sharedWMMSEObj_def, sharedProbingPower_eq_sum_col]
    simp only [Fin.sum_univ_one, one_mul, sharedAugWMSE_def, sharedMSE_def, sharedTotalRxPower_def]
    rw [hmat]
    simp [dotProduct]
    norm_num
  have hlog : (2 : ℝ) * ∑ _k : Fin 1, (1 : ℝ) * Real.logb 2 1 = 0 := by simp
  rw [hQ, hlin, hwmmse, hlog]
  norm_num

/-- Counterexample showing that omitting complex conjugation on `\check{g}_k` in the linear
coefficient vector `q` flips the sign of `\mathrm{Re}(p_{\mathrm{v}}^H q)` against
`\mathrm{Re}(\check{g}_0 \check{h}_0^H D_{p,0} p_{\mathrm{v}})` on `sharedVecFeasibleSet`. -/
theorem erratum_sharedLinVec_missing_conj :
    let Nt : ℕ := 1
    let K : ℕ := 1
    let Pt : ℝ := 1
    let ρ : ℝ := 1
    let μ : Fin K → ℝ := fun _ ↦ 1
    let w : Fin K → ℝ := fun _ ↦ 1
    let g : Fin K → ℂ := fun _ ↦ Complex.I
    let hcheck : Fin K → Fin Nt → ℂ := fun _ _ ↦ 1
    let pv : Fin (K * Nt) → ℂ := ![Complex.I]
    let q_unconj : Fin (K * Nt) → ℂ :=
      ∑ k : Fin K, (((ρ * μ k * w k : ℝ) : ℂ) * g k) • ((selectionMat k)ᴴ *ᵥ hcheck k)
    pv ∈ sharedVecFeasibleSet Nt K Pt ∧
      RCLike.re (star pv ⬝ᵥ q_unconj) = 1 ∧
      RCLike.re (g 0 * (star (hcheck 0) ⬝ᵥ (selectionMat 0 *ᵥ pv))) = -1 ∧
      RCLike.re (star pv ⬝ᵥ q_unconj) ≠
        RCLike.re (g 0 * (star (hcheck 0) ⬝ᵥ (selectionMat 0 *ᵥ pv))) := by
  dsimp only
  have hmul : selectionMat (Nt := 1) (K := 1) 0 *ᵥ (![Complex.I] : Fin (1 * 1) → ℂ) =
      ![Complex.I] := by
    ext i; rw [selectionMat_mulVec_apply]; fin_cases i; rfl
  have hpv : (![Complex.I] : Fin (1 * 1) → ℂ) ∈ sharedVecFeasibleSet 1 1 1 := by
    intro i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [Matrix.sum_apply, Fin.sum_univ_one, Matrix.vecMulVec_apply, hmul]; simp
  have h1 :
      RCLike.re (star (![Complex.I] : Fin (1 * 1) → ℂ) ⬝ᵥ
        ∑ k : Fin 1, (((1 * (1 : ℝ) * 1 : ℝ) : ℂ) * Complex.I) •
          ((selectionMat (Nt := 1) (K := 1) k)ᴴ *ᵥ fun _ ↦ 1)) = 1 := by
    rw [Fin.sum_univ_one, dotProduct_smul, smul_eq_mul]
    have hfp : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin (1 * 1)) := rfl
    have hdot :
        star (![Complex.I] : Fin (1 * 1) → ℂ) ⬝ᵥ
            ((selectionMat (Nt := 1) (K := 1) 0)ᴴ *ᵥ fun _ ↦ 1) =
          -Complex.I := by
      rw [dotProduct, Fin.sum_univ_one]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.conjTranspose_apply,
        selectionMat_apply, hfp]
      simp
    rw [hdot]; simp
  have h2 :
      RCLike.re (Complex.I *
        (star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
          (selectionMat (Nt := 1) (K := 1) 0 *ᵥ ![Complex.I]))) = -1 := by
    rw [hmul]; simp [dotProduct]
  refine ⟨hpv, h1, h2, ?_⟩
  rw [h1, h2]; norm_num

end Errata

/-! ### Majorization and closed-form MM solution -/

section MajorizationAndMM

/-- Hermitian quadratic majorization for any `n × n` Hermitian matrices `L ≤ M`: the tangent
quadratic upper bound majorizes `x ↦ xᴴ L x` globally on `Fin n → ℂ`. -/
theorem lemma1_hermitian_quad_maj {n : ℕ} {L M : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (hLM : L ≤ M) :
    Optimization.IsMajorizerOn (Matrix.hermQuadForm L)
      (fun x x₀ ↦
        Matrix.hermQuadForm M x + 2 * RCLike.re (star x ⬝ᵥ (L - M) *ᵥ x₀) +
          Matrix.hermQuadForm (M - L) x₀)
      Set.univ := by
  rw [Optimization.isMajorizerOn_iff]
  intro x₀ _
  exact ⟨hL.hermQuadForm_majorant_self hM x₀,
    fun x _ ↦ hL.hermQuadForm_le_majorant hM (Matrix.le_iff.mp hLM) x x₀⟩

/-- Largest eigenvalue `\lambda_{\max}(Q)` of `sharedQuadMat` for `0 < Nt` and `0 < K`. -/
noncomputable def sharedMaxEig {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) : ℝ :=
  (isHermitian_sharedQuadMat ρ μ w g hcheck a Pt).eigenvalues₀
    ⟨0, by rw [Fintype.card_fin]; exact Nat.mul_pos hK hNt⟩

/-- Definitional formula for `sharedMaxEig`. -/
theorem sharedMaxEig_def {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) :
    sharedMaxEig hNt hK ρ μ w g hcheck a Pt =
      (isHermitian_sharedQuadMat ρ μ w g hcheck a Pt).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact Nat.mul_pos hK hNt⟩ := by rw [sharedMaxEig]

/-- Exact tangent affine majorant `g(p_{\mathrm{v}} \mid p_{\mathrm{v},0})` of `sharedQuadObj` on
`sharedVecFeasibleSet Nt K Pt`. -/
noncomputable def sharedMajorant {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) (pv pv₀ : Fin (K * Nt) → ℂ) : ℝ :=
  let Q := sharedQuadMat ρ μ w g hcheck a Pt
  let q_rep := sharedLinVec ρ μ w g hcheck
  let lamMax := sharedMaxEig hNt hK ρ μ w g hcheck a Pt
  2 * RCLike.re (star pv ⬝ᵥ (Q - (lamMax : ℂ) • 1) *ᵥ pv₀ - star q_rep ⬝ᵥ pv) +
    2 * lamMax * Pt - Matrix.hermQuadForm Q pv₀

/-- Definitional formula for `sharedMajorant`. -/
theorem sharedMajorant_def {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) (pv pv₀ : Fin (K * Nt) → ℂ) :
    sharedMajorant hNt hK ρ μ w g hcheck a Pt pv pv₀ =
      2 * RCLike.re
          (star pv ⬝ᵥ
              (sharedQuadMat ρ μ w g hcheck a Pt -
                (sharedMaxEig hNt hK ρ μ w g hcheck a Pt : ℂ) • 1) *ᵥ pv₀ -
            star (sharedLinVec ρ μ w g hcheck) ⬝ᵥ pv) +
        2 * sharedMaxEig hNt hK ρ μ w g hcheck a Pt * Pt -
        Matrix.hermQuadForm (sharedQuadMat ρ μ w g hcheck a Pt) pv₀ := by rw [sharedMajorant]

/-- `sharedMajorant` is a valid majorizing surrogate of `sharedQuadObj` on
`sharedVecFeasibleSet Nt K Pt`. -/
theorem isMajorizerOn_sharedMajorant {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) :
    Optimization.IsMajorizerOn (sharedQuadObj ρ μ w g hcheck a Pt)
      (sharedMajorant hNt hK ρ μ w g hcheck a Pt) (sharedVecFeasibleSet Nt K Pt) := by
  have _ : Nonempty (Fin (K * Nt)) := ⟨⟨0, Nat.mul_pos hK hNt⟩⟩
  have hQ := isHermitian_sharedQuadMat ρ μ w g hcheck a Pt
  set Q := sharedQuadMat ρ μ w g hcheck a Pt
  set lam := sharedMaxEig hNt hK ρ μ w g hcheck a Pt
  have hlam : lam = hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    dsimp only [lam]; rw [sharedMaxEig_def]
  rw [Optimization.isMajorizerOn_iff]
  intro pv₀ hpv₀
  have hpv₀_norm := sum_normSq_eq_of_mem_sharedVecFeasibleSet hNt hpv₀
  refine ⟨?_, fun pv hpv ↦ ?_⟩
  · have hself : 2 * RCLike.re (star pv₀ ⬝ᵥ (Q - (lam : ℂ) • 1) *ᵥ pv₀) + 2 * lam * Pt -
        Matrix.hermQuadForm Q pv₀ = Matrix.hermQuadForm Q pv₀ := by
      rw [hlam]; exact hQ.hermQuadForm_sphereMajorant_self hpv₀_norm
    rw [sharedMajorant_def, sharedQuadObj_def, map_sub]; linarith
  · have hpv_norm := sum_normSq_eq_of_mem_sharedVecFeasibleSet hNt hpv
    have hle : Matrix.hermQuadForm Q pv ≤ 2 * RCLike.re (star pv ⬝ᵥ (Q - (lam : ℂ) • 1) *ᵥ pv₀) +
        2 * lam * Pt - Matrix.hermQuadForm Q pv₀ := by
      rw [hlam]; exact hQ.hermQuadForm_le_sphereMajorant hpv_norm hpv₀_norm
    rw [sharedMajorant_def, sharedQuadObj_def, map_sub]; linarith

/-- Linear surrogate coefficient vector `\hat{q} = q_{\mathrm{rep}} - (Q - \lambda_{\max}(Q) I)
p_{\mathrm{v},0}`. -/
noncomputable def mmLinearVec {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) (pv₀ : Fin (K * Nt) → ℂ) : Fin (K * Nt) → ℂ :=
  sharedLinVec ρ μ w g hcheck -
    (sharedQuadMat ρ μ w g hcheck a Pt - (sharedMaxEig hNt hK ρ μ w g hcheck a Pt : ℂ) • 1) *ᵥ pv₀

/-- Definitional formula for `mmLinearVec`. -/
theorem mmLinearVec_def {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) (pv₀ : Fin (K * Nt) → ℂ) :
    mmLinearVec hNt hK ρ μ w g hcheck a Pt pv₀ =
      sharedLinVec ρ μ w g hcheck -
        (sharedQuadMat ρ μ w g hcheck a Pt -
          (sharedMaxEig hNt hK ρ μ w g hcheck a Pt : ℂ) • 1) *ᵥ pv₀ := by rw [mmLinearVec]

/-- Expressing `sharedMajorant` via `- 2 \mathrm{Re}(p_{\mathrm{v}}^H \hat{q})`. -/
theorem sharedMajorant_eq_sub_two_re_dotProduct {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K)
    (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ)
    (a : Fin Nt → ℂ) (Pt : ℝ) (pv pv₀ : Fin (K * Nt) → ℂ) :
    sharedMajorant hNt hK ρ μ w g hcheck a Pt pv pv₀ =
      2 * sharedMaxEig hNt hK ρ μ w g hcheck a Pt * Pt -
        Matrix.hermQuadForm (sharedQuadMat ρ μ w g hcheck a Pt) pv₀ -
        2 * RCLike.re (star pv ⬝ᵥ mmLinearVec hNt hK ρ μ w g hcheck a Pt pv₀) := by
  rw [sharedMajorant_def, mmLinearVec_def, dotProduct_sub, map_sub, map_sub]
  have hconj :
      RCLike.re (star pv ⬝ᵥ sharedLinVec ρ μ w g hcheck) =
        RCLike.re (star (sharedLinVec ρ μ w g hcheck) ⬝ᵥ pv) := by
    have hst : star (star pv ⬝ᵥ sharedLinVec ρ μ w g hcheck) =
        star (sharedLinVec ρ μ w g hcheck) ⬝ᵥ pv := by simp [dotProduct, mul_comm]
    change (star pv ⬝ᵥ sharedLinVec ρ μ w g hcheck).re = _
    rw [← Complex.conj_re (star pv ⬝ᵥ sharedLinVec ρ μ w g hcheck)]
    exact congrArg Complex.re hst
  rw [hconj]; ring

/-- Per-antenna slice `\tilde{v}_j \in \mathbb{C}^K` extracting antenna `j` from `v`. -/
@[expose]
def antennaSliceVec {Nt K : ℕ} (v : Fin (K * Nt) → ℂ) (j : Fin Nt) : Fin K → ℂ :=
  fun k ↦ v (finProdFinEquiv (k, j))

/-- Definitional formula for `antennaSliceVec`. -/
theorem antennaSliceVec_def {Nt K : ℕ} (v : Fin (K * Nt) → ℂ) (j : Fin Nt) :
    antennaSliceVec v j = fun k ↦ v (finProdFinEquiv (k, j)) := rfl

/-- Elementwise evaluation of `antennaSliceVec`. -/
@[simp, grind =]
theorem antennaSliceVec_apply {Nt K : ℕ} (v : Fin (K * Nt) → ℂ) (j : Fin Nt) (k : Fin K) :
    antennaSliceVec v j k = v (finProdFinEquiv (k, j)) := rfl

/-- Real-valued concatenated vector `[\mathrm{Re}(v); \mathrm{Im}(v)] : Fin (2 * K) → ℝ`. -/
@[expose]
def realFormVec {K : ℕ} (v : Fin K → ℂ) : Fin (2 * K) → ℝ :=
  fun idx ↦
    Sum.elim (fun k ↦ (v k).re) (fun k ↦ (v k).im)
      ((finSumFinEquiv.trans (finCongr (two_mul K).symm)).symm idx)

/-- Definitional formula for `realFormVec`. -/
theorem realFormVec_def {K : ℕ} (v : Fin K → ℂ) :
    realFormVec v =
      fun idx ↦
        Sum.elim (fun k ↦ (v k).re) (fun k ↦ (v k).im)
          ((finSumFinEquiv.trans (finCongr (two_mul K).symm)).symm idx) := rfl

private theorem dotProduct_realFormVec {K : ℕ} (u v : Fin K → ℂ) :
    realFormVec u ⬝ᵥ realFormVec v = RCLike.re (star u ⬝ᵥ v) := by
  rw [dotProduct, ← Equiv.sum_comp (finSumFinEquiv.trans (finCongr (two_mul K).symm))]
  simp only [realFormVec, Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]
  rw [← Finset.sum_add_distrib, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (u k).re * (v k).re + (u k).im * (v k).im = (star (u k) * v k).re
  simp [Complex.mul_re]

/-- Squared Euclidean norm of `realFormVec v` equals `\sum_k \|v k\|^2`. -/
theorem normSq_realFormVec_eq {K : ℕ} (v : Fin K → ℂ) :
    ∑ idx : Fin (2 * K), (realFormVec v idx) ^ 2 = ∑ k : Fin K, ‖v k‖ ^ 2 := by
  rw [← Equiv.sum_comp (finSumFinEquiv.trans (finCongr (two_mul K).symm))]
  simp only [realFormVec, Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Real-form dot-product decomposition: `\mathrm{Re}(p_{\mathrm{v}}^H \hat{q})` equals
`\sum_j (\tilde{p}_j^{\mathrm{r}})^T \tilde{q}_j^{\mathrm{r}}`. -/
theorem re_dotProduct_eq_sum_realFormVec {Nt K : ℕ} (pv qhat : Fin (K * Nt) → ℂ) :
    RCLike.re (star pv ⬝ᵥ qhat) =
      ∑ j : Fin Nt,
        realFormVec (antennaSliceVec pv j) ⬝ᵥ realFormVec (antennaSliceVec qhat j) := by
  rw [dotProduct, map_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dotProduct_realFormVec, dotProduct, map_sum]; rfl

/-- Characterization of `sharedVecFeasibleSet` via squared Euclidean norms of per-antenna
real-form slices `realFormVec (antennaSliceVec pv j)`. -/
theorem mem_sharedVecFeasibleSet_iff_realFormVec {Nt K : ℕ} {Pt : ℝ} {pv : Fin (K * Nt) → ℂ} :
    pv ∈ sharedVecFeasibleSet Nt K Pt ↔
      ∀ j : Fin Nt,
        ∑ idx : Fin (2 * K), (realFormVec (antennaSliceVec pv j) idx) ^ 2 = Pt / (Nt : ℝ) := by
  rw [mem_sharedVecFeasibleSet_iff_isSharedFeasible, isSharedFeasible_iff_rowSum]
  refine forall_congr' fun j ↦ ?_; rw [normSq_realFormVec_eq]; rfl

/-- Cauchy–Schwarz upper bound on `\mathrm{Re}(p_{\mathrm{v}}^H \hat{q})` over
`sharedVecFeasibleSet Nt K Pt`. -/
theorem cauchy_schwarz_mm_bound {Nt K : ℕ} {Pt : ℝ} {pv : Fin (K * Nt) → ℂ}
    (hpv : pv ∈ sharedVecFeasibleSet Nt K Pt) (qhat : Fin (K * Nt) → ℂ) :
    RCLike.re (star pv ⬝ᵥ qhat) ≤
      Real.sqrt (Pt / (Nt : ℝ)) *
        ∑ j : Fin Nt, Real.sqrt (∑ k : Fin K, ‖antennaSliceVec qhat j k‖ ^ 2) := by
  rw [re_dotProduct_eq_sum_realFormVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hnorm_p := mem_sharedVecFeasibleSet_iff_realFormVec.mp hpv j
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (realFormVec (antennaSliceVec pv j)) (realFormVec (antennaSliceVec qhat j))
  rw [← dotProduct, hnorm_p, normSq_realFormVec_eq] at hcs
  have hPt_nn : 0 ≤ Pt / (Nt : ℝ) := by
    rw [← hnorm_p]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq_nn : 0 ≤ ∑ k : Fin K, ‖antennaSliceVec qhat j k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq :
      (realFormVec (antennaSliceVec pv j) ⬝ᵥ realFormVec (antennaSliceVec qhat j)) ^ 2 ≤
        (Real.sqrt (Pt / (Nt : ℝ)) *
          Real.sqrt (∑ k : Fin K, ‖antennaSliceVec qhat j k‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hPt_nn, Real.sq_sqrt hq_nn]; exact hcs
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Closed-form MM update `p_{\mathrm{v}}^{\star}`, normalizing each nonzero antenna slice to
`\sqrt{P_t / N_t}` and falling back to `\sqrt{P_t / N_t} e_0` on zero slices. -/
@[expose]
noncomputable def mmClosedFormUpdate (Nt K : ℕ) (Pt : ℝ)
    (qhat : Fin (K * Nt) → ℂ) : Fin (K * Nt) → ℂ :=
  fun idx ↦
    let kj := finProdFinEquiv.symm idx
    let qj := antennaSliceVec qhat kj.2
    if qj = 0 then
      if (kj.1 : ℕ) = 0 then ((Real.sqrt (Pt / (Nt : ℝ)) : ℝ) : ℂ) else 0
    else
      ((Real.sqrt (Pt / (Nt : ℝ)) / Real.sqrt (∑ k : Fin K, ‖qj k‖ ^ 2) : ℝ) : ℂ) * qj kj.1

/-- Definitional formula for `mmClosedFormUpdate`. -/
theorem mmClosedFormUpdate_def (Nt K : ℕ) (Pt : ℝ) (qhat : Fin (K * Nt) → ℂ) :
    mmClosedFormUpdate Nt K Pt qhat =
      fun idx ↦
        let kj := finProdFinEquiv.symm idx
        let qj := antennaSliceVec qhat kj.2
        if qj = 0 then
          if (kj.1 : ℕ) = 0 then ((Real.sqrt (Pt / (Nt : ℝ)) : ℝ) : ℂ) else 0
        else
          ((Real.sqrt (Pt / (Nt : ℝ)) / Real.sqrt (∑ k : Fin K, ‖qj k‖ ^ 2) : ℝ) : ℂ) *
            qj kj.1 := rfl

/-- Per-antenna slice of `mmClosedFormUpdate` on a zero slice `antennaSliceVec qhat j = 0`. -/
theorem antennaSliceVec_mmClosedFormUpdate_eq_zero {Nt K : ℕ} (Pt : ℝ)
    {qhat : Fin (K * Nt) → ℂ} {j : Fin Nt} (hq : antennaSliceVec qhat j = 0) :
    antennaSliceVec (mmClosedFormUpdate Nt K Pt qhat) j =
      fun k : Fin K ↦ if (k : ℕ) = 0 then ((Real.sqrt (Pt / (Nt : ℝ)) : ℝ) : ℂ) else 0 := by
  ext k; simp [antennaSliceVec_apply, mmClosedFormUpdate, hq]

/-- Per-antenna slice of `mmClosedFormUpdate` on a nonzero slice `antennaSliceVec qhat j ≠ 0`.
-/
theorem antennaSliceVec_mmClosedFormUpdate_ne_zero {Nt K : ℕ} (Pt : ℝ)
    {qhat : Fin (K * Nt) → ℂ} {j : Fin Nt} (hq : antennaSliceVec qhat j ≠ 0) :
    antennaSliceVec (mmClosedFormUpdate Nt K Pt qhat) j =
      ((Real.sqrt (Pt / (Nt : ℝ)) /
          Real.sqrt (∑ k : Fin K, ‖antennaSliceVec qhat j k‖ ^ 2) : ℝ) : ℂ) •
        antennaSliceVec qhat j := by
  ext k; simp [antennaSliceVec_apply, mmClosedFormUpdate, hq]

private theorem sum_normSq_pos_of_ne_zero {K : ℕ} {v : Fin K → ℂ} (hv : v ≠ 0) :
    0 < ∑ k : Fin K, ‖v k‖ ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  intro heq; apply hv; ext k
  have hk : ‖v k‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp heq.symm k (Finset.mem_univ k)
  simpa using sq_eq_zero_iff.mp hk

/-- For `0 < K` and `0 ≤ Pt`, `mmClosedFormUpdate Nt K Pt qhat` lies in
`sharedVecFeasibleSet Nt K Pt`. -/
theorem mmClosedFormUpdate_mem_sharedVecFeasibleSet {Nt K : ℕ} (hK : 0 < K) {Pt : ℝ}
    (hPt : 0 ≤ Pt) (qhat : Fin (K * Nt) → ℂ) :
    mmClosedFormUpdate Nt K Pt qhat ∈ sharedVecFeasibleSet Nt K Pt := by
  rw [mem_sharedVecFeasibleSet_iff_realFormVec]
  intro j; rw [normSq_realFormVec_eq]
  have hPt_nn : 0 ≤ Pt / (Nt : ℝ) := div_nonneg hPt (Nat.cast_nonneg Nt)
  by_cases hq : antennaSliceVec qhat j = 0
  · rw [antennaSliceVec_mmClosedFormUpdate_eq_zero Pt hq]
    let k₀ : Fin K := ⟨0, hK⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [k₀, ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hPt_nn]
    · intro k _ hk; have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hk0]
    · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
  · rw [antennaSliceVec_mmClosedFormUpdate_ne_zero Pt hq]
    have hsum_pos := sum_normSq_pos_of_ne_zero hq
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, ← Finset.mul_sum]
    rw [div_pow, Real.sq_sqrt hPt_nn, Real.sq_sqrt hsum_pos.le]; field_simp [hsum_pos.ne']

/-- Exact value of `\mathrm{Re}((p_{\mathrm{v}}^\star)^H \hat{q})` at `mmClosedFormUpdate`. -/
theorem re_dotProduct_mmClosedFormUpdate {Nt K : ℕ} (Pt : ℝ) (qhat : Fin (K * Nt) → ℂ) :
    RCLike.re (star (mmClosedFormUpdate Nt K Pt qhat) ⬝ᵥ qhat) =
      Real.sqrt (Pt / (Nt : ℝ)) *
        ∑ j : Fin Nt, Real.sqrt (∑ k : Fin K, ‖antennaSliceVec qhat j k‖ ^ 2) := by
  rw [re_dotProduct_eq_sum_realFormVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dotProduct_realFormVec]
  by_cases hq : antennaSliceVec qhat j = 0
  · rw [hq, dotProduct_zero, map_zero]; simp
  · rw [antennaSliceVec_mmClosedFormUpdate_ne_zero Pt hq]
    have hsum_pos := sum_normSq_pos_of_ne_zero hq
    have hsq_pos : 0 < Real.sqrt (∑ k : Fin K, ‖antennaSliceVec qhat j k‖ ^ 2) :=
      Real.sqrt_pos.mpr hsum_pos
    let c : ℝ := Real.sqrt (Pt / (Nt : ℝ)) /
      Real.sqrt (∑ k : Fin K, ‖antennaSliceVec qhat j k‖ ^ 2)
    have hdot :
        star ((c : ℂ) • antennaSliceVec qhat j) ⬝ᵥ antennaSliceVec qhat j =
          ((c * ∑ k : Fin K, ‖antennaSliceVec qhat j k‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hself : star (antennaSliceVec qhat j) ⬝ᵥ antennaSliceVec qhat j =
          ((∑ k : Fin K, ‖antennaSliceVec qhat j k‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hself, Complex.ofReal_mul]
    change (star ((c : ℂ) • antennaSliceVec qhat j) ⬝ᵥ antennaSliceVec qhat j).re =
      Real.sqrt (Pt / (Nt : ℝ)) * Real.sqrt (∑ k : Fin K, ‖antennaSliceVec qhat j k‖ ^ 2)
    rw [hdot, Complex.ofReal_re]
    dsimp only [c]
    nth_rw 2 [← Real.sq_sqrt hsum_pos.le]
    field_simp [hsq_pos.ne']

/-- Global optimality of `mmClosedFormUpdate` for maximizing
`p_{\mathrm{v}} \mapsto 2 \mathrm{Re}(p_{\mathrm{v}}^H \hat{q})` on
`sharedVecFeasibleSet Nt K Pt`. -/
theorem isMaxOn_mmClosedFormUpdate {Nt K : ℕ} (Pt : ℝ) (qhat : Fin (K * Nt) → ℂ) :
    IsMaxOn (fun pv ↦ 2 * RCLike.re (star pv ⬝ᵥ qhat)) (sharedVecFeasibleSet Nt K Pt)
      (mmClosedFormUpdate Nt K Pt qhat) := by
  intro pv hpv
  change 2 * RCLike.re (star pv ⬝ᵥ qhat) ≤
    2 * RCLike.re (star (mmClosedFormUpdate Nt K Pt qhat) ⬝ᵥ qhat)
  rw [re_dotProduct_mmClosedFormUpdate Pt]
  exact mul_le_mul_of_nonneg_left (cauchy_schwarz_mm_bound hpv qhat) (by norm_num)

/-- Global optimality of `mmClosedFormUpdate` for minimizing `sharedMajorant · pv₀` on
`sharedVecFeasibleSet Nt K Pt`. -/
theorem isMinOn_sharedMajorant_mmClosedFormUpdate {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K)
    (Pt : ℝ) (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (pv₀ : Fin (K * Nt) → ℂ) :
    IsMinOn (fun pv ↦ sharedMajorant hNt hK ρ μ w g hcheck a Pt pv pv₀)
      (sharedVecFeasibleSet Nt K Pt)
      (mmClosedFormUpdate Nt K Pt (mmLinearVec hNt hK ρ μ w g hcheck a Pt pv₀)) := by
  intro pv hpv
  change sharedMajorant hNt hK ρ μ w g hcheck a Pt
      (mmClosedFormUpdate Nt K Pt (mmLinearVec hNt hK ρ μ w g hcheck a Pt pv₀)) pv₀ ≤
    sharedMajorant hNt hK ρ μ w g hcheck a Pt pv pv₀
  rw [sharedMajorant_eq_sub_two_re_dotProduct, sharedMajorant_eq_sub_two_re_dotProduct]
  have hmax := isMaxOn_mmClosedFormUpdate Pt (mmLinearVec hNt hK ρ μ w g hcheck a Pt pv₀) hpv
  change 2 * RCLike.re (star pv ⬝ᵥ mmLinearVec hNt hK ρ μ w g hcheck a Pt pv₀) ≤
    2 * RCLike.re
      (star (mmClosedFormUpdate Nt K Pt (mmLinearVec hNt hK ρ μ w g hcheck a Pt pv₀)) ⬝ᵥ
        mmLinearVec hNt hK ρ μ w g hcheck a Pt pv₀) at hmax
  linarith

private theorem nonneg_Pt_of_mem_sharedVecFeasibleSet {Nt K : ℕ} (hNt : 0 < Nt) {Pt : ℝ}
    {pv : Fin (K * Nt) → ℂ} (hpv : pv ∈ sharedVecFeasibleSet Nt K Pt) : 0 ≤ Pt := by
  rw [← sum_normSq_eq_of_mem_sharedVecFeasibleSet hNt hpv]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact single-step MM descent inequality for `sharedQuadObj` under `mmClosedFormUpdate`. -/
theorem sharedQuadObj_mmClosedFormUpdate_le {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K)
    (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ)
    (a : Fin Nt → ℂ) {Pt : ℝ} {pv₀ : Fin (K * Nt) → ℂ}
    (hpv₀ : pv₀ ∈ sharedVecFeasibleSet Nt K Pt) :
    sharedQuadObj ρ μ w g hcheck a Pt
        (mmClosedFormUpdate Nt K Pt (mmLinearVec hNt hK ρ μ w g hcheck a Pt pv₀)) ≤
      sharedQuadObj ρ μ w g hcheck a Pt pv₀ := by
  have hPt := nonneg_Pt_of_mem_sharedVecFeasibleSet hNt hpv₀
  have hmem := mmClosedFormUpdate_mem_sharedVecFeasibleSet hK hPt
    (mmLinearVec hNt hK ρ μ w g hcheck a Pt pv₀)
  exact (isMajorizerOn_sharedMajorant hNt hK ρ μ w g hcheck a Pt).le_of_isMinOn hpv₀ hmem
    (isMinOn_sharedMajorant_mmClosedFormUpdate hNt hK Pt ρ μ w g hcheck a pv₀)

end MajorizationAndMM

/-! ### Two-loop WMMSE-MM algorithm and monotonicity -/

section Algorithm2

/-- Single inner MM step updating the vectorized precoder via `mmClosedFormUpdate`. -/
noncomputable def wmmseMmInnerStep {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) (pv : Fin (K * Nt) → ℂ) : Fin (K * Nt) → ℂ :=
  mmClosedFormUpdate Nt K Pt (mmLinearVec hNt hK ρ μ w g hcheck a Pt pv)

/-- Definitional formula for `wmmseMmInnerStep`. -/
theorem wmmseMmInnerStep_def {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) (pv : Fin (K * Nt) → ℂ) :
    wmmseMmInnerStep hNt hK ρ μ w g hcheck a Pt pv =
      mmClosedFormUpdate Nt K Pt (mmLinearVec hNt hK ρ μ w g hcheck a Pt pv) := by
  rw [wmmseMmInnerStep]

/-- `wmmseMmInnerStep` maps into `sharedVecFeasibleSet Nt K Pt` whenever `0 ≤ Pt`. -/
theorem wmmseMmInnerStep_mem_sharedVecFeasibleSet {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K)
    (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    {Pt : ℝ} (hPt : 0 ≤ Pt) (pv : Fin (K * Nt) → ℂ) :
    wmmseMmInnerStep hNt hK ρ μ w g hcheck a Pt pv ∈ sharedVecFeasibleSet Nt K Pt :=
  mmClosedFormUpdate_mem_sharedVecFeasibleSet hK hPt _

/-- Inner MM iterate sequence generated by repeatedly applying `wmmseMmInnerStep` from `pv₀`. -/
@[expose]
noncomputable def wmmseMmInnerIter {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) (pv₀ : Fin (K * Nt) → ℂ) : ℕ → Fin (K * Nt) → ℂ
  | 0 => pv₀
  | m + 1 =>
      wmmseMmInnerStep hNt hK ρ μ w g hcheck a Pt
        (wmmseMmInnerIter hNt hK ρ μ w g hcheck a Pt pv₀ m)

/-- Base case `m = 0` for `wmmseMmInnerIter`. -/
@[simp]
theorem wmmseMmInnerIter_zero {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) (pv₀ : Fin (K * Nt) → ℂ) :
    wmmseMmInnerIter hNt hK ρ μ w g hcheck a Pt pv₀ 0 = pv₀ := rfl

/-- Inductive step `m + 1` for `wmmseMmInnerIter`. -/
@[simp]
theorem wmmseMmInnerIter_succ {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    (Pt : ℝ) (pv₀ : Fin (K * Nt) → ℂ) (m : ℕ) :
    wmmseMmInnerIter hNt hK ρ μ w g hcheck a Pt pv₀ (m + 1) =
      wmmseMmInnerStep hNt hK ρ μ w g hcheck a Pt
        (wmmseMmInnerIter hNt hK ρ μ w g hcheck a Pt pv₀ m) := rfl

/-- Every inner MM iterate remains in `sharedVecFeasibleSet Nt K Pt`. -/
theorem wmmseMmInnerIter_mem_sharedVecFeasibleSet {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K)
    (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    {Pt : ℝ} {pv₀ : Fin (K * Nt) → ℂ} (hpv₀ : pv₀ ∈ sharedVecFeasibleSet Nt K Pt) (m : ℕ) :
    wmmseMmInnerIter hNt hK ρ μ w g hcheck a Pt pv₀ m ∈ sharedVecFeasibleSet Nt K Pt := by
  have hPt := nonneg_Pt_of_mem_sharedVecFeasibleSet hNt hpv₀
  induction m with
  | zero => exact hpv₀
  | succ m _ => exact wmmseMmInnerStep_mem_sharedVecFeasibleSet hNt hK ρ μ w g hcheck a hPt _

/-- Monotonicity (nonincreasing `sharedQuadObj`) along the inner MM iterate sequence. -/
theorem antitone_sharedQuadObj_wmmseMmInnerIter {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K)
    (ρ : ℝ) (μ w : Fin K → ℝ) (g : Fin K → ℂ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ)
    {Pt : ℝ} {pv₀ : Fin (K * Nt) → ℂ} (hpv₀ : pv₀ ∈ sharedVecFeasibleSet Nt K Pt) :
    Antitone (fun m : ℕ ↦
      sharedQuadObj ρ μ w g hcheck a Pt (wmmseMmInnerIter hNt hK ρ μ w g hcheck a Pt pv₀ m)) := by
  refine (isMajorizerOn_sharedMajorant hNt hK ρ μ w g hcheck a Pt).antitone_of_isMinOn
    (fun m ↦ wmmseMmInnerIter_mem_sharedVecFeasibleSet hNt hK ρ μ w g hcheck a hpv₀ m) ?_
  intro m; exact isMinOn_sharedMajorant_mmClosedFormUpdate hNt hK Pt ρ μ w g hcheck a _

/-- Single outer step of the WMMSE–MM algorithm: updates `(w, g)` via `sharedOptWeightLogb` and
`sharedMMSEEqualizer`, runs `innerSteps` inner MM steps, and reshapes back to matrix form. -/
noncomputable def wmmseMmOuterStep {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ : Fin K → ℝ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pt : ℝ)
    (innerSteps : ℕ) (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) : Matrix (Fin Nt) (Fin K) ℂ :=
  let w := sharedOptWeightLogb hcheck Pcheck
  let g := sharedMMSEEqualizer hcheck Pcheck
  matPrecoder (wmmseMmInnerIter hNt hK ρ μ w g hcheck a Pt (vecPrecoder Pcheck) innerSteps)

/-- Definitional formula for `wmmseMmOuterStep`. -/
theorem wmmseMmOuterStep_def {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ) (μ : Fin K → ℝ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pt : ℝ) (innerSteps : ℕ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) :
    wmmseMmOuterStep hNt hK ρ μ hcheck a Pt innerSteps Pcheck =
      matPrecoder (wmmseMmInnerIter hNt hK ρ μ (sharedOptWeightLogb hcheck Pcheck)
        (sharedMMSEEqualizer hcheck Pcheck) hcheck a Pt (vecPrecoder Pcheck) innerSteps) := by
  rw [wmmseMmOuterStep]

/-- `wmmseMmOuterStep` preserves shared-deployment feasibility `IsSharedFeasible`. -/
theorem isSharedFeasible_wmmseMmOuterStep {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ : Fin K → ℝ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) {Pt : ℝ}
    (innerSteps : ℕ) {Pcheck : Matrix (Fin Nt) (Fin K) ℂ}
    (hfeas : IsSharedFeasible Nt K Pt Pcheck) :
    IsSharedFeasible Nt K Pt (wmmseMmOuterStep hNt hK ρ μ hcheck a Pt innerSteps Pcheck) := by
  rw [wmmseMmOuterStep_def, ← mem_sharedVecFeasibleSet_iff_isSharedFeasible]
  exact wmmseMmInnerIter_mem_sharedVecFeasibleSet hNt hK ρ μ _ _ hcheck a
    (vecPrecoder_mem_sharedVecFeasibleSet_iff.mpr hfeas) innerSteps

private theorem eq_zero_of_isSharedFeasible_zero {Nt K : ℕ} {Pcheck : Matrix (Fin Nt) (Fin K) ℂ}
    (hfeas : IsSharedFeasible Nt K 0 Pcheck) : Pcheck = 0 := by
  have hrow := isSharedFeasible_iff_rowSum.mp hfeas
  ext i k
  have hi : ∑ k' : Fin K, ‖Pcheck i k'‖ ^ 2 = 0 := by simpa using hrow i
  have hik : ‖Pcheck i k‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi k (Finset.mem_univ k)
  simpa using sq_eq_zero_iff.mp hik

/-- Single outer step monotonicity: `sharedObjective` never decreases under `wmmseMmOuterStep`.
-/
theorem sharedObjective_le_wmmseMmOuterStep {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) {ρ : ℝ}
    {μ : Fin K → ℝ} (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k) (hcheck : Fin K → Fin Nt → ℂ)
    (a : Fin Nt → ℂ) {Pt : ℝ} (innerSteps : ℕ) {Pcheck : Matrix (Fin Nt) (Fin K) ℂ}
    (hfeas : IsSharedFeasible Nt K Pt Pcheck) :
    sharedObjective ρ μ hcheck a Pcheck ≤
      sharedObjective ρ μ hcheck a (wmmseMmOuterStep hNt hK ρ μ hcheck a Pt innerSteps Pcheck) := by
  have hpv₀ := vecPrecoder_mem_sharedVecFeasibleSet_iff.mpr hfeas
  have hPt := nonneg_Pt_of_mem_sharedVecFeasibleSet hNt hpv₀
  rcases hPt.eq_or_lt with rfl | hPt_pos
  · have hP0 := eq_zero_of_isSharedFeasible_zero hfeas
    have hP1 : wmmseMmOuterStep hNt hK ρ μ hcheck a 0 innerSteps Pcheck = 0 :=
      eq_zero_of_isSharedFeasible_zero
        (isSharedFeasible_wmmseMmOuterStep hNt hK ρ μ hcheck a innerSteps hfeas)
    rw [hP1, hP0]
  · set w := sharedOptWeightLogb hcheck Pcheck
    set g := sharedMMSEEqualizer hcheck Pcheck
    set pv₁ := wmmseMmInnerIter hNt hK ρ μ w g hcheck a Pt (vecPrecoder Pcheck) innerSteps
    set P₁ := matPrecoder pv₁
    have hpv₁ := wmmseMmInnerIter_mem_sharedVecFeasibleSet hNt hK ρ μ w g hcheck a hpv₀ innerSteps
    have hquad_le : sharedQuadObj ρ μ w g hcheck a Pt pv₁ ≤
        sharedQuadObj ρ μ w g hcheck a Pt (vecPrecoder Pcheck) :=
      antitone_sharedQuadObj_wmmseMmInnerIter hNt hK ρ μ w g hcheck a hpv₀
        (Nat.zero_le innerSteps)
    have hsub_le := sub_le_sub_right hquad_le (ρ * ∑ k : Fin K, μ k * Real.logb 2 (w k))
    rw [sharedQuadObj_eq_wmmseObj ρ μ w g hcheck a hNt hPt_pos hpv₁,
      sharedQuadObj_eq_wmmseObj ρ μ w g hcheck a hNt hPt_pos hpv₀,
      matPrecoder_vecPrecoder] at hsub_le
    have hlb := sharedWMMSEObj_ge hρ hμ hcheck a P₁ (sharedOptWeightLogb_pos hcheck Pcheck) g
    have hopt := sharedWMMSEObj_opt ρ μ hcheck a Pcheck
    change sharedWMMSEObj ρ μ hcheck a Pcheck w g = _ at hopt
    change sharedObjective ρ μ hcheck a Pcheck ≤ sharedObjective ρ μ hcheck a P₁
    linarith

/-- Outer iterate sequence of the two-loop WMMSE–MM algorithm starting from `P₀`. -/
@[expose]
noncomputable def wmmseMmOuterIter {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ : Fin K → ℝ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pt : ℝ)
    (innerSteps : ℕ) (P₀ : Matrix (Fin Nt) (Fin K) ℂ) : ℕ → Matrix (Fin Nt) (Fin K) ℂ
  | 0 => P₀
  | t + 1 =>
      wmmseMmOuterStep hNt hK ρ μ hcheck a Pt innerSteps
        (wmmseMmOuterIter hNt hK ρ μ hcheck a Pt innerSteps P₀ t)

/-- Base case `t = 0` for `wmmseMmOuterIter`. -/
@[simp]
theorem wmmseMmOuterIter_zero {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ) (μ : Fin K → ℝ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pt : ℝ) (innerSteps : ℕ)
    (P₀ : Matrix (Fin Nt) (Fin K) ℂ) :
    wmmseMmOuterIter hNt hK ρ μ hcheck a Pt innerSteps P₀ 0 = P₀ := rfl

/-- Inductive step `t + 1` for `wmmseMmOuterIter`. -/
@[simp]
theorem wmmseMmOuterIter_succ {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ) (μ : Fin K → ℝ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pt : ℝ) (innerSteps : ℕ)
    (P₀ : Matrix (Fin Nt) (Fin K) ℂ) (t : ℕ) :
    wmmseMmOuterIter hNt hK ρ μ hcheck a Pt innerSteps P₀ (t + 1) =
      wmmseMmOuterStep hNt hK ρ μ hcheck a Pt innerSteps
        (wmmseMmOuterIter hNt hK ρ μ hcheck a Pt innerSteps P₀ t) := rfl

/-- Every outer iterate of the two-loop WMMSE–MM algorithm satisfies `IsSharedFeasible Nt K Pt`.
-/
theorem isSharedFeasible_wmmseMmOuterIter {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) (ρ : ℝ)
    (μ : Fin K → ℝ) (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) {Pt : ℝ} (innerSteps : ℕ)
    {P₀ : Matrix (Fin Nt) (Fin K) ℂ} (hfeas : IsSharedFeasible Nt K Pt P₀) (t : ℕ) :
    IsSharedFeasible Nt K Pt (wmmseMmOuterIter hNt hK ρ μ hcheck a Pt innerSteps P₀ t) := by
  induction t with
  | zero => exact hfeas
  | succ t ih => exact isSharedFeasible_wmmseMmOuterStep hNt hK ρ μ hcheck a innerSteps ih

/-- Outer-loop step monotonicity: `sharedObjective` never decreases at any outer step `t ↦ t + 1`
of the WMMSE–MM algorithm. -/
theorem sharedObjective_wmmseMmOuterIter_le {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K) {ρ : ℝ}
    {μ : Fin K → ℝ} (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k) (hcheck : Fin K → Fin Nt → ℂ)
    (a : Fin Nt → ℂ) {Pt : ℝ} (innerSteps : ℕ) {P₀ : Matrix (Fin Nt) (Fin K) ℂ}
    (hfeas : IsSharedFeasible Nt K Pt P₀) (t : ℕ) :
    sharedObjective ρ μ hcheck a (wmmseMmOuterIter hNt hK ρ μ hcheck a Pt innerSteps P₀ t) ≤
      sharedObjective ρ μ hcheck a
        (wmmseMmOuterIter hNt hK ρ μ hcheck a Pt innerSteps P₀ (t + 1)) :=
  sharedObjective_le_wmmseMmOuterStep hNt hK hρ hμ hcheck a innerSteps
    (isSharedFeasible_wmmseMmOuterIter hNt hK ρ μ hcheck a innerSteps hfeas t)

/-- Full monotonicity of `sharedObjective` along the outer-loop sequence `wmmseMmOuterIter`. -/
theorem monotone_sharedObjective_wmmseMmOuterIter {Nt K : ℕ} (hNt : 0 < Nt) (hK : 0 < K)
    {ρ : ℝ} {μ : Fin K → ℝ} (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k) (hcheck : Fin K → Fin Nt → ℂ)
    (a : Fin Nt → ℂ) {Pt : ℝ} (innerSteps : ℕ) {P₀ : Matrix (Fin Nt) (Fin K) ℂ}
    (hfeas : IsSharedFeasible Nt K Pt P₀) :
    Monotone (fun t : ℕ ↦
      sharedObjective ρ μ hcheck a (wmmseMmOuterIter hNt hK ρ μ hcheck a Pt innerSteps P₀ t)) :=
  monotone_nat_of_le_succ
    (sharedObjective_wmmseMmOuterIter_le hNt hK hρ hμ hcheck a innerSteps hfeas)

end Algorithm2

end Papers.arxiv_2101_11957
