module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrui Qin, Wanchun Liu, Branka Vucetic,
   Yonghui Li, "Over-the-Air Computation via Broadband Channels", arXiv:2106.02243 (v1),
   https://arxiv.org/abs/2106.02243. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02243.SystemModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Complexity Reduction and One-Dimensional Signal Alignment

This module formalizes Section IV ("Computational Complexity Reduction", Eqs. (25)–(28) and
Remark 1) of `arXiv:2106.02243v1` under standard Lean axioms: Cauchy–Schwarz phase alignment on
$\mathbb{R}^2$, equivalence between the inner-product and norm-based computation MSE objectives,
lossless dimension reduction from $2M$ real variables to $M$ real variables via one-dimensional
real-axis alignment, and simultaneous dual-task orthogonal multiplexing.

## Main declarations

* `Papers.arxiv_2106_02243.vecNorm2`: Euclidean norm $|\mathbf{v}| = \sqrt{\mathbf{v}^\top
  \mathbf{v}}$ on $\mathbb{R}^2$, its compatibility with complex modulus
  (`vecNorm2_complexToRealVec`) and channel matrix multiplication
  (`vecNorm2_channelRealMatrix_mulVec`), the Cauchy–Schwarz inequality
  (`dotProduct_le_vecNorm2_mul`, `dotProduct_channelRealMatrix_mulVec_le`), the zero-angle equality
  condition (`dotProduct_channelRealMatrix_mulVec_eq_of_aligned`), and the norm-preserving
  phase-aligned transmit vector (`alignedTxVec`, `dotProduct_alignedTxVec_self`,
  `dotProduct_channelRealMatrix_alignedTxVec`).
* `Papers.arxiv_2106_02243.normSensorLoss`, `Papers.arxiv_2106_02243.cmseNorm`:
  norm-dependent per-sensor loss and real-number-operation (RNO) computation MSE, together with
  the sub-unity gain comparison (`normSensorLoss_le_sensorLoss_of_sum_le_one`), general scaling
  dominance (`exists_feasible_normSensorLoss_le_sensorLoss`), phase-aligned attainment
  (`sensorLoss_alignedSensorTx`, `cmse_alignedAllTx`), and equality of constrained infima
  (`sInf_normSensorLoss_le_sInf_sensorLoss`, `sInf_normSensorLoss_eq_sInf_sensorLoss`,
  `sInf_cmseNorm_eq_sInf_cmse`).
* `Papers.arxiv_2106_02243.alignedRxVec`, `Papers.arxiv_2106_02243.alignedTxFromScalar`,
  `Papers.arxiv_2106_02243.reducedCmse`: the one-dimensional real-axis alignment transformation
  zeroing the second (imaginary-axis) coordinate of both $\mathbf{g}_m$ and
  $\mathbf{H}_{km} \mathbf{b}_{km}$ (`channelRealMatrix_mulVec_alignedTxFromScalar`), reducing the
  $2M$-dimensional design problem to an $M$-dimensional real design problem without loss of
  optimality (`cmse_alignedRxVec_alignedTxFromScalar`,
  `cmse_alignedRxVec_alignedTxFromScalar_vecNorm2`, `sInf_reducedCmse_eq_sInf_cmse`).
* `Papers.arxiv_2106_02243.orthogonalRxVec`,
  `Papers.arxiv_2106_02243.orthogonalTxFromScalar`,
  `Papers.arxiv_2106_02243.dualTaskChannelSignal`: orthogonal dual-task multiplexing across the
  two real degrees of freedom of each complex frequency channel with zero inter-task cross-talk
  (`fcOutput_alignedRxVec_dualTaskChannelSignal`,
  `fcOutput_orthogonalRxVec_dualTaskChannelSignal`).

## Source correspondence

* Section IV, Eq. `\eqref{eq:equality}` and lines 376–383: `vecNorm2`,
  `dotProduct_le_vecNorm2_mul`, `dotProduct_channelRealMatrix_mulVec_le`,
  `dotProduct_channelRealMatrix_mulVec_eq_of_aligned`, `alignedTxVec`,
  `dotProduct_alignedTxVec_self`, `dotProduct_channelRealMatrix_alignedTxVec`.
* Section IV, Eqs. `\eqref{subs}` and `\eqref{eq:cmse_real}`, lines 384–397: `normSensorLoss`,
  `cmseNorm`, `normSensorLoss_le_sensorLoss_of_sum_le_one`,
  `exists_feasible_normSensorLoss_le_sensorLoss`, `sInf_normSensorLoss_le_sInf_sensorLoss`,
  `sInf_normSensorLoss_eq_sInf_sensorLoss`, `sInf_cmseNorm_eq_sInf_cmse`.
* Section IV, Eq. `\eqref{eq:real_conv}`, lines 398–413: `alignedRxVec`, `alignedTxFromScalar`,
  `channelRealMatrix_mulVec_alignedTxFromScalar`, `reducedCmse`,
  `cmse_alignedRxVec_alignedTxFromScalar`, `cmse_alignedRxVec_alignedTxFromScalar_vecNorm2`,
  `sInf_reducedCmse_eq_sInf_cmse`.
* Section IV, Remark 1 (`\label{remark1}`, lines 415–418): `orthogonalRxVec`,
  `orthogonalTxFromScalar`, `dualTaskChannelSignal`, `dualTaskChannelSignal_eq`,
  `fcOutput_alignedRxVec_dualTaskChannelSignal`,
  `fcOutput_orthogonalRxVec_dualTaskChannelSignal`.
-/

@[expose] public section

namespace Papers.arxiv_2106_02243

open Matrix BigOperators

/-! ### Two-Dimensional Euclidean Norm and Cauchy–Schwarz Phase Alignment -/

private theorem dotProduct_self_nonneg (v : Fin 2 → ℝ) : 0 ≤ dotProduct v v := by
  simp only [dotProduct, Fin.sum_univ_two]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Euclidean norm $|\mathbf{v}| = \sqrt{\mathbf{v}^\top \mathbf{v}}$ of a two-dimensional real
vector $\mathbf{v} \in \mathbb{R}^2$. -/
noncomputable def vecNorm2 (v : Fin 2 → ℝ) : ℝ := Real.sqrt (dotProduct v v)

/-- Unfolding lemma for `vecNorm2`. -/
theorem vecNorm2_def (v : Fin 2 → ℝ) : vecNorm2 v = Real.sqrt (dotProduct v v) := rfl

/-- The Euclidean norm `vecNorm2 v` is nonnegative. -/
theorem vecNorm2_nonneg (v : Fin 2 → ℝ) : 0 ≤ vecNorm2 v := Real.sqrt_nonneg _

/-- The square of `vecNorm2 v` equals the inner product $\mathbf{v}^\top \mathbf{v}$. -/
theorem sq_vecNorm2 (v : Fin 2 → ℝ) : (vecNorm2 v) ^ 2 = dotProduct v v :=
  Real.sq_sqrt (dotProduct_self_nonneg v)

/-- The Euclidean norm of the zero vector in $\mathbb{R}^2$ is $0$. -/
@[simp]
theorem vecNorm2_zero : vecNorm2 0 = 0 := by
  rw [vecNorm2_def, dotProduct_zero, Real.sqrt_zero]

/-- The Euclidean norm `vecNorm2 v` vanishes if and only if $\mathbf{v} = 0$. -/
theorem vecNorm2_eq_zero_iff (v : Fin 2 → ℝ) : vecNorm2 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : dotProduct v v = 0 := by rw [← sq_vecNorm2 v, h, sq, mul_zero]
    simp only [dotProduct, Fin.sum_univ_two] at hsq
    have h0 : v 0 * v 0 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
    have h1 : v 1 * v 1 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
    ext i
    fin_cases i
    · exact mul_self_eq_zero.mp h0
    · exact mul_self_eq_zero.mp h1
  · rintro rfl
    exact vecNorm2_zero

/-- Scaling a two-dimensional vector by $c \in \mathbb{R}$ scales `vecNorm2` by $|c|$. -/
theorem vecNorm2_smul (c : ℝ) (v : Fin 2 → ℝ) : vecNorm2 (c • v) = |c| * vecNorm2 v := by
  rw [vecNorm2_def, vecNorm2_def]
  have hdot : dotProduct (c • v) (c • v) = c ^ 2 * dotProduct v v := by
    simp [dotProduct, Fin.sum_univ_two]
    ring
  rw [hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Scaling a two-dimensional vector by a nonnegative scalar $c \ge 0$ scales `vecNorm2` by $c$. -/
theorem vecNorm2_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Fin 2 → ℝ) :
    vecNorm2 (c • v) = c * vecNorm2 v := by
  rw [vecNorm2_smul, abs_of_nonneg hc]

/-- The Euclidean norm of the two-dimensional real representation of a complex number $z$ equals
its complex modulus $|z|$. -/
theorem vecNorm2_complexToRealVec (z : ℂ) : vecNorm2 (complexToRealVec z) = ‖z‖ := by
  rw [vecNorm2_def, dotProduct_complexToRealVec_self, Complex.norm_def]

/-- Multiplication by `channelRealMatrix z` scales the Euclidean norm `vecNorm2` by $|z|$. -/
theorem vecNorm2_channelRealMatrix_mulVec (z : ℂ) (v : Fin 2 → ℝ) :
    vecNorm2 ((channelRealMatrix z).mulVec v) = ‖z‖ * vecNorm2 v := by
  rw [vecNorm2_def, dotProduct_channelRealMatrix_mulVec_self,
    Real.sqrt_mul (Complex.normSq_nonneg z), ← Complex.norm_def, ← vecNorm2_def]

/-- Multiplication by `(channelRealMatrix z)ᵀ` scales the Euclidean norm `vecNorm2` by $|z|$. -/
theorem vecNorm2_channelRealMatrix_transpose_mulVec (z : ℂ) (v : Fin 2 → ℝ) :
    vecNorm2 ((channelRealMatrix z)ᵀ.mulVec v) = ‖z‖ * vecNorm2 v := by
  rw [channelRealMatrix_transpose, vecNorm2_channelRealMatrix_mulVec, Complex.norm_conj]

/-- Cauchy–Schwarz inequality $\mathbf{u}^\top \mathbf{v} \le |\mathbf{u}| |\mathbf{v}|$ on
$\mathbb{R}^2$. -/
theorem dotProduct_le_vecNorm2_mul (u v : Fin 2 → ℝ) :
    dotProduct u v ≤ vecNorm2 u * vecNorm2 v := by
  have hlagrange : (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
    have hid : dotProduct u u * dotProduct v v - (dotProduct u v) ^ 2 =
        (u 0 * v 1 - u 1 * v 0) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two]
      ring
    linarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  have hsqrt := Real.sqrt_le_sqrt hlagrange
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (dotProduct_self_nonneg u)] at hsqrt
  exact le_trans (le_abs_self _) hsqrt

/-- Cauchy–Schwarz upper bound $\mathbf{g}_m^\top \mathbf{H}_{km} \mathbf{b}_{km} \le
|\mathbf{g}_m| |\mathbf{H}_{km} \mathbf{b}_{km}|$ for the per-frequency signal-alignment inner
product. -/
theorem dotProduct_channelRealMatrix_mulVec_le (gm : Fin 2 → ℝ) (hkm : ℂ) (bkm : Fin 2 → ℝ) :
    dotProduct gm ((channelRealMatrix hkm).mulVec bkm) ≤
      vecNorm2 gm * vecNorm2 ((channelRealMatrix hkm).mulVec bkm) :=
  dotProduct_le_vecNorm2_mul gm ((channelRealMatrix hkm).mulVec bkm)

/-- When $\mathbf{H}_{km} \mathbf{b}_{km} = c \mathbf{g}_m$ for some nonnegative scalar $c \ge 0$
(zero angle between $\mathbf{g}_m$ and $\mathbf{H}_{km} \mathbf{b}_{km}$), equality holds in the
Cauchy–Schwarz bound $\mathbf{g}_m^\top \mathbf{H}_{km} \mathbf{b}_{km} =
|\mathbf{g}_m| |\mathbf{H}_{km} \mathbf{b}_{km}|$. -/
theorem dotProduct_channelRealMatrix_mulVec_eq_of_aligned (gm : Fin 2 → ℝ) (hkm : ℂ)
    (bkm : Fin 2 → ℝ)
    (halign : ∃ c : ℝ, 0 ≤ c ∧ (channelRealMatrix hkm).mulVec bkm = c • gm) :
    dotProduct gm ((channelRealMatrix hkm).mulVec bkm) =
      vecNorm2 gm * vecNorm2 ((channelRealMatrix hkm).mulVec bkm) := by
  rcases halign with ⟨c, hc, hmul⟩
  rw [hmul, dotProduct_smul, smul_eq_mul, vecNorm2_smul_of_nonneg hc, ← sq_vecNorm2]
  ring

/-- Phase-aligned transmit scaling vector $\tilde{\mathbf{b}}_{km} \in \mathbb{R}^2$ that preserves
the Euclidean norm $|\tilde{\mathbf{b}}_{km}| = |\mathbf{b}_{km}|$ while aligning
$\mathbf{H}_{km} \tilde{\mathbf{b}}_{km}$ in the direction of $\mathbf{g}_m$. -/
noncomputable def alignedTxVec (gm : Fin 2 → ℝ) (hkm : ℂ) (bkm : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if hkm = 0 ∨ vecNorm2 gm = 0 then bkm
  else (vecNorm2 bkm / (‖hkm‖ * vecNorm2 gm)) • (channelRealMatrix hkm)ᵀ.mulVec gm

/-- Unfolding lemma for `alignedTxVec`. -/
theorem alignedTxVec_def (gm : Fin 2 → ℝ) (hkm : ℂ) (bkm : Fin 2 → ℝ) :
    alignedTxVec gm hkm bkm =
      if hkm = 0 ∨ vecNorm2 gm = 0 then bkm
      else (vecNorm2 bkm / (‖hkm‖ * vecNorm2 gm)) • (channelRealMatrix hkm)ᵀ.mulVec gm :=
  rfl

/-- Phase alignment via `alignedTxVec` preserves the squared Euclidean norm
$\tilde{\mathbf{b}}_{km}^\top \tilde{\mathbf{b}}_{km} = \mathbf{b}_{km}^\top \mathbf{b}_{km}$. -/
theorem dotProduct_alignedTxVec_self (gm : Fin 2 → ℝ) (hkm : ℂ) (bkm : Fin 2 → ℝ) :
    dotProduct (alignedTxVec gm hkm bkm) (alignedTxVec gm hkm bkm) =
      dotProduct bkm bkm := by
  rw [alignedTxVec_def]
  split_ifs with hzero
  · rfl
  · push Not at hzero
    rcases hzero with ⟨hh, hgm⟩
    have hnorm : ‖hkm‖ ≠ 0 := norm_ne_zero_iff.mpr hh
    let c : ℝ := vecNorm2 bkm / (‖hkm‖ * vecNorm2 gm)
    change dotProduct (c • (channelRealMatrix hkm)ᵀ.mulVec gm)
      (c • (channelRealMatrix hkm)ᵀ.mulVec gm) = dotProduct bkm bkm
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      channelRealMatrix_transpose, dotProduct_channelRealMatrix_mulVec_self,
      Complex.normSq_conj, ← Complex.sq_norm, ← sq_vecNorm2 gm, ← sq_vecNorm2 bkm]
    dsimp [c]
    field_simp [hnorm, hgm]

/-- Phase alignment via `alignedTxVec` preserves the Euclidean norm
$|\tilde{\mathbf{b}}_{km}| = |\mathbf{b}_{km}|$. -/
@[simp]
theorem vecNorm2_alignedTxVec (gm : Fin 2 → ℝ) (hkm : ℂ) (bkm : Fin 2 → ℝ) :
    vecNorm2 (alignedTxVec gm hkm bkm) = vecNorm2 bkm := by
  rw [vecNorm2_def, dotProduct_alignedTxVec_self, ← vecNorm2_def]

private theorem channelRealMatrix_mulVec_transpose_mulVec (z : ℂ) (v : Fin 2 → ℝ) :
    (channelRealMatrix z).mulVec ((channelRealMatrix z)ᵀ.mulVec v) =
      (‖z‖ ^ 2) • v := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply] <;>
    ring

/-- For any nonzero receive vector $\mathbf{g}_m \ne 0$, the channel output
$\mathbf{H}_{km} \tilde{\mathbf{b}}_{km}$ of `alignedTxVec` is a nonnegative scalar multiple of
$\mathbf{g}_m$ (zero angle). -/
theorem exists_nonneg_smul_channelRealMatrix_alignedTxVec (gm : Fin 2 → ℝ) (hkm : ℂ)
    (bkm : Fin 2 → ℝ) (hgm : gm ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ (channelRealMatrix hkm).mulVec (alignedTxVec gm hkm bkm) = c • gm := by
  rw [alignedTxVec_def]
  have hgm_norm : vecNorm2 gm ≠ 0 := mt (vecNorm2_eq_zero_iff gm).mp hgm
  split_ifs with hzero
  · rcases hzero with hh | hgn
    · refine ⟨0, le_rfl, ?_⟩
      ext i
      fin_cases i <;> simp [hh, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · exact False.elim (hgm_norm hgn)
  · refine ⟨‖hkm‖ * vecNorm2 bkm / vecNorm2 gm,
      div_nonneg (mul_nonneg (norm_nonneg hkm) (vecNorm2_nonneg bkm)) (vecNorm2_nonneg gm), ?_⟩
    push Not at hzero
    have hnorm : ‖hkm‖ ≠ 0 := norm_ne_zero_iff.mpr hzero.1
    rw [Matrix.mulVec_smul, channelRealMatrix_mulVec_transpose_mulVec, smul_smul]
    congr 1
    field_simp [hnorm]

/-- Phase alignment via `alignedTxVec` achieves exact equality in the Cauchy–Schwarz bound
$\mathbf{g}_m^\top \mathbf{H}_{km} \tilde{\mathbf{b}}_{km} =
|\mathbf{g}_m| |\mathbf{H}_{km} \mathbf{b}_{km}|$ for every $\mathbf{g}_m$, $h_{km}$, and
$\mathbf{b}_{km}$. -/
theorem dotProduct_channelRealMatrix_alignedTxVec (gm : Fin 2 → ℝ) (hkm : ℂ)
    (bkm : Fin 2 → ℝ) :
    dotProduct gm ((channelRealMatrix hkm).mulVec (alignedTxVec gm hkm bkm)) =
      vecNorm2 gm * vecNorm2 ((channelRealMatrix hkm).mulVec bkm) := by
  by_cases hgm : gm = 0
  · subst hgm
    simp [dotProduct, vecNorm2_zero]
  · have hex := exists_nonneg_smul_channelRealMatrix_alignedTxVec gm hkm bkm hgm
    have heq := dotProduct_channelRealMatrix_mulVec_eq_of_aligned gm hkm
      (alignedTxVec gm hkm bkm) hex
    rw [heq, vecNorm2_channelRealMatrix_mulVec, vecNorm2_alignedTxVec,
      ← vecNorm2_channelRealMatrix_mulVec]

/-! ### Norm-Based Sensor Loss and Equivalent RNO Computation MSE -/

/-- Norm-based per-sensor signal-alignment loss
$(\sum_{m=1}^M |\mathbf{g}_m| |\mathbf{H}_{km} \mathbf{b}_{km}| - 1)^2$. -/
noncomputable def normSensorLoss {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ) : ℝ :=
  (∑ m : Fin M, vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (bk m)) - 1) ^ 2

/-- Unfolding lemma for `normSensorLoss`. -/
theorem normSensorLoss_def {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ) :
    normSensorLoss h g k bk =
      (∑ m : Fin M,
        vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (bk m)) - 1) ^ 2 :=
  rfl

/-- The norm-based per-sensor loss `normSensorLoss` is always nonnegative. -/
theorem normSensorLoss_nonneg {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ) :
    0 ≤ normSensorLoss h g k bk :=
  sq_nonneg _

/-- Norm-based real-number-operation (RNO) computation MSE
$\mathrm{CMSE} = \sum_{k=1}^K (\sum_{m=1}^M |\mathbf{g}_m| |\mathbf{H}_{km} \mathbf{b}_{km}| - 1)^2
+ \frac{1}{2} \sigma^2 \sum_{m=1}^M |\mathbf{g}_m|^2$. -/
noncomputable def cmseNorm {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) : ℝ :=
  ∑ k : Fin K,
    (∑ m : Fin M, vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (b k m)) - 1) ^ 2 +
  (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, (vecNorm2 (g m)) ^ 2

/-- Unfolding lemma for `cmseNorm`. -/
theorem cmseNorm_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    cmseNorm h σ g b =
      ∑ k : Fin K,
        (∑ m : Fin M,
          vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (b k m)) - 1) ^ 2 +
      (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, (vecNorm2 (g m)) ^ 2 :=
  rfl

/-- Decomposition of `cmseNorm` into the sum of per-sensor losses `normSensorLoss` plus the
receiver noise power term. -/
theorem cmseNorm_eq_sum_normSensorLoss_add {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    cmseNorm h σ g b =
      ∑ k : Fin K, normSensorLoss h g k (b k) +
      (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, (vecNorm2 (g m)) ^ 2 :=
  rfl

/-- The norm-based RNO computation MSE `cmseNorm` is nonnegative. -/
theorem cmseNorm_nonneg {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    0 ≤ cmseNorm h σ g b := by
  rw [cmseNorm_eq_sum_normSensorLoss_add]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ normSensorLoss_nonneg h g k (b k)) ?_
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)

/-- In the sub-unity gain regime $\sum_{m=1}^M |\mathbf{g}_m| |\mathbf{H}_{km} \mathbf{b}_{km}|
\le 1$, the norm-based loss `normSensorLoss` is bounded above by `sensorLoss`. -/
theorem normSensorLoss_le_sensorLoss_of_sum_le_one {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ)
    (hsum : ∑ m : Fin M,
      vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (bk m)) ≤ 1) :
    normSensorLoss h g k bk ≤ sensorLoss h g k bk := by
  rw [normSensorLoss_def, sensorLoss_def]
  have hle :
      ∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (bk m)) ≤
        ∑ m : Fin M, vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (bk m)) :=
    Finset.sum_le_sum fun m _ ↦ dotProduct_channelRealMatrix_mulVec_le (g m) (h k m) (bk m)
  nlinarith

/-- For any feasible sensor transmit vector $\mathbf{b}_k$, there exists a (possibly scaled-down)
feasible transmit vector $\mathbf{b}_k'$ satisfying the sub-unity gain condition
$\sum_{m=1}^M |\mathbf{g}_m| |\mathbf{H}_{km} \mathbf{b}_{km}'| \le 1$ and achieving
`normSensorLoss h g k bk' ≤ sensorLoss h g k bk`. -/
theorem exists_feasible_normSensorLoss_le_sensorLoss {K M : ℕ} {P : ℝ}
    (h : Fin K → Fin M → ℂ) (g : Fin M → Fin 2 → ℝ) (k : Fin K)
    {bk : Fin M → Fin 2 → ℝ} (hbk : IsFeasibleSensorTx P bk) :
    ∃ bk' : Fin M → Fin 2 → ℝ,
      IsFeasibleSensorTx P bk' ∧
      ∑ m : Fin M, vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (bk' m)) ≤ 1 ∧
      normSensorLoss h g k bk' ≤ sensorLoss h g k bk := by
  let B : ℝ := ∑ m : Fin M, vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (bk m))
  by_cases hB : B ≤ 1
  · exact ⟨bk, hbk, hB, normSensorLoss_le_sensorLoss_of_sum_le_one h g k bk hB⟩
  · push Not at hB
    have hB_pos : 0 < B := lt_trans zero_lt_one hB
    have hB_ne : B ≠ 0 := ne_of_gt hB_pos
    let bk' : Fin M → Fin 2 → ℝ := fun m ↦ B⁻¹ • bk m
    have hpow : sensorPower bk' ≤ sensorPower bk := by
      rw [sensorPower_def, sensorPower_def]
      have hterm : ∀ m : Fin M,
          dotProduct (bk' m) (bk' m) = (B⁻¹) ^ 2 * dotProduct (bk m) (bk m) := by
        intro m
        dsimp [bk']
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hinv_le : (B⁻¹) ^ 2 ≤ 1 := by
        have h1 : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hB)
        have h0 : 0 ≤ B⁻¹ := inv_nonneg.mpr (le_of_lt hB_pos)
        nlinarith
      exact mul_le_of_le_one_left (sensorPower_nonneg bk) hinv_le
    have hfeas' : IsFeasibleSensorTx P bk' := by
      rw [isFeasibleSensorTx_iff] at hbk ⊢
      exact le_trans hpow hbk
    have hsum' :
        ∑ m : Fin M,
          vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (bk' m)) = 1 := by
      have hterm : ∀ m : Fin M,
          vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (bk' m)) =
            B⁻¹ * (vecNorm2 (g m) * vecNorm2 ((channelRealMatrix (h k m)).mulVec (bk m))) := by
        intro m
        dsimp [bk']
        rw [Matrix.mulVec_smul, vecNorm2_smul_of_nonneg (inv_nonneg.mpr (le_of_lt hB_pos))]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hB_ne
    refine ⟨bk', hfeas', le_of_eq hsum', ?_⟩
    rw [normSensorLoss_def, hsum', sub_self, sq, mul_zero]
    exact sensorLoss_nonneg h g k bk

/-- Per-sensor phase-aligned transmit vector family across all $M$ frequencies. -/
noncomputable def alignedSensorTx {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ) : Fin M → Fin 2 → ℝ :=
  fun m ↦ alignedTxVec (g m) (h k m) (bk m)

/-- Unfolding lemma for `alignedSensorTx`. -/
theorem alignedSensorTx_def {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ) :
    alignedSensorTx h g k bk = fun m ↦ alignedTxVec (g m) (h k m) (bk m) :=
  rfl

/-- Per-sensor phase alignment preserves total transmit power across the $M$ frequency channels. -/
@[simp]
theorem sensorPower_alignedSensorTx {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ) :
    sensorPower (alignedSensorTx h g k bk) = sensorPower bk := by
  rw [sensorPower_def, sensorPower_def, alignedSensorTx_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact dotProduct_alignedTxVec_self (g m) (h k m) (bk m)

/-- Per-sensor phase alignment preserves power-budget feasibility `IsFeasibleSensorTx P`. -/
theorem isFeasibleSensorTx_alignedSensorTx {K M : ℕ} (P : ℝ) (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ) :
    IsFeasibleSensorTx P (alignedSensorTx h g k bk) ↔ IsFeasibleSensorTx P bk := by
  rw [isFeasibleSensorTx_iff, isFeasibleSensorTx_iff, sensorPower_alignedSensorTx]

/-- Evaluating `sensorLoss` on the phase-aligned transmit vector `alignedSensorTx h g k bk`
attains `normSensorLoss h g k bk`. -/
theorem sensorLoss_alignedSensorTx {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ) :
    sensorLoss h g k (alignedSensorTx h g k bk) = normSensorLoss h g k bk := by
  rw [sensorLoss_def, normSensorLoss_def, alignedSensorTx_def]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact dotProduct_channelRealMatrix_alignedTxVec (g m) (h k m) (bk m)

/-- Joint phase-aligned transmit vector family across all $K$ sensors and $M$ frequencies. -/
noncomputable def alignedAllTx {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    Fin K → Fin M → Fin 2 → ℝ :=
  fun k ↦ alignedSensorTx h g k (b k)

/-- Unfolding lemma for `alignedAllTx`. -/
theorem alignedAllTx_def {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    alignedAllTx h g b = fun k ↦ alignedSensorTx h g k (b k) :=
  rfl

/-- Joint phase alignment preserves joint power-budget feasibility `IsFeasibleTx P`. -/
theorem isFeasibleTx_alignedAllTx {K M : ℕ} (P : ℝ) (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    IsFeasibleTx P (alignedAllTx h g b) ↔ IsFeasibleTx P b := by
  simp [isFeasibleTx_iff, alignedAllTx_def]

/-- Evaluating `cmse` on the joint phase-aligned transmit family `alignedAllTx h g b` attains the
norm-based RNO computation MSE `cmseNorm h σ g b`. -/
theorem cmse_alignedAllTx {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    cmse h σ g (alignedAllTx h g b) = cmseNorm h σ g b := by
  rw [cmse_eq_sum_sensorLoss_add, cmseNorm_eq_sum_normSensorLoss_add, alignedAllTx_def]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact sensorLoss_alignedSensorTx h g k (b k)
  · congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact (sq_vecNorm2 (g m)).symm

/-- For any nonnegative power budget $P \ge 0$, the minimum norm-based per-sensor loss over
feasible transmit vectors is at most the minimum inner-product per-sensor loss. -/
theorem sInf_normSensorLoss_le_sInf_sensorLoss {K M : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (h : Fin K → Fin M → ℂ) (g : Fin M → Fin 2 → ℝ) (k : Fin K) :
    sInf (normSensorLoss h g k '' {bk | IsFeasibleSensorTx P bk}) ≤
      sInf (sensorLoss h g k '' {bk | IsFeasibleSensorTx P bk}) := by
  have hzero_feas : IsFeasibleSensorTx P (0 : Fin M → Fin 2 → ℝ) := by
    rw [isFeasibleSensorTx_iff, sensorPower_def]
    simp [hP]
  have hne : (sensorLoss h g k '' {bk | IsFeasibleSensorTx P bk}).Nonempty :=
    ⟨sensorLoss h g k 0, 0, hzero_feas, rfl⟩
  have hbdd : BddBelow (normSensorLoss h g k '' {bk | IsFeasibleSensorTx P bk}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨bk, _, rfl⟩
    exact normSensorLoss_nonneg h g k bk
  refine le_csInf hne ?_
  rintro _ ⟨bk, hbk, rfl⟩
  rcases exists_feasible_normSensorLoss_le_sensorLoss h g k hbk with ⟨bk', hbk', _, hle⟩
  exact le_trans (csInf_le hbdd ⟨bk', hbk', rfl⟩) hle

/-- By phase alignment, the minimum norm-based per-sensor loss over feasible transmit vectors
equals the minimum inner-product per-sensor loss for any power budget $P \ge 0$. -/
theorem sInf_normSensorLoss_eq_sInf_sensorLoss {K M : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (h : Fin K → Fin M → ℂ) (g : Fin M → Fin 2 → ℝ) (k : Fin K) :
    sInf (normSensorLoss h g k '' {bk | IsFeasibleSensorTx P bk}) =
      sInf (sensorLoss h g k '' {bk | IsFeasibleSensorTx P bk}) := by
  refine le_antisymm (sInf_normSensorLoss_le_sInf_sensorLoss hP h g k) ?_
  have hzero_feas : IsFeasibleSensorTx P (0 : Fin M → Fin 2 → ℝ) := by
    rw [isFeasibleSensorTx_iff, sensorPower_def]
    simp [hP]
  have hne : (normSensorLoss h g k '' {bk | IsFeasibleSensorTx P bk}).Nonempty :=
    ⟨normSensorLoss h g k 0, 0, hzero_feas, rfl⟩
  have hbdd : BddBelow (sensorLoss h g k '' {bk | IsFeasibleSensorTx P bk}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨bk, _, rfl⟩
    exact sensorLoss_nonneg h g k bk
  refine le_csInf hne ?_
  rintro _ ⟨bk, hbk, rfl⟩
  rw [← sensorLoss_alignedSensorTx h g k bk]
  exact csInf_le hbdd ⟨alignedSensorTx h g k bk,
    (isFeasibleSensorTx_alignedSensorTx P h g k bk).mpr hbk, rfl⟩

/-- For any nonnegative power budget $P \ge 0$, the joint infimum of the norm-based RNO objective
`cmseNorm` over all receive vectors $\mathbf{g}$ and feasible transmit families $\mathbf{b}$ equals
the joint infimum of `cmse`. -/
theorem sInf_cmseNorm_eq_sInf_cmse {K M : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (h : Fin K → Fin M → ℂ) (σ : ℝ) :
    sInf {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmseNorm h σ g b} =
      sInf {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmse h σ g b} := by
  have hzero_feas : IsFeasibleTx P (0 : Fin K → Fin M → Fin 2 → ℝ) := by
    intro k
    rw [isFeasibleSensorTx_iff, sensorPower_def]
    simp [hP]
  have hne_cmse : {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmse h σ g b}.Nonempty :=
    ⟨cmse h σ 0 0, 0, 0, hzero_feas, rfl⟩
  have hne_norm : {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmseNorm h σ g b}.Nonempty :=
    ⟨cmseNorm h σ 0 0, 0, 0, hzero_feas, rfl⟩
  have hbdd_cmse : BddBelow {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmse h σ g b} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, b, _, rfl⟩
    exact cmse_nonneg h σ g b
  have hbdd_norm : BddBelow {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmseNorm h σ g b} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, b, _, rfl⟩
    exact cmseNorm_nonneg h σ g b
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_cmse ?_
    rintro _ ⟨g, b, hb, rfl⟩
    choose b' hb'_feas _ hb'_le using fun k ↦
      exists_feasible_normSensorLoss_le_sensorLoss h g k (hb k)
    have hle : cmseNorm h σ g b' ≤ cmse h σ g b := by
      rw [cmseNorm_eq_sum_normSensorLoss_add, cmse_eq_sum_sensorLoss_add]
      have hnoise :
          ∑ m : Fin M, (vecNorm2 (g m)) ^ 2 = ∑ m : Fin M, dotProduct (g m) (g m) :=
        Finset.sum_congr rfl fun m _ ↦ sq_vecNorm2 (g m)
      rw [hnoise]
      exact add_le_add (Finset.sum_le_sum fun k _ ↦ hb'_le k) le_rfl
    exact le_trans (csInf_le hbdd_norm ⟨g, b', hb'_feas, rfl⟩) hle
  · refine le_csInf hne_norm ?_
    rintro _ ⟨g, b, hb, rfl⟩
    rw [← cmse_alignedAllTx h σ g b]
    exact csInf_le hbdd_cmse
      ⟨g, alignedAllTx h g b, (isFeasibleTx_alignedAllTx P h g b).mpr hb, rfl⟩

/-! ### One-Dimensional Signal Alignment Transformation and Dimension Reduction -/

/-- One-dimensional aligned receive scaling vector $\mathbf{g}_m = [g_m, 0]^\top \in \mathbb{R}^2$
whose second coordinate vanishes. -/
def alignedRxVec (gm : ℝ) : Fin 2 → ℝ := ![gm, 0]

/-- Unfolding lemma for `alignedRxVec`. -/
theorem alignedRxVec_def (gm : ℝ) : alignedRxVec gm = ![gm, 0] := rfl

/-- First coordinate of `alignedRxVec`. -/
@[simp, grind =]
theorem alignedRxVec_apply_zero (gm : ℝ) : alignedRxVec gm 0 = gm := rfl

/-- Second coordinate of `alignedRxVec`, which is identically zero. -/
@[simp, grind =]
theorem alignedRxVec_apply_one (gm : ℝ) : alignedRxVec gm 1 = 0 := rfl

/-- Squared Euclidean norm of `alignedRxVec gm`. -/
theorem dotProduct_alignedRxVec_self (gm : ℝ) :
    dotProduct (alignedRxVec gm) (alignedRxVec gm) = gm ^ 2 := by
  simp [dotProduct, Fin.sum_univ_two, sq]

/-- Euclidean norm of `alignedRxVec gm`. -/
theorem vecNorm2_alignedRxVec (gm : ℝ) : vecNorm2 (alignedRxVec gm) = |gm| := by
  rw [vecNorm2_def, dotProduct_alignedRxVec_self, Real.sqrt_sq_eq_abs]

/-- One-dimensional phase-aligned transmit scaling vector
$\mathbf{b}_{km} = \frac{1}{|h_{km}|} \mathbf{H}_{km}^\top [b'_{km}, 0]^\top$ mapping a real scalar
$b'_{km} \in \mathbb{R}$ to $\mathbb{R}^2$. -/
noncomputable def alignedTxFromScalar (hkm : ℂ) (b' : ℝ) : Fin 2 → ℝ :=
  (‖hkm‖⁻¹) • (channelRealMatrix hkm)ᵀ.mulVec ![b', 0]

/-- Unfolding lemma for `alignedTxFromScalar`. -/
theorem alignedTxFromScalar_def (hkm : ℂ) (b' : ℝ) :
    alignedTxFromScalar hkm b' =
      (‖hkm‖⁻¹) • (channelRealMatrix hkm)ᵀ.mulVec ![b', 0] := rfl

/-- Applying the channel matrix $\mathbf{H}_{km}$ to `alignedTxFromScalar hkm b'` produces
$[|h_{km}| b'_{km}, 0]^\top$, whose imaginary-axis component is identically zero for every
$h_{km} \in \mathbb{C}$. -/
theorem channelRealMatrix_mulVec_alignedTxFromScalar (hkm : ℂ) (b' : ℝ) :
    (channelRealMatrix hkm).mulVec (alignedTxFromScalar hkm b') = ![‖hkm‖ * b', 0] := by
  rw [alignedTxFromScalar_def, Matrix.mulVec_smul, channelRealMatrix_mulVec_transpose_mulVec,
    smul_smul]
  have hcancel : ‖hkm‖⁻¹ * ‖hkm‖ ^ 2 = ‖hkm‖ := by
    by_cases h0 : ‖hkm‖ = 0
    · simp [h0]
    · field_simp [h0]
  rw [hcancel]
  ext i
  fin_cases i <;> simp

/-- First (real-axis) coordinate of $\mathbf{H}_{km} \mathbf{b}_{km}$ under `alignedTxFromScalar`.
-/
@[simp, grind =]
theorem channelRealMatrix_mulVec_alignedTxFromScalar_apply_zero (hkm : ℂ) (b' : ℝ) :
    (channelRealMatrix hkm).mulVec (alignedTxFromScalar hkm b') 0 = ‖hkm‖ * b' := by
  rw [channelRealMatrix_mulVec_alignedTxFromScalar]
  rfl

/-- Second (imaginary-axis) coordinate of $\mathbf{H}_{km} \mathbf{b}_{km}$ under
`alignedTxFromScalar`, which is identically zero. -/
@[simp, grind =]
theorem channelRealMatrix_mulVec_alignedTxFromScalar_apply_one (hkm : ℂ) (b' : ℝ) :
    (channelRealMatrix hkm).mulVec (alignedTxFromScalar hkm b') 1 = 0 := by
  rw [channelRealMatrix_mulVec_alignedTxFromScalar]
  rfl

/-- Under the one-dimensional alignment transformation, the per-frequency signal product
$\mathbf{g}_m^\top \mathbf{H}_{km} \mathbf{b}_{km}$ reduces to the scalar product
$g_m |h_{km}| b'_{km}$. -/
theorem dotProduct_alignedRxVec_channelRealMatrix_alignedTxFromScalar
    (gm : ℝ) (hkm : ℂ) (b' : ℝ) :
    dotProduct (alignedRxVec gm)
        ((channelRealMatrix hkm).mulVec (alignedTxFromScalar hkm b')) =
      gm * (‖hkm‖ * b') := by
  rw [channelRealMatrix_mulVec_alignedTxFromScalar]
  simp [dotProduct, Fin.sum_univ_two]

/-- For a nonzero channel coefficient $h_{km} \ne 0$, the squared Euclidean norm of
`alignedTxFromScalar hkm b'` equals $(b'_{km})^2$. -/
theorem dotProduct_alignedTxFromScalar_self {hkm : ℂ} (hh : hkm ≠ 0) (b' : ℝ) :
    dotProduct (alignedTxFromScalar hkm b') (alignedTxFromScalar hkm b') = b' ^ 2 := by
  have hnorm : ‖hkm‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  rw [alignedTxFromScalar_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    channelRealMatrix_transpose, dotProduct_channelRealMatrix_mulVec_self, Complex.normSq_conj,
    ← Complex.sq_norm]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero]
  field_simp [hnorm]

/-- For every channel coefficient $h_{km} \in \mathbb{C}$, the squared Euclidean norm of
`alignedTxFromScalar hkm b'` is at most $(b'_{km})^2$. -/
theorem dotProduct_alignedTxFromScalar_self_le (hkm : ℂ) (b' : ℝ) :
    dotProduct (alignedTxFromScalar hkm b') (alignedTxFromScalar hkm b') ≤ b' ^ 2 := by
  by_cases hh : hkm = 0
  · subst hh
    simp [alignedTxFromScalar_def, dotProduct, sq_nonneg]
  · exact le_of_eq (dotProduct_alignedTxFromScalar_self hh b')

/-- Reduced $M$-dimensional real computation MSE
$\sum_{k=1}^K (\sum_{m=1}^M g_m |h_{km}| b'_{km} - 1)^2 + \frac{1}{2} \sigma^2 \sum_{m=1}^M g_m^2$
after eliminating the zero second coordinates of $\mathbf{g}_m$ and
$\mathbf{H}_{km} \mathbf{b}_{km}$. -/
noncomputable def reducedCmse {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → ℝ) (b' : Fin K → Fin M → ℝ) : ℝ :=
  ∑ k : Fin K, (∑ m : Fin M, g m * (‖h k m‖ * b' k m) - 1) ^ 2 +
  (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, (g m) ^ 2

/-- Unfolding lemma for `reducedCmse`. -/
theorem reducedCmse_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → ℝ) (b' : Fin K → Fin M → ℝ) :
    reducedCmse h σ g b' =
      ∑ k : Fin K, (∑ m : Fin M, g m * (‖h k m‖ * b' k m) - 1) ^ 2 +
      (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, (g m) ^ 2 := rfl

/-- Evaluating the full $2M$-dimensional computation MSE `cmse` on the one-dimensional aligned
vectors `alignedRxVec` and `alignedTxFromScalar` yields `reducedCmse`. -/
theorem cmse_alignedRxVec_alignedTxFromScalar {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → ℝ) (b' : Fin K → Fin M → ℝ) :
    cmse h σ (fun m ↦ alignedRxVec (g m))
        (fun k m ↦ alignedTxFromScalar (h k m) (b' k m)) =
      reducedCmse h σ g b' := by
  rw [cmse_def, reducedCmse_def]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    exact Finset.sum_congr rfl fun m _ ↦
      dotProduct_alignedRxVec_channelRealMatrix_alignedTxFromScalar (g m) (h k m) (b' k m)
  · congr 1
    exact Finset.sum_congr rfl fun m _ ↦ dotProduct_alignedRxVec_self (g m)

/-- Setting $g_m = |\mathbf{g}_m|$ and $b'_{km} = |\mathbf{b}_{km}|$ in `reducedCmse` exactly
reproduces `cmseNorm`. -/
theorem reducedCmse_vecNorm2_eq_cmseNorm {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    reducedCmse h σ (fun m ↦ vecNorm2 (g m)) (fun k m ↦ vecNorm2 (b k m)) =
      cmseNorm h σ g b := by
  rw [reducedCmse_def, cmseNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [vecNorm2_channelRealMatrix_mulVec]

/-- Replacing a feasible $2M$-dimensional transmit scaling family $\mathbf{b}$ by the
one-dimensional aligned family `alignedTxFromScalar (h k m) (vecNorm2 (b k m))` preserves joint
power-budget feasibility `IsFeasibleTx P`. -/
theorem isFeasibleTx_alignedTxFromScalar_vecNorm2 {K M : ℕ} {P : ℝ}
    (h : Fin K → Fin M → ℂ) {b : Fin K → Fin M → Fin 2 → ℝ} (hb : IsFeasibleTx P b) :
    IsFeasibleTx P (fun k m ↦ alignedTxFromScalar (h k m) (vecNorm2 (b k m))) := by
  intro k
  rw [isFeasibleSensorTx_iff, sensorPower_def]
  have hle :
      ∑ m : Fin M,
        dotProduct (alignedTxFromScalar (h k m) (vecNorm2 (b k m)))
          (alignedTxFromScalar (h k m) (vecNorm2 (b k m))) ≤
      sensorPower (b k) := by
    rw [sensorPower_def]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    refine le_trans (dotProduct_alignedTxFromScalar_self_le (h k m) (vecNorm2 (b k m))) ?_
    rw [sq_vecNorm2]
  exact le_trans hle ((isFeasibleSensorTx_iff P (b k)).mp (hb k))

/-- Lossless optimality reduction: for any $2M$-dimensional design $(\mathbf{g}, \mathbf{b})$, the
one-dimensional aligned design with $g_m = |\mathbf{g}_m|$ and $b'_{km} = |\mathbf{b}_{km}|$
achieves `cmse` equal to `cmseNorm h σ g b`. -/
theorem cmse_alignedRxVec_alignedTxFromScalar_vecNorm2 {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (σ : ℝ) (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    cmse h σ (fun m ↦ alignedRxVec (vecNorm2 (g m)))
        (fun k m ↦ alignedTxFromScalar (h k m) (vecNorm2 (b k m))) =
      cmseNorm h σ g b := by
  rw [cmse_alignedRxVec_alignedTxFromScalar, reducedCmse_vecNorm2_eq_cmseNorm]

/-- The reduced $M$-dimensional computation MSE `reducedCmse` is always nonnegative. -/
theorem reducedCmse_nonneg {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → ℝ) (b' : Fin K → Fin M → ℝ) :
    0 ≤ reducedCmse h σ g b' := by
  rw [reducedCmse_def]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ sq_nonneg _))

/-- Lossless $2M \to M$ dimension reduction: for any power budget $P \ge 0$, the optimal (infimum)
computation MSE of the reduced $M$-dimensional real design problem equals the optimal (infimum)
computation MSE of the full $2M$-dimensional AirComp problem. -/
theorem sInf_reducedCmse_eq_sInf_cmse {K M : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (h : Fin K → Fin M → ℂ) (σ : ℝ) :
    sInf {v : ℝ | ∃ (g : Fin M → ℝ) (b' : Fin K → Fin M → ℝ),
        (∀ k : Fin K, ∑ m : Fin M, (b' k m) ^ 2 ≤ P) ∧ v = reducedCmse h σ g b'} =
      sInf {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmse h σ g b} := by
  have hzero_red : ∀ k : Fin K, ∑ m : Fin M, ((0 : Fin K → Fin M → ℝ) k m) ^ 2 ≤ P := by
    intro k
    simp [hP]
  have hzero_full : IsFeasibleTx P (0 : Fin K → Fin M → Fin 2 → ℝ) := by
    intro k
    rw [isFeasibleSensorTx_iff, sensorPower_def]
    simp [hP]
  have hne_red :
      {v : ℝ | ∃ (g : Fin M → ℝ) (b' : Fin K → Fin M → ℝ),
        (∀ k : Fin K, ∑ m : Fin M, (b' k m) ^ 2 ≤ P) ∧ v = reducedCmse h σ g b'}.Nonempty :=
    ⟨reducedCmse h σ 0 0, 0, 0, hzero_red, rfl⟩
  have hne_norm : {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmseNorm h σ g b}.Nonempty :=
    ⟨cmseNorm h σ 0 0, 0, 0, hzero_full, rfl⟩
  have hbdd_red :
      BddBelow {v : ℝ | ∃ (g : Fin M → ℝ) (b' : Fin K → Fin M → ℝ),
        (∀ k : Fin K, ∑ m : Fin M, (b' k m) ^ 2 ≤ P) ∧ v = reducedCmse h σ g b'} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, b', _, rfl⟩
    exact reducedCmse_nonneg h σ g b'
  have hbdd_full : BddBelow {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmse h σ g b} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, b, _, rfl⟩
    exact cmse_nonneg h σ g b
  refine le_antisymm ?_ ?_
  · rw [← sInf_cmseNorm_eq_sInf_cmse hP h σ]
    refine le_csInf hne_norm ?_
    rintro _ ⟨g, b, hb, rfl⟩
    have hb'_feas : ∀ k : Fin K, ∑ m : Fin M, (vecNorm2 (b k m)) ^ 2 ≤ P := by
      intro k
      have hsum : ∑ m : Fin M, (vecNorm2 (b k m)) ^ 2 = sensorPower (b k) := by
        rw [sensorPower_def]
        exact Finset.sum_congr rfl fun m _ ↦ sq_vecNorm2 (b k m)
      rw [hsum]
      exact (isFeasibleSensorTx_iff P (b k)).mp (hb k)
    rw [← reducedCmse_vecNorm2_eq_cmseNorm h σ g b]
    exact csInf_le hbdd_red ⟨fun m ↦ vecNorm2 (g m), fun k m ↦ vecNorm2 (b k m), hb'_feas, rfl⟩
  · refine le_csInf hne_red ?_
    rintro _ ⟨g, b', hb', rfl⟩
    have hb_feas : IsFeasibleTx P (fun k m ↦ alignedTxFromScalar (h k m) (b' k m)) := by
      intro k
      rw [isFeasibleSensorTx_iff, sensorPower_def]
      exact le_trans (Finset.sum_le_sum fun m _ ↦
        dotProduct_alignedTxFromScalar_self_le (h k m) (b' k m)) (hb' k)
    rw [← cmse_alignedRxVec_alignedTxFromScalar h σ g b']
    exact csInf_le hbdd_full
      ⟨fun m ↦ alignedRxVec (g m), fun k m ↦ alignedTxFromScalar (h k m) (b' k m), hb_feas, rfl⟩

/-! ### Simultaneous Dual-Task Orthogonal Multiplexing -/

/-- Orthogonal second-coordinate receive scaling vector $[0, g_m]^\top \in \mathbb{R}^2$ used to
extract a second simultaneous AirComp task from the imaginary-axis component of each frequency
channel. -/
def orthogonalRxVec (gm : ℝ) : Fin 2 → ℝ := ![0, gm]

/-- Unfolding lemma for `orthogonalRxVec`. -/
theorem orthogonalRxVec_def (gm : ℝ) : orthogonalRxVec gm = ![0, gm] := rfl

/-- First coordinate of `orthogonalRxVec`, which is identically zero. -/
@[simp, grind =]
theorem orthogonalRxVec_apply_zero (gm : ℝ) : orthogonalRxVec gm 0 = 0 := rfl

/-- Second coordinate of `orthogonalRxVec`. -/
@[simp, grind =]
theorem orthogonalRxVec_apply_one (gm : ℝ) : orthogonalRxVec gm 1 = gm := rfl

/-- Orthogonal second-coordinate phase-aligned transmit scaling vector
$\frac{1}{|h_{km}|} \mathbf{H}_{km}^\top [0, b'_{km}]^\top$ aligning a second simultaneous AirComp
task onto the imaginary-axis component of frequency channel $m$. -/
noncomputable def orthogonalTxFromScalar (hkm : ℂ) (b' : ℝ) : Fin 2 → ℝ :=
  (‖hkm‖⁻¹) • (channelRealMatrix hkm)ᵀ.mulVec ![0, b']

/-- Unfolding lemma for `orthogonalTxFromScalar`. -/
theorem orthogonalTxFromScalar_def (hkm : ℂ) (b' : ℝ) :
    orthogonalTxFromScalar hkm b' =
      (‖hkm‖⁻¹) • (channelRealMatrix hkm)ᵀ.mulVec ![0, b'] := rfl

/-- Applying the channel matrix $\mathbf{H}_{km}$ to `orthogonalTxFromScalar hkm b'` produces
$[0, |h_{km}| b'_{km}]^\top$, aligning the signal onto the second coordinate with zero first
coordinate. -/
theorem channelRealMatrix_mulVec_orthogonalTxFromScalar (hkm : ℂ) (b' : ℝ) :
    (channelRealMatrix hkm).mulVec (orthogonalTxFromScalar hkm b') = ![0, ‖hkm‖ * b'] := by
  rw [orthogonalTxFromScalar_def, Matrix.mulVec_smul, channelRealMatrix_mulVec_transpose_mulVec,
    smul_smul]
  have hcancel : ‖hkm‖⁻¹ * ‖hkm‖ ^ 2 = ‖hkm‖ := by
    by_cases h0 : ‖hkm‖ = 0
    · simp [h0]
    · field_simp [h0]
  rw [hcancel]
  ext i
  fin_cases i <;> simp

/-- The real-axis aligned transmit vector `alignedTxFromScalar hkm b₁'` and imaginary-axis aligned
transmit vector `orthogonalTxFromScalar hkm b₂'` are mutually orthogonal in $\mathbb{R}^2$. -/
theorem dotProduct_alignedTxFromScalar_orthogonalTxFromScalar (hkm : ℂ) (b₁' b₂' : ℝ) :
    dotProduct (alignedTxFromScalar hkm b₁') (orthogonalTxFromScalar hkm b₂') = 0 := by
  rw [alignedTxFromScalar_def, orthogonalTxFromScalar_def, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, channelRealMatrix_transpose, dotProduct_channelRealMatrix_mulVec]
  simp [dotProduct, Fin.sum_univ_two]

/-- Superimposed two-dimensional received signal at frequency channel $m$ when the $K$ sensors
simultaneously perform two independent AirComp tasks $x_1$ and $x_2$ aligned onto the first and
second coordinates of each frequency channel. -/
noncomputable def dualTaskChannelSignal {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (b₁ b₂ : Fin K → Fin M → ℝ) (x₁ x₂ : Fin K → ℝ) (n : Fin M → Fin 2 → ℝ)
    (m : Fin M) : Fin 2 → ℝ :=
  ∑ k : Fin K,
    (x₁ k • (channelRealMatrix (h k m)).mulVec (alignedTxFromScalar (h k m) (b₁ k m)) +
     x₂ k • (channelRealMatrix (h k m)).mulVec (orthogonalTxFromScalar (h k m) (b₂ k m))) +
  n m

/-- Unfolding lemma for `dualTaskChannelSignal`. -/
theorem dualTaskChannelSignal_def {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (b₁ b₂ : Fin K → Fin M → ℝ) (x₁ x₂ : Fin K → ℝ) (n : Fin M → Fin 2 → ℝ)
    (m : Fin M) :
    dualTaskChannelSignal h b₁ b₂ x₁ x₂ n m =
      ∑ k : Fin K,
        (x₁ k • (channelRealMatrix (h k m)).mulVec (alignedTxFromScalar (h k m) (b₁ k m)) +
         x₂ k • (channelRealMatrix (h k m)).mulVec (orthogonalTxFromScalar (h k m) (b₂ k m))) +
      n m := rfl

/-- Explicit coordinate decomposition of `dualTaskChannelSignal`: the first coordinate carries only
Task 1 ($\sum_{k=1}^K |h_{km}| b_{1,km} x_{1,k} + n_{m,0}$) and the second coordinate carries only
Task 2 ($\sum_{k=1}^K |h_{km}| b_{2,km} x_{2,k} + n_{m,1}$). -/
theorem dualTaskChannelSignal_eq {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (b₁ b₂ : Fin K → Fin M → ℝ) (x₁ x₂ : Fin K → ℝ) (n : Fin M → Fin 2 → ℝ)
    (m : Fin M) :
    dualTaskChannelSignal h b₁ b₂ x₁ x₂ n m =
      ![∑ k : Fin K, ‖h k m‖ * b₁ k m * x₁ k + n m 0,
        ∑ k : Fin K, ‖h k m‖ * b₂ k m * x₂ k + n m 1] := by
  rw [dualTaskChannelSignal_def]
  simp_rw [channelRealMatrix_mulVec_alignedTxFromScalar,
    channelRealMatrix_mulVec_orthogonalTxFromScalar]
  ext i
  fin_cases i <;> simp [mul_comm, mul_left_comm]

/-- Applying the first-coordinate receive combiner `alignedRxVec (g₁ m)` to the dual-task channel
output recovers the exact single-task fusion center output for Task 1 with zero cross-talk from
Task 2. -/
theorem fcOutput_alignedRxVec_dualTaskChannelSignal {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g₁ : Fin M → ℝ) (b₁ b₂ : Fin K → Fin M → ℝ) (x₁ x₂ : Fin K → ℝ)
    (n : Fin M → Fin 2 → ℝ) :
    fcOutput (fun m ↦ alignedRxVec (g₁ m)) (dualTaskChannelSignal h b₁ b₂ x₁ x₂ n) =
      fcOutput (fun m ↦ alignedRxVec (g₁ m))
        (realChannelOutput h (fun k m ↦ alignedTxFromScalar (h k m) (b₁ k m)) x₁ n) := by
  rw [fcOutput_def, fcOutput_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dualTaskChannelSignal_eq, realChannelOutput_def]
  simp_rw [channelRealMatrix_mulVec_alignedTxFromScalar]
  simp [dotProduct, Fin.sum_univ_two, mul_comm, mul_left_comm]

/-- Applying the second-coordinate receive combiner `orthogonalRxVec (g₂ m)` to the dual-task
channel output recovers the exact single-task fusion center output for Task 2 with zero cross-talk
from Task 1. -/
theorem fcOutput_orthogonalRxVec_dualTaskChannelSignal {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g₂ : Fin M → ℝ) (b₁ b₂ : Fin K → Fin M → ℝ) (x₁ x₂ : Fin K → ℝ)
    (n : Fin M → Fin 2 → ℝ) :
    fcOutput (fun m ↦ orthogonalRxVec (g₂ m)) (dualTaskChannelSignal h b₁ b₂ x₁ x₂ n) =
      fcOutput (fun m ↦ orthogonalRxVec (g₂ m))
        (realChannelOutput h (fun k m ↦ orthogonalTxFromScalar (h k m) (b₂ k m)) x₂ n) := by
  rw [fcOutput_def, fcOutput_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dualTaskChannelSignal_eq, realChannelOutput_def]
  simp_rw [channelRealMatrix_mulVec_orthogonalTxFromScalar]
  simp [dotProduct, Fin.sum_univ_two, mul_comm, mul_left_comm]

end Papers.arxiv_2106_02243
