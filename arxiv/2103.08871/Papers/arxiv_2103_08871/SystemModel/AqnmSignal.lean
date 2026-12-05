module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.SystemModel.Channel
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# AQNM Quantization Distortion and Downlink Signal Model

This module formalizes the additive quantization noise model (AQNM) distortion factor, linear
gain, quantization noise covariance, and downlink received-signal decomposition from Section II
(Eqs. (5)–(9) and Table I) of Dai, Wang, Pan, Zhi, Ren, and Wang (`arXiv:2103.08871v2`).

## Main declarations

* `Papers.arxiv_2103_08871.aqnmDistortionFactor`,
  `Papers.arxiv_2103_08871.aqnmLinearGain`, `Papers.arxiv_2103_08871.aqnmQuantCov` — AQNM
  distortion factor, linear gain, and Hermitian positive-semidefinite quantization covariance.
* `Papers.arxiv_2103_08871.unquantizedTransmit`,
  `Papers.arxiv_2103_08871.aqnmQuantizedSignal`,
  `Papers.arxiv_2103_08871.downlinkReceivedVec`,
  `Papers.arxiv_2103_08871.userReceivedSignal` — baseband transmit, quantized, and
  per-user received signals with the four-term decomposition.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open Filter
open scoped ComplexOrder Matrix Topology

/-! ### AQNM Distortion Factor and Quantization Covariance -/

/-- The AQNM distortion factor `ρ` as a function of the number of DAC quantization bits `b`,
taking exact tabulated values for `1 ≤ b ≤ 5`, `(√3 * π / 2) * 2 ^ (-2 * b)` for `b ≥ 6`,
and `1` at `b = 0`. -/
@[expose]
def aqnmDistortionFactor : ℕ → ℝ
  | 0 => 1
  | 1 => 3634 / 10000
  | 2 => 1175 / 10000
  | 3 => 3454 / 100000
  | 4 => 9497 / 1000000
  | 5 => 2499 / 1000000
  | b + 6 => (Real.sqrt 3 * Real.pi / 2) * (2 : ℝ) ^ (-(2 * ((b + 6 : ℕ) : ℝ)))

@[simp]
theorem aqnmDistortionFactor_zero : aqnmDistortionFactor 0 = 1 := rfl

@[simp]
theorem aqnmDistortionFactor_one : aqnmDistortionFactor 1 = 3634 / 10000 := rfl

@[simp]
theorem aqnmDistortionFactor_two : aqnmDistortionFactor 2 = 1175 / 10000 := rfl

@[simp]
theorem aqnmDistortionFactor_three : aqnmDistortionFactor 3 = 3454 / 100000 := rfl

@[simp]
theorem aqnmDistortionFactor_four : aqnmDistortionFactor 4 = 9497 / 1000000 := rfl

@[simp]
theorem aqnmDistortionFactor_five : aqnmDistortionFactor 5 = 2499 / 1000000 := rfl

/-- Closed-form AQNM distortion factor for `b ≥ 6` quantization bits. -/
theorem aqnmDistortionFactor_of_six_le {b : ℕ} (hb : 6 ≤ b) :
    aqnmDistortionFactor b = (Real.sqrt 3 * Real.pi / 2) * (2 : ℝ) ^ (-(2 * (b : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rfl

/-- The AQNM distortion factor is strictly positive for all `b ≥ 1`. -/
theorem aqnmDistortionFactor_pos {b : ℕ} (hb : 1 ≤ b) : 0 < aqnmDistortionFactor b := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · norm_num [aqnmDistortionFactor_one]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb2) with rfl | hb3
  · norm_num [aqnmDistortionFactor_two]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb3) with rfl | hb4
  · norm_num [aqnmDistortionFactor_three]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb4) with rfl | hb5
  · norm_num [aqnmDistortionFactor_four]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb5) with rfl | hb6
  · norm_num [aqnmDistortionFactor_five]
  rw [aqnmDistortionFactor_of_six_le (Nat.succ_le_of_lt hb6)]
  positivity

/-- The AQNM distortion factor is nonnegative for every `b : ℕ`. -/
theorem aqnmDistortionFactor_nonneg (b : ℕ) : 0 ≤ aqnmDistortionFactor b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · exact (aqnmDistortionFactor_pos hb).le

/-- The AQNM distortion factor is strictly less than `1` for all `b ≥ 1`. -/
theorem aqnmDistortionFactor_lt_one {b : ℕ} (hb : 1 ≤ b) : aqnmDistortionFactor b < 1 := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · norm_num [aqnmDistortionFactor_one]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb2) with rfl | hb3
  · norm_num [aqnmDistortionFactor_two]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb3) with rfl | hb4
  · norm_num [aqnmDistortionFactor_three]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb4) with rfl | hb5
  · norm_num [aqnmDistortionFactor_four]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb5) with rfl | hb6
  · norm_num [aqnmDistortionFactor_five]
  have hb6' : 6 ≤ b := Nat.succ_le_of_lt hb6
  rw [aqnmDistortionFactor_of_six_le hb6']
  have hsqrt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpref : Real.sqrt 3 * Real.pi / 2 < 4 := by
    have : Real.sqrt 3 * Real.pi < 2 * 4 :=
      mul_lt_mul'' hsqrt hpi (Real.sqrt_nonneg 3) Real.pi_pos.le
    linarith
  have hexp : -(2 * (b : ℝ)) ≤ -12 := by
    have : (6 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb6'
    linarith
  have hpow : (2 : ℝ) ^ (-(2 * (b : ℝ))) ≤ (2 : ℝ) ^ (-12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hpow_val : (2 : ℝ) ^ (-12 : ℝ) = 1 / 4096 := by norm_num
  rw [hpow_val] at hpow
  have hpow_pos : 0 < (2 : ℝ) ^ (-(2 * (b : ℝ))) := by positivity
  calc
    (Real.sqrt 3 * Real.pi / 2) * (2 : ℝ) ^ (-(2 * (b : ℝ)))
      < 4 * (2 : ℝ) ^ (-(2 * (b : ℝ))) := mul_lt_mul_of_pos_right hpref hpow_pos
    _ ≤ 4 * (1 / 4096) := by linarith
    _ < 1 := by norm_num

/-- The AQNM distortion factor is at most `1` for every `b : ℕ`. -/
theorem aqnmDistortionFactor_le_one (b : ℕ) : aqnmDistortionFactor b ≤ 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · exact (aqnmDistortionFactor_lt_one hb).le

/-- The AQNM linear gain `α = 1 - ρ` as a function of the number of quantization bits `b`. -/
@[expose]
def aqnmLinearGain (b : ℕ) : ℝ :=
  1 - aqnmDistortionFactor b

/-- Defining equation for `aqnmLinearGain`. -/
theorem aqnmLinearGain_def (b : ℕ) : aqnmLinearGain b = 1 - aqnmDistortionFactor b :=
  rfl

/-- The AQNM linear gain is strictly positive for all `b ≥ 1`. -/
theorem aqnmLinearGain_pos {b : ℕ} (hb : 1 ≤ b) : 0 < aqnmLinearGain b :=
  sub_pos.mpr (aqnmDistortionFactor_lt_one hb)

/-- The AQNM linear gain is strictly less than `1` for all `b ≥ 1`. -/
theorem aqnmLinearGain_lt_one {b : ℕ} (hb : 1 ≤ b) : aqnmLinearGain b < 1 :=
  sub_lt_self 1 (aqnmDistortionFactor_pos hb)

/-- The AQNM linear gain is nonnegative for every `b : ℕ`. -/
theorem aqnmLinearGain_nonneg (b : ℕ) : 0 ≤ aqnmLinearGain b :=
  sub_nonneg.mpr (aqnmDistortionFactor_le_one b)

/-- The AQNM linear gain is at most `1` for every `b : ℕ`. -/
theorem aqnmLinearGain_le_one (b : ℕ) : aqnmLinearGain b ≤ 1 :=
  sub_le_self 1 (aqnmDistortionFactor_nonneg b)

/-- As the DAC resolution `b → ∞`, the AQNM distortion factor tends to `0`. -/
theorem tendsto_aqnmDistortionFactor_atTop :
    Tendsto aqnmDistortionFactor atTop (nhds 0) := by
  have hev : ∀ᶠ b : ℕ in atTop,
      aqnmDistortionFactor b =
        (Real.sqrt 3 * Real.pi / 2) * ((1 / 4 : ℝ) ^ b) := by
    refine (eventually_ge_atTop 6).mono fun b hb ↦ ?_
    rw [aqnmDistortionFactor_of_six_le hb]
    congr 1
    have hpow : (2 : ℝ) ^ (-(2 * (b : ℝ))) = ((2 : ℝ) ^ (-2 : ℝ)) ^ (b : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    rw [hpow, Real.rpow_natCast]
    norm_num
  have hlim : Tendsto (fun b : ℕ ↦ (Real.sqrt 3 * Real.pi / 2) * ((1 / 4 : ℝ) ^ b))
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (Real.sqrt 3 * Real.pi / 2)
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- As the DAC resolution `b → ∞`, the AQNM linear gain tends to `1`. -/
theorem tendsto_aqnmLinearGain_atTop :
    Tendsto aqnmLinearGain atTop (nhds 1) := by
  change Tendsto (fun b ↦ 1 - aqnmDistortionFactor b) atTop (nhds 1)
  simpa using tendsto_const_nhds.sub tendsto_aqnmDistortionFactor_atTop

/-- The AQNM additive quantization noise covariance matrix
`R_{n_q n_q} = α (1 - α) diag(W Wᴴ)`. -/
@[expose]
def aqnmQuantCov {M K : ℕ} (α : ℝ) (W : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (Matrix.diag ((α * (1 - α)) • (W * Wᴴ)))

/-- Diagonal entry formula for `aqnmQuantCov`. -/
theorem aqnmQuantCov_apply_same {M K : ℕ} (α : ℝ) (W : Matrix (Fin M) (Fin K) ℂ) (m : Fin M) :
    aqnmQuantCov α W m m =
      ((α * (1 - α) : ℝ) : ℂ) * ∑ k : Fin K, ((‖W m k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [aqnmQuantCov, Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.smul_apply,
    Complex.real_smul, Matrix.mul_apply, Matrix.conjTranspose_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Off-diagonal entries of `aqnmQuantCov` vanish. -/
@[simp]
theorem aqnmQuantCov_apply_of_ne {M K : ℕ} (α : ℝ) (W : Matrix (Fin M) (Fin K) ℂ)
    {m₁ m₂ : Fin M} (h : m₁ ≠ m₂) :
    aqnmQuantCov α W m₁ m₂ = 0 := by
  simp [aqnmQuantCov, h]

/-- `aqnmQuantCov α W` is Hermitian for every real `α` and precoding matrix `W`. -/
theorem isHermitian_aqnmQuantCov {M K : ℕ} (α : ℝ) (W : Matrix (Fin M) (Fin K) ℂ) :
    (aqnmQuantCov α W).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext m₁ m₂
  by_cases h : m₁ = m₂
  · subst h
    simp only [Matrix.conjTranspose_apply, aqnmQuantCov_apply_same, star_mul', star_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

/-- For `0 ≤ α ≤ 1`, `aqnmQuantCov α W` is Hermitian positive semidefinite. -/
theorem posSemidef_aqnmQuantCov {M K : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (W : Matrix (Fin M) (Fin K) ℂ) :
    (aqnmQuantCov α W).PosSemidef := by
  have heq : aqnmQuantCov α W =
      Matrix.diagonal (fun m ↦ ((α * (1 - α) * ∑ k : Fin K, ‖W m k‖ ^ 2 : ℝ) : ℂ)) := by
    ext m₁ m₂
    by_cases h : m₁ = m₂
    · subst h
      rw [aqnmQuantCov_apply_same, Matrix.diagonal_apply_eq]
      push_cast
      rfl
    · simp [h]
  rw [heq]
  refine Matrix.PosSemidef.diagonal fun m ↦ ?_
  simp only [Pi.zero_apply]
  exact Complex.zero_le_real.mpr
    (mul_nonneg (mul_nonneg hα₀ (sub_nonneg.mpr hα₁))
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))

/-! ### Transmit, Quantized, and Downlink Received Signals -/

/-- The unquantized BS transmit signal `x = W s`. -/
@[expose]
def unquantizedTransmit {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) : Fin M → ℂ :=
  W *ᵥ s

@[simp]
theorem unquantizedTransmit_apply {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ)
    (m : Fin M) :
    unquantizedTransmit W s m = (W *ᵥ s) m :=
  rfl

/-- The AQNM-quantized BS transmit signal `x_q = α x + n_q`. -/
@[expose]
def aqnmQuantizedSignal {M : ℕ} (α : ℝ) (x n_q : Fin M → ℂ) : Fin M → ℂ :=
  (α : ℂ) • x + n_q

@[simp]
theorem aqnmQuantizedSignal_apply {M : ℕ} (α : ℝ) (x n_q : Fin M → ℂ) (m : Fin M) :
    aqnmQuantizedSignal α x n_q m = (α : ℂ) * x m + n_q m :=
  rfl

/-- The downlink received signal vector `y = √P Fᴴ x_q + n` across all `K` users. -/
@[expose]
def downlinkReceivedVec {M K : ℕ} (P : ℝ) (F : Matrix (Fin M) (Fin K) ℂ)
    (x_q : Fin M → ℂ) (n : Fin K → ℂ) : Fin K → ℂ :=
  (Real.sqrt P : ℂ) • (Fᴴ *ᵥ x_q) + n

@[simp]
theorem downlinkReceivedVec_apply {M K : ℕ} (P : ℝ) (F : Matrix (Fin M) (Fin K) ℂ)
    (x_q : Fin M → ℂ) (n : Fin K → ℂ) (k : Fin K) :
    downlinkReceivedVec P F x_q n k = (Real.sqrt P : ℂ) * (Fᴴ *ᵥ x_q) k + n k :=
  rfl

/-- The `k`-th user's received signal decomposed into desired signal, multi-user interference,
quantization noise, and additive white Gaussian noise (AWGN). -/
@[expose]
def userReceivedSignal {M K : ℕ} (P α : ℝ) (f_k : Fin M → ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) (n_q : Fin M → ℂ)
    (n_k : ℂ) (k : Fin K) : ℂ :=
  (α : ℂ) * (Real.sqrt P : ℂ) * (star f_k ⬝ᵥ (fun m ↦ W m k)) * s k +
    (α : ℂ) * ∑ i ∈ Finset.univ.erase k,
      (Real.sqrt P : ℂ) * (star f_k ⬝ᵥ (fun m ↦ W m i)) * s i +
    (Real.sqrt P : ℂ) * (star f_k ⬝ᵥ n_q) + n_k

/-- Definitional unfolding of `userReceivedSignal`. -/
theorem userReceivedSignal_def {M K : ℕ} (P α : ℝ) (f_k : Fin M → ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) (n_q : Fin M → ℂ)
    (n_k : ℂ) (k : Fin K) :
    userReceivedSignal P α f_k W s n_q n_k k =
      (α : ℂ) * (Real.sqrt P : ℂ) * (star f_k ⬝ᵥ (fun m ↦ W m k)) * s k +
        (α : ℂ) * ∑ i ∈ Finset.univ.erase k,
          (Real.sqrt P : ℂ) * (star f_k ⬝ᵥ (fun m ↦ W m i)) * s i +
        (Real.sqrt P : ℂ) * (star f_k ⬝ᵥ n_q) + n_k :=
  rfl

/-- The `k`-th coordinate of `downlinkReceivedVec` equals the four-term decomposition
`userReceivedSignal`. -/
theorem downlinkReceivedVec_apply_eq_userReceivedSignal {M K : ℕ} (P α : ℝ)
    (F : Matrix (Fin M) (Fin K) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (s : Fin K → ℂ) (n_q : Fin M → ℂ) (n : Fin K → ℂ) (k : Fin K) :
    downlinkReceivedVec P F
        (aqnmQuantizedSignal α (unquantizedTransmit W s) n_q) n k =
      userReceivedSignal P α (fun m ↦ F m k) W s n_q (n k) k := by
  have hterm (m : Fin M) :
      star (F m k) * ((α : ℂ) * (∑ i : Fin K, W m i * s i) + n_q m) =
        (α : ℂ) * (∑ i : Fin K, star (F m k) * W m i * s i) + star (F m k) * n_q m := by
    simp only [mul_add, Finset.mul_sum]
    refine congrArg (· + star (F m k) * n_q m) (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring
  have hsum :
      (∑ m : Fin M, star (F m k) * ((α : ℂ) * (∑ i : Fin K, W m i * s i) + n_q m)) =
        (α : ℂ) * (∑ i : Fin K, (∑ m : Fin M, star (F m k) * W m i) * s i) +
          ∑ m : Fin M, star (F m k) * n_q m := by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin K ↦ (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * W m i) * s i)
    (Finset.mem_univ k)
  have hdist_inner :
      (Real.sqrt P : ℂ) * ∑ i : Fin K, (∑ m : Fin M, star (F m k) * W m i) * s i =
        ∑ i : Fin K, (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * W m i) * s i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdist :
      (Real.sqrt P : ℂ) *
          ((α : ℂ) * (∑ i : Fin K, (∑ m : Fin M, star (F m k) * W m i) * s i) +
            ∑ m : Fin M, star (F m k) * n_q m) + n k =
        (α : ℂ) *
            (∑ i : Fin K, (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * W m i) * s i) +
          (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * n_q m) + n k := by
    calc
      (Real.sqrt P : ℂ) *
          ((α : ℂ) * (∑ i : Fin K, (∑ m : Fin M, star (F m k) * W m i) * s i) +
            ∑ m : Fin M, star (F m k) * n_q m) + n k
        = (α : ℂ) *
              ((Real.sqrt P : ℂ) * ∑ i : Fin K, (∑ m : Fin M, star (F m k) * W m i) * s i) +
            (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * n_q m) + n k := by ring
      _ = (α : ℂ) *
              (∑ i : Fin K, (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * W m i) * s i) +
            (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * n_q m) + n k :=
          congrArg (fun z : ℂ ↦ (α : ℂ) * z +
            (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * n_q m) + n k) hdist_inner
  have hsplit' := congrArg
    (fun z : ℂ ↦ (α : ℂ) * z + (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * n_q m) + n k)
    hsplit.symm
  have hfinal :
      (α : ℂ) * ((Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * W m k) * s k +
          ∑ i ∈ Finset.univ.erase k,
            (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * W m i) * s i) +
        (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * n_q m) + n k =
      (α : ℂ) * (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * W m k) * s k +
        (α : ℂ) * ∑ i ∈ Finset.univ.erase k,
          (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * W m i) * s i +
        (Real.sqrt P : ℂ) * (∑ m : Fin M, star (F m k) * n_q m) + n k := by
    ring
  simp only [downlinkReceivedVec, aqnmQuantizedSignal, unquantizedTransmit,
    userReceivedSignal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]
  exact ((congrArg (fun z : ℂ ↦ (Real.sqrt P : ℂ) * z + n k) hsum).trans hdist).trans
    (hsplit'.trans hfinal)

/-- Specialization of `downlinkReceivedVec_apply_eq_userReceivedSignal` to the cascaded channel
`cascadedChannelF H Φ G`. -/
theorem downlinkReceivedVec_cascadedChannelF_apply_eq_userReceivedSignal {M N K : ℕ} (P α : ℝ)
    (H : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (s : Fin K → ℂ) (n_q : Fin M → ℂ) (n : Fin K → ℂ) (k : Fin K) :
    downlinkReceivedVec P (cascadedChannelF H Φ G)
        (aqnmQuantizedSignal α (unquantizedTransmit W s) n_q) n k =
      userReceivedSignal P α (cascadedUserVecF (fun r ↦ H r k) Φ G) W s n_q (n k) k := by
  rw [downlinkReceivedVec_apply_eq_userReceivedSignal, cascadedChannelF_col_eq_cascadedUserVecF]

end Papers.arxiv_2103_08871
