module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John W. Simpson-Porco, Nima Monshizadeh,
   "Diagonal Stability of Systems with Rank-1 Interconnections and Application to Automatic
   Generation Control in Power Systems", arXiv:2105.09912v1, https://arxiv.org/abs/2105.09912.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09912.AGCPerformanceMargin
public import Mathlib.Analysis.Complex.Basic

import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Automatic Generation Control: ACE Disturbance Sensitivity and `H_∞` Peak Norm

This module formalizes Section III-E3 ("Response of Area Control Errors to Disturbances") of
John W. Simpson-Porco and Nima Monshizadeh, *Diagonal Stability of Systems with Rank-1
Interconnections and Application to Automatic Generation Control in Power Systems*,
`arXiv:2105.09912v1`, including exact counterexamples and the sharp necessary-and-sufficient `H_∞`
dichotomy.

For the linearized equal-time-constant AGC system `τ' η̇ = B (η - ΔP^L)`, `ACE = -B (η - ΔP^L)`
with `τ' > 0`, `∀ k, 0 < βv k`, `∀ k, 0 < b k`, `β = ∑ k, βv k`, and `α = (∑ k, b k) / β`, we
derive the exact closed-form transfer matrix `S(s) = (τ' * s) • ((τ' * s) • 1 - B_ℂ)⁻¹ * B_ℂ` on
`τ' * s + 1 ≠ 0`, `τ' * s + α ≠ 0`, witness the missing-factor discrepancy in the paper's
intermediate display, prove the exact high-frequency limit
`‖S_ii(jω)‖ → c_i = 1 - (βv i - b i) / β` as `ω → +∞`, exhibit an explicit underbiased `Fin 2`
counterexample to the literal `H_∞` identity `‖S_ii‖_{H_∞} = c_i`, and establish the complete
necessary-and-sufficient dichotomy for `⨆ ω : ℝ, ‖S_ii(jω)‖` with exact resonant frequency and
global maximum value in the strongly underbiased regime.

## Main declarations

- `Papers.arxiv_2105_09912.agcDiagSensitivity`,
  `Papers.arxiv_2105_09912.agcDiagSensitivity_def`,
  `Papers.arxiv_2105_09912.agcDiagSensitivity_apply`:
  diagonal ACE disturbance sensitivity transfer function and unfolding/evaluation lemmas.
- `Papers.arxiv_2105_09912.agcSensitivity_isUnit_pencil`,
  `Papers.arxiv_2105_09912.agcSensitivity_transfer_apply`,
  `Papers.arxiv_2105_09912.agcSensitivity_transfer_diag_eq`,
  `Papers.arxiv_2105_09912.agcSensitivity_literal_display_discrepancy`:
  exact Sherman–Morrison resolvent invertibility, closed-form matrix transfer entries, and
  witness for the missing `τ' * s` factor in the intermediate display.
- `Papers.arxiv_2105_09912.agcSensitivity_diag_highFreq_pos`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_norm_sq`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_norm_bddAbove`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_tendsto_highFreq`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_highFreq_le_iSup`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_norm_le_highFreq`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_iSup_eq_highFreq`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_iSup_eq_highFreq_of_overbiased`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_peak_eq`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_iSup_eq_peak`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_highFreq_lt_iSup`,
  `Papers.arxiv_2105_09912.agcSensitivity_diag_iSup_eq_highFreq_iff`,
  `Papers.arxiv_2105_09912.agcSensitivity_hInf_counterexample`:
  frequency-response squared modulus, high-frequency asymptotics, exact resonant peak formula,
  necessary-and-sufficient `H_∞` attainment dichotomy, and explicit underbiased counterexample.

## Source correspondence

Corresponds to Section III-E3 (Eqs. (42)–(43)) of `arXiv:2105.09912v1`:
- `agcDiagSensitivity`, `agcDiagSensitivity_def`, `agcDiagSensitivity_apply`,
  `agcSensitivity_isUnit_pencil`, `agcSensitivity_transfer_apply`,
  `agcSensitivity_transfer_diag_eq`, `agcSensitivity_literal_display_discrepancy`,
  `agcSensitivity_diag_highFreq_pos`, `agcSensitivity_diag_norm_sq`,
  `agcSensitivity_diag_norm_bddAbove`, `agcSensitivity_diag_tendsto_highFreq`,
  `agcSensitivity_diag_highFreq_le_iSup`, `agcSensitivity_diag_norm_le_highFreq`,
  `agcSensitivity_diag_iSup_eq_highFreq`,
  `agcSensitivity_diag_iSup_eq_highFreq_of_overbiased`,
  `agcSensitivity_diag_peak_eq`, `agcSensitivity_diag_iSup_eq_peak`,
  `agcSensitivity_diag_highFreq_lt_iSup`,
  `agcSensitivity_diag_iSup_eq_highFreq_iff`, `agcSensitivity_hInf_counterexample`.
-/

public section

namespace Papers.arxiv_2105_09912

open Matrix Filter Topology
open scoped Matrix ComplexOrder

/-! ### Helper lemma on strict positivity of sums over nonempty finite types -/

private lemma sum_pos_of_pos_sens {N : ℕ} [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k) :
    0 < ∑ k, βv k :=
  Finset.sum_pos (fun k _ ↦ hβ k) Finset.univ_nonempty

/-! ### 1. Section 3.5.3 — Response of Area Control Errors to Disturbances -/

section ResponseToDisturbances

variable {N : ℕ}

/-- Common rank-one factorization of the complex AGC resolvent pencil `z • 1 - B_ℂ` as
`(z + 1) • (1 - vecMulVec u v)` together with the pairing identity `v ⬝ᵥ u`. -/
private lemma agcSensitivity_pencil_factor [NeZero N] {βv b : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    {z : ℂ} (hz1 : z + 1 ≠ 0) :
    let β := ∑ k, βv k
    let α : ℂ := (((∑ k, b k) / β : ℝ) : ℂ)
    let B : Matrix (Fin N) (Fin N) ℝ := -1 + vecMulVec (β⁻¹ • (βv - b)) (fun _ ↦ 1)
    let Bℂ : Matrix (Fin N) (Fin N) ℂ := B.map (algebraMap ℝ ℂ)
    let u : Fin N → ℂ := fun k ↦ ((βv k - b k : ℝ) / (β * (z + 1)) : ℂ)
    let v : Fin N → ℂ := fun _ ↦ 1
    z • (1 : Matrix (Fin N) (Fin N) ℂ) - Bℂ = (z + 1) • (1 - vecMulVec u v) ∧
      v ⬝ᵥ u = ((z + 1) - (z + α)) / (z + 1) := by
  intro β α B Bℂ u v
  have hβne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sum_pos_of_pos_sens hβ).ne'
  refine ⟨?_, ?_⟩
  · ext p q
    simp only [Bℂ, B, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.neg_apply, vecMulVec_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, u, v, Complex.coe_algebraMap]
    split_ifs <;> · push_cast; field_simp [hβne, hz1]; ring
  · have hsum : ∑ k : Fin N, ((βv k - b k : ℝ) : ℂ) = (β : ℂ) - ((∑ k, b k : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Finset.sum_sub_distrib, ← Complex.ofReal_sum, β]
    have hdot : v ⬝ᵥ u = (∑ k : Fin N, ((βv k - b k : ℝ) : ℂ)) / ((β : ℂ) * (z + 1)) := by
      simp only [dotProduct, v, u, one_mul, ← Finset.sum_div]
    rw [hdot, hsum]
    simp only [α, Complex.ofReal_div]
    field_simp [hβne, hz1]
    ring

/-- Explicit Sherman–Morrison inverse of the complex AGC resolvent pencil
`(τ' * s) • 1 - B_ℂ`: whenever `τ' * s + 1 ≠ 0` and `τ' * s + α ≠ 0` (where
`α = (∑ k, b k) / ∑ k, βv k`), the pencil is a unit with exact inverse. -/
theorem agcSensitivity_isUnit_pencil [NeZero N] {βv b : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    {τ' : ℝ} {s : ℂ}
    (hs1 : (τ' : ℂ) * s + 1 ≠ 0)
    (hsα : (τ' : ℂ) * s + ((∑ k, b k) / (∑ k, βv k) : ℝ) ≠ 0) :
    let β := ∑ k, βv k
    let B : Matrix (Fin N) (Fin N) ℝ := -1 + vecMulVec (β⁻¹ • (βv - b)) (fun _ ↦ 1)
    let Bℂ : Matrix (Fin N) (Fin N) ℂ := B.map (algebraMap ℝ ℂ)
    IsUnit (((τ' : ℂ) * s) • (1 : Matrix (Fin N) (Fin N) ℂ) - Bℂ) := by
  intro β B Bℂ
  set z : ℂ := (τ' : ℂ) * s
  set α : ℂ := (((∑ k, b k) / β : ℝ) : ℂ)
  obtain ⟨hfac, hvu⟩ := agcSensitivity_pencil_factor (b := b) hβ hs1
  have h1sub : (1 : ℂ) - (fun _ : Fin N ↦ (1 : ℂ)) ⬝ᵥ
      (fun k ↦ ((βv k - b k : ℝ) / (β * (z + 1)) : ℂ)) = (z + α) / (z + 1) := by
    rw [hvu]
    field_simp [hs1]
    ring
  rw [hfac, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, TauCeti.det_one_sub_vecMulVec, h1sub]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hs1)).mul
    (isUnit_iff_ne_zero.mpr (div_ne_zero hsα hs1))

/-- **Exact closed-form ACE sensitivity transfer matrix**: for the linearized equal-time-constant
AGC dynamics `τ' η̇ = B (η - ΔP^L)`, `ACE = -B (η - ΔP^L)`, the `(i, j)` entry of
`S(s) = (τ' * s) • ((τ' * s) • 1 - B_ℂ)⁻¹ * B_ℂ` equals
`-(τ' s / (τ' s + 1)) * (δ_ij - ((βv i - b i) / β) * (τ' s / (τ' s + α)))`. -/
theorem agcSensitivity_transfer_apply [NeZero N] {βv b : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    {τ' : ℝ} {s : ℂ}
    (hs1 : (τ' : ℂ) * s + 1 ≠ 0)
    (hsα : (τ' : ℂ) * s + ((∑ k, b k) / (∑ k, βv k) : ℝ) ≠ 0) (i j : Fin N) :
    let β := ∑ k, βv k
    let α := (∑ k, b k) / β
    let B : Matrix (Fin N) (Fin N) ℝ := -1 + vecMulVec (β⁻¹ • (βv - b)) (fun _ ↦ 1)
    let Bℂ : Matrix (Fin N) (Fin N) ℂ := B.map (algebraMap ℝ ℂ)
    (((τ' : ℂ) * s) • (((τ' : ℂ) * s) • (1 : Matrix (Fin N) (Fin N) ℂ) - Bℂ)⁻¹ * Bℂ) i j =
      -(((τ' : ℂ) * s) / ((τ' : ℂ) * s + 1)) *
        ((if i = j then (1 : ℂ) else 0) -
          (((βv i - b i) / β : ℝ) : ℂ) * (((τ' : ℂ) * s) / ((τ' : ℂ) * s + (α : ℂ)))) := by
  intro β α B Bℂ
  set z : ℂ := (τ' : ℂ) * s
  have hβne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sum_pos_of_pos_sens hβ).ne'
  set u : Fin N → ℂ := fun k ↦ ((βv k - b k : ℝ) / (β * (z + 1)) : ℂ)
  set v : Fin N → ℂ := fun _ ↦ 1
  obtain ⟨hfac, hvu⟩ := agcSensitivity_pencil_factor (b := b) hβ hs1
  let t : ℂˣ := Units.mk0 (-(z + (α : ℂ)) / (z + 1)) (div_ne_zero (neg_ne_zero.mpr hsα) hs1)
  have hvu_t : v ⬝ᵥ u = (t : ℂ) + 1 := by
    rw [hvu]
    simp only [t, Units.val_mk0]
    field_simp [hs1]
    ring
  have hinv_right : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - Bℂ) *
      ((z + 1)⁻¹ • (1 - ((t⁻¹ : ℂˣ) : ℂ) • vecMulVec u v)) = 1 := by
    rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hs1, one_smul, ← vecMulVec_smul,
      TauCeti.one_sub_vecMulVec_mul_inv t hvu_t]
  have hinv_left : ((z + 1)⁻¹ • (1 - ((t⁻¹ : ℂˣ) : ℂ) • vecMulVec u v)) *
      (z • (1 : Matrix (Fin N) (Fin N) ℂ) - Bℂ) = 1 := by
    rw [hfac, smul_mul_smul_comm, inv_mul_cancel₀ hs1, one_smul, ← vecMulVec_smul,
      TauCeti.one_sub_vecMulVec_inv_mul t hvu_t]
  have hinv : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - Bℂ)⁻¹ =
      (z + 1)⁻¹ • (1 - ((t⁻¹ : ℂˣ) : ℂ) • vecMulVec u v) :=
    Matrix.inv_eq_right_inv hinv_right
  have hcancel : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - Bℂ)⁻¹ *
      (z • (1 : Matrix (Fin N) (Fin N) ℂ) - Bℂ) = 1 := by
    rw [hinv, hinv_left]
  set P : Matrix (Fin N) (Fin N) ℂ := z • (1 : Matrix (Fin N) (Fin N) ℂ) - Bℂ
  have hB : Bℂ = z • (1 : Matrix (Fin N) (Fin N) ℂ) - P := by simp [P]
  have hmul : (z • P⁻¹) * Bℂ = z • (z • P⁻¹ - 1) := by
    rw [hB, smul_mul_assoc, mul_sub, mul_smul_comm, mul_one, hcancel]
  rw [hmul, hinv]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, smul_eq_mul,
    u, v, t, Units.val_inv_eq_inv_val, Units.val_mk0, Complex.ofReal_div, Complex.ofReal_sub]
  split_ifs with hij
  · field_simp [hβne, hs1, hsα]
    ring
  · field_simp [hβne, hs1, hsα]
    ring

/-- **Witness for the missing `τ' * s` factor in the paper's intermediate display**: for `N = 2`,
`βv = ![1, 1]`, `b = ![1, 1]`, `τ' = 1`, the literal display `-(s • 1 - B_ℂ)⁻¹ * B_ℂ` equals `1`
at `s = 0` and `(1 + I)⁻¹` at `s = I` in entry `(0, 0)`, whereas the true closed-form transfer
function `S_{00}(s) = -s / (s + 1)` equals `0` at `s = 0` and `-I / (I + 1)` at `s = I`. -/
theorem agcSensitivity_literal_display_discrepancy :
    let βv : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → ℝ := ![1, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      -1 + vecMulVec ((∑ k, βv k)⁻¹ • (βv - b)) (fun _ ↦ 1)
    let Bℂ : Matrix (Fin 2) (Fin 2) ℂ := B.map (algebraMap ℝ ℂ)
    (-(((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Bℂ)⁻¹ * Bℂ)) 0 0 = 1 ∧
      (-(((Complex.I : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Bℂ)⁻¹ * Bℂ)) 0 0 =
        (Complex.I + 1)⁻¹ ∧
      (-(Complex.I / (Complex.I + 1))) ≠ (Complex.I + 1)⁻¹ := by
  intro βv b B Bℂ
  have hB : B = -1 := agcInterconnection_eq_neg_one_of_eq (fun k ↦ by fin_cases k <;> rfl)
  have hBℂ : Bℂ = -1 := by
    simp only [Bℂ, hB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h0 : ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Bℂ) = 1 := by
    rw [hBℂ]; simp
  have hI : ((Complex.I : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Bℂ) =
      (Complex.I + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hBℂ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hI_ne : (Complex.I + 1 : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hI_inv : ((Complex.I + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      (Complex.I + 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.inv_eq_right_inv]
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hI_ne, one_smul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, inv_one, one_mul, hBℂ, neg_neg, one_apply_eq]
  · rw [hI, hI_inv, hBℂ]
    simp
  · intro heq
    have h1 : -Complex.I = (1 : ℂ) := by
      have := congrArg (· * (Complex.I + 1)) heq
      field_simp [hI_ne] at this
      exact this
    have hre := congrArg Complex.re h1
    simp at hre

/-- The diagonal ACE disturbance sensitivity transfer function `S_{ii}(s)` for area `i` of the
linearized equal-time-constant AGC system with frequency characteristics `βv`, frequency-bias gains
`b`, and common AGC time constant `τ'`. -/
noncomputable def agcDiagSensitivity
    (βv b : Fin N → ℝ) (τ' : ℝ) (i : Fin N) (s : ℂ) : ℂ :=
  -(((τ' : ℂ) * s) / ((τ' : ℂ) * s + 1)) *
    (1 - (((βv i - b i) / ∑ k, βv k : ℝ) : ℂ) *
      (((τ' : ℂ) * s) / ((τ' : ℂ) * s + (((∑ k, b k) / ∑ k, βv k : ℝ) : ℂ))))

/-- Definitional unfolding of `agcDiagSensitivity`. -/
theorem agcDiagSensitivity_def (βv b : Fin N → ℝ) (τ' : ℝ) (i : Fin N) :
    agcDiagSensitivity βv b τ' i = fun s ↦
      -(((τ' : ℂ) * s) / ((τ' : ℂ) * s + 1)) *
        (1 - (((βv i - b i) / ∑ k, βv k : ℝ) : ℂ) *
          (((τ' : ℂ) * s) / ((τ' : ℂ) * s + (((∑ k, b k) / ∑ k, βv k : ℝ) : ℂ)))) := by
  rfl

/-- Pointwise evaluation of `agcDiagSensitivity`. -/
@[simp, grind =]
theorem agcDiagSensitivity_apply (βv b : Fin N → ℝ) (τ' : ℝ) (i : Fin N) (s : ℂ) :
    agcDiagSensitivity βv b τ' i s =
      -(((τ' : ℂ) * s) / ((τ' : ℂ) * s + 1)) *
        (1 - (((βv i - b i) / ∑ k, βv k : ℝ) : ℂ) *
          (((τ' : ℂ) * s) / ((τ' : ℂ) * s + (((∑ k, b k) / ∑ k, βv k : ℝ) : ℂ)))) := by
  rfl

/-- The `(i, i)` diagonal entry of the matrix transfer function
`(τ' * s) • ((τ' * s) • 1 - B_ℂ)⁻¹ * B_ℂ` equals `agcDiagSensitivity βv b τ' i s` whenever
`τ' * s + 1 ≠ 0` and `τ' * s + α ≠ 0`. -/
theorem agcSensitivity_transfer_diag_eq [NeZero N] {βv b : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    {τ' : ℝ} {s : ℂ}
    (hs1 : (τ' : ℂ) * s + 1 ≠ 0)
    (hsα : (τ' : ℂ) * s + ((∑ k, b k) / (∑ k, βv k) : ℝ) ≠ 0) (i : Fin N) :
    let β := ∑ k, βv k
    let B : Matrix (Fin N) (Fin N) ℝ := -1 + vecMulVec (β⁻¹ • (βv - b)) (fun _ ↦ 1)
    let Bℂ : Matrix (Fin N) (Fin N) ℂ := B.map (algebraMap ℝ ℂ)
    (((τ' : ℂ) * s) • (((τ' : ℂ) * s) • (1 : Matrix (Fin N) (Fin N) ℂ) - Bℂ)⁻¹ * Bℂ) i i =
      agcDiagSensitivity βv b τ' i s := by
  simpa only [agcDiagSensitivity_apply, ↓reduceIte] using
    agcSensitivity_transfer_apply hβ hs1 hsα i i

/-- The high-frequency diagonal sensitivity gain `c_i = 1 - (βv i - b i) / β` is strictly positive
whenever `∀ k, 0 < βv k` and `0 < b i`. -/
theorem agcSensitivity_diag_highFreq_pos [NeZero N] {βv b : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    {i : Fin N} (hbi : 0 < b i) :
    0 < 1 - (βv i - b i) / ∑ k, βv k := by
  have hβpos : 0 < ∑ k, βv k := sum_pos_of_pos_sens hβ
  have hle : βv i ≤ ∑ k, βv k :=
    Finset.single_le_sum (fun k _ ↦ (hβ k).le) (Finset.mem_univ i)
  rw [sub_pos, div_lt_one hβpos]
  linarith

/-- Exact squared modulus of the diagonal sensitivity transfer function `S_{ii}(jω)` along the
imaginary axis `s = Complex.I * ω`, expressed in the dimensionless variable `u = (τ' * ω) ^ 2`. -/
theorem agcSensitivity_diag_norm_sq {βv b : Fin N → ℝ} {τ' ω : ℝ} {i : Fin N} :
    let β := ∑ k, βv k
    let α := (∑ k, b k) / β
    let c := 1 - (βv i - b i) / β
    ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ ^ 2 =
      ((τ' * ω) ^ 2 * (α ^ 2 + c ^ 2 * (τ' * ω) ^ 2)) /
        ((1 + (τ' * ω) ^ 2) * (α ^ 2 + (τ' * ω) ^ 2)) := by
  intro β α c
  set w : ℝ := τ' * ω
  have h1 : (τ' : ℂ) * (Complex.I * (ω : ℂ)) = (w : ℂ) * Complex.I := by
    simp only [w, Complex.ofReal_mul]
    ring
  have hnorm_sq : ∀ x y : ℝ, ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    intro x y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hfactor1 : ‖((w : ℂ) * Complex.I) / ((w : ℂ) * Complex.I + 1)‖ ^ 2 =
      w ^ 2 / (1 + w ^ 2) := by
    rw [norm_div, div_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hadd : (w : ℂ) * Complex.I + 1 = ((1 : ℝ) : ℂ) + (w : ℂ) * Complex.I := by
      simp [add_comm]
    rw [hadd, hnorm_sq 1 w, one_pow]
  by_cases hαw : α = 0 ∧ w = 0
  · rcases hαw with ⟨hα0, hw0⟩
    simp only [agcDiagSensitivity_apply, h1]
    change ‖-((w : ℂ) * Complex.I / ((w : ℂ) * Complex.I + 1)) *
      (1 - ↑((βv i - b i) / β) * ((w : ℂ) * Complex.I / ((w : ℂ) * Complex.I + (α : ℂ))))‖ ^ 2 = _
    simp only [hα0, hw0, Complex.ofReal_zero, zero_mul, zero_div, sub_zero, neg_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
  · have hden2_pos : 0 < α ^ 2 + w ^ 2 := by
      rcases not_and_or.mp hαw with hα | hw
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hα) (sq_nonneg w)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg α) (sq_pos_of_ne_zero hw)
    have hden2_ne : ((w : ℂ) * Complex.I + (α : ℂ)) ≠ 0 := by
      intro h
      have hsq : ‖(α : ℂ) + (w : ℂ) * Complex.I‖ ^ 2 = 0 := by
        rw [add_comm, h, norm_zero, zero_pow two_ne_zero]
      rw [hnorm_sq α w] at hsq
      linarith
    have hbracket : 1 - (((βv i - b i) / β : ℝ) : ℂ) *
        (((w : ℂ) * Complex.I) / ((w : ℂ) * Complex.I + (α : ℂ))) =
        ((α : ℂ) + (c * w : ℝ) * Complex.I) / ((α : ℂ) + (w : ℂ) * Complex.I) := by
      have hc : (c : ℂ) = 1 - (((βv i - b i) / β : ℝ) : ℂ) := by
        simp only [c, Complex.ofReal_sub, Complex.ofReal_one]
      have hden2_ne' : ((α : ℂ) + (w : ℂ) * Complex.I) ≠ 0 := by
        rwa [add_comm]
      rw [add_comm ((w : ℂ) * Complex.I) (α : ℂ)]
      field_simp [hden2_ne']
      simp only [Complex.ofReal_mul, hc]
      ring
    have hfactor2 : ‖1 - (((βv i - b i) / β : ℝ) : ℂ) *
        (((w : ℂ) * Complex.I) / ((w : ℂ) * Complex.I + (α : ℂ)))‖ ^ 2 =
        (α ^ 2 + c ^ 2 * w ^ 2) / (α ^ 2 + w ^ 2) := by
      rw [hbracket, norm_div, div_pow, hnorm_sq α (c * w), hnorm_sq α w, mul_pow]
    simp only [agcDiagSensitivity_apply, h1, norm_mul, norm_neg, mul_pow]
    rw [hfactor1, hfactor2, div_mul_div_comm]

/-- The algebraic function `F(u) = u * (α² + c² * u) / ((1 + u) * (α² + u))` for `u ≥ 0` is
uniformly bounded above by `1 + c²`. -/
private lemma sensitivity_rational_le_one_add_sq {α c u : ℝ} (hα : 0 < α) (hu : 0 ≤ u) :
    (u * (α ^ 2 + c ^ 2 * u)) / ((1 + u) * (α ^ 2 + u)) ≤ 1 + c ^ 2 := by
  have hden : 0 < (1 + u) * (α ^ 2 + u) :=
    mul_pos (by linarith) (by positivity)
  rw [div_le_iff₀ hden]
  have hdiff : (1 + c ^ 2) * ((1 + u) * (α ^ 2 + u)) - u * (α ^ 2 + c ^ 2 * u) =
      α ^ 2 + (1 + c ^ 2 + c ^ 2 * α ^ 2) * u + u ^ 2 + c ^ 2 * α ^ 2 := by
    ring
  have hnonneg : 0 ≤ α ^ 2 + (1 + c ^ 2 + c ^ 2 * α ^ 2) * u + u ^ 2 + c ^ 2 * α ^ 2 := by
    positivity
  linarith

/-- The frequency-response magnitude `ω ↦ ‖agcDiagSensitivity βv b τ' i (I * ω)‖` is bounded
above on `ℝ`. -/
theorem agcSensitivity_diag_norm_bddAbove [NeZero N] {βv b : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) {τ' : ℝ} {i : Fin N} :
    BddAbove (Set.range fun ω : ℝ ↦ ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖) := by
  set β := ∑ k, βv k
  set α := (∑ k, b k) / β
  set c := 1 - (βv i - b i) / β
  have hα : 0 < α := div_pos (sum_pos_of_pos_sens hb) (sum_pos_of_pos_sens hβ)
  refine ⟨Real.sqrt (1 + c ^ 2), ?_⟩
  rintro y ⟨ω, rfl⟩
  have hsq : ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ ^ 2 ≤ 1 + c ^ 2 := by
    rw [agcSensitivity_diag_norm_sq (βv := βv) (b := b) (τ' := τ') (ω := ω) (i := i)]
    exact sensitivity_rational_le_one_add_sq hα (sq_nonneg _)
  exact Real.le_sqrt_of_sq_le hsq

/-- **High-frequency asymptotics**: for `τ' > 0`, `∀ k, 0 < βv k`, and `∀ k, 0 < b k`, the
diagonal sensitivity magnitude `‖agcDiagSensitivity βv b τ' i (I * ω)‖` converges to
`c_i = 1 - (βv i - b i) / β` as `ω → +∞`. -/
theorem agcSensitivity_diag_tendsto_highFreq [NeZero N] {βv b : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) {τ' : ℝ} (hτ : 0 < τ') {i : Fin N} :
    Tendsto (fun ω : ℝ ↦ ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖)
      atTop (𝓝 (1 - (βv i - b i) / ∑ k, βv k)) := by
  set β := ∑ k, βv k
  set α := (∑ k, b k) / β
  set c := 1 - (βv i - b i) / β
  have hc_pos : 0 < c := agcSensitivity_diag_highFreq_pos hβ (hb i)
  have hu_atTop : Tendsto (fun ω : ℝ ↦ (τ' * ω) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (Tendsto.const_mul_atTop hτ tendsto_id)
  have hinv_zero : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hrat_u : Tendsto (fun u : ℝ ↦ (u * (α ^ 2 + c ^ 2 * u)) / ((1 + u) * (α ^ 2 + u)))
      atTop (𝓝 (c ^ 2)) := by
    have hrew : (fun u : ℝ ↦ (u * (α ^ 2 + c ^ 2 * u)) / ((1 + u) * (α ^ 2 + u))) =ᶠ[atTop]
        (fun u : ℝ ↦ (α ^ 2 * u⁻¹ + c ^ 2) / ((u⁻¹ + 1) * (α ^ 2 * u⁻¹ + 1))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hune : u ≠ 0 := hu.ne'
      field_simp [hune]
    rw [tendsto_congr' hrew]
    have hnum : Tendsto (fun u : ℝ ↦ α ^ 2 * u⁻¹ + c ^ 2) atTop (𝓝 (α ^ 2 * 0 + c ^ 2)) :=
      (hinv_zero.const_mul (α ^ 2)).add tendsto_const_nhds
    have hden1 : Tendsto (fun u : ℝ ↦ u⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
      hinv_zero.add tendsto_const_nhds
    have hden2 : Tendsto (fun u : ℝ ↦ α ^ 2 * u⁻¹ + 1) atTop (𝓝 (α ^ 2 * 0 + 1)) :=
      (hinv_zero.const_mul (α ^ 2)).add tendsto_const_nhds
    have hdiv : Tendsto (fun u : ℝ ↦ (α ^ 2 * u⁻¹ + c ^ 2) / ((u⁻¹ + 1) * (α ^ 2 * u⁻¹ + 1)))
        atTop (𝓝 ((α ^ 2 * 0 + c ^ 2) / ((0 + 1) * (α ^ 2 * 0 + 1)))) :=
      hnum.div (hden1.mul hden2) (by norm_num)
    simpa only [mul_zero, zero_add, mul_one, div_one] using hdiv
  have hsq_lim : Tendsto (fun ω : ℝ ↦ ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ ^ 2)
      atTop (𝓝 (c ^ 2)) :=
    (hrat_u.comp hu_atTop).congr fun ω ↦
      (agcSensitivity_diag_norm_sq (βv := βv) (b := b) (τ' := τ') (ω := ω) (i := i)).symm
  have hsqrt := (Real.continuous_sqrt.tendsto (c ^ 2)).comp hsq_lim
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hc_pos.le] using hsqrt

/-- The high-frequency gain `c_i = 1 - (βv i - b i) / β` is always a lower bound for the `H_∞`
norm `⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (I * ω)‖`. -/
theorem agcSensitivity_diag_highFreq_le_iSup [NeZero N] {βv b : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) {τ' : ℝ} (hτ : 0 < τ') {i : Fin N} :
    1 - (βv i - b i) / ∑ k, βv k ≤
      ⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ :=
  le_of_tendsto' (agcSensitivity_diag_tendsto_highFreq hβ hb hτ) fun ω ↦
    le_ciSup (agcSensitivity_diag_norm_bddAbove hβ hb) ω

/-- **Exact criterion for no finite-frequency resonance peak**: if `α² ≤ c_i² * (1 + α²)` where
`α = (∑ k, b k) / β` and `c_i = 1 - (βv i - b i) / β`, then
`‖agcDiagSensitivity βv b τ' i (I * ω)‖ ≤ c_i` for every `ω : ℝ`. -/
theorem agcSensitivity_diag_norm_le_highFreq [NeZero N] {βv b : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) {τ' : ℝ} {i : Fin N}
    (hcond : ((∑ k, b k) / ∑ k, βv k) ^ 2 ≤
      (1 - (βv i - b i) / ∑ k, βv k) ^ 2 * (1 + ((∑ k, b k) / ∑ k, βv k) ^ 2)) (ω : ℝ) :
    ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ ≤ 1 - (βv i - b i) / ∑ k, βv k := by
  set β := ∑ k, βv k
  set α := (∑ k, b k) / β
  set c := 1 - (βv i - b i) / β
  have hα : 0 < α := div_pos (sum_pos_of_pos_sens hb) (sum_pos_of_pos_sens hβ)
  have hc_pos : 0 < c := agcSensitivity_diag_highFreq_pos hβ (hb i)
  have hsq : ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ ^ 2 ≤ c ^ 2 := by
    rw [agcSensitivity_diag_norm_sq (βv := βv) (b := b) (τ' := τ') (ω := ω) (i := i)]
    set u : ℝ := (τ' * ω) ^ 2
    have hu : 0 ≤ u := sq_nonneg _
    have hden : 0 < (1 + u) * (α ^ 2 + u) := mul_pos (by linarith) (by positivity)
    rw [div_le_iff₀ hden]
    have hdiff : c ^ 2 * ((1 + u) * (α ^ 2 + u)) - u * (α ^ 2 + c ^ 2 * u) =
        c ^ 2 * α ^ 2 + (c ^ 2 * (1 + α ^ 2) - α ^ 2) * u := by
      ring
    have hnonneg : 0 ≤ c ^ 2 * α ^ 2 + (c ^ 2 * (1 + α ^ 2) - α ^ 2) * u :=
      add_nonneg (by positivity) (mul_nonneg (by linarith) hu)
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero hc_pos.le hsq

/-- **Repaired `H_∞` norm identity (no-resonance regime)**: whenever `α² ≤ c_i² * (1 + α²)`,
the `H_∞` norm of `agcDiagSensitivity βv b τ' i` equals its high-frequency gain
`|1 - (βv i - b i) / β|`. -/
theorem agcSensitivity_diag_iSup_eq_highFreq [NeZero N] {βv b : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) {τ' : ℝ} (hτ : 0 < τ') {i : Fin N}
    (hcond : ((∑ k, b k) / ∑ k, βv k) ^ 2 ≤
      (1 - (βv i - b i) / ∑ k, βv k) ^ 2 * (1 + ((∑ k, b k) / ∑ k, βv k) ^ 2)) :
    ⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ =
      |1 - (βv i - b i) / ∑ k, βv k| := by
  have hc_pos : 0 < 1 - (βv i - b i) / ∑ k, βv k := agcSensitivity_diag_highFreq_pos hβ (hb i)
  rw [abs_of_pos hc_pos]
  exact le_antisymm
    (ciSup_le fun ω ↦ agcSensitivity_diag_norm_le_highFreq hβ hb hcond ω)
    (agcSensitivity_diag_highFreq_le_iSup hβ hb hτ)

/-- **Overbiased and ideal tunings always attain their `H_∞` norm at high frequency**: whenever
`βv i ≤ b i`, the condition `α² ≤ c_i² * (1 + α²)` holds automatically, and
`⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (I * ω)‖ = |1 - (βv i - b i) / β|`. -/
theorem agcSensitivity_diag_iSup_eq_highFreq_of_overbiased [NeZero N] {βv b : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) {τ' : ℝ} (hτ : 0 < τ') {i : Fin N}
    (hover : βv i ≤ b i) :
    ⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ =
      |1 - (βv i - b i) / ∑ k, βv k| := by
  have hβpos : 0 < ∑ k, βv k := sum_pos_of_pos_sens hβ
  have hc_ge_one : 1 ≤ 1 - (βv i - b i) / ∑ k, βv k := by
    have hneg : (βv i - b i) / ∑ k, βv k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hβpos.le
    linarith
  have hc_sq_ge_one : 1 ≤ (1 - (βv i - b i) / ∑ k, βv k) ^ 2 := by nlinarith
  have hcond : ((∑ k, b k) / ∑ k, βv k) ^ 2 ≤
      (1 - (βv i - b i) / ∑ k, βv k) ^ 2 * (1 + ((∑ k, b k) / ∑ k, βv k) ^ 2) := by
    nlinarith [sq_nonneg ((∑ k, b k) / ∑ k, βv k)]
  exact agcSensitivity_diag_iSup_eq_highFreq hβ hb hτ hcond

/-- Exact algebraic peak characterization for `F(u) = u * (α² + c² * u) / ((1 + u) * (α² + u))`
on `[0, ∞)` in the resonant regime `A = α² - c² * (1 + α²) > 0`: at
`u_* = α² * (c² + √(c⁴ + A)) / A`, `F(u_*)` equals
`c² + α² * √(c⁴ + A) / ((1 + u_*) * (α² + u_*))`, strictly exceeds `c²`, and is the global
maximum of `F` on `[0, ∞)`. -/
private lemma sensitivity_rational_peak_spec {α c : ℝ} (hα : 0 < α)
    (hA : 0 < α ^ 2 - c ^ 2 * (1 + α ^ 2)) :
    let A := α ^ 2 - c ^ 2 * (1 + α ^ 2)
    let R := Real.sqrt (c ^ 4 + A)
    let uStar := α ^ 2 * (c ^ 2 + R) / A
    let peakSq := uStar * (α ^ 2 + c ^ 2 * uStar) / ((1 + uStar) * (α ^ 2 + uStar))
    0 < uStar ∧
      peakSq = c ^ 2 + α ^ 2 * R / ((1 + uStar) * (α ^ 2 + uStar)) ∧
      c ^ 2 < peakSq ∧
      ∀ u : ℝ, 0 ≤ u →
        u * (α ^ 2 + c ^ 2 * u) / ((1 + u) * (α ^ 2 + u)) ≤ peakSq := by
  intro A R uStar peakSq
  have hR_arg : 0 < c ^ 4 + A := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR_arg
  have hR_sq : R ^ 2 = c ^ 4 + A := Real.sq_sqrt hR_arg.le
  have hAne : A ≠ 0 := hA.ne'
  have hAuStar : A * uStar = α ^ 2 * (c ^ 2 + R) := mul_div_cancel₀ _ hAne
  have huStar_pos : 0 < uStar := div_pos (mul_pos (sq_pos_of_ne_zero hα.ne') (by positivity)) hA
  have hdenStar_pos : 0 < (1 + uStar) * (α ^ 2 + uStar) :=
    mul_pos (by linarith) (by positivity)
  have hdenStar_ne : (1 + uStar) * (α ^ 2 + uStar) ≠ 0 := hdenStar_pos.ne'
  have hroot : A * uStar ^ 2 = 2 * c ^ 2 * α ^ 2 * uStar + α ^ 4 := by
    calc
      A * uStar ^ 2 = (A * uStar) ^ 2 / A := by field_simp [hAne]
      _ = (α ^ 2 * (c ^ 2 + R)) ^ 2 / A := by rw [hAuStar]
      _ = α ^ 4 * (c ^ 4 + 2 * c ^ 2 * R + R ^ 2) / A := by ring
      _ = α ^ 4 * (2 * c ^ 4 + 2 * c ^ 2 * R + A) / A := by rw [hR_sq]; ring
      _ = 2 * c ^ 2 * α ^ 2 * (α ^ 2 * (c ^ 2 + R) / A) + α ^ 4 := by field_simp [hAne]
      _ = 2 * c ^ 2 * α ^ 2 * uStar + α ^ 4 := rfl
  have hpeak_eq : peakSq = c ^ 2 + α ^ 2 * R / ((1 + uStar) * (α ^ 2 + uStar)) := by
    simp only [peakSq]
    field_simp [hdenStar_ne]
    have hdiff : uStar * (α ^ 2 + c ^ 2 * uStar) - c ^ 2 * ((1 + uStar) * (α ^ 2 + uStar)) =
        A * uStar - c ^ 2 * α ^ 2 := by
      simp only [A]
      ring
    linarith [hdiff, hAuStar]
  have hpeak_gt : c ^ 2 < peakSq := by
    rw [hpeak_eq]
    have hadd : 0 < α ^ 2 * R / ((1 + uStar) * (α ^ 2 + uStar)) :=
      div_pos (mul_pos (sq_pos_of_ne_zero hα.ne') hR_pos) hdenStar_pos
    linarith
  refine ⟨huStar_pos, hpeak_eq, hpeak_gt, fun u hu ↦ ?_⟩
  have hden_pos : 0 < (1 + u) * (α ^ 2 + u) := mul_pos (by linarith) (by positivity)
  rw [div_le_iff₀ hden_pos]
  have hkey :
      (peakSq * ((1 + u) * (α ^ 2 + u)) - u * (α ^ 2 + c ^ 2 * u)) *
          ((1 + uStar) * (α ^ 2 + uStar)) =
        α ^ 2 * R * (u - uStar) ^ 2 := by
    have hmul_peak : peakSq * ((1 + uStar) * (α ^ 2 + uStar)) =
        uStar * (α ^ 2 + c ^ 2 * uStar) := by
      simp only [peakSq]
      exact div_mul_cancel₀ _ hdenStar_ne
    have h1 : (peakSq * ((1 + u) * (α ^ 2 + u)) - u * (α ^ 2 + c ^ 2 * u)) *
          ((1 + uStar) * (α ^ 2 + uStar)) =
        uStar * (α ^ 2 + c ^ 2 * uStar) * ((1 + u) * (α ^ 2 + u)) -
          u * (α ^ 2 + c ^ 2 * u) * ((1 + uStar) * (α ^ 2 + uStar)) := by
      calc
        (peakSq * ((1 + u) * (α ^ 2 + u)) - u * (α ^ 2 + c ^ 2 * u)) *
            ((1 + uStar) * (α ^ 2 + uStar))
            = (peakSq * ((1 + uStar) * (α ^ 2 + uStar))) * ((1 + u) * (α ^ 2 + u)) -
                u * (α ^ 2 + c ^ 2 * u) * ((1 + uStar) * (α ^ 2 + uStar)) := by ring
        _ = uStar * (α ^ 2 + c ^ 2 * uStar) * ((1 + u) * (α ^ 2 + u)) -
              u * (α ^ 2 + c ^ 2 * u) * ((1 + uStar) * (α ^ 2 + uStar)) := by rw [hmul_peak]
    rw [h1]
    have hpoly :
        uStar * (α ^ 2 + c ^ 2 * uStar) * ((1 + u) * (α ^ 2 + u)) -
          u * (α ^ 2 + c ^ 2 * u) * ((1 + uStar) * (α ^ 2 + uStar)) -
          (A * uStar - c ^ 2 * α ^ 2) * (u - uStar) ^ 2 =
        (u - uStar) * (A * uStar ^ 2 - 2 * c ^ 2 * α ^ 2 * uStar - α ^ 4) := by
      simp only [A]
      ring
    have hsub : A * uStar - c ^ 2 * α ^ 2 = α ^ 2 * R := by linarith [hAuStar]
    have hzero : A * uStar ^ 2 - 2 * c ^ 2 * α ^ 2 * uStar - α ^ 4 = 0 := by linarith [hroot]
    rw [hsub, hzero, mul_zero] at hpoly
    linarith
  have hnonneg_prod : 0 ≤ (peakSq * ((1 + u) * (α ^ 2 + u)) - u * (α ^ 2 + c ^ 2 * u)) *
      ((1 + uStar) * (α ^ 2 + uStar)) := by
    rw [hkey]
    positivity
  have hnonneg : 0 ≤ peakSq * ((1 + u) * (α ^ 2 + u)) - u * (α ^ 2 + c ^ 2 * u) :=
    nonneg_of_mul_nonneg_left hnonneg_prod hdenStar_pos
  linarith

/-- **Explicit resonant-peak evaluation**: in the strongly underbiased regime
`A_i = α² - c_i² * (1 + α²) > 0`, evaluating `‖agcDiagSensitivity βv b τ' i (I * ω)‖` at the
positive resonant frequency `ω_* = √(α² * (c_i² + √(c_i⁴ + A_i)) / A_i) / τ'` yields
`√(c_i² + α² * √(c_i⁴ + A_i) / ((1 + u_*) * (α² + u_*)))`, which strictly exceeds the
high-frequency gain `c_i`. -/
theorem agcSensitivity_diag_peak_eq [NeZero N] {βv b : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) {τ' : ℝ} (hτ : 0 < τ') {i : Fin N}
    (hres : 0 < ((∑ k, b k) / ∑ k, βv k) ^ 2 -
      (1 - (βv i - b i) / ∑ k, βv k) ^ 2 * (1 + ((∑ k, b k) / ∑ k, βv k) ^ 2)) :
    let β := ∑ k, βv k
    let α := (∑ k, b k) / β
    let c := 1 - (βv i - b i) / β
    let A := α ^ 2 - c ^ 2 * (1 + α ^ 2)
    let R := Real.sqrt (c ^ 4 + A)
    let uStar := α ^ 2 * (c ^ 2 + R) / A
    let ωStar := Real.sqrt uStar / τ'
    0 < ωStar ∧
      ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ =
        Real.sqrt (c ^ 2 + α ^ 2 * R / ((1 + uStar) * (α ^ 2 + uStar))) ∧
      c < ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ := by
  intro β α c A R uStar ωStar
  have hα : 0 < α := div_pos (sum_pos_of_pos_sens hb) (sum_pos_of_pos_sens hβ)
  obtain ⟨huStar_pos, hpeak_eq, hpeak_gt, _⟩ := sensitivity_rational_peak_spec hα hres
  have hωStar_pos : 0 < ωStar := div_pos (Real.sqrt_pos.mpr huStar_pos) hτ
  have hu_eq : (τ' * ωStar) ^ 2 = uStar := by
    have hτne : τ' ≠ 0 := hτ.ne'
    simp only [ωStar]
    rw [mul_div_cancel₀ _ hτne, Real.sq_sqrt huStar_pos.le]
  have hnorm_sq : ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ ^ 2 =
      c ^ 2 + α ^ 2 * R / ((1 + uStar) * (α ^ 2 + uStar)) := by
    rw [agcSensitivity_diag_norm_sq (βv := βv) (b := b) (τ' := τ') (ω := ωStar) (i := i), hu_eq]
    exact hpeak_eq
  have hnorm_eq : ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ =
      Real.sqrt (c ^ 2 + α ^ 2 * R / ((1 + uStar) * (α ^ 2 + uStar))) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hgt : c < ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ := by
    have hsq_lt : c ^ 2 < ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ ^ 2 := by
      rw [hnorm_sq, ← hpeak_eq]
      exact hpeak_gt
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt
  exact ⟨hωStar_pos, hnorm_eq, hgt⟩

/-- **Exact `H_∞` norm in the resonant strongly-underbiased regime**: when
`A_i = α² - c_i² * (1 + α²) > 0`, the `H_∞` norm `⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (I * ω)‖`
is strictly attained at the resonant frequency `ω_* = √(α² * (c_i² + √(c_i⁴ + A_i)) / A_i) / τ'`
and equals `√(c_i² + α² * √(c_i⁴ + A_i) / ((1 + u_*) * (α² + u_*)))`. -/
theorem agcSensitivity_diag_iSup_eq_peak [NeZero N] {βv b : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) {τ' : ℝ} (hτ : 0 < τ') {i : Fin N}
    (hres : 0 < ((∑ k, b k) / ∑ k, βv k) ^ 2 -
      (1 - (βv i - b i) / ∑ k, βv k) ^ 2 * (1 + ((∑ k, b k) / ∑ k, βv k) ^ 2)) :
    let β := ∑ k, βv k
    let α := (∑ k, b k) / β
    let c := 1 - (βv i - b i) / β
    let A := α ^ 2 - c ^ 2 * (1 + α ^ 2)
    let R := Real.sqrt (c ^ 4 + A)
    let uStar := α ^ 2 * (c ^ 2 + R) / A
    let ωStar := Real.sqrt uStar / τ'
    (⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖) =
        ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ ∧
      (⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖) =
        Real.sqrt (c ^ 2 + α ^ 2 * R / ((1 + uStar) * (α ^ 2 + uStar))) := by
  intro β α c A R uStar ωStar
  have hα : 0 < α := div_pos (sum_pos_of_pos_sens hb) (sum_pos_of_pos_sens hβ)
  obtain ⟨huStar_pos, hpeak_eq, _, hmax⟩ := sensitivity_rational_peak_spec hα hres
  obtain ⟨_, hnorm_eq, _⟩ := agcSensitivity_diag_peak_eq hβ hb hτ hres
  have hbdd := agcSensitivity_diag_norm_bddAbove hβ hb (τ' := τ') (i := i)
  have hle : ∀ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ ≤
      ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ := by
    intro ω
    have hsq : ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ ^ 2 ≤
        ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ ^ 2 := by
      rw [agcSensitivity_diag_norm_sq (βv := βv) (b := b) (τ' := τ') (ω := ω) (i := i)]
      have hstar_sq : ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ ^ 2 =
          uStar * (α ^ 2 + c ^ 2 * uStar) / ((1 + uStar) * (α ^ 2 + uStar)) := by
        rw [hnorm_eq, Real.sq_sqrt (by rw [← hpeak_eq]; positivity), hpeak_eq]
      rw [hstar_sq]
      exact hmax ((τ' * ω) ^ 2) (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hsup : (⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖) =
      ‖agcDiagSensitivity βv b τ' i (Complex.I * (ωStar : ℂ))‖ :=
    le_antisymm (ciSup_le hle) (le_ciSup hbdd ωStar)
  exact ⟨hsup, hsup.trans hnorm_eq⟩

/-- In the strongly underbiased regime `c_i² * (1 + α²) < α²`, the true `H_∞` norm strictly exceeds
the high-frequency gain `|1 - (βv i - b i) / β|`. -/
theorem agcSensitivity_diag_highFreq_lt_iSup [NeZero N] {βv b : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) {τ' : ℝ} (hτ : 0 < τ') {i : Fin N}
    (hres : 0 < ((∑ k, b k) / ∑ k, βv k) ^ 2 -
      (1 - (βv i - b i) / ∑ k, βv k) ^ 2 * (1 + ((∑ k, b k) / ∑ k, βv k) ^ 2)) :
    |1 - (βv i - b i) / ∑ k, βv k| <
      ⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖ := by
  have hc_pos : 0 < 1 - (βv i - b i) / ∑ k, βv k := agcSensitivity_diag_highFreq_pos hβ (hb i)
  rw [abs_of_pos hc_pos]
  obtain ⟨_, _, hgt⟩ := agcSensitivity_diag_peak_eq hβ hb hτ hres
  obtain ⟨hsup, _⟩ := agcSensitivity_diag_iSup_eq_peak hβ hb hτ hres
  exact hsup ▸ hgt

/-- **Exact necessary and sufficient condition for high-frequency `H_∞` attainment**: for `τ' > 0`,
`∀ k, 0 < βv k`, and `∀ k, 0 < b k`, the `H_∞` norm
`⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (I * ω)‖` equals `|1 - (βv i - b i) / β|` if and only if
`α² ≤ c_i² * (1 + α²)`. -/
theorem agcSensitivity_diag_iSup_eq_highFreq_iff [NeZero N] {βv b : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) (hb : ∀ k, 0 < b k) {τ' : ℝ} (hτ : 0 < τ') {i : Fin N} :
    let β := ∑ k, βv k
    let α := (∑ k, b k) / β
    let c := 1 - (βv i - b i) / β
    (⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' i (Complex.I * (ω : ℂ))‖) = |c| ↔
      α ^ 2 ≤ c ^ 2 * (1 + α ^ 2) := by
  intro β α c
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    have hlt := agcSensitivity_diag_highFreq_lt_iSup hβ hb hτ
      (by linarith : 0 < α ^ 2 - c ^ 2 * (1 + α ^ 2))
    exact hlt.ne' heq
  · exact agcSensitivity_diag_iSup_eq_highFreq hβ hb hτ

/-- **Counterexample to unconditional high-frequency `H_∞` attainment for strongly underbiased
tunings**: for `N = 2`, `βv = ![1, 3]`, `b = ![7 / 2, 1 / 2]`, `τ' = 1`, and area `i = 1`, we have
`β = 4`, `α = 1`, and high-frequency gain `c₁ = 3 / 8`, whereas at `ω = 1`,
`‖S_{11}(I)‖ ^ 2 = 73 / 256 > 36 / 256 = (3 / 8) ^ 2`; hence
`|1 - (βv 1 - b 1) / β| < ⨆ ω : ℝ, ‖S_{11}(jω)‖`. -/
theorem agcSensitivity_hInf_counterexample :
    let βv : Fin 2 → ℝ := ![1, 3]
    let b : Fin 2 → ℝ := ![7 / 2, 1 / 2]
    let τ' : ℝ := 1
    let β := ∑ k, βv k
    (∀ k, 0 < βv k) ∧ (∀ k, 0 < b k) ∧
      ‖agcDiagSensitivity βv b τ' 1 (Complex.I * (1 : ℂ))‖ ^ 2 = 73 / 256 ∧
      |1 - (βv 1 - b 1) / β| = 3 / 8 ∧
      |1 - (βv 1 - b 1) / β| <
        ⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' 1 (Complex.I * (ω : ℂ))‖ := by
  intro βv b τ' β
  have hβpos : ∀ k : Fin 2, 0 < βv k := fun k ↦ by fin_cases k <;> norm_num [βv]
  have hbpos : ∀ k : Fin 2, 0 < b k := fun k ↦ by fin_cases k <;> norm_num [b]
  have hβ_eq : β = 4 := by
    simp only [β, Fin.sum_univ_two, βv, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hb_sum : ∑ k : Fin 2, b k = 4 := by
    simp only [Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hα_eq : (∑ k : Fin 2, b k) / β = 1 := by
    rw [hb_sum, hβ_eq]
    norm_num
  have hc_eq : 1 - (βv 1 - b 1) / β = 3 / 8 := by
    simp only [hβ_eq, βv, b, Matrix.cons_val_one]
    norm_num
  have hnorm_at_one : ‖agcDiagSensitivity βv b τ' 1 (Complex.I * (1 : ℂ))‖ ^ 2 = 73 / 256 := by
    have hsq := agcSensitivity_diag_norm_sq (βv := βv) (b := b) (τ' := τ') (ω := 1) (i := 1)
    have hsq' : ‖agcDiagSensitivity βv b τ' 1 (Complex.I * (1 : ℂ))‖ ^ 2 =
        ((τ' * 1) ^ 2 * (((∑ k, b k) / β) ^ 2 + (1 - (βv 1 - b 1) / β) ^ 2 * (τ' * 1) ^ 2)) /
          ((1 + (τ' * 1) ^ 2) * (((∑ k, b k) / β) ^ 2 + (τ' * 1) ^ 2)) := by
      simpa only [Complex.ofReal_one] using hsq
    rw [hsq', hα_eq, hc_eq]
    norm_num [τ']
  have habs : |1 - (βv 1 - b 1) / β| = 3 / 8 := by
    rw [hc_eq]
    norm_num
  have hlt : |1 - (βv 1 - b 1) / β| <
      ⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' 1 (Complex.I * (ω : ℂ))‖ := by
    have hbdd := agcSensitivity_diag_norm_bddAbove hβpos hbpos (τ' := τ') (i := 1)
    have hle_sup : ‖agcDiagSensitivity βv b τ' 1 (Complex.I * (1 : ℂ))‖ ≤
        ⨆ ω : ℝ, ‖agcDiagSensitivity βv b τ' 1 (Complex.I * (ω : ℂ))‖ := by
      simpa only [Complex.ofReal_one] using le_ciSup hbdd 1
    have hgt : (3 / 8 : ℝ) < ‖agcDiagSensitivity βv b τ' 1 (Complex.I * (1 : ℂ))‖ := by
      have hsq_lt : (3 / 8 : ℝ) ^ 2 <
          ‖agcDiagSensitivity βv b τ' 1 (Complex.I * (1 : ℂ))‖ ^ 2 := by
        rw [hnorm_at_one]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt
    rw [habs]
    exact lt_of_lt_of_le hgt hle_sup
  exact ⟨hβpos, hbpos, hnorm_at_one, habs, hlt⟩

end ResponseToDisturbances

end Papers.arxiv_2105_09912
