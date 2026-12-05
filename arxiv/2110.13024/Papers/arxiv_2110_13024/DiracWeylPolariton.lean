/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13024.Defs
public import Papers.arxiv_2110_13024.HermiteLadder
public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import Mathlib.Tactic.FinCases

/-!
# 2D Dirac, 3D Magnetic Weyl, and Polariton Spectra

This module formalizes Sections 2.1, 2.2, and 2.4 of Pierre Delplace, *Berry-Chern monopoles and
spectral flows* (`arXiv:2110.13024v1`, CC BY 4.0):

* `diracSpinRotMatrix`, `dirac2DOp_conj_diracSpinRotMatrix`, `dirac2DTildeOp_comp_spinDilateEquiv`,
  `dirac2DTildeOp_bulkState`, `dirac2DTildeOp_zeroMode`: unitary spin-rotation of the 2D Dirac
  operator into bosonic ladder form `E [[λ, a†], [a, -λ]]`, discrete bulk spectrum
  `E_n^± = ± E √(λ² + n + 1)`, and chiral zero mode `E_{-1} = ħ c k_y`.
* `weyl3DOp`, `piX_comm_piY`, `weylAnnihilOp_comp_weylCreateOp_sub`,
  `weylAnnihilOp_eq_scaledAnnihilOpY_sub_I_mul_X`, `weyl3DOp_eq_ladder`, `weyl3DOp_zeroMode`,
  `weyl3DOp_bulkState`: symmetric-gauge minimal coupling on `𝓢(ℝ × ℝ, ℂ)`, repaired footnote 2
  `1 / √2` and `√2 ℓ_B` scaling, Landau-ladder reduction, chiral LLL mode `c ħ k_z`, and all
  discrete bulk Landau levels.
* `polaritonFreqPlus`, `polaritonFreqMinus`, `polaritonSymbol_det_sub_smul`,
  `polaritonOp_flatMode_pos`, `polaritonOp_chiralMode_neg`, `polaritonOp_bulkMode_pos`,
  `polaritonOp_bulkMode_neg`: polariton symbol spectrum (correcting the `|2γ|²` typo to `‖γ‖²`)
  and exact bulk + interface eigenmodes for `m(y) = ± β y`.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory SchwartzMap
open scoped ComplexConjugate LineDeriv

namespace Papers.arxiv_2110_13024

/-! ### Spin-matrix operator algebra and 2D Dirac fermion spectrum -/

/-- Composition law `(A ⊗ S) ∘ (B ⊗ T) = (A * B) ⊗ (S ∘ T)` for `spinMatrixOp`. -/
theorem spinMatrixOp_comp {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (S T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    spinMatrixOp A S ∘L spinMatrixOp B T = spinMatrixOp (A * B) (S ∘L T) := by
  ext ψ i; simp only [ContinuousLinearMap.comp_apply, spinMatrixOp_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]; rw [Finset.sum_comm]

private lemma spinMatrixOp_smul {N : ℕ} (c : ℂ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    spinMatrixOp (c • M) T = c • spinMatrixOp M T := by
  ext ψ i; simp only [spinMatrixOp_apply, smul_apply, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.smul_sum, smul_smul]

private lemma spinMatrixOp_smul_right {N : ℕ} (c : ℂ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    spinMatrixOp M (c • T) = c • spinMatrixOp M T := by
  ext ψ i; simp only [spinMatrixOp_apply, smul_apply, Pi.smul_apply, Finset.smul_sum,
    smul_smul, mul_comm _ c]

/-- The cyclic spin-rotation unitary matrix `R = (√2)⁻¹ [[1, -i], [1, i]]` (`eq:H_Dop` L186). -/
def diracSpinRotMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, -Complex.I; 1, Complex.I]

theorem diracSpinRotMatrix_def :
    diracSpinRotMatrix = ((Real.sqrt 2 : ℂ)⁻¹) • !![1, -Complex.I; 1, Complex.I] := (rfl)

private lemma diracSpinRotMatrix_conj_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    diracSpinRotMatrix * M * star diracSpinRotMatrix =
      (2 : ℂ)⁻¹ • (!![1, -Complex.I; 1, Complex.I] * M * !![1, 1; Complex.I, -Complex.I]) := by
  have hs : star (!![1, -Complex.I; 1, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, 1; Complex.I, -Complex.I] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [diracSpinRotMatrix_def, star_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal, hs,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq]

/-- `diracSpinRotMatrix` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem diracSpinRotMatrix_mem_unitaryGroup :
    diracSpinRotMatrix ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 := diracSpinRotMatrix_conj_eq (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [Matrix.mul_one] at h1; rw [h1]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `R σ_x R* = σ_y`, `R σ_y R* = σ_z`, `R σ_z R* = σ_x`. -/
theorem diracSpinRotMatrix_mul_pauli :
    diracSpinRotMatrix * !![0, 1; 1, 0] * star diracSpinRotMatrix =
      !![0, -Complex.I; Complex.I, 0] ∧
    diracSpinRotMatrix * !![0, -Complex.I; Complex.I, 0] * star diracSpinRotMatrix =
      !![1, 0; 0, -1] ∧
    diracSpinRotMatrix * !![1, 0; 0, -1] * star diracSpinRotMatrix = !![0, 1; 1, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [diracSpinRotMatrix_conj_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf

/-- Unitary spin rotation `R H_D R* = H̃_D` transforming `dirac2DOp` into `dirac2DTildeOp`
(`eq:H_Dop`, L186–191). -/
theorem dirac2DOp_conj_diracSpinRotMatrix (c β ky hbar : ℝ) :
    spinMatrixOp diracSpinRotMatrix (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ∘L
        dirac2DOp c β ky hbar ∘L
        spinMatrixOp (star diracSpinRotMatrix) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) =
      dirac2DTildeOp c β ky hbar := by
  obtain ⟨hRx, hRy, hRz⟩ := diracSpinRotMatrix_mul_pauli
  rw [dirac2DOp_def]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, spinMatrixOp_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, ← Matrix.mul_assoc, hRx, hRy, hRz]
  have h1 : (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.I • !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : (!![(hbar * c * ky : ℂ), 0; 0, -(hbar * c * ky : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
      ((c : ℂ) * (hbar : ℂ) * (ky : ℂ)) • !![1, 0; 0, -1] := by
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul] <;> ring
  rw [h1, spinMatrixOp_smul, smul_smul,
    show (c : ℂ) * (hbar : ℂ) * Complex.I = (hbar * c : ℂ) * Complex.I by ring,
    ← spinMatrixOp_smul_right,
    ← spinMatrixOp_smul _ !![1, 0; 0, -1], ← h2,
    show (c : ℂ) ^ 2 * (β : ℂ) = (β * c ^ 2 : ℂ) by ring,
    ← spinMatrixOp_smul_right, dirac2DTildeOp_def]
  abel

/-- Component 0 of `ezawaOp 1 1 (2 * λ)`: `(H_op ψ)_0 = a† ψ_1 + λ ψ_0`. -/
theorem ezawaOp_one_one_apply_zero (lam : ℝ) (ψ : Fin 2 → 𝓢(ℝ, ℂ)) :
    ezawaOp 1 1 (2 * lam) ψ 0 = createOp (ψ 1) + (lam : ℂ) • ψ 0 := by
  rw [ezawaOp_apply, ezawaDiffAdjOp_apply, ezawaDiffOp_apply]; ext x
  simp only [Nat.reduceAdd, Fin.isValue, Fin.sum_univ_two, spinPlus_apply, Fin.val_zero,
    Fin.val_one, zero_add, ↓reduceIte, pow_one, zero_smul, add_zero, spinMinus_apply,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, spinProj_def, Nat.cast_one, CharP.cast_eq_zero,
    sub_zero, spinLadderWeight_def, add_apply, smul_apply, smul_eq_mul]
  rw [mul_one, Real.sqrt_one]; push_cast; ring

/-- Component 1 of `ezawaOp 1 1 (2 * λ)`: `(H_op ψ)_1 = a ψ_0 - λ ψ_1`. -/
theorem ezawaOp_one_one_apply_one (lam : ℝ) (ψ : Fin 2 → 𝓢(ℝ, ℂ)) :
    ezawaOp 1 1 (2 * lam) ψ 1 = annihilOp (ψ 0) - (lam : ℂ) • ψ 1 := by
  rw [ezawaOp_apply, ezawaDiffAdjOp_apply, ezawaDiffOp_apply]; ext x
  simp only [Nat.reduceAdd, Fin.isValue, Fin.sum_univ_two, spinPlus_apply, Fin.val_one,
    Fin.val_zero, Nat.reduceEqDiff, ↓reduceIte, zero_smul, add_zero, pow_one, spinMinus_apply,
    zero_add, spinProj_def, Nat.cast_one, spinLadderWeight_def, add_apply, sub_apply, smul_apply,
    smul_eq_mul]
  norm_num [Real.sqrt_one]; ring

/-- Spinor dilation equivalence `(ψ₀, ψ₁) ↦ (x ↦ ψ₀(x/ℓ), x ↦ ψ₁(x/ℓ))`. -/
def spinDilateEquiv (ℓ : ℝ) (hℓ : ℓ ≠ 0) : (Fin 2 → 𝓢(ℝ, ℂ)) ≃L[ℂ] (Fin 2 → 𝓢(ℝ, ℂ)) :=
  ContinuousLinearEquiv.piCongrRight fun _ ↦ dilateSchwartzCLE ℓ hℓ

@[simp] theorem spinDilateEquiv_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) (ψ : Fin 2 → 𝓢(ℝ, ℂ)) (i : Fin 2) :
    spinDilateEquiv ℓ hℓ ψ i = dilateSchwartzCLE ℓ hℓ (ψ i) := (rfl)

/-- Equivalence of `dirac2DTildeOp c β ky hbar` (with `ℓ = √(ħ / (β c))`) with
`E • ezawaOp 1 1 (2 * λ)` (`eq:H_Dop` L219–226). -/
theorem dirac2DTildeOp_comp_spinDilateEquiv {c β ky hbar : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hhbar : 0 < hbar) :
    let ℓ : ℝ := Real.sqrt (hbar / (β * c))
    let hℓ : ℓ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    let calE : ℝ := Real.sqrt 2 * hbar * c / ℓ
    let lam : ℝ := ℓ * ky / Real.sqrt 2
    dirac2DTildeOp c β ky hbar ∘L (spinDilateEquiv ℓ hℓ : _ →L[ℂ] _) =
      (calE : ℂ) • ((spinDilateEquiv ℓ hℓ : _ →L[ℂ] _) ∘L ezawaOp 1 1 (2 * lam)) := by
  intro ℓ hℓ calE lam
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ
  have hs2r : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hs2r
  have h1 : (hbar * c * ky : ℂ) = (calE : ℂ) * (lam : ℂ) := by
    dsimp only [calE, lam]; push_cast; field_simp
  have hbc : β * c ^ 2 = hbar * c / ℓ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hhbar.ne', hβ.ne', hc.ne']
  have h2 (x : ℝ) : (β * c ^ 2 : ℂ) * (x : ℂ) =
      (calE : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * ((x / ℓ : ℝ) : ℂ)) := by
    exact_mod_cast show β * c ^ 2 * x = calE * ((Real.sqrt 2)⁻¹ * (x / ℓ)) by
      dsimp only [calE]; rw [hbc]; field_simp [hs2r, hℓ]
  have h3 : (hbar * c : ℂ) * (ℓ⁻¹ : ℂ) = (calE : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
    dsimp only [calE]; push_cast; field_simp
  refine ContinuousLinearMap.ext fun (ψ : Fin 2 → 𝓢(ℝ, ℂ)) ↦
    funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · ext x
    change dirac2DTildeOp c β ky hbar (spinDilateEquiv ℓ hℓ ψ) 0 x =
      (calE : ℂ) * spinDilateEquiv ℓ hℓ (ezawaOp 1 1 (2 * lam) ψ) 0 x
    simp only [dirac2DTildeOp_apply_zero, spinDilateEquiv_apply, dilateSchwartzCLE_apply,
      ezawaOp_one_one_apply_zero, add_apply, smul_apply, smul_eq_mul, createOp_apply,
      deriv_dilateSchwartzCLE]
    rw [h1, ← mul_assoc (β * c ^ 2 : ℂ), h2 x, ← mul_assoc (hbar * c : ℂ), h3]; ring
  · ext x
    change dirac2DTildeOp c β ky hbar (spinDilateEquiv ℓ hℓ ψ) 1 x =
      (calE : ℂ) * spinDilateEquiv ℓ hℓ (ezawaOp 1 1 (2 * lam) ψ) 1 x
    simp only [dirac2DTildeOp_apply_one, spinDilateEquiv_apply, dilateSchwartzCLE_apply,
      ezawaOp_one_one_apply_one, sub_apply, smul_apply, smul_eq_mul, annihilOp_apply,
      deriv_dilateSchwartzCLE]
    rw [h1, ← mul_assoc (β * c ^ 2 : ℂ), h2 x, ← mul_assoc (hbar * c : ℂ), h3]; ring

/-- The bulk Dirac-Ezawa ansatz eigenstate `Ψ_n^±` (`eq:anzatz_dirac` L233–244) with
`E_n^± = s √(λ² + n + 1)` (`s = ±1`). -/
def ezawaDiracBulkState (lam s : ℝ) (n : ℕ) : Fin 2 → 𝓢(ℝ, ℂ) :=
  ![((s * Real.sqrt (lam ^ 2 + (n : ℝ) + 1) + lam : ℝ) : ℂ) • hermiteSchwartzC (n + 1),
    (Real.sqrt ((n : ℝ) + 1) : ℂ) • hermiteSchwartzC n]

theorem ezawaDiracBulkState_ne_zero (lam s : ℝ) (n : ℕ) : ezawaDiracBulkState lam s n ≠ 0 := by
  intro h; have h1 := congrFun h 1
  simp only [ezawaDiracBulkState, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply,
    smul_eq_zero] at h1
  rcases h1 with hc | hz
  · exact (Real.sqrt_pos.mpr (by positivity)).ne' (Complex.ofReal_eq_zero.mp hc)
  · exact hermiteSchwartzC_ne_zero n hz

/-- Discrete bulk spectrum `E_n^± = ± √(λ² + n + 1)` of `ezawaOp 1 1 (2 * λ)` (`eq:anzatz_dirac`
L244). -/
theorem ezawaOp_one_one_bulkState (lam s : ℝ) (hs : s ^ 2 = 1) (n : ℕ) :
    ezawaOp 1 1 (2 * lam) (ezawaDiracBulkState lam s n) =
      ((s * Real.sqrt (lam ^ 2 + (n : ℝ) + 1) : ℝ) : ℂ) • ezawaDiracBulkState lam s n := by
  have hEsqC : ((s : ℂ) * (Real.sqrt (lam ^ 2 + (n : ℝ) + 1) : ℂ)) ^ 2 =
      (lam : ℂ) ^ 2 + (n : ℂ) + 1 := by
    exact_mod_cast show (s * Real.sqrt (lam ^ 2 + (n : ℝ) + 1)) ^ 2 = lam ^ 2 + (n : ℝ) + 1 by
      rw [mul_pow, hs, one_mul, Real.sq_sqrt (by positivity)]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [ezawaOp_one_one_apply_zero, ezawaDiracBulkState, Matrix.cons_val_one,
      Matrix.cons_val_zero, Pi.smul_apply, map_smul, createOp_hermiteSchwartzC, smul_smul,
      ← add_smul]
    congr 1; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; linear_combination -hEsqC
  · simp only [ezawaOp_one_one_apply_one, ezawaDiracBulkState, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, map_smul, annihilOp_hermiteSchwartzC, Nat.add_sub_cancel,
      smul_smul, ← sub_smul]
    congr 1; push_cast; ring

/-- The `(n + 1, n)` Hermite sector admits a nonzero eigenstate of `ezawaOp 1 1 (2 * λ)`
with eigenvalue `E : ℝ` iff `E² = λ² + n + 1`. -/
theorem ezawaOp_one_one_sector_eigenvalue_iff (lam E : ℝ) (n : ℕ) :
    (∃ α₁ α₀ : ℂ, (α₁ ≠ 0 ∨ α₀ ≠ 0) ∧
      ezawaOp 1 1 (2 * lam) ![α₁ • hermiteSchwartzC (n + 1), α₀ • hermiteSchwartzC n] =
        (E : ℂ) • ![α₁ • hermiteSchwartzC (n + 1), α₀ • hermiteSchwartzC n]) ↔
      E ^ 2 = lam ^ 2 + (n : ℝ) + 1 := by
  have hnz : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : (Real.sqrt ((n : ℝ) + 1) : ℂ) ^ 2 = ((n : ℝ) + 1 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  constructor
  · rintro ⟨α₁, α₀, hne, h⟩
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [ezawaOp_one_one_apply_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, map_smul, createOp_hermiteSchwartzC, smul_smul, ← add_smul] at h0
    simp only [ezawaOp_one_one_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, map_smul, annihilOp_hermiteSchwartzC, Nat.add_sub_cancel, smul_smul,
      ← sub_smul, Nat.cast_add, Nat.cast_one] at h1
    have h0c := smul_left_injective ℂ (hermiteSchwartzC_ne_zero (n + 1)) h0
    have h1c := smul_left_injective ℂ (hermiteSchwartzC_ne_zero n) h1
    have hα₁ : α₁ ≠ 0 := fun hz ↦ hne.elim (· hz) fun ha ↦ ha (by
      rw [hz, mul_zero, add_zero, mul_zero] at h0c; exact (mul_eq_zero.mp h0c).resolve_right hnz)
    have hc : ((E : ℂ) ^ 2 - ((lam : ℂ) ^ 2 + (n : ℂ) + 1)) * α₁ = 0 := by
      linear_combination -(Real.sqrt ((n : ℝ) + 1) : ℂ) * h1c - ((E : ℂ) + (lam : ℂ)) * h0c +
        α₁ * hsq
    have hcr : ((E ^ 2 - (lam ^ 2 + (n : ℝ) + 1) : ℝ) : ℂ) = 0 := by
      push_cast; exact (mul_eq_zero.mp hc).resolve_right hα₁
    linarith [Complex.ofReal_eq_zero.mp hcr]
  · intro hE
    have hE' : E ^ 2 = (Real.sqrt (lam ^ 2 + (n : ℝ) + 1)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hE]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hE' with rfl | rfl
    · exact ⟨_, _, Or.inr hnz,
        by simpa [ezawaDiracBulkState] using ezawaOp_one_one_bulkState lam 1 (by norm_num) n⟩
    · exact ⟨_, _, Or.inr hnz,
        by simpa [ezawaDiracBulkState] using ezawaOp_one_one_bulkState lam (-1) (by norm_num) n⟩

/-- Explicit `n = 0` ground bulk state components (L250–257). -/
theorem ezawaDiracBulkState_zero_apply (lam s x : ℝ) :
    ezawaDiracBulkState lam s 0 0 x =
        ((s * Real.sqrt (lam ^ 2 + 1) + lam : ℝ) : ℂ) *
          ((Real.sqrt 2 * x * Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) ∧
      ezawaDiracBulkState lam s 0 1 x =
        ((Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · simp only [ezawaDiracBulkState, Matrix.cons_val_zero, Nat.cast_zero, add_zero, zero_add,
      smul_apply, hermiteSchwartzC_apply, TauCeti.hermiteFunction_one_eq, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow]
  · simp only [ezawaDiracBulkState, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_zero,
      zero_add, Real.sqrt_one, Complex.ofReal_one, one_smul, hermiteSchwartzC_apply,
      TauCeti.hermiteFunction_zero]

/-- The chiral zero-mode `n = -1` state `Ψ_{-1} = (|0⟩, 0)^T` (`eq:psi-1`, L263–285). -/
def ezawaDiracZeroMode : Fin 2 → 𝓢(ℝ, ℂ) := ![hermiteSchwartzC 0, 0]

theorem ezawaDiracZeroMode_ne_zero : ezawaDiracZeroMode ≠ 0 := fun h ↦
  hermiteSchwartzC_ne_zero 0 (by simpa [ezawaDiracZeroMode] using congrFun h 0)

/-- The chiral zero-mode eigenvalue equation `ezawaOp 1 1 (2 * λ) Ψ_{-1} = λ Ψ_{-1}`
(`eq:psi-1`, L289). -/
theorem ezawaOp_one_one_zeroMode (lam : ℝ) :
    ezawaOp 1 1 (2 * lam) ezawaDiracZeroMode = (lam : ℂ) • ezawaDiracZeroMode := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [ezawaOp_one_one_apply_zero]; simp [ezawaDiracZeroMode]
  · rw [ezawaOp_one_one_apply_one]; simp [ezawaDiracZeroMode]

/-- Bulk eigenstates and eigenvalues of `dirac2DTildeOp c β ky hbar`. -/
theorem dirac2DTildeOp_bulkState {c β ky hbar : ℝ} (hc : 0 < c) (hβ : 0 < β) (hhbar : 0 < hbar)
    (s : ℝ) (hs : s ^ 2 = 1) (n : ℕ) :
    let ℓ : ℝ := Real.sqrt (hbar / (β * c))
    let hℓ : ℓ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    let calE : ℝ := Real.sqrt 2 * hbar * c / ℓ
    let lam : ℝ := ℓ * ky / Real.sqrt 2
    let Ψ := spinDilateEquiv ℓ hℓ (ezawaDiracBulkState lam s n)
    Ψ ≠ 0 ∧ dirac2DTildeOp c β ky hbar Ψ =
      ((calE * (s * Real.sqrt (lam ^ 2 + (n : ℝ) + 1)) : ℝ) : ℂ) • Ψ := by
  intro ℓ hℓ calE lam Ψ
  refine ⟨fun h ↦ ezawaDiracBulkState_ne_zero lam s n
    ((spinDilateEquiv ℓ hℓ).injective (by simpa [Ψ] using h)), ?_⟩
  have hcomp := congrArg (· (ezawaDiracBulkState lam s n))
    (dirac2DTildeOp_comp_spinDilateEquiv (ky := ky) hc hβ hhbar)
  dsimp only [ℓ, calE, lam, Ψ] at hcomp ⊢
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hcomp
  rw [ezawaOp_one_one_bulkState _ s hs n, map_smul, smul_smul, ← Complex.ofReal_mul] at hcomp
  exact hcomp

/-- Chiral zero-mode eigenstate of `dirac2DTildeOp c β ky hbar` with dispersive branch
`E_{-1} = ħ c k_y`. -/
theorem dirac2DTildeOp_zeroMode {c β ky hbar : ℝ} (hc : 0 < c) (hβ : 0 < β) (hhbar : 0 < hbar) :
    let ℓ : ℝ := Real.sqrt (hbar / (β * c))
    let hℓ : ℓ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    let Ψ : Fin 2 → 𝓢(ℝ, ℂ) := ![dilatedHermiteSchwartzC ℓ hℓ 0, 0]
    Ψ ≠ 0 ∧ dirac2DTildeOp c β ky hbar Ψ = ((hbar * c * ky : ℝ) : ℂ) • Ψ := by
  intro ℓ hℓ Ψ
  refine ⟨fun h ↦ dilatedHermiteSchwartzC_ne_zero ℓ hℓ 0 (by simpa [Ψ] using congrFun h 0), ?_⟩
  have hbc : (β * c ^ 2 : ℂ) = (hbar * c : ℂ) * (ℓ⁻¹ : ℂ) ^ 2 := by
    exact_mod_cast show β * c ^ 2 = hbar * c * (ℓ⁻¹) ^ 2 by
      rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp [hhbar.ne', hβ.ne', hc.ne']
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> ext x
  · simp [Ψ, smul_eq_mul]
  · simp [Ψ, hbc, deriv_dilatedHermiteSchwartzC_zero ℓ hℓ x]; ring

/-! ### 3D Weyl semi-metal in a constant magnetic field on `𝓢(ℝ × ℝ, ℂ)` -/

private def fstCLM2D : (ℝ × ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
private def sndCLM2D : (ℝ × ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Position multiplication by `x` on `𝓢(ℝ × ℝ, ℂ)`. -/
def posX2D : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ fstCLM2D
/-- Position multiplication by `y` on `𝓢(ℝ × ℝ, ℂ)`. -/
def posY2D : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ sndCLM2D
/-- Partial derivative `∂_x` on `𝓢(ℝ × ℝ, ℂ)`. -/
def dxOp2D : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ × ℝ, ℂ) ((1, 0) : ℝ × ℝ)
/-- Partial derivative `∂_y` on `𝓢(ℝ × ℝ, ℂ)`. -/
def dyOp2D : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ × ℝ, ℂ) ((0, 1) : ℝ × ℝ)

@[simp] theorem posX2D_apply (u : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) : posX2D u p = (p.1 : ℂ) * u p := by
  rw [posX2D, SchwartzMap.smulLeftCLM_apply_apply fstCLM2D.hasTemperateGrowth]
  rfl
@[simp] theorem posY2D_apply (u : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) : posY2D u p = (p.2 : ℂ) * u p := by
  rw [posY2D, SchwartzMap.smulLeftCLM_apply_apply sndCLM2D.hasTemperateGrowth]
  rfl
@[simp] theorem dxOp2D_apply (u : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    dxOp2D u p = fderiv ℝ u p ((1, 0) : ℝ × ℝ) := by
  rw [dxOp2D, LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
@[simp] theorem dyOp2D_apply (u : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    dyOp2D u p = fderiv ℝ u p ((0, 1) : ℝ × ℝ) := by
  rw [dyOp2D, LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]

private lemma lineDeriv_comp_smulLeft_clm (L : (ℝ × ℝ) →L[ℝ] ℂ) (v : ℝ × ℝ) (hv : L v = 1) :
    LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ × ℝ, ℂ) v ∘L SchwartzMap.smulLeftCLM ℂ ⇑L -
      SchwartzMap.smulLeftCLM ℂ ⇑L ∘L LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ × ℝ, ℂ) v =
      ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) := by
  ext u p
  have h := congrArg (· p) (SchwartzMap.lineDerivOp_smulLeftCLM L.hasTemperateGrowth u v)
  have h1 : SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ (⇑L) x v) u p = u p := by
    simp [ContinuousLinearMap.fderiv, hv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LineDeriv.lineDerivOpCLM_apply, h, add_apply]; rw [h1]; ring

private lemma dxOp2D_comm_dyOp2D : dxOp2D ∘L dyOp2D - dyOp2D ∘L dxOp2D = 0 := by
  ext u; simp [dxOp2D, dyOp2D, LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_comm]
private lemma posX2D_comm_posY2D : posX2D ∘L posY2D - posY2D ∘L posX2D = 0 := by
  ext u p; simp [mul_left_comm]
private lemma dxOp2D_comm_posX2D :
    dxOp2D ∘L posX2D - posX2D ∘L dxOp2D = ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) :=
  lineDeriv_comp_smulLeft_clm fstCLM2D (1, 0) (by simp [fstCLM2D])
private lemma dyOp2D_comm_posY2D :
    dyOp2D ∘L posY2D - posY2D ∘L dyOp2D = ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) :=
  lineDeriv_comp_smulLeft_clm sndCLM2D (0, 1) (by simp [sndCLM2D])

/-- Gauge-covariant minimal-coupling momentum `π_x = -i ħ ∂_x + (e B / 2) y` (L326). -/
def piX (hbar e B : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (-Complex.I * (hbar : ℂ)) • dxOp2D + ((e * B / 2 : ℝ) : ℂ) • posY2D
/-- Gauge-covariant minimal-coupling momentum `π_y = -i ħ ∂_y - (e B / 2) x` (L326). -/
def piY (hbar e B : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (-Complex.I * (hbar : ℂ)) • dyOp2D - ((e * B / 2 : ℝ) : ℂ) • posX2D

/-- Canonical magnetic-momentum commutator `[π_x, π_y] = i ħ e B Id` (L328). -/
theorem piX_comm_piY (hbar e B : ℝ) :
    piX hbar e B ∘L piY hbar e B - piY hbar e B ∘L piX hbar e B =
      (Complex.I * (hbar * e * B : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) := by
  ext u
  have h1' := sub_eq_zero.mp (by simpa using congrArg (· u) dxOp2D_comm_dyOp2D)
  have h2' := eq_add_of_sub_eq' (by simpa using congrArg (· u) dxOp2D_comm_posX2D)
  have h3' := eq_add_of_sub_eq' (by simpa using congrArg (· u) dyOp2D_comm_posY2D)
  have h4' := sub_eq_zero.mp (by simpa using congrArg (· u) posX2D_comm_posY2D)
  simp only [piX, piY, sub_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul,
    h1', h2', h3', h4']; push_cast; module

/-- Magnetic-length form `[π_x, π_y] = i (ħ / ℓ_B)² Id` for `ℓ_B = √(ħ / (e B))` (L328). -/
theorem piX_comm_piY_ellB {hbar e B : ℝ} (hhbar : 0 < hbar) (he : 0 < e) (hB : 0 < B) :
    let ellB : ℝ := Real.sqrt (hbar / (e * B))
    piX hbar e B ∘L piY hbar e B - piY hbar e B ∘L piX hbar e B =
      (Complex.I * ((hbar / ellB) ^ 2 : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) := by
  intro ellB; rw [piX_comm_piY]
  rw [show (hbar * e * B : ℂ) = ((hbar / ellB) ^ 2 : ℂ) by
    exact_mod_cast show hbar * e * B = (hbar / ellB) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hhbar.ne', he.ne', hB.ne']]

/-- Magnetic Weyl annihilation operator `a_W = (ℓ_B / (√2 ħ)) (π_x + i π_y)` (L330). -/
def weylAnnihilOp (hbar e B : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ((Real.sqrt (hbar / (e * B)) / (Real.sqrt 2 * hbar) : ℝ) : ℂ) •
    (piX hbar e B + Complex.I • piY hbar e B)
/-- Magnetic Weyl creation operator `a_W† = (ℓ_B / (√2 ħ)) (π_x - i π_y)` (L330). -/
def weylCreateOp (hbar e B : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ((Real.sqrt (hbar / (e * B)) / (Real.sqrt 2 * hbar) : ℝ) : ℂ) •
    (piX hbar e B - Complex.I • piY hbar e B)

/-- Canonical commutation relation `[a_W, a_W†] = Id` for the 3D Weyl Landau ladder (L332). -/
theorem weylAnnihilOp_comp_weylCreateOp_sub {hbar e B : ℝ} (hhbar : 0 < hbar) (he : 0 < e)
    (hB : 0 < B) :
    weylAnnihilOp hbar e B ∘L weylCreateOp hbar e B -
        weylCreateOp hbar e B ∘L weylAnnihilOp hbar e B =
      ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) := by
  rw [weylAnnihilOp, weylCreateOp, comm_add_sub_smul]
  have hcm : piX hbar e B ∘L (Complex.I • piY hbar e B) -
      (Complex.I • piY hbar e B) ∘L piX hbar e B =
      Complex.I • (piX hbar e B ∘L piY hbar e B - piY hbar e B ∘L piX hbar e B) := by
    ext u; simp [smul_sub]
  rw [hcm, piX_comm_piY]
  have hr : (Real.sqrt (hbar / (e * B)) / (Real.sqrt 2 * hbar)) ^ 2 * (hbar * e * B) = 1 / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    field_simp [hhbar.ne', he.ne', hB.ne']
  ext u; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
  rw [show (-2 * ((Real.sqrt (hbar / (e * B)) / (Real.sqrt 2 * hbar) : ℝ) : ℂ) ^ 2) *
      (Complex.I * (Complex.I * (hbar * e * B : ℂ))) = 1 by
    calc _ = -2 * (Complex.I * Complex.I) * (((Real.sqrt (hbar / (e * B)) /
            (Real.sqrt 2 * hbar)) ^ 2 * (hbar * e * B) : ℝ) : ℂ) := by push_cast; ring
      _ = 1 := by rw [Complex.I_mul_I, hr]; push_cast; norm_num, one_smul]

/-- Rescaled 2D harmonic oscillator annihilation operator along `x` at length `ℓ`. -/
def scaledAnnihilOpX2D (ℓ : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ((ℓ⁻¹ : ℂ) • posX2D + (ℓ : ℂ) • dxOp2D)
/-- Rescaled 2D harmonic oscillator annihilation operator along `y` at length `ℓ`. -/
def scaledAnnihilOpY2D (ℓ : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ((ℓ⁻¹ : ℂ) • posY2D + (ℓ : ℂ) • dyOp2D)

/-- Repaired footnote 2 decomposition (L332): in symmetric gauge `A = (B/2)(y, -x, 0)`,
`a_W = (1/√2)(a_y(√2 ℓ_B) - i a_x(√2 ℓ_B))` (correcting the missing `1/√2` and `√2` in L332). -/
theorem weylAnnihilOp_eq_scaledAnnihilOpY_sub_I_mul_X {hbar e B : ℝ} (hhbar : 0 < hbar)
    (he : 0 < e) (hB : 0 < B) :
    let ellB : ℝ := Real.sqrt (hbar / (e * B))
    weylAnnihilOp hbar e B = ((Real.sqrt 2 : ℂ)⁻¹) •
      (scaledAnnihilOpY2D (Real.sqrt 2 * ellB) -
        Complex.I • scaledAnnihilOpX2D (Real.sqrt 2 * ellB)) := by
  intro ellB
  have hℓc : (ellB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hhc : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar.ne'
  have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have heB : ((e * B : ℝ) : ℂ) = (hbar : ℂ) / (ellB : ℂ) ^ 2 := by
    exact_mod_cast show e * B = hbar / ellB ^ 2 by
      rw [Real.sq_sqrt (by positivity), div_div_cancel₀ hhbar.ne']
  ext u p; simp only [weylAnnihilOp, piX, piY, scaledAnnihilOpY2D, scaledAnnihilOpX2D,
    smul_apply, add_apply, sub_apply, posX2D_apply, posY2D_apply, smul_eq_mul]
  change ((ellB / (Real.sqrt 2 * hbar) : ℝ) : ℂ) * _ = _
  rw [show ((e * B / 2 : ℝ) : ℂ) = ((e * B : ℝ) : ℂ) / 2 by push_cast; ring, heB]
  push_cast; field_simp; rw [hs2sq]; ring_nf; rw [Complex.I_sq]; ring

/-- Lift a 2×2 matrix and a scalar operator on `𝓢(ℝ × ℝ, ℂ)` to spinor space. -/
def spinMatrixOp2D (M : Matrix (Fin 2) (Fin 2) ℂ) (T : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)) :
    (Fin 2 → 𝓢(ℝ × ℝ, ℂ)) →L[ℂ] (Fin 2 → 𝓢(ℝ × ℝ, ℂ)) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : Fin 2, M i j • (T.comp (ContinuousLinearMap.proj j))
@[simp] theorem spinMatrixOp2D_apply (M : Matrix (Fin 2) (Fin 2) ℂ)
    (T : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)) (ψ : Fin 2 → 𝓢(ℝ × ℝ, ℂ)) (i : Fin 2) :
    spinMatrixOp2D M T ψ i = ∑ j : Fin 2, M i j • T (ψ j) := by simp [spinMatrixOp2D]

/-- The 3D Weyl semi-metal Hamiltonian in an axial magnetic field `B = -B e_z` (L320–340). -/
def weyl3DOp (c kz hbar e B : ℝ) : (Fin 2 → 𝓢(ℝ × ℝ, ℂ)) →L[ℂ] (Fin 2 → 𝓢(ℝ × ℝ, ℂ)) :=
  spinMatrixOp2D !![(c * hbar * kz : ℂ), 0; 0, -(c * hbar * kz : ℂ)]
      (ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ)) +
    spinMatrixOp2D !![0, 1; 0, 0] ((c : ℂ) • (piX hbar e B - Complex.I • piY hbar e B)) +
    spinMatrixOp2D !![0, 0; 1, 0] ((c : ℂ) • (piX hbar e B + Complex.I • piY hbar e B))

/-- Reduction of `weyl3DOp` to `E_0 [[λ, a_W†], [a_W, -λ]]` (`eq:H_Wop`, L333–341). -/
theorem weyl3DOp_eq_ladder {c kz hbar e B : ℝ} (hhbar : 0 < hbar) (he : 0 < e) (hB : 0 < B) :
    let ellB : ℝ := Real.sqrt (hbar / (e * B))
    let calE : ℝ := Real.sqrt 2 * c * hbar / ellB
    let lam : ℝ := kz * ellB / Real.sqrt 2
    weyl3DOp c kz hbar e B =
      (calE : ℂ) •
        (spinMatrixOp2D !![(lam : ℂ), 0; 0, -(lam : ℂ)]
            (ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ)) +
          spinMatrixOp2D !![0, 1; 0, 0] (weylCreateOp hbar e B) +
          spinMatrixOp2D !![0, 0; 1, 0] (weylAnnihilOp hbar e B)) := by
  intro ellB calE lam
  have hℓpos : 0 < ellB := Real.sqrt_pos.mpr (by positivity)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : (c * hbar * kz : ℂ) = (calE : ℂ) * (lam : ℂ) := by
    exact_mod_cast show c * hbar * kz = calE * lam by
      dsimp only [calE, lam]; field_simp [hℓpos.ne', hs2]
  have h2 : (c : ℂ) =
      (calE : ℂ) * ((Real.sqrt (hbar / (e * B)) / (Real.sqrt 2 * hbar) : ℝ) : ℂ) := by
    exact_mod_cast show c = calE * (ellB / (Real.sqrt 2 * hbar)) by
      dsimp only [calE]; field_simp [hℓpos.ne', hs2, hhbar.ne']
  refine ContinuousLinearMap.ext fun ψ ↦ funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
  · ext x; simp only [weyl3DOp, weylCreateOp, weylAnnihilOp, add_apply, smul_apply, Pi.add_apply,
      Pi.smul_apply, spinMatrixOp2D_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      ContinuousLinearMap.id_apply, smul_eq_mul]; rw [h1, h2]; ring

/-- Separable 2D Hermite Schwartz state `|m, n⟩_ℓ(x, y) = ψ_m(x/ℓ) ψ_n(y/ℓ) / |ℓ|`. -/
def hermite2DSchwartzC (ℓ : ℝ) (hℓ : ℓ ≠ 0) (m n : ℕ) : 𝓢(ℝ × ℝ, ℂ) :=
  SchwartzMap.prodSMul (dilatedHermiteSchwartzR ℓ hℓ m) (dilatedHermiteSchwartzC ℓ hℓ n)

@[simp] theorem hermite2DSchwartzC_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) (m n : ℕ) (p : ℝ × ℝ) :
    hermite2DSchwartzC ℓ hℓ m n p =
      (dilatedHermiteSchwartzR ℓ hℓ m p.1 : ℂ) * dilatedHermiteSchwartzC ℓ hℓ n p.2 := by
  simp [hermite2DSchwartzC, SchwartzMap.prodSMul_apply, Complex.real_smul]

theorem hermite2DSchwartzC_ne_zero (ℓ : ℝ) (hℓ : ℓ ≠ 0) (m n : ℕ) :
    hermite2DSchwartzC ℓ hℓ m n ≠ 0 := by
  intro h
  have hsq : (Real.sqrt |ℓ|)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr hℓ)).ne'
  have hm_ne : ∃ x₀ : ℝ, dilatedHermiteSchwartzR ℓ hℓ m x₀ ≠ 0 := by
    by_contra hc; push Not at hc; apply hermiteSchwartzC_ne_zero m; ext x
    have h0 := hc (x * ℓ)
    rw [dilatedHermiteSchwartzR_apply, mul_div_cancel_right₀ _ hℓ, mul_eq_zero] at h0
    simp [hermiteSchwartzC_apply, h0.resolve_left hsq]
  obtain ⟨x₀, hx₀⟩ := hm_ne; apply dilatedHermiteSchwartzC_ne_zero ℓ hℓ n; ext y
  have h0 := congrArg (· (x₀, y)) h; rw [hermite2DSchwartzC_apply, zero_apply, mul_eq_zero] at h0
  exact h0.resolve_left (Complex.ofReal_ne_zero.mpr hx₀)

private lemma dxOp2D_prodSMul (f : 𝓢(ℝ, ℝ)) (g : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) :
    dxOp2D (SchwartzMap.prodSMul f g) p = ((deriv (⇑f) p.1 : ℝ) : ℂ) * g p.2 := by
  rw [dxOp2D_apply, show ((1, 0) : ℝ × ℝ) = ((1 : ℝ), (0 : ℝ)) from rfl,
    ← SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_prodSMul,
    LineDeriv.lineDerivOp_left_zero, SchwartzMap.prodSMul_zero, add_zero,
    SchwartzMap.prodSMul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    (f.hasDerivAt p.1).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    Complex.real_smul]

private lemma dyOp2D_prodSMul (f : 𝓢(ℝ, ℝ)) (g : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) :
    dyOp2D (SchwartzMap.prodSMul f g) p = (f p.1 : ℂ) * deriv (⇑g) p.2 := by
  rw [dyOp2D_apply, show ((0, 1) : ℝ × ℝ) = ((0 : ℝ), (1 : ℝ)) from rfl,
    ← SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_prodSMul,
    LineDeriv.lineDerivOp_left_zero, SchwartzMap.zero_prodSMul, zero_add,
    SchwartzMap.prodSMul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    (g.hasDerivAt p.2).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    Complex.real_smul]

/-- The 2D symmetric-gauge LLL ground state `|0, 0⟩_{√2 ℓ_B}` is annihilated by `weylAnnihilOp`. -/
theorem weylAnnihilOp_hermite2DSchwartzC_zero {hbar e B : ℝ} (hhbar : 0 < hbar) (he : 0 < e)
    (hB : 0 < B) :
    let ellB : ℝ := Real.sqrt (hbar / (e * B))
    let hℓ : Real.sqrt 2 * ellB ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.sqrt_pos.mpr (by positivity)).ne'
    weylAnnihilOp hbar e B (hermite2DSchwartzC (Real.sqrt 2 * ellB) hℓ 0 0) = 0 := by
  intro ellB hℓ; rw [weylAnnihilOp_eq_scaledAnnihilOpY_sub_I_mul_X hhbar he hB]
  let ℓ : ℝ := Real.sqrt 2 * ellB
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ
  have hX : scaledAnnihilOpX2D ℓ (hermite2DSchwartzC ℓ hℓ 0 0) = 0 := by
    ext p; simp only [scaledAnnihilOpX2D, smul_apply, add_apply, posX2D_apply,
      hermite2DSchwartzC, dxOp2D_prodSMul, SchwartzMap.prodSMul_apply, Complex.real_smul,
      deriv_dilatedHermiteSchwartzR_zero ℓ hℓ p.1, smul_eq_mul, zero_apply, mul_eq_zero]
    right; push_cast; field_simp; ring
  have hY : scaledAnnihilOpY2D ℓ (hermite2DSchwartzC ℓ hℓ 0 0) = 0 := by
    ext p; simp only [scaledAnnihilOpY2D, smul_apply, add_apply, posY2D_apply,
      hermite2DSchwartzC, dyOp2D_prodSMul, SchwartzMap.prodSMul_apply, Complex.real_smul,
      deriv_dilatedHermiteSchwartzC_zero ℓ hℓ p.2, smul_eq_mul, zero_apply, mul_eq_zero]
    right; field_simp; ring
  change ((Real.sqrt 2 : ℂ)⁻¹) • (scaledAnnihilOpY2D ℓ (hermite2DSchwartzC ℓ hℓ 0 0) -
    Complex.I • scaledAnnihilOpX2D ℓ (hermite2DSchwartzC ℓ hℓ 0 0)) = 0
  rw [hX, hY, smul_zero, sub_zero, smul_zero]

private lemma abstract_ladder_annihil_pow {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
    (A C : E →L[ℂ] E) (hcomm : A ∘L C - C ∘L A = ContinuousLinearMap.id ℂ E)
    (v₀ : E) (hv₀ : A v₀ = 0) :
    ∀ n : ℕ, A ((C ^ n) v₀) = (n : ℂ) • (C ^ (n - 1)) v₀
  | 0 => by simp [hv₀]
  | n + 1 => by
    have hAC (x : E) : A (C x) = x + C (A x) := by
      have h := congrArg (· x) hcomm
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      exact eq_add_of_sub_eq h
    rw [Nat.add_sub_cancel, pow_succ', mul_apply_eq_comp, hAC,
      abstract_ladder_annihil_pow A C hcomm v₀ hv₀ n, map_smul, ← mul_apply_eq_comp, ← pow_succ']
    rcases n with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ', mul_apply_eq_comp]
      calc C ((C ^ m) v₀) + ((m + 1 : ℕ) : ℂ) • C ((C ^ m) v₀)
          = (1 : ℂ) • C ((C ^ m) v₀) + ((m + 1 : ℕ) : ℂ) • C ((C ^ m) v₀) := by rw [one_smul]
        _ = ((1 : ℂ) + ((m + 1 : ℕ) : ℂ)) • C ((C ^ m) v₀) := (add_smul _ _ _).symm
        _ = ((m + 1 + 1 : ℕ) : ℂ) • C ((C ^ m) v₀) := by push_cast; rw [add_comm (1 : ℂ)]

private lemma abstract_ladder_annihil_pow_cancel {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
    (A C : E →L[ℂ] E) (hcomm : A ∘L C - C ∘L A = ContinuousLinearMap.id ℂ E)
    (v₀ : E) (hv₀ : A v₀ = 0) :
    ∀ n : ℕ, (A ^ n) ((C ^ n) v₀) = (Nat.factorial n : ℂ) • v₀
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, mul_apply_eq_comp, abstract_ladder_annihil_pow A C hcomm v₀ hv₀ (n + 1),
      Nat.add_sub_cancel, map_smul, abstract_ladder_annihil_pow_cancel A C hcomm v₀ hv₀ n,
      smul_smul, Nat.factorial_succ, Nat.cast_mul]

/-- The `n`-th Landau level normalized state `((a_W†)^n / √(n!)) |0, 0⟩_{√2 ℓ_B}` of `weyl3DOp`. -/
def weylLandauState (hbar e B : ℝ) (hhbar : 0 < hbar) (he : 0 < e) (hB : 0 < B)
    (n : ℕ) : 𝓢(ℝ × ℝ, ℂ) :=
  let ellB : ℝ := Real.sqrt (hbar / (e * B))
  let hℓ : Real.sqrt 2 * ellB ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.sqrt_pos.mpr (by positivity)).ne'
  ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹) •
    (weylCreateOp hbar e B ^ n) (hermite2DSchwartzC (Real.sqrt 2 * ellB) hℓ 0 0)

theorem weylLandauState_ne_zero {hbar e B : ℝ} (hhbar : 0 < hbar) (he : 0 < e) (hB : 0 < B)
    (n : ℕ) : weylLandauState hbar e B hhbar he hB n ≠ 0 := by
  intro h
  let ellB : ℝ := Real.sqrt (hbar / (e * B))
  let hℓ : Real.sqrt 2 * ellB ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfac : (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne')
  have hpow : (weylCreateOp hbar e B ^ n) (hermite2DSchwartzC (Real.sqrt 2 * ellB) hℓ 0 0) = 0 :=
    (smul_eq_zero.mp h).resolve_left hfac
  have h0 := congrArg (weylAnnihilOp hbar e B ^ n) hpow
  rw [map_zero, abstract_ladder_annihil_pow_cancel _ _
    (weylAnnihilOp_comp_weylCreateOp_sub hhbar he hB) _
    (weylAnnihilOp_hermite2DSchwartzC_zero hhbar he hB)] at h0
  exact hermite2DSchwartzC_ne_zero _ hℓ 0 0
    ((smul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))

theorem weylAnnihilOp_weylLandauState {hbar e B : ℝ} (hhbar : 0 < hbar) (he : 0 < e) (hB : 0 < B)
    (n : ℕ) :
    weylAnnihilOp hbar e B (weylLandauState hbar e B hhbar he hB n) =
      (Real.sqrt (n : ℝ) : ℂ) • weylLandauState hbar e B hhbar he hB (n - 1) := by
  dsimp only [weylLandauState]
  rw [map_smul, abstract_ladder_annihil_pow _ _ (weylAnnihilOp_comp_weylCreateOp_sub hhbar he hB)
    _ (weylAnnihilOp_hermite2DSchwartzC_zero hhbar he hB), smul_smul, smul_smul]
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel]; congr 1
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul hm1.le,
      Complex.ofReal_mul, mul_inv]
    have hsm : (Real.sqrt ((m : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm1).ne'
    have hsq : (Real.sqrt ((m : ℝ) + 1) : ℂ) ^ 2 = ((m + 1 : ℕ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hm1.le]; push_cast; rfl
    rw [← hsq]; field_simp [hsm]

theorem weylCreateOp_weylLandauState {hbar e B : ℝ} (hhbar : 0 < hbar) (he : 0 < e) (hB : 0 < B)
    (n : ℕ) :
    weylCreateOp hbar e B (weylLandauState hbar e B hhbar he hB n) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • weylLandauState hbar e B hhbar he hB (n + 1) := by
  dsimp only [weylLandauState]
  rw [map_smul, ← mul_apply_eq_comp, ← pow_succ', smul_smul]
  congr 1
  have hm1 : 0 < (n : ℝ) + 1 := by positivity
  have hsm : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm1).ne'
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul hm1.le, Complex.ofReal_mul,
    mul_inv]
  calc (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹
      = ((Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹) *
          (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ := by rw [mul_inv_cancel₀ hsm, one_mul]
    _ = (Real.sqrt ((n : ℝ) + 1) : ℂ) *
          ((Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ * (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹) := by ring

/-- The 3D Weyl spectral-flow zero mode `(|0, 0⟩, 0)` with energy `c ħ k_z = E_0 λ` (L340–343). -/
theorem weyl3DOp_zeroMode {c kz hbar e B : ℝ} (hhbar : 0 < hbar) (he : 0 < e) (hB : 0 < B) :
    let ellB : ℝ := Real.sqrt (hbar / (e * B))
    let hℓ : Real.sqrt 2 * ellB ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.sqrt_pos.mpr (by positivity)).ne'
    let Ψ : Fin 2 → 𝓢(ℝ × ℝ, ℂ) := ![hermite2DSchwartzC (Real.sqrt 2 * ellB) hℓ 0 0, 0]
    Ψ ≠ 0 ∧ weyl3DOp c kz hbar e B Ψ = ((c * hbar * kz : ℝ) : ℂ) • Ψ := by
  intro ellB hℓ Ψ
  refine ⟨fun h ↦ hermite2DSchwartzC_ne_zero _ hℓ 0 0 (by simpa [Ψ] using congrFun h 0), ?_⟩
  have hann := weylAnnihilOp_hermite2DSchwartzC_zero hhbar he hB
  set calE : ℝ := Real.sqrt 2 * c * hbar / ellB
  set lam : ℝ := kz * ellB / Real.sqrt 2
  have hprod : (calE * lam : ℝ) = c * hbar * kz := by
    have hℓpos : 0 < ellB := Real.sqrt_pos.mpr (by positivity)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp only [calE, lam]; field_simp [hℓpos.ne', hs2]
  rw [weyl3DOp_eq_ladder (c := c) (kz := kz) hhbar he hB]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [Ψ, smul_apply, add_apply, Pi.smul_apply, Pi.add_apply, spinMatrixOp2D_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.id_apply, map_zero,
      smul_zero, zero_smul, add_zero, smul_smul]
    congr 1; rw [← Complex.ofReal_mul]; exact congrArg Complex.ofReal hprod
  · simp only [Ψ, smul_apply, add_apply, Pi.smul_apply, Pi.add_apply, spinMatrixOp2D_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, ContinuousLinearMap.id_apply, map_zero, smul_zero,
      zero_smul, add_zero, zero_add, one_smul]
    dsimp only [ellB] at hann ⊢; rw [hann, smul_zero]

/-- Discrete bulk Landau-level eigenstates of `weyl3DOp` with eigenvalues
`E_n^± = ± E_0 √(λ² + n + 1)` (`n : ℕ`, L333–343). -/
theorem weyl3DOp_bulkState {c kz hbar e B : ℝ} (hhbar : 0 < hbar) (he : 0 < e) (hB : 0 < B)
    (s : ℝ) (hs : s ^ 2 = 1) (n : ℕ) :
    let ellB : ℝ := Real.sqrt (hbar / (e * B))
    let calE : ℝ := Real.sqrt 2 * c * hbar / ellB
    let lam : ℝ := kz * ellB / Real.sqrt 2
    let Ψ : Fin 2 → 𝓢(ℝ × ℝ, ℂ) :=
      ![((s * Real.sqrt (lam ^ 2 + (n : ℝ) + 1) + lam : ℝ) : ℂ) •
          weylLandauState hbar e B hhbar he hB (n + 1),
        (Real.sqrt ((n : ℝ) + 1) : ℂ) • weylLandauState hbar e B hhbar he hB n]
    Ψ ≠ 0 ∧ weyl3DOp c kz hbar e B Ψ =
      ((calE * (s * Real.sqrt (lam ^ 2 + (n : ℝ) + 1)) : ℝ) : ℂ) • Ψ := by
  intro ellB calE lam Ψ
  refine ⟨fun h ↦ weylLandauState_ne_zero hhbar he hB n (by
    have h1 := congrFun h 1
    simp only [Ψ, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, smul_eq_zero] at h1
    exact h1.resolve_left (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')), ?_⟩
  have hEsqC : ((s : ℂ) * (Real.sqrt (lam ^ 2 + (n : ℝ) + 1) : ℂ)) ^ 2 =
      (lam : ℂ) ^ 2 + (n : ℂ) + 1 := by
    exact_mod_cast show (s * Real.sqrt (lam ^ 2 + (n : ℝ) + 1)) ^ 2 = lam ^ 2 + (n : ℝ) + 1 by
      rw [mul_pow, hs, one_mul, Real.sq_sqrt (by positivity)]
  rw [weyl3DOp_eq_ladder (c := c) (kz := kz) hhbar he hB]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [Ψ, smul_apply, add_apply, Pi.smul_apply, Pi.add_apply, spinMatrixOp2D_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.id_apply, map_smul,
      weylCreateOp_weylLandauState, weylAnnihilOp_weylLandauState, Nat.add_sub_cancel, smul_smul,
      zero_mul, one_mul, zero_smul, add_zero, zero_add]
    rw [← add_smul, smul_smul]; congr 1
    dsimp only [ellB, calE, lam] at hEsqC ⊢
    rw [show (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) = (n : ℂ) + 1 from by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl]
    push_cast at hEsqC ⊢
    linear_combination -((Real.sqrt 2 : ℂ) * c * hbar * (Real.sqrt (hbar / (e * B)) : ℂ)⁻¹) *
      hEsqC
  · simp only [Ψ, smul_apply, add_apply, Pi.smul_apply, Pi.add_apply, spinMatrixOp2D_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, ContinuousLinearMap.id_apply, map_smul,
      weylCreateOp_weylLandauState, weylAnnihilOp_weylLandauState, Nat.add_sub_cancel, smul_smul,
      zero_mul, one_mul, zero_smul, add_zero, zero_add]
    rw [← add_smul, smul_smul]; congr 1
    dsimp only [ellB, calE, lam]; push_cast; ring

/-! ### Polariton symbol eigenfrequencies and operator modes (Sec. 2.4, L866–896) -/

/-- Upper polariton symbol eigenfrequency `(c k_x + Ω)/2 + √(((c k_x - Ω)/2)² + ‖γ‖²)`
(correcting the `|2γ|²` typo of L888). -/
def polaritonFreqPlus (c kx Ω : ℝ) (γ : ℂ) : ℝ :=
  (c * kx + Ω) / 2 + Real.sqrt (((c * kx - Ω) / 2) ^ 2 + ‖γ‖ ^ 2)
/-- Lower polariton symbol eigenfrequency `(c k_x + Ω)/2 - √(((c k_x - Ω)/2)² + ‖γ‖²)`. -/
def polaritonFreqMinus (c kx Ω : ℝ) (γ : ℂ) : ℝ :=
  (c * kx + Ω) / 2 - Real.sqrt (((c * kx - Ω) / 2) ^ 2 + ‖γ‖ ^ 2)

/-- Characteristic determinant of `polaritonSymbol c kx Ω γ`. -/
theorem polaritonSymbol_det_sub_smul (c kx Ω : ℝ) (γ : ℂ) (ω : ℝ) :
    (polaritonSymbol c kx Ω γ - (ω : ℂ) • 1).det =
      ((ω - polaritonFreqPlus c kx Ω γ) * (ω - polaritonFreqMinus c kx Ω γ) : ℝ) := by
  rw [polaritonSymbol_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true, smul_eq_mul, mul_one, mul_zero,
    sub_zero, star_def]
  have hnsq : (‖γ‖ : ℂ) ^ 2 = γ * (starRingEnd ℂ) γ := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ ((c * kx - Ω) / 2) ^ 2 + ‖γ‖ ^ 2)
  have hreal : (ω - polaritonFreqPlus c kx Ω γ) * (ω - polaritonFreqMinus c kx Ω γ) =
      (c * kx - ω) * (Ω - ω) - ‖γ‖ ^ 2 := by
    dsimp only [polaritonFreqPlus, polaritonFreqMinus]; linear_combination -hsq
  rw [hreal]; push_cast; rw [mul_comm _ γ, ← hnsq]

/-- `ω` is an eigenvalue of `polaritonSymbol c kx Ω γ` iff `ω = ω_+` or `ω = ω_-`. -/
theorem polaritonSymbol_det_eq_zero_iff (c kx Ω : ℝ) (γ : ℂ) (ω : ℝ) :
    (polaritonSymbol c kx Ω γ - (ω : ℂ) • 1).det = 0 ↔
      ω = polaritonFreqPlus c kx Ω γ ∨ ω = polaritonFreqMinus c kx Ω γ := by
  rw [polaritonSymbol_det_sub_smul, Complex.ofReal_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Explicit nonzero eigenvector for `polaritonFreqPlus` (and `polaritonFreqMinus`). -/
theorem polaritonSymbol_exists_eigenvector (c kx Ω : ℝ) (γ : ℂ) (s : ℝ) (hs : s ^ 2 = 1) :
    let ω : ℝ := (c * kx + Ω) / 2 + s * Real.sqrt (((c * kx - Ω) / 2) ^ 2 + ‖γ‖ ^ 2)
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ polaritonSymbol c kx Ω γ *ᵥ v = (ω : ℂ) • v := by
  intro ω
  have hchar' : (ω - c * kx) * (ω - Ω) = ‖γ‖ ^ 2 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ ((c * kx - Ω) / 2) ^ 2 + ‖γ‖ ^ 2)
    have hdiff : (ω - c * kx) * (ω - Ω) = s ^ 2 *
        (Real.sqrt (((c * kx - Ω) / 2) ^ 2 + ‖γ‖ ^ 2)) ^ 2 - ((c * kx - Ω) / 2) ^ 2 := by
      dsimp only [ω]; ring
    rw [hdiff, hs, one_mul, hsq]; ring
  by_cases hγ : γ = 0
  · subst hγ
    rcases mul_eq_zero.mp (by simpa using hchar' : (ω - c * kx) * (ω - Ω) = 0) with h | h
    · refine ⟨![1, 0], fun hz ↦ one_ne_zero (α := ℂ) (by simpa using congrFun hz 0), ?_⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct, sub_eq_zero.mp h]
    · refine ⟨![0, 1], fun hz ↦ one_ne_zero (α := ℂ) (by simpa using congrFun hz 1), ?_⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct, sub_eq_zero.mp h]
  · refine ⟨![star γ, ((ω - c * kx : ℝ) : ℂ)],
        fun hz ↦ hγ (by simpa using congrFun hz 0), funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
    · simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct]; ring
    · simp only [polaritonSymbol_def, Matrix.mulVec, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.sum_univ_two,
        dotProduct, Pi.smul_apply, smul_eq_mul]
      have hnsq : γ * star γ = (‖γ‖ : ℂ) ^ 2 := by
        rw [star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hc : (((ω - c * kx) * (ω - Ω) : ℝ) : ℂ) = ((‖γ‖ ^ 2 : ℝ) : ℂ) :=
        congrArg (fun r : ℝ ↦ (r : ℂ)) hchar'
      push_cast at hc ⊢; rw [hnsq]; linear_combination -hc

private lemma inv_sqrt_inv_sq {β : ℝ} (hβ : 0 < β) :
    ((((Real.sqrt β)⁻¹ : ℝ) : ℂ)⁻¹) ^ 2 = (β : ℂ) := by
  rw [← Complex.ofReal_inv, inv_inv, ← Complex.ofReal_pow, Real.sq_sqrt hβ.le]

private lemma deriv_dilatedHermiteSchwartzC {β : ℝ} (hβ : 0 < β) (n : ℕ) (y : ℝ) :
    let ℓ : ℝ := (Real.sqrt β)⁻¹
    let hℓ : ℓ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hβ).ne'
    (ℓ : ℂ) * deriv (dilatedHermiteSchwartzC ℓ hℓ n) y =
      (Real.sqrt ((n : ℝ) / 2) : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n - 1) y -
        (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n + 1) y := by
  intro ℓ hℓ
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ
  have hadd := congrArg (· y) (scaledAnnihilOp_dilatedHermiteSchwartzC ℓ hℓ n)
  have hsub := congrArg (· y) (scaledCreateOp_dilatedHermiteSchwartzC ℓ hℓ n)
  simp only [scaledAnnihilOp_apply, scaledCreateOp_apply, smul_apply, smul_eq_mul] at hadd hsub
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdiff : ((Real.sqrt 2 : ℂ)⁻¹) * (2 * ((ℓ : ℂ) *
      deriv (dilatedHermiteSchwartzC ℓ hℓ n) y)) =
      (Real.sqrt (n : ℝ) : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n - 1) y -
        (Real.sqrt ((n : ℝ) + 1) : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n + 1) y := by
    linear_combination hadd - hsub
  have hhalf : (Real.sqrt ((n : ℝ) / 2) : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (n : ℝ) : ℂ) ∧
      (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) =
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
    constructor <;>
    · rw [Real.sqrt_div (by positivity), Complex.ofReal_div, div_eq_inv_mul]
  rw [hhalf.1, hhalf.2]
  have hs2_mul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs2
  calc (ℓ : ℂ) * deriv (dilatedHermiteSchwartzC ℓ hℓ n) y
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ / 2) *
          (2 * ((ℓ : ℂ) * deriv (dilatedHermiteSchwartzC ℓ hℓ n) y)) := by rw [hs2_mul]; ring
    _ = ((Real.sqrt 2 : ℂ) / 2) * (((Real.sqrt 2 : ℂ)⁻¹) *
          (2 * ((ℓ : ℂ) * deriv (dilatedHermiteSchwartzC ℓ hℓ n) y))) := by ring
    _ = ((Real.sqrt 2 : ℂ) / 2) *
          ((Real.sqrt (n : ℝ) : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n - 1) y -
            (Real.sqrt ((n : ℝ) + 1) : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n + 1) y) := by rw [hdiff]
    _ = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (n : ℝ) : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n - 1) y -
          (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt ((n : ℝ) + 1) : ℂ) *
            dilatedHermiteSchwartzC ℓ hℓ (n + 1) y := by
        have h2 : ((Real.sqrt 2 : ℂ) / 2) = (Real.sqrt 2 : ℂ)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [div_mul_eq_mul_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        rw [h2]; ring

/-- For `β > 0` and `sgn = 1`, `polaritonOp` has the localized flat interface mode
`(0, φ₀(y/ℓ))` with constant frequency `ω = Ω` (`ℓ = β⁻¹/²`, Sec. 2.4, correcting L889/894). -/
theorem polaritonOp_flatMode_pos (c kx Ω : ℝ) {β : ℝ} (hβ : 0 < β) :
    let ℓ : ℝ := (Real.sqrt β)⁻¹
    let hℓ : ℓ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hβ).ne'
    let ψ : Fin 2 → 𝓢(ℝ, ℂ) := ![0, dilatedHermiteSchwartzC ℓ hℓ 0]
    ψ ≠ 0 ∧ polaritonOp c kx Ω β 1 ψ = (Ω : ℂ) • ψ := by
  intro ℓ hℓ ψ
  refine ⟨fun h ↦ dilatedHermiteSchwartzC_ne_zero ℓ hℓ 0 (by simpa [ψ] using congrFun h 1),
    funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩ <;> ext y
  · simp only [ψ, polaritonOp_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_apply, Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [deriv_dilatedHermiteSchwartzC_zero ℓ hℓ y, inv_sqrt_inv_sq hβ]
    push_cast; ring
  · have hd0 : deriv (0 : 𝓢(ℝ, ℂ)) y = 0 := by simp
    simp only [ψ, polaritonOp_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      hd0, zero_apply, Pi.smul_apply, smul_apply, smul_eq_mul]
    ring

/-- For `β > 0` and `sgn = -1`, `polaritonOp` has the localized chiral mode
`(φ₀(y/ℓ), 0)` with dispersive frequency `ω = c k_x` (`ℓ = β⁻¹/²`, Sec. 2.4). -/
theorem polaritonOp_chiralMode_neg (c kx Ω : ℝ) {β : ℝ} (hβ : 0 < β) :
    let ℓ : ℝ := (Real.sqrt β)⁻¹
    let hℓ : ℓ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hβ).ne'
    let ψ : Fin 2 → 𝓢(ℝ, ℂ) := ![dilatedHermiteSchwartzC ℓ hℓ 0, 0]
    ψ ≠ 0 ∧ polaritonOp c kx Ω β (-1) ψ = ((c * kx : ℝ) : ℂ) • ψ := by
  intro ℓ hℓ ψ
  refine ⟨fun h ↦ dilatedHermiteSchwartzC_ne_zero ℓ hℓ 0 (by simpa [ψ] using congrFun h 0),
    funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩ <;> ext y
  · have hd0 : deriv (0 : 𝓢(ℝ, ℂ)) y = 0 := by simp
    simp only [ψ, polaritonOp_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      hd0, zero_apply, Pi.smul_apply, smul_apply, smul_eq_mul]
    push_cast; ring
  · simp only [ψ, polaritonOp_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      zero_apply, Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [deriv_dilatedHermiteSchwartzC_zero ℓ hℓ y, inv_sqrt_inv_sq hβ]
    push_cast; ring

private lemma polariton_bulk_ladder_terms {β : ℝ} (hβ : 0 < β) (n : ℕ) (y : ℝ) :
    let ℓ : ℝ := (Real.sqrt β)⁻¹
    let hℓ : ℓ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hβ).ne'
    (deriv (dilatedHermiteSchwartzC ℓ hℓ (n + 1)) y +
        (β : ℂ) * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n + 1) y) =
      (Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ) * dilatedHermiteSchwartzC ℓ hℓ n y) ∧
    (deriv (dilatedHermiteSchwartzC ℓ hℓ n) y -
        (β : ℂ) * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ n y) =
      -(Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n + 1) y) := by
  intro ℓ hℓ
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ
  have hℓsq : (ℓ⁻¹ : ℂ) ^ 2 = (β : ℂ) := inv_sqrt_inv_sq hβ
  have hℓ_one : (ℓ⁻¹ : ℂ) * (ℓ : ℂ) = 1 := inv_mul_cancel₀ hℓc
  have hadd := congrArg (· y) (scaledAnnihilOp_dilatedHermiteSchwartzC ℓ hℓ (n + 1))
  have hsub := congrArg (· y) (scaledCreateOp_dilatedHermiteSchwartzC ℓ hℓ n)
  simp only [scaledAnnihilOp_apply, scaledCreateOp_apply, Nat.add_sub_cancel, smul_apply,
    smul_eq_mul] at hadd hsub
  have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_one : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs2c
  have hsb : (Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ) =
      (Real.sqrt 2 : ℂ) * (ℓ⁻¹ : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
    exact_mod_cast show Real.sqrt (2 * β * ((n : ℝ) + 1)) =
        Real.sqrt 2 * ℓ⁻¹ * Real.sqrt ((n : ℝ) + 1) by
      dsimp only [ℓ]
      rw [inv_inv, Real.sqrt_mul (mul_nonneg (by norm_num) hβ.le), Real.sqrt_mul (by norm_num)]
  rw [hsb]
  refine ⟨?_, ?_⟩
  · have hadd' : ((Real.sqrt 2 : ℂ)⁻¹) *
        ((ℓ⁻¹ : ℂ) * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n + 1) y) +
          (ℓ : ℂ) * deriv (dilatedHermiteSchwartzC ℓ hℓ (n + 1)) y) =
        (Real.sqrt ((n : ℝ) + 1) : ℂ) * dilatedHermiteSchwartzC ℓ hℓ n y := by
      simpa [Nat.cast_add, Nat.cast_one] using hadd
    have hm := congrArg (((Real.sqrt 2 : ℂ) * (ℓ⁻¹ : ℂ)) * ·) hadd'
    calc deriv (dilatedHermiteSchwartzC ℓ hℓ (n + 1)) y +
          (β : ℂ) * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n + 1) y)
        = ((ℓ⁻¹ : ℂ) * (ℓ : ℂ)) * deriv (dilatedHermiteSchwartzC ℓ hℓ (n + 1)) y +
            (ℓ⁻¹ : ℂ) ^ 2 * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n + 1) y) := by
          rw [hℓ_one, hℓsq, one_mul]
      _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) *
            ((ℓ⁻¹ : ℂ) * ((ℓ⁻¹ : ℂ) * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n + 1) y) +
              (ℓ : ℂ) * deriv (dilatedHermiteSchwartzC ℓ hℓ (n + 1)) y)) := by
          rw [hs2_one, one_mul]; ring
      _ = ((Real.sqrt 2 : ℂ) * (ℓ⁻¹ : ℂ)) * (((Real.sqrt 2 : ℂ)⁻¹) *
            ((ℓ⁻¹ : ℂ) * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ (n + 1) y) +
              (ℓ : ℂ) * deriv (dilatedHermiteSchwartzC ℓ hℓ (n + 1)) y)) := by ring
      _ = (Real.sqrt 2 : ℂ) * (ℓ⁻¹ : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) *
            dilatedHermiteSchwartzC ℓ hℓ n y := by rw [hm]; ring
  · have hm := congrArg (-((Real.sqrt 2 : ℂ) * (ℓ⁻¹ : ℂ)) * ·) hsub
    calc deriv (dilatedHermiteSchwartzC ℓ hℓ n) y -
          (β : ℂ) * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ n y)
        = ((ℓ⁻¹ : ℂ) * (ℓ : ℂ)) * deriv (dilatedHermiteSchwartzC ℓ hℓ n) y -
            (ℓ⁻¹ : ℂ) ^ 2 * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ n y) := by
          rw [hℓ_one, hℓsq, one_mul]
      _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) *
            (-(ℓ⁻¹ : ℂ) * ((ℓ⁻¹ : ℂ) * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ n y) -
              (ℓ : ℂ) * deriv (dilatedHermiteSchwartzC ℓ hℓ n) y)) := by
          rw [hs2_one, one_mul]; ring
      _ = (-((Real.sqrt 2 : ℂ) * (ℓ⁻¹ : ℂ))) * (((Real.sqrt 2 : ℂ)⁻¹) *
            ((ℓ⁻¹ : ℂ) * ((y : ℂ) * dilatedHermiteSchwartzC ℓ hℓ n y) -
              (ℓ : ℂ) * deriv (dilatedHermiteSchwartzC ℓ hℓ n) y)) := by ring
      _ = -((Real.sqrt 2 : ℂ) * (ℓ⁻¹ : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) *
            dilatedHermiteSchwartzC ℓ hℓ (n + 1) y := by rw [hm]; ring

private lemma deriv_smul_schwartz (c : ℂ) (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    deriv (c • f) y = c * deriv (⇑f) y := by
  rw [show (⇑(c • f) : ℝ → ℂ) = fun z ↦ c * f z from funext fun z ↦ by simp [smul_eq_mul]]
  exact ((f.hasDerivAt y).const_mul c).deriv

/-- Bulk eigenmodes of `polaritonOp` for `sgn = 1` (`m(y) = +β y`) with dispersion
`ω_n^± = (c k_x + Ω)/2 ± √(((c k_x - Ω)/2)² + 2 β (n + 1))` (`Sec. 2.4`). -/
theorem polaritonOp_bulkMode_pos (c kx Ω : ℝ) {β : ℝ} (hβ : 0 < β) (s : ℝ) (hs : s ^ 2 = 1)
    (n : ℕ) :
    let ℓ : ℝ := (Real.sqrt β)⁻¹
    let hℓ : ℓ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hβ).ne'
    let ω : ℝ := (c * kx + Ω) / 2 + s * Real.sqrt (((c * kx - Ω) / 2) ^ 2 + 2 * β * ((n : ℝ) + 1))
    let ψ : Fin 2 → 𝓢(ℝ, ℂ) :=
      ![(Complex.I * (Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ)) • dilatedHermiteSchwartzC ℓ hℓ n,
        ((c * kx - ω : ℝ) : ℂ) • dilatedHermiteSchwartzC ℓ hℓ (n + 1)]
    ψ ≠ 0 ∧ polaritonOp c kx Ω β 1 ψ = (ω : ℂ) • ψ := by
  intro ℓ hℓ ω ψ
  have hchar : (ω - c * kx) * (ω - Ω) = 2 * β * ((n : ℝ) + 1) := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ ((c * kx - Ω) / 2) ^ 2 + 2 * β * ((n : ℝ) + 1))
    have hd : (ω - c * kx) * (ω - Ω) =
        s ^ 2 * (Real.sqrt (((c * kx - Ω) / 2) ^ 2 + 2 * β * ((n : ℝ) + 1))) ^ 2 -
          ((c * kx - Ω) / 2) ^ 2 := by dsimp only [ω]; ring
    rw [hd, hs, one_mul, hsq]; ring
  have hsqrt_ne : (Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨fun h ↦ dilatedHermiteSchwartzC_ne_zero ℓ hℓ n (by
    have h0 := congrFun h 0
    simp only [ψ, Matrix.cons_val_zero, Pi.zero_apply, smul_eq_zero] at h0
    exact h0.resolve_left (mul_ne_zero Complex.I_ne_zero hsqrt_ne)),
    funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩ <;> ext y
  · have hl := (polariton_bulk_ladder_terms hβ n y).1
    simp only [ψ, polaritonOp_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [deriv_smul_schwartz, eq_sub_of_add_eq hl]; push_cast; ring
  · have hl := (polariton_bulk_ladder_terms hβ n y).2
    simp only [ψ, polaritonOp_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, smul_apply, smul_eq_mul]
    have hsq : (Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ) ^ 2 =
        2 * (β : ℂ) * ((n : ℂ) + 1) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    have hcharC : (((ω - c * kx) * (ω - Ω) : ℝ) : ℂ) = ((2 * β * ((n : ℝ) + 1) : ℝ) : ℂ) :=
      congrArg (fun r : ℝ ↦ (r : ℂ)) hchar
    push_cast at hcharC
    rw [deriv_smul_schwartz, eq_add_of_sub_eq hl]; push_cast
    set s2 : ℂ := (Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ)
    have hs2 : s2 ^ 2 = ((ω : ℂ) - (c : ℂ) * kx) * ((ω : ℂ) - Ω) := by
      dsimp only [s2]; rw [hsq, ← hcharC]
    ring_nf; rw [Complex.I_sq, hs2]; ring

/-- Bulk eigenmodes of `polaritonOp` for `sgn = -1` (`m(y) = -β y`) with the same bulk
dispersion `ω_n^± = (c k_x + Ω)/2 ± √(((c k_x - Ω)/2)² + 2 β (n + 1))` (`Sec. 2.4`). -/
theorem polaritonOp_bulkMode_neg (c kx Ω : ℝ) {β : ℝ} (hβ : 0 < β) (s : ℝ) (hs : s ^ 2 = 1)
    (n : ℕ) :
    let ℓ : ℝ := (Real.sqrt β)⁻¹
    let hℓ : ℓ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hβ).ne'
    let ω : ℝ := (c * kx + Ω) / 2 + s * Real.sqrt (((c * kx - Ω) / 2) ^ 2 + 2 * β * ((n : ℝ) + 1))
    let ψ : Fin 2 → 𝓢(ℝ, ℂ) :=
      ![(Complex.I * (Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ)) •
          dilatedHermiteSchwartzC ℓ hℓ (n + 1),
        ((ω - c * kx : ℝ) : ℂ) • dilatedHermiteSchwartzC ℓ hℓ n]
    ψ ≠ 0 ∧ polaritonOp c kx Ω β (-1) ψ = (ω : ℂ) • ψ := by
  intro ℓ hℓ ω ψ
  have hchar : (ω - c * kx) * (ω - Ω) = 2 * β * ((n : ℝ) + 1) := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ ((c * kx - Ω) / 2) ^ 2 + 2 * β * ((n : ℝ) + 1))
    have hd : (ω - c * kx) * (ω - Ω) =
        s ^ 2 * (Real.sqrt (((c * kx - Ω) / 2) ^ 2 + 2 * β * ((n : ℝ) + 1))) ^ 2 -
          ((c * kx - Ω) / 2) ^ 2 := by dsimp only [ω]; ring
    rw [hd, hs, one_mul, hsq]; ring
  have hsqrt_ne : (Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨fun h ↦ dilatedHermiteSchwartzC_ne_zero ℓ hℓ (n + 1) (by
    have h0 := congrFun h 0
    simp only [ψ, Matrix.cons_val_zero, Pi.zero_apply, smul_eq_zero] at h0
    exact h0.resolve_left (mul_ne_zero Complex.I_ne_zero hsqrt_ne)),
    funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩ <;> ext y
  · have hl := (polariton_bulk_ladder_terms hβ n y).2
    simp only [ψ, polaritonOp_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [deriv_smul_schwartz, eq_add_of_sub_eq hl]; push_cast; ring
  · have hl := (polariton_bulk_ladder_terms hβ n y).1
    simp only [ψ, polaritonOp_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, smul_apply, smul_eq_mul]
    have hsq : (Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ) ^ 2 =
        2 * (β : ℂ) * ((n : ℂ) + 1) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    have hcharC : (((ω - c * kx) * (ω - Ω) : ℝ) : ℂ) = ((2 * β * ((n : ℝ) + 1) : ℝ) : ℂ) :=
      congrArg (fun r : ℝ ↦ (r : ℂ)) hchar
    push_cast at hcharC
    rw [deriv_smul_schwartz, eq_sub_of_add_eq hl]; push_cast
    set s2 : ℂ := (Real.sqrt (2 * β * ((n : ℝ) + 1)) : ℂ)
    have hs2 : s2 ^ 2 = ((ω : ℂ) - (c : ℂ) * kx) * ((ω : ℂ) - Ω) := by
      dsimp only [s2]; rw [hsq, ← hcharC]
    ring_nf; rw [Complex.I_sq, hs2]; ring

end Papers.arxiv_2110_13024

end
