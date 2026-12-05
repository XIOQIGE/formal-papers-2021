module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. J. P. T. de Keijzer, V. E. Colussi, B.
   Škorić, S. J. J. M. F. Kokkelmans, "Optimization of the Variational Quantum Eigensolver for
   Quantum Chemistry Applications", arXiv:2102.01781, https://arxiv.org/abs/2102.01781, DOI:
   https://doi.org/10.1116/5.0076435. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01781.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pauli Completeness, Jordan–Wigner Transformation, and Single-Qubit Rotations

This module formalizes the remaining Section 2 mathematical results
(`main.tex`, lines 201–245) of de Keijzer, Colussi, Škorić, and
Kokkelmans (`arXiv:2102.01781`):

1. Completeness of the `m`-fold Pauli words as a basis of `2^m × 2^m` complex matrices and the
   exact `2⁻ᵐ`-normalized Frobenius expansion (`main.tex:201, 223-231`), with a counterexample
   for the omitted `2⁻ᵐ` factor in Eq. (6).
2. The Jordan–Wigner creation and annihilation operators (`main.tex:203-216`) and their fermionic
   canonical anticommutation relations (CAR).
3. Single-qubit unitary rotation operators `R_X`, `R_Y`, `R_Z`, and `R(α, β, γ, δ)`
   (`main.tex:234-245`), together with counterexamples showing the missing `-i` factor in the
   printed `X_φ` and `Z_φ` formulas of Eq. (8).

## Main definitions

* `Papers.«arxiv-2102.01781».pauliWordBasis`: `ℂ`-basis of `2^m × 2^m` matrices formed by `m`-fold
  Pauli words (`main.tex:201, 223`).
* `Papers.«arxiv-2102.01781».sigmaPlus`, `sigmaMinus`, `jwAnnihilate`, `jwCreate`: Jordan–Wigner
  operators (`main.tex:205-214`).
* `Papers.«arxiv-2102.01781».rotX`, `rotY`, `rotZ`, `singleQubitRot`, `literalRotX`,
  `literalRotZ`: single-qubit rotations (`main.tex:234-245`).

## Main results

* `Papers.«arxiv-2102.01781».pauli_frobenius_expansion`, `pauli_frobenius_expansion_hermitian`,
  and `frobenius_unnormalized_false`: Frobenius expansion and Eq. (6) counterexample.
* `Papers.«arxiv-2102.01781».jwAnnihilate_anticommute`, `jwCreate_anticommute`, and
  `jwAnnihilate_jwCreate_anticommute`: fermionic canonical anticommutation relations.
* `Papers.«arxiv-2102.01781».rotX_mem_unitaryGroup`, `rotY_mem_unitaryGroup`,
  `rotZ_mem_unitaryGroup`, `singleQubitRot_mem_unitaryGroup`, `singleQubit_zxz_decomposition`,
  `literal_rotX_not_unitary`, and `literal_rotZ_not_unitary`: unitarity and ZXZ Euler
  decomposition of single-qubit rotations (Eqs. (7)–(8)) and Eq. (8) counterexamples.
-/

public section

namespace Papers.arxiv_2102_01781

open Matrix Finset

/-! ### Completeness and Frobenius expansion (`main.tex:201, 223-231`, Eq. `eq:frobenius`) -/

/-- The `4^m` phase-free `m`-qubit Pauli words are linearly independent over `ℂ`. -/
theorem linearIndependent_pauliWord (m : ℕ) :
    LinearIndependent ℂ (pauliWord (m := m)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc w₀
  have htr := congrArg (fun M ↦ ((pauliWord w₀)ᴴ * M).trace) hc
  rw [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_sum, Matrix.trace_sum] at htr
  have hsum :
      (∑ w : Fin m → PauliLabel, ((pauliWord w₀)ᴴ * (c w • pauliWord w)).trace) =
        c w₀ * (2 ^ m : ℂ) := by
    rw [Finset.sum_eq_single w₀]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_conjTranspose_pauliWord_mul, ite_eq_left rfl]
    · intro w _ hw
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_conjTranspose_pauliWord_mul, ite_eq_right (Ne.symm hw), mul_zero]
    · intro h; exact absurd (Finset.mem_univ w₀) h
  rw [hsum] at htr
  exact (mul_eq_zero.mp htr).resolve_right (pow_ne_zero m (by norm_num))

/-- The `m`-fold Pauli words form a basis of `Matrix (Fin m → Bool) (Fin m → Bool) ℂ`
(`main.tex:201, 223`). -/
noncomputable def pauliWordBasis (m : ℕ) :
    Module.Basis (Fin m → PauliLabel) ℂ (Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliWord m) (by
    rw [Module.finrank_matrix, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, card_pauliLabel, ← Nat.mul_pow]
    norm_num)

/-- Exact Frobenius / Pauli decomposition of any `2^m × 2^m` complex matrix (`main.tex:224-231`),
including the normalization factor `2⁻ᵐ` omitted in Eq. (6). -/
theorem pauli_frobenius_expansion {m : ℕ} (H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    H = ((2 ^ m : ℂ)⁻¹) •
      ∑ w : Fin m → PauliLabel, ((pauliWord w)ᴴ * H).trace • pauliWord w := by
  let b := pauliWordBasis m
  have hexp : H = ∑ w : Fin m → PauliLabel, b.repr H w • pauliWord w := by
    simpa [b, pauliWordBasis] using (b.sum_repr H).symm
  have hcoeff : ∀ w₀ : Fin m → PauliLabel,
      b.repr H w₀ = ((2 ^ m : ℂ)⁻¹) * ((pauliWord w₀)ᴴ * H).trace := by
    intro w₀
    have htr : ((pauliWord w₀)ᴴ * H).trace = b.repr H w₀ * (2 ^ m : ℂ) := by
      conv_lhs => rw [hexp]
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single w₀]
      · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          trace_conjTranspose_pauliWord_mul, ite_eq_left rfl]
      · intro w _ hw
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          trace_conjTranspose_pauliWord_mul, ite_eq_right (Ne.symm hw), mul_zero]
      · intro h; exact absurd (Finset.mem_univ w₀) h
    have h2m : (2 ^ m : ℂ) ≠ 0 := pow_ne_zero m (by norm_num)
    rw [htr]
    field_simp [h2m]
  conv_lhs => rw [hexp]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hcoeff w, smul_smul]

/-- For a Hermitian Hamiltonian `H`, the Frobenius coefficient `tr(Pᴴ H)` equals `tr(Hᴴ P)`. -/
theorem pauli_frobenius_expansion_hermitian {m : ℕ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hH : H.IsHermitian) :
    H = ((2 ^ m : ℂ)⁻¹) •
      ∑ w : Fin m → PauliLabel, (Hᴴ * pauliWord w).trace • pauliWord w := by
  conv_lhs => rw [pauli_frobenius_expansion H]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hH.eq, (pauliWord_isHermitian w).eq, Matrix.trace_mul_comm]

/-- Counterexample witnessing the omitted `2⁻ᵐ` normalization factor in Eq. (6)
(`main.tex:224-231`): for `m = 1` and `H = I`, the unnormalized sum
`∑_w tr(Hᴴ σ_w) σ_w` equals `2 • I ≠ I`. -/
theorem frobenius_unnormalized_false :
    let H : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := 1
    (∑ w : Fin 1 → PauliLabel, (Hᴴ * pauliWord w).trace • pauliWord w) ≠ H := by
  intro H heq
  have hnorm := pauli_frobenius_expansion_hermitian (m := 1) (H := H) Matrix.isHermitian_one
  rw [heq] at hnorm
  have h00 := congrFun (congrFun hnorm (fun _ ↦ false)) (fun _ ↦ false)
  simp [H] at h00

/-! ### Jordan–Wigner transformation (`main.tex:203-216`) -/

/-- The single-qubit ladder operator `σ^+ = (X + iY) / 2` (`main.tex:213`). -/
noncomputable def sigmaPlus : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • (pauliX + Complex.I • pauliY)

/-- The single-qubit ladder operator `σ^- = (X - iY) / 2` (`main.tex:213`). -/
noncomputable def sigmaMinus : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • (pauliX - Complex.I • pauliY)

/-- `(σ^+)ᴴ = σ^-`. -/
theorem conjTranspose_sigmaPlus : sigmaPlusᴴ = sigmaMinus := by
  ext b c; cases b <;> cases c <;> simp [sigmaPlus, sigmaMinus, Matrix.conjTranspose_apply]
  ring

/-- `σ^+ * σ^+ = 0`. -/
theorem sigmaPlus_mul_self : sigmaPlus * sigmaPlus = 0 := by
  ext b c; cases b <;> cases c <;> simp [sigmaPlus, Matrix.mul_apply]

/-- `σ^- * σ^- = 0`. -/
theorem sigmaMinus_mul_self : sigmaMinus * sigmaMinus = 0 := by
  ext b c; cases b <;> cases c <;> simp [sigmaMinus, Matrix.mul_apply]

/-- `σ^+ * σ^- + σ^- * σ^+ = 1`. -/
theorem sigmaPlus_anticommute_sigmaMinus :
    sigmaPlus * sigmaMinus + sigmaMinus * sigmaPlus = 1 := by
  ext b c; cases b <;> cases c <;> simp [sigmaPlus, sigmaMinus, Matrix.mul_apply] <;> ring

/-- `Z` anticommutes with `σ^+`. -/
theorem pauliZ_mul_sigmaPlus : pauliZ * sigmaPlus = -(sigmaPlus * pauliZ) := by
  ext b c; cases b <;> cases c <;> simp [sigmaPlus, Matrix.mul_apply]

/-- `Z` anticommutes with `σ^-`. -/
theorem pauliZ_mul_sigmaMinus : pauliZ * sigmaMinus = -(sigmaMinus * pauliZ) := by
  ext b c; cases b <;> cases c <;> simp [sigmaMinus, Matrix.mul_apply]

/-- Jordan–Wigner annihilation operator `a_j = I^{⊗(j-1)} ⊗ σ^+ ⊗ Z^{⊗(m-j)}`
(`main.tex:205`). -/
noncomputable def jwAnnihilate {m : ℕ} (j : Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  tensorProd fun k ↦ if k < j then pauliI else if k = j then sigmaPlus else pauliZ

/-- Jordan–Wigner creation operator `a_j† = I^{⊗(j-1)} ⊗ σ^- ⊗ Z^{⊗(m-j)}`
(`main.tex:208`). -/
noncomputable def jwCreate {m : ℕ} (j : Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  tensorProd fun k ↦ if k < j then pauliI else if k = j then sigmaMinus else pauliZ

/-- `a_j† = (a_j)ᴴ`. -/
theorem jwCreate_eq_conjTranspose {m : ℕ} (j : Fin m) :
    jwCreate j = (jwAnnihilate j)ᴴ := by
  rw [jwCreate, jwAnnihilate, conjTranspose_tensorProd]
  congr 1
  funext k
  split_ifs
  · exact Matrix.conjTranspose_one.symm
  · exact conjTranspose_sigmaPlus.symm
  · exact Cslib.Quantum.pauliZ_isHermitian.eq.symm

private theorem tensorProd_eq_zero_of_exists {m : ℕ} {A : Fin m → Matrix Bool Bool ℂ}
    {k : Fin m} (hk : A k = 0) : tensorProd A = 0 := by
  ext u v
  rw [tensorProd_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private theorem jw_anticommute_of_lt {m : ℕ} {j k : Fin m} (hjk : j < k)
    (P Q : Matrix Bool Bool ℂ) (hZQ : pauliZ * Q = -(Q * pauliZ)) :
    tensorProd (fun i ↦ if i < j then pauliI else if i = j then P else pauliZ) *
      tensorProd (fun i ↦ if i < k then pauliI else if i = k then Q else pauliZ) +
    tensorProd (fun i ↦ if i < k then pauliI else if i = k then Q else pauliZ) *
      tensorProd (fun i ↦ if i < j then pauliI else if i = j then P else pauliZ) = 0 := by
  rw [tensorProd_mul, tensorProd_mul]
  let A : Fin m → Matrix Bool Bool ℂ := fun i ↦
    (if i < j then pauliI else if i = j then P else pauliZ) *
    (if i < k then pauliI else if i = k then Q else pauliZ)
  let B : Fin m → Matrix Bool Bool ℂ := fun i ↦
    (if i < k then pauliI else if i = k then Q else pauliZ) *
    (if i < j then pauliI else if i = j then P else pauliZ)
  have hB : B = Function.update A k (-(A k)) := by
    funext i
    by_cases hik : i = k
    · subst hik
      have hnotlt : ¬ (i < j) := not_lt_of_gt hjk
      have hne : i ≠ j := ne_of_gt hjk
      simp [A, B, hnotlt, hne, hZQ]
    · simp only [Function.update_of_ne hik, A, B]
      by_cases hij : i < j
      · have hik' : i < k := lt_trans hij hjk
        simp [hij, hik']
      · by_cases heq : i = j
        · subst heq; simp [hjk]
        · by_cases hik' : i < k
          · simp [hij, heq, hik']
          · simp [hij, heq, hik', hik]
  change tensorProd A + tensorProd B = 0
  rw [hB]
  have hneg : tensorProd (Function.update A k (-(A k))) = -(tensorProd A) := by
    simpa [neg_one_smul, Function.update_eq_self] using
      tensorProd_update_smul A k (-1 : ℂ) (A k)
  rw [hneg, add_neg_cancel]

/-- Fermionic CAR: `{a_j, a_k} = 0` (`main.tex:216`). -/
theorem jwAnnihilate_anticommute {m : ℕ} (j k : Fin m) :
    jwAnnihilate j * jwAnnihilate k + jwAnnihilate k * jwAnnihilate j = 0 := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact jw_anticommute_of_lt hlt sigmaPlus sigmaPlus pauliZ_mul_sigmaPlus
  · rw [jwAnnihilate, tensorProd_mul]
    have h0 : tensorProd (fun i ↦
        (if i < j then pauliI else if i = j then sigmaPlus else pauliZ) *
        (if i < j then pauliI else if i = j then sigmaPlus else pauliZ)) = 0 :=
      tensorProd_eq_zero_of_exists (k := j) (by simp [sigmaPlus_mul_self])
    rw [h0, add_zero]
  · rw [add_comm]
    exact jw_anticommute_of_lt hgt sigmaPlus sigmaPlus pauliZ_mul_sigmaPlus

/-- Fermionic CAR: `{a_j†, a_k†} = 0` (`main.tex:216`). -/
theorem jwCreate_anticommute {m : ℕ} (j k : Fin m) :
    jwCreate j * jwCreate k + jwCreate k * jwCreate j = 0 := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact jw_anticommute_of_lt hlt sigmaMinus sigmaMinus pauliZ_mul_sigmaMinus
  · rw [jwCreate, tensorProd_mul]
    have h0 : tensorProd (fun i ↦
        (if i < j then pauliI else if i = j then sigmaMinus else pauliZ) *
        (if i < j then pauliI else if i = j then sigmaMinus else pauliZ)) = 0 :=
      tensorProd_eq_zero_of_exists (k := j) (by simp [sigmaMinus_mul_self])
    rw [h0, add_zero]
  · rw [add_comm]
    exact jw_anticommute_of_lt hgt sigmaMinus sigmaMinus pauliZ_mul_sigmaMinus

/-- Fermionic CAR: `{a_j, a_k†} = δ_{j,k} I` (`main.tex:216`). -/
theorem jwAnnihilate_jwCreate_anticommute {m : ℕ} (j k : Fin m) :
    jwAnnihilate j * jwCreate k + jwCreate k * jwAnnihilate j = if j = k then 1 else 0 := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · simp only [ne_of_lt hlt, ↓reduceIte]
    exact jw_anticommute_of_lt hlt sigmaPlus sigmaMinus pauliZ_mul_sigmaMinus
  · simp only [↓reduceIte]
    rw [jwAnnihilate, jwCreate, tensorProd_mul, tensorProd_mul]
    have h1 : (fun i : Fin m ↦
        (if i < j then pauliI else if i = j then sigmaPlus else pauliZ) *
        (if i < j then pauliI else if i = j then sigmaMinus else pauliZ)) =
        Function.update (fun _ ↦ 1) j (sigmaPlus * sigmaMinus) := by
      funext i
      by_cases hij : i < j
      · simp [hij, ne_of_lt hij]
      · by_cases heq : i = j
        · subst heq; simp
        · simp [hij, heq, Cslib.Quantum.pauliZ_mul_self]
    have h2 : (fun i : Fin m ↦
        (if i < j then pauliI else if i = j then sigmaMinus else pauliZ) *
        (if i < j then pauliI else if i = j then sigmaPlus else pauliZ)) =
        Function.update (fun _ ↦ 1) j (sigmaMinus * sigmaPlus) := by
      funext i
      by_cases hij : i < j
      · simp [hij, ne_of_lt hij]
      · by_cases heq : i = j
        · subst heq; simp
        · simp [hij, heq, Cslib.Quantum.pauliZ_mul_self]
    rw [h1, h2]
    ext u v
    simp only [Matrix.add_apply, tensorProd_apply, Matrix.one_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    have herase :
        (∏ i ∈ Finset.univ.erase j,
          Function.update (fun _ : Fin m ↦ (1 : Matrix Bool Bool ℂ)) j (sigmaPlus * sigmaMinus) i
            (u i) (v i)) =
        (∏ i ∈ Finset.univ.erase j,
          Function.update (fun _ : Fin m ↦ (1 : Matrix Bool Bool ℂ)) j (sigmaMinus * sigmaPlus) i
            (u i) (v i)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [← herase, ← add_mul]
    have hadd : (sigmaPlus * sigmaMinus) (u j) (v j) + (sigmaMinus * sigmaPlus) (u j) (v j) =
        (1 : Matrix Bool Bool ℂ) (u j) (v j) := by
      simpa [Matrix.add_apply] using
        congrFun (congrFun sigmaPlus_anticommute_sigmaMinus (u j)) (v j)
    rw [hadd]
    have heq1 :
        (1 : Matrix Bool Bool ℂ) (u j) (v j) *
          (∏ i ∈ Finset.univ.erase j,
            Function.update (fun _ : Fin m ↦ (1 : Matrix Bool Bool ℂ)) j (sigmaPlus * sigmaMinus) i
              (u i) (v i)) =
          tensorProd (fun _ : Fin m ↦ (1 : Matrix Bool Bool ℂ)) u v := by
      rw [tensorProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [heq1, tensorProd_one, Matrix.one_apply]
  · simp only [ne_of_gt hgt, ↓reduceIte]
    rw [add_comm]
    exact jw_anticommute_of_lt hgt sigmaMinus sigmaPlus pauliZ_mul_sigmaPlus

/-! ### Single-qubit rotations (`main.tex:234-245`, Eq. `eq:rotation1`) -/

/-- Standard unitary `X`-axis rotation `R_X(φ) = cos(φ/2) I - i sin(φ/2) X`. -/
noncomputable def rotX (φ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (φ / 2) : ℝ) : ℂ) • pauliI - (Complex.I * (Real.sin (φ / 2) : ℂ)) • pauliX

/-- Standard unitary `Y`-axis rotation `R_Y(φ) = cos(φ/2) I - i sin(φ/2) Y`
(`main.tex:242`). -/
noncomputable def rotY (φ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (φ / 2) : ℝ) : ℂ) • pauliI - (Complex.I * (Real.sin (φ / 2) : ℂ)) • pauliY

/-- Standard unitary `Z`-axis rotation `R_Z(φ) = cos(φ/2) I - i sin(φ/2) Z`. -/
noncomputable def rotZ (φ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (φ / 2) : ℝ) : ℂ) • pauliI - (Complex.I * (Real.sin (φ / 2) : ℂ)) • pauliZ

/-- General single-qubit rotation `R(α, β, γ, δ) = e^{iα} R_Z(β) R_X(γ) R_Z(δ)`
(`main.tex:235`). -/
noncomputable def singleQubitRot (α β γ δ : ℝ) : Matrix Bool Bool ℂ :=
  Complex.exp (Complex.I * α) • (rotZ β * rotX γ * rotZ δ)

private theorem rotPauli_mem_unitaryGroup {P : Matrix Bool Bool ℂ} (hH : P.IsHermitian)
    (hsq : P * P = 1) (φ : ℝ) :
    ((Real.cos (φ / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * (Real.sin (φ / 2) : ℂ)) • P ∈
      Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hH.eq]
  have hsc : star ((Real.cos (φ / 2) : ℝ) : ℂ) = ((Real.cos (φ / 2) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hss : star (Complex.I * (Real.sin (φ / 2) : ℂ)) = -(Complex.I * (Real.sin (φ / 2) : ℂ)) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [hsc, hss, neg_smul, sub_neg_eq_add]
  have hcs : ((Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  rw [add_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsq,
    smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : Complex.I * (Real.sin (φ / 2) : ℂ) * (Complex.I * (Real.sin (φ / 2) : ℂ)) =
      -((Real.sin (φ / 2) : ℂ) ^ 2) := by
    linear_combination ((Real.sin (φ / 2) : ℂ) ^ 2) * Complex.I_sq
  rw [h1, neg_smul, sub_neg_eq_add, mul_comm (Complex.I * _)]
  rw [← add_assoc, sub_add_cancel, ← add_smul, ← sq, hcs, one_smul]

/-- `rotX φ` is unitary for every `φ : ℝ`. -/
theorem rotX_mem_unitaryGroup (φ : ℝ) : rotX φ ∈ Matrix.unitaryGroup Bool ℂ :=
  rotPauli_mem_unitaryGroup Cslib.Quantum.pauliX_isHermitian Cslib.Quantum.pauliX_mul_self φ

/-- `rotY φ` is unitary for every `φ : ℝ`. -/
theorem rotY_mem_unitaryGroup (φ : ℝ) : rotY φ ∈ Matrix.unitaryGroup Bool ℂ :=
  rotPauli_mem_unitaryGroup Cslib.Quantum.pauliY_isHermitian Cslib.Quantum.pauliY_mul_self φ

/-- `rotZ φ` is unitary for every `φ : ℝ`. -/
theorem rotZ_mem_unitaryGroup (φ : ℝ) : rotZ φ ∈ Matrix.unitaryGroup Bool ℂ :=
  rotPauli_mem_unitaryGroup Cslib.Quantum.pauliZ_isHermitian Cslib.Quantum.pauliZ_mul_self φ

/-- `singleQubitRot α β γ δ` is unitary for all real angles. -/
theorem singleQubitRot_mem_unitaryGroup (α β γ δ : ℝ) :
    singleQubitRot α β γ δ ∈ Matrix.unitaryGroup Bool ℂ := by
  have hprod : rotZ β * rotX γ * rotZ δ ∈ Matrix.unitaryGroup Bool ℂ :=
    (Matrix.unitaryGroup Bool ℂ).mul_mem
      ((Matrix.unitaryGroup Bool ℂ).mul_mem (rotZ_mem_unitaryGroup β) (rotX_mem_unitaryGroup γ))
      (rotZ_mem_unitaryGroup δ)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hprod ⊢
  rw [singleQubitRot, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hprod]
  have hexp : star (Complex.exp (Complex.I * α)) * Complex.exp (Complex.I * α) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    simp
  rw [hexp, one_smul]

private theorem exists_angle_mod_two_pi (x : ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ k : ℤ, y = x + k * (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := -⌊x / (2 * Real.pi)⌋
  refine ⟨x + k * (2 * Real.pi), ⟨?_, ?_⟩, k, rfl⟩
  · have hfl : (⌊x / (2 * Real.pi)⌋ : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
    have hmul : (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ x :=
      (le_div_iff₀ hpi).mp hfl
    simp only [k, Int.cast_neg, neg_mul]
    linarith
  · have hlt : x / (2 * Real.pi) < (⌊x / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : x < ((⌊x / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hpi).mp hlt
    simp only [k, Int.cast_neg, neg_mul]
    linarith

private theorem complex_exp_add_int_two_pi_I (z : ℂ) (k : ℤ) :
    Complex.exp (z + Complex.I * (k * (2 * Real.pi))) = Complex.exp z := by
  rw [Complex.exp_add]
  have h : Complex.I * (k * (2 * Real.pi)) = k * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Eq. (7) (`main.tex:234-236`): every single-qubit unitary `U ∈ U(2)` admits a `ZXZ` Euler
decomposition `U = e^{iα} R_Z(β) R_X(γ) R_Z(δ)` with `α, β, γ, δ ∈ [0, 2π]`. -/
theorem singleQubit_zxz_decomposition {U : Matrix Bool Bool ℂ}
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ α β γ δ : ℝ,
      α ∈ Set.Icc 0 (2 * Real.pi) ∧ β ∈ Set.Icc 0 (2 * Real.pi) ∧
      γ ∈ Set.Icc 0 (2 * Real.pi) ∧ δ ∈ Set.Icc 0 (2 * Real.pi) ∧
      U = singleQubitRot α β γ δ := by
  have hU1 : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  set a := U false false
  set b := U false true
  set c := U true false
  set d := U true true
  have h11 : star a * a + star c * c = 1 := by
    have h := congrFun (congrFun hU1 false) false
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool,
      Matrix.one_apply_eq] at h
    rw [add_comm] at h
    exact h
  have h12 : star a * b + star c * d = 0 := by
    have h := congrFun (congrFun hU1 false) true
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool,
      Matrix.one_apply_ne Bool.false_ne_true] at h
    rw [add_comm] at h
    exact h
  have h22 : star b * b + star d * d = 1 := by
    have h := congrFun (congrFun hU1 true) true
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool,
      Matrix.one_apply_eq] at h
    rw [add_comm] at h
    exact h
  set Δ : ℂ := a * d - b * c
  have hd_eq : d = Δ * star a := by
    have h1 : Δ * star a = (star a * a) * d - c * (star a * b) := by simp only [Δ]; ring
    have h2 : star a * b = -(star c * d) := eq_neg_of_add_eq_zero_left h12
    rw [h1, h2]
    linear_combination -d * h11
  have hb_eq : b = -(Δ * star c) := by
    have h1 : -(Δ * star c) = (star c * c) * b - a * (star c * d) := by simp only [Δ]; ring
    have h2 : star c * d = -(star a * b) := eq_neg_of_add_eq_zero_right h12
    rw [h1, h2]
    linear_combination -b * h11
  have hnorm_ac : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h11
    have ha : (star a * a).re = ‖a‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hc : (star c * c).re = ‖c‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.add_re, ha, hc, Complex.one_re] at hre
    exact hre
  have hnorm_Δ : ‖Δ‖ = 1 := by
    have hΔsq : star Δ * Δ = 1 := by
      have h21 : star b * a + star d * c = 0 := by
        have h := congrArg star h12
        simpa [star_add, star_mul', mul_comm] using h
      have hexp : star Δ * Δ =
          (star a * a + star c * c) * (star b * b + star d * d) -
          (star a * b + star c * d) * (star b * a + star d * c) := by
        simp only [Δ, star_sub, star_mul']
        ring
      rw [hexp, h11, h22, h12, h21]
      ring
    have hre := congrArg Complex.re hΔsq
    have hD : (star Δ * Δ).re = ‖Δ‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hD, Complex.one_re] at hre
    nlinarith [norm_nonneg Δ]
  have ha_le1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg c]
  have ha_ge : -1 ≤ ‖a‖ := by linarith [norm_nonneg a]
  let γ : ℝ := 2 * Real.arccos ‖a‖
  have hγ_mem : γ ∈ Set.Icc 0 (2 * Real.pi) := by
    refine ⟨?_, ?_⟩
    · have := Real.arccos_nonneg ‖a‖; linarith
    · have := Real.arccos_le_pi ‖a‖; linarith
  have hcos : Real.cos (γ / 2) = ‖a‖ := by
    have hhalf : γ / 2 = Real.arccos ‖a‖ := by simp [γ]
    rw [hhalf, Real.cos_arccos ha_ge ha_le1]
  have hsin : Real.sin (γ / 2) = ‖c‖ := by
    have hhalf : γ / 2 = Real.arccos ‖a‖ := by simp [γ]
    rw [hhalf, Real.sin_arccos]
    have hsub : 1 - ‖a‖ ^ 2 = ‖c‖ ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq (norm_nonneg c)]
  let α₀ : ℝ := Δ.arg / 2
  let φa : ℝ := a.arg
  let φc : ℝ := c.arg
  rcases exists_angle_mod_two_pi (φc - φa + Real.pi / 2) with ⟨β, hβ_mem, k₁, hβ_eq⟩
  rcases exists_angle_mod_two_pi (2 * α₀ - φa - φc - Real.pi / 2) with ⟨δ, hδ_mem, k₂, hδ_eq⟩
  rcases exists_angle_mod_two_pi (α₀ + (k₁ + k₂ : ℤ) * Real.pi) with ⟨α, hα_mem, k₃, hα_eq⟩
  refine ⟨α, β, γ, δ, hα_mem, hβ_mem, hγ_mem, hδ_mem, ?_⟩
  have hΔ_exp : Complex.exp (Complex.I * (2 * α₀)) = Δ := by
    have h1 : Complex.I * (2 * α₀) = (Δ.arg : ℂ) * Complex.I := by
      simp only [α₀]; push_cast; ring
    rw [h1]
    simpa [hnorm_Δ] using Complex.norm_mul_exp_arg_mul_I Δ
  have ha_exp : (‖a‖ : ℂ) * Complex.exp (Complex.I * φa) = a := by
    rw [mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I a
  have hc_exp : (‖c‖ : ℂ) * Complex.exp (Complex.I * φc) = c := by
    rw [mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I c
  have hrotZ_f : ∀ φ : ℝ, rotZ φ false false = Complex.exp (-(Complex.I * (φ / 2))) := by
    intro φ
    simp only [rotZ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Cslib.Quantum.pauliZ_apply, ↓reduceIte, mul_one]
    have h : -(Complex.I * (φ / 2)) = (-(φ / 2) : ℝ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hrotZ_t : ∀ φ : ℝ, rotZ φ true true = Complex.exp (Complex.I * (φ / 2)) := by
    intro φ
    simp only [rotZ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Cslib.Quantum.pauliZ_apply, ↓reduceIte]
    have h : Complex.I * (φ / 2) = (φ / 2 : ℝ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hrotZ_ft : ∀ φ : ℝ, rotZ φ false true = 0 := by
    intro φ; simp [rotZ]
  have hrotZ_tf : ∀ φ : ℝ, rotZ φ true false = 0 := by
    intro φ; simp [rotZ]
  have hI_exp : -Complex.I = Complex.exp (-(Complex.I * (Real.pi / 2))) := by
    have h : -(Complex.I * (Real.pi / 2)) = (-(Real.pi / 2) : ℝ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring
  have hE1 : Complex.exp (Complex.I * α) *
      (Complex.exp (-(Complex.I * (β / 2))) * Complex.exp (-(Complex.I * (δ / 2)))) =
      Complex.exp (Complex.I * φa) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hexp : Complex.I * α + (-(Complex.I * (β / 2)) + -(Complex.I * (δ / 2))) =
        Complex.I * φa + Complex.I * ((k₃ : ℤ) * (2 * Real.pi)) := by
      rw [hα_eq, hβ_eq, hδ_eq]; push_cast; ring
    rw [hexp, complex_exp_add_int_two_pi_I]
  have hE2 : Complex.exp (Complex.I * α) *
      (Complex.exp (Complex.I * (β / 2)) *
        ((-Complex.I) * Complex.exp (-(Complex.I * (δ / 2))))) =
      Complex.exp (Complex.I * φc) := by
    rw [hI_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hexp : Complex.I * α +
        (Complex.I * (β / 2) + (-(Complex.I * (Real.pi / 2)) + -(Complex.I * (δ / 2)))) =
        Complex.I * φc + Complex.I * (((k₃ + k₁ : ℤ)) * (2 * Real.pi)) := by
      rw [hα_eq, hβ_eq, hδ_eq]; push_cast; ring
    rw [hexp, complex_exp_add_int_two_pi_I]
  have hE3 : Complex.exp (Complex.I * α) *
      (Complex.exp (Complex.I * (β / 2)) * Complex.exp (Complex.I * (δ / 2))) =
      Δ * star (Complex.exp (Complex.I * φa)) := by
    rw [← hΔ_exp, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hexp : Complex.I * α + (Complex.I * (β / 2) + Complex.I * (δ / 2)) =
        (Complex.I * (2 * α₀) + -Complex.I * φa) +
          Complex.I * (((k₃ + k₁ + k₂ : ℤ)) * (2 * Real.pi)) := by
      rw [hα_eq, hβ_eq, hδ_eq]; push_cast; ring
    rw [hexp, complex_exp_add_int_two_pi_I]
  have hE4 : Complex.exp (Complex.I * α) *
      (Complex.exp (-(Complex.I * (β / 2))) *
        ((-Complex.I) * Complex.exp (Complex.I * (δ / 2)))) =
      -(Δ * star (Complex.exp (Complex.I * φc))) := by
    have hneg_exp : (-1 : ℂ) = Complex.exp (Complex.I * Real.pi) := by
      rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
    rw [hI_exp, ← hΔ_exp, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    calc Complex.exp (Complex.I * α) *
          (Complex.exp (-(Complex.I * (β / 2))) *
            (Complex.exp (-(Complex.I * (Real.pi / 2))) * Complex.exp (Complex.I * (δ / 2))))
        = Complex.exp (Complex.I * α +
            (-(Complex.I * (β / 2)) + (-(Complex.I * (Real.pi / 2)) + Complex.I * (δ / 2)))) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      _ = Complex.exp ((Complex.I * Real.pi + (Complex.I * (2 * α₀) + -Complex.I * φc)) +
            Complex.I * (((k₃ + k₂ - 1 : ℤ)) * (2 * Real.pi))) := by
          congr 1; rw [hα_eq, hβ_eq, hδ_eq]; push_cast; ring
      _ = Complex.exp (Complex.I * Real.pi + (Complex.I * (2 * α₀) + -Complex.I * φc)) :=
          complex_exp_add_int_two_pi_I _ _
      _ = -(Complex.exp (Complex.I * (2 * α₀)) * Complex.exp (-Complex.I * φc)) := by
          rw [Complex.exp_add, Complex.exp_add, ← hneg_exp]; ring
  ext r s
  cases r <;> cases s
  · change a = singleQubitRot α β γ δ false false
    simp only [singleQubitRot, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_bool,
      hrotZ_f, hrotZ_ft, hrotZ_tf, zero_mul, mul_zero, zero_add]
    simp only [rotX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Cslib.Quantum.pauliX_apply, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, mul_zero, sub_zero, mul_one, hcos]
    calc a = (‖a‖ : ℂ) * Complex.exp (Complex.I * φa) := ha_exp.symm
      _ = (‖a‖ : ℂ) * (Complex.exp (Complex.I * α) *
            (Complex.exp (-(Complex.I * (β / 2))) * Complex.exp (-(Complex.I * (δ / 2))))) := by
          rw [hE1]
      _ = Complex.exp (Complex.I * α) *
            (Complex.exp (-(Complex.I * (β / 2))) * ‖a‖ *
              Complex.exp (-(Complex.I * (δ / 2)))) := by
          ring
  · change b = singleQubitRot α β γ δ false true
    simp only [singleQubitRot, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_bool,
      hrotZ_f, hrotZ_t, hrotZ_ft, zero_mul, mul_zero, add_zero, zero_add]
    simp only [rotX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne Bool.false_ne_true, Cslib.Quantum.pauliX_apply, Bool.not_true,
      ↓reduceIte, mul_zero, zero_sub, mul_one, hsin]
    have hstar_c : star c = (‖c‖ : ℂ) * star (Complex.exp (Complex.I * φc)) := by
      conv_lhs => rw [← hc_exp]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
    calc b = -(Δ * star c) := hb_eq
      _ = (‖c‖ : ℂ) * -(Δ * star (Complex.exp (Complex.I * φc))) := by rw [hstar_c]; ring
      _ = (‖c‖ : ℂ) * (Complex.exp (Complex.I * α) *
            (Complex.exp (-(Complex.I * (β / 2))) *
              ((-Complex.I) * Complex.exp (Complex.I * (δ / 2))))) := by rw [hE4]
      _ = Complex.exp (Complex.I * α) *
            (Complex.exp (-(Complex.I * (β / 2))) * -(Complex.I * ‖c‖) *
              Complex.exp (Complex.I * (δ / 2))) := by ring
  · change c = singleQubitRot α β γ δ true false
    simp only [singleQubitRot, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_bool,
      hrotZ_f, hrotZ_t, hrotZ_tf, zero_mul, mul_zero, add_zero, zero_add]
    simp only [rotX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne Bool.false_ne_true.symm, Cslib.Quantum.pauliX_apply, Bool.not_false,
      ↓reduceIte, mul_zero, zero_sub, mul_one, hsin]
    calc c = (‖c‖ : ℂ) * Complex.exp (Complex.I * φc) := hc_exp.symm
      _ = (‖c‖ : ℂ) * (Complex.exp (Complex.I * α) *
            (Complex.exp (Complex.I * (β / 2)) *
              ((-Complex.I) * Complex.exp (-(Complex.I * (δ / 2)))))) := by rw [hE2]
      _ = Complex.exp (Complex.I * α) *
            (Complex.exp (Complex.I * (β / 2)) * -(Complex.I * ‖c‖) *
              Complex.exp (-(Complex.I * (δ / 2)))) := by ring
  · change d = singleQubitRot α β γ δ true true
    simp only [singleQubitRot, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_bool,
      hrotZ_t, hrotZ_ft, hrotZ_tf, zero_mul, mul_zero, add_zero]
    simp only [rotX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Cslib.Quantum.pauliX_apply, Bool.not_true, Bool.true_eq_false,
      ↓reduceIte, mul_zero, sub_zero, mul_one, hcos]
    have hstar_a : star a = (‖a‖ : ℂ) * star (Complex.exp (Complex.I * φa)) := by
      conv_lhs => rw [← ha_exp]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
    calc d = Δ * star a := hd_eq
      _ = (‖a‖ : ℂ) * (Δ * star (Complex.exp (Complex.I * φa))) := by rw [hstar_a]; ring
      _ = (‖a‖ : ℂ) * (Complex.exp (Complex.I * α) *
            (Complex.exp (Complex.I * (β / 2)) * Complex.exp (Complex.I * (δ / 2)))) := by
          rw [hE3]
      _ = Complex.exp (Complex.I * α) *
            (Complex.exp (Complex.I * (β / 2)) * ‖a‖ * Complex.exp (Complex.I * (δ / 2))) := by
          ring

/-- Literal formula for `X_φ` printed in Eq. (8) (`main.tex:242`), missing the factor `-i`. -/
noncomputable def literalRotX (φ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (φ / 2) : ℝ) : ℂ) • pauliI + ((Real.sin (φ / 2) : ℝ) : ℂ) • pauliX

/-- Literal formula for `Z_φ` printed in Eq. (8) (`main.tex:243`), missing the factor `-i`. -/
noncomputable def literalRotZ (φ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (φ / 2) : ℝ) : ℂ) • pauliI + ((Real.sin (φ / 2) : ℝ) : ℂ) • pauliZ

/-- Counterexample showing `literalRotX (π / 2)` (`main.tex:242`) is not unitary. -/
theorem literal_rotX_not_unitary :
    literalRotX (Real.pi / 2) ∉ Matrix.unitaryGroup Bool ℂ := by
  intro hu
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
  have hft := congrFun (congrFun hu false) true
  have hcos : Real.cos (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
    have : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [this, Real.cos_pi_div_four]
  have hsin : Real.sin (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
    have : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [this, Real.sin_pi_div_four]
  simp only [literalRotX, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_bool,
    Cslib.Quantum.pauliX_apply, hcos, hsin] at hft
  norm_num at hft

/-- Counterexample showing `literalRotZ (π / 2)` (`main.tex:243`) is not unitary. -/
theorem literal_rotZ_not_unitary :
    literalRotZ (Real.pi / 2) ∉ Matrix.unitaryGroup Bool ℂ := by
  intro hu
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
  have hff := congrFun (congrFun hu false) false
  have hcos : Real.cos (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
    have : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [this, Real.cos_pi_div_four]
  have hsin : Real.sin (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
    have : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [this, Real.sin_pi_div_four]
  simp only [literalRotZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_bool,
    Cslib.Quantum.pauliZ_apply, hcos, hsin] at hff
  norm_num at hff
  have h2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [h2] at hff
  norm_num at hff

end Papers.arxiv_2102_01781
