module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Campos, D. Rabinovich, V. Akshay, J.
   Biamonte, "Training Saturation in Layerwise Quantum Approximate Optimisation",
   arXiv:2106.13814, https://arxiv.org/abs/2106.13814, DOI:
   https://doi.org/10.1103/PhysRevA.104.L030401. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Layerwise QAOA, Symmetric Subspace, and Dicke Basis (`arXiv:2106.13814`)

Core definitions and foundational properties for Sections 2–4 of E. Campos, D. Rabinovich,
V. Akshay, and J. Biamonte, *Training Saturation in Layerwise Quantum Approximate Optimisation*
(`arXiv:2106.13814`, `main.tex:73-155`):

## Main definitions

* `Papers.arxiv_2106_13814.QubitSpace`: the $n$-qubit computational-basis Hilbert space
  `InformationTheory.Coding.QubitHilbert (Fin n)`.
* `Papers.arxiv_2106_13814.ket`, `ketZero`, `ketPlus`: computational basis vectors
  $|x\rangle$, target state $|0\rangle^{\otimes n}$, and initial state $|+\rangle^{\otimes n}$.
* `Papers.arxiv_2106_13814.mixerHamiltonianOp`, `mixerOp`, `phaseOp`, `qaoaLayer`, `qaoaState`,
  `qaoaOverlap`: mixer Hamiltonian $\mathcal{H}_x = \sum_{i=1}^n X_i$, genuine matrix-exponential
  unitaries $e^{-i\beta \mathcal{H}_x}$ and $e^{-i\gamma |t\rangle\langle t|}$, recursive depth-$p$
  QAOA ansatz (`main.tex:77`, Eq. `\eqref{ansatz}`), and overlap (`main.tex:85`, Eq.
  `\eqref{overlap}`).
* `Papers.arxiv_2106_13814.IsNonTrainable`, `IsLayerwiseOptimalStep`, `IsLayerwiseTrajectory`,
  `SaturatesAtDepth`: Definition 1 (Saturation, `main.tex:99-105`).
* `Papers.arxiv_2106_13814.symmetricSubspace`: Definition 2 (Symmetric subspace $H_s$,
  `main.tex:139-141`).
* `Papers.arxiv_2106_13814.dickeState`, `dickeCoeff`, `dickeBasis`: Definition 3 (Dicke basis
  vectors $|e_k\rangle$, `main.tex:143-147`).

## Main results

* `exp_neg_I_smul_of_sq_eq_one`: Euler formula for any involutive complex matrix $A^2 = 1$.
* `mixerMatrix_apply`, `phaseOp_apply`: closed-form action of $e^{-i\beta \mathcal{H}_x}$ and
  $e^{-i\gamma |t\rangle\langle t|}$.
* `qaoaOverlap_qaoaState_mem_Icc`: overlap bounds $0 \le |\langle t | \psi_p \rangle|^2 \le 1$.
* `qaoaOverlap_qaoaState_eq_zero`: target-state invariance (`main.tex:98`).
* `mem_symmetricSubspace_iff_hammingNorm`, `qaoaState_zero_mem_symmetricSubspace`: invariance of
  $H_s$ under QAOA (`main.tex:149-152`).
* `orthonormal_dickeState`, `dickeBasis`, `finrank_symmetricSubspace`: the Dicke states form an
  $(n + 1)$-dimensional orthonormal basis of $H_s$ (`main.tex:147`).
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix Submodule
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2106_13814

/-! ### 1. Computational Basis States on $n$ Qubits -/

/-- The $n$-qubit computational-basis Hilbert space $\ell^2(\mathbb{F}_2^n, \mathbb{C})$, reusing
`InformationTheory.Coding.QubitHilbert`. -/
abbrev QubitSpace (n : ℕ) := QubitHilbert (Fin n)

/-- Computational basis vector $|x\rangle \in (\mathbb{C}^2)^{\otimes n}$ for
`x : Fin n → ZMod 2`. -/
def ket {n : ℕ} (x : Fin n → ZMod 2) : QubitSpace n :=
  EuclideanSpace.single x 1

/-- Target computational basis state $|0\rangle^{\otimes n}$. -/
def ketZero (n : ℕ) : QubitSpace n :=
  ket (0 : Fin n → ZMod 2)

/-- Initial uniform superposition state $|+\rangle^{\otimes n} = 2^{-n/2} \sum_x |x\rangle$. -/
def ketPlus (n : ℕ) : QubitSpace n :=
  ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) • ∑ x : Fin n → ZMod 2, ket x

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma fun_zmod2_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)

/-- Coordinate evaluation of a computational basis state `ket x`. -/
@[simp]
theorem ket_apply {n : ℕ} (x y : Fin n → ZMod 2) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket, EuclideanSpace.single]

/-- Inner product with a computational basis ket extracts the corresponding coordinate. -/
@[simp]
theorem inner_ket_left {n : ℕ} (x : Fin n → ZMod 2) (ψ : QubitSpace n) :
    ⟪ket x, ψ⟫_ℂ = ψ.ofLp x := by
  simp [ket, EuclideanSpace.inner_single_left]

/-- Inner product with a computational basis ket on the right yields the conjugate coordinate. -/
@[simp]
theorem inner_ket_right {n : ℕ} (ψ : QubitSpace n) (x : Fin n → ZMod 2) :
    ⟪ψ, ket x⟫_ℂ = star (ψ.ofLp x) := by
  simp [ket, EuclideanSpace.inner_single_right]

/-- Orthonormality inner product formula for computational basis vectors. -/
theorem inner_ket_ket {n : ℕ} (x y : Fin n → ZMod 2) :
    ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  simp [ket_apply, eq_comm]

/-- Computational basis vectors form an orthonormal family. -/
theorem orthonormal_ket (n : ℕ) : Orthonormal ℂ (ket (n := n)) := by
  rw [orthonormal_iff_ite]
  intro x y
  exact inner_ket_ket x y

/-- Every computational basis vector has unit norm. -/
@[simp]
theorem norm_ket {n : ℕ} (x : Fin n → ZMod 2) : ‖ket x‖ = 1 :=
  (orthonormal_ket n).1 x

/-- Computational basis expansion `ψ = ∑ x, ⟪ket x, ψ⟫ • ket x`. -/
theorem eq_sum_inner_ket {n : ℕ} (ψ : QubitSpace n) :
    ψ = ∑ x : Fin n → ZMod 2, ⟪ket x, ψ⟫_ℂ • ket x := by
  ext y
  simp [WithLp.ofLp_sum, ket_apply]

/-- Coordinate extraction for `ketZero n`. -/
@[simp]
theorem inner_ketZero_left {n : ℕ} (ψ : QubitSpace n) :
    ⟪ketZero n, ψ⟫_ℂ = ψ.ofLp 0 :=
  inner_ket_left 0 ψ

/-- `ketZero n` has unit norm. -/
@[simp]
theorem norm_ketZero (n : ℕ) : ‖ketZero n‖ = 1 :=
  norm_ket 0

/-- Coordinate evaluation of `ketPlus n`. -/
@[simp]
theorem ketPlus_apply (n : ℕ) (x : Fin n → ZMod 2) :
    (ketPlus n).ofLp x = ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) := by
  simp [ketPlus, WithLp.ofLp_sum, ket_apply]

/-- Inner product of any computational basis vector with `ketPlus n`. -/
theorem inner_ket_ketPlus (n : ℕ) (x : Fin n → ZMod 2) :
    ⟪ket x, ketPlus n⟫_ℂ = ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) := by
  rw [inner_ket_left, ketPlus_apply]

/-- The initial state `ketPlus n` has unit norm. -/
@[simp]
theorem norm_ketPlus (n : ℕ) : ‖ketPlus n‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : ‖ketPlus n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ketPlus_apply, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (ketPlus n)]

/-- Matrix action on coordinates of `QubitSpace n`. -/
@[simp]
theorem toEuclideanLin_apply_ofLp {n : ℕ}
    (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (ψ : QubitSpace n) (x : Fin n → ZMod 2) :
    (Matrix.toEuclideanLin M ψ).ofLp x = ∑ y : Fin n → ZMod 2, M x y * ψ.ofLp y := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Matrix element identity `⟪ket x, toEuclideanLin M (ket y)⟫ = M x y`. -/
theorem inner_ket_toEuclideanLin_ket {n : ℕ}
    (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (x y : Fin n → ZMod 2) :
    ⟪ket x, Matrix.toEuclideanLin M (ket y)⟫_ℂ = M x y := by
  simp [inner_ket_left, toEuclideanLin_apply_ofLp, ket_apply]

/-- A matrix `U` satisfying `Uᴴ * U = 1` preserves the inner product on `QubitSpace n`. -/
theorem inner_toEuclideanLin_of_conjTranspose_mul_self {n : ℕ}
    {U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ} (hU : Uᴴ * U = 1) (ψ φ : QubitSpace n) :
    ⟪Matrix.toEuclideanLin U ψ, Matrix.toEuclideanLin U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toEuclideanLin_apply_ofLp]
  have h1 :
      ∑ x : Fin n → ZMod 2,
          (∑ y : Fin n → ZMod 2, U x y * φ.ofLp y) *
            starRingEnd ℂ (∑ z : Fin n → ZMod 2, U x z * ψ.ofLp z) =
        ∑ y : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2,
          ((Uᴴ * U) z y) * (φ.ofLp y * starRingEnd ℂ (ψ.ofLp z)) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [RCLike.star_def]; ring
  rw [h1]
  simp only [hU, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- A unitary matrix `U` (`Uᴴ * U = 1`) preserves norms on `QubitSpace n`. -/
theorem norm_toEuclideanLin_of_conjTranspose_mul_self {n : ℕ}
    {U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ} (hU : Uᴴ * U = 1) (ψ : QubitSpace n) :
    ‖Matrix.toEuclideanLin U ψ‖ = ‖ψ‖ := by
  have hsq : ‖Matrix.toEuclideanLin U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hre := congrArg Complex.re (inner_toEuclideanLin_of_conjTranspose_mul_self hU ψ ψ)
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hre
    exact hre
  nlinarith [norm_nonneg (Matrix.toEuclideanLin U ψ), norm_nonneg ψ]

/-! ### 2. Involutive Matrix Exponential and Pauli-$X$ Mixer -/

private lemma exp_prod_complex (a b : ℂ) :
    NormedSpace.exp (a, b) = (Complex.exp a, Complex.exp b) := by
  ext
  · have h1 := NormedSpace.map_exp (RingHom.fst ℂ ℂ) continuous_fst (a, b)
    rw [Complex.exp_eq_exp_ℂ]
    exact h1
  · have h2 := NormedSpace.map_exp (RingHom.snd ℂ ℂ) continuous_snd (a, b)
    rw [Complex.exp_eq_exp_ℂ]
    exact h2

/-- Euler formula for any involutive complex matrix ($A^2 = 1$):
`exp ((-i θ) • A) = cos θ • 1 - (i sin θ) • A`. -/
theorem exp_neg_I_smul_of_sq_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A * A = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) =
      (Real.cos θ : ℂ) • (1 : Matrix m m ℂ) - (Complex.I * (Real.sin θ : ℂ)) • A := by
  let Pp : Matrix m m ℂ := (2 : ℂ)⁻¹ • (1 + A)
  let Pm : Matrix m m ℂ := (2 : ℂ)⁻¹ • (1 - A)
  have hPp_add_Pm : Pp + Pm = 1 := by
    ext i j; simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hPp_sub_Pm : Pp - Pm = A := by
    ext i j; simp only [Pp, Pm, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hPp_sq : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, Matrix.one_mul,
      Matrix.mul_one, hA]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hPm_sq : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, Matrix.one_mul,
      Matrix.mul_one, hA]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hPp_Pm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, mul_sub, add_mul,
      Matrix.one_mul, Matrix.mul_one, hA]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPm_Pp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, mul_add, sub_mul,
      Matrix.one_mul, Matrix.mul_one, hA]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  let φ : ℂ × ℂ →+* Matrix m m ℂ :=
    { toFun := fun p ↦ p.1 • Pp + p.2 • Pm
      map_one' := by simpa using hPp_add_Pm
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, hPp_sq, hPm_sq, hPp_Pm, hPm_Pp, smul_zero, add_zero, zero_add, mul_comm]
      map_zero' := by simp
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  have hφ_in : φ (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ)) = (-Complex.I * (θ : ℂ)) • A := by
    change (-Complex.I * (θ : ℂ)) • Pp + (Complex.I * (θ : ℂ)) • Pm = (-Complex.I * (θ : ℂ)) • A
    rw [← hPp_sub_Pm, smul_sub]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hmap : φ (NormedSpace.exp (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))) =
      NormedSpace.exp (φ (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))) := by
    have hcont : Continuous φ :=
      (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have hsum := (NormedSpace.expSeries_summable (𝕂 := ℚ)
      (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))).hasSum
    rw [NormedSpace.exp_eq_tsum ℚ, NormedSpace.exp_eq_tsum ℚ]
    have hsum' : HasSum (fun k : ℕ ↦
        (k.factorial : ℚ)⁻¹ • (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ)) ^ k)
        (∑' k : ℕ, (k.factorial : ℚ)⁻¹ • (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ)) ^ k) := by
      simpa only [NormedSpace.expSeries_apply_eq] using hsum.summable.hasSum
    have hmapped := hsum'.map φ hcont
    have hterm : ∀ k : ℕ,
        φ ((k.factorial : ℚ)⁻¹ • (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ)) ^ k) =
        (k.factorial : ℚ)⁻¹ • (φ (-Complex.I * (θ : ℂ), Complex.I * (θ : ℂ))) ^ k := fun k ↦ by
      rw [map_rat_smul, map_pow]
    simpa only [Function.comp_def, hterm] using hmapped.tsum_eq.symm
  rw [hφ_in, exp_prod_complex] at hmap
  rw [← hmap]
  change Complex.exp (-Complex.I * (θ : ℂ)) • Pp + Complex.exp (Complex.I * (θ : ℂ)) • Pm = _
  ext i j
  simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin]
  set u : ℂ := (1 : Matrix m m ℂ) i j
  set v : ℂ := A i j
  have h1 : -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I := by ring
  have h2 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  rw [h1, h2]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Single-qubit Pauli-$X$ element $X_i \in \mathrm{PauliOp}(\mathrm{Fin}\ n)$. -/
def singlePauliX {n : ℕ} (i : Fin n) : PauliOp (Fin n) :=
  PauliOp.pauliX (Pi.single i 1)

/-- Matrix representation of the single-qubit Pauli-$X$ operator $X_i$. -/
def pauliXMatrix {n : ℕ} (i : Fin n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  (singlePauliX i).toMatrix

/-- Linear operator $X_i$ acting on `QubitSpace n`. -/
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (singlePauliX i).toLin

/-- Entry formula for the single-qubit Pauli-$X$ matrix $X_i$. -/
@[simp]
theorem pauliXMatrix_apply {n : ℕ} (i : Fin n) (x y : Fin n → ZMod 2) :
    pauliXMatrix i x y = if x = y + Pi.single i 1 then 1 else 0 := by
  simp [pauliXMatrix, singlePauliX]

/-- Single-qubit Pauli-$X$ squares to the identity matrix. -/
@[simp]
theorem pauliXMatrix_mul_self {n : ℕ} (i : Fin n) :
    pauliXMatrix i * pauliXMatrix i = 1 := by
  rw [pauliXMatrix, ← PauliOp.toMatrix_mul, singlePauliX, PauliOp.pauliX_mul_pauliX,
    fun_zmod2_add_self, PauliOp.pauliX_zero, PauliOp.toMatrix_one]

/-- Single-qubit Pauli-$X$ matrices commute pairwise. -/
theorem pauliXMatrix_comm {n : ℕ} (i j : Fin n) :
    Commute (pauliXMatrix i) (pauliXMatrix j) := by
  rw [Commute, SemiconjBy, pauliXMatrix, pauliXMatrix, ← PauliOp.toMatrix_mul,
    ← PauliOp.toMatrix_mul, singlePauliX, singlePauliX, PauliOp.pauliX_mul_pauliX,
    PauliOp.pauliX_mul_pauliX, add_comm]

/-- Single-qubit Pauli-$X$ matrix is Hermitian. -/
theorem pauliXMatrix_isHermitian {n : ℕ} (i : Fin n) : (pauliXMatrix i).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliXMatrix_apply]
  have hiff : y = x + Pi.single i 1 ↔ x = y + Pi.single i 1 := by
    constructor <;> rintro rfl <;> simp [add_assoc, fun_zmod2_add_self]
  by_cases h : x = y + Pi.single i 1
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr h)).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, star_one]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h (hiff.mp hc)).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, star_zero]

/-- Coordinate action of `pauliXOp i` flips bit `i`. -/
@[simp]
theorem pauliXOp_apply_ofLp {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → ZMod 2) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (x + Pi.single i 1) := by
  rw [pauliXOp, PauliOp.toLin_def, toEuclideanLin_apply_ofLp]
  change (∑ y : Fin n → ZMod 2, pauliXMatrix i x y * ψ.ofLp y) = ψ.ofLp (x + Pi.single i 1)
  rw [Finset.sum_eq_single (x + Pi.single i 1)]
  · have hxeq : x = x + Pi.single i 1 + Pi.single i 1 := by
      rw [add_assoc, fun_zmod2_add_self, add_zero]
    rw [pauliXMatrix_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hxeq).elim, one_mul]
  · intro y _ hy
    have hne : x ≠ y + Pi.single i 1 := by
      intro h; apply hy; rw [h, add_assoc, fun_zmod2_add_self, add_zero]
    rw [pauliXMatrix_apply, ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim, zero_mul]
  · intro h; exact (h (mem_univ _)).elim

/-- Matrix representation of the one-body mixer Hamiltonian $\mathcal{H}_x = \sum_{i=1}^n X_i$
(`main.tex:80`). -/
def mixerMatrixGen (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  ∑ i : Fin n, pauliXMatrix i

/-- Linear operator of the one-body mixer Hamiltonian $\mathcal{H}_x = \sum_{i=1}^n X_i$. -/
def mixerHamiltonianOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin (mixerMatrixGen n)

/-- The mixer Hamiltonian matrix is Hermitian. -/
theorem mixerMatrixGen_isHermitian (n : ℕ) : (mixerMatrixGen n).IsHermitian := by
  rw [mixerMatrixGen, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ pauliXMatrix_isHermitian i

/-- The mixer Hamiltonian acts as the sum of single-qubit Pauli-$X$ operators. -/
theorem mixerHamiltonianOp_apply (n : ℕ) (ψ : QubitSpace n) :
    mixerHamiltonianOp n ψ = ∑ i : Fin n, pauliXOp i ψ := by
  ext x
  simp only [mixerHamiltonianOp, mixerMatrixGen, toEuclideanLin_apply_ofLp, Matrix.sum_apply,
    Finset.sum_mul, WithLp.ofLp_sum, Finset.sum_apply, pauliXOp, PauliOp.toLin_def]
  rw [Finset.sum_comm]
  rfl

/-- The QAOA mixer unitary matrix $e^{-i \beta \mathcal{H}_x}$ (`main.tex:77`). -/
def mixerMatrix (n : ℕ) (β : ℝ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrixGen n)

/-- The QAOA mixer unitary operator $e^{-i \beta \mathcal{H}_x}$ on `QubitSpace n`. -/
def mixerOp (n : ℕ) (β : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin (mixerMatrix n β)

private lemma exp_single_pauliX_matrix {n : ℕ} (i : Fin n) (β : ℝ) :
    NormedSpace.exp ((-Complex.I * (β : ℂ)) • pauliXMatrix i) =
      (Real.cos β : ℂ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) -
        (Complex.I * (Real.sin β : ℂ)) • pauliXMatrix i :=
  exp_neg_I_smul_of_sq_eq_one (pauliXMatrix_mul_self i) β

private lemma mixerMatrix_subset_apply {n : ℕ} (s : Finset (Fin n)) (β : ℝ)
    (x y : Fin n → ZMod 2) :
    NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ i ∈ s, pauliXMatrix i) x y =
      if ∀ i, i ∉ s → x i = y i then
        ((Real.cos β : ℂ) ^ (s.filter (fun i ↦ x i = y i)).card) *
          ((-Complex.I * (Real.sin β : ℂ)) ^ (s.filter (fun i ↦ x i ≠ y i)).card)
      else 0 := by
  induction s using Finset.induction generalizing x with
  | empty =>
    simp only [Finset.sum_empty, smul_zero, NormedSpace.exp_zero, Matrix.one_apply,
      Finset.notMem_empty, not_false_eq_true, forall_const, Finset.filter_empty, Finset.card_empty,
      pow_zero, mul_one]
    have hiff : x = y ↔ ∀ i, x i = y i := funext_iff
    by_cases h : x = y
    · simp [h]
    · simp only [h, mt hiff.mpr h, ↓reduceIte]
  | insert j t hjt ih =>
    let ej : Fin n → ZMod 2 := Pi.single j 1
    have hcomm : Commute ((-Complex.I * (β : ℂ)) • pauliXMatrix j)
        ((-Complex.I * (β : ℂ)) • ∑ i ∈ t, pauliXMatrix i) := by
      refine ((Commute.sum_right t _ _ fun i _ ↦ pauliXMatrix_comm j i).smul_left _).smul_right _
    rw [Finset.sum_insert hjt, smul_add, Matrix.exp_add_of_commute _ _ hcomm,
      exp_single_pauliX_matrix, Matrix.mul_apply]
    have hterm :
        (∑ z : Fin n → ZMod 2,
          ((Real.cos β : ℂ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) -
            (Complex.I * (Real.sin β : ℂ)) • pauliXMatrix j) x z *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ i ∈ t, pauliXMatrix i) z y) =
        (Real.cos β : ℂ) *
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ i ∈ t, pauliXMatrix i) x y +
          (-Complex.I * (Real.sin β : ℂ)) *
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ i ∈ t, pauliXMatrix i) (x + ej) y := by
      simp_rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      have h1 : (∑ z : Fin n → ZMod 2,
          (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) x z *
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ i ∈ t, pauliXMatrix i) z y) =
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ i ∈ t, pauliXMatrix i) x y := by
        simp [Matrix.one_apply]
      have h2 : (∑ z : Fin n → ZMod 2,
          pauliXMatrix j x z *
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ i ∈ t, pauliXMatrix i) z y) =
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ i ∈ t, pauliXMatrix i) (x + ej) y := by
        rw [Finset.sum_eq_single (x + ej)]
        · have hxeq : x = x + ej + ej := by rw [add_assoc, fun_zmod2_add_self, add_zero]
          rw [pauliXMatrix_apply, show Pi.single j (1 : ZMod 2) = ej from rfl,
            ite_eq_left_iff.mpr fun hc ↦ (hc hxeq).elim, one_mul]
        · intro z _ hz
          have hne : x ≠ z + ej := fun h ↦
            hz (by rw [h, add_assoc, fun_zmod2_add_self, add_zero])
          rw [pauliXMatrix_apply, show Pi.single j (1 : ZMod 2) = ej from rfl,
            ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim, zero_mul]
        · intro h; exact (h (mem_univ _)).elim
      rw [h1, h2]
      ring
    rw [hterm, ih x, ih (x + ej)]
    have hflip_ne : (x + ej) j ≠ x j := by
      simp only [ej, Pi.add_apply, Pi.single_eq_same, ne_eq]
      rcases zmod2_eq_zero_or_one (x j) with hx | hx <;> rw [hx] <;> decide
    have hflip_eq_other : ∀ i, i ≠ j → (x + ej) i = x i := fun i hi ↦ by
      simp [ej, Pi.single_eq_of_ne hi]
    by_cases hout : ∀ i, i ∉ insert j t → x i = y i
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hout).elim]
      have hflip_eq_t :
          (t.filter fun i ↦ (x + ej) i = y i) = t.filter fun i ↦ x i = y i := by
        refine Finset.filter_congr fun i hi ↦ ?_
        rw [hflip_eq_other i (fun hij ↦ hjt (hij ▸ hi))]
      have hflip_ne_t :
          (t.filter fun i ↦ (x + ej) i ≠ y i) = t.filter fun i ↦ x i ≠ y i := by
        refine Finset.filter_congr fun i hi ↦ ?_
        rw [hflip_eq_other i (fun hij ↦ hjt (hij ▸ hi))]
      by_cases hxyj : x j = y j
      · have hx_out : ∀ i, i ∉ t → x i = y i := fun i hi ↦ by
          by_cases hij : i = j
          · exact hij ▸ hxyj
          · exact hout i (by simp [hij, hi])
        have hxf_out : ¬ ∀ i, i ∉ t → (x + ej) i = y i := fun h ↦
          hflip_ne ((h j hjt).trans hxyj.symm)
        have hnotmem : j ∉ t.filter (fun i ↦ x i = y i) := fun h ↦ hjt (Finset.mem_filter.mp h).1
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc hx_out).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hxf_out hc).elim, mul_zero, add_zero]
        rw [Finset.filter_insert, Finset.filter_insert]
        simp only [hxyj, ne_eq, not_true_eq_false, ↓reduceIte,
          Finset.card_insert_of_notMem hnotmem, pow_succ']
        ring
      · have hx_out : ¬ ∀ i, i ∉ t → x i = y i := fun h ↦ hxyj (h j hjt)
        have hxf_j : (x + ej) j = y j := by
          simp only [ej, Pi.add_apply, Pi.single_eq_same]
          rcases zmod2_eq_zero_or_one (x j) with hx | hx <;>
            rcases zmod2_eq_zero_or_one (y j) with hy | hy
          · exact (hxyj (hx.trans hy.symm)).elim
          · rw [hx, hy]; decide
          · rw [hx, hy]; decide
          · exact (hxyj (hx.trans hy.symm)).elim
        have hxf_out : ∀ i, i ∉ t → (x + ej) i = y i := fun i hi ↦ by
          by_cases hij : i = j
          · exact hij ▸ hxf_j
          · rw [hflip_eq_other i hij]; exact hout i (by simp [hij, hi])
        have hnotmem : j ∉ t.filter (fun i ↦ x i ≠ y i) := fun h ↦ hjt (Finset.mem_filter.mp h).1
        rw [ite_eq_right_iff.mpr fun hc ↦ (hx_out hc).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc hxf_out).elim, mul_zero, zero_add, hflip_eq_t,
          hflip_ne_t]
        rw [Finset.filter_insert, Finset.filter_insert,
          ite_eq_right_iff.mpr fun hc ↦ (hxyj hc).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc hxyj).elim,
          Finset.card_insert_of_notMem hnotmem, pow_succ']
        ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hout hc).elim]
      have hx_out : ¬ ∀ i, i ∉ t → x i = y i := fun h ↦
        hout fun i hi ↦ h i (fun hit ↦ hi (Finset.mem_insert_of_mem hit))
      have hxf_out : ¬ ∀ i, i ∉ t → (x + ej) i = y i := fun h ↦
        hout fun i hi ↦ by
          have hij : i ≠ j := fun h' ↦ hi (h' ▸ Finset.mem_insert_self j t)
          have hit : i ∉ t := fun h' ↦ hi (Finset.mem_insert_of_mem h')
          rw [← hflip_eq_other i hij]
          exact h i hit
      rw [ite_eq_right_iff.mpr fun hc ↦ (hx_out hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hxf_out hc).elim, mul_zero, mul_zero, add_zero]

/-- Exact computational-basis matrix element formula for $e^{-i\beta \mathcal{H}_x}$:
`(mixerMatrix n β) x y = (cos β)^(n - d_H(x, y)) * (-i sin β)^(d_H(x, y))`. -/
theorem mixerMatrix_apply (n : ℕ) (β : ℝ) (x y : Fin n → ZMod 2) :
    mixerMatrix n β x y =
      ((Real.cos β : ℂ) ^ (n - hammingDist x y)) *
        ((-Complex.I * (Real.sin β : ℂ)) ^ hammingDist x y) := by
  have h := mixerMatrix_subset_apply (Finset.univ : Finset (Fin n)) β x y
  simp only [mixerMatrix, mixerMatrixGen, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, ↓reduceIte] at h ⊢
  rw [h]
  have hne : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card = hammingDist x y := rfl
  have heq : (Finset.univ.filter fun i : Fin n ↦ x i = y i).card = n - hammingDist x y := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ x i = y i)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change (Finset.univ.filter fun i : Fin n ↦ x i = y i).card + hammingDist x y = n at hsum
    omega
  rw [hne, heq]

/-- At $\beta = 0$, the mixer matrix is the identity. -/
@[simp]
theorem mixerMatrix_zero (n : ℕ) : mixerMatrix n 0 = 1 := by
  simp [mixerMatrix, NormedSpace.exp_zero]

/-- At $\beta = 0$, the mixer operator is the identity. -/
@[simp]
theorem mixerOp_zero (n : ℕ) : mixerOp n 0 = LinearMap.id := by
  ext ψ x
  simp [mixerOp, mixerMatrix_zero]

/-- Periodicity of the mixer matrix up to a global sign $(-1)^n$: shifting $\beta$ by $\pi$
multiplies $e^{-i\beta\mathcal{H}_x}$ by $(-1)^n$. -/
theorem mixerMatrix_add_pi (n : ℕ) (β : ℝ) :
    mixerMatrix n (β + Real.pi) = ((-1 : ℂ) ^ n) • mixerMatrix n β := by
  ext x y
  simp only [mixerMatrix_apply, Matrix.smul_apply, smul_eq_mul, Real.cos_add_pi, Real.sin_add_pi,
    Complex.ofReal_neg, mul_neg]
  have hle : hammingDist x y ≤ n := by
    change (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card ≤ n
    simpa [Fintype.card_fin] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
  have hpow : (-Real.cos β : ℂ) ^ (n - hammingDist x y) =
      ((-1 : ℂ) ^ (n - hammingDist x y)) * (Real.cos β : ℂ) ^ (n - hammingDist x y) := by
    rw [← neg_one_mul, mul_pow]
  have hpow2 : (-(-Complex.I * (Real.sin β : ℂ))) ^ hammingDist x y =
      ((-1 : ℂ) ^ hammingDist x y) * (-Complex.I * (Real.sin β : ℂ)) ^ hammingDist x y := by
    rw [← neg_one_mul, mul_pow]
  calc
    (-(Real.cos β : ℂ)) ^ (n - hammingDist x y) *
        (-(-Complex.I * (Real.sin β : ℂ))) ^ hammingDist x y
      = ((-1 : ℂ) ^ (n - hammingDist x y) * (-1 : ℂ) ^ hammingDist x y) *
          ((Real.cos β : ℂ) ^ (n - hammingDist x y) *
            (-Complex.I * (Real.sin β : ℂ)) ^ hammingDist x y) := by
          rw [hpow, hpow2]; ring
    _ = (-1 : ℂ) ^ n *
          ((Real.cos β : ℂ) ^ (n - hammingDist x y) *
            (-Complex.I * (Real.sin β : ℂ)) ^ hammingDist x y) := by
          rw [← pow_add, Nat.sub_add_cancel hle]

/-- The mixer matrix is unitary: `(mixerMatrix n β)ᴴ * mixerMatrix n β = 1`. -/
@[simp]
theorem mixerMatrix_conjTranspose_mul_self (n : ℕ) (β : ℝ) :
    (mixerMatrix n β)ᴴ * mixerMatrix n β = 1 := by
  have hct : (mixerMatrix n β)ᴴ = NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerMatrixGen n) := by
    rw [mixerMatrix, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      (mixerMatrixGen_isHermitian n).eq]
    congr 1
    simp [star_mul']
  rw [hct, mixerMatrix, ← Matrix.exp_add_of_commute]
  · have h0 : (Complex.I * (β : ℂ)) • mixerMatrixGen n + (-Complex.I * (β : ℂ)) • mixerMatrixGen n =
        0 := by
      rw [← add_smul]
      have : Complex.I * (β : ℂ) + -Complex.I * (β : ℂ) = 0 := by ring
      rw [this, zero_smul]
    rw [h0, NormedSpace.exp_zero]
  · exact ((Commute.refl (mixerMatrixGen n)).smul_left _).smul_right _

/-- Coordinate evaluation of the mixer operator `mixerOp n β`. -/
theorem mixerOp_apply_ofLp (n : ℕ) (β : ℝ) (ψ : QubitSpace n) (x : Fin n → ZMod 2) :
    (mixerOp n β ψ).ofLp x = ∑ y : Fin n → ZMod 2, mixerMatrix n β x y * ψ.ofLp y :=
  toEuclideanLin_apply_ofLp (mixerMatrix n β) ψ x

/-- The mixer operator preserves norms on `QubitSpace n`. -/
@[simp]
theorem norm_mixerOp (n : ℕ) (β : ℝ) (ψ : QubitSpace n) : ‖mixerOp n β ψ‖ = ‖ψ‖ :=
  norm_toEuclideanLin_of_conjTranspose_mul_self (mixerMatrix_conjTranspose_mul_self n β) ψ

/-! ### 3. Target-State Phase Separator and QAOA Ansatz (`main.tex:77-98`) -/

/-- Orthogonal projector $|t\rangle\langle t|$ onto the computational basis target
state $|t\rangle$. -/
def targetProjMatrix {n : ℕ} (t : Fin n → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal (fun x ↦ if x = t then (1 : ℂ) else 0)

/-- Phase-separator unitary matrix $e^{-i \gamma |t\rangle\langle t|}$ (`main.tex:77`). -/
def phaseMatrix {n : ℕ} (t : Fin n → ZMod 2) (γ : ℝ) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix t)

/-- Phase-separator unitary operator $e^{-i \gamma |t\rangle\langle t|}$ on `QubitSpace n`. -/
def phaseOp {n : ℕ} (t : Fin n → ZMod 2) (γ : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin (phaseMatrix t γ)

/-- Diagonal closed form of the phase-separator matrix $e^{-i\gamma |t\rangle\langle t|}$. -/
theorem phaseMatrix_eq_diagonal {n : ℕ} (t : Fin n → ZMod 2) (γ : ℝ) :
    phaseMatrix t γ =
      Matrix.diagonal (fun x ↦ if x = t then Complex.exp (-Complex.I * (γ : ℂ)) else 1) := by
  have hsmul : (-Complex.I * (γ : ℂ)) • targetProjMatrix t =
      Matrix.diagonal (fun x ↦ if x = t then -Complex.I * (γ : ℂ) else 0) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      by_cases hxt : x = t <;> simp [targetProjMatrix, hxt]
    · simp [targetProjMatrix, Matrix.diagonal_apply_ne _ hxy]
  rw [phaseMatrix, hsmul, Matrix.exp_diagonal]
  congr 1
  ext x
  have hcoord := NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin n → ZMod 2 ↦ ℂ) x)
    (continuous_apply x) (fun z ↦ if z = t then -Complex.I * (γ : ℂ) else 0)
  have h1 : (NormedSpace.exp (fun z : Fin n → ZMod 2 ↦
      if z = t then -Complex.I * (γ : ℂ) else 0)) x =
      Complex.exp (if x = t then -Complex.I * (γ : ℂ) else 0) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact hcoord
  rw [h1]
  by_cases hxt : x = t <;> simp [hxt]

/-- Coordinate action of the phase-separator operator `phaseOp t γ`. -/
@[simp]
theorem phaseOp_apply_ofLp {n : ℕ} (t : Fin n → ZMod 2) (γ : ℝ) (ψ : QubitSpace n)
    (x : Fin n → ZMod 2) :
    (phaseOp t γ ψ).ofLp x =
      if x = t then Complex.exp (-Complex.I * (γ : ℂ)) * ψ.ofLp x else ψ.ofLp x := by
  rw [phaseOp, phaseMatrix_eq_diagonal, toEuclideanLin_apply_ofLp]
  rw [Finset.sum_eq_single x]
  · by_cases hxt : x = t <;> simp [hxt]
  · intro y _ hy; simp [Matrix.diagonal_apply_ne _ hy.symm]
  · intro h; exact (h (mem_univ x)).elim

/-- Vector identity $e^{-i\gamma |t\rangle\langle t|} |\psi\rangle =
|\psi\rangle + (e^{-i\gamma} - 1)\langle t | \psi \rangle |t\rangle$. -/
theorem phaseOp_apply {n : ℕ} (t : Fin n → ZMod 2) (γ : ℝ) (ψ : QubitSpace n) :
    phaseOp t γ ψ = ψ + (Complex.exp (-Complex.I * (γ : ℂ)) - 1) • (⟪ket t, ψ⟫_ℂ • ket t) := by
  ext x
  by_cases hxt : x = t
  · subst hxt; simp [ket_apply, inner_ket_left]; ring
  · simp [hxt, ket_apply]

/-- At $\gamma = 0$, `phaseOp t 0` is the identity. -/
@[simp]
theorem phaseOp_zero {n : ℕ} (t : Fin n → ZMod 2) : phaseOp t 0 = LinearMap.id := by
  ext ψ x; simp

/-- $2\pi$-periodicity of the phase separator in $\gamma$. -/
theorem phaseOp_add_two_pi {n : ℕ} (t : Fin n → ZMod 2) (γ : ℝ) :
    phaseOp t (γ + 2 * Real.pi) = phaseOp t γ := by
  ext ψ x
  simp only [phaseOp_apply_ofLp]
  have hexp : Complex.exp (-Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (γ : ℂ)) := by
    have hsplit : -Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (γ : ℂ) + -(2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  rw [hexp]

/-- The phase-separator matrix is unitary. -/
@[simp]
theorem phaseMatrix_conjTranspose_mul_self {n : ℕ} (t : Fin n → ZMod 2) (γ : ℝ) :
    (phaseMatrix t γ)ᴴ * phaseMatrix t γ = 1 := by
  rw [phaseMatrix_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    by_cases hxt : x = t
    · simp only [hxt, ↓reduceIte, RCLike.star_def, ← Complex.exp_conj]
      rw [← Complex.exp_add]
      have h0 : (starRingEnd ℂ) (-Complex.I * (γ : ℂ)) + -Complex.I * (γ : ℂ) = 0 := by
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [h0, Complex.exp_zero]
    · simp [hxt]
  · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]

/-- The phase separator preserves norms on `QubitSpace n`. -/
@[simp]
theorem norm_phaseOp {n : ℕ} (t : Fin n → ZMod 2) (γ : ℝ) (ψ : QubitSpace n) :
    ‖phaseOp t γ ψ‖ = ‖ψ‖ :=
  norm_toEuclideanLin_of_conjTranspose_mul_self (phaseMatrix_conjTranspose_mul_self t γ) ψ

/-- Single QAOA layer unitary $e^{-i\beta \mathcal{H}_x} e^{-i\gamma |t\rangle\langle t|}$
(`main.tex:77`, `main.tex:152`). -/
def qaoaLayer {n : ℕ} (t : Fin n → ZMod 2) (γ β : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  mixerOp n β ∘ₗ phaseOp t γ

/-- Action of a single QAOA layer: phase separator followed by mixer. -/
theorem qaoaLayer_apply {n : ℕ} (t : Fin n → ZMod 2) (γ β : ℝ) (ψ : QubitSpace n) :
    qaoaLayer t γ β ψ = mixerOp n β (phaseOp t γ ψ) := by rfl

/-- Shifting the mixer angle by $\pi$ multiplies `qaoaLayer t γ β ψ` by $(-1)^n$. -/
theorem qaoaLayer_add_pi_beta {n : ℕ} (t : Fin n → ZMod 2) (γ β : ℝ) (ψ : QubitSpace n) :
    qaoaLayer t γ (β + Real.pi) ψ = ((-1 : ℂ) ^ n) • qaoaLayer t γ β ψ := by
  ext x
  simp [qaoaLayer, mixerOp, mixerMatrix_add_pi, Finset.mul_sum]

/-- Applying `qaoaLayer t 0 0` is the identity operator. -/
@[simp]
theorem qaoaLayer_zero_zero {n : ℕ} (t : Fin n → ZMod 2) :
    qaoaLayer t 0 0 = LinearMap.id := by
  simp [qaoaLayer]

/-- A single QAOA layer preserves the Hilbert-space norm. -/
@[simp]
theorem norm_qaoaLayer {n : ℕ} (t : Fin n → ZMod 2) (γ β : ℝ) (ψ : QubitSpace n) :
    ‖qaoaLayer t γ β ψ‖ = ‖ψ‖ := by
  simp [qaoaLayer]

/-- Depth-$p$ QAOA ansatz state $|\psi_p(\boldsymbol{\gamma}, \boldsymbol{\beta})\rangle$
(`main.tex:77`, Eq. `\eqref{ansatz}`; recursive relation `main.tex:152`). -/
def qaoaState {n : ℕ} (t : Fin n → ZMod 2) :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → QubitSpace n
  | 0, _, _ => ketPlus n
  | p + 1, γ, β =>
      qaoaLayer t (γ (Fin.last p)) (β (Fin.last p)) (qaoaState t p (Fin.init γ) (Fin.init β))

/-- Depth-$0$ QAOA ansatz state is $|+\rangle^{\otimes n}$. -/
@[simp]
theorem qaoaState_zero {n : ℕ} (t : Fin n → ZMod 2) (γ β : Fin 0 → ℝ) :
    qaoaState t 0 γ β = ketPlus n := by rfl

/-- Recursive step of the depth-$(p + 1)$ QAOA ansatz state (`main.tex:152`). -/
theorem qaoaState_succ {n : ℕ} (t : Fin n → ZMod 2) (p : ℕ) (γ β : Fin (p + 1) → ℝ) :
    qaoaState t (p + 1) γ β =
      qaoaLayer t (γ (Fin.last p)) (β (Fin.last p)) (qaoaState t p (Fin.init γ) (Fin.init β)) := by
  rfl

/-- Every depth-$p$ QAOA state has unit norm. -/
@[simp]
theorem norm_qaoaState {n : ℕ} (t : Fin n → ZMod 2) (p : ℕ) (γ β : Fin p → ℝ) :
    ‖qaoaState t p γ β‖ = 1 := by
  induction p with
  | zero => exact norm_ketPlus n
  | succ p ih => rw [qaoaState_succ, norm_qaoaLayer, ih]

/-- Squared overlap $|\langle t | \psi \rangle|^2$ with computational-basis target state $|t\rangle$
(`main.tex:85`, Eq. `\eqref{overlap}`). -/
def qaoaOverlap {n : ℕ} (t : Fin n → ZMod 2) (ψ : QubitSpace n) : ℝ :=
  ‖⟪ket t, ψ⟫_ℂ‖ ^ 2

/-- Overlap equals the squared modulus of the target amplitude. -/
theorem qaoaOverlap_eq_norm_sq {n : ℕ} (t : Fin n → ZMod 2) (ψ : QubitSpace n) :
    qaoaOverlap t ψ = ‖⟪ket t, ψ⟫_ℂ‖ ^ 2 := by rfl

/-- Zero-target overlap equals `‖⟪ketZero n, ψ⟫_ℂ‖ ^ 2`. -/
theorem qaoaOverlap_zero_eq_norm_sq {n : ℕ} (ψ : QubitSpace n) :
    qaoaOverlap 0 ψ = ‖⟪ketZero n, ψ⟫_ℂ‖ ^ 2 := by rfl

/-- Overlap is always nonnegative. -/
theorem qaoaOverlap_nonneg {n : ℕ} (t : Fin n → ZMod 2) (ψ : QubitSpace n) :
    0 ≤ qaoaOverlap t ψ :=
  sq_nonneg _

/-- Any state with norm at most $1$ has overlap at most $1$. -/
theorem qaoaOverlap_le_one_of_norm_le_one {n : ℕ} (t : Fin n → ZMod 2) {ψ : QubitSpace n}
    (hψ : ‖ψ‖ ≤ 1) : qaoaOverlap t ψ ≤ 1 := by
  rw [qaoaOverlap]
  have hcs : ‖⟪ket t, ψ⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪ket t, ψ⟫_ℂ‖ ≤ ‖ket t‖ * ‖ψ‖ := norm_inner_le_norm (ket t) ψ
      _ = ‖ψ‖ := by rw [norm_ket, one_mul]
      _ ≤ 1 := hψ
  nlinarith [norm_nonneg ⟪ket t, ψ⟫_ℂ]

/-- Overlap bounds $0 \le |\langle t | \psi_p(\boldsymbol{\gamma}, \boldsymbol{\beta}) \rangle|^2
\le 1$ (`main.tex:85`, Eq. `\eqref{overlap}`). -/
theorem qaoaOverlap_qaoaState_mem_Icc {n : ℕ} (t : Fin n → ZMod 2) (p : ℕ) (γ β : Fin p → ℝ) :
    0 ≤ qaoaOverlap t (qaoaState t p γ β) ∧ qaoaOverlap t (qaoaState t p γ β) ≤ 1 :=
  ⟨qaoaOverlap_nonneg t _, qaoaOverlap_le_one_of_norm_le_one t (norm_qaoaState t p γ β).le⟩

/-- One-layer overlap is $2\pi$-periodic in $\gamma$ (`main.tex:80`). -/
theorem qaoaOverlap_qaoaLayer_add_two_pi_gamma {n : ℕ} (t : Fin n → ZMod 2) (γ β : ℝ)
    (ψ : QubitSpace n) :
    qaoaOverlap t (qaoaLayer t (γ + 2 * Real.pi) β ψ) = qaoaOverlap t (qaoaLayer t γ β ψ) := by
  simp [qaoaOverlap, qaoaLayer, phaseOp_add_two_pi]

/-- One-layer overlap is $\pi$-periodic in $\beta$ (`main.tex:80`). -/
theorem qaoaOverlap_qaoaLayer_add_pi_beta {n : ℕ} (t : Fin n → ZMod 2) (γ β : ℝ)
    (ψ : QubitSpace n) :
    qaoaOverlap t (qaoaLayer t γ (β + Real.pi) ψ) = qaoaOverlap t (qaoaLayer t γ β ψ) := by
  rw [qaoaOverlap, qaoaOverlap, qaoaLayer_add_pi_beta, inner_smul_right, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]

/-- Bit-flip Pauli-$X$ unitary conjugation maps $|0\rangle^{\otimes n}$ to $|t\rangle$, leaves
$|+\rangle^{\otimes n}$ invariant, and intertwines QAOA layers for target $0$ and target $t$. -/
theorem pauliX_qaoaLayer_eq {n : ℕ} (t : Fin n → ZMod 2) (γ β : ℝ) (ψ : QubitSpace n) :
    (PauliOp.pauliX t).toLin (qaoaLayer 0 γ β ψ) =
      qaoaLayer t γ β ((PauliOp.pauliX t).toLin ψ) := by
  ext x
  have hX : ∀ φ : QubitSpace n, ∀ z : Fin n → ZMod 2,
      ((PauliOp.pauliX t).toLin φ).ofLp z = φ.ofLp (z + t) := fun φ z ↦ by
    rw [PauliOp.toLin_def, toEuclideanLin_apply_ofLp, Finset.sum_eq_single (z + t)]
    · simp [add_assoc, fun_zmod2_add_self]
    · intro y _ hy
      have hne : z ≠ y + t := fun h ↦ hy (by rw [h, add_assoc, fun_zmod2_add_self, add_zero])
      simp [hne]
    · intro h; exact (h (mem_univ _)).elim
  simp only [qaoaLayer_apply, mixerOp_apply_ofLp, hX]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun y ↦ ?_
  have heq_y : (Equiv.addRight t) y = y + t := rfl
  have hdist : hammingDist (x + t) y = hammingDist x (y + t) := by
    simp only [hammingDist]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, ne_eq]
    constructor <;> intro h h'
    · apply h
      calc x i + t i = (y i + t i) + t i := by rw [h']
        _ = y i + (t i + t i) := add_assoc _ _ _
        _ = y i := by rw [zmod2_add_self, add_zero]
    · apply h
      calc x i = (x i + t i) + t i := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = y i + t i := by rw [h']
  have h0 : y + t = t ↔ y = 0 := by
    constructor <;> intro h
    · calc y = (y + t) + t := by rw [add_assoc, fun_zmod2_add_self, add_zero]
        _ = t + t := by rw [h]
        _ = 0 := fun_zmod2_add_self t
    · rw [h, zero_add]
  have hytt : y + t + t = y := by rw [add_assoc, fun_zmod2_add_self, add_zero]
  rw [heq_y, mixerMatrix_apply, mixerMatrix_apply, hdist, phaseOp_apply_ofLp, phaseOp_apply_ofLp]
  simp only [h0, hX, hytt]

/-- Target-state invariance of the QAOA amplitude (`main.tex:98`): the amplitude
$\langle t | \psi_p^{(t)}(\boldsymbol{\gamma}, \boldsymbol{\beta}) \rangle$ is independent of the
computational-basis target state $|t\rangle$. -/
theorem inner_ket_qaoaState_eq_zero {n : ℕ} (t : Fin n → ZMod 2) (p : ℕ) (γ β : Fin p → ℝ) :
    ⟪ket t, qaoaState t p γ β⟫_ℂ = ⟪ketZero n, qaoaState 0 p γ β⟫_ℂ := by
  have hstate : (PauliOp.pauliX t).toLin (qaoaState 0 p γ β) = qaoaState t p γ β := by
    induction p with
    | zero =>
      ext x
      rw [qaoaState_zero, qaoaState_zero, PauliOp.toLin_def, toEuclideanLin_apply_ofLp,
        Finset.sum_eq_single (x + t)]
      · simp [add_assoc, fun_zmod2_add_self]
      · intro y _ hy
        have hne : x ≠ y + t := fun h ↦ hy (by rw [h, add_assoc, fun_zmod2_add_self, add_zero])
        simp [hne]
      · intro h; exact (h (mem_univ _)).elim
    | succ p ih =>
      rw [qaoaState_succ, qaoaState_succ, pauliX_qaoaLayer_eq, ih]
  rw [← hstate, inner_ket_left, inner_ketZero_left, PauliOp.toLin_def, toEuclideanLin_apply_ofLp,
    Finset.sum_eq_single (0 : Fin n → ZMod 2)]
  · simp
  · intro y _ hy
    have hne : t ≠ y + t := fun h ↦ hy (add_right_cancel (b := t) (by simpa using h.symm))
    simp [hne]
  · intro h; exact (h (mem_univ _)).elim

/-- Target-state invariance of the QAOA overlap (`main.tex:98`). -/
theorem qaoaOverlap_qaoaState_eq_zero {n : ℕ} (t : Fin n → ZMod 2) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaOverlap t (qaoaState t p γ β) =
      qaoaOverlap (0 : Fin n → ZMod 2) (qaoaState (0 : Fin n → ZMod 2) p γ β) := by
  rw [qaoaOverlap_eq_norm_sq, qaoaOverlap_zero_eq_norm_sq, inner_ket_qaoaState_eq_zero]

/-! ### 4. Definition 1: Training Saturation and Non-Trainable States (`main.tex:99-105`) -/

/-- A state $|\psi\rangle$ is *non-trainable* by one layer of QAOA with target $|t\rangle$ if no
choice of layer parameters $(\gamma, \beta)$ strictly increases its squared overlap with
$|t\rangle$ (`main.tex:181`, `main.tex:263`). -/
def IsNonTrainable {n : ℕ} (t : Fin n → ZMod 2) (ψ : QubitSpace n) : Prop :=
  ∀ γ β : ℝ, qaoaOverlap t (qaoaLayer t γ β ψ) ≤ qaoaOverlap t ψ

/-- Characterization of `IsNonTrainable`. -/
theorem isNonTrainable_iff {n : ℕ} {t : Fin n → ZMod 2} {ψ : QubitSpace n} :
    IsNonTrainable t ψ ↔ ∀ γ β : ℝ, qaoaOverlap t (qaoaLayer t γ β ψ) ≤ qaoaOverlap t ψ := by
  rfl

/-- One greedy layerwise optimization step: `ψ'` is produced from `ψ` by a single QAOA layer that
maximizes the target overlap over all layer angles $(\gamma, \beta)$ (`main.tex:91`). -/
def IsLayerwiseOptimalStep {n : ℕ} (t : Fin n → ZMod 2) (ψ ψ' : QubitSpace n) : Prop :=
  (∃ γ β : ℝ, ψ' = qaoaLayer t γ β ψ) ∧
    ∀ γ β : ℝ, qaoaOverlap t (qaoaLayer t γ β ψ) ≤ qaoaOverlap t ψ'

/-- Characterization of `IsLayerwiseOptimalStep`. -/
theorem isLayerwiseOptimalStep_iff {n : ℕ} {t : Fin n → ZMod 2} {ψ ψ' : QubitSpace n} :
    IsLayerwiseOptimalStep t ψ ψ' ↔
      (∃ γ β : ℝ, ψ' = qaoaLayer t γ β ψ) ∧
        ∀ γ β : ℝ, qaoaOverlap t (qaoaLayer t γ β ψ) ≤ qaoaOverlap t ψ' := by
  rfl

/-- A sequence of QAOA states obtained by greedy layerwise optimization at every layer
(`main.tex:91`, `main.tex:104`). -/
def IsLayerwiseTrajectory {n : ℕ} (t : Fin n → ZMod 2) (seq : ℕ → QubitSpace n) : Prop :=
  ∀ p : ℕ, IsLayerwiseOptimalStep t (seq p) (seq (p + 1))

/-- Characterization of `IsLayerwiseTrajectory`. -/
theorem isLayerwiseTrajectory_iff {n : ℕ} {t : Fin n → ZMod 2} {seq : ℕ → QubitSpace n} :
    IsLayerwiseTrajectory t seq ↔ ∀ p : ℕ, IsLayerwiseOptimalStep t (seq p) (seq (p + 1)) := by
  rfl

/-- **Definition 1 (Saturation, `main.tex:99-105`)**: layerwise training along `seq` saturates at
depth $p^*$ if $p^*$ is the smallest depth for which
$|\langle t | \psi_{p^*+1} \rangle|^2 \le |\langle t | \psi_{p^*} \rangle|^2 \neq 1$. -/
def SaturatesAtDepth {n : ℕ} (t : Fin n → ZMod 2) (seq : ℕ → QubitSpace n) (pStar : ℕ) : Prop :=
  IsLayerwiseTrajectory t seq ∧
    (qaoaOverlap t (seq (pStar + 1)) ≤ qaoaOverlap t (seq pStar) ∧
      qaoaOverlap t (seq pStar) ≠ 1) ∧
    ∀ p < pStar,
      ¬ (qaoaOverlap t (seq (p + 1)) ≤ qaoaOverlap t (seq p) ∧ qaoaOverlap t (seq p) ≠ 1)

/-- Characterization of `SaturatesAtDepth`. -/
theorem saturatesAtDepth_iff {n : ℕ} {t : Fin n → ZMod 2} {seq : ℕ → QubitSpace n} {pStar : ℕ} :
    SaturatesAtDepth t seq pStar ↔
      IsLayerwiseTrajectory t seq ∧
        (qaoaOverlap t (seq (pStar + 1)) ≤ qaoaOverlap t (seq pStar) ∧
          qaoaOverlap t (seq pStar) ≠ 1) ∧
        ∀ p < pStar,
          ¬ (qaoaOverlap t (seq (p + 1)) ≤ qaoaOverlap t (seq p) ∧ qaoaOverlap t (seq p) ≠ 1) := by
  rfl

/-- Every optimal layerwise step is non-decreasing in overlap (using the trivial layer
$\gamma = \beta = 0$). -/
theorem IsLayerwiseOptimalStep.le_overlap {n : ℕ} {t : Fin n → ZMod 2} {ψ ψ' : QubitSpace n}
    (h : IsLayerwiseOptimalStep t ψ ψ') : qaoaOverlap t ψ ≤ qaoaOverlap t ψ' := by
  have h0 := h.2 0 0
  simpa [qaoaLayer_zero_zero] using h0

/-- A layerwise optimal step fails to improve overlap iff the previous state is non-trainable. -/
theorem IsLayerwiseOptimalStep.overlap_le_iff_isNonTrainable {n : ℕ} {t : Fin n → ZMod 2}
    {ψ ψ' : QubitSpace n} (h : IsLayerwiseOptimalStep t ψ ψ') :
    qaoaOverlap t ψ' ≤ qaoaOverlap t ψ ↔ IsNonTrainable t ψ := by
  constructor
  · intro hle γ β
    exact (h.2 γ β).trans hle
  · intro hnt
    rcases h.1 with ⟨γ, β, rfl⟩
    exact hnt γ β

/-- At the saturation depth $p^*$, the saturated state `seq pStar` is non-trainable. -/
theorem SaturatesAtDepth.isNonTrainable {n : ℕ} {t : Fin n → ZMod 2} {seq : ℕ → QubitSpace n}
    {pStar : ℕ} (hsat : SaturatesAtDepth t seq pStar) : IsNonTrainable t (seq pStar) :=
  ((hsat.1 pStar).overlap_le_iff_isNonTrainable).mp hsat.2.1.1

/-! ### 5. Definition 2: Symmetric Subspace $H_s$ (`main.tex:139-141`, `149-152`) -/

/-- Qubit permutation operator $P_\sigma$ acting on `QubitSpace n` by permuting qubit indices. -/
def qubitPermOp {n : ℕ} (σ : Equiv.Perm (Fin n)) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ σ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Qubit swap operator $P_{ij}$ permuting qubits `i` and `j` (`main.tex:140`). -/
def qubitSwapOp {n : ℕ} (i j : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  qubitPermOp (Equiv.swap i j)

/-- Coordinate evaluation of `qubitPermOp σ`. -/
@[simp]
theorem qubitPermOp_apply_ofLp {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : QubitSpace n)
    (x : Fin n → ZMod 2) : (qubitPermOp σ ψ).ofLp x = ψ.ofLp (x ∘ σ) := by rfl

/-- `qubitPermOp` respects the identity permutation. -/
@[simp]
theorem qubitPermOp_one {n : ℕ} : qubitPermOp (1 : Equiv.Perm (Fin n)) = LinearMap.id := by
  ext ψ x; rfl

/-- Composition law `qubitPermOp σ (qubitPermOp τ ψ) = qubitPermOp (σ * τ) ψ`. -/
theorem qubitPermOp_comp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (ψ : QubitSpace n) :
    qubitPermOp σ (qubitPermOp τ ψ) = qubitPermOp (σ * τ) ψ := by
  ext x
  simp only [qubitPermOp_apply_ofLp]
  rfl

/-- **Definition 2 (Symmetric subspace, `main.tex:139-141`)**:
$H_s = \mathrm{Span}\{|\psi\rangle : \forall i, j,\; P_{ij}|\psi\rangle = |\psi\rangle\}$. -/
def symmetricSubspace (n : ℕ) : Submodule ℂ (QubitSpace n) :=
  Submodule.span ℂ {ψ : QubitSpace n | ∀ i j : Fin n, qubitSwapOp i j ψ = ψ}

/-- A state lies in `symmetricSubspace n` iff it is fixed by every qubit swap $P_{ij}$. -/
theorem mem_symmetricSubspace_iff_swap {n : ℕ} {ψ : QubitSpace n} :
    ψ ∈ symmetricSubspace n ↔ ∀ i j : Fin n, qubitSwapOp i j ψ = ψ := by
  let S : Submodule ℂ (QubitSpace n) :=
    { carrier := {φ | ∀ i j : Fin n, qubitSwapOp i j φ = φ}
      add_mem' := fun {a b} ha hb i j ↦ by simp [ha i j, hb i j]
      zero_mem' := fun i j ↦ by simp
      smul_mem' := fun c {a} ha i j ↦ by simp [ha i j] }
  have hspan : symmetricSubspace n = S := Submodule.span_eq S
  rw [hspan]; rfl

/-- A state lies in `symmetricSubspace n` iff it is invariant under all qubit permutations
$P_\sigma$ ($\sigma \in S_n$). -/
theorem mem_symmetricSubspace_iff_perm {n : ℕ} {ψ : QubitSpace n} :
    ψ ∈ symmetricSubspace n ↔ ∀ σ : Equiv.Perm (Fin n), qubitPermOp σ ψ = ψ := by
  rw [mem_symmetricSubspace_iff_swap]
  constructor
  · intro hswap σ
    refine Equiv.Perm.swap_induction_on σ ?_ ?_
    · simp
    · intro τ i j _ ih
      rw [← qubitPermOp_comp, ih]
      exact hswap i j
  · intro hperm i j
    exact hperm (Equiv.swap i j)

private lemma exists_perm_comp_eq_of_hammingNorm_eq {n : ℕ} {x y : Fin n → ZMod 2}
    (h : hammingNorm x = hammingNorm y) : ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  let sx : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
  let sy : Finset (Fin n) := Finset.univ.filter fun i ↦ y i ≠ 0
  have hcard : sy.card = sx.card := h.symm
  have hcard_c : Fintype.card {i : Fin n // i ∉ sy} = Fintype.card {i : Fin n // i ∉ sx} := by
    have h1 : Fintype.card {i : Fin n // i ∉ sy} = syᶜ.card := by
      simp [Fintype.card_subtype_compl, Finset.card_compl]
    have h2 : Fintype.card {i : Fin n // i ∉ sx} = sxᶜ.card := by
      simp [Fintype.card_subtype_compl, Finset.card_compl]
    rw [h1, h2, Finset.card_compl, Finset.card_compl, hcard]
  have e1 : {i // i ∈ sy} ≃ {i // i ∈ sx} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hcard])
  have e2 : {i // i ∉ sy} ≃ {i // i ∉ sx} :=
    Fintype.equivOfCardEq hcard_c
  have hmem_sy : ∀ i, i ∈ sy ↔ y i ≠ 0 := fun i ↦ by simp [sy]
  have hmem_sx : ∀ i, i ∈ sx ↔ x i ≠ 0 := fun i ↦ by simp [sx]
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ sy)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ sx)))
  refine ⟨σ, funext fun i ↦ ?_⟩
  change x (σ i) = y i
  by_cases hi : i ∈ sy
  · have hσ : σ i = (e1 ⟨i, hi⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
    rw [hσ]
    have hx1 : x (e1 ⟨i, hi⟩).1 = 1 :=
      (zmod2_eq_zero_or_one _).resolve_left ((hmem_sx _).mp (e1 ⟨i, hi⟩).2)
    have hy1 : y i = 1 :=
      (zmod2_eq_zero_or_one _).resolve_left ((hmem_sy _).mp hi)
    rw [hx1, hy1]
  · have hσ : σ i = (e2 ⟨i, hi⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
    rw [hσ]
    have hx0 : x (e2 ⟨i, hi⟩).1 = 0 := by
      by_contra hne
      exact (e2 ⟨i, hi⟩).2 ((hmem_sx _).mpr hne)
    have hy0 : y i = 0 := by
      by_contra hne
      exact hi ((hmem_sy _).mpr hne)
    rw [hx0, hy0]

private lemma hammingNorm_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    hammingNorm (x ∘ σ) = hammingNorm x := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hj ⊢
    exact hj

/-- A state lies in `symmetricSubspace n` iff its computational-basis amplitudes depend only on the
Hamming weight of the basis bitstring. -/
theorem mem_symmetricSubspace_iff_hammingNorm {n : ℕ} {ψ : QubitSpace n} :
    ψ ∈ symmetricSubspace n ↔
      ∀ x y : Fin n → ZMod 2, hammingNorm x = hammingNorm y → ψ.ofLp x = ψ.ofLp y := by
  rw [mem_symmetricSubspace_iff_perm]
  constructor
  · intro hperm x y hxy
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_hammingNorm_eq hxy
    have h := congrArg (fun φ : QubitSpace n ↦ φ.ofLp x) (hperm σ)
    simp only [qubitPermOp_apply_ofLp, hσ] at h
    exact h.symm
  · intro hwt σ
    ext x
    exact hwt (x ∘ σ) x (hammingNorm_comp_perm σ x)

/-- Every qubit permutation commutes with the mixer Hamiltonian $\mathcal{H}_x$ (`main.tex:149`). -/
theorem qubitPermOp_comm_mixerHamiltonianOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : QubitSpace n) :
    qubitPermOp σ (mixerHamiltonianOp n ψ) = mixerHamiltonianOp n (qubitPermOp σ ψ) := by
  ext x
  simp only [qubitPermOp_apply_ofLp, mixerHamiltonianOp_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Fintype.sum_equiv σ (fun i ↦ (pauliXOp i ψ).ofLp (x ∘ σ))
    (fun i ↦ (pauliXOp i (qubitPermOp σ ψ)).ofLp x) fun i ↦ ?_
  rw [pauliXOp_apply_ofLp, pauliXOp_apply_ofLp, qubitPermOp_apply_ofLp]
  refine congrArg ψ.ofLp (funext fun j ↦ ?_)
  simp only [Pi.add_apply, Function.comp_apply]
  by_cases hji : j = i
  · subst hji; simp
  · have hσ : σ j ≠ σ i := fun h ↦ hji (σ.injective h)
    simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hσ]

/-- Every qubit permutation commutes with the mixer unitary $e^{-i\beta \mathcal{H}_x}$. -/
theorem qubitPermOp_comm_mixerOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (β : ℝ) (ψ : QubitSpace n) :
    qubitPermOp σ (mixerOp n β ψ) = mixerOp n β (qubitPermOp σ ψ) := by
  ext x
  simp only [qubitPermOp_apply_ofLp, mixerOp_apply_ofLp]
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ ZMod 2) σ) _ _ fun y ↦ ?_
  have hcomp : (Equiv.piCongrLeft' (fun _ ↦ ZMod 2) σ y) = y ∘ σ.symm := by
    ext i; simp [Equiv.piCongrLeft']
  have hcomp2 : (y ∘ σ.symm) ∘ σ = y := by
    ext i; simp
  have hdist : hammingDist (x ∘ σ) y = hammingDist x (y ∘ σ.symm) := by
    have h1 : hammingDist (x ∘ σ) y = hammingNorm ((x - y ∘ σ.symm) ∘ σ) := by
      simp only [hammingDist, hammingNorm, Function.comp_apply, Pi.sub_apply, sub_ne_zero,
        Equiv.symm_apply_apply]
    rw [h1, hammingNorm_comp_perm]
    simp only [hammingDist, hammingNorm, Pi.sub_apply, sub_ne_zero]
  rw [hcomp, mixerMatrix_apply, mixerMatrix_apply, hdist, hcomp2]

/-- The mixer unitary preserves `symmetricSubspace n`. -/
theorem mixerOp_mem_symmetricSubspace {n : ℕ} (β : ℝ) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) : mixerOp n β ψ ∈ symmetricSubspace n := by
  rw [mem_symmetricSubspace_iff_perm] at hψ ⊢
  intro σ
  rw [qubitPermOp_comm_mixerOp, hψ σ]

/-- The zero-target phase separator preserves `symmetricSubspace n`. -/
theorem phaseOp_zero_mem_symmetricSubspace {n : ℕ} (γ : ℝ) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) : phaseOp 0 γ ψ ∈ symmetricSubspace n := by
  rw [mem_symmetricSubspace_iff_perm] at hψ ⊢
  intro σ
  ext x
  have h0 : x ∘ σ = 0 ↔ x = 0 := by
    constructor <;> intro h
    · ext i; have := congrFun h (σ.symm i); simpa using this
    · rw [h]; rfl
  have hψx := congrArg (fun φ : QubitSpace n ↦ φ.ofLp x) (hψ σ)
  simp only [qubitPermOp_apply_ofLp, phaseOp_apply_ofLp, h0] at hψx ⊢
  rw [hψx]

/-- One QAOA layer with target $|0\rangle^{\otimes n}$ preserves `symmetricSubspace n`. -/
theorem qaoaLayer_zero_mem_symmetricSubspace {n : ℕ} (γ β : ℝ) {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) : qaoaLayer 0 γ β ψ ∈ symmetricSubspace n :=
  mixerOp_mem_symmetricSubspace β (phaseOp_zero_mem_symmetricSubspace γ hψ)

/-- The target state $|0\rangle^{\otimes n}$ lies in `symmetricSubspace n` (`main.tex:149`). -/
theorem ketZero_mem_symmetricSubspace (n : ℕ) : ketZero n ∈ symmetricSubspace n := by
  rw [mem_symmetricSubspace_iff_hammingNorm]
  intro x y hxy
  have h0 : x = 0 ↔ y = 0 := by
    rw [← hammingNorm_eq_zero, ← hammingNorm_eq_zero, hxy]
  by_cases hx : x = 0
  · simp [ketZero, hx, h0.mp hx]
  · simp [ketZero, hx, mt h0.mpr hx]

/-- The initial state $|+\rangle^{\otimes n}$ lies in `symmetricSubspace n` (`main.tex:149`). -/
theorem ketPlus_mem_symmetricSubspace (n : ℕ) : ketPlus n ∈ symmetricSubspace n := by
  rw [mem_symmetricSubspace_iff_hammingNorm]
  intro x y _; simp [ketPlus_apply]

/-- Every QAOA ansatz state with target $|0\rangle^{\otimes n}$ belongs to the symmetric subspace
$H_s$ (`main.tex:149-152`). -/
theorem qaoaState_zero_mem_symmetricSubspace (n : ℕ) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaState (n := n) 0 p γ β ∈ symmetricSubspace n := by
  induction p with
  | zero => exact ketPlus_mem_symmetricSubspace n
  | succ p ih => exact qaoaLayer_zero_mem_symmetricSubspace _ _ (ih (Fin.init γ) (Fin.init β))

/-! ### 6. Definition 3: Dicke Basis Vectors (`main.tex:143-147`) -/

/-- The finite set of $n$-bit strings of Hamming weight `k`. -/
def weightFinset (n k : ℕ) : Finset (Fin n → ZMod 2) :=
  (Finset.univ : Finset (Fin n → ZMod 2)).filter fun x ↦ hammingNorm x = k

/-- Membership in `weightFinset n k`. -/
@[simp]
theorem mem_weightFinset {n k : ℕ} {x : Fin n → ZMod 2} :
    x ∈ weightFinset n k ↔ hammingNorm x = k := by
  simp [weightFinset]

/-- The number of $n$-bit strings of Hamming weight `k` is $\binom{n}{k}$. -/
theorem card_weightFinset (n k : ℕ) : (weightFinset n k).card = n.choose k := by
  have hcard :
      (weightFinset n k).card = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ ↦ Finset.univ.filter fun i ↦ x i ≠ 0) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, mem_weightFinset.mp hx⟩
    · intro x _ y _ hxy
      ext i
      have hi : x i ≠ 0 ↔ y i ≠ 0 := by
        have := Finset.ext_iff.mp hxy i
        simpa using this
      rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (y i) with hy | hy
      · rw [hx, hy]
      · exfalso; exact (hi.mpr (by rw [hy]; decide)) (by rw [hx])
      · exfalso; exact (hi.mp (by rw [hx]; decide)) (by rw [hy])
      · rw [hx, hy]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ if i ∈ s then 1 else 0, ?_, ?_⟩
      · rw [mem_weightFinset, hammingNorm]
        have hflt : (Finset.univ.filter fun i : Fin n ↦
            (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
          ext i; by_cases hi : i ∈ s <;> simp [hi]
        rw [hflt, hs.2]
      · ext i; by_cases hi : i ∈ s <;> simp [hi]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Definition 3 (Dicke basis vectors, `main.tex:143-147`)**:
$|e_k\rangle = \binom{n}{k}^{-1/2} \sum_{\mathrm{wt}(x)=k} |x\rangle$ for
$k \in \{0, \dots, n\}$. -/
def dickeState (n : ℕ) (k : Fin (n + 1)) : QubitSpace n :=
  ((Real.sqrt (n.choose k.1) : ℂ)⁻¹) • ∑ x ∈ weightFinset n k.1, ket x

/-- Dicke expansion coefficient $A_k = \langle e_k | \psi \rangle$ (`main.tex:152`). -/
def dickeCoeff {n : ℕ} (k : Fin (n + 1)) (ψ : QubitSpace n) : ℂ :=
  ⟪dickeState n k, ψ⟫_ℂ

/-- Coordinate evaluation of a Dicke basis vector `dickeState n k`. -/
@[simp]
theorem dickeState_apply (n : ℕ) (k : Fin (n + 1)) (x : Fin n → ZMod 2) :
    (dickeState n k).ofLp x =
      if hammingNorm x = k.1 then ((Real.sqrt (n.choose k.1) : ℂ)⁻¹) else 0 := by
  simp only [dickeState, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ y ∈ weightFinset n k.1, ket y).ofLp x =
      ∑ y ∈ weightFinset n k.1, (ket y).ofLp x := by
    simp [WithLp.ofLp_sum]
  rw [hsum]
  by_cases hx : hammingNorm x = k.1
  · simp only [hx, ↓reduceIte]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [ket_apply, hy.symm]
    · intro h; exact (h (mem_weightFinset.mpr hx)).elim
  · simp only [hx, ↓reduceIte]
    rw [Finset.sum_eq_zero, mul_zero]
    intro y hy
    have hne : x ≠ y := fun h ↦ hx (h ▸ mem_weightFinset.mp hy)
    simp [ket_apply, hne]

/-- The $k = 0$ Dicke state equals the all-zero computational basis state $|0\rangle^{\otimes n}$
(`main.tex:149`). -/
@[simp]
theorem dickeState_zero (n : ℕ) : dickeState n 0 = ketZero n := by
  ext x
  simp only [dickeState_apply, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, inv_one, ketZero, ket_apply, hammingNorm_eq_zero]

/-- The $k = 0$ Dicke coefficient is the target amplitude
$A_0 = \langle 0^{\otimes n} | \psi \rangle$ (`main.tex:165`). -/
@[simp]
theorem dickeCoeff_zero {n : ℕ} (ψ : QubitSpace n) :
    dickeCoeff 0 ψ = ⟪ketZero n, ψ⟫_ℂ := by
  rw [dickeCoeff, dickeState_zero]

/-- Every Dicke state belongs to the symmetric subspace $H_s$ (`main.tex:147`). -/
theorem dickeState_mem_symmetricSubspace (n : ℕ) (k : Fin (n + 1)) :
    dickeState n k ∈ symmetricSubspace n := by
  rw [mem_symmetricSubspace_iff_hammingNorm]
  intro x y hxy
  simp [dickeState_apply, hxy]

/-- Inner product between two Dicke basis states: $\langle e_j | e_k \rangle = \delta_{jk}$
(`main.tex:147`). -/
theorem inner_dickeState_dickeState (n : ℕ) (j k : Fin (n + 1)) :
    ⟪dickeState n j, dickeState n k⟫_ℂ = if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, dickeState_apply]
    have hpos : (0 : ℝ) < (n.choose j.1 : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp j.2)
    have hsum :
        (∑ x : Fin n → ZMod 2,
          (if hammingNorm x = j.1 then ((Real.sqrt (n.choose j.1) : ℂ)⁻¹) else 0) *
            starRingEnd ℂ
              (if hammingNorm x = j.1 then ((Real.sqrt (n.choose j.1) : ℂ)⁻¹) else 0)) =
        ∑ _x ∈ weightFinset n j.1, (((n.choose j.1 : ℝ) : ℂ)⁻¹) := by
      have hterm : ∀ x : Fin n → ZMod 2,
          (if hammingNorm x = j.1 then ((Real.sqrt (n.choose j.1) : ℂ)⁻¹) else 0) *
              starRingEnd ℂ
                (if hammingNorm x = j.1 then ((Real.sqrt (n.choose j.1) : ℂ)⁻¹) else 0) =
            if hammingNorm x = j.1 then (((n.choose j.1 : ℝ) : ℂ)⁻¹) else 0 := fun x ↦ by
        by_cases hx : hammingNorm x = j.1
        · simp only [hx, ↓reduceIte, map_inv₀, Complex.conj_ofReal]
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
        · simp only [hx, ↓reduceIte, map_zero, mul_zero]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      rfl
    rw [hsum, Finset.sum_const, card_weightFinset, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hpos.ne')
  · simp only [hjk, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, dickeState_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : hammingNorm x = k.1
    · have hkj : k.1 ≠ j.1 := fun h ↦ hjk (Fin.ext h.symm)
      simp only [hx, hkj, ↓reduceIte, map_zero, mul_zero]
    · simp only [hx, ↓reduceIte, zero_mul]

/-- The Dicke states $\{|e_k\rangle\}_{k=0}^n$ form an orthonormal family (`main.tex:147`). -/
theorem orthonormal_dickeState (n : ℕ) : Orthonormal ℂ (dickeState n) := by
  rw [orthonormal_iff_ite]
  exact inner_dickeState_dickeState n

/-- Every Dicke state has unit norm. -/
@[simp]
theorem norm_dickeState (n : ℕ) (k : Fin (n + 1)) : ‖dickeState n k‖ = 1 :=
  (orthonormal_dickeState n).1 k

/-- Coordinate of any symmetric state `ψ ∈ H_s` at a bitstring `x` of weight `k` in terms of
`dickeCoeff k ψ`. -/
theorem ofLp_eq_dickeCoeff_of_mem_symmetricSubspace {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) (k : Fin (n + 1)) {x : Fin n → ZMod 2}
    (hx : hammingNorm x = k.1) :
    ψ.ofLp x = ((Real.sqrt (n.choose k.1) : ℂ)⁻¹) * dickeCoeff k ψ := by
  have hpos : (0 : ℝ) < (n.choose k.1 : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp k.2)
  have hwt := mem_symmetricSubspace_iff_hammingNorm.mp hψ
  have hd : dickeCoeff k ψ = (Real.sqrt (n.choose k.1) : ℂ) * ψ.ofLp x := by
    simp only [dickeCoeff, dickeState, inner_smul_left, sum_inner, inner_ket_left, map_inv₀,
      Complex.conj_ofReal]
    have hsum : (∑ y ∈ weightFinset n k.1, ψ.ofLp y) = (n.choose k.1 : ℂ) * ψ.ofLp x := by
      have heq : ∀ y ∈ weightFinset n k.1, ψ.ofLp y = ψ.ofLp x := fun y hy ↦
        hwt y x ((mem_weightFinset.mp hy).trans hx.symm)
      rw [Finset.sum_congr rfl heq, Finset.sum_const, card_weightFinset, nsmul_eq_mul]
    rw [hsum, ← mul_assoc]
    congr 1
    have hsq : (n.choose k.1 : ℂ) =
        (Real.sqrt (n.choose k.1) : ℂ) * (Real.sqrt (n.choose k.1) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]
    have hne : (Real.sqrt (n.choose k.1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    rw [hsq, inv_mul_cancel_left₀ hne]
  have hne : (Real.sqrt (n.choose k.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [hd, inv_mul_cancel_left₀ hne]

/-- Every state in the symmetric subspace expands in the Dicke basis as
$|\psi\rangle = \sum_{k=0}^n A_k |e_k\rangle$ (`main.tex:152`). -/
theorem eq_sum_dickeCoeff_smul_dickeState {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ symmetricSubspace n) :
    ψ = ∑ k : Fin (n + 1), dickeCoeff k ψ • dickeState n k := by
  ext x
  have hlt : hammingNorm x < n + 1 := by
    have hle : hammingNorm x ≤ n := by
      change (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ n
      simpa [Fintype.card_fin] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
    omega
  let k0 : Fin (n + 1) := ⟨hammingNorm x, hlt⟩
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, dickeState_apply]
  rw [Finset.sum_eq_single k0]
  · simp only [k0, ↓reduceIte]
    rw [ofLp_eq_dickeCoeff_of_mem_symmetricSubspace hψ k0 rfl, mul_comm]
  · intro k _ hk
    have hne : hammingNorm x ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
    simp [hne]
  · intro h; exact (h (mem_univ k0)).elim

/-- Dicke states packaged as an $(n + 1)$-element `OrthonormalBasis` of `symmetricSubspace n`
(`main.tex:147`). -/
def dickeBasis (n : ℕ) : OrthonormalBasis (Fin (n + 1)) ℂ (symmetricSubspace n) :=
  OrthonormalBasis.mkOfOrthogonalEqBot
    (v := fun k ↦ ⟨dickeState n k, dickeState_mem_symmetricSubspace n k⟩)
    (by
      rw [orthonormal_iff_ite]
      intro j k
      exact inner_dickeState_dickeState n j k)
    (by
      rw [Submodule.eq_bot_iff]
      rintro ⟨ψ, hψ⟩ hmem
      ext1
      change ψ = 0
      rw [eq_sum_dickeCoeff_smul_dickeState hψ]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h0 : ⟪(⟨dickeState n k, dickeState_mem_symmetricSubspace n k⟩ : symmetricSubspace n),
          (⟨ψ, hψ⟩ : symmetricSubspace n)⟫_ℂ = 0 :=
        hmem ⟨dickeState n k, dickeState_mem_symmetricSubspace n k⟩
          (Submodule.subset_span (Set.mem_range_self k))
      have hd0 : dickeCoeff k ψ = 0 := h0
      rw [hd0, zero_smul])

/-- The symmetric subspace $H_s$ has complex dimension $n + 1$ (`main.tex:147`). -/
theorem finrank_symmetricSubspace (n : ℕ) :
    Module.finrank ℂ (symmetricSubspace n) = n + 1 := by
  simpa [Fintype.card_fin] using Module.finrank_eq_card_basis (dickeBasis n).toBasis

/-- Dicke expansion coefficients of the initial state $|+\rangle^{\otimes n}$:
$\langle e_k | +^{\otimes n} \rangle = \sqrt{\binom{n}{k} / 2^n}$. -/
theorem dickeCoeff_ketPlus (n : ℕ) (k : Fin (n + 1)) :
    dickeCoeff k (ketPlus n) =
      (Real.sqrt ((n.choose k.1 : ℝ) / (2 : ℝ) ^ n) : ℂ) := by
  have hpos : (0 : ℝ) < (n.choose k.1 : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp k.2)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp only [dickeCoeff, dickeState, inner_smul_left, sum_inner, inner_ket_ketPlus, map_inv₀,
    Complex.conj_ofReal, Finset.sum_const, card_weightFinset, nsmul_eq_mul]
  rw [Real.sqrt_div hpos.le, Complex.ofReal_div]
  have hsq : (n.choose k.1 : ℂ) =
      (Real.sqrt (n.choose k.1) : ℂ) * (Real.sqrt (n.choose k.1) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]
  have hne : (Real.sqrt (n.choose k.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [hsq, ← mul_assoc, inv_mul_cancel_left₀ hne, div_eq_mul_inv]

/-- Dicke coefficient linearity: `dickeCoeff k (ψ + φ) = dickeCoeff k ψ + dickeCoeff k φ`. -/
theorem dickeCoeff_add {n : ℕ} (k : Fin (n + 1)) (ψ φ : QubitSpace n) :
    dickeCoeff k (ψ + φ) = dickeCoeff k ψ + dickeCoeff k φ :=
  inner_add_right _ _ _

/-- Dicke coefficient scalar linearity. -/
theorem dickeCoeff_smul {n : ℕ} (k : Fin (n + 1)) (c : ℂ) (ψ : QubitSpace n) :
    dickeCoeff k (c • ψ) = c * dickeCoeff k ψ :=
  inner_smul_right _ _ _

/-- Dicke coefficient of a Dicke basis vector is the Kronecker delta. -/
@[simp]
theorem dickeCoeff_dickeState (n : ℕ) (j k : Fin (n + 1)) :
    dickeCoeff j (dickeState n k) = if j = k then 1 else 0 :=
  inner_dickeState_dickeState n j k

/-- Parseval identity in the symmetric subspace: $\sum_{k=0}^n |A_k|^2 = \|\psi\|^2$. -/
theorem sum_norm_dickeCoeff_sq {n : ℕ} {ψ : QubitSpace n} (hψ : ψ ∈ symmetricSubspace n) :
    ∑ k : Fin (n + 1), ‖dickeCoeff k ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h := (dickeBasis n).sum_sq_norm_inner_right ⟨ψ, hψ⟩
  simpa [dickeBasis, dickeCoeff, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk] using h

end Papers.arxiv_2106_13814
