module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raja Selvarajan, Vivek Dixit, Xingshan Cui,
   Travis S. Humble, Sabre Kais, "Prime Factorization Using Quantum Variational Imaginary Time
   Evolution", arXiv:2107.10196, https://arxiv.org/abs/2107.10196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2107_10196.Defs
public import Papers.arxiv_2107_10196.QiteDynamics

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# McLachlan's Variational Principle, QFI Reformulation, and `R_y`+CNOT Ansatz

Formalizes Appendix A (`main.tex:368–403`), Section 2 Eqs. (3)–(7) (`main.tex:82–109`), Section 5
(`main.tex:186–209`), and the Section 7 uniform-superposition initialization (`main.tex:339`) of
*Prime Factorization Using Quantum Variational Imaginary Time Evolution* (`arXiv:2107.10196`).

## Main definitions

- `mclachlanObj`, `mclachlanMatrix`, `mclachlanRHS`, `qfiMatrix`, `eulerUpdate`: McLachlan
  variational objective, metric matrix, signed RHS, pure-state Quantum Fisher Information matrix,
  and forward-Euler parameter update (Sections 2 & 5, Appendix A).
- `placeRotY`, `placeCnot`, `ryLayer`, `entanglingLayer`, `variationalAnsatz`, `ansatzState`:
  hardware-efficient `d`-layer `R_y` + CNOT variational quantum circuit on `Cslib.Quantum.Circuit n`
  (Section 5 Fig. 1, `main.tex:188–196`).
- `uniformInitAngles`: parameter assignment setting base-layer `R_y` angles to `π/2` and all
  subsequent angles to `0` (Section 7, `main.tex:339`).

## Main results

- `mclachlanMatrix_isSymm`, `mclachlanMatrix_posSemidef`, `mclachlanObj_eq_expand`,
  `hasDerivAt_mclachlanObj_dir`, `mclachlanObj_isMinOn_iff`, `mclachlan_qite_isMinOn_iff`:
  derivation of McLachlan's variational linear system `M θ̇ = C` (Appendix A Eqs. (16)–(22)).
- `mclachlan_unsigned_rhs_counterexample`: compiling counterexample documenting the omitted minus
  sign in the inline definitions of `C_i` at `main.tex:206, 401` vs. `main.tex:99, 208, 399`.
- `qfiMatrix_eq_four_smul_mclachlanMatrix`, `mclachlan_iff_qfi_gradient`,
  `qfi_gradient_energy_descent`, `mclachlan_unique_minimizer_of_isUnit`,
  `eulerUpdate_zero_and_hasDerivAt`, `eulerUpdate_qfi_eq_mclachlan`: `F_{ij} = 4 M_{ij}`,
  `∑_j F_{ij} θ̇_j = -2 ∂_i ⟨H⟩`, variational energy descent, and equivalence of the McLachlan
  and QFI forward-Euler parameter updates for normalized real-amplitude states (Section 2 Eq. (7)
  & Section 5, `main.tex:107–109, 200–208`).
- `qfiMatrix_ne_four_smul_mclachlanMatrix_complex_counterexample`: sharpness witness showing
  `F_{ij} = 4 M_{ij}` fails when complex phases are present.
- `isRealAmplitude_ansatzState`, `exists_hasDerivAt_ansatzState`,
  `ansatzState_mclachlan_iff_qfi_gradient`, `ansatzState_uniform_init`: real-amplitude
  preservation, smoothness, end-to-end QFI–gradient equivalence, and exact uniform-superposition
  initialization for the `R_y`+CNOT ansatz.
-/

public section

namespace Papers.arxiv_2107_10196

open scoped InnerProductSpace Matrix
open Cslib.Quantum

private theorem norm_sq_add_complex {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℂ ι) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (⟪a, b⟫_ℂ).re + ‖b‖ ^ 2 := by
  have hsq : ∀ z : EuclideanSpace ℂ ι, ‖z‖ ^ 2 = (⟪z, z⟫_ℂ).re := fun z ↦ by
    have h1 : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [h1, Complex.ofReal_re]
  rw [hsq (a + b), hsq a, hsq b, inner_add_left, inner_add_right, inner_add_right]
  simp only [Complex.add_re]
  rw [← inner_conj_symm a b, Complex.conj_re]
  ring

private theorem real_sqrt_two_pow (n : ℕ) : (Real.sqrt 2) ^ n = Real.sqrt ((2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, Real.sqrt_mul (by positivity)]

section VariationalDefinitions

variable {ι κ : Type*}

/-- McLachlan's squared-norm variational objective
`‖(∑_i v_i |ψ_i⟩) + A |ψ⟩‖²` (Section 2 Eq. (4) & Appendix A Eq. (17), `main.tex:89, 381`). -/
@[expose] noncomputable def mclachlanObj [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (dψ : κ → EuclideanSpace ℂ ι) (v : κ → ℝ) : ℝ :=
  ‖(∑ i, (v i : ℂ) • dψ i) + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ‖ ^ 2

/-- McLachlan metric matrix `M_{ij} = Re⟨ψ_i | ψ_j⟩` (Section 2 Eq. (6) & Appendix A Eq. (21),
`main.tex:98, 399–401`). -/
@[expose] noncomputable def mclachlanMatrix [Fintype ι]
    (dψ : κ → EuclideanSpace ℂ ι) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ (⟪dψ i, dψ j⟫_ℂ).re

/-- Signed McLachlan right-hand side `C_i = -Re⟨ψ | H | ψ_i⟩` (Section 2 Eq. (6) & Appendix A
Eq. (21), `main.tex:99, 399`). -/
@[expose] noncomputable def mclachlanRHS [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (dψ : κ → EuclideanSpace ℂ ι) : κ → ℝ :=
  fun i ↦ -(⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (dψ i)⟫_ℂ).re

/-- Pure-state Quantum Fisher Information matrix
`F_{ij} = 4 Re(⟨ψ_i | ψ_j⟩ - ⟨ψ_i | ψ⟩⟨ψ | ψ_j⟩)` (Section 5, `main.tex:200`). -/
@[expose] noncomputable def qfiMatrix [Fintype ι] (ψ : EuclideanSpace ℂ ι)
    (dψ : κ → EuclideanSpace ℂ ι) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ 4 * (⟪dψ i, dψ j⟫_ℂ - ⟪dψ i, ψ⟫_ℂ * ⟪ψ, dψ j⟫_ℂ).re

/-- Forward Euler parameter update `θ(τ + δτ) = θ(τ) + θ̇(τ) δτ` (Section 2 Eq. (7),
`main.tex:107`). -/
@[expose] def eulerUpdate (θ θdot : κ → ℝ) (δτ : ℝ) : κ → ℝ :=
  fun i ↦ θ i + θdot i * δτ

end VariationalDefinitions

section McLachlanBasic

variable {ι κ : Type*} [Fintype ι]

/-- The McLachlan metric matrix `M_{ij} = Re⟨ψ_i | ψ_j⟩` is real symmetric. -/
theorem mclachlanMatrix_isSymm (dψ : κ → EuclideanSpace ℂ ι) :
    (mclachlanMatrix dψ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, mclachlanMatrix, Matrix.of_apply]
  rw [← inner_conj_symm, Complex.conj_re]

/-- Quadratic form of the McLachlan matrix equals the squared norm of the tangent combination
`∑_i v_i |ψ_i⟩`. -/
theorem mclachlanMatrix_quadForm [Fintype κ] (dψ : κ → EuclideanSpace ℂ ι) (v : κ → ℝ) :
    ∑ i, ∑ j, mclachlanMatrix dψ i j * v i * v j =
      ‖∑ i, (v i : ℂ) • dψ i‖ ^ 2 := by
  have hsq : ‖∑ i, (v i : ℂ) • dψ i‖ ^ 2 =
      (⟪∑ i, (v i : ℂ) • dψ i, ∑ j, (v j : ℂ) • dψ j⟫_ℂ).re := by
    have h1 : ⟪∑ i, (v i : ℂ) • dψ i, ∑ j, (v j : ℂ) • dψ j⟫_ℂ =
        ((‖∑ i, (v i : ℂ) • dψ i‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [h1, Complex.ofReal_re]
  rw [hsq, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  simp only [mclachlanMatrix, Matrix.of_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The McLachlan metric matrix `M_{ij} = Re⟨ψ_i | ψ_j⟩` is positive semidefinite. -/
theorem mclachlanMatrix_posSemidef (dψ : κ → EuclideanSpace ℂ ι) :
    (mclachlanMatrix dψ).PosSemidef := by
  refine ⟨mclachlanMatrix_isSymm dψ, fun v ↦ ?_⟩
  have hsq : ‖∑ i ∈ v.support, (v i : ℂ) • dψ i‖ ^ 2 =
      v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * mclachlanMatrix dψ i j * xj := by
    have h1 : ⟪∑ i ∈ v.support, (v i : ℂ) • dψ i, ∑ j ∈ v.support, (v j : ℂ) • dψ j⟫_ℂ =
        ((‖∑ i ∈ v.support, (v i : ℂ) • dψ i‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [← Complex.ofReal_re (‖∑ i ∈ v.support, (v i : ℂ) • dψ i‖ ^ 2), ← h1,
      sum_inner, Complex.re_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Complex.re_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [mclachlanMatrix, Matrix.of_apply, star_trivial, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [← hsq]
  exact sq_nonneg _

/-- Constant unit normalization `‖f t‖ = 1` implies `Re⟨f t₀ | f'⟩ = 0`
(Appendix A `main.tex:397`, Section 5 `main.tex:202`). -/
theorem re_inner_eq_zero_of_norm_const {f : ℝ → EuclideanSpace ℂ ι} {f' : EuclideanSpace ℂ ι}
    {t₀ : ℝ} (hnorm : ∀ t, ‖f t‖ = 1) (hf : HasDerivAt f f' t₀) :
    (⟪f t₀, f'⟫_ℂ).re = 0 := by
  have hd := hasDerivAt_norm_sq_complex hf
  have hconst : (fun t : ℝ ↦ ‖f t‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext t; rw [hnorm t]; norm_num
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const t₀ (1 : ℝ))
  linarith

end McLachlanBasic

section McLachlanPrinciple

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- For Hermitian `H`, the signed McLachlan RHS `-Re⟨ψ | H | ψ_i⟩` equals `-Re⟨ψ_i | H | ψ⟩`,
reconciling Section 2 Eq. (6) (`main.tex:99`) with Appendix A Eq. (21) (`main.tex:399`). -/
theorem mclachlanRHS_eq_neg_re_inner_left {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) (dψ : κ → EuclideanSpace ℂ ι) (i : κ) :
    mclachlanRHS H ψ dψ i = -(⟪dψ i, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ⟫_ℂ).re := by
  rw [mclachlanRHS, ← inner_toEuclideanCLM_hermitian_symm hH, ← inner_conj_symm, Complex.conj_re]

/-- Substitution `A = H - E I` drops the energy-offset term when `Re⟨ψ | ψ_i⟩ = 0`
(Appendix A Eq. (21), `main.tex:397–399`). -/
theorem mclachlanRHS_sub_expectation (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (dψ : κ → EuclideanSpace ℂ ι) (horth : ∀ i, (⟪ψ, dψ i⟫_ℂ).re = 0) :
    mclachlanRHS (H - (expectation H ψ : ℂ) • 1) ψ dψ = mclachlanRHS H ψ dψ := by
  funext i
  simp only [mclachlanRHS, map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
    inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, horth i]
  ring

/-- **Expansion of McLachlan's squared-norm objective** (Appendix A Eqs. (17)–(18),
`main.tex:381–387`): for Hermitian `A`,
`‖∑_i v_i |ψ_i⟩ + A |ψ⟩‖² = ∑_{i,j} M_{ij} v_i v_j + 2 ∑_i Re⟨ψ | A | ψ_i⟩ v_i + ⟨ψ | A² | ψ⟩`. -/
theorem mclachlanObj_eq_expand [Fintype κ] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) (dψ : κ → EuclideanSpace ℂ ι) (v : κ → ℝ) :
    mclachlanObj A ψ dψ v =
      (∑ i, ∑ j, mclachlanMatrix dψ i j * v i * v j) +
        2 * (∑ i, (⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (dψ i)⟫_ℂ).re * v i) +
        (⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A * A) ψ⟫_ℂ).re := by
  set w : EuclideanSpace ℂ ι := ∑ i, (v i : ℂ) • dψ i
  set a : EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ
  have hcross : (⟪w, a⟫_ℂ).re =
      ∑ i, (⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (dψ i)⟫_ℂ).re * v i := by
    rw [← inner_conj_symm w a, Complex.conj_re]
    simp only [w, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_toEuclideanCLM_hermitian_symm hA]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hA2 : ‖a‖ ^ 2 = (⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A * A) ψ⟫_ℂ).re := by
    have h1 : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have h2 : ⟪a, a⟫_ℂ = ⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A * A) ψ⟫_ℂ := by
      simp only [a, map_mul, mul_apply_eq_comp]
      exact inner_toEuclideanCLM_hermitian_symm hA ψ _
    rw [← Complex.ofReal_re (‖a‖ ^ 2), ← h1, h2]
  rw [mclachlanObj, norm_sq_add_complex w a, mclachlanMatrix_quadForm, hcross, hA2]

/-- **First variation of McLachlan's objective** (Appendix A Eq. (19), `main.tex:391`):
differentiating `mclachlanObj A ψ dψ (v + t • δv)` at `t = 0`. -/
theorem hasDerivAt_mclachlanObj_dir [Fintype κ] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) (dψ : κ → EuclideanSpace ℂ ι) (v δv : κ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ mclachlanObj A ψ dψ (v + t • δv))
      (2 * ∑ i, ((mclachlanMatrix dψ *ᵥ v) i +
        (⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (dψ i)⟫_ℂ).re) * δv i) 0 := by
  let w : EuclideanSpace ℂ ι :=
    (∑ i, (v i : ℂ) • dψ i) + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ
  let u : EuclideanSpace ℂ ι := ∑ i, (δv i : ℂ) • dψ i
  have hline : ∀ t : ℝ,
      (∑ i, ((v + t • δv) i : ℂ) • dψ i) + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ =
      w + t • u := by
    intro t
    have hsum : ∑ i, ((v + t • δv) i : ℂ) • dψ i =
        (∑ i, (v i : ℂ) • dψ i) + t • ∑ i, (δv i : ℂ) • dψ i := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul, add_smul]
      congr 1
      change (((t : ℂ) * (δv i : ℂ)) • dψ i) = (t : ℝ) • ((δv i : ℂ) • dψ i)
      rw [← smul_smul]; rfl
    rw [hsum]
    simp only [w, u]
    abel
  have hcurve : HasDerivAt (fun t : ℝ ↦ w + t • u) u 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • u) ((1 : ℝ) • u) 0 := (hasDerivAt_id (0 : ℝ)).smul_const u
    simpa only [one_smul] using h1.const_add w
  have hderiv := hasDerivAt_norm_sq_complex hcurve
  have hfun : (fun t : ℝ ↦ mclachlanObj A ψ dψ (v + t • δv)) = fun t ↦ ‖w + t • u‖ ^ 2 := by
    funext t; rw [mclachlanObj, hline t]
  have hre : (⟪w + (0 : ℝ) • u, u⟫_ℂ).re =
      ∑ i, ((mclachlanMatrix dψ *ᵥ v) i +
        (⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (dψ i)⟫_ℂ).re) * δv i := by
    simp only [zero_smul, add_zero, w, u, inner_sum, inner_add_left, sum_inner,
      Complex.re_sum, Complex.add_re]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∑ j, (⟪(v j : ℂ) • dψ j, (δv i : ℂ) • dψ i⟫_ℂ).re =
        (mclachlanMatrix dψ *ᵥ v) i * δv i := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, mclachlanMatrix,
        Matrix.of_apply, ← inner_conj_symm (dψ i) (dψ j)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
      ring
    have h2 : (⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ, (δv i : ℂ) • dψ i⟫_ℂ).re =
        (⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (dψ i)⟫_ℂ).re * δv i := by
      rw [inner_smul_right, inner_toEuclideanCLM_hermitian_symm hA]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1, h2, add_mul]
  rw [hfun]
  rwa [hre] at hderiv

/-- **Stationarity equivalence for McLachlan's variational principle** (Appendix A Eq. (20),
`main.tex:393–395`): all first variations vanish at `v` iff `M v = C`. -/
theorem mclachlanObj_firstVariation_zero_iff [Fintype κ] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) (dψ : κ → EuclideanSpace ℂ ι) (v : κ → ℝ) :
    (∀ δv : κ → ℝ, deriv (fun t : ℝ ↦ mclachlanObj A ψ dψ (v + t • δv)) 0 = 0) ↔
      mclachlanMatrix dψ *ᵥ v = mclachlanRHS A ψ dψ := by
  classical
  constructor
  · intro h
    funext i
    have hi := h (Pi.single i 1)
    rw [(hasDerivAt_mclachlanObj_dir hA ψ dψ v (Pi.single i 1)).deriv] at hi
    simp only [mul_ite, mul_one, mul_zero, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hi
    rw [mclachlanRHS]
    linarith
  · intro h δv
    rw [(hasDerivAt_mclachlanObj_dir hA ψ dψ v δv).deriv]
    have hsum : ∑ i, ((mclachlanMatrix dψ *ᵥ v) i +
        (⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (dψ i)⟫_ℂ).re) * δv i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congrFun h i
      rw [hi, mclachlanRHS]
      ring
    rw [hsum, mul_zero]

/-- **Global minimization equivalence for McLachlan's variational principle** (Appendix A Eq. (20),
`main.tex:393–395`): because `mclachlanObj` is convex quadratic, `v` globally minimizes
`mclachlanObj A ψ dψ` iff `M v = C`. -/
theorem mclachlanObj_isMinOn_iff [Fintype κ] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) (dψ : κ → EuclideanSpace ℂ ι) (v : κ → ℝ) :
    IsMinOn (mclachlanObj A ψ dψ) Set.univ v ↔
      mclachlanMatrix dψ *ᵥ v = mclachlanRHS A ψ dψ := by
  constructor
  · intro hmin
    rw [← mclachlanObj_firstVariation_zero_iff hA ψ dψ v]
    intro δv
    have hlocal : IsLocalMin (fun t : ℝ ↦ mclachlanObj A ψ dψ (v + t • δv)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hmin (Set.mem_univ (v + t • δv))
    exact IsLocalMin.deriv_eq_zero hlocal
  · intro hsol u _
    let δv : κ → ℝ := u - v
    have hu : u = v + (1 : ℝ) • δv := by
      funext i; simp [δv]
    let w : EuclideanSpace ℂ ι :=
      (∑ i, (v i : ℂ) • dψ i) + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ
    let z : EuclideanSpace ℂ ι := ∑ i, (δv i : ℂ) • dψ i
    have hwu : (∑ i, (u i : ℂ) • dψ i) + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ = w + z := by
      have hsum : ∑ i, (u i : ℂ) • dψ i =
          (∑ i, (v i : ℂ) • dψ i) + ∑ i, (δv i : ℂ) • dψ i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hu]
        simp only [Pi.add_apply, one_smul, Complex.ofReal_add, add_smul]
      rw [hsum]; simp only [w, z]; abel
    have horth : (⟪w, z⟫_ℂ).re = 0 := by
      have hzero : deriv (fun t : ℝ ↦ mclachlanObj A ψ dψ (v + t • δv)) 0 = 0 :=
        (mclachlanObj_firstVariation_zero_iff hA ψ dψ v).mpr hsol δv
      have hlin : ∀ t : ℝ, mclachlanObj A ψ dψ (v + t • δv) = ‖w + t • z‖ ^ 2 := by
        intro t
        rw [mclachlanObj]
        congr 2
        have hsum : ∑ i, ((v + t • δv) i : ℂ) • dψ i =
            (∑ i, (v i : ℂ) • dψ i) + t • ∑ i, (δv i : ℂ) • dψ i := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
            Complex.ofReal_mul, add_smul]
          congr 1
          change (((t : ℂ) * (δv i : ℂ)) • dψ i) = (t : ℝ) • ((δv i : ℂ) • dψ i)
          rw [← smul_smul]; rfl
        rw [hsum]; simp only [w, z]; abel
      have hd2 : HasDerivAt (fun t : ℝ ↦ ‖w + t • z‖ ^ 2) (2 * (⟪w, z⟫_ℂ).re) 0 := by
        have hcurve : HasDerivAt (fun t : ℝ ↦ w + t • z) z 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ t • z) ((1 : ℝ) • z) 0 :=
            (hasDerivAt_id' (0 : ℝ)).smul_const z
          simpa only [one_smul] using h1.const_add w
        simpa using hasDerivAt_norm_sq_complex hcurve
      have hfun : (fun t : ℝ ↦ mclachlanObj A ψ dψ (v + t • δv)) = fun t ↦ ‖w + t • z‖ ^ 2 :=
        funext hlin
      rw [hfun, hd2.deriv] at hzero
      linarith
    change mclachlanObj A ψ dψ v ≤ mclachlanObj A ψ dψ u
    rw [mclachlanObj, mclachlanObj, hwu, norm_sq_add_complex w z, horth]
    nlinarith [sq_nonneg ‖z‖]

/-- **McLachlan QITE variational equation** (Section 2 Eqs. (4)–(6) & Appendix A Eq. (21),
`main.tex:89–101, 397–399`): for Hermitian `H` and unit-norm tangent orthogonality
`∀ i, Re⟨ψ | ψ_i⟩ = 0`, minimizing `‖∑_i v_i |ψ_i⟩ + (H - E)|ψ⟩‖²` is equivalent to
`M v = C` with `M_{ij} = Re⟨ψ_i | ψ_j⟩` and `C_i = -Re⟨ψ | H | ψ_i⟩`. -/
theorem mclachlan_qite_isMinOn_iff [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) (dψ : κ → EuclideanSpace ℂ ι)
    (horth : ∀ i, (⟪ψ, dψ i⟫_ℂ).re = 0) (v : κ → ℝ) :
    IsMinOn (mclachlanObj (H - (expectation H ψ : ℂ) • 1) ψ dψ) Set.univ v ↔
      mclachlanMatrix dψ *ᵥ v = mclachlanRHS H ψ dψ := by
  have hA : (H - (expectation H ψ : ℂ) • 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hH.eq]
  rw [mclachlanObj_isMinOn_iff hA ψ dψ v, mclachlanRHS_sub_expectation H ψ dψ horth]

/-- **Sign-discrepancy counterexample** (`main.tex:206, 401` vs `main.tex:99, 208, 399`):
on 1 qubit with `H = Z` and `|ψ(θ)⟩ = R_y(θ)|0⟩` at `θ = π/2`, omitting the minus sign in
`C_i = +Re⟨ψ | H | ψ_i⟩` yields velocity `v⁺ = -2` that strictly fails to minimize McLachlan's
objective (`4 > 0`), whereas the signed RHS `mclachlanRHS` yields `v = 2` achieving the exact
global minimum `0`. -/
theorem mclachlan_unsigned_rhs_counterexample :
    let ψ : ℝ → EuclideanSpace ℂ Bool :=
      fun θ ↦ Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY θ) (ket false)
    let θ₀ : ℝ := Real.pi / 2
    let dψ : Fin 1 → EuclideanSpace ℂ Bool :=
      fun _ ↦ ((1 / 2 : ℂ) •
        Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY (θ₀ + Real.pi)) (ket false))
    let vSigned : Fin 1 → ℝ := fun _ ↦ 2
    let vUnsigned : Fin 1 → ℝ := fun _ ↦ -2
    (∀ θ, ‖ψ θ‖ = 1) ∧
    HasDerivAt ψ (dψ 0) θ₀ ∧
    mclachlanMatrix dψ *ᵥ vSigned = mclachlanRHS pauliZ (ψ θ₀) dψ ∧
    mclachlanMatrix dψ *ᵥ vUnsigned =
      (fun i ↦ (⟪ψ θ₀, Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ (dψ i)⟫_ℂ).re) ∧
    mclachlanObj (pauliZ - (expectation pauliZ (ψ θ₀) : ℂ) • 1) (ψ θ₀) dψ vSigned = 0 ∧
    mclachlanObj (pauliZ - (expectation pauliZ (ψ θ₀) : ℂ) • 1) (ψ θ₀) dψ vUnsigned = 4 ∧
    ¬ IsMinOn (mclachlanObj (pauliZ - (expectation pauliZ (ψ θ₀) : ℂ) • 1) (ψ θ₀) dψ)
        Set.univ vUnsigned := by
  intro ψ θ₀ dψ vSigned vUnsigned
  have hnorm : ∀ θ, ‖ψ θ‖ = 1 := fun θ ↦ by
    have hU := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (rotY θ)).mp
      (rotY_mem_unitaryGroup θ)
    rw [show ψ θ = Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY θ) (ket false) from rfl,
      hU (ket false), norm_ket]
  have hderiv : HasDerivAt ψ (dψ 0) θ₀ := by
    let evalKet : (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) →L[ℝ] EuclideanSpace ℂ Bool :=
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ Bool) (ket false)).restrictScalars ℝ
    exact evalKet.hasFDerivAt.comp_hasDerivAt θ₀ (hasDerivAt_toEuclideanCLM_rotY θ₀)
  have hcos4 : Real.cos (θ₀ / 2) = Real.sqrt 2 / 2 := by
    have h : θ₀ / 2 = Real.pi / 4 := by dsimp [θ₀]; ring
    rw [h, Real.cos_pi_div_four]
  have hsin4 : Real.sin (θ₀ / 2) = Real.sqrt 2 / 2 := by
    have h : θ₀ / 2 = Real.pi / 4 := by dsimp [θ₀]; ring
    rw [h, Real.sin_pi_div_four]
  have hcos34 : Real.cos ((θ₀ + Real.pi) / 2) = -(Real.sqrt 2 / 2) := by
    rw [add_div, Real.cos_add_pi_div_two, hsin4]
  have hsin34 : Real.sin ((θ₀ + Real.pi) / 2) = Real.sqrt 2 / 2 := by
    rw [add_div, Real.sin_add_pi_div_two, hcos4]
  have hψ_val : ∀ b : Bool, (ψ θ₀).ofLp b = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := fun b ↦ by
    change (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY θ₀) (ket false)).ofLp b = _
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec]
    cases b <;> simp [dotProduct, ket_apply, rotY_apply, hcos4, hsin4]
  have hdψ_val : ∀ b : Bool, (dψ 0).ofLp b =
      if b then ((Real.sqrt 2 / 4 : ℝ) : ℂ) else -((Real.sqrt 2 / 4 : ℝ) : ℂ) := fun b ↦ by
    change (((1 / 2 : ℂ) •
      Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY (θ₀ + Real.pi)) (ket false))).ofLp b = _
    rw [PiLp.smul_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec]
    cases b <;>
      simp [dotProduct, ket_apply, rotY_apply, hcos34, hsin34] <;> ring
  have hZψ : ∀ b : Bool, (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ (ψ θ₀)).ofLp b =
      if b then -((Real.sqrt 2 / 2 : ℝ) : ℂ) else ((Real.sqrt 2 / 2 : ℝ) : ℂ) := fun b ↦ by
    rw [Matrix.ofLp_toEuclideanCLM, pauliZ_mulVec, hψ_val]
    cases b <;> simp
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE0 : expectation pauliZ (ψ θ₀) = 0 := by
    rw [expectation_eq_sum_coords]
    simp only [Fintype.sum_bool, hψ_val, hZψ, ↓reduceIte, Bool.false_eq_true, Complex.add_re,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.conj_ofReal, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hM00 : mclachlanMatrix dψ 0 0 = 1 / 4 := by
    simp only [mclachlanMatrix, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
      Fintype.sum_bool, hdψ_val, ↓reduceIte, Bool.false_eq_true, map_neg, Complex.conj_ofReal,
      Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith [hsq2]
  have hC0 : (⟪ψ θ₀, Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ (dψ 0)⟫_ℂ).re = -1 / 2 := by
    rw [← inner_toEuclideanCLM_hermitian_symm pauliZ_isHermitian]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_bool, hZψ, hdψ_val,
      ↓reduceIte, Bool.false_eq_true, map_neg, Complex.conj_ofReal, Complex.add_re,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hsq2]
  have hS : mclachlanMatrix dψ *ᵥ vSigned = mclachlanRHS pauliZ (ψ θ₀) dψ := by
    funext i; fin_cases i
    simp [Matrix.mulVec, dotProduct, mclachlanRHS, hM00, hC0, vSigned]
    norm_num
  have hU : mclachlanMatrix dψ *ᵥ vUnsigned =
      (fun i ↦ (⟪ψ θ₀, Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ (dψ i)⟫_ℂ).re) := by
    funext i; fin_cases i
    simp [Matrix.mulVec, dotProduct, hM00, hC0, vUnsigned]
    norm_num
  have hObjS :
      mclachlanObj (pauliZ - (expectation pauliZ (ψ θ₀) : ℂ) • 1) (ψ θ₀) dψ vSigned = 0 := by
    rw [mclachlanObj, hE0]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, Fin.sum_univ_one]
    have hvec0 : (vSigned 0 : ℂ) • dψ 0 +
        Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ (ψ θ₀) = 0 := by
      ext b
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hdψ_val, hZψ,
        vSigned]
      cases b <;> simp <;> ring
    rw [hvec0, norm_zero, sq, mul_zero]
  have hObjU :
      mclachlanObj (pauliZ - (expectation pauliZ (ψ θ₀) : ℂ) • 1) (ψ θ₀) dψ vUnsigned = 4 := by
    rw [mclachlanObj, hE0]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, Fin.sum_univ_one]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    have hval : ∀ b : Bool, ((vUnsigned 0 : ℂ) • dψ 0 +
        Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliZ (ψ θ₀)).ofLp b =
        if b then -((Real.sqrt 2 : ℝ) : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ) := fun b ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdψ_val, hZψ, vUnsigned]
      cases b <;> simp <;> ring
    simp only [hval, ↓reduceIte, Bool.false_eq_true, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hsq2]
    norm_num
  refine ⟨hnorm, hderiv, hS, hU, hObjS, hObjU, fun hmin ↦ ?_⟩
  have hle : mclachlanObj (pauliZ - (expectation pauliZ (ψ θ₀) : ℂ) • 1) (ψ θ₀) dψ vUnsigned ≤
      mclachlanObj (pauliZ - (expectation pauliZ (ψ θ₀) : ℂ) • 1) (ψ θ₀) dψ vSigned :=
    hmin (Set.mem_univ vSigned)
  linarith

end McLachlanPrinciple

section RealAmplitudeHelpers

variable {ι κ : Type*}

/-- The derivative of a curve of real-amplitude states also has purely real amplitudes. -/
theorem isRealAmplitude_hasDerivAt [Finite ι] [ContinuousSMul ℝ (EuclideanSpace ℂ ι)]
    {f : ℝ → EuclideanSpace ℂ ι} {f' : EuclideanSpace ℂ ι} {t₀ : ℝ}
    (hreal : ∀ t, IsRealAmplitude (f t)) (hf : HasDerivAt f f' t₀) :
    IsRealAmplitude f' := by
  let _ : Fintype ι := Fintype.ofFinite ι
  intro x
  let imProj : EuclideanSpace ℂ ι →L[ℝ] ℝ :=
    Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) x).restrictScalars ℝ)
  have hd : HasDerivAt (fun t ↦ ((f t).ofLp x).im) (f'.ofLp x).im t₀ :=
    imProj.hasFDerivAt.comp_hasDerivAt t₀ hf
  have h0 : (fun t ↦ ((f t).ofLp x).im) = fun _ ↦ (0 : ℝ) := by
    funext t; exact hreal t x
  rw [h0] at hd
  exact hd.unique (hasDerivAt_const t₀ (0 : ℝ))

/-- The inner product of two real-amplitude state vectors is purely real
(Section 5, `main.tex:202`). -/
theorem inner_eq_re_of_isRealAmplitude [Fintype ι] {φ ψ : EuclideanSpace ℂ ι}
    (hφ : IsRealAmplitude φ) (hψ : IsRealAmplitude ψ) :
    ⟪φ, ψ⟫_ℂ = ((⟪φ, ψ⟫_ℂ).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.im_sum, Complex.mul_im,
      Complex.conj_im, Complex.ofReal_im]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [hφ x, hψ x]; ring

/-- For a normalized real-amplitude curve `t ↦ |ψ(t)⟩`, the overlap `⟨ψ' | ψ⟩` vanishes
identically (Section 5, `main.tex:202`). -/
theorem inner_eq_zero_of_norm_const_of_isRealAmplitude [Fintype ι]
    {f : ℝ → EuclideanSpace ℂ ι} {f' : EuclideanSpace ℂ ι} {t₀ : ℝ}
    (hnorm : ∀ t, ‖f t‖ = 1) (hreal : ∀ t, IsRealAmplitude (f t)) (hf : HasDerivAt f f' t₀) :
    ⟪f', f t₀⟫_ℂ = 0 ∧ ⟪f t₀, f'⟫_ℂ = 0 := by
  have hreal' : IsRealAmplitude f' := isRealAmplitude_hasDerivAt hreal hf
  have hre : (⟪f t₀, f'⟫_ℂ).re = 0 := re_inner_eq_zero_of_norm_const hnorm hf
  have h0 : ⟪f t₀, f'⟫_ℂ = 0 := by
    rw [inner_eq_re_of_isRealAmplitude (hreal t₀) hreal', hre, Complex.ofReal_zero]
  refine ⟨?_, h0⟩
  rw [← inner_conj_symm, h0, map_zero]

/-- **Quantum Fisher Information equals `4 M` for real-amplitude normalized states**
(Section 5, `main.tex:200–202`): whenever `⟨ψ_i | ψ⟩ = 0` for all `i`, `F_{ij} = 4 M_{ij}`. -/
theorem qfiMatrix_eq_four_smul_mclachlanMatrix [Fintype ι] (ψ : EuclideanSpace ℂ ι)
    (dψ : κ → EuclideanSpace ℂ ι) (hvanish : ∀ i, ⟪dψ i, ψ⟫_ℂ = 0) :
    qfiMatrix ψ dψ = (4 : ℝ) • mclachlanMatrix dψ := by
  ext i j
  simp [qfiMatrix, mclachlanMatrix, hvanish i]

/-- **Sharpness witness**: for a complex-phase normalized state family `|ψ(θ)⟩ = e^{i θ}|0⟩`,
`F_{00} = 0 ≠ 4 = 4 M_{00}`, confirming that the real-amplitude hypothesis in Section 5
(`main.tex:202`) is mathematically essential. -/
theorem qfiMatrix_ne_four_smul_mclachlanMatrix_complex_counterexample :
    let ψ : ℝ → EuclideanSpace ℂ Bool := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ)) • ket false
    let dψ : Fin 1 → EuclideanSpace ℂ Bool := fun _ ↦ Complex.I • ket false
    (∀ θ, ‖ψ θ‖ = 1) ∧
    HasDerivAt ψ (dψ 0) 0 ∧
    mclachlanMatrix dψ 0 0 = 1 ∧
    qfiMatrix (ψ 0) dψ 0 0 = 0 ∧
    qfiMatrix (ψ 0) dψ ≠ (4 : ℝ) • mclachlanMatrix dψ := by
  intro ψ dψ
  have hnorm : ∀ θ, ‖ψ θ‖ = 1 := fun θ ↦ by
    simp only [ψ, norm_smul, norm_ket, mul_one]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hderiv : HasDerivAt ψ (dψ 0) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) Complex.I 0 := by
      have hid := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
      simpa using hid.const_mul Complex.I
    have h2 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
        (Complex.exp (Complex.I * (0 : ℂ)) * Complex.I) 0 := h1.cexp
    simpa [ψ, dψ] using h2.smul_const (ket false)
  have hnorm_d : ‖Complex.I • (ket false : EuclideanSpace ℂ Bool)‖ = 1 := by
    simp [norm_smul, norm_ket]
  have hM00 : mclachlanMatrix dψ 0 0 = 1 := by
    simp only [mclachlanMatrix, Matrix.of_apply, dψ]
    have h1 : ⟪Complex.I • (ket false : EuclideanSpace ℂ Bool),
        Complex.I • (ket false : EuclideanSpace ℂ Bool)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm_d]; simp
    rw [h1, Complex.one_re]
  have hF00 : qfiMatrix (ψ 0) dψ 0 0 = 0 := by
    simp only [qfiMatrix, Matrix.of_apply, ψ, dψ, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_smul]
    have h1 : ⟪Complex.I • (ket false : EuclideanSpace ℂ Bool),
        Complex.I • (ket false : EuclideanSpace ℂ Bool)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm_d]; simp
    have h2 : ⟪Complex.I • (ket false : EuclideanSpace ℂ Bool), ket false⟫_ℂ = -Complex.I := by
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K, norm_ket]; simp
    have h3 : ⟪(ket false : EuclideanSpace ℂ Bool), Complex.I • ket false⟫_ℂ = Complex.I := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_ket]; simp
    rw [h1, h2, h3]
    simp [Complex.I_mul_I]
  refine ⟨hnorm, hderiv, hM00, hF00, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  simp [hF00, hM00] at h00

end RealAmplitudeHelpers

section QfiReformulation

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- **Energy gradient identity** (Section 5 Eq. (14), `main.tex:204–207`): for Hermitian `H` and
partial derivative `|ψ_i⟩ = ∂|ψ(θ)⟩/∂θ_i`,
`∂⟨H⟩/∂θ_i = 2 Re⟨ψ | H | ψ_i⟩` and `mclachlanRHS H (ψ θ) dψ i = -(1/2) ∂⟨H⟩/∂θ_i`. -/
theorem mclachlanRHS_eq_neg_half_deriv_expectation [DecidableEq κ]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : (κ → ℝ) → EuclideanSpace ℂ ι} {θ : κ → ℝ} {dψ : κ → EuclideanSpace ℂ ι}
    (i : κ) (hd : HasDerivAt (fun t : ℝ ↦ ψ (Function.update θ i t)) (dψ i) (θ i)) :
    deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i) =
      2 * (⟪ψ θ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (dψ i)⟫_ℂ).re ∧
    mclachlanRHS H (ψ θ) dψ i =
      -(1 / 2 : ℝ) * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i) := by
  have hE := hasDerivAt_expectation hH hd
  simp only [Function.update_eq_self] at hE
  have h1 := hE.deriv
  refine ⟨h1, ?_⟩
  rw [h1, mclachlanRHS]
  ring

/-- **QFI–Gradient reformulation of variational QITE** (Section 5, `main.tex:200–208`):
for any Hermitian `H` and normalized real-amplitude family `ψ : (κ → ℝ) → EuclideanSpace ℂ ι`
with coordinate partial derivatives `dψ i`, McLachlan's equation `M v = C` is equivalent to
`∑_j F_{ij} v_j = -2 ∂_i ⟨H⟩_ψ`. -/
theorem mclachlan_iff_qfi_gradient [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : (κ → ℝ) → EuclideanSpace ℂ ι} {θ : κ → ℝ} {dψ : κ → EuclideanSpace ℂ ι}
    (hnorm : ∀ φ, ‖ψ φ‖ = 1) (hreal : ∀ φ, IsRealAmplitude (ψ φ))
    (hd : ∀ i, HasDerivAt (fun t : ℝ ↦ ψ (Function.update θ i t)) (dψ i) (θ i))
    (v : κ → ℝ) :
    mclachlanMatrix dψ *ᵥ v = mclachlanRHS H (ψ θ) dψ ↔
      qfiMatrix (ψ θ) dψ *ᵥ v =
        fun i ↦ -2 * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i) := by
  have hvanish : ∀ i, ⟪dψ i, ψ θ⟫_ℂ = 0 := fun i ↦ by
    have h := inner_eq_zero_of_norm_const_of_isRealAmplitude
      (fun t ↦ hnorm (Function.update θ i t))
      (fun t ↦ hreal (Function.update θ i t)) (hd i)
    simpa [Function.update_eq_self] using h.1
  have hF : qfiMatrix (ψ θ) dψ = (4 : ℝ) • mclachlanMatrix dψ :=
    qfiMatrix_eq_four_smul_mclachlanMatrix (ψ θ) dψ hvanish
  have hRHS : (fun i ↦ -2 * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i)) =
      (4 : ℝ) • mclachlanRHS H (ψ θ) dψ := by
    funext i
    have hgrad := (mclachlanRHS_eq_neg_half_deriv_expectation hH i (hd i)).2
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  rw [hF, hRHS, Matrix.smul_mulVec]
  constructor
  · intro h; rw [h]
  · intro h
    funext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    linarith

/-- Any velocity `v` solving the QFI–gradient QITE equation `F v = -2 ∇E` yields non-positive
directional energy derivative `∑_i v_i ∂_i E = -(1/2) vᵀ F v = -2 ‖∑_i v_i |ψ_i⟩‖² ≤ 0`. -/
theorem qfi_gradient_energy_descent [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : (κ → ℝ) → EuclideanSpace ℂ ι} {θ : κ → ℝ} {dψ : κ → EuclideanSpace ℂ ι}
    (hnorm : ∀ φ, ‖ψ φ‖ = 1) (hreal : ∀ φ, IsRealAmplitude (ψ φ))
    (hd : ∀ i, HasDerivAt (fun t : ℝ ↦ ψ (Function.update θ i t)) (dψ i) (θ i))
    {v : κ → ℝ}
    (hsol : qfiMatrix (ψ θ) dψ *ᵥ v =
      fun i ↦ -2 * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i)) :
    ∑ i, v i * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i) =
      -2 * ‖∑ i, (v i : ℂ) • dψ i‖ ^ 2 ∧
    ∑ i, v i * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i) ≤ 0 := by
  have hM : mclachlanMatrix dψ *ᵥ v = mclachlanRHS H (ψ θ) dψ :=
    (mclachlan_iff_qfi_gradient hH hnorm hreal hd v).mpr hsol
  have heq : ∑ i, v i * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i) =
      -2 * ‖∑ i, (v i : ℂ) • dψ i‖ ^ 2 := by
    rw [← mclachlanMatrix_quadForm dψ v]
    have h1 : ∀ i, v i * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i) =
        -2 * ∑ j, mclachlanMatrix dψ i j * v i * v j := fun i ↦ by
      have hgrad := (mclachlanRHS_eq_neg_half_deriv_expectation hH i (hd i)).2
      have hi := congrFun hM i
      rw [Matrix.mulVec, dotProduct] at hi
      have hsum : ∑ j, mclachlanMatrix dψ i j * v i * v j =
          v i * ∑ j, mclachlanMatrix dψ i j * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum, hi, hgrad]
      ring
    simp_rw [h1, ← Finset.mul_sum]
  exact ⟨heq, by rw [heq]; nlinarith [sq_nonneg ‖∑ i, (v i : ℂ) • dψ i‖]⟩

/-- **Unique velocity solution when `M` is invertible** (Section 2 Eq. (7), `main.tex:109`):
when `IsUnit (mclachlanMatrix dψ).det`, the velocity `θ̇ = M⁻¹ C` is the unique global minimizer
of McLachlan's QITE variational objective. -/
theorem mclachlan_unique_minimizer_of_isUnit [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} {dψ : κ → EuclideanSpace ℂ ι}
    (hre : ∀ i, (⟪ψ, dψ i⟫_ℂ).re = 0)
    (hdet : IsUnit (mclachlanMatrix dψ).det) :
    ∀ v : κ → ℝ,
      IsMinOn (mclachlanObj (H - (expectation H ψ : ℂ) • 1) ψ dψ) Set.univ v ↔
        v = (mclachlanMatrix dψ)⁻¹ *ᵥ mclachlanRHS H ψ dψ := by
  intro v
  rw [mclachlan_qite_isMinOn_iff hH ψ dψ hre v]
  constructor
  · intro hv
    have hmul := congrArg ((mclachlanMatrix dψ)⁻¹ *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
    exact hmul
  · intro hv
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Forward Euler parameter update `eulerUpdate θ v δτ = θ + v δτ` satisfies `eulerUpdate θ v 0 = θ`
and has coordinate derivative `v i` at `δτ = 0` (Section 2 Eq. (7), `main.tex:107`). -/
theorem eulerUpdate_zero_and_hasDerivAt (θ v : κ → ℝ) :
    eulerUpdate θ v 0 = θ ∧
    ∀ i : κ, HasDerivAt (fun δτ : ℝ ↦ eulerUpdate θ v δτ i) (v i) 0 := by
  refine ⟨by funext i; simp [eulerUpdate], fun i ↦ ?_⟩
  have h1 : HasDerivAt (fun δτ : ℝ ↦ v i * δτ) (v i * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_mul (v i)
  simpa [eulerUpdate, mul_one] using h1.const_add (θ i)

/-- **Equivalence of McLachlan and QFI Euler updates** (Section 2 Eq. (7) & Section 5,
`main.tex:107–109, 208`): when `M` is invertible for a normalized real-amplitude family, the
forward Euler parameter update using `M⁻¹ C` coincides identically with the update using
`F⁻¹ (-2 ∇E)`. -/
theorem eulerUpdate_qfi_eq_mclachlan [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : (κ → ℝ) → EuclideanSpace ℂ ι} {θ : κ → ℝ} {dψ : κ → EuclideanSpace ℂ ι}
    (hnorm : ∀ φ, ‖ψ φ‖ = 1) (hreal : ∀ φ, IsRealAmplitude (ψ φ))
    (hd : ∀ i, HasDerivAt (fun t : ℝ ↦ ψ (Function.update θ i t)) (dψ i) (θ i))
    (hdet : IsUnit (mclachlanMatrix dψ).det) (δτ : ℝ) :
    let vM := (mclachlanMatrix dψ)⁻¹ *ᵥ mclachlanRHS H (ψ θ) dψ
    let vF := (qfiMatrix (ψ θ) dψ)⁻¹ *ᵥ
      fun i ↦ -2 * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i)
    IsUnit (qfiMatrix (ψ θ) dψ).det ∧
    vF = vM ∧
    eulerUpdate θ vF δτ = eulerUpdate θ vM δτ := by
  intro vM vF
  have hvanish : ∀ i, ⟪dψ i, ψ θ⟫_ℂ = 0 := fun i ↦ by
    have h := inner_eq_zero_of_norm_const_of_isRealAmplitude
      (fun t ↦ hnorm (Function.update θ i t))
      (fun t ↦ hreal (Function.update θ i t)) (hd i)
    simpa [Function.update_eq_self] using h.1
  have hF : qfiMatrix (ψ θ) dψ = (4 : ℝ) • mclachlanMatrix dψ :=
    qfiMatrix_eq_four_smul_mclachlanMatrix (ψ θ) dψ hvanish
  have hdetF : IsUnit (qfiMatrix (ψ θ) dψ).det := by
    rw [hF, Matrix.det_smul]
    exact (IsUnit.mk0 ((4 : ℝ) ^ Fintype.card κ) (pow_ne_zero _ (by norm_num))).mul hdet
  have hsolM : mclachlanMatrix dψ *ᵥ vM = mclachlanRHS H (ψ θ) dψ := by
    dsimp only [vM]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsolF : qfiMatrix (ψ θ) dψ *ᵥ vM =
      fun i ↦ -2 * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ i t))) (θ i) :=
    (mclachlan_iff_qfi_gradient hH hnorm hreal hd vM).mp hsolM
  have hvEq : vF = vM := by
    dsimp only [vF]
    rw [← hsolF, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetF, Matrix.one_mulVec]
  exact ⟨hdetF, hvEq, by rw [hvEq]⟩

end QfiReformulation

section RyCnotAnsatz

/-- Single-qubit `R_y(θ)` gate placed on qubit `q : Fin n`. -/
noncomputable def placeRotY (n : ℕ) (q : Fin n) (θ : ℝ) : PlacedGate n :=
  ⟨1, rotYGate θ, ⟨fun _ ↦ q, fun a b _ ↦ Subsingleton.elim a b⟩⟩

/-- Two-qubit CNOT gate placed on control qubit `c` and target qubit `t` (`c ≠ t`). -/
noncomputable def placeCnot (n : ℕ) (c t : Fin n) (hct : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.cnot, ⟨fun i ↦ if i = 0 then c else t, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; exact hct (by simpa using hab)
    · exfalso; exact hct.symm (by simpa using hab)
    · rfl⟩⟩

/-- One layer of `R_y` rotations applied to all `n` qubits (Section 5, `main.tex:188`). -/
noncomputable def ryLayer (n : ℕ) (θ : Fin n → ℝ) : Circuit n :=
  List.ofFn fun q : Fin n ↦ placeRotY n q (θ q)

/-- One entangling layer of CNOT gates on a specified list of distinct qubit pairs
(Section 5, `main.tex:188`). -/
noncomputable def entanglingLayer (n : ℕ)
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) : Circuit n :=
  pairs.map fun p ↦ placeCnot n p.1.1 p.1.2 p.2

/-- Hardware-efficient `d`-layer `R_y`+CNOT variational circuit ansatz consisting of a base `R_y`
layer followed by `d` alternating entangling CNOT and `R_y` layers (Section 5 Fig. 1 & Section 7,
`main.tex:188–196, 339`). -/
noncomputable def variationalAnsatz (n : ℕ)
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    ∀ d : ℕ, (Fin (d + 1) → Fin n → ℝ) → Circuit n
  | 0, θ => ryLayer n (θ 0)
  | d + 1, θ =>
      variationalAnsatz n pairs d (fun l ↦ θ l.castSucc) ++
        entanglingLayer n pairs ++ ryLayer n (θ (Fin.last (d + 1)))

/-- State prepared by the `R_y`+CNOT variational ansatz starting from `|0…0⟩`
(Section 2 Eq. (3) & Section 5, `main.tex:84, 188`). -/
noncomputable def ansatzState (n : ℕ)
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) (d : ℕ)
    (θ : Fin (d + 1) → Fin n → ℝ) : Qubits n :=
  Circuit.run (variationalAnsatz n pairs d θ) (fun _ ↦ false)

/-- Parameter assignment setting base-layer `R_y` angles to `π/2` and all subsequent angles to `0`
(Section 7, `main.tex:339`). -/
noncomputable def uniformInitAngles (n d : ℕ) : Fin (d + 1) → Fin n → ℝ :=
  fun l _ ↦ if l = 0 then Real.pi / 2 else 0

/-- Placing a real-entry gate produces a real-entry matrix on `n` qubits. -/
theorem hasRealEntries_placedGate_matrix {n : ℕ} (g : PlacedGate n)
    (hg : HasRealEntries (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    HasRealEntries (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  intro y x
  rw [PlacedGate.matrix_apply]
  split_ifs
  · exact hg _ _
  · exact Complex.zero_im

/-- Evaluating a real-entry placed gate preserves real computational-basis amplitudes. -/
theorem isRealAmplitude_placedGate_eval {n : ℕ} (g : PlacedGate n)
    (hg : HasRealEntries (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {ψ : Qubits n} (hψ : IsRealAmplitude ψ) :
    IsRealAmplitude (g.eval ψ) := by
  intro y
  have hreal := hasRealEntries_placedGate_matrix g hg
  change (((g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp) y).im = 0
  simp only [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [hreal y x, hψ x]; ring

/-- Evaluating a circuit whose gates all have real entries preserves real amplitudes. -/
theorem isRealAmplitude_circuit_eval {n : ℕ} (C : Circuit n)
    (hC : ∀ g ∈ C, HasRealEntries (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {ψ : Qubits n} (hψ : IsRealAmplitude ψ) :
    IsRealAmplitude (Circuit.eval C ψ) := by
  induction C generalizing ψ with
  | nil => simpa [Circuit.eval_nil] using hψ
  | cons g rest ih =>
    rw [Circuit.eval_cons]
    refine ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem g hg')) ?_
    exact isRealAmplitude_placedGate_eval g (hC g List.mem_cons_self) hψ

/-- Every gate in `variationalAnsatz n pairs d θ` has purely real matrix entries. -/
theorem hasRealEntries_variationalAnsatz (n : ℕ)
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) (d : ℕ)
    (θ : Fin (d + 1) → Fin n → ℝ) :
    ∀ g ∈ variationalAnsatz n pairs d θ,
      HasRealEntries (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) := by
  have hry : ∀ φ : Fin n → ℝ, ∀ g ∈ ryLayer n φ,
      HasRealEntries (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) := by
    intro φ g hg
    rw [ryLayer, List.mem_ofFn] at hg
    rcases hg with ⟨q, rfl⟩
    dsimp only [placeRotY]
    intro y x
    rw [rotYGate_apply]
    exact hasRealEntries_rotY (φ q) (y 0) (x 0)
  have hcnot : ∀ g ∈ entanglingLayer n pairs,
      HasRealEntries (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) := by
    intro g hg
    rw [entanglingLayer, List.mem_map] at hg
    rcases hg with ⟨p, _, rfl⟩
    dsimp only [placeCnot]
    intro y x
    rw [Gate.cnot_apply]
    split_ifs <;> simp
  induction d with
  | zero => exact hry (θ 0)
  | succ d ih =>
    intro g hg
    simp only [variationalAnsatz, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact ih (fun l ↦ θ l.castSucc) g hg
    · exact hcnot g hg
    · exact hry (θ (Fin.last (d + 1))) g hg

/-- **Real-amplitude preservation of the `R_y`+CNOT ansatz** (Section 5, `main.tex:188`):
for any `n` qubits, depth `d`, CNOT entangling list `pairs`, and parameters `θ`, the prepared state
`ansatzState n pairs d θ` has purely real computational-basis amplitudes. -/
theorem isRealAmplitude_ansatzState (n : ℕ)
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) (d : ℕ)
    (θ : Fin (d + 1) → Fin n → ℝ) :
    IsRealAmplitude (ansatzState n pairs d θ) := by
  refine isRealAmplitude_circuit_eval _ (hasRealEntries_variationalAnsatz n pairs d θ) ?_
  intro x
  simp only [ket_apply]
  split_ifs <;> simp

/-- Every `ansatzState n pairs d θ` has unit norm. -/
theorem norm_ansatzState (n : ℕ)
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) (d : ℕ)
    (θ : Fin (d + 1) → Fin n → ℝ) :
    ‖ansatzState n pairs d θ‖ = 1 :=
  Circuit.norm_run _ _

/-- Action of a placed `R_y(θ)` gate on qubit `q` in the computational basis. -/
private theorem placeRotY_eval_apply {n : ℕ} (q : Fin n) (θ : ℝ) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((placeRotY n q θ).eval ψ).ofLp y =
      rotY θ (y q) false * ψ.ofLp (Function.update y q false) +
        rotY θ (y q) true * ψ.ofLp (Function.update y q true) := by
  change (((placeRotY n q θ).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp) y = _
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ x : Fin n → Bool,
      ((placeRotY n q θ).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x * ψ.ofLp x =
      if x = Function.update y q (x q) then rotY θ (y q) (x q) * ψ.ofLp x else 0 := by
    intro x
    rw [PlacedGate.matrix_apply]
    change (if ∀ j : Fin n, (¬∃ _ : Fin 1, q = j) → y j = x j
      then (rotYGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y q) (fun _ ↦ x q)
      else 0) * ψ.ofLp x = _
    rw [rotYGate_apply]
    have hiff : (∀ j : Fin n, (¬∃ _ : Fin 1, q = j) → y j = x j) ↔
        x = Function.update y q (x q) := by
      constructor
      · intro h
        funext j
        by_cases hj : j = q
        · subst hj; simp
        · rw [Function.update, dite_eq_right (by intro h1; exact False.elim (hj h1))]
          exact (h j (fun ⟨_, hi⟩ ↦ hj hi.symm)).symm
      · intro h j hj
        have hne : j ≠ q := fun hq ↦ hj ⟨0, hq.symm⟩
        rw [h, Function.update, dite_eq_right (by intro h1; exact False.elim (hne h1))]
    by_cases hcond : x = Function.update y q (x q)
    · have h1 : ∀ j : Fin n, (¬∃ _ : Fin 1, q = j) → y j = x j := hiff.mpr hcond
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1)),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond))]
    · have h1 : ¬ ∀ j : Fin n, (¬∃ _ : Fin 1, q = j) → y j = x j := fun h ↦ hcond (hiff.mp h)
      rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h1 hp)),
        ite_eq_right_iff.mpr (fun hp ↦ False.elim (hcond hp)), zero_mul]
  simp_rw [hterm]
  let S : Finset (Fin n → Bool) := {Function.update y q false, Function.update y q true}
  have hsub : ∑ x : Fin n → Bool,
      (if x = Function.update y q (x q) then rotY θ (y q) (x q) * ψ.ofLp x else 0) =
      ∑ x ∈ S, (if x = Function.update y q (x q) then rotY θ (y q) (x q) * ψ.ofLp x else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_
    have hne : x ≠ Function.update y q (x q) := by
      intro heq
      apply hx
      cases hxq : x q
      · rw [hxq] at heq
        exact Finset.mem_insert.mpr (Or.inl heq)
      · rw [hxq] at heq
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr heq))
    simp only [hne, ↓reduceIte]
  have hne_ft : Function.update y q false ≠ Function.update y q true := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [hsub, Finset.sum_pair hne_ft]
  simp only [Function.update_self, ↓reduceIte]

/-- Exact `π`-shift derivative of a single placed `R_y(θ)` gate acting on a fixed state `ψ`. -/
theorem hasDerivAt_placeRotY_eval {n : ℕ} (q : Fin n) (θ : ℝ) (ψ : Qubits n) :
    HasDerivAt (fun u : ℝ ↦ (placeRotY n q u).eval ψ)
      ((1 / 2 : ℂ) • (placeRotY n q (θ + Real.pi)).eval ψ) θ := by
  have hcoord : ∀ y : Fin n → Bool,
      HasDerivAt (fun u : ℝ ↦ ((placeRotY n q u).eval ψ).ofLp y)
        (((1 / 2 : ℂ) • (placeRotY n q (θ + Real.pi)).eval ψ).ofLp y) θ := by
    intro y
    have h0 := (hasDerivAt_rotY_apply θ (y q) false).mul_const
      (ψ.ofLp (Function.update y q false))
    have h1 := (hasDerivAt_rotY_apply θ (y q) true).mul_const
      (ψ.ofLp (Function.update y q true))
    have hsum := h0.fun_add h1
    have hval :
        (1 / 2 : ℂ) * rotY (θ + Real.pi) (y q) false * ψ.ofLp (Function.update y q false) +
          (1 / 2 : ℂ) * rotY (θ + Real.pi) (y q) true * ψ.ofLp (Function.update y q true) =
        (((1 / 2 : ℂ) • (placeRotY n q (θ + Real.pi)).eval ψ).ofLp y) := by
      rw [PiLp.smul_apply, smul_eq_mul, placeRotY_eval_apply]
      ring
    exact (hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ placeRotY_eval_apply q u ψ y)).congr_deriv hval
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n → Bool)))
    fun y _ ↦ (hcoord y).smul_const (ket y)
  have hfun : (fun u : ℝ ↦ (placeRotY n q u).eval ψ) =
      fun u ↦ ∑ y : Fin n → Bool, ((placeRotY n q u).eval ψ).ofLp y • ket y := by
    funext u; exact (sum_smul_ket _).symm
  have hval : (∑ y : Fin n → Bool,
      (((1 / 2 : ℂ) • (placeRotY n q (θ + Real.pi)).eval ψ).ofLp y) • ket y) =
      (1 / 2 : ℂ) • (placeRotY n q (θ + Real.pi)).eval ψ := sum_smul_ket _
  rw [hfun, ← hval]
  exact hsum

/-- Action of a list of `R_y` rotations on distinct wires `0, …, k-1` on `|0…0⟩`: product of
single-qubit `R_y` amplitudes. -/
private theorem ryPrefix_eval_ket_false {n : ℕ} (θ : Fin n → ℝ) :
    ∀ k : ℕ, (hk : k ≤ n) → ∀ y : Fin n → Bool,
      (Circuit.eval (List.ofFn fun i : Fin k ↦ placeRotY n ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
          (θ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) (ket (fun _ ↦ false))).ofLp y =
      if ∀ j : Fin n, k ≤ j.val → y j = false then
        ∏ i : Fin k, rotY (θ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
          (y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) false
      else 0 := by
  intro k
  induction k with
  | zero =>
    intro hk y
    simp only [List.ofFn_zero, Circuit.eval_nil, ket_apply, Finset.univ_eq_empty, Finset.prod_empty,
      Nat.zero_le, forall_const]
    have hiff : y = (fun _ ↦ false) ↔ ∀ j : Fin n, y j = false := funext_iff
    simp [hiff]
  | succ k ih =>
    intro hk y
    have hkn : k < n := hk
    have hofFn : (List.ofFn fun i : Fin (k + 1) ↦
        placeRotY n ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ (θ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) =
        (List.ofFn fun i : Fin k ↦ placeRotY n ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkn)⟩
          (θ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkn)⟩)) ++
        [placeRotY n ⟨k, hkn⟩ (θ ⟨k, hkn⟩)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [hofFn, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    set ψk := Circuit.eval (List.ofFn fun i : Fin k ↦
      placeRotY n ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkn)⟩
        (θ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkn)⟩)) (ket (fun _ ↦ false))
    rw [placeRotY_eval_apply]
    have htrue0 : ψk.ofLp (Function.update y ⟨k, hkn⟩ true) = 0 := by
      rw [ih (Nat.le_of_lt hkn)]
      have hnot : ¬ ∀ j : Fin n, k ≤ j.val → Function.update y ⟨k, hkn⟩ true j = false := by
        intro hall
        have hk0 := hall ⟨k, hkn⟩ le_rfl
        simp at hk0
      simp only [hnot, ↓reduceIte]
    rw [htrue0, mul_zero, add_zero, ih (Nat.le_of_lt hkn)]
    have hiff : (∀ j : Fin n, k ≤ j.val → Function.update y ⟨k, hkn⟩ false j = false) ↔
        ∀ j : Fin n, k + 1 ≤ j.val → y j = false := by
      constructor
      · intro h j hj
        have hne : j ≠ ⟨k, hkn⟩ := by
          intro hjeq
          have hv : j.val = k := congrArg Fin.val hjeq
          omega
        have h1 := h j (by omega)
        simpa [Function.update, hne] using h1
      · intro h j hj
        by_cases hjeq : j = ⟨k, hkn⟩
        · subst hjeq; simp
        · have hj1 : k + 1 ≤ j.val := by
            have : j.val ≠ k := fun hv ↦ hjeq (Fin.ext hv)
            omega
          simpa [Function.update, hjeq] using h j hj1
    by_cases h2 : ∀ j : Fin n, k + 1 ≤ j.val → y j = false
    · have h1 : ∀ j : Fin n, k ≤ j.val → Function.update y ⟨k, hkn⟩ false j = false := hiff.mpr h2
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1)),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h2)), Fin.prod_univ_castSucc, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hne : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkn)⟩ : Fin n) ≠ ⟨k, hkn⟩ := by
        intro heq
        have hv : i.val = k := congrArg Fin.val heq
        omega
      simp [Function.update, hne]
    · have h1 : ¬ ∀ j : Fin n, k ≤ j.val → Function.update y ⟨k, hkn⟩ false j = false :=
        fun h ↦ h2 (hiff.mp h)
      rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h1 hp)),
        ite_eq_right_iff.mpr (fun hp ↦ False.elim (h2 hp)), mul_zero]

/-- Applying `ryLayer n (fun _ ↦ π/2)` to `|0…0⟩` produces the exact uniform superposition
`|+⋯+⟩` (Section 7, `main.tex:339`). -/
theorem eval_ryLayer_pi_div_two_ket_false (n : ℕ) :
    Circuit.eval (ryLayer n fun _ ↦ Real.pi / 2) (ket (fun _ ↦ false)) =
      uniformSuperposition n := by
  ext y
  have hpre := ryPrefix_eval_ket_false (fun _ : Fin n ↦ Real.pi / 2) n le_rfl y
  have hcond : ∀ j : Fin n, n ≤ j.val → y j = false := fun j hj ↦ by omega
  simp only [ryLayer]
  have hlist : (List.ofFn fun q : Fin n ↦ placeRotY n q (Real.pi / 2)) =
      List.ofFn fun i : Fin n ↦
        placeRotY n ⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩ (Real.pi / 2) := by
    rfl
  rw [hlist, hpre, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond)),
    uniformSuperposition_apply]
  have hentry : ∀ b : Bool, rotY (Real.pi / 2) b false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro b
    have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    have hinv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hpos]
      exact Real.sq_sqrt (by norm_num)
    cases b <;> simp [rotY_apply, h4, Real.cos_pi_div_four, Real.sin_pi_div_four, hinv]
  simp_rw [hentry, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Complex.ofReal_pow, inv_pow, real_sqrt_two_pow]

/-- Every placed CNOT gate preserves the uniform superposition `|+⋯+⟩`. -/
theorem eval_placeCnot_uniformSuperposition {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (placeCnot n c t hct).eval (uniformSuperposition n) = uniformSuperposition n := by
  let g_invol : (Fin 2 → Bool) → (Fin 2 → Bool) := fun x ↦ Function.update x 1 (x 1 ^^ x 0)
  have hg_invol : Function.Involutive g_invol := fun x ↦ by
    funext i; fin_cases i <;> simp [g_invol, Function.update]
  let σ : Equiv.Perm (Fin 2 → Bool) := hg_invol.toPerm g_invol
  let A : Fin 2 ↪ Fin n := (placeCnot n c t hct).wires
  have hplace : placeCnot n c t hct = PlacedGate.mk 2 (Gate.ofPerm σ) A := rfl
  let f : (Fin n → Bool) → (Fin n → Bool) := fun x ↦
    (splitEquiv A).symm (σ (x ∘ A), (splitEquiv A x).2)
  have hf_invol : Function.Involutive f := by
    intro x
    simp only [f]
    have hfst : ((splitEquiv A).symm (σ (x ∘ A), (splitEquiv A x).2)) ∘ A = σ (x ∘ A) := by
      have := splitEquiv_apply_fst A ((splitEquiv A).symm (σ (x ∘ A), (splitEquiv A x).2))
      simpa using this.symm
    have hsnd : (splitEquiv A ((splitEquiv A).symm (σ (x ∘ A), (splitEquiv A x).2))).2 =
        (splitEquiv A x).2 := by
      simp
    rw [hfst, hsnd]
    have hσ2 : σ (σ (x ∘ A)) = x ∘ A := hg_invol (x ∘ A)
    rw [hσ2]
    exact (splitEquiv A).symm_apply_apply x
  have hket : ∀ x : Fin n → Bool, (placeCnot n c t hct).eval (ket x) = ket (f x) := fun x ↦ by
    rw [hplace]
    exact PlacedGate.eval_ofPerm_ket σ A x
  ext y
  rw [PlacedGate.eval_apply_of_involutive _ hf_invol hket, uniformSuperposition_apply,
    uniformSuperposition_apply]

/-- Every entangling layer of CNOT gates preserves `|+⋯+⟩`. -/
theorem eval_entanglingLayer_uniformSuperposition (n : ℕ)
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    Circuit.eval (entanglingLayer n pairs) (uniformSuperposition n) = uniformSuperposition n := by
  induction pairs with
  | nil => simp [entanglingLayer, Circuit.eval_nil]
  | cons p rest ih =>
    simp only [entanglingLayer, List.map_cons, Circuit.eval_cons]
    rw [eval_placeCnot_uniformSuperposition p.1.1 p.1.2 p.2]
    exact ih

/-- A zero-angle `R_y` layer acts as the identity on every `n`-qubit state (`main.tex:339`). -/
theorem eval_ryLayer_zero (n : ℕ) (ψ : Qubits n) :
    Circuit.eval (ryLayer n 0) ψ = ψ := by
  have hgate : ∀ q : Fin n, (placeRotY n q 0).eval ψ = ψ := fun q ↦ by
    ext y
    rw [placeRotY_eval_apply]
    cases hy : y q
    · simp only [rotY_zero, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul,
        add_zero]
      rw [← hy, Function.update_eq_self]
    · simp only [rotY_zero, Matrix.one_apply, ↓reduceIte, Bool.true_eq_false, one_mul, zero_mul,
        zero_add]
      rw [← hy, Function.update_eq_self]
  have hgen : ∀ l : List (Fin n),
      Circuit.eval (l.map fun q ↦ placeRotY n q 0) ψ = ψ := by
    intro l
    induction l with
    | nil => simp [Circuit.eval_nil]
    | cons q rest ih =>
      simp only [List.map_cons, Circuit.eval_cons]
      rw [hgate q, ih]
  have hof : ryLayer n 0 = (List.finRange n).map fun q ↦ placeRotY n q 0 := by
    rw [ryLayer, List.ofFn_eq_map]; rfl
  rw [hof]
  exact hgen (List.finRange n)

/-- **Uniform-superposition initialization of the `R_y`+CNOT ansatz** (Section 7, `main.tex:339`):
setting the base-layer `R_y` parameters to `π/2` and all subsequent layer parameters to `0`
prepares the exact uniform superposition `|+⋯+⟩` for any qubit count `n`, depth `d`, and CNOT
entangling topology `pairs`. -/
theorem ansatzState_uniform_init (n : ℕ)
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) (d : ℕ) :
    ansatzState n pairs d (uniformInitAngles n d) = uniformSuperposition n := by
  induction d with
  | zero =>
    change Circuit.eval (ryLayer n fun _ ↦ Real.pi / 2) (ket (fun _ ↦ false)) =
      uniformSuperposition n
    exact eval_ryLayer_pi_div_two_ket_false n
  | succ d ih =>
    simp only [ansatzState, Circuit.run, variationalAnsatz, Circuit.eval_append]
    have hprev : (fun l : Fin (d + 1) ↦ uniformInitAngles n (d + 1) l.castSucc) =
        uniformInitAngles n d := by
      funext l q
      simp only [uniformInitAngles]
      have hiff : l.castSucc = 0 ↔ l = 0 := by
        constructor <;> intro h <;> ext <;> simpa using congrArg Fin.val h
      simp [hiff]
    have hlast : uniformInitAngles n (d + 1) (Fin.last (d + 1)) = 0 := by
      funext q
      have hne : Fin.last (d + 1) ≠ (0 : Fin (d + 2)) := by
        intro h
        have := congrArg Fin.val h
        simp at this
      simp [uniformInitAngles, hne]
    rw [hprev, hlast]
    change Circuit.eval (ryLayer n 0)
      (Circuit.eval (entanglingLayer n pairs) (ansatzState n pairs d (uniformInitAngles n d))) = _
    rw [ih, eval_entanglingLayer_uniformSuperposition, eval_ryLayer_zero]

/-- Smoothness and explicit `π`-shift partial derivative of an `R_y` layer with respect to a
single qubit angle `θ q`. -/
theorem hasDerivAt_ryLayer_eval {n : ℕ} (θ : Fin n → ℝ) (q : Fin n) (ψ : Qubits n) :
    ∃ dψ : Qubits n,
      HasDerivAt (fun t : ℝ ↦ Circuit.eval (ryLayer n (Function.update θ q t)) ψ) dψ (θ q) := by
  have hgen : ∀ (l : List (Fin n)) (hl : l.Nodup) (φ : Qubits n),
      ∃ dφ : Qubits n,
        HasDerivAt (fun t : ℝ ↦
          Circuit.eval (l.map fun r ↦ placeRotY n r (Function.update θ q t r)) φ) dφ (θ q) := by
    intro l
    induction l with
    | nil =>
      intro _ φ
      exact ⟨0, by simpa [Circuit.eval_nil] using hasDerivAt_const (θ q) φ⟩
    | cons r rest ih =>
      intro hnd φ
      rcases List.nodup_cons.mp hnd with ⟨hr_not, hrest_nd⟩
      by_cases hrq : r = q
      · subst hrq
        have hconst_rest : ∀ t : ℝ,
            (rest.map fun s ↦ placeRotY n s (Function.update θ r t s)) =
            (rest.map fun s ↦ placeRotY n s (θ s)) := fun t ↦ by
          refine List.map_congr_left fun s hs ↦ ?_
          have hsr : s ≠ r := fun heq ↦ hr_not (heq ▸ hs)
          simp [Function.update, hsr]
        let Crest : Circuit n := rest.map fun s ↦ placeRotY n s (θ s)
        let Urest : Qubits n →L[ℝ] Qubits n :=
          (Circuit.eval Crest).toContinuousLinearMap.restrictScalars ℝ
        have hstep : HasDerivAt (fun t : ℝ ↦ (placeRotY n r t).eval φ)
            ((1 / 2 : ℂ) • (placeRotY n r (θ r + Real.pi)).eval φ) (θ r) :=
          hasDerivAt_placeRotY_eval r (θ r) φ
        refine ⟨Urest ((1 / 2 : ℂ) • (placeRotY n r (θ r + Real.pi)).eval φ), ?_⟩
        have hcomp := Urest.hasFDerivAt.comp_hasDerivAt (θ r) hstep
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [List.map_cons, Circuit.eval_cons, Function.update_self, hconst_rest t]
        rfl
      · have hconst_head : ∀ t : ℝ, Function.update θ q t r = θ r := fun t ↦ by
          simp [Function.update, hrq]
        rcases ih hrest_nd ((placeRotY n r (θ r)).eval φ) with ⟨dφ, hdφ⟩
        refine ⟨dφ, ?_⟩
        refine hdφ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [List.map_cons, Circuit.eval_cons, hconst_head t]
  have hof : ∀ t : ℝ, ryLayer n (Function.update θ q t) =
      (List.finRange n).map fun r ↦ placeRotY n r (Function.update θ q t r) := fun t ↦ by
    rw [ryLayer, List.ofFn_eq_map]
  rcases hgen (List.finRange n) (List.nodup_finRange n) ψ with ⟨dψ, hdψ⟩
  exact ⟨dψ, by simpa only [hof] using hdψ⟩

/-- Existence of every coordinate partial derivative of `ansatzState n pairs d` (viewed on the
flat parameter space `Fin (d + 1) × Fin n → ℝ`). -/
theorem exists_hasDerivAt_ansatzState (n : ℕ)
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) (d : ℕ)
    (θ : Fin (d + 1) × Fin n → ℝ) (p : Fin (d + 1) × Fin n) :
    ∃ dψ : Qubits n,
      HasDerivAt
        (fun t : ℝ ↦ ansatzState n pairs d (Function.curry (Function.update θ p t)))
        dψ (θ p) := by
  induction d with
  | zero =>
    rcases p with ⟨l, q⟩
    have hl : l = 0 := Fin.eq_zero l
    subst hl
    have hfun : ∀ t : ℝ,
        ansatzState n pairs 0 (Function.curry (Function.update θ (0, q) t)) =
        Circuit.eval (ryLayer n (Function.update (fun r ↦ θ (0, r)) q t))
          (ket (fun _ ↦ false)) := fun t ↦ by
      simp only [ansatzState, Circuit.run, variationalAnsatz]
      have harg : Function.curry (Function.update θ (0, q) t) 0 =
          Function.update (fun r ↦ θ (0, r)) q t := by
        funext r
        by_cases hrq : r = q
        · subst hrq; simp [Function.curry]
        · simp [Function.curry, Function.update, hrq]
      rw [harg]
    rcases hasDerivAt_ryLayer_eval (fun r ↦ θ (0, r)) q (ket (fun _ ↦ false)) with ⟨dψ, hdψ⟩
    exact ⟨dψ, hdψ.congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)⟩
  | succ d ih =>
    rcases p with ⟨l, q⟩
    refine Fin.lastCases ?_ (fun l' ↦ ?_) l
    · -- Parameter in the final `R_y` layer `Fin.last (d + 1)`
      let ψprev : Qubits n :=
        Circuit.eval (entanglingLayer n pairs)
          (ansatzState n pairs d (fun k r ↦ θ (k.castSucc, r)))
      have hfun : ∀ t : ℝ,
          ansatzState n pairs (d + 1) (Function.curry (Function.update θ (Fin.last (d + 1), q) t)) =
          Circuit.eval (ryLayer n (Function.update (fun r ↦ θ (Fin.last (d + 1), r)) q t))
            ψprev := fun t ↦ by
        simp only [ansatzState, Circuit.run, variationalAnsatz, Circuit.eval_append]
        have hprev_eq : (fun k : Fin (d + 1) ↦
            Function.curry (Function.update θ (Fin.last (d + 1), q) t) k.castSucc) =
            fun k r ↦ θ (k.castSucc, r) := by
          funext k r
          have hne : (k.castSucc, r) ≠ (Fin.last (d + 1), q) := by
            intro h
            exact Fin.castSucc_ne_last k (congrArg Prod.fst h)
          simp [Function.curry, Function.update, hne]
        have hlast_eq : Function.curry (Function.update θ (Fin.last (d + 1), q) t)
            (Fin.last (d + 1)) = Function.update (fun r ↦ θ (Fin.last (d + 1), r)) q t := by
          funext r
          by_cases hrq : r = q
          · subst hrq; simp [Function.curry]
          · simp [Function.curry, Function.update, hrq]
        rw [hprev_eq, hlast_eq]
        rfl
      rcases hasDerivAt_ryLayer_eval (fun r ↦ θ (Fin.last (d + 1), r)) q ψprev with ⟨dψ, hdψ⟩
      exact ⟨dψ, hdψ.congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)⟩
    · -- Parameter in an earlier layer `l'.castSucc`
      let θprev : Fin (d + 1) × Fin n → ℝ := fun x ↦ θ (x.1.castSucc, x.2)
      rcases ih θprev (l', q) with ⟨dψ, hdψ⟩
      let Upost : Qubits n →L[ℝ] Qubits n :=
        (Circuit.eval (entanglingLayer n pairs ++
          ryLayer n (fun r ↦ θ (Fin.last (d + 1), r)))).toContinuousLinearMap.restrictScalars ℝ
      refine ⟨Upost dψ, ?_⟩
      have hcomp := Upost.hasFDerivAt.comp_hasDerivAt (θ (l'.castSucc, q)) hdψ
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [ansatzState, Circuit.run, variationalAnsatz, Circuit.eval_append]
      have hprev_eq : (fun k : Fin (d + 1) ↦
          Function.curry (Function.update θ (l'.castSucc, q) t) k.castSucc) =
          Function.curry (Function.update θprev (l', q) t) := by
        funext k r
        by_cases hkr : (k, r) = (l', q)
        · rcases Prod.mk.inj hkr with ⟨rfl, rfl⟩
          simp [Function.curry]
        · have hne : (k.castSucc, r) ≠ (l'.castSucc, q) := by
            intro h
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact hkr (Prod.ext (Fin.castSucc_inj.mp h1) h2)
          simp [Function.curry, Function.update, hkr, hne, θprev]
      have hlast_eq : Function.curry (Function.update θ (l'.castSucc, q) t)
          (Fin.last (d + 1)) = fun r ↦ θ (Fin.last (d + 1), r) := by
        funext r
        have hne : (Fin.last (d + 1), r) ≠ (l'.castSucc, q) := by
          intro h
          exact (Fin.castSucc_ne_last l').symm (congrArg Prod.fst h)
        simp [Function.curry, Function.update, hne]
      rw [hprev_eq, hlast_eq]
      change Circuit.eval (ryLayer n fun r ↦ θ (Fin.last (d + 1), r))
          (Circuit.eval (entanglingLayer n pairs)
            (ansatzState n pairs d (Function.curry (Function.update θprev (l', q) t)))) =
        Circuit.eval (entanglingLayer n pairs ++ ryLayer n fun r ↦ θ (Fin.last (d + 1), r))
          (ansatzState n pairs d (Function.curry (Function.update θprev (l', q) t)))
      rw [Circuit.eval_append]

/-- **End-to-end Section 5 QFI–gradient theorem on the `R_y`+CNOT ansatz**:
at every parameter point `θ`, the concrete `d`-layer `R_y`+CNOT circuit state satisfies
`F_{ij} = 4 M_{ij}` and McLachlan's QITE equation is equivalent to `∑_j F_{ij} v_j = -2 ∂_i ⟨H⟩`. -/
theorem ansatzState_mclachlan_iff_qfi_gradient (n : ℕ)
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) (d : ℕ)
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    (θ : Fin (d + 1) × Fin n → ℝ) (v : Fin (d + 1) × Fin n → ℝ) :
    let ψ : (Fin (d + 1) × Fin n → ℝ) → Qubits n :=
      fun φ ↦ ansatzState n pairs d (Function.curry φ)
    let dψ : Fin (d + 1) × Fin n → Qubits n :=
      fun p ↦ deriv (fun t : ℝ ↦ ψ (Function.update θ p t)) (θ p)
    qfiMatrix (ψ θ) dψ = (4 : ℝ) • mclachlanMatrix dψ ∧
    (mclachlanMatrix dψ *ᵥ v = mclachlanRHS H (ψ θ) dψ ↔
      qfiMatrix (ψ θ) dψ *ᵥ v =
        fun p ↦ -2 * deriv (fun t : ℝ ↦ expectation H (ψ (Function.update θ p t))) (θ p)) := by
  intro ψ dψ
  have hd : ∀ p, HasDerivAt (fun t : ℝ ↦ ψ (Function.update θ p t)) (dψ p) (θ p) := fun p ↦ by
    rcases exists_hasDerivAt_ansatzState n pairs d θ p with ⟨w, hw⟩
    have h1 : dψ p = w := hw.deriv
    rwa [h1]
  have hnorm : ∀ φ, ‖ψ φ‖ = 1 := fun φ ↦ norm_ansatzState n pairs d (Function.curry φ)
  have hreal : ∀ φ, IsRealAmplitude (ψ φ) := fun φ ↦
    isRealAmplitude_ansatzState n pairs d (Function.curry φ)
  have hvanish : ∀ p, ⟪dψ p, ψ θ⟫_ℂ = 0 := fun p ↦ by
    have h := inner_eq_zero_of_norm_const_of_isRealAmplitude
      (fun t ↦ hnorm (Function.update θ p t))
      (fun t ↦ hreal (Function.update θ p t)) (hd p)
    simpa [Function.update_eq_self] using h.1
  exact ⟨qfiMatrix_eq_four_smul_mclachlanMatrix (ψ θ) dψ hvanish,
    mclachlan_iff_qfi_gradient hH hnorm hreal hd v⟩

end RyCnotAnsatz

end Papers.arxiv_2107_10196
