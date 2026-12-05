module
/-
Source paper attribution (adapted work):
Bo Yu, Ning Dong, and Qiong Tang, "Existence of The Solution to The Quadratic Bilinear Equation
Arising from A Class of Quadratic Dynamical Systems", arXiv:2107.03847 (v1, 2021),
https://arxiv.org/abs/2107.03847.
Copyright (c) 2021 Bo Yu, Ning Dong, and Qiong Tang. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties and Limitation of Liability).
Modifications: This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2107_03847.HadamardOrder
public import Papers.arxiv_2107_03847.Preliminaries

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Section 2: Recursive Volterra Kernels, Gramian Integrals, and Lyapunov Equations

This module formalizes the recursive Volterra kernels and Gramian integral equations in Section 2
of Bo Yu, Ning Dong, and Qiong Tang, *"Existence of The Solution to The Quadratic Bilinear Equation
Arising from A Class of Quadratic Dynamical Systems"* (`arXiv:2107.03847v1`), strictly inside
`Papers.arxiv_2107_03847`:

1. **Columnwise Khatri-Rao / Hadamard product**: `colHadamard` and the outer-product identity
   `colHadamard_mul_transpose : colHadamard U V * (colHadamard U V)ᵀ = (U * Uᵀ) ⊙ (V * Vᵀ)`.
2. **Recursive Volterra kernels and Gramian terms**: column-index family `VolterraCol`, recursive
   kernels `volterraKernel` (`L_k`), and multiple-integral Gramian terms `volterraGramianTerm`
   (`X_k`), together with their continuous Lyapunov equations `\eqref{eqx1}`, `\eqref{eqx2}`,
   and `\eqref{eqxk}` and positive semidefiniteness `0 ≤ X_k`.

## Main declarations

- `Papers.arxiv_2107_03847.colHadamard`, `Papers.arxiv_2107_03847.colHadamard_mul_transpose`.
- `Papers.arxiv_2107_03847.VolterraCol`, `Papers.arxiv_2107_03847.volterraKernel`,
  `Papers.arxiv_2107_03847.volterraGramianTerm`,
  `Papers.arxiv_2107_03847.continuousLyapunovMap_volterraGramianTerm_one`,
  `Papers.arxiv_2107_03847.continuousLyapunovMap_volterraGramianTerm_two`,
  `Papers.arxiv_2107_03847.continuousLyapunovMap_volterraGramianTerm_succ_three`,
  `Papers.arxiv_2107_03847.posSemidef_volterraGramianTerm`,
  `Papers.arxiv_2107_03847.nonneg_volterraGramianTerm`.

## Source correspondence

- Section 2, recursive kernels (lines 247–258): `VolterraCol`, `volterraKernel`.
- Section 2, Theorem 2.2 (``, lines 261–308): `volterraGramianTerm`,
  `continuousLyapunovMap_volterraGramianTerm_one`, `continuousLyapunovMap_volterraGramianTerm_two`,
  `continuousLyapunovMap_volterraGramianTerm_succ_three`.

## Formalization notes

- In lines 297 and 301 (`\eqref{eqxk}`) of `arXiv:2107.03847v1`, the bilinear term in the equation
  for $X_i$ ($i \ge 3$) is printed as $M X_i M^\top$ rather than $M X_{i-1} M^\top$, even though
  line 296 integrates $L_{i-1} L_{i-1}^\top$ and line 305 sums $M X_{i-1} M^\top$ over $i \ge 3$
  to obtain $M (\sum_{i=1}^\infty X_i) M^\top$. `volterraGramianTerm_succ_three` and
  `continuousLyapunovMap_volterraGramianTerm_succ_three` formalize the exact identity with
  `M * volterraGramianTerm A G F M b (k + 2) * Mᵀ` ($M X_{i-1} M^\top$ for $i = k + 3$).
-/

public section

namespace Papers.arxiv_2107_03847

open Filter Matrix MeasureTheory Topology
open scoped Matrix MatrixOrder

/-! ### 1. Columnwise Khatri-Rao / Hadamard Product -/

section ColHadamard

/-- Columnwise Khatri-Rao / Hadamard product of `U : Matrix m p R` and `V : Matrix m q R`, whose
`(r, (a, b))` entry is `U r a * V r b`. -/
@[expose] def colHadamard {R m p q : Type*} [Mul R] (U : Matrix m p R) (V : Matrix m q R) :
    Matrix m (p × q) R :=
  Matrix.of fun r pq ↦ U r pq.1 * V r pq.2

@[simp, grind =]
theorem colHadamard_apply {R m p q : Type*} [Mul R] (U : Matrix m p R) (V : Matrix m q R)
    (r : m) (pq : p × q) :
    colHadamard U V r pq = U r pq.1 * V r pq.2 := rfl

/-- Outer-product factorization for `colHadamard`:
`colHadamard U V * (colHadamard U V)ᵀ = (U * Uᵀ) ⊙ (V * Vᵀ)`. -/
theorem colHadamard_mul_transpose {R m p q : Type*} [CommSemiring R] [Fintype p] [Fintype q]
    (U : Matrix m p R) (V : Matrix m q R) :
    colHadamard U V * (colHadamard U V)ᵀ = (U * Uᵀ) ⊙ (V * Vᵀ) := by
  ext r s
  simp only [Matrix.mul_apply, transpose_apply, colHadamard_apply, hadamard_apply,
    Fintype.sum_prod_type]
  calc ∑ a : p, ∑ b : q, U r a * V r b * (U s a * V s b)
      = ∑ a : p, ∑ b : q, (U r a * U s a) * (V r b * V s b) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          mul_mul_mul_comm (U r a) (V r b) (U s a) (V s b)
    _ = ∑ a : p, (U r a * U s a) * ∑ b : q, V r b * V s b :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ a : p, U r a * U s a) * ∑ b : q, V r b * V s b :=
        (Finset.sum_mul _ _ _).symm

private lemma mul_mul_transpose_mul_self {R m p q : Type*} [CommSemiring R] [Fintype p] [Fintype q]
    (E : Matrix m p R) (W : Matrix p q R) :
    (E * W) * (E * W)ᵀ = E * (W * Wᵀ) * Eᵀ := by
  rw [Matrix.transpose_mul E W, Matrix.mul_assoc, ← Matrix.mul_assoc W, ← Matrix.mul_assoc]

private lemma fromCols_mul_transpose {R m p q : Type*} [CommSemiring R] [Fintype p] [Fintype q]
    (U : Matrix m p R) (V : Matrix m q R) :
    Matrix.fromCols U V * (Matrix.fromCols U V)ᵀ = U * Uᵀ + V * Vᵀ := by
  ext r s
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma sigmaCols_mul_transpose {R m ι : Type*} {α : ι → Type*} [CommSemiring R]
    [Fintype ι] [∀ j, Fintype (α j)] (B : ∀ j, Matrix m (α j) R) :
    (Matrix.of fun r (p : Σ j, α j) ↦ B p.1 r p.2) *
      (Matrix.of fun r (p : Σ j, α j) ↦ B p.1 r p.2)ᵀ = ∑ j : ι, B j * (B j)ᵀ := by
  ext r s
  simp [Matrix.mul_apply, Matrix.sum_apply, transpose_apply, Fintype.sum_sigma]

end ColHadamard

/-! ### 2. Recursive Volterra Kernel Column Indices and Kernels -/

section VolterraKernels

/-- Column-index type for the `k`-th recursive Volterra kernel `L_k`. -/
inductive VolterraCol : ℕ → Type where
  | one : VolterraCol 1
  | two : VolterraCol 2
  | quad {k : ℕ} (j : Fin (k + 1)) :
      VolterraCol (j.1 + 1) → VolterraCol (k + 1 - j.1) → VolterraCol (k + 3)
  | lin {k : ℕ} : VolterraCol (k + 2) → VolterraCol (k + 3)

/-- Equivalence identifying the single column of `VolterraCol 2` with `VolterraCol 1`. -/
def volterraColTwoEquiv : VolterraCol 2 ≃ VolterraCol 1 where
  toFun | .two => .one
  invFun | .one => .two
  left_inv c := by cases c; rfl
  right_inv c := by cases c; rfl

/-- Equivalence decomposing `VolterraCol (k + 3)` into quadratic Hadamard columns and linear
columns. -/
def volterraColSuccThreeEquiv (k : ℕ) :
    VolterraCol (k + 3) ≃
      (Σ j : Fin (k + 1), VolterraCol (j.1 + 1) × VolterraCol (k + 1 - j.1)) ⊕
        VolterraCol (k + 2) where
  toFun
    | .quad j c₁ c₂ => Sum.inl ⟨j, c₁, c₂⟩
    | .lin c => Sum.inr c
  invFun
    | Sum.inl ⟨j, c₁, c₂⟩ => .quad j c₁ c₂
    | Sum.inr c => .lin c
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with ⟨j, c₁, c₂⟩ | c <;> rfl

instance instUniqueVolterraColOne : Unique (VolterraCol 1) where
  default := .one
  uniq c := by cases c; rfl

instance instFintypeVolterraCol : (k : ℕ) → Fintype (VolterraCol k)
  | 0 => ⟨∅, fun c ↦ by cases c⟩
  | 1 => ⟨{.one}, fun c ↦ by cases c; exact Finset.mem_singleton_self _⟩
  | 2 => ⟨{.two}, fun c ↦ by cases c; exact Finset.mem_singleton_self _⟩
  | k + 3 =>
    let _ (j : Fin (k + 1)) := instFintypeVolterraCol (j.1 + 1)
    let _ (j : Fin (k + 1)) := instFintypeVolterraCol (k + 1 - j.1)
    let _ := instFintypeVolterraCol (k + 2)
    Fintype.ofEquiv _ (volterraColSuccThreeEquiv k).symm
termination_by k => k
decreasing_by all_goals omega

instance instDecidableEqVolterraCol : (k : ℕ) → DecidableEq (VolterraCol k)
  | 0 => fun a _ ↦ by cases a
  | 1 => fun a b ↦ by cases a; cases b; exact isTrue rfl
  | 2 => fun a b ↦ by cases a; cases b; exact isTrue rfl
  | k + 3 =>
    let _ (j : Fin (k + 1)) := instDecidableEqVolterraCol (j.1 + 1)
    let _ (j : Fin (k + 1)) := instDecidableEqVolterraCol (k + 1 - j.1)
    let _ := instDecidableEqVolterraCol (k + 2)
    Equiv.decidableEq (volterraColSuccThreeEquiv k)
termination_by k => k
decreasing_by all_goals omega

/-- Recursive `k`-th Volterra kernel `L_k(t₁, ..., tₖ)` of the single-input QBSH system. -/
noncomputable def volterraKernel {n : Type*} [Fintype n] [DecidableEq n]
    (A G F M : Matrix n n ℝ) (b : n → ℝ) :
    (k : ℕ) → (Fin k → ℝ) → Matrix n (VolterraCol k) ℝ
  | 0, _ => 0
  | 1, t => NormedSpace.exp (t 0 • A) * replicateCol (VolterraCol 1) b
  | 2, t =>
    (NormedSpace.exp (t 1 • A) * (M * volterraKernel A G F M b 1 (fun _ ↦ t 0))).submatrix
      id volterraColTwoEquiv
  | k + 3, t =>
    NormedSpace.exp (t (Fin.last (k + 2)) • A) *
      (Matrix.fromCols
        (Matrix.of fun (r : n)
            (p : Σ j : Fin (k + 1), VolterraCol (j.1 + 1) × VolterraCol (k + 1 - j.1)) ↦
          colHadamard
            (G * volterraKernel A G F M b (p.1.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))
            (F * volterraKernel A G F M b (k + 1 - p.1.1)
              (fun i ↦ t ⟨p.1.1 + 1 + i.1, by omega⟩)) r p.2)
        (M * volterraKernel A G F M b (k + 2) (Fin.init t))).submatrix
        id (volterraColSuccThreeEquiv k)
termination_by k _ => k
decreasing_by all_goals omega

@[simp]
theorem volterraKernel_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A G F M : Matrix n n ℝ) (b : n → ℝ) (t : Fin 0 → ℝ) :
    volterraKernel A G F M b 0 t = 0 := by
  rw [volterraKernel.eq_def]

@[simp]
theorem volterraKernel_one {n : Type*} [Fintype n] [DecidableEq n]
    (A G F M : Matrix n n ℝ) (b : n → ℝ) (t : Fin 1 → ℝ) :
    volterraKernel A G F M b 1 t =
      NormedSpace.exp (t 0 • A) * replicateCol (VolterraCol 1) b := by
  rw [volterraKernel.eq_def]

@[simp]
theorem volterraKernel_two {n : Type*} [Fintype n] [DecidableEq n]
    (A G F M : Matrix n n ℝ) (b : n → ℝ) (t : Fin 2 → ℝ) :
    volterraKernel A G F M b 2 t =
      (NormedSpace.exp (t 1 • A) * (M * volterraKernel A G F M b 1 (fun _ ↦ t 0))).submatrix
        id volterraColTwoEquiv := by
  rw [volterraKernel.eq_def]

@[simp]
theorem volterraKernel_succ_three {n : Type*} [Fintype n] [DecidableEq n]
    (A G F M : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) (t : Fin (k + 3) → ℝ) :
    volterraKernel A G F M b (k + 3) t =
      NormedSpace.exp (t (Fin.last (k + 2)) • A) *
        (Matrix.fromCols
          (Matrix.of fun (r : n)
              (p : Σ j : Fin (k + 1), VolterraCol (j.1 + 1) × VolterraCol (k + 1 - j.1)) ↦
            colHadamard
              (G * volterraKernel A G F M b (p.1.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))
              (F * volterraKernel A G F M b (k + 1 - p.1.1)
                (fun i ↦ t ⟨p.1.1 + 1 + i.1, by omega⟩))
              r p.2)
          (M * volterraKernel A G F M b (k + 2) (Fin.init t))).submatrix
          id (volterraColSuccThreeEquiv k) := by
  rw [volterraKernel.eq_def]

private lemma submatrix_id_equiv_mul_transpose {R m p q : Type*} [Semiring R]
    [Fintype p] [Fintype q] (W : Matrix m q R) (e : p ≃ q) :
    W.submatrix id e * (W.submatrix id e)ᵀ = W * Wᵀ := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, transpose_apply]
  exact e.sum_comp fun x ↦ W r x * W s x

private lemma volterraKernel_mul_transpose_two {n : Type*} [Fintype n] [DecidableEq n]
    (A G F M : Matrix n n ℝ) (b : n → ℝ) (t : Fin 2 → ℝ) :
    volterraKernel A G F M b 2 t * (volterraKernel A G F M b 2 t)ᵀ =
      NormedSpace.exp (t 1 • A) *
        (M * (volterraKernel A G F M b 1 (fun _ ↦ t 0) *
          (volterraKernel A G F M b 1 (fun _ ↦ t 0))ᵀ) * Mᵀ) *
        NormedSpace.exp (t 1 • Aᵀ) := by
  rw [volterraKernel_two, submatrix_id_equiv_mul_transpose, mul_mul_transpose_mul_self,
    mul_mul_transpose_mul_self M, ← Matrix.transpose_smul, ← Matrix.exp_transpose]

private lemma volterraKernel_mul_transpose_succ_three {n : Type*} [Fintype n] [DecidableEq n]
    (A G F M : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) (t : Fin (k + 3) → ℝ) :
    volterraKernel A G F M b (k + 3) t * (volterraKernel A G F M b (k + 3) t)ᵀ =
      NormedSpace.exp (t (Fin.last (k + 2)) • A) *
        ((∑ j : Fin (k + 1),
            (G * (volterraKernel A G F M b (j.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩) *
              (volterraKernel A G F M b (j.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))ᵀ) * Gᵀ) ⊙
            (F * (volterraKernel A G F M b (k + 1 - j.1) (fun i ↦ t ⟨j.1 + 1 + i.1, by omega⟩) *
              (volterraKernel A G F M b (k + 1 - j.1)
                (fun i ↦ t ⟨j.1 + 1 + i.1, by omega⟩))ᵀ) * Fᵀ)) +
          M * (volterraKernel A G F M b (k + 2) (Fin.init t) *
            (volterraKernel A G F M b (k + 2) (Fin.init t))ᵀ) * Mᵀ) *
        NormedSpace.exp (t (Fin.last (k + 2)) • Aᵀ) := by
  rw [volterraKernel_succ_three, mul_mul_transpose_mul_self, submatrix_id_equiv_mul_transpose,
    fromCols_mul_transpose,
    sigmaCols_mul_transpose (B := fun j : Fin (k + 1) ↦
      colHadamard
        (G * volterraKernel A G F M b (j.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))
        (F * volterraKernel A G F M b (k + 1 - j.1)
          (fun i ↦ t ⟨j.1 + 1 + i.1, by omega⟩))),
    ← Matrix.transpose_smul, ← Matrix.exp_transpose]
  congr 3
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [colHadamard_mul_transpose, mul_mul_transpose_mul_self, mul_mul_transpose_mul_self]
  · exact mul_mul_transpose_mul_self M _

end VolterraKernels

/-! ### 3. Volterra Gramian Integrals and Recursive Lyapunov Identities -/

section VolterraGramianIntegrals

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `k`-th Volterra Gramian integral `X_k = ∫_{[0, ∞)^k} L_k(t) L_k(t)ᵀ dt`. -/
noncomputable def volterraGramianTerm (A G F M : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) :
    Matrix n n ℝ :=
  ∫ t : Fin k → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)),
    volterraKernel A G F M b k t * (volterraKernel A G F M b k t)ᵀ ∂Measure.pi (fun _ ↦ volume)

private lemma volterraGramianTerm_def (A G F M : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) :
    volterraGramianTerm A G F M b k =
      ∫ t : Fin k → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)),
        volterraKernel A G F M b k t * (volterraKernel A G F M b k t)ᵀ
          ∂Measure.pi (fun _ ↦ volume) := rfl

private noncomputable def twoSidedMulCLM (L R : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  { toFun := fun X ↦ L * X * R
    map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    cont := (continuous_const.mul continuous_id).mul continuous_const }

private noncomputable def entryProjCLM (r s : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  { toFun := fun M' ↦ M' r s
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply s).comp (continuous_apply r) }

private lemma continuous_exp_smul_matrix (A : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_const_matrix_mul {α m p q : Type*} [TopologicalSpace α]
    [Fintype p] (C : Matrix m p ℝ) {f : α → Matrix p q ℝ}
    (hf : Continuous f) : Continuous fun x ↦ C * f x := by
  refine continuous_matrix fun r c ↦ ?_
  simp only [Matrix.mul_apply]
  have hentry (j : p) : Continuous fun x ↦ C r j * f x j c :=
    continuous_const.mul ((continuous_apply c).comp ((continuous_apply j).comp hf))
  fun_prop

private lemma continuous_matrix_mul_const {α m p q : Type*} [TopologicalSpace α]
    [Fintype p] {f : α → Matrix m p ℝ}
    (hf : Continuous f) (C : Matrix p q ℝ) : Continuous fun x ↦ f x * C := by
  refine continuous_matrix fun r c ↦ ?_
  simp only [Matrix.mul_apply]
  have hentry (j : p) : Continuous fun x ↦ f x r j * C j c :=
    ((continuous_apply j).comp ((continuous_apply r).comp hf)).mul continuous_const
  fun_prop

private lemma continuous_volterraKernel (A G F M : Matrix n n ℝ) (b : n → ℝ) :
    ∀ k : ℕ, Continuous (volterraKernel A G F M b k)
  | 0 => by
    have h0 : volterraKernel A G F M b 0 = fun _ ↦ 0 :=
      funext (volterraKernel_zero A G F M b)
    rw [h0]
    exact continuous_const
  | 1 => by
    have h1 : volterraKernel A G F M b 1 = fun t ↦
        NormedSpace.exp (t 0 • A) * replicateCol (VolterraCol 1) b :=
      funext (volterraKernel_one A G F M b)
    rw [h1]
    exact continuous_matrix_mul_const
      ((continuous_exp_smul_matrix A).comp (continuous_apply (0 : Fin 1))) _
  | 2 => by
    have h2 : volterraKernel A G F M b 2 = fun t ↦
        (NormedSpace.exp (t 1 • A) * (M * volterraKernel A G F M b 1 (fun _ ↦ t 0))).submatrix
          id volterraColTwoEquiv :=
      funext (volterraKernel_two A G F M b)
    rw [h2]
    have h1 : Continuous fun t : Fin 2 → ℝ ↦ volterraKernel A G F M b 1 (fun _ ↦ t 0) :=
      (continuous_volterraKernel A G F M b 1).comp
        (continuous_pi fun _ ↦ continuous_apply (0 : Fin 2))
    have hM := continuous_const_matrix_mul M h1
    refine continuous_matrix fun r c ↦ ?_
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    have hentry (j : n) : Continuous fun t : Fin 2 → ℝ ↦
        NormedSpace.exp (t 1 • A) r j *
          (M * volterraKernel A G F M b 1 (fun _ ↦ t 0)) j (volterraColTwoEquiv c) :=
      ((continuous_apply j).comp ((continuous_apply r).comp
        ((continuous_exp_smul_matrix A).comp (continuous_apply (1 : Fin 2))))).mul
        ((continuous_apply (volterraColTwoEquiv c)).comp ((continuous_apply j).comp hM))
    fun_prop
  | k + 3 => by
    have h3 : volterraKernel A G F M b (k + 3) = fun t ↦
        NormedSpace.exp (t (Fin.last (k + 2)) • A) *
          (Matrix.fromCols
            (Matrix.of fun (r : n)
                (p : Σ j : Fin (k + 1), VolterraCol (j.1 + 1) × VolterraCol (k + 1 - j.1)) ↦
              colHadamard
                (G * volterraKernel A G F M b (p.1.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))
                (F * volterraKernel A G F M b (k + 1 - p.1.1)
                  (fun i ↦ t ⟨p.1.1 + 1 + i.1, by omega⟩)) r p.2)
            (M * volterraKernel A G F M b (k + 2) (Fin.init t))).submatrix
            id (volterraColSuccThreeEquiv k) :=
      funext (volterraKernel_succ_three A G F M b k)
    rw [h3]
    have hQuad : Continuous fun (t : Fin (k + 3) → ℝ) ↦
        (Matrix.of fun (r : n)
            (p : Σ j : Fin (k + 1), VolterraCol (j.1 + 1) × VolterraCol (k + 1 - j.1)) ↦
          colHadamard
            (G * volterraKernel A G F M b (p.1.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))
            (F * volterraKernel A G F M b (k + 1 - p.1.1)
              (fun i ↦ t ⟨p.1.1 + 1 + i.1, by omega⟩)) r p.2 :
          Matrix n (Σ j : Fin (k + 1), VolterraCol (j.1 + 1) × VolterraCol (k + 1 - j.1)) ℝ) := by
      refine continuous_matrix fun r p ↦ ?_
      have hL := continuous_const_matrix_mul G
        ((continuous_volterraKernel A G F M b (p.1.1 + 1)).comp
          (continuous_pi (f := fun (t : Fin (k + 3) → ℝ) (i : Fin (p.1.1 + 1)) ↦
            t ⟨i.1, by omega⟩) fun i ↦ continuous_apply (⟨i.1, by omega⟩ : Fin (k + 3))))
      have hR := continuous_const_matrix_mul F
        ((continuous_volterraKernel A G F M b (k + 1 - p.1.1)).comp
          (continuous_pi (f := fun (t : Fin (k + 3) → ℝ) (i : Fin (k + 1 - p.1.1)) ↦
            t ⟨p.1.1 + 1 + i.1, by omega⟩) fun i ↦
            continuous_apply (⟨p.1.1 + 1 + i.1, by omega⟩ : Fin (k + 3))))
      simp only [Matrix.of_apply, colHadamard_apply]
      exact ((continuous_apply p.2.1).comp ((continuous_apply r).comp hL)).mul
        ((continuous_apply p.2.2).comp ((continuous_apply r).comp hR))
    have hLin := continuous_const_matrix_mul M
      ((continuous_volterraKernel A G F M b (k + 2)).comp
        (continuous_pi (f := fun (t : Fin (k + 3) → ℝ) (i : Fin (k + 2)) ↦
          t ⟨i.1, by omega⟩) fun i ↦ continuous_apply (⟨i.1, by omega⟩ : Fin (k + 3))))
    have hSub : Continuous fun (t : Fin (k + 3) → ℝ) ↦
        (Matrix.fromCols
          (Matrix.of fun (r : n)
              (p : Σ j : Fin (k + 1), VolterraCol (j.1 + 1) × VolterraCol (k + 1 - j.1)) ↦
            colHadamard
              (G * volterraKernel A G F M b (p.1.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))
              (F * volterraKernel A G F M b (k + 1 - p.1.1)
                (fun i ↦ t ⟨p.1.1 + 1 + i.1, by omega⟩)) r p.2)
          (M * volterraKernel A G F M b (k + 2) (Fin.init t))).submatrix
          id (volterraColSuccThreeEquiv k) := by
      refine continuous_matrix fun r c ↦ ?_
      simp only [Matrix.submatrix_apply, id_eq]
      cases h : volterraColSuccThreeEquiv k c with
      | inl a => exact (continuous_apply a).comp ((continuous_apply r).comp hQuad)
      | inr b' => exact (continuous_apply b').comp ((continuous_apply r).comp hLin)
    refine continuous_matrix fun r c ↦ ?_
    simp only [Matrix.mul_apply]
    have hentry (j : n) : Continuous fun t : Fin (k + 3) → ℝ ↦
        NormedSpace.exp (t (Fin.last (k + 2)) • A) r j *
          ((Matrix.fromCols
            (Matrix.of fun (r' : n)
                (p : Σ j' : Fin (k + 1), VolterraCol (j'.1 + 1) × VolterraCol (k + 1 - j'.1)) ↦
              colHadamard
                (G * volterraKernel A G F M b (p.1.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))
                (F * volterraKernel A G F M b (k + 1 - p.1.1)
                  (fun i ↦ t ⟨p.1.1 + 1 + i.1, by omega⟩)) r' p.2)
            (M * volterraKernel A G F M b (k + 2) (Fin.init t))).submatrix
            id (volterraColSuccThreeEquiv k)) j c :=
      ((continuous_apply j).comp ((continuous_apply r).comp
        ((continuous_exp_smul_matrix A).comp (continuous_apply (Fin.last (k + 2)))))).mul
        ((continuous_apply c).comp ((continuous_apply j).comp hSub))
    fun_prop

private def entrySumNorm {m p : Type*} [Fintype m] [Fintype p] (W : Matrix m p ℝ) : ℝ :=
  ∑ r : m, ∑ c : p, |W r c|

private lemma entrySumNorm_nonneg {m p : Type*} [Fintype m] [Fintype p] (W : Matrix m p ℝ) :
    0 ≤ entrySumNorm W :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_apply_le_entrySumNorm {m p : Type*} [Fintype m] [Fintype p]
    (W : Matrix m p ℝ) (r : m) (c : p) :
    |W r c| ≤ entrySumNorm W := by
  have h1 : |W r c| ≤ ∑ c' : p, |W r c'| :=
    Finset.single_le_sum (f := fun c' : p ↦ |W r c'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
  have h2 : (∑ c' : p, |W r c'|) ≤ ∑ r' : m, ∑ c' : p, |W r' c'| :=
    Finset.single_le_sum (f := fun r' : m ↦ ∑ c' : p, |W r' c'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
  exact h1.trans h2

private lemma entrySumNorm_mul_le {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]
    (U : Matrix m p ℝ) (V : Matrix p q ℝ) :
    entrySumNorm (U * V) ≤ entrySumNorm U * entrySumNorm V := by
  simp only [entrySumNorm, Matrix.mul_apply, Finset.sum_mul_sum]
  calc ∑ r : m, ∑ c : q, |∑ j : p, U r j * V j c|
      ≤ ∑ r : m, ∑ c : q, ∑ j : p, |U r j| * |V j c| :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ by
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ U r j * V j c) Finset.univ
    _ = ∑ r : m, ∑ j : p, ∑ c : q, |U r j| * |V j c| :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ r : m, ∑ j : p, ∑ r' : p, ∑ c : q, |U r j| * |V r' c| :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.single_le_sum (f := fun r' : p ↦ ∑ c : q, |U r j| * |V r' c|)
            (fun r' _ ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_univ j)
    _ = ∑ r : m, ∑ r' : p, ∑ j : p, ∑ c : q, |U r j| * |V r' c| :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma entrySumNorm_transpose {m p : Type*} [Fintype m] [Fintype p] (W : Matrix m p ℝ) :
    entrySumNorm Wᵀ = entrySumNorm W := by
  simp only [entrySumNorm, transpose_apply]; exact Finset.sum_comm

private lemma entrySumNorm_fromCols {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]
    (U : Matrix m p ℝ) (V : Matrix m q ℝ) :
    entrySumNorm (Matrix.fromCols U V) = entrySumNorm U + entrySumNorm V := by
  simp only [entrySumNorm, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
    Finset.sum_add_distrib]

private lemma entrySumNorm_sigmaCols {m ι : Type*} {α : ι → Type*} [Fintype m]
    [Fintype ι] [∀ j, Fintype (α j)] (B : ∀ j, Matrix m (α j) ℝ) :
    entrySumNorm (Matrix.of fun r (p : Σ j, α j) ↦ B p.1 r p.2) =
      ∑ j : ι, entrySumNorm (B j) := by
  simp only [entrySumNorm, Matrix.of_apply, Fintype.sum_sigma]; exact Finset.sum_comm

private lemma entrySumNorm_submatrix_equiv {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]
    (W : Matrix m q ℝ) (e : p ≃ q) :
    entrySumNorm (W.submatrix id e) = entrySumNorm W := by
  simp only [entrySumNorm, Matrix.submatrix_apply, id_eq]
  exact Finset.sum_congr rfl fun r _ ↦ e.sum_comp fun c ↦ |W r c|

private lemma entrySumNorm_colHadamard {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]
    (U : Matrix m p ℝ) (V : Matrix m q ℝ) :
    entrySumNorm (colHadamard U V) ≤ entrySumNorm U * entrySumNorm V := by
  simp only [entrySumNorm, colHadamard_apply, Fintype.sum_prod_type, abs_mul, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  exact Finset.single_le_sum (f := fun r' : m ↦ ∑ a : p, ∑ b : q, |U r a| * |V r' b|)
    (fun r' _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.mem_univ r)

private def volterraBoundCoeff (K eG eF eM eB : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => K * eB
  | 2 => K * eM * volterraBoundCoeff K eG eF eM eB 1
  | k + 3 =>
    K * ((∑ j : Fin (k + 1),
        (eG * volterraBoundCoeff K eG eF eM eB (j.1 + 1)) *
          (eF * volterraBoundCoeff K eG eF eM eB (k + 1 - j.1))) +
      eM * volterraBoundCoeff K eG eF eM eB (k + 2))
termination_by k => k
decreasing_by all_goals omega

private lemma volterraBoundCoeff_nonneg {K eG eF eM eB : ℝ}
    (hK : 0 ≤ K) (heG : 0 ≤ eG) (heF : 0 ≤ eF) (heM : 0 ≤ eM) (heB : 0 ≤ eB) :
    ∀ k : ℕ, 0 ≤ volterraBoundCoeff K eG eF eM eB k
  | 0 => by simp [volterraBoundCoeff]
  | 1 => by simp [volterraBoundCoeff, mul_nonneg hK heB]
  | 2 => by
    simp only [volterraBoundCoeff]
    exact mul_nonneg (mul_nonneg hK heM) (mul_nonneg hK heB)
  | k + 3 => by
    simp only [volterraBoundCoeff]
    refine mul_nonneg hK (add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_)
      (mul_nonneg heM (volterraBoundCoeff_nonneg hK heG heF heM heB (k + 2))))
    exact mul_nonneg (mul_nonneg heG (volterraBoundCoeff_nonneg hK heG heF heM heB (j.1 + 1)))
      (mul_nonneg heF (volterraBoundCoeff_nonneg hK heG heF heM heB (k + 1 - j.1)))
termination_by k => k
decreasing_by all_goals omega

private lemma exists_entrySumNorm_exp_smul_le {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧
      ∀ s : ℝ, 0 ≤ s → entrySumNorm (NormedSpace.exp (s • A)) ≤ K * Real.exp (-α * s) := by
  obtain ⟨K₀, α, hK₀, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  refine ⟨(Fintype.card n : ℝ) ^ 2 * K₀, α, by positivity, hα, fun s hs ↦ ?_⟩
  have hentry : ∀ i j : n, |NormedSpace.exp (s • A) i j| ≤ K₀ * Real.exp (-α * s) := fun i j ↦ by
    simpa [Real.norm_eq_abs] using
      (Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (s • A)) i j).trans (hdecay s hs)
  calc entrySumNorm (NormedSpace.exp (s • A))
      ≤ ∑ _i : n, ∑ _j : n, K₀ * Real.exp (-α * s) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (Fintype.card n : ℝ) ^ 2 * K₀ * Real.exp (-α * s) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma prod_exp_split (α : ℝ) (k : ℕ) (j : Fin (k + 1)) (t : Fin (k + 3) → ℝ) :
    (∏ i : Fin (j.1 + 1), Real.exp (-α * t ⟨i.1, by omega⟩)) *
      (∏ i : Fin (k + 1 - j.1), Real.exp (-α * t ⟨j.1 + 1 + i.1, by omega⟩)) =
      ∏ i : Fin (k + 2), Real.exp (-α * t i.castSucc) := by
  let f : ℕ → ℝ := fun idx ↦ if h : idx < k + 3 then Real.exp (-α * t ⟨idx, h⟩) else 1
  have h1 : (∏ i : Fin (j.1 + 1), Real.exp (-α * t ⟨i.1, by omega⟩)) =
      ∏ idx ∈ Finset.range (j.1 + 1), f idx := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [f]; split_ifs with hlt <;> [rfl; omega]
  have h2 : (∏ i : Fin (k + 1 - j.1), Real.exp (-α * t ⟨j.1 + 1 + i.1, by omega⟩)) =
      ∏ idx ∈ Finset.Ico (j.1 + 1) (k + 2), f idx := by
    rw [Finset.prod_Ico_eq_prod_range f (j.1 + 1) (k + 2),
      show k + 2 - (j.1 + 1) = k + 1 - j.1 by omega,
      ← Fin.prod_univ_eq_prod_range (fun idx ↦ f (j.1 + 1 + idx)) (k + 1 - j.1)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [f]; split_ifs with hlt <;> [rfl; omega]
  have h3 : (∏ i : Fin (k + 2), Real.exp (-α * t i.castSucc)) =
      ∏ idx ∈ Finset.range (k + 2), f idx := by
    rw [← Fin.prod_univ_eq_prod_range f (k + 2)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [f]; split_ifs with hlt <;> [rfl; omega]
  rw [h1, h2, h3]
  exact @Finset.prod_range_mul_prod_Ico ℝ _ f (j.1 + 1) (k + 2) (by omega)

private lemma exists_volterraKernel_entrySum_bound {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (G F M : Matrix n n ℝ) (b : n → ℝ) :
    ∃ α : ℝ, 0 < α ∧ ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ (k : ℕ) (t : Fin k → ℝ),
        t ∈ Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) →
          entrySumNorm (volterraKernel A G F M b k t) ≤
            C k * ∏ i : Fin k, Real.exp (-α * t i) := by
  obtain ⟨K, α, hK, hα, hexp⟩ := exists_entrySumNorm_exp_smul_le hA
  let C := volterraBoundCoeff K (entrySumNorm G) (entrySumNorm F) (entrySumNorm M)
    (entrySumNorm (replicateCol (VolterraCol 1) b))
  have hC_nonneg : ∀ k, 0 ≤ C k :=
    volterraBoundCoeff_nonneg hK (entrySumNorm_nonneg G) (entrySumNorm_nonneg F)
      (entrySumNorm_nonneg M) (entrySumNorm_nonneg _)
  refine ⟨α, hα, C, hC_nonneg, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t ht
    have ht0 : ∀ i : Fin k, 0 ≤ t i := fun i ↦ Set.mem_univ_pi.mp ht i
    match k with
    | 0 => simp [entrySumNorm, C, volterraBoundCoeff]
    | 1 =>
      rw [volterraKernel_one A G F M b]
      calc entrySumNorm (NormedSpace.exp (t 0 • A) * replicateCol (VolterraCol 1) b)
          ≤ (K * Real.exp (-α * t 0)) * entrySumNorm (replicateCol (VolterraCol 1) b) :=
            (entrySumNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (hexp (t 0) (ht0 0)) (entrySumNorm_nonneg _))
        _ = C 1 * ∏ i : Fin 1, Real.exp (-α * t i) := by
            simp [C, volterraBoundCoeff]; ring
    | 2 =>
      rw [volterraKernel_two A G F M b, entrySumNorm_submatrix_equiv]
      have h1 := ih 1 (by omega) (fun _ ↦ t 0) (Set.mem_univ_pi.mpr fun _ ↦ ht0 0)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at h1
      calc entrySumNorm (NormedSpace.exp (t 1 • A) *
            (M * volterraKernel A G F M b 1 (fun _ ↦ t 0)))
          ≤ (K * Real.exp (-α * t 1)) * (entrySumNorm M * (C 1 * Real.exp (-α * t 0))) :=
            (entrySumNorm_mul_le _ _).trans <|
              mul_le_mul (hexp (t 1) (ht0 1))
                ((entrySumNorm_mul_le _ _).trans <|
                  mul_le_mul_of_nonneg_left h1 (entrySumNorm_nonneg M))
                (entrySumNorm_nonneg _) (mul_nonneg hK (Real.exp_nonneg _))
        _ = C 2 * ∏ i : Fin 2, Real.exp (-α * t i) := by
            simp [C, volterraBoundCoeff, Fin.prod_univ_two]; ring
    | k + 3 =>
      rw [volterraKernel_succ_three A G F M b k]
      have hQuad : entrySumNorm (Matrix.of fun (r : n)
          (p : Σ j : Fin (k + 1), VolterraCol (j.1 + 1) × VolterraCol (k + 1 - j.1)) ↦
          colHadamard
            (G * volterraKernel A G F M b (p.1.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))
            (F * volterraKernel A G F M b (k + 1 - p.1.1)
              (fun i ↦ t ⟨p.1.1 + 1 + i.1, by omega⟩)) r p.2) ≤
          (∑ j : Fin (k + 1),
            (entrySumNorm G * C (j.1 + 1)) * (entrySumNorm F * C (k + 1 - j.1))) *
            ∏ i : Fin (k + 2), Real.exp (-α * t i.castSucc) := by
        rw [entrySumNorm_sigmaCols (B := fun j : Fin (k + 1) ↦
          colHadamard
            (G * volterraKernel A G F M b (j.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))
            (F * volterraKernel A G F M b (k + 1 - j.1)
              (fun i ↦ t ⟨j.1 + 1 + i.1, by omega⟩))), Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hL := ih (j.1 + 1) (by omega) (fun i ↦ t ⟨i.1, by omega⟩)
          (Set.mem_univ_pi.mpr fun i ↦ ht0 ⟨i.1, by omega⟩)
        have hR := ih (k + 1 - j.1) (by omega) (fun i ↦ t ⟨j.1 + 1 + i.1, by omega⟩)
          (Set.mem_univ_pi.mpr fun i ↦ ht0 ⟨j.1 + 1 + i.1, by omega⟩)
        calc entrySumNorm (colHadamard
              (G * volterraKernel A G F M b (j.1 + 1) (fun i ↦ t ⟨i.1, by omega⟩))
              (F * volterraKernel A G F M b (k + 1 - j.1)
                (fun i ↦ t ⟨j.1 + 1 + i.1, by omega⟩)))
            ≤ (entrySumNorm G * (C (j.1 + 1) *
                ∏ i : Fin (j.1 + 1), Real.exp (-α * t ⟨i.1, by omega⟩))) *
              (entrySumNorm F * (C (k + 1 - j.1) *
                ∏ i : Fin (k + 1 - j.1), Real.exp (-α * t ⟨j.1 + 1 + i.1, by omega⟩))) :=
              (entrySumNorm_colHadamard _ _).trans <|
                mul_le_mul ((entrySumNorm_mul_le _ _).trans <|
                    mul_le_mul_of_nonneg_left hL (entrySumNorm_nonneg G))
                  ((entrySumNorm_mul_le _ _).trans <|
                    mul_le_mul_of_nonneg_left hR (entrySumNorm_nonneg F))
                  (entrySumNorm_nonneg _)
                  (mul_nonneg (entrySumNorm_nonneg G) (mul_nonneg (hC_nonneg _)
                    (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)))
          _ = ((entrySumNorm G * C (j.1 + 1)) * (entrySumNorm F * C (k + 1 - j.1))) *
              ∏ i : Fin (k + 2), Real.exp (-α * t i.castSucc) := by
              rw [← prod_exp_split α k j t]; ring
      have hLin : entrySumNorm (M * volterraKernel A G F M b (k + 2) (Fin.init t)) ≤
          (entrySumNorm M * C (k + 2)) * ∏ i : Fin (k + 2), Real.exp (-α * t i.castSucc) := by
        have h12 := ih (k + 2) (by omega) (Fin.init t) (Set.mem_univ_pi.mpr fun i ↦ ht0 i.castSucc)
        calc entrySumNorm (M * volterraKernel A G F M b (k + 2) (Fin.init t))
            ≤ entrySumNorm M * (C (k + 2) * ∏ i : Fin (k + 2), Real.exp (-α * t i.castSucc)) :=
              (entrySumNorm_mul_le _ _).trans <|
                mul_le_mul_of_nonneg_left h12 (entrySumNorm_nonneg M)
          _ = (entrySumNorm M * C (k + 2)) * ∏ i : Fin (k + 2), Real.exp (-α * t i.castSucc) := by
              ring
      calc entrySumNorm (NormedSpace.exp (t (Fin.last (k + 2)) • A) *
            (Matrix.fromCols _ _).submatrix id (volterraColSuccThreeEquiv k))
          ≤ entrySumNorm (NormedSpace.exp (t (Fin.last (k + 2)) • A)) *
              entrySumNorm ((Matrix.fromCols _ _).submatrix id (volterraColSuccThreeEquiv k)) :=
            entrySumNorm_mul_le _ _
        _ ≤ (K * Real.exp (-α * t (Fin.last (k + 2)))) *
              (((∑ j : Fin (k + 1),
                  (entrySumNorm G * C (j.1 + 1)) * (entrySumNorm F * C (k + 1 - j.1))) +
                entrySumNorm M * C (k + 2)) *
                ∏ i : Fin (k + 2), Real.exp (-α * t i.castSucc)) := by
            rw [entrySumNorm_submatrix_equiv _ (volterraColSuccThreeEquiv k),
              entrySumNorm_fromCols]
            refine mul_le_mul (hexp (t (Fin.last (k + 2))) (ht0 (Fin.last (k + 2)))) ?_
              (add_nonneg (entrySumNorm_nonneg _) (entrySumNorm_nonneg _))
              (mul_nonneg hK (Real.exp_nonneg _))
            rw [add_mul]; exact add_le_add hQuad hLin
        _ = C (k + 3) * ∏ i : Fin (k + 3), Real.exp (-α * t i) := by
            dsimp only [C]
            rw [volterraBoundCoeff, Fin.prod_univ_castSucc (n := k + 2)]
            ring

private lemma integrable_pi_Ici_prod_exp {α : ℝ} (hα : 0 < α) :
    ∀ k : ℕ, Integrable (fun t : Fin k → ℝ ↦ ∏ i : Fin k, Real.exp (-(2 * α) * t i))
      (Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ici (0 : ℝ)))
  | 0 => by simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const (1 : ℝ)
  | k + 1 => by
    let μ₀ : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
    have h1d : Integrable (fun s : ℝ ↦ Real.exp (-(2 * α) * s)) μ₀ :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ₀) (Fin.last k)
    have h1 : ∀ t : Fin (k + 1) → ℝ, (e t).1 = t (Fin.last k) := fun _ ↦ rfl
    have h2 : ∀ (t : Fin (k + 1) → ℝ) (i : Fin k), (e t).2 i = t i.castSucc := fun t i ↦ by
      dsimp [e]; simp [Fin.init]
    refine ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (h1d.mul_prod (integrable_pi_Ici_prod_exp hα k))).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
    change Real.exp (-(2 * α) * (e t).1) * ∏ i : Fin k, Real.exp (-(2 * α) * (e t).2 i) =
      ∏ i : Fin (k + 1), Real.exp (-(2 * α) * t i)
    simp only [h1, h2, Fin.prod_univ_castSucc, mul_comm]

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → Matrix n n ℝ) (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → Matrix n n ℝ) (hf : ∀ j ∈ s, Integrable (f j) μ) :
    (∫ x, ∑ j ∈ s, f j x ∂μ) = ∑ j ∈ s, ∫ x, f j x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_of_entryProj {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → Matrix n n ℝ} (hf : ∀ r s, Integrable (fun t ↦ f t r s) μ) :
    Integrable f μ := by
  have heq : f = fun t ↦ ∑ r : n, ∑ s : n, f t r s • Matrix.single r s (1 : ℝ) := by
    ext t r s; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [heq]
  exact integrable_sum_finset Finset.univ _ fun r _ ↦
    integrable_sum_finset Finset.univ _ fun s _ ↦
      (hf r s).smul_const (Matrix.single r s (1 : ℝ))

private lemma integrableOn_volterraKernel_mul_transpose {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (G F M : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) :
    IntegrableOn (fun t : Fin k → ℝ ↦
      volterraKernel A G F M b k t * (volterraKernel A G F M b k t)ᵀ)
      (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ))) (Measure.pi (fun _ ↦ volume)) := by
  rw [IntegrableOn, Measure.restrict_pi_pi]
  obtain ⟨α, hα, C, _, hbound⟩ := exists_volterraKernel_entrySum_bound hA G F M b
  have hcont : Continuous fun t : Fin k → ℝ ↦
      volterraKernel A G F M b k t * (volterraKernel A G F M b k t)ᵀ := by
    refine continuous_matrix fun r s ↦ ?_
    simp only [Matrix.mul_apply, transpose_apply]
    have hentry (c : VolterraCol k) : Continuous fun t : Fin k → ℝ ↦
        volterraKernel A G F M b k t r c * volterraKernel A G F M b k t s c :=
      ((continuous_apply c).comp
          ((continuous_apply r).comp (continuous_volterraKernel A G F M b k))).mul
        ((continuous_apply c).comp
          ((continuous_apply s).comp (continuous_volterraKernel A G F M b k)))
    fun_prop
  have hdom := (integrable_pi_Ici_prod_exp hα k).const_mul ((C k) ^ 2)
  refine integrable_of_entryProj fun r s ↦
    hdom.mono' ((continuous_apply s).comp ((continuous_apply r).comp hcont)).aestronglyMeasurable ?_
  have hae : ∀ᵐ t ∂(Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ici (0 : ℝ))),
      t ∈ Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) := by
    rw [← Measure.restrict_pi_pi]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)
  filter_upwards [hae] with t ht
  have hk := hbound k t ht
  rw [Real.norm_eq_abs]
  calc |(volterraKernel A G F M b k t * (volterraKernel A G F M b k t)ᵀ) r s|
      ≤ entrySumNorm (volterraKernel A G F M b k t * (volterraKernel A G F M b k t)ᵀ) :=
        abs_apply_le_entrySumNorm _ r s
    _ ≤ (entrySumNorm (volterraKernel A G F M b k t)) ^ 2 := by
        rw [sq]
        conv_rhs => arg 2; rw [← entrySumNorm_transpose (volterraKernel A G F M b k t)]
        exact entrySumNorm_mul_le (volterraKernel A G F M b k t)
          (volterraKernel A G F M b k t)ᵀ
    _ ≤ (C k * ∏ i : Fin k, Real.exp (-α * t i)) ^ 2 :=
        pow_le_pow_left₀ (entrySumNorm_nonneg _) hk 2
    _ = (C k) ^ 2 * ∏ i : Fin k, Real.exp (-(2 * α) * t i) := by
        rw [mul_pow, ← Finset.prod_pow]; congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by rw [sq, ← Real.exp_add]; congr 1; ring

/-- The `0`-th Volterra Gramian term vanishes identically. -/
@[simp]
theorem volterraGramianTerm_zero (A G F M : Matrix n n ℝ) (b : n → ℝ) :
    volterraGramianTerm A G F M b 0 = 0 := by
  simp [volterraGramianTerm_def]

/-- The `1`-st Volterra Gramian term equals `infiniteLyapunovIntegral A (vecMulVec b b)`. -/
theorem volterraGramianTerm_one (A G F M : Matrix n n ℝ) (b : n → ℝ) :
    volterraGramianTerm A G F M b 1 = infiniteLyapunovIntegral A (vecMulVec b b) := by
  rw [volterraGramianTerm_def, infiniteLyapunovIntegral_def]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp := measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)
  have hpre : e ⁻¹' Set.Ici (0 : ℝ) = Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ_pi, e, MeasurableEquiv.funUnique_apply]
    exact ⟨fun h i ↦ Subsingleton.elim i default ▸ h, fun h ↦ h default⟩
  have hrep :
      replicateCol (VolterraCol 1) b * (replicateCol (VolterraCol 1) b)ᵀ = vecMulVec b b := by
    ext r c; simp [replicateCol, vecMulVec, Matrix.mul_apply]
  rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding]
  refine setIntegral_congr_fun (hpre ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)
    fun t _ ↦ ?_
  have het : e t = t 0 := by
    simp only [e, MeasurableEquiv.funUnique_apply, Subsingleton.elim (default : Fin 1) 0]
  rw [het, volterraKernel_one, mul_mul_transpose_mul_self, hrep, ← Matrix.transpose_smul,
    ← Matrix.exp_transpose]

/-- Equation `\eqref{eqx1}`: `A * X₁ + X₁ * Aᵀ = -b * bᵀ`. -/
theorem continuousLyapunovMap_volterraGramianTerm_one {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (G F M : Matrix n n ℝ) (b : n → ℝ) :
    continuousLyapunovMap A (volterraGramianTerm A G F M b 1) = -vecMulVec b b := by
  rw [volterraGramianTerm_one, continuousLyapunovMap_apply,
    mul_infiniteLyapunovIntegral_add_mul_transpose hA]

private lemma integrable_prod_exp_conj (A : Matrix n n ℝ) (k : ℕ)
    {Q : (Fin k → ℝ) → Matrix n n ℝ}
    (hint : Integrable (fun t : Fin (k + 1) → ℝ ↦
      NormedSpace.exp (t (Fin.last k) • A) * Q (Fin.init t) *
        NormedSpace.exp (t (Fin.last k) • Aᵀ))
      (Measure.pi fun _ : Fin (k + 1) ↦ volume.restrict (Set.Ici (0 : ℝ)))) :
    Integrable (fun p : ℝ × (Fin k → ℝ) ↦
      NormedSpace.exp (p.1 • A) * Q p.2 * NormedSpace.exp (p.1 • Aᵀ))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod
        (Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ici (0 : ℝ)))) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ₀) (Fin.last k)
  refine (hmp.integrable_comp_emb e.measurableEmbedding).mp
    (hint.congr (Filter.Eventually.of_forall fun t ↦ ?_))
  simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply]
  congr 2; ext i; simp

private lemma setIntegral_pi_exp_conj (A : Matrix n n ℝ) (k : ℕ)
    {Q : (Fin k → ℝ) → Matrix n n ℝ}
    (hQ_int : Integrable Q (Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ici (0 : ℝ))))
    (hint : Integrable (fun t : Fin (k + 1) → ℝ ↦
      NormedSpace.exp (t (Fin.last k) • A) * Q (Fin.init t) *
        NormedSpace.exp (t (Fin.last k) • Aᵀ))
      (Measure.pi fun _ : Fin (k + 1) ↦ volume.restrict (Set.Ici (0 : ℝ)))) :
    (∫ t : Fin (k + 1) → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)),
      NormedSpace.exp (t (Fin.last k) • A) * Q (Fin.init t) *
        NormedSpace.exp (t (Fin.last k) • Aᵀ) ∂Measure.pi (fun _ ↦ volume)) =
      infiniteLyapunovIntegral A
        (∫ u : Fin k → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)),
          Q u ∂Measure.pi (fun _ ↦ volume)) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
  let ν : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ μ₀
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ₀) (Fin.last k)
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  change ∫ t, NormedSpace.exp (t (Fin.last k) • A) * Q (Fin.init t) *
      NormedSpace.exp (t (Fin.last k) • Aᵀ) ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ₀) =
    infiniteLyapunovIntegral A (∫ u, Q u ∂ν)
  have hrewrite : ∫ t, NormedSpace.exp (t (Fin.last k) • A) * Q (Fin.init t) *
      NormedSpace.exp (t (Fin.last k) • Aᵀ) ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ₀) =
    ∫ p : ℝ × (Fin k → ℝ), NormedSpace.exp (p.1 • A) * Q p.2 *
      NormedSpace.exp (p.1 • Aᵀ) ∂(μ₀.prod ν) := by
    rw [← hmp.integral_comp' (fun p : ℝ × (Fin k → ℝ) ↦
      NormedSpace.exp (p.1 • A) * Q p.2 * NormedSpace.exp (p.1 • Aᵀ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [MeasurableEquiv.piFinSuccAbove_apply]; congr 2; ext i; simp
  rw [hrewrite, MeasureTheory.integral_prod _ (integrable_prod_exp_conj A k hint),
    infiniteLyapunovIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
  dsimp only
  exact (twoSidedMulCLM (NormedSpace.exp (s • A))
    (NormedSpace.exp (s • Aᵀ))).integral_comp_comm hQ_int

/-- Recursive identity `X₂ = infiniteLyapunovIntegral A (M * X₁ * Mᵀ)`. -/
theorem volterraGramianTerm_two {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M : Matrix n n ℝ) (b : n → ℝ) :
    volterraGramianTerm A G F M b 2 =
      infiniteLyapunovIntegral A (M * volterraGramianTerm A G F M b 1 * Mᵀ) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
  let Q : (Fin 1 → ℝ) → Matrix n n ℝ := fun u ↦
    twoSidedMulCLM M Mᵀ (volterraKernel A G F M b 1 u * (volterraKernel A G F M b 1 u)ᵀ)
  have hK1_int : Integrable
      (fun u : Fin 1 → ℝ ↦ volterraKernel A G F M b 1 u * (volterraKernel A G F M b 1 u)ᵀ)
      (Measure.pi fun _ : Fin 1 ↦ μ₀) := by
    simpa only [IntegrableOn, Measure.restrict_pi_pi] using
      integrableOn_volterraKernel_mul_transpose hA G F M b 1
  have hQ_int : Integrable Q (Measure.pi fun _ : Fin 1 ↦ μ₀) :=
    (twoSidedMulCLM M Mᵀ).integrable_comp hK1_int
  have hpt : ∀ t : Fin 2 → ℝ,
      volterraKernel A G F M b 2 t * (volterraKernel A G F M b 2 t)ᵀ =
        NormedSpace.exp (t (Fin.last 1) • A) * Q (Fin.init t) *
          NormedSpace.exp (t (Fin.last 1) • Aᵀ) := fun t ↦ by
    have hinit : (fun _ : Fin 1 ↦ t 0) = Fin.init t := funext fun i ↦ by fin_cases i; rfl
    rw [volterraKernel_two, submatrix_id_equiv_mul_transpose, mul_mul_transpose_mul_self,
      mul_mul_transpose_mul_self M, hinit, ← Matrix.transpose_smul, ← Matrix.exp_transpose]
    rfl
  have hK2_int : Integrable (fun t : Fin 2 → ℝ ↦
      NormedSpace.exp (t (Fin.last 1) • A) * Q (Fin.init t) *
        NormedSpace.exp (t (Fin.last 1) • Aᵀ))
      (Measure.pi fun _ : Fin 2 ↦ μ₀) := by
    have hraw : Integrable
        (fun t : Fin 2 → ℝ ↦ volterraKernel A G F M b 2 t * (volterraKernel A G F M b 2 t)ᵀ)
        (Measure.pi fun _ : Fin 2 ↦ μ₀) := by
      simpa only [IntegrableOn, Measure.restrict_pi_pi] using
        integrableOn_volterraKernel_mul_transpose hA G F M b 2
    exact hraw.congr (Filter.Eventually.of_forall hpt)
  calc volterraGramianTerm A G F M b 2
      = ∫ t : Fin 2 → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)),
          NormedSpace.exp (t (Fin.last 1) • A) * Q (Fin.init t) *
            NormedSpace.exp (t (Fin.last 1) • Aᵀ) ∂Measure.pi (fun _ ↦ volume) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) fun t _ ↦ hpt t
    _ = infiniteLyapunovIntegral A
          (∫ u : Fin 1 → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)),
            Q u ∂Measure.pi (fun _ ↦ volume)) :=
        setIntegral_pi_exp_conj A 1 hQ_int hK2_int
    _ = infiniteLyapunovIntegral A (M * volterraGramianTerm A G F M b 1 * Mᵀ) := by
        rw [volterraGramianTerm_def, Measure.restrict_pi_pi]
        congr 1
        dsimp only [Q]
        exact (twoSidedMulCLM M Mᵀ).integral_comp_comm hK1_int

/-- Equation `\eqref{eqx2}`: `A * X₂ + X₂ * Aᵀ = -M * X₁ * Mᵀ`. -/
theorem continuousLyapunovMap_volterraGramianTerm_two {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (G F M : Matrix n n ℝ) (b : n → ℝ) :
    continuousLyapunovMap A (volterraGramianTerm A G F M b 2) =
      -(M * volterraGramianTerm A G F M b 1 * Mᵀ) := by
  rw [volterraGramianTerm_two hA, continuousLyapunovMap_apply,
    mul_infiniteLyapunovIntegral_add_mul_transpose hA]

private def splitLeftEquiv (k : ℕ) (j : Fin (k + 1)) :
    {i : Fin (k + 2) // i.1 < j.1 + 1} ≃ Fin (j.1 + 1) where
  toFun i := ⟨i.1.1, i.2⟩
  invFun i := ⟨⟨i.1, by omega⟩, i.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private def splitRightEquiv (k : ℕ) (j : Fin (k + 1)) :
    {i : Fin (k + 2) // ¬ (i.1 < j.1 + 1)} ≃ Fin (k + 1 - j.1) where
  toFun i := ⟨i.1.1 - (j.1 + 1), by have := i.2; omega⟩
  invFun i := ⟨⟨j.1 + 1 + i.1, by omega⟩, by dsimp; omega⟩
  left_inv i := by ext; have := i.2; dsimp; omega
  right_inv _ := by ext; simp

private def splitProdMeasurableEquiv (k : ℕ) (j : Fin (k + 1)) :
    (Fin (k + 2) → ℝ) ≃ᵐ (Fin (j.1 + 1) → ℝ) × (Fin (k + 1 - j.1) → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (k + 2) ↦ ℝ) (fun i ↦ i.1 < j.1 + 1)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (j.1 + 1) ↦ ℝ) (splitLeftEquiv k j)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1 - j.1) ↦ ℝ) (splitRightEquiv k j)))

private lemma measurePreserving_splitProdMeasurableEquiv (k : ℕ) (j : Fin (k + 1)) :
    MeasurePreserving (splitProdMeasurableEquiv k j)
      (Measure.pi fun _ : Fin (k + 2) ↦ volume.restrict (Set.Ici (0 : ℝ)))
      ((Measure.pi fun _ : Fin (j.1 + 1) ↦ volume.restrict (Set.Ici (0 : ℝ))).prod
        (Measure.pi fun _ : Fin (k + 1 - j.1) ↦ volume.restrict (Set.Ici (0 : ℝ)))) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
  exact (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (k + 2) ↦ μ₀)
      (fun i ↦ i.1 < j.1 + 1)).trans
    ((measurePreserving_piCongrLeft (fun _ : Fin (j.1 + 1) ↦ μ₀) (splitLeftEquiv k j)).prod
      (measurePreserving_piCongrLeft (fun _ : Fin (k + 1 - j.1) ↦ μ₀) (splitRightEquiv k j)))

private lemma splitProdMeasurableEquiv_apply (k : ℕ) (j : Fin (k + 1)) (u : Fin (k + 2) → ℝ) :
    splitProdMeasurableEquiv k j u =
      (fun i : Fin (j.1 + 1) ↦ u ⟨i.1, by omega⟩,
       fun i : Fin (k + 1 - j.1) ↦ u ⟨j.1 + 1 + i.1, by omega⟩) := by
  ext i
  · change (Equiv.piCongrLeft (fun _ : Fin (j.1 + 1) ↦ ℝ) (splitLeftEquiv k j)
      fun x ↦ u x.1) i = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  · change (Equiv.piCongrLeft (fun _ : Fin (k + 1 - j.1) ↦ ℝ) (splitRightEquiv k j)
      fun x ↦ u x.1) i = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl

private lemma integrable_and_integral_hadamard_split {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) (j : Fin (k + 1)) :
    Integrable (fun u : Fin (k + 2) → ℝ ↦
      (G * (volterraKernel A G F M b (j.1 + 1) (fun i ↦ u ⟨i.1, by omega⟩) *
        (volterraKernel A G F M b (j.1 + 1) (fun i ↦ u ⟨i.1, by omega⟩))ᵀ) * Gᵀ) ⊙
      (F * (volterraKernel A G F M b (k + 1 - j.1) (fun i ↦ u ⟨j.1 + 1 + i.1, by omega⟩) *
        (volterraKernel A G F M b (k + 1 - j.1)
          (fun i ↦ u ⟨j.1 + 1 + i.1, by omega⟩))ᵀ) * Fᵀ))
      (Measure.pi fun _ : Fin (k + 2) ↦ volume.restrict (Set.Ici (0 : ℝ))) ∧
    (∫ u : Fin (k + 2) → ℝ,
      (G * (volterraKernel A G F M b (j.1 + 1) (fun i ↦ u ⟨i.1, by omega⟩) *
        (volterraKernel A G F M b (j.1 + 1) (fun i ↦ u ⟨i.1, by omega⟩))ᵀ) * Gᵀ) ⊙
      (F * (volterraKernel A G F M b (k + 1 - j.1) (fun i ↦ u ⟨j.1 + 1 + i.1, by omega⟩) *
        (volterraKernel A G F M b (k + 1 - j.1)
          (fun i ↦ u ⟨j.1 + 1 + i.1, by omega⟩))ᵀ) * Fᵀ)
      ∂Measure.pi fun _ : Fin (k + 2) ↦ volume.restrict (Set.Ici (0 : ℝ))) =
    (G * volterraGramianTerm A G F M b (j.1 + 1) * Gᵀ) ⊙
      (F * volterraGramianTerm A G F M b (k + 1 - j.1) * Fᵀ) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
  let ν₁ := Measure.pi fun _ : Fin (j.1 + 1) ↦ μ₀
  let ν₂ := Measure.pi fun _ : Fin (k + 1 - j.1) ↦ μ₀
  let Φ₁ : (Fin (j.1 + 1) → ℝ) → Matrix n n ℝ := fun u₁ ↦
    twoSidedMulCLM G Gᵀ (volterraKernel A G F M b (j.1 + 1) u₁ *
      (volterraKernel A G F M b (j.1 + 1) u₁)ᵀ)
  let Φ₂ : (Fin (k + 1 - j.1) → ℝ) → Matrix n n ℝ := fun u₂ ↦
    twoSidedMulCLM F Fᵀ (volterraKernel A G F M b (k + 1 - j.1) u₂ *
      (volterraKernel A G F M b (k + 1 - j.1) u₂)ᵀ)
  have hK₁ : Integrable (fun u₁ ↦ volterraKernel A G F M b (j.1 + 1) u₁ *
      (volterraKernel A G F M b (j.1 + 1) u₁)ᵀ) ν₁ := by
    simpa only [IntegrableOn, Measure.restrict_pi_pi] using
      integrableOn_volterraKernel_mul_transpose hA G F M b (j.1 + 1)
  have hK₂ : Integrable (fun u₂ ↦ volterraKernel A G F M b (k + 1 - j.1) u₂ *
      (volterraKernel A G F M b (k + 1 - j.1) u₂)ᵀ) ν₂ := by
    simpa only [IntegrableOn, Measure.restrict_pi_pi] using
      integrableOn_volterraKernel_mul_transpose hA G F M b (k + 1 - j.1)
  have hΦ₁ : Integrable Φ₁ ν₁ := (twoSidedMulCLM G Gᵀ).integrable_comp hK₁
  have hΦ₂ : Integrable Φ₂ ν₂ := (twoSidedMulCLM F Fᵀ).integrable_comp hK₂
  have hmp := measurePreserving_splitProdMeasurableEquiv k j
  let g : (Fin (j.1 + 1) → ℝ) × (Fin (k + 1 - j.1) → ℝ) → Matrix n n ℝ :=
    fun q ↦ Φ₁ q.1 ⊙ Φ₂ q.2
  have hprod_int : Integrable g (ν₁.prod ν₂) :=
    integrable_of_entryProj fun r s ↦
      ((entryProjCLM r s).integrable_comp hΦ₁).mul_prod ((entryProjCLM r s).integrable_comp hΦ₂)
  have hint_u : Integrable (fun u : Fin (k + 2) → ℝ ↦
      Φ₁ (fun i ↦ u ⟨i.1, by omega⟩) ⊙ Φ₂ (fun i ↦ u ⟨j.1 + 1 + i.1, by omega⟩))
      (Measure.pi fun _ : Fin (k + 2) ↦ μ₀) := by
    refine ((hmp.integrable_comp_emb (splitProdMeasurableEquiv k j).measurableEmbedding).mpr
      hprod_int).congr (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Function.comp_def, splitProdMeasurableEquiv_apply, g]
  refine ⟨hint_u, ?_⟩
  have hcomp_eq :
      (∫ u : Fin (k + 2) → ℝ,
        Φ₁ (fun i ↦ u ⟨i.1, by omega⟩) ⊙ Φ₂ (fun i ↦ u ⟨j.1 + 1 + i.1, by omega⟩)
        ∂Measure.pi fun _ : Fin (k + 2) ↦ μ₀) = ∫ q, g q ∂(ν₁.prod ν₂) := by
    rw [← hmp.integral_comp' g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [splitProdMeasurableEquiv_apply, g]
  change (∫ u : Fin (k + 2) → ℝ,
      Φ₁ (fun i ↦ u ⟨i.1, by omega⟩) ⊙ Φ₂ (fun i ↦ u ⟨j.1 + 1 + i.1, by omega⟩)
      ∂Measure.pi fun _ : Fin (k + 2) ↦ μ₀) = _
  rw [hcomp_eq]
  ext r s
  change entryProjCLM r s (∫ q, g q ∂(ν₁.prod ν₂)) = _
  rw [← (entryProjCLM r s).integral_comp_comm hprod_int]
  change ∫ q, (Φ₁ q.1) r s * (Φ₂ q.2) r s ∂(ν₁.prod ν₂) = _
  rw [MeasureTheory.integral_prod_mul (fun u₁ ↦ (Φ₁ u₁) r s) (fun u₂ ↦ (Φ₂ u₂) r s)]
  have h1 := (entryProjCLM r s).integral_comp_comm hΦ₁
  have h2 := (entryProjCLM r s).integral_comp_comm hΦ₂
  have hG_int : ∫ u₁, Φ₁ u₁ ∂ν₁ = G * volterraGramianTerm A G F M b (j.1 + 1) * Gᵀ := by
    rw [volterraGramianTerm_def, Measure.restrict_pi_pi]
    exact (twoSidedMulCLM G Gᵀ).integral_comp_comm hK₁
  have hF_int :
      ∫ u₂, Φ₂ u₂ ∂ν₂ = F * volterraGramianTerm A G F M b (k + 1 - j.1) * Fᵀ := by
    rw [volterraGramianTerm_def, Measure.restrict_pi_pi]
    exact (twoSidedMulCLM F Fᵀ).integral_comp_comm hK₂
  change (∫ u₁, entryProjCLM r s (Φ₁ u₁) ∂ν₁) *
    (∫ u₂, entryProjCLM r s (Φ₂ u₂) ∂ν₂) = _
  rw [h1, h2]
  dsimp only [entryProjCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [hG_int, hF_int]
  rfl

/-- Recursive identity for `X_{k+3}` (`k ≥ 0`):
`X_{k+3} = infiniteLyapunovIntegral A
  (∑_{j=0}^k (G X_{j+1} Gᵀ) ⊙ (F X_{k+1-j} Fᵀ) + M X_{k+2} Mᵀ)`. -/
theorem volterraGramianTerm_succ_three {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) :
    volterraGramianTerm A G F M b (k + 3) =
      infiniteLyapunovIntegral A
        ((∑ j : Fin (k + 1),
            (G * volterraGramianTerm A G F M b (j.1 + 1) * Gᵀ) ⊙
              (F * volterraGramianTerm A G F M b (k + 1 - j.1) * Fᵀ)) +
          M * volterraGramianTerm A G F M b (k + 2) * Mᵀ) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
  let ν := Measure.pi fun _ : Fin (k + 2) ↦ μ₀
  let termHad (j : Fin (k + 1)) (u : Fin (k + 2) → ℝ) : Matrix n n ℝ :=
    (G * (volterraKernel A G F M b (j.1 + 1) (fun i ↦ u ⟨i.1, by omega⟩) *
      (volterraKernel A G F M b (j.1 + 1) (fun i ↦ u ⟨i.1, by omega⟩))ᵀ) * Gᵀ) ⊙
    (F * (volterraKernel A G F M b (k + 1 - j.1) (fun i ↦ u ⟨j.1 + 1 + i.1, by omega⟩) *
      (volterraKernel A G F M b (k + 1 - j.1)
        (fun i ↦ u ⟨j.1 + 1 + i.1, by omega⟩))ᵀ) * Fᵀ)
  let termLin (u : Fin (k + 2) → ℝ) : Matrix n n ℝ :=
    twoSidedMulCLM M Mᵀ (volterraKernel A G F M b (k + 2) u *
      (volterraKernel A G F M b (k + 2) u)ᵀ)
  let Q (u : Fin (k + 2) → ℝ) : Matrix n n ℝ :=
    (∑ j : Fin (k + 1), termHad j u) + termLin u
  have hHad_int (j : Fin (k + 1)) : Integrable (termHad j) ν :=
    (integrable_and_integral_hadamard_split hA G F M b k j).1
  have hK12_int : Integrable (fun u : Fin (k + 2) → ℝ ↦
      volterraKernel A G F M b (k + 2) u * (volterraKernel A G F M b (k + 2) u)ᵀ) ν := by
    simpa only [IntegrableOn, Measure.restrict_pi_pi] using
      integrableOn_volterraKernel_mul_transpose hA G F M b (k + 2)
  have hLin_int : Integrable termLin ν := (twoSidedMulCLM M Mᵀ).integrable_comp hK12_int
  have hQ_int : Integrable Q ν :=
    (integrable_sum_finset Finset.univ termHad fun j _ ↦ hHad_int j).add hLin_int
  have hK3_int : Integrable (fun t : Fin (k + 3) → ℝ ↦
      NormedSpace.exp (t (Fin.last (k + 2)) • A) * Q (Fin.init t) *
        NormedSpace.exp (t (Fin.last (k + 2)) • Aᵀ))
      (Measure.pi fun _ : Fin (k + 3) ↦ μ₀) := by
    have hraw : Integrable (fun t : Fin (k + 3) → ℝ ↦
        volterraKernel A G F M b (k + 3) t * (volterraKernel A G F M b (k + 3) t)ᵀ)
        (Measure.pi fun _ : Fin (k + 3) ↦ μ₀) := by
      simpa only [IntegrableOn, Measure.restrict_pi_pi] using
        integrableOn_volterraKernel_mul_transpose hA G F M b (k + 3)
    exact hraw.congr (Filter.Eventually.of_forall fun t ↦
      volterraKernel_mul_transpose_succ_three A G F M b k t)
  calc volterraGramianTerm A G F M b (k + 3)
      = ∫ t : Fin (k + 3) → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)),
          NormedSpace.exp (t (Fin.last (k + 2)) • A) * Q (Fin.init t) *
            NormedSpace.exp (t (Fin.last (k + 2)) • Aᵀ) ∂Measure.pi (fun _ ↦ volume) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) fun t _ ↦
          volterraKernel_mul_transpose_succ_three A G F M b k t
    _ = infiniteLyapunovIntegral A
          (∫ u : Fin (k + 2) → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)),
            Q u ∂Measure.pi (fun _ ↦ volume)) :=
        setIntegral_pi_exp_conj A (k + 2) hQ_int hK3_int
    _ = infiniteLyapunovIntegral A
          ((∑ j : Fin (k + 1),
              (G * volterraGramianTerm A G F M b (j.1 + 1) * Gᵀ) ⊙
                (F * volterraGramianTerm A G F M b (k + 1 - j.1) * Fᵀ)) +
            M * volterraGramianTerm A G F M b (k + 2) * Mᵀ) := by
        congr 1
        rw [Measure.restrict_pi_pi]
        change ∫ u, (∑ j : Fin (k + 1), termHad j u) + termLin u ∂ν = _
        rw [integral_add (integrable_sum_finset Finset.univ termHad fun j _ ↦ hHad_int j)
          hLin_int, integral_sum_finset Finset.univ termHad fun j _ ↦ hHad_int j]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦
            (integrable_and_integral_hadamard_split hA G F M b k j).2
        · rw [volterraGramianTerm_def, Measure.restrict_pi_pi]
          dsimp only [termLin]
          exact (twoSidedMulCLM M Mᵀ).integral_comp_comm hK12_int

/-- Equation `\eqref{eqxk}`:
`A * X_{k+3} + X_{k+3} * Aᵀ =
  -(∑_{j=0}^k (G X_{j+1} Gᵀ) ⊙ (F X_{k+1-j} Fᵀ) + M X_{k+2} Mᵀ)`. -/
theorem continuousLyapunovMap_volterraGramianTerm_succ_three {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (G F M : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) :
    continuousLyapunovMap A (volterraGramianTerm A G F M b (k + 3)) =
      -((∑ j : Fin (k + 1),
          (G * volterraGramianTerm A G F M b (j.1 + 1) * Gᵀ) ⊙
            (F * volterraGramianTerm A G F M b (k + 1 - j.1) * Fᵀ)) +
        M * volterraGramianTerm A G F M b (k + 2) * Mᵀ) := by
  rw [volterraGramianTerm_succ_three hA, continuousLyapunovMap_apply,
    mul_infiniteLyapunovIntegral_add_mul_transpose hA]

/-- Every Volterra Gramian term `X_k` is positive semidefinite. -/
theorem posSemidef_volterraGramianTerm (A G F M : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) :
    (volterraGramianTerm A G F M b k).PosSemidef := by
  let μ := (Measure.pi fun _ : Fin k ↦ volume).restrict
    (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)))
  let f : (Fin k → ℝ) → Matrix n n ℝ := fun t ↦
    volterraKernel A G F M b k t * (volterraKernel A G F M b k t)ᵀ
  by_cases hf : Integrable f μ
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hsymm : (volterraGramianTerm A G F M b k).IsSymm := by
      let T : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
        (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap
      rw [IsSymm]
      change T (∫ t, f t ∂μ) = ∫ t, f t ∂μ
      rw [← T.integral_comp_comm hf]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp [T, f, transpose_mul])
    refine ⟨isHermitian_iff_isSymm.mpr hsymm, fun v ↦ ?_⟩
    rw [star_trivial]
    let q : Matrix n n ℝ →L[ℝ] ℝ :=
      { toFun := fun P ↦ v ⬝ᵥ (P *ᵥ v)
        map_add' := fun P Q ↦ by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c P ↦ by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply]
        cont := by simp only [dotProduct, mulVec]; fun_prop }
    change 0 ≤ q (∫ t, f t ∂μ)
    rw [← q.integral_comp_comm hf]
    refine integral_nonneg fun t ↦ ?_
    change 0 ≤ v ⬝ᵥ ((volterraKernel A G F M b k t * (volterraKernel A G F M b k t)ᵀ) *ᵥ v)
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  · rw [show volterraGramianTerm A G F M b k = 0 from integral_undef hf]
    exact Matrix.PosSemidef.zero

/-- Every Volterra Gramian term `X_k` satisfies `0 ≤ X_k` in the Loewner partial order. -/
theorem nonneg_volterraGramianTerm (A G F M : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) :
    0 ≤ volterraGramianTerm A G F M b k :=
  Matrix.nonneg_iff_posSemidef.mpr (posSemidef_volterraGramianTerm A G F M b k)

end VolterraGramianIntegrals

end Papers.arxiv_2107_03847
