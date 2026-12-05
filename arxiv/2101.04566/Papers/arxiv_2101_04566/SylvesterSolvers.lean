module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Du, M. Monir Uddin, A. Mostakim Fony,
   Md. Tanzim Hossain, Mohammaed Sahadat-Hossain, "Frequency Limited $\mathcal{H}_2$ Optimal
   Model Reduction of Large-Scale Sparse Dynamical Systems", arXiv:2101.04566 (v1),
   https://arxiv.org/abs/2101.04566. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SemiGeneralizedSylvester
public import Papers.arxiv_2101_04566.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Schur and Sparse Saddle-Point Sylvester Solvers for Generalized and Index-1 Realizations

This module formalizes the Schur-decomposition solvers for generalized Sylvester equations
(Section 4, Algorithm 3) and the sparse saddle-point Schur--Sylvester solvers for structured
index-1 differential-algebraic realizations (Section 5, Algorithm 4) of Xin Du, M. Monir Uddin,
A. Mostakim Fony, Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain, *Frequency Limited
$\mathcal{H}_2$ Optimal Model Reduction of Large-Scale Sparse Dynamical Systems*
(`arXiv:2101.04566v1`), proved under standard Lean axioms:

1. **Schur--Sylvester solvers for generalized realizations (Section 4, Algorithm 3)**:
   Specializations of `Matrix.semiGenSylvesterSchurSolve` to the full-frequency controllability and
   observability Sylvester equations of Section 2 (`ctrlSylvester_schur_solve`,
   `obsSylvester_schur_solve`) and the frequency-limited controllability and observability
   Sylvester equations of Section 3 (`freqLimitedCtrlSylvester_schur_solve`,
   `freqLimitedObsSylvester_schur_solve`).
2. **Sparse saddle-point Schur--Sylvester solvers for index-1 realizations (Section 5,
   Algorithm 4)**:
   * Recursive sparse saddle-point column solver `index1SylvesterTriCol` and assembled matrix
     solver `index1SylvesterTriSolve` solving \eqref{eq:flmor-1:sparsels} via
     `Matrix.index1SaddleMatrix` without forming the dense Schur complement
     $A = J_1 - J_2 J_4^{-1} J_3$, proved entry-for-entry equal to
     `Matrix.semiGenSylvesterTriSolve` (`index1SylvesterTriSolve_eq_dense`).
   * Unitary Schur wrapper `index1SylvesterSchurSolve`, exact equivalence with Algorithm 3
     (`index1SylvesterSchurSolve_eq_dense`), correctness (`index1SylvesterSchurSolve_spec`), and
     uniqueness (`eq_index1SylvesterSchurSolve_of_eq_zero`).
   * Full frequency-limited controllability and dual observability index-1 solvers
     `index1FreqLimitedCtrlSchurSolve` and `index1FreqLimitedObsSchurSolve`, together with their
     dense-equivalence, correctness, and uniqueness theorems.

## Main declarations

* `Papers.arxiv_2101_04566.ctrlSylvester_schur_solve`,
  `Papers.arxiv_2101_04566.obsSylvester_schur_solve`,
  `Papers.arxiv_2101_04566.freqLimitedCtrlSylvester_schur_solve`,
  `Papers.arxiv_2101_04566.freqLimitedObsSylvester_schur_solve`.
* `Papers.arxiv_2101_04566.index1SylvesterTriCol`, `index1SylvesterTriCol_eq`,
  `Papers.arxiv_2101_04566.index1SylvesterTriSolve`, `index1SylvesterTriSolve_eq_dense`,
  `Papers.arxiv_2101_04566.index1SylvesterSchurSolve`, `index1SylvesterSchurSolve_eq_dense`,
  `Papers.arxiv_2101_04566.index1SylvesterSchurSolve_spec`,
  `Papers.arxiv_2101_04566.eq_index1SylvesterSchurSolve_of_eq_zero`.
* `Papers.arxiv_2101_04566.index1FreqLimitedCtrlSchurSolve`,
  `Papers.arxiv_2101_04566.index1FreqLimitedCtrlSchurSolve_eq_dense`,
  `Papers.arxiv_2101_04566.index1FreqLimitedCtrlSchurSolve_spec`,
  `Papers.arxiv_2101_04566.eq_index1FreqLimitedCtrlSchurSolve_of_eq_zero`.
* `Papers.arxiv_2101_04566.index1FreqLimitedObsSchurSolve`,
  `Papers.arxiv_2101_04566.index1FreqLimitedObsSchurSolve_eq_dense`,
  `Papers.arxiv_2101_04566.index1FreqLimitedObsSchurSolve_spec`,
  `Papers.arxiv_2101_04566.eq_index1FreqLimitedObsSchurSolve_of_eq_zero`.

## Source correspondence

All references are to `main1.tex` (`arXiv:2101.04566v1`):
* Section 2, \eqref{eq:gensys:splitedlyap3}, \eqref{eq:gensys:splitedlyap6},
  \eqref{eq:gensys:splitedlyapex3e}, \eqref{eq:gensys:splitedlyap6e}; Section 3,
  \eqref{eq:flmor:alg:se1}--\eqref{eq:flmor:alg:se2}; Section 4,
  \eqref{eq:sgse:gsylv_sol}--\eqref{eq:refgsylv_sol3}, Algorithm 3 (``):
  `ctrlSylvester_schur_solve`, `obsSylvester_schur_solve`, `freqLimitedCtrlSylvester_schur_solve`,
  `freqLimitedObsSylvester_schur_solve`.
* Section 5, \eqref{eq:flmor-1:dansels}--\eqref{eq:flmor-1:sparsels}, Algorithm 4
  (``, lines 485--552):
  `index1SylvesterTriCol`, `index1SylvesterTriSolve`, `index1SylvesterTriSolve_eq_dense`,
  `index1SylvesterSchurSolve`, `index1SylvesterSchurSolve_eq_dense`,
  `index1SylvesterSchurSolve_spec`, `eq_index1SylvesterSchurSolve_of_eq_zero`,
  `index1FreqLimitedCtrlSchurSolve`, `index1FreqLimitedCtrlSchurSolve_eq_dense`,
  `index1FreqLimitedCtrlSchurSolve_spec`, `eq_index1FreqLimitedCtrlSchurSolve_of_eq_zero`,
  `index1FreqLimitedObsSchurSolve`, `index1FreqLimitedObsSchurSolve_eq_dense`,
  `index1FreqLimitedObsSchurSolve_spec`, `eq_index1FreqLimitedObsSchurSolve_of_eq_zero`.

## Formalization Notes

In `arXiv:2101.04566v1`, \eqref{eq:flmor:alg:se2} omits conjugate transposes and reverses a
cross-term sign (`freqLimitedObsSylvester_schur_solve` and `index1FreqLimitedObsSchurSolve` use the
consistent adjoint equation), Algorithms 3 and 4 contain minor Schur-factor transpose/variable
typos, and Section 5 writes $S_{ii}$ for the diagonal shift $S_{jj}$ in the prose preceding
\eqref{eq:flmor-1:dansels}; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2101_04566

open Matrix
open scoped Matrix

/-! ### 1. Schur--Sylvester Solvers for Generalized Realizations -/

section GeneralizedSchurSylvester

variable {n₁ : Type*} {r : ℕ} {R : Type*}
  [Fintype n₁] [DecidableEq n₁] [CommRing R] [StarRing R]

/-- **Schur solver for the controllability semi-generalized Sylvester equation**: given a unitary
Schur decomposition $\hat A^\mathsf{T} = Q S Q^\mathrm{H}$ with $S$ upper triangular and invertible
shifted pencils $A + S_{jj} E$, `semiGenSylvesterSchurSolve A E Q S (B * Bhatᵀ)` solves
$$A M + E M \hat A^\mathsf{T} + B \hat B^\mathsf{T} = 0.$$ -/
theorem ctrlSylvester_schur_solve {p : Type*} [Fintype p]
    (E A : Matrix n₁ n₁ R) (B : Matrix n₁ p R) (Bhat : Matrix (Fin r) p R)
    {Ahat Q S : Matrix (Fin r) (Fin r) R} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hSchur : Ahatᵀ = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hunit : ∀ j : Fin r, IsUnit (A + S j j • E)) :
    let M := semiGenSylvesterSchurSolve A E Q S (B * Bhatᵀ)
    A * M + E * M * Ahatᵀ + B * Bhatᵀ = 0 :=
  semiGenSylvesterSchurSolve_spec A E hQQ hQ'Q hSchur hS hunit (B * Bhatᵀ)

/-- **Schur solver for the observability semi-generalized Sylvester equation**: given a unitary
Schur decomposition $\hat A = Q S Q^\mathrm{H}$ with $S$ upper triangular and invertible shifted
pencils $A^\mathsf{T} + S_{jj} E^\mathsf{T}$,
`semiGenSylvesterSchurSolve Aᵀ Eᵀ Q S (-(Cᵀ * Chat))` solves
$$A^\mathsf{T} N + E^\mathsf{T} N \hat A - C^\mathsf{T} \hat C = 0.$$ -/
theorem obsSylvester_schur_solve {m : Type*} [Fintype m]
    (E A : Matrix n₁ n₁ R) (C : Matrix m n₁ R) (Chat : Matrix m (Fin r) R)
    {Ahat Q S : Matrix (Fin r) (Fin r) R} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hSchur : Ahat = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hunit : ∀ j : Fin r, IsUnit (Aᵀ + S j j • Eᵀ)) :
    let N := semiGenSylvesterSchurSolve Aᵀ Eᵀ Q S (-(Cᵀ * Chat))
    Aᵀ * N + Eᵀ * N * Ahat - Cᵀ * Chat = 0 := by
  intro N
  have h := semiGenSylvesterSchurSolve_spec Aᵀ Eᵀ hQQ hQ'Q hSchur hS hunit (-(Cᵀ * Chat))
  simpa only [N, sub_eq_add_neg] using h

/-- **Schur solver for the frequency-limited controllability Sylvester equation**: given a unitary
Schur decomposition $\hat A^\mathrm{H} = Q S Q^\mathrm{H}$ with $S$ upper triangular and invertible
shifted pencils $A + S_{jj} E$,
`semiGenSylvesterSchurSolve A E Q S (Bω * (B * Bhatᴴ) + (B * Bhatᴴ) * Bhatωᴴ)` solves
$$A M_\omega + E M_\omega \hat A^\mathrm{H} + B_\omega B \hat B^\mathrm{H}
  + B \hat B^\mathrm{H} \hat B_\omega^\mathrm{H} = 0.$$ -/
theorem freqLimitedCtrlSylvester_schur_solve {p : Type*} [Fintype p]
    (E A : Matrix n₁ n₁ R) (B : Matrix n₁ p R) (Bhat : Matrix (Fin r) p R)
    (Bω : Matrix n₁ n₁ R) (Bhatω : Matrix (Fin r) (Fin r) R)
    {Ahat Q S : Matrix (Fin r) (Fin r) R} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hSchur : Ahatᴴ = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hunit : ∀ j : Fin r, IsUnit (A + S j j • E)) :
    let F := Bω * (B * Bhatᴴ) + (B * Bhatᴴ) * Bhatωᴴ
    let Mω := semiGenSylvesterSchurSolve A E Q S F
    A * Mω + E * Mω * Ahatᴴ + Bω * (B * Bhatᴴ) + (B * Bhatᴴ) * Bhatωᴴ = 0 := by
  intro F Mω
  have h := semiGenSylvesterSchurSolve_spec A E hQQ hQ'Q hSchur hS hunit F
  simpa only [F, Mω, add_assoc] using h

/-- **Schur solver for the dual frequency-limited observability Sylvester equation**: given a
unitary Schur decomposition $\hat A = Q S Q^\mathrm{H}$ with $S$ upper triangular and invertible
adjoint shifted pencils $A^\mathrm{H} + S_{jj} E^\mathrm{H}$,
`semiGenSylvesterSchurSolve Aᴴ Eᴴ Q S (-(Cωᴴ * (Cᴴ * Chat)) - (Cᴴ * Chat) * Chatω)` solves
$$A^\mathrm{H} N_\omega + E^\mathrm{H} N_\omega \hat A
  - C_\omega^\mathrm{H} C^\mathrm{H} \hat C - C^\mathrm{H} \hat C \hat C_\omega = 0.$$ -/
theorem freqLimitedObsSylvester_schur_solve {m : Type*} [Fintype m]
    (E A : Matrix n₁ n₁ R) (C : Matrix m n₁ R) (Chat : Matrix m (Fin r) R)
    (Cω : Matrix n₁ n₁ R) (Chatω : Matrix (Fin r) (Fin r) R)
    {Ahat Q S : Matrix (Fin r) (Fin r) R} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hSchur : Ahat = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hunit : ∀ j : Fin r, IsUnit (Aᴴ + S j j • Eᴴ)) :
    let F := -(Cωᴴ * (Cᴴ * Chat)) - (Cᴴ * Chat) * Chatω
    let Nω := semiGenSylvesterSchurSolve Aᴴ Eᴴ Q S F
    Aᴴ * Nω + Eᴴ * Nω * Ahat - Cωᴴ * (Cᴴ * Chat) - (Cᴴ * Chat) * Chatω = 0 := by
  intro F Nω
  have h := semiGenSylvesterSchurSolve_spec Aᴴ Eᴴ hQQ hQ'Q hSchur hS hunit F
  have heq : Aᴴ * Nω + Eᴴ * Nω * Ahat - Cωᴴ * (Cᴴ * Chat) - (Cᴴ * Chat) * Chatω =
      Aᴴ * Nω + Eᴴ * Nω * Ahat + F := by
    simp only [F, sub_eq_add_neg, add_assoc]
  rw [heq]
  exact h

end GeneralizedSchurSylvester

/-! ### 2. Sparse Saddle-Point and Frequency-Limited Index-1 Solvers -/

section SparseSylvesterSolvers

variable {n₁ n₂ : Type*} {r : ℕ} {R : Type*}
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [CommRing R]

/-- **Sparse saddle-point triangular column solver**: computes column `j : Fin r` of $\tilde X$ for
an upper-triangular Schur factor $S$ by solving the sparse $(n_1 + n_2) \times (n_1 + n_2)$
saddle-point linear equation
$$\begin{bmatrix} J_1 + S_{jj} E_1 & J_2 \\ J_3 & J_4 \end{bmatrix}
  \begin{bmatrix} \tilde X_j \\ \Gamma \end{bmatrix}
  = \begin{bmatrix} -\tilde F_j - E_1 \sum_{i < j} S_{ij} \tilde X_i \\ 0 \end{bmatrix}$$
and extracting the differential component $\tilde X_j$, without forming the dense Schur complement
$A = J_1 - J_2 J_4^{-1} J_3$. -/
noncomputable def index1SylvesterTriCol (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R)
    (S : Matrix (Fin r) (Fin r) R) (F : Matrix n₁ (Fin r) R) : (j : Fin r) → (n₁ → R)
  | j =>
    let rhs : n₁ → R :=
      -F.col j - E₁ *ᵥ ∑ i ∈ (Finset.univ.filter (fun i : Fin r ↦ i < j)).attach,
        S i.1 j • index1SylvesterTriCol E₁ J₁ J₂ J₃ J₄ S F i.1
    fun k ↦ ((index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ (S j j))⁻¹ *ᵥ Sum.elim rhs 0) (Sum.inl k)
termination_by j => j.val
decreasing_by
  exact (Finset.mem_filter.mp i.2).2

/-- Definitional recurrence equation for `index1SylvesterTriCol`. -/
theorem index1SylvesterTriCol_eq (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R)
    (S : Matrix (Fin r) (Fin r) R) (F : Matrix n₁ (Fin r) R) (j : Fin r) :
    index1SylvesterTriCol E₁ J₁ J₂ J₃ J₄ S F j =
      fun k ↦ ((index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ (S j j))⁻¹ *ᵥ
        Sum.elim (-F.col j - E₁ *ᵥ ∑ i : Fin r with i < j,
          S i j • index1SylvesterTriCol E₁ J₁ J₂ J₃ J₄ S F i) 0) (Sum.inl k) := by
  rw [index1SylvesterTriCol]
  funext k
  congr 4
  exact Finset.sum_attach _ (fun i : Fin r ↦ S i j • index1SylvesterTriCol E₁ J₁ J₂ J₃ J₄ S F i)

/-- Matrix assembled from the sparse saddle-point column solver `index1SylvesterTriCol`. -/
noncomputable def index1SylvesterTriSolve (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R)
    (S : Matrix (Fin r) (Fin r) R) (F : Matrix n₁ (Fin r) R) : Matrix n₁ (Fin r) R :=
  Matrix.of fun k j ↦ index1SylvesterTriCol E₁ J₁ J₂ J₃ J₄ S F j k

/-- Definitional expansion of `index1SylvesterTriSolve`. -/
theorem index1SylvesterTriSolve_def (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R)
    (S : Matrix (Fin r) (Fin r) R) (F : Matrix n₁ (Fin r) R) :
    index1SylvesterTriSolve E₁ J₁ J₂ J₃ J₄ S F =
      Matrix.of fun k j ↦ index1SylvesterTriCol E₁ J₁ J₂ J₃ J₄ S F j k :=
  rfl

@[simp, grind =]
theorem col_index1SylvesterTriSolve (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R)
    (S : Matrix (Fin r) (Fin r) R) (F : Matrix n₁ (Fin r) R) (j : Fin r) :
    (index1SylvesterTriSolve E₁ J₁ J₂ J₃ J₄ S F).col j =
      index1SylvesterTriCol E₁ J₁ J₂ J₃ J₄ S F j :=
  rfl

@[simp, grind =]
theorem index1SylvesterTriSolve_apply (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R)
    (S : Matrix (Fin r) (Fin r) R) (F : Matrix n₁ (Fin r) R) (k : n₁) (j : Fin r) :
    index1SylvesterTriSolve E₁ J₁ J₂ J₃ J₄ S F k j =
      index1SylvesterTriCol E₁ J₁ J₂ J₃ J₄ S F j k :=
  rfl

/-- **Exact equivalence of the sparse saddle-point triangular loop and the dense Schur-complement
triangular loop**: whenever $J_4$ and every shifted Schur-complement matrix
$(J_1 - J_2 J_4^{-1} J_3) + S_{jj} E_1$ are invertible, `index1SylvesterTriSolve` produces the
exact same matrix as `Matrix.semiGenSylvesterTriSolve (J₁ - J₂ * J₄⁻¹ * J₃) E₁ S F`. -/
theorem index1SylvesterTriSolve_eq_dense (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) {J₄ : Matrix n₂ n₂ R} (hJ₄ : IsUnit J₄)
    (S : Matrix (Fin r) (Fin r) R)
    (hshift : ∀ j : Fin r, IsUnit ((J₁ - J₂ * J₄⁻¹ * J₃) + S j j • E₁))
    (F : Matrix n₁ (Fin r) R) :
    index1SylvesterTriSolve E₁ J₁ J₂ J₃ J₄ S F =
      semiGenSylvesterTriSolve (J₁ - J₂ * J₄⁻¹ * J₃) E₁ S F := by
  have hcol : ∀ m : ℕ, ∀ (hm : m < r),
      index1SylvesterTriCol E₁ J₁ J₂ J₃ J₄ S F ⟨m, hm⟩ =
        semiGenSylvesterTriCol (J₁ - J₂ * J₄⁻¹ * J₃) E₁ S F ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let j : Fin r := ⟨m, hm⟩
      rw [index1SylvesterTriCol_eq, semiGenSylvesterTriCol_eq]
      have hsum : (∑ i : Fin r with i < j, S i j • index1SylvesterTriCol E₁ J₁ J₂ J₃ J₄ S F i) =
          ∑ i : Fin r with i < j,
            S i j • semiGenSylvesterTriCol (J₁ - J₂ * J₄⁻¹ * J₃) E₁ S F i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hilt : i.val < m := (Finset.mem_filter.mp hi).2
        simpa using congrArg (S i j • ·) (ih i.val hilt i.isLt)
      rw [hsum]
      exact inv_index1SaddleMatrix_mulVec_inl E₁ J₁ J₂ J₃ hJ₄ (S j j) (hshift j) _
  ext k j
  exact congrFun (hcol j.val j.isLt) k

/-- **Sparse saddle-point Schur--Sylvester solver for structured index-1 realizations**: given a
unitary Schur decomposition $M = Q S Q^\mathrm{H}$, solves the sparse saddle-point triangular loop
on $F Q$ and recovers $X = \tilde X Q^\mathrm{H}$. -/
noncomputable def index1SylvesterSchurSolve [StarRing R] (E₁ J₁ : Matrix n₁ n₁ R)
    (J₂ : Matrix n₁ n₂ R) (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R)
    (Q S : Matrix (Fin r) (Fin r) R) (F : Matrix n₁ (Fin r) R) : Matrix n₁ (Fin r) R :=
  index1SylvesterTriSolve E₁ J₁ J₂ J₃ J₄ S (F * Q) * Qᴴ

/-- Definitional expansion of `index1SylvesterSchurSolve`. -/
theorem index1SylvesterSchurSolve_def [StarRing R] (E₁ J₁ : Matrix n₁ n₁ R)
    (J₂ : Matrix n₁ n₂ R) (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R)
    (Q S : Matrix (Fin r) (Fin r) R) (F : Matrix n₁ (Fin r) R) :
    index1SylvesterSchurSolve E₁ J₁ J₂ J₃ J₄ Q S F =
      index1SylvesterTriSolve E₁ J₁ J₂ J₃ J₄ S (F * Q) * Qᴴ :=
  rfl

/-- **Exact equivalence of the sparse saddle-point Schur solver and the dense Schur-complement
Schur solver** whenever $J_4$ and every shifted Schur-complement matrix
$(J_1 - J_2 J_4^{-1} J_3) + S_{jj} E_1$ are invertible. -/
theorem index1SylvesterSchurSolve_eq_dense [StarRing R] (E₁ J₁ : Matrix n₁ n₁ R)
    (J₂ : Matrix n₁ n₂ R) (J₃ : Matrix n₂ n₁ R) {J₄ : Matrix n₂ n₂ R} (hJ₄ : IsUnit J₄)
    (Q S : Matrix (Fin r) (Fin r) R)
    (hshift : ∀ j : Fin r, IsUnit ((J₁ - J₂ * J₄⁻¹ * J₃) + S j j • E₁))
    (F : Matrix n₁ (Fin r) R) :
    index1SylvesterSchurSolve E₁ J₁ J₂ J₃ J₄ Q S F =
      semiGenSylvesterSchurSolve (J₁ - J₂ * J₄⁻¹ * J₃) E₁ Q S F := by
  rw [index1SylvesterSchurSolve_def, semiGenSylvesterSchurSolve_def,
    index1SylvesterTriSolve_eq_dense E₁ J₁ J₂ J₃ hJ₄ S hshift (F * Q)]

/-- **Correctness of the sparse saddle-point Schur--Sylvester solver**: given a unitary Schur
factorization $M = Q S Q^\mathrm{H}$ with $S$ upper triangular, invertible $J_4$, and invertible
shifted Schur complements $A + S_{jj} E_1$ (equivalently invertible saddle-point matrices
`index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ (S j j)`), `index1SylvesterSchurSolve` solves the
Schur-eliminated semi-generalized Sylvester equation $A X + E_1 X M + F = 0$ with
$A = J_1 - J_2 J_4^{-1} J_3$. -/
theorem index1SylvesterSchurSolve_spec [StarRing R] (E₁ J₁ : Matrix n₁ n₁ R)
    (J₂ : Matrix n₁ n₂ R) (J₃ : Matrix n₂ n₁ R) {J₄ : Matrix n₂ n₂ R} (hJ₄ : IsUnit J₄)
    {M Q S : Matrix (Fin r) (Fin r) R} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hM : M = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hshift : ∀ j : Fin r, IsUnit ((J₁ - J₂ * J₄⁻¹ * J₃) + S j j • E₁))
    (F : Matrix n₁ (Fin r) R) :
    let A := J₁ - J₂ * J₄⁻¹ * J₃
    let X := index1SylvesterSchurSolve E₁ J₁ J₂ J₃ J₄ Q S F
    A * X + E₁ * X * M + F = 0 := by
  intro A X
  have hX : X = semiGenSylvesterSchurSolve A E₁ Q S F :=
    index1SylvesterSchurSolve_eq_dense E₁ J₁ J₂ J₃ hJ₄ Q S hshift F
  rw [hX]
  exact semiGenSylvesterSchurSolve_spec A E₁ hQQ hQ'Q hM hS hshift F

/-- **Uniqueness of the sparse saddle-point Schur--Sylvester solver**: under a unitary Schur
decomposition $M = Q S Q^\mathrm{H}$ with $S$ upper triangular, invertible $J_4$, and invertible
shifted Schur complements $(J_1 - J_2 J_4^{-1} J_3) + S_{jj} E_1$, any solution of
$(J_1 - J_2 J_4^{-1} J_3) X + E_1 X M + F = 0$ equals `index1SylvesterSchurSolve`. -/
theorem eq_index1SylvesterSchurSolve_of_eq_zero [StarRing R] (E₁ J₁ : Matrix n₁ n₁ R)
    (J₂ : Matrix n₁ n₂ R) (J₃ : Matrix n₂ n₁ R) {J₄ : Matrix n₂ n₂ R} (hJ₄ : IsUnit J₄)
    {M Q S : Matrix (Fin r) (Fin r) R} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hM : M = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hshift : ∀ j : Fin r, IsUnit ((J₁ - J₂ * J₄⁻¹ * J₃) + S j j • E₁))
    {X F : Matrix n₁ (Fin r) R}
    (hX : (J₁ - J₂ * J₄⁻¹ * J₃) * X + E₁ * X * M + F = 0) :
    X = index1SylvesterSchurSolve E₁ J₁ J₂ J₃ J₄ Q S F := by
  rw [index1SylvesterSchurSolve_eq_dense E₁ J₁ J₂ J₃ hJ₄ Q S hshift F]
  exact eq_semiGenSylvesterSchurSolve_of_eq_zero _ E₁ hQQ hQ'Q hM hS hshift hX

end SparseSylvesterSolvers

private lemma toGenRealization_A_conjTranspose {n₁ n₂ p m : Type*}
    [Fintype n₂] [DecidableEq n₂] (sys : Index1Realization n₁ n₂ p m ℂ) :
    sys.toGenRealization.Aᴴ = sys.J₁ᴴ - sys.J₃ᴴ * (sys.J₄ᴴ)⁻¹ * sys.J₂ᴴ := by
  rw [Index1Realization.toGenRealization_A, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]

section FreqLimitedIndex1Solvers

variable {n₁ n₂ p m : Type*} {r : ℕ}
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- **Sparse frequency-limited controllability Schur solver for structured index-1 realizations**:
forms the eliminated input matrix $B = B_1 - J_2 J_4^{-1} B_2$, the left frequency-limited filter
matrices $B_\omega$ and $\hat B_\omega$ on $[\omega_1, \omega_2]$, and the right-hand side
$F = B_\omega B \hat B^\mathrm{H} + B \hat B^\mathrm{H} \hat B_\omega^\mathrm{H}$, then solves the
Sylvester equation via `index1SylvesterSchurSolve` without forming the dense state matrix
$A = J_1 - J_2 J_4^{-1} J_3$ in the linear solves. -/
noncomputable def index1FreqLimitedCtrlSchurSolve [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℂ)
    (Ahat : Matrix (Fin r) (Fin r) ℂ) (Bhat : Matrix (Fin r) p ℂ)
    (Q S : Matrix (Fin r) (Fin r) ℂ) (ω₁ ω₂ : ℝ) : Matrix n₁ (Fin r) ℂ :=
  let B := sys.B₁ - sys.J₂ * sys.J₄⁻¹ * sys.B₂
  let Bω := freqLimitedFilterLeft sys.E₁ (sys.J₁ - sys.J₂ * sys.J₄⁻¹ * sys.J₃) ω₁ ω₂
  let Bhatω := freqLimitedFilterLeft 1 Ahat ω₁ ω₂
  let F := Bω * (B * Bhatᴴ) + (B * Bhatᴴ) * Bhatωᴴ
  index1SylvesterSchurSolve sys.E₁ sys.J₁ sys.J₂ sys.J₃ sys.J₄ Q S F

/-- Definitional expansion of `index1FreqLimitedCtrlSchurSolve`. -/
theorem index1FreqLimitedCtrlSchurSolve_def [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℂ)
    (Ahat : Matrix (Fin r) (Fin r) ℂ) (Bhat : Matrix (Fin r) p ℂ)
    (Q S : Matrix (Fin r) (Fin r) ℂ) (ω₁ ω₂ : ℝ) :
    index1FreqLimitedCtrlSchurSolve sys Ahat Bhat Q S ω₁ ω₂ =
      let B := sys.B₁ - sys.J₂ * sys.J₄⁻¹ * sys.B₂
      let Bω := freqLimitedFilterLeft sys.E₁ (sys.J₁ - sys.J₂ * sys.J₄⁻¹ * sys.J₃) ω₁ ω₂
      let Bhatω := freqLimitedFilterLeft 1 Ahat ω₁ ω₂
      let F := Bω * (B * Bhatᴴ) + (B * Bhatᴴ) * Bhatωᴴ
      index1SylvesterSchurSolve sys.E₁ sys.J₁ sys.J₂ sys.J₃ sys.J₄ Q S F :=
  rfl

/-- **Equivalence of `index1FreqLimitedCtrlSchurSolve` with the dense Schur solver applied to
`sys.toGenRealization`** whenever $J_4$ and every shifted pencil $A + S_{jj} E$ of
`sys.toGenRealization` are invertible. -/
theorem index1FreqLimitedCtrlSchurSolve_eq_dense [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℂ) (hJ₄ : IsUnit sys.J₄)
    (Ahat : Matrix (Fin r) (Fin r) ℂ) (Bhat : Matrix (Fin r) p ℂ)
    (Q S : Matrix (Fin r) (Fin r) ℂ)
    (hshift : ∀ j : Fin r, IsUnit (sys.toGenRealization.A + S j j • sys.toGenRealization.E))
    (ω₁ ω₂ : ℝ) :
    let g := sys.toGenRealization
    let Bω := freqLimitedFilterLeft g.E g.A ω₁ ω₂
    let Bhatω := freqLimitedFilterLeft 1 Ahat ω₁ ω₂
    index1FreqLimitedCtrlSchurSolve sys Ahat Bhat Q S ω₁ ω₂ =
      semiGenSylvesterSchurSolve g.A g.E Q S (Bω * (g.B * Bhatᴴ) + (g.B * Bhatᴴ) * Bhatωᴴ) := by
  intro g Bω Bhatω
  rw [index1FreqLimitedCtrlSchurSolve_def]
  exact index1SylvesterSchurSolve_eq_dense sys.E₁ sys.J₁ sys.J₂ sys.J₃ hJ₄ Q S hshift
    (Bω * (g.B * Bhatᴴ) + (g.B * Bhatᴴ) * Bhatωᴴ)

/-- **Correctness of `index1FreqLimitedCtrlSchurSolve`**: given a unitary Schur decomposition
$\hat A^\mathrm{H} = Q S Q^\mathrm{H}$ with $S$ upper triangular, invertible $J_4$, and invertible
shifted pencils $A + S_{jj} E$ of `g := sys.toGenRealization`,
`index1FreqLimitedCtrlSchurSolve` solves the frequency-limited controllability Sylvester equation
$$g.A M_\omega + g.E M_\omega \hat A^\mathrm{H}
  + B_\omega g.B \hat B^\mathrm{H} + g.B \hat B^\mathrm{H} \hat B_\omega^\mathrm{H} = 0.$$ -/
theorem index1FreqLimitedCtrlSchurSolve_spec [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℂ) (hJ₄ : IsUnit sys.J₄)
    {Ahat : Matrix (Fin r) (Fin r) ℂ} (Bhat : Matrix (Fin r) p ℂ)
    {Q S : Matrix (Fin r) (Fin r) ℂ} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hSchur : Ahatᴴ = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hshift : ∀ j : Fin r, IsUnit (sys.toGenRealization.A + S j j • sys.toGenRealization.E))
    (ω₁ ω₂ : ℝ) :
    let g := sys.toGenRealization
    let Bω := freqLimitedFilterLeft g.E g.A ω₁ ω₂
    let Bhatω := freqLimitedFilterLeft 1 Ahat ω₁ ω₂
    let Mω := index1FreqLimitedCtrlSchurSolve sys Ahat Bhat Q S ω₁ ω₂
    g.A * Mω + g.E * Mω * Ahatᴴ + Bω * (g.B * Bhatᴴ) + (g.B * Bhatᴴ) * Bhatωᴴ = 0 := by
  intro g Bω Bhatω Mω
  have hM : Mω =
      semiGenSylvesterSchurSolve g.A g.E Q S (Bω * (g.B * Bhatᴴ) + (g.B * Bhatᴴ) * Bhatωᴴ) :=
    index1FreqLimitedCtrlSchurSolve_eq_dense sys hJ₄ Ahat Bhat Q S hshift ω₁ ω₂
  rw [hM]
  exact freqLimitedCtrlSylvester_schur_solve g.E g.A g.B Bhat Bω Bhatω hQQ hQ'Q hSchur hS hshift

/-- **Uniqueness of `index1FreqLimitedCtrlSchurSolve`**: under a unitary Schur decomposition
$\hat A^\mathrm{H} = Q S Q^\mathrm{H}$ with $S$ upper triangular, invertible $J_4$, and invertible
shifted pencils $A + S_{jj} E$ of `sys.toGenRealization`, any matrix `X` solving the
frequency-limited controllability Sylvester equation of `sys.toGenRealization` equals
`index1FreqLimitedCtrlSchurSolve sys Ahat Bhat Q S ω₁ ω₂`. -/
theorem eq_index1FreqLimitedCtrlSchurSolve_of_eq_zero [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℂ) (hJ₄ : IsUnit sys.J₄)
    {Ahat : Matrix (Fin r) (Fin r) ℂ} (Bhat : Matrix (Fin r) p ℂ)
    {Q S : Matrix (Fin r) (Fin r) ℂ} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hSchur : Ahatᴴ = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hshift : ∀ j : Fin r, IsUnit (sys.toGenRealization.A + S j j • sys.toGenRealization.E))
    (ω₁ ω₂ : ℝ) {X : Matrix n₁ (Fin r) ℂ}
    (hX :
      let g := sys.toGenRealization
      let Bω := freqLimitedFilterLeft g.E g.A ω₁ ω₂
      let Bhatω := freqLimitedFilterLeft 1 Ahat ω₁ ω₂
      g.A * X + g.E * X * Ahatᴴ + Bω * (g.B * Bhatᴴ) + (g.B * Bhatᴴ) * Bhatωᴴ = 0) :
    X = index1FreqLimitedCtrlSchurSolve sys Ahat Bhat Q S ω₁ ω₂ := by
  rw [index1FreqLimitedCtrlSchurSolve_eq_dense sys hJ₄ Ahat Bhat Q S hshift ω₁ ω₂]
  have hX' : sys.toGenRealization.A * X + sys.toGenRealization.E * X * Ahatᴴ +
      (freqLimitedFilterLeft sys.toGenRealization.E sys.toGenRealization.A ω₁ ω₂ *
        (sys.toGenRealization.B * Bhatᴴ) +
        (sys.toGenRealization.B * Bhatᴴ) * (freqLimitedFilterLeft 1 Ahat ω₁ ω₂)ᴴ) = 0 := by
    simpa only [add_assoc] using hX
  exact eq_semiGenSylvesterSchurSolve_of_eq_zero _ _ hQQ hQ'Q hSchur hS hshift hX'

/-- **Dual sparse frequency-limited observability Schur solver for structured index-1
realizations**: forms the eliminated output matrix $C = C_1 - C_2 J_4^{-1} J_3$, the right
frequency-limited filter matrices $C_\omega$ and $\hat C_\omega$ on $[\omega_1, \omega_2]$, and
$F = -C_\omega^\mathrm{H} C^\mathrm{H} \hat C - C^\mathrm{H} \hat C \hat C_\omega$, then solves the
dual Sylvester equation via the adjoint sparse saddle-point blocks
$(E_1^\mathrm{H}, J_1^\mathrm{H}, J_3^\mathrm{H}, J_2^\mathrm{H}, J_4^\mathrm{H})$. -/
noncomputable def index1FreqLimitedObsSchurSolve [Fintype m]
    (sys : Index1Realization n₁ n₂ p m ℂ)
    (Ahat : Matrix (Fin r) (Fin r) ℂ) (Chat : Matrix m (Fin r) ℂ)
    (Q S : Matrix (Fin r) (Fin r) ℂ) (ω₁ ω₂ : ℝ) : Matrix n₁ (Fin r) ℂ :=
  let C := sys.C₁ - sys.C₂ * sys.J₄⁻¹ * sys.J₃
  let Cω := freqLimitedFilterRight sys.E₁ (sys.J₁ - sys.J₂ * sys.J₄⁻¹ * sys.J₃) ω₁ ω₂
  let Chatω := freqLimitedFilterRight 1 Ahat ω₁ ω₂
  let F := -(Cωᴴ * (Cᴴ * Chat)) - (Cᴴ * Chat) * Chatω
  index1SylvesterSchurSolve sys.E₁ᴴ sys.J₁ᴴ sys.J₃ᴴ sys.J₂ᴴ sys.J₄ᴴ Q S F

/-- Definitional expansion of `index1FreqLimitedObsSchurSolve`. -/
theorem index1FreqLimitedObsSchurSolve_def [Fintype m]
    (sys : Index1Realization n₁ n₂ p m ℂ)
    (Ahat : Matrix (Fin r) (Fin r) ℂ) (Chat : Matrix m (Fin r) ℂ)
    (Q S : Matrix (Fin r) (Fin r) ℂ) (ω₁ ω₂ : ℝ) :
    index1FreqLimitedObsSchurSolve sys Ahat Chat Q S ω₁ ω₂ =
      let C := sys.C₁ - sys.C₂ * sys.J₄⁻¹ * sys.J₃
      let Cω := freqLimitedFilterRight sys.E₁ (sys.J₁ - sys.J₂ * sys.J₄⁻¹ * sys.J₃) ω₁ ω₂
      let Chatω := freqLimitedFilterRight 1 Ahat ω₁ ω₂
      let F := -(Cωᴴ * (Cᴴ * Chat)) - (Cᴴ * Chat) * Chatω
      index1SylvesterSchurSolve sys.E₁ᴴ sys.J₁ᴴ sys.J₃ᴴ sys.J₂ᴴ sys.J₄ᴴ Q S F :=
  rfl

/-- **Equivalence of `index1FreqLimitedObsSchurSolve` with the dense Schur solver applied to
`sys.toGenRealization`** whenever $J_4$ and every adjoint shifted pencil
$A^\mathrm{H} + S_{jj} E^\mathrm{H}$ of `sys.toGenRealization` are invertible. -/
theorem index1FreqLimitedObsSchurSolve_eq_dense [Fintype m]
    (sys : Index1Realization n₁ n₂ p m ℂ) (hJ₄ : IsUnit sys.J₄)
    (Ahat : Matrix (Fin r) (Fin r) ℂ) (Chat : Matrix m (Fin r) ℂ)
    (Q S : Matrix (Fin r) (Fin r) ℂ)
    (hshift : ∀ j : Fin r, IsUnit (sys.toGenRealization.Aᴴ + S j j • sys.toGenRealization.Eᴴ))
    (ω₁ ω₂ : ℝ) :
    let g := sys.toGenRealization
    let Cω := freqLimitedFilterRight g.E g.A ω₁ ω₂
    let Chatω := freqLimitedFilterRight 1 Ahat ω₁ ω₂
    index1FreqLimitedObsSchurSolve sys Ahat Chat Q S ω₁ ω₂ =
      semiGenSylvesterSchurSolve g.Aᴴ g.Eᴴ Q S
        (-(Cωᴴ * (g.Cᴴ * Chat)) - (g.Cᴴ * Chat) * Chatω) := by
  intro g Cω Chatω
  have hJ₄_conj : IsUnit sys.J₄ᴴ := by
    rw [isUnit_iff_isUnit_det, det_conjTranspose]
    exact ((isUnit_iff_isUnit_det sys.J₄).mp hJ₄).star
  have hA_conj : g.Aᴴ = sys.J₁ᴴ - sys.J₃ᴴ * (sys.J₄ᴴ)⁻¹ * sys.J₂ᴴ :=
    toGenRealization_A_conjTranspose sys
  have hshift' : ∀ j : Fin r,
      IsUnit ((sys.J₁ᴴ - sys.J₃ᴴ * (sys.J₄ᴴ)⁻¹ * sys.J₂ᴴ) + S j j • sys.E₁ᴴ) := by
    intro j
    simpa only [← hA_conj, Index1Realization.toGenRealization_E] using hshift j
  rw [index1FreqLimitedObsSchurSolve_def, hA_conj]
  exact index1SylvesterSchurSolve_eq_dense sys.E₁ᴴ sys.J₁ᴴ sys.J₃ᴴ sys.J₂ᴴ hJ₄_conj Q S hshift'
    (-(Cωᴴ * (g.Cᴴ * Chat)) - (g.Cᴴ * Chat) * Chatω)

/-- **Correctness of `index1FreqLimitedObsSchurSolve`**: given a unitary Schur decomposition
$\hat A = Q S Q^\mathrm{H}$ with $S$ upper triangular, invertible $J_4$, and invertible adjoint
shifted pencils $A^\mathrm{H} + S_{jj} E^\mathrm{H}$ of `g := sys.toGenRealization`,
`index1FreqLimitedObsSchurSolve` solves the frequency-limited observability Sylvester equation
$$g.A^\mathrm{H} N_\omega + g.E^\mathrm{H} N_\omega \hat A
  - C_\omega^\mathrm{H} g.C^\mathrm{H} \hat C - g.C^\mathrm{H} \hat C \hat C_\omega = 0.$$ -/
theorem index1FreqLimitedObsSchurSolve_spec [Fintype m]
    (sys : Index1Realization n₁ n₂ p m ℂ) (hJ₄ : IsUnit sys.J₄)
    {Ahat : Matrix (Fin r) (Fin r) ℂ} (Chat : Matrix m (Fin r) ℂ)
    {Q S : Matrix (Fin r) (Fin r) ℂ} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hSchur : Ahat = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hshift : ∀ j : Fin r, IsUnit (sys.toGenRealization.Aᴴ + S j j • sys.toGenRealization.Eᴴ))
    (ω₁ ω₂ : ℝ) :
    let g := sys.toGenRealization
    let Cω := freqLimitedFilterRight g.E g.A ω₁ ω₂
    let Chatω := freqLimitedFilterRight 1 Ahat ω₁ ω₂
    let Nω := index1FreqLimitedObsSchurSolve sys Ahat Chat Q S ω₁ ω₂
    g.Aᴴ * Nω + g.Eᴴ * Nω * Ahat - Cωᴴ * (g.Cᴴ * Chat) - (g.Cᴴ * Chat) * Chatω = 0 := by
  intro g Cω Chatω Nω
  have hN : Nω =
      semiGenSylvesterSchurSolve g.Aᴴ g.Eᴴ Q S
        (-(Cωᴴ * (g.Cᴴ * Chat)) - (g.Cᴴ * Chat) * Chatω) :=
    index1FreqLimitedObsSchurSolve_eq_dense sys hJ₄ Ahat Chat Q S hshift ω₁ ω₂
  rw [hN]
  exact freqLimitedObsSylvester_schur_solve g.E g.A g.C Chat Cω Chatω hQQ hQ'Q hSchur hS hshift

/-- **Uniqueness of `index1FreqLimitedObsSchurSolve`**: under a unitary Schur decomposition
$\hat A = Q S Q^\mathrm{H}$ with $S$ upper triangular, invertible $J_4$, and invertible adjoint
shifted pencils $A^\mathrm{H} + S_{jj} E^\mathrm{H}$ of `sys.toGenRealization`, any matrix `X`
solving the frequency-limited observability Sylvester equation of `sys.toGenRealization` equals
`index1FreqLimitedObsSchurSolve sys Ahat Chat Q S ω₁ ω₂`. -/
theorem eq_index1FreqLimitedObsSchurSolve_of_eq_zero [Fintype m]
    (sys : Index1Realization n₁ n₂ p m ℂ) (hJ₄ : IsUnit sys.J₄)
    {Ahat : Matrix (Fin r) (Fin r) ℂ} (Chat : Matrix m (Fin r) ℂ)
    {Q S : Matrix (Fin r) (Fin r) ℂ} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hSchur : Ahat = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hshift : ∀ j : Fin r, IsUnit (sys.toGenRealization.Aᴴ + S j j • sys.toGenRealization.Eᴴ))
    (ω₁ ω₂ : ℝ) {X : Matrix n₁ (Fin r) ℂ}
    (hX :
      let g := sys.toGenRealization
      let Cω := freqLimitedFilterRight g.E g.A ω₁ ω₂
      let Chatω := freqLimitedFilterRight 1 Ahat ω₁ ω₂
      g.Aᴴ * X + g.Eᴴ * X * Ahat - Cωᴴ * (g.Cᴴ * Chat) - (g.Cᴴ * Chat) * Chatω = 0) :
    X = index1FreqLimitedObsSchurSolve sys Ahat Chat Q S ω₁ ω₂ := by
  rw [index1FreqLimitedObsSchurSolve_eq_dense sys hJ₄ Ahat Chat Q S hshift ω₁ ω₂]
  have hX' : sys.toGenRealization.Aᴴ * X + sys.toGenRealization.Eᴴ * X * Ahat +
      (-((freqLimitedFilterRight sys.toGenRealization.E sys.toGenRealization.A ω₁ ω₂)ᴴ *
          (sys.toGenRealization.Cᴴ * Chat)) -
        (sys.toGenRealization.Cᴴ * Chat) * freqLimitedFilterRight 1 Ahat ω₁ ω₂) = 0 := by
    simpa only [sub_eq_add_neg, add_assoc] using hX
  exact eq_semiGenSylvesterSchurSolve_of_eq_zero _ _ hQQ hQ'Q hSchur hS hshift hX'

end FreqLimitedIndex1Solvers

end Papers.arxiv_2101_04566
