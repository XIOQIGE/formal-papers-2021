module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Towards a Singular Value
   Decomposition and spectral theory for all rings", arXiv:2112.10247,
   https://arxiv.org/abs/2112.10247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.LocalRing.Defs
public import Papers.arxiv_2112_10247.FreeMonoids
public import Papers.arxiv_2112_10247.StarRings
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.KrullSchmidt.Multiplicity
import TauCeti.RingTheory.Length

/-!
# Theorem 1 (Disproof and Repair), Theorem 2, and Meta-Conjectures (`arXiv:2112.10247`)

This module formalizes Theorems 1 and 2 and the Section 5 meta-conjectures of Ran Gutin,
*"Towards a Singular Value Decomposition and spectral theory for all rings"*
(`arXiv:2112.10247v1`, `svds_via_monoids.tex`):

1. **Theorem 1 — Disproof of the literal Artinian-ring claim (`svds_via_monoids.tex:295-296`)**:
   - `ZMod 2 × ZMod 2` is a commutative Artinian ring for which `SqBar (ZMod 2 × ZMod 2)` is not a
     free abelian monoid (`isArtinianRing_zmod2_prod`,
     `not_isFreeAbelianMonoid_sqBar_zmod2_prod`).
   - `Matrix (Fin 2) (Fin 2) ℝ` is a simple Artinian finite-dimensional real algebra for which
     `SqBar (Matrix (Fin 2) (Fin 2) ℝ)` is not a free abelian monoid
     (`not_isFreeAbelianMonoid_sqBar_matrix_two_real`).
   - Together these refute the literal statement of Theorem 1 (`theorem_1_disproof`).
2. **Theorem 1 — Sharp repair via Krull–Schmidt (`svds_via_monoids.tex:295-305`)**:
   - For any Artinian ring `R` with invariant basis number over which every direct summand of
     `Fin n → R` is free (`isFreeAbelianMonoid_sqBar_of_isArtinianRing_of_proj_free`), `SqBar R`
     is a free abelian monoid.
   - Corollaries for commutative Artinian local rings
     (`isFreeAbelianMonoid_sqBar_of_commArtinianLocal`), division rings
     (`isFreeAbelianMonoid_sqBar_of_divisionRing`), the real dual numbers `DualNumber ℝ`
     (`isFreeAbelianMonoid_sqBar_dualNumber_real`), and the real quaternions `Quaternion ℝ`
     (`isFreeAbelianMonoid_sqBar_quaternion_real`).
3. **Theorem 2 and naturality remark (`svds_via_monoids.tex:306-343`)**:
   - Witness that `Prod.swap` fails to be an anti-homomorphism on `M₂(ℝ) × M₂(ℝ)`
     (`not_star_mul_swap_matrix_two`).
   - The non-commutative isomorphism `HermBar (SwapOpProd R) ≃+ SqBar R` for every ring `R`
     (`hermBarSwapOpProdEquivSqBar`) and its specialization `HermBar (SwapProd R) ≃+ SqBar R` for
     every commutative ring `R` (`hermBarSwapProdEquivSqBar`), together with naturality in `R`
     (`theorem_2_naturality_general`, `theorem_2_naturality_comm`).
4. **Section 5 meta-conjectures (`svds_via_monoids.tex:498-519`)**:
   - Definitions `MetaConjecture1` and `MetaConjecture2`, with explicit counterexamples over
     `TrivialStar (ℝ × ℝ)` (`not_metaConjecture1_real_prod_trivialStar`,
     `not_metaConjecture2_real_prod_trivialStar`).

## Main declarations

- `Papers.arxiv_2112_10247.isArtinianRing_zmod2_prod`,
  `Papers.arxiv_2112_10247.not_isFreeAbelianMonoid_sqBar_zmod2_prod`,
  `Papers.arxiv_2112_10247.not_isFreeAbelianMonoid_sqBar_matrix_two_real`,
  `Papers.arxiv_2112_10247.theorem_1_disproof`
- `Papers.arxiv_2112_10247.isFreeAbelianMonoid_sqBar_of_isArtinianRing_of_proj_free`,
  `Papers.arxiv_2112_10247.isFreeAbelianMonoid_sqBar_of_commArtinianLocal`,
  `Papers.arxiv_2112_10247.isFreeAbelianMonoid_sqBar_of_divisionRing`,
  `Papers.arxiv_2112_10247.isFreeAbelianMonoid_sqBar_dualNumber_real`,
  `Papers.arxiv_2112_10247.isFreeAbelianMonoid_sqBar_quaternion_real`
- `Papers.arxiv_2112_10247.not_star_mul_swap_matrix_two`,
  `Papers.arxiv_2112_10247.hermBarSwapOpProdEquivSqBar`,
  `Papers.arxiv_2112_10247.hermBarSwapProdEquivSqBar`,
  `Papers.arxiv_2112_10247.theorem_2_naturality_general`,
  `Papers.arxiv_2112_10247.theorem_2_naturality_comm`
- `Papers.arxiv_2112_10247.MetaConjecture1`,
  `Papers.arxiv_2112_10247.MetaConjecture2`,
  `Papers.arxiv_2112_10247.not_metaConjecture1_real_prod_trivialStar`,
  `Papers.arxiv_2112_10247.not_metaConjecture2_real_prod_trivialStar`

## Source correspondence

- §4, Theorem 1 (`svds_via_monoids.tex:295-305`): disproofs and sharp Krull–Schmidt repair.
- §4, Theorem 2 and Remark (`svds_via_monoids.tex:306-343`): `hermBarSwapProdEquivSqBar`,
  `hermBarSwapOpProdEquivSqBar`, `theorem_2_naturality_comm`, `theorem_2_naturality_general`.
- §5, Meta-conjectures 1–2 (`svds_via_monoids.tex:498-519`): `MetaConjecture1`,
  `MetaConjecture2`, `not_metaConjecture1_real_prod_trivialStar`,
  `not_metaConjecture2_real_prod_trivialStar`.

## Formalization notes

- Theorem 1 (`svds_via_monoids.tex:295-296`, `arXiv:2112.10247v1`): the literal claim that
  `SqBar R` is a free abelian monoid for every Artinian ring `R` is false for Artinian rings with
  non-free finitely generated projective modules (e.g. `ZMod 2 × ZMod 2` and `M₂(ℝ)`).
- Theorem 2 (`svds_via_monoids.tex:306-317`, `arXiv:2112.10247v1`): `swap(a, b) = (b, a)` on
  `R × R` is only an anti-involution when `R` is commutative; for non-commutative `R` the
  involution lives on `R × Rᵐᵒᵖ` (`SwapOpProd R`).
-/

public section

namespace Papers.arxiv_2112_10247

open Matrix Polynomial

universe u v

/-! ### 1. Shared Atom & Singleton Helpers -/

private lemma eq_or_eq_of_isAtom_add_eq {M : Type u} [AddCommMonoid M]
    (hM : IsFreeAbelianMonoid M) {x₁ x₂ y₁ y₂ : M}
    (hx₁ : IsAtom x₁) (hx₂ : IsAtom x₂) (hy₁ : IsAtom y₁) (hy₂ : IsAtom y₂)
    (heq : x₁ + x₂ = y₁ + y₂) : x₁ = y₁ ∨ x₁ = y₂ := by
  rcases hM with ⟨P, hP⟩
  have hPatoms := eq_atoms_of_isFreelyGeneratedBy hP
  let p₁ : P := ⟨x₁, hPatoms.symm ▸ hx₁⟩
  let p₂ : P := ⟨x₂, hPatoms.symm ▸ hx₂⟩
  let q₁ : P := ⟨y₁, hPatoms.symm ▸ hy₁⟩
  let q₂ : P := ⟨y₂, hPatoms.symm ▸ hy₂⟩
  have hval : freeAbelianEval P ({p₁} + {p₂}) = freeAbelianEval P ({q₁} + {q₂}) := by
    simpa [p₁, p₂, q₁, q₂, map_add] using heq
  have hms : ({p₁} + {p₂} : Multiset P) = {q₁} + {q₂} := hP.1 hval
  have hmem : p₁ ∈ ({q₁} + {q₂} : Multiset P) := by
    rw [← hms]
    simp
  simp only [Multiset.mem_add, Multiset.mem_singleton] at hmem
  exact hmem.imp (congrArg Subtype.val) (congrArg Subtype.val)

private lemma blockDiagMat_singleton_eq {R : Type u} [Zero R] (x y : R) :
    blockDiagMat (Matrix.of fun (_ _ : Fin 1) ↦ x) (Matrix.of fun (_ _ : Fin 1) ↦ y) =
      (![![x, 0], ![0, y]] : Matrix (Fin 2) (Fin 2) R) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact blockDiagMat_apply_castAdd_castAdd _ _ 0 0
  · exact blockDiagMat_apply_castAdd_natAdd _ _ 0 0
  · exact blockDiagMat_apply_natAdd_castAdd _ _ 0 0
  · exact blockDiagMat_apply_natAdd_natAdd _ _ 0 0

private lemma sq_eq_zero_of_dim_eq_zero {R : Type u} {A : Sq R}
    (h : A.dim = 0) : A = 0 := by
  refine Sq.ext h ?_
  ext i
  exact Fin.elim0 i

private lemma sqBar_isAtom_of_dim_one {R : Type u} [Semiring R] {A : Sq R}
    (h : A.dim = 1) : IsAtom A.toBar := by
  refine ⟨?_, ?_⟩
  · intro h0
    have hdim := congrArg (SqBar.dimHom R) h0
    simp [h] at hdim
  · intro a b hab
    refine Quotient.inductionOn₂ (s₁ := Sq.similarSetoid R) (s₂ := Sq.similarSetoid R) a b
      (fun B C hBC ↦ ?_) hab
    change A.toBar = B.toBar + C.toBar at hBC
    have hdim := congrArg (SqBar.dimHom R) hBC
    rw [map_add, SqBar.dimHom_toBar, SqBar.dimHom_toBar, SqBar.dimHom_toBar, h] at hdim
    have h0 : B.dim = 0 ∨ C.dim = 0 := by omega
    rcases h0 with hB | hC
    · left
      change B.toBar = 0
      rw [sq_eq_zero_of_dim_eq_zero hB, Sq.toBar_zero]
    · right
      change C.toBar = 0
      rw [sq_eq_zero_of_dim_eq_zero hC, Sq.toBar_zero]

private lemma sq_singleton_eq_of_similar_comm {R : Type u} [CommRing R] {x y : R}
    (h : (Sq.singleton x).toBar = (Sq.singleton y).toBar) : x = y := by
  rcases Sq.toBar_eq_iff.mp h with ⟨_, P, hmat⟩
  let Pv : Matrix (Fin 1) (Fin 1) R := P.val
  let Pi : Matrix (Fin 1) (Fin 1) R := P.inv
  have h00 : x = (Pv * (Matrix.of fun (_ _ : Fin 1) ↦ y) * Pi) 0 0 :=
    congrFun (congrFun hmat (0 : Fin 1)) (0 : Fin 1)
  have hpinv : (Pv * Pi) 0 0 = 1 :=
    congrFun (congrFun P.val_inv (0 : Fin 1)) (0 : Fin 1)
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one] at h00
  rw [Matrix.mul_apply, Fin.sum_univ_one] at hpinv
  calc
    x = Pv 0 0 * y * Pi 0 0 := h00
    _ = (Pv 0 0 * Pi 0 0) * y := by ring
    _ = 1 * y := by rw [hpinv]
    _ = y := one_mul y

private lemma herm_eq_zero_of_dim_eq_zero {R : Type u} [Semiring R] [StarRing R] {A : Herm R}
    (h : A.dim = 0) : A = 0 := by
  refine Herm.ext h ?_
  ext i
  exact Fin.elim0 i

private lemma hermBar_isAtom_of_dim_one {R : Type u} [Semiring R] [StarRing R] {A : Herm R}
    (h : A.dim = 1) : IsAtom A.toBar := by
  refine ⟨?_, ?_⟩
  · intro h0
    have hdim := congrArg (HermBar.dimHom R) h0
    simp [h] at hdim
  · intro a b hab
    refine Quotient.inductionOn₂ (s₁ := Herm.unitarySimSetoid R) (s₂ := Herm.unitarySimSetoid R)
      a b (fun B C hBC ↦ ?_) hab
    change A.toBar = B.toBar + C.toBar at hBC
    have hdim := congrArg (HermBar.dimHom R) hBC
    rw [map_add, HermBar.dimHom_toBar, HermBar.dimHom_toBar, HermBar.dimHom_toBar, h] at hdim
    have h0 : B.dim = 0 ∨ C.dim = 0 := by omega
    rcases h0 with hB | hC
    · left
      change B.toBar = 0
      rw [herm_eq_zero_of_dim_eq_zero hB, Herm.toBar_zero]
    · right
      change C.toBar = 0
      rw [herm_eq_zero_of_dim_eq_zero hC, Herm.toBar_zero]

private lemma mat_eq_zero_of_dims_eq_zero {R : Type u} {A : Mat R}
    (hr : A.rows = 0) (hc : A.cols = 0) : A = 0 := by
  refine Mat.ext hr hc ?_
  ext i
  exact Fin.elim0 i

private lemma matBar_isAtom_singleton_of_ne_zero {R : Type u} [Semiring R] [StarRing R]
    {x : R} (hx : x ≠ 0) : IsAtom (Mat.singleton x).toBar := by
  refine ⟨?_, ?_⟩
  · intro h0
    have hdim := congrArg (fun z ↦ (MatBar.dimsHom R z).1) h0
    simp at hdim
  · intro a b hab
    refine Quotient.inductionOn₂ (s₁ := Mat.unitaryEquivSetoid R) (s₂ := Mat.unitaryEquivSetoid R)
      a b (fun B C hBC ↦ ?_) hab
    change (Mat.singleton x).toBar = B.toBar + C.toBar at hBC
    have hdim := congrArg (MatBar.dimsHom R) hBC
    rw [map_add, MatBar.dimsHom_toBar, MatBar.dimsHom_toBar, MatBar.dimsHom_toBar,
      Prod.mk_add_mk, Mat.singleton_rows, Mat.singleton_cols, Prod.mk.injEq] at hdim
    rcases hdim with ⟨hrows, hcols⟩
    have hcases : (B.rows = 0 ∧ B.cols = 0) ∨ (C.rows = 0 ∧ C.cols = 0) ∨
        (B.rows = 1 ∧ B.cols = 0 ∧ C.rows = 0 ∧ C.cols = 1) ∨
        (B.rows = 0 ∧ B.cols = 1 ∧ C.rows = 1 ∧ C.cols = 0) := by omega
    rcases hcases with ⟨hBr, hBc⟩ | ⟨hCr, hCc⟩ | ⟨hBr, hBc, hCr, hCc⟩ | ⟨hBr, hBc, hCr, hCc⟩
    · left
      change B.toBar = 0
      rw [mat_eq_zero_of_dims_eq_zero hBr hBc, Mat.toBar_zero]
    · right
      change C.toBar = 0
      rw [mat_eq_zero_of_dims_eq_zero hCr hCc, Mat.toBar_zero]
    · exfalso
      have hBC_zero : (B + C).matrix = 0 := by
        apply Matrix.ext
        intro i j
        have hi_lt : i.1 < B.rows + C.rows := i.2
        have hj_lt : j.1 < B.cols + C.cols := j.2
        have hi : i = Fin.castAdd C.rows ⟨i.1, by omega⟩ := by ext; rfl
        have hj : j = Fin.natAdd B.cols ⟨j.1, by omega⟩ := by ext; simp [hBc]
        rw [Mat.add_matrix, hi, hj, blockDiagMat_apply_castAdd_natAdd]
        rfl
      rw [← Mat.toBar_add, Mat.toBar_eq_iff] at hBC
      rcases hBC with ⟨hr, hc, U, V, _, _, hmat⟩
      rw [hBC_zero, castMatrix_zero, Matrix.mul_zero, Matrix.zero_mul] at hmat
      exact hx (congrFun (congrFun hmat (0 : Fin 1)) (0 : Fin 1))
    · exfalso
      have hBC_zero : (B + C).matrix = 0 := by
        apply Matrix.ext
        intro i j
        have hi_lt : i.1 < B.rows + C.rows := i.2
        have hj_lt : j.1 < B.cols + C.cols := j.2
        have hi : i = Fin.natAdd B.rows ⟨i.1, by omega⟩ := by ext; simp [hBr]
        have hj : j = Fin.castAdd C.cols ⟨j.1, by omega⟩ := by ext; rfl
        rw [Mat.add_matrix, hi, hj, blockDiagMat_apply_natAdd_castAdd]
        rfl
      rw [← Mat.toBar_add, Mat.toBar_eq_iff] at hBC
      rcases hBC with ⟨hr, hc, U, V, _, _, hmat⟩
      rw [hBC_zero, castMatrix_zero, Matrix.mul_zero, Matrix.zero_mul] at hmat
      exact hx (congrFun (congrFun hmat (0 : Fin 1)) (0 : Fin 1))

/-! ### 2. Theorem 1 — Disproof of the Literal Claim (`svds_via_monoids.tex:295-296`) -/

/-- The finite commutative ring `ZMod 2 × ZMod 2` is Artinian. -/
theorem isArtinianRing_zmod2_prod : IsArtinianRing (ZMod 2 × ZMod 2) :=
  isArtinianRing_iff.mpr
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (TauCeti.isFiniteLength_of_tower (ZMod 2)
        (TauCeti.isFiniteLength_of_finite (ZMod 2) _))).2

/-- Disproof of Theorem 1 over `ZMod 2 × ZMod 2`: `SqBar (ZMod 2 × ZMod 2)` is not a free abelian
monoid because `[(0,0)] + [(1,1)] = [(0,1)] + [(1,0)]` among distinct dimension-`1` atoms. -/
theorem not_isFreeAbelianMonoid_sqBar_zmod2_prod :
    ¬ IsFreeAbelianMonoid (SqBar (ZMod 2 × ZMod 2)) := by
  intro hfree
  let a : ZMod 2 × ZMod 2 := (0, 0)
  let b : ZMod 2 × ZMod 2 := (1, 1)
  let c : ZMod 2 × ZMod 2 := (0, 1)
  let d : ZMod 2 × ZMod 2 := (1, 0)
  let Pmat : Matrix (Fin 2) (Fin 2) (ZMod 2 × ZMod 2) := ![![d, c], ![c, d]]
  have hPP : Pmat * Pmat = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  let P : (Matrix (Fin 2) (Fin 2) (ZMod 2 × ZMod 2))ˣ := ⟨Pmat, Pmat, hPP, hPP⟩
  have hsim : Sq.Similar (Sq.singleton a + Sq.singleton b) (Sq.singleton c + Sq.singleton d) := by
    refine ⟨rfl, P, ?_⟩
    change blockDiagMat (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b) =
      Pmat * castMatrix rfl rfl
        (blockDiagMat (Matrix.of fun (_ _ : Fin 1) ↦ c) (Matrix.of fun (_ _ : Fin 1) ↦ d)) * Pmat
    rw [castMatrix_rfl, blockDiagMat_singleton_eq, blockDiagMat_singleton_eq]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have heq : (Sq.singleton a).toBar + (Sq.singleton b).toBar =
      (Sq.singleton c).toBar + (Sq.singleton d).toBar := by
    rw [← Sq.toBar_add, ← Sq.toBar_add, Sq.toBar_eq_iff]
    exact hsim
  have hchoice := eq_or_eq_of_isAtom_add_eq hfree
    (sqBar_isAtom_of_dim_one (A := Sq.singleton a) rfl)
    (sqBar_isAtom_of_dim_one (A := Sq.singleton b) rfl)
    (sqBar_isAtom_of_dim_one (A := Sq.singleton c) rfl)
    (sqBar_isAtom_of_dim_one (A := Sq.singleton d) rfl)
    heq
  rcases hchoice with hac | had
  · have h := sq_singleton_eq_of_similar_comm hac
    have h2 : (0 : ZMod 2) = 1 := congrArg Prod.snd h
    exact zero_ne_one h2
  · have h := sq_singleton_eq_of_similar_comm had
    have h1 : (0 : ZMod 2) = 1 := congrArg Prod.fst h
    exact zero_ne_one h1

/-- Disproof of Theorem 1 over the simple Artinian real algebra `M₂(ℝ)`: `M₂(ℝ)` is Artinian, yet
`SqBar (M₂(ℝ))` is not a free abelian monoid because
`[diag(0,0)] + [diag(1,1)] = [diag(0,1)] + [diag(0,1)]` among dimension-`1` atoms. -/
theorem not_isFreeAbelianMonoid_sqBar_matrix_two_real :
    IsArtinianRing (Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ IsFreeAbelianMonoid (SqBar (Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨isArtinianRing_iff.mpr
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (TauCeti.isFiniteLength_of_tower ℝ (TauCeti.isFiniteLength_of_finite ℝ _))).2, ?_⟩
  intro hfree
  let e00 : Matrix (Fin 2) (Fin 2) ℝ := 0
  let e11 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let e01 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![0, 1]]
  let e10 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
  let e12 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
  let e21 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
  let Pmat : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) := ![![e10, e12], ![e21, e01]]
  have hPP : Pmat * Pmat = 1 := by
    apply Matrix.ext
    intro i j
    apply Matrix.ext
    intro r c
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
      simp [Pmat, e10, e12, e21, e01]
  let P : (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ))ˣ := ⟨Pmat, Pmat, hPP, hPP⟩
  have hsim :
      Sq.Similar (Sq.singleton e00 + Sq.singleton e11) (Sq.singleton e01 + Sq.singleton e01) := by
    refine ⟨rfl, P, ?_⟩
    let D₁ : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) := ![![e00, 0], ![0, e11]]
    let D₂ : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) := ![![e01, 0], ![0, e01]]
    let M₁ : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) := ![![0, 0], ![e21, e01]]
    have hP2 : Pmat * D₂ = M₁ := by
      apply Matrix.ext; intro i j; apply Matrix.ext; intro r c
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
        simp [Pmat, D₂, M₁, e01, e10, e12, e21]
    have hmul : D₁ = Pmat * D₂ * Pmat := by
      rw [hP2]
      apply Matrix.ext; intro i j; apply Matrix.ext; intro r c
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
        simp [D₁, M₁, Pmat, e00, e11, e01, e10, e12, e21]
    change blockDiagMat (Matrix.of fun (_ _ : Fin 1) ↦ e00) (Matrix.of fun (_ _ : Fin 1) ↦ e11) =
      Pmat * castMatrix rfl rfl
        (blockDiagMat (Matrix.of fun (_ _ : Fin 1) ↦ e01) (Matrix.of fun (_ _ : Fin 1) ↦ e01)) *
        Pmat
    rw [castMatrix_rfl, blockDiagMat_singleton_eq, blockDiagMat_singleton_eq]
    exact hmul
  have heq : (Sq.singleton e00).toBar + (Sq.singleton e11).toBar =
      (Sq.singleton e01).toBar + (Sq.singleton e01).toBar := by
    rw [← Sq.toBar_add, ← Sq.toBar_add, Sq.toBar_eq_iff]
    exact hsim
  have hpair := eq_of_isAtom_add_eq_double hfree
    (sqBar_isAtom_of_dim_one (A := Sq.singleton e00) rfl)
    (sqBar_isAtom_of_dim_one (A := Sq.singleton e11) rfl)
    (sqBar_isAtom_of_dim_one (A := Sq.singleton e01) rfl)
    heq
  rcases Sq.toBar_eq_iff.mp hpair.1 with ⟨_, Q, hmat⟩
  let Qv : Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℝ) := Q.val
  let Qi : Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℝ) := Q.inv
  have h00 : e00 = (Qv * (Matrix.of fun (_ _ : Fin 1) ↦ e01) * Qi) 0 0 :=
    congrFun (congrFun hmat (0 : Fin 1)) (0 : Fin 1)
  have hqL : (Qi * Qv) 0 0 = 1 :=
    congrFun (congrFun Q.inv_val (0 : Fin 1)) (0 : Fin 1)
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one] at h00
  simp only [Matrix.of_apply] at h00
  rw [Matrix.mul_apply, Fin.sum_univ_one] at hqL
  have hzero : e01 = 0 := by
    calc
      e01 = (Qi 0 0 * Qv 0 0) * e01 * (Qi 0 0 * Qv 0 0) := by
        rw [hqL, Matrix.one_mul, Matrix.mul_one]
      _ = Qi 0 0 * (Qv 0 0 * e01 * Qi 0 0) * Qv 0 0 := by
        simp only [Matrix.mul_assoc]
      _ = Qi 0 0 * e00 * Qv 0 0 := by rw [← h00]
      _ = 0 := by simp [e00]
  have h11 : (1 : ℝ) = 0 := by
    have h := congrFun (congrFun hzero 1) 1
    simp [e01] at h
  exact one_ne_zero h11

/-- Literal refutation of Theorem 1 (`svds_via_monoids.tex:295-296`): there exists an Artinian ring
`R` such that `SqBar R` is not a free abelian monoid. -/
theorem theorem_1_disproof :
    ∃ (R : Type) (_ : Ring R), IsArtinianRing R ∧ ¬ IsFreeAbelianMonoid (SqBar R) :=
  ⟨ZMod 2 × ZMod 2, inferInstance, isArtinianRing_zmod2_prod,
    not_isFreeAbelianMonoid_sqBar_zmod2_prod⟩

/-! ### 3. Theorem 1 — Sharp Repair via Krull–Schmidt (`svds_via_monoids.tex:295-305`) -/

/-- Wrapper equipping `Fin A.dim → R` with the `R[X]`-module structure where `X` acts on the right
by `v ↦ v ᵥ* A.matrix`. Because `(r • v) ᵥ* A = r • (v ᵥ* A)` holds for every (possibly
non-commutative) ring `R`, this yields an `R[X]`-module with `IsScalarTower R R[X] (SqMod A)`. -/
private structure SqMod {R : Type u} [Ring R] (A : Sq R) where
  toFun : Fin A.dim → R

namespace SqMod

variable {R : Type u} [Ring R]

private lemma ext {A : Sq R} {u v : SqMod A} (h : u.toFun = v.toFun) : u = v := by
  cases u; cases v; cases h; rfl

private instance instZero (A : Sq R) : Zero (SqMod A) := ⟨⟨0⟩⟩
private instance instAdd (A : Sq R) : Add (SqMod A) := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
private instance instNeg (A : Sq R) : Neg (SqMod A) := ⟨fun u ↦ ⟨-u.toFun⟩⟩
private instance instSub (A : Sq R) : Sub (SqMod A) := ⟨fun u v ↦ ⟨u.toFun - v.toFun⟩⟩

private instance instAddCommGroup (A : Sq R) : AddCommGroup (SqMod A) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

private instance instModuleR (A : Sq R) : Module R (SqMod A) where
  smul r u := ⟨r • u.toFun⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

private def toPiEquiv (A : Sq R) : SqMod A ≃ₗ[R] (Fin A.dim → R) where
  toFun := SqMod.toFun
  invFun := SqMod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lsmulEnd (A : Sq R) : R →+* AddMonoid.End (SqMod A) where
  toFun r :=
    { toFun := fun u ↦ r • u
      map_zero' := smul_zero r
      map_add' := smul_add r }
  map_one' := by ext u; exact one_smul R u
  map_mul' r s := by ext u; exact mul_smul r s u
  map_zero' := by ext u; exact zero_smul R u
  map_add' r s := by ext u; exact add_smul r s u

private def vecMulEnd (A : Sq R) : AddMonoid.End (SqMod A) where
  toFun u := ⟨u.toFun ᵥ* A.matrix⟩
  map_zero' := by
    apply ext
    exact Matrix.zero_vecMul A.matrix
  map_add' u v := ext (Matrix.add_vecMul A.matrix u.toFun v.toFun)

private lemma commute_lsmulEnd_vecMulEnd (A : Sq R) (r : R) :
    Commute (lsmulEnd A r) (vecMulEnd A) := by
  ext u
  apply SqMod.ext
  ext i
  simp only [lsmulEnd, vecMulEnd, RingHom.coe_mk, MonoidHom.coe_mk]
  change (r • (u.toFun ᵥ* A.matrix)) i = ((r • u.toFun) ᵥ* A.matrix) i
  simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

private def polyAction (A : Sq R) : R[X] →+* AddMonoid.End (SqMod A) :=
  Polynomial.eval₂RingHom' (lsmulEnd A) (vecMulEnd A) (commute_lsmulEnd_vecMulEnd A)

private instance instModulePoly (A : Sq R) : Module R[X] (SqMod A) where
  smul p u := polyAction A p u
  one_smul u := by change polyAction A 1 u = u; rw [map_one]; rfl
  mul_smul p q u := by change polyAction A (p * q) u = _; rw [map_mul]; rfl
  smul_zero p := map_zero (polyAction A p)
  smul_add p u v := map_add (polyAction A p) u v
  add_smul p q u := by change polyAction A (p + q) u = _; rw [map_add]; rfl
  zero_smul u := by change polyAction A 0 u = 0; rw [map_zero]; rfl

private lemma C_smul (A : Sq R) (r : R) (u : SqMod A) : (C r : R[X]) • u = r • u := by
  change Polynomial.eval₂ (lsmulEnd A) (vecMulEnd A) (C r) u = r • u
  rw [Polynomial.eval₂_C]
  rfl

private lemma X_smul (A : Sq R) (u : SqMod A) :
    (X : R[X]) • u = ⟨u.toFun ᵥ* A.matrix⟩ := by
  change Polynomial.eval₂ (lsmulEnd A) (vecMulEnd A) X u = ⟨u.toFun ᵥ* A.matrix⟩
  rw [Polynomial.eval₂_X]
  rfl

private instance instIsScalarTower (A : Sq R) : IsScalarTower R R[X] (SqMod A) where
  smul_assoc r p u := by
    rw [Polynomial.smul_eq_C_mul, mul_smul, C_smul]

private lemma map_smul_poly_of_R_and_X {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module R[X] M] [Module R[X] N]
    [IsScalarTower R R[X] M] [IsScalarTower R R[X] N]
    (f : M →ₗ[R] N) (hX : ∀ u : M, f ((X : R[X]) • u) = (X : R[X]) • f u)
    (p : R[X]) (u : M) : f (p • u) = p • f u := by
  induction p using Polynomial.induction_on' generalizing u with
  | add p q hp hq =>
    rw [add_smul, add_smul, map_add, hp, hq]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = a • (X : R[X]) ^ n := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, smul_assoc, smul_assoc, map_smul]
    congr 1
    clear hmon a
    induction n generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, mul_smul, hX, ih]

private lemma isFiniteLength [IsArtinianRing R] (A : Sq R) :
    IsFiniteLength R[X] (SqMod A) := by
  have : Module.Finite R (SqMod A) := Module.Finite.equiv (toPiEquiv A).symm
  exact TauCeti.isFiniteLength_of_tower R (TauCeti.isFiniteLength_of_finite R (SqMod A))

private lemma isNoetherian [IsArtinianRing R] (A : Sq R) : IsNoetherian R[X] (SqMod A) :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength A)).1

private lemma isArtinian [IsArtinianRing R] (A : Sq R) : IsArtinian R[X] (SqMod A) :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength A)).2

private def matrixOfLinearMap {m n : ℕ} (f : (Fin m → R) →ₗ[R] (Fin n → R)) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ f (Pi.single i 1) j

private lemma vecMul_matrixOfLinearMap {m n : ℕ} (f : (Fin m → R) →ₗ[R] (Fin n → R))
    (v : Fin m → R) : v ᵥ* matrixOfLinearMap f = f v := by
  ext j
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : R) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [Matrix.vecMul, dotProduct, matrixOfLinearMap, Finset.sum_apply, map_smul]

private lemma matrixOfLinearMap_comp {m k n : ℕ}
    (g : (Fin k → R) →ₗ[R] (Fin n → R)) (f : (Fin m → R) →ₗ[R] (Fin k → R)) :
    matrixOfLinearMap (g.comp f) = matrixOfLinearMap f * matrixOfLinearMap g := by
  ext i j
  have h := congrFun (vecMul_matrixOfLinearMap g (f (Pi.single i 1))) j
  rw [← vecMul_matrixOfLinearMap f (Pi.single i 1), Matrix.vecMul_vecMul] at h
  have hsingle : (Pi.single i (1 : R) ᵥ* (matrixOfLinearMap f * matrixOfLinearMap g)) j =
      (matrixOfLinearMap f * matrixOfLinearMap g) i j := by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  change g (f (Pi.single i 1)) j = (matrixOfLinearMap f * matrixOfLinearMap g) i j
  rw [← hsingle, h, vecMul_matrixOfLinearMap]

private lemma matrixOfLinearMap_id (n : ℕ) :
    matrixOfLinearMap (LinearMap.id (R := R) (M := Fin n → R)) = 1 := by
  ext i j
  simp [matrixOfLinearMap, Pi.single_apply, Matrix.one_apply, eq_comm]

private lemma similar_of_linearEquiv [InvariantBasisNumber R] {A B : Sq R}
    (e : SqMod A ≃ₗ[R[X]] SqMod B) : Sq.Similar A B := by
  let eR : (Fin A.dim → R) ≃ₗ[R] (Fin B.dim → R) :=
    (toPiEquiv A).symm.trans ((e.restrictScalars R).trans (toPiEquiv B))
  have hdim : A.dim = B.dim := eq_of_fin_equiv R eR
  cases A with | mk dimA matA =>
  cases B with | mk dimB matB =>
  dsimp at hdim e eR
  subst hdim
  let Pmat := matrixOfLinearMap eR.toLinearMap
  let Qmat := matrixOfLinearMap eR.symm.toLinearMap
  have hPQ : Pmat * Qmat = 1 := by
    rw [← matrixOfLinearMap_comp]
    have hcomp : eR.symm.toLinearMap.comp eR.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ eR.symm_apply_apply v
    rw [hcomp, matrixOfLinearMap_id]
  have hQP : Qmat * Pmat = 1 := by
    rw [← matrixOfLinearMap_comp]
    have hcomp : eR.toLinearMap.comp eR.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ eR.apply_symm_apply v
    rw [hcomp, matrixOfLinearMap_id]
  let P : (Matrix (Fin dimA) (Fin dimA) R)ˣ := ⟨Pmat, Qmat, hPQ, hQP⟩
  refine ⟨rfl, P, ?_⟩
  rw [castMatrix_rfl]
  have hcomm : matA * Pmat = Pmat * matB := by
    ext i j
    have hX := congrArg SqMod.toFun (e.map_smul X ⟨Pi.single i 1⟩)
    rw [X_smul, X_smul] at hX
    have h1 : (e ⟨Pi.single i 1 ᵥ* matA⟩).toFun = (Pi.single i 1 ᵥ* matA) ᵥ* Pmat :=
      (vecMul_matrixOfLinearMap eR.toLinearMap _).symm
    have h2 : (e ⟨Pi.single i 1⟩).toFun = Pi.single i 1 ᵥ* Pmat :=
      (vecMul_matrixOfLinearMap eR.toLinearMap _).symm
    rw [h1, h2, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul] at hX
    have hX' := congrFun hX j
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hX'
  calc
    matA = matA * (Pmat * Qmat) := by rw [hPQ, Matrix.mul_one]
    _ = (matA * Pmat) * Qmat := (Matrix.mul_assoc _ _ _).symm
    _ = (Pmat * matB) * Qmat := by rw [hcomm]
    _ = P.val * matB * P.inv := rfl

private lemma linearEquivOfSimilar {A B : Sq R} (h : Sq.Similar A B) :
    Nonempty (SqMod A ≃ₗ[R[X]] SqMod B) := by
  rcases h with ⟨hd, P, hmat⟩
  cases A with | mk dimA matA =>
  cases B with | mk dimB matB =>
  dsimp at hd P hmat
  subst hd
  simp only [castMatrix_rfl] at hmat
  have hcomm : matA * P.val = P.val * matB := by
    rw [hmat, Matrix.mul_assoc, Matrix.mul_assoc]
    simp
  let fR : SqMod ⟨dimA, matA⟩ →ₗ[R] SqMod ⟨dimA, matB⟩ :=
    { toFun := fun u ↦ ⟨u.toFun ᵥ* P.val⟩
      map_add' := fun u v ↦ ext (Matrix.add_vecMul P.val u.toFun v.toFun)
      map_smul' := fun r u ↦ ext (by
        ext j
        change ((r • u.toFun) ᵥ* P.val) j = (r • (u.toFun ᵥ* P.val)) j
        simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]) }
  have hX : ∀ u, fR ((X : R[X]) • u) = (X : R[X]) • fR u := by
    intro u
    rw [X_smul, X_smul]
    apply ext
    change (u.toFun ᵥ* matA) ᵥ* P.val = (u.toFun ᵥ* P.val) ᵥ* matB
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hcomm]
  refine ⟨{
    toFun := fR
    invFun := fun v ↦ ⟨v.toFun ᵥ* P.inv⟩
    left_inv := fun u ↦ ext (by
      change (u.toFun ᵥ* P.val) ᵥ* P.inv = u.toFun
      rw [Matrix.vecMul_vecMul, P.val_inv, Matrix.vecMul_one])
    right_inv := fun v ↦ ext (by
      change (v.toFun ᵥ* P.inv) ᵥ* P.val = v.toFun
      rw [Matrix.vecMul_vecMul, P.inv_val, Matrix.vecMul_one])
    map_add' := fR.map_add
    map_smul' := fun p u ↦ map_smul_poly_of_R_and_X fR hX p u }⟩

private def addEquivProd (A B : Sq R) : SqMod (A + B) ≃ₗ[R[X]] SqMod A × SqMod B := by
  let fR : SqMod (A + B) →ₗ[R] SqMod A × SqMod B :=
    { toFun := fun u ↦
        (⟨fun i ↦ u.toFun (Fin.castAdd B.dim i)⟩, ⟨fun j ↦ u.toFun (Fin.natAdd A.dim j)⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hX : ∀ u, fR ((X : R[X]) • u) = (X : R[X]) • fR u := by
    intro u
    refine Prod.ext (ext ?_) (ext ?_)
    · rw [X_smul]
      change (u.toFun ᵥ* blockDiagMat A.matrix B.matrix) ∘ Fin.castAdd B.dim =
        ((X : R[X]) • (fR u).1).toFun
      rw [X_smul]
      ext j
      simp only [Function.comp_apply, Matrix.vecMul, dotProduct]
      change ∑ x : Fin (A.dim + B.dim),
          u.toFun x * blockDiagMat A.matrix B.matrix x (Fin.castAdd B.dim j) =
        ∑ x : Fin A.dim, (fR u).1.toFun x * A.matrix x j
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [fR, blockDiagMat_apply_castAdd_castAdd, blockDiagMat_apply_natAdd_castAdd]
    · rw [X_smul]
      change (u.toFun ᵥ* blockDiagMat A.matrix B.matrix) ∘ Fin.natAdd A.dim =
        ((X : R[X]) • (fR u).2).toFun
      rw [X_smul]
      ext j
      simp only [Function.comp_apply, Matrix.vecMul, dotProduct]
      change ∑ x : Fin (A.dim + B.dim),
          u.toFun x * blockDiagMat A.matrix B.matrix x (Fin.natAdd A.dim j) =
        ∑ x : Fin B.dim, (fR u).2.toFun x * B.matrix x j
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [fR, blockDiagMat_apply_castAdd_natAdd, blockDiagMat_apply_natAdd_natAdd]
  exact
    { toFun := fR
      invFun := fun p ↦ ⟨Fin.addCases p.1.toFun p.2.toFun⟩
      left_inv := fun u ↦ ext (by
        ext k
        rcases finSumFinEquiv.surjective k with ⟨k, rfl⟩
        cases k with
        | inl i => simp [fR, Fin.addCases_left]
        | inr j => simp [fR, Fin.addCases_right])
      right_inv := fun p ↦ Prod.ext
        (ext (by ext i; simp [fR, Fin.addCases_left]))
        (ext (by ext j; simp [fR, Fin.addCases_right]))
      map_add' := fR.map_add
      map_smul' := fun p u ↦ map_smul_poly_of_R_and_X fR hX p u }

private lemma submodEquivSqMod {A : Sq R} (P : Submodule R[X] (SqMod A)) {d : ℕ}
    (eR : (P.restrictScalars R) ≃ₗ[R] (Fin d → R)) :
    ∃ B : Sq R, B.dim = d ∧ Nonempty (↥P ≃ₗ[R[X]] SqMod B) := by
  let xEnd : (Fin d → R) →ₗ[R] (Fin d → R) :=
    { toFun := fun v ↦ eR ((X : R[X]) • eR.symm v)
      map_add' := fun u v ↦ by simp [map_add, smul_add]
      map_smul' := fun r v ↦ by
        have hsmul : (X : R[X]) • (r • eR.symm v) = r • ((X : R[X]) • eR.symm v) := by
          apply Subtype.ext
          change (X : R[X]) • (r • (eR.symm v : SqMod A)) =
            r • ((X : R[X]) • (eR.symm v : SqMod A))
          rw [← C_smul A r, ← C_smul A r, ← mul_smul, ← mul_smul, Polynomial.X_mul_C]
        change eR ((X : R[X]) • eR.symm (r • v)) = r • eR ((X : R[X]) • eR.symm v)
        rw [eR.symm.map_smul, hsmul, eR.map_smul] }
  let B : Sq R := ⟨d, matrixOfLinearMap xEnd⟩
  let fR : ↥P →ₗ[R] SqMod B := (toPiEquiv B).symm.toLinearMap.comp eR.toLinearMap
  have hX : ∀ u : ↥P, fR ((X : R[X]) • u) = (X : R[X]) • fR u := by
    intro u
    rw [X_smul]
    apply ext
    change eR ((X : R[X]) • u) = (eR u) ᵥ* matrixOfLinearMap xEnd
    rw [vecMul_matrixOfLinearMap]
    let uR : ↥(P.restrictScalars R) := ⟨u.1, u.2⟩
    have hu : uR = eR.symm (eR uR) := (eR.symm_apply_apply uR).symm
    exact congrArg (fun z : ↥(P.restrictScalars R) ↦
      eR ⟨(X : R[X]) • (z : SqMod A), P.smul_mem X z.2⟩) hu
  refine ⟨B, rfl, ⟨{
    toFun := fR
    invFun := fun v ↦ eR.symm v.toFun
    left_inv := fun u ↦ eR.symm_apply_apply u
    right_inv := fun v ↦ ext (eR.apply_symm_apply v.toFun)
    map_add' := fR.map_add
    map_smul' := fun p u ↦ map_smul_poly_of_R_and_X fR hX p u }⟩⟩

private lemma isIndecomposable_of_isAtom [InvariantBasisNumber R]
    (hproj : ∀ (n : ℕ) (P : Submodule R (Fin n → R)),
      (∃ Q, IsCompl P Q) → ∃ d : ℕ, Nonempty (P ≃ₗ[R] (Fin d → R)))
    {A : Sq R} (hA : IsAtom A.toBar) :
    TauCeti.IsIndecomposableModule R[X] (SqMod A) := by
  have : Nontrivial R := inferInstance
  have hdim_ne : A.dim ≠ 0 := by
    intro h0
    exact hA.1 (by rw [sq_eq_zero_of_dim_eq_zero h0, Sq.toBar_zero])
  have : Nontrivial (SqMod A) := by
    refine ⟨⟨0⟩, ⟨fun _ ↦ 1⟩, fun h ↦ ?_⟩
    have h10 := congrFun (congrArg SqMod.toFun h) ⟨0, Nat.pos_of_ne_zero hdim_ne⟩
    exact zero_ne_one h10
  refine TauCeti.isIndecomposableModule_of_forall_isCompl fun P Q hPQ ↦ ?_
  let PR : Submodule R (Fin A.dim → R) := (P.restrictScalars R).map (toPiEquiv A).toLinearMap
  let QR : Submodule R (Fin A.dim → R) := (Q.restrictScalars R).map (toPiEquiv A).toLinearMap
  have hPQ_R : IsCompl PR QR := by
    have hres : IsCompl (P.restrictScalars R) (Q.restrictScalars R) := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro x hxP hxQ
        exact (Submodule.disjoint_def.mp hPQ.disjoint) x hxP hxQ
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have hx : x ∈ P ⊔ Q := hPQ.codisjoint.eq_top ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hx with ⟨p, hp, q, hq, rfl⟩
        exact Submodule.add_mem_sup hp hq
    exact hres.map (Submodule.orderIsoMapComap (toPiEquiv A))
  obtain ⟨d₁, ⟨e₁'⟩⟩ := hproj A.dim PR ⟨QR, hPQ_R⟩
  obtain ⟨d₂, ⟨e₂'⟩⟩ := hproj A.dim QR ⟨PR, hPQ_R.symm⟩
  let e₁ : (P.restrictScalars R) ≃ₗ[R] (Fin d₁ → R) :=
    ((toPiEquiv A).submoduleMap (P.restrictScalars R)).trans e₁'
  let e₂ : (Q.restrictScalars R) ≃ₗ[R] (Fin d₂ → R) :=
    ((toPiEquiv A).submoduleMap (Q.restrictScalars R)).trans e₂'
  obtain ⟨B, hBd, ⟨eB⟩⟩ := submodEquivSqMod P e₁
  obtain ⟨C, hCd, ⟨eC⟩⟩ := submodEquivSqMod Q e₂
  let eProd : SqMod A ≃ₗ[R[X]] ↥P × ↥Q := (Submodule.prodEquivOfIsCompl P Q hPQ).symm
  let eTotal : SqMod A ≃ₗ[R[X]] SqMod (B + C) :=
    eProd.trans ((eB.prodCongr eC).trans (addEquivProd B C).symm)
  have hbar : A.toBar = B.toBar + C.toBar := by
    rw [← Sq.toBar_add, Sq.toBar_eq_iff]
    exact similar_of_linearEquiv eTotal
  rcases hA.2 B.toBar C.toBar hbar with hB0 | hC0
  · left
    have hBdim : B.dim = 0 := by
      have h := congrArg (SqBar.dimHom R) hB0
      simpa using h
    have hd1 : d₁ = 0 := hBd.symm.trans hBdim
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hzero : e₁ ⟨x, hx⟩ = 0 := by
      ext i
      exact Fin.elim0 (Fin.cast hd1 i)
    have hx0 : (⟨x, hx⟩ : ↥(P.restrictScalars R)) = 0 := e₁.injective (by simpa using hzero)
    exact congrArg Subtype.val hx0
  · right
    have hCdim : C.dim = 0 := by
      have h := congrArg (SqBar.dimHom R) hC0
      simpa using h
    have hd2 : d₂ = 0 := hCd.symm.trans hCdim
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hzero : e₂ ⟨x, hx⟩ = 0 := by
      ext i
      exact Fin.elim0 (Fin.cast hd2 i)
    have hx0 : (⟨x, hx⟩ : ↥(Q.restrictScalars R)) = 0 := e₂.injective (by simpa using hzero)
    exact congrArg Subtype.val hx0

end SqMod

/-- Sharp repair of Theorem 1 (`svds_via_monoids.tex:295-305`): if `R` is an Artinian ring with
invariant basis number over which every direct summand of a finite free module `Fin n → R` is free,
then `SqBar R` is a free abelian monoid (freely generated by its atoms). -/
theorem isFreeAbelianMonoid_sqBar_of_isArtinianRing_of_proj_free
    (R : Type u) [Ring R] [IsArtinianRing R] [InvariantBasisNumber R]
    (hproj : ∀ (n : ℕ) (P : Submodule R (Fin n → R)),
      (∃ Q, IsCompl P Q) → ∃ d : ℕ, Nonempty (P ≃ₗ[R] (Fin d → R))) :
    IsFreeAbelianMonoid (SqBar R) := by
  refine ⟨atoms (SqBar R), ?_, ?_⟩
  · intro s t hst
    classical
    ext p
    obtain ⟨Np, hNp⟩ := Quotient.exists_rep p.1
    change Np.toBar = p.1 at hNp
    have hNp_ind : TauCeti.IsIndecomposableModule R[X] (SqMod Np) :=
      SqMod.isIndecomposable_of_isAtom hproj (hNp.symm ▸ p.2)
    let mult : SqBar R → ℕ :=
      Quotient.lift (s := Sq.similarSetoid R)
        (fun A ↦ @TauCeti.indecomposableMultiplicity R[X] _ (SqMod A) _ _
          (SqMod.isArtinian A) (SqMod Np) _ _)
        (fun A B hAB ↦ by
          obtain ⟨e⟩ := SqMod.linearEquivOfSimilar hAB
          have : IsNoetherian R[X] (SqMod A) := SqMod.isNoetherian A
          have : IsArtinian R[X] (SqMod A) := SqMod.isArtinian A
          have : IsNoetherian R[X] (SqMod B) := SqMod.isNoetherian B
          have : IsArtinian R[X] (SqMod B) := SqMod.isArtinian B
          simpa using TauCeti.indecomposableMultiplicity_eq_of_linearEquiv
            (A := R[X]) (N := SqMod Np) e)
    have hmult_zero : mult 0 = 0 := by
      change @TauCeti.indecomposableMultiplicity R[X] _ (SqMod (0 : Sq R)) _ _
        (SqMod.isArtinian 0) (SqMod Np) _ _ = 0
      have : Subsingleton (SqMod (0 : Sq R)) :=
        ⟨fun u v ↦ SqMod.ext (by ext i; exact Fin.elim0 i)⟩
      have : IsArtinian R[X] (SqMod (0 : Sq R)) := SqMod.isArtinian 0
      exact TauCeti.indecomposableMultiplicity_eq_zero_of_subsingleton
    have hmult_add : ∀ x y : SqBar R, mult (x + y) = mult x + mult y := by
      intro x y
      refine Quotient.inductionOn₂ (s₁ := Sq.similarSetoid R) (s₂ := Sq.similarSetoid R) x y
        fun A B ↦ ?_
      change @TauCeti.indecomposableMultiplicity R[X] _ (SqMod (A + B)) _ _
        (SqMod.isArtinian (A + B)) (SqMod Np) _ _ =
        @TauCeti.indecomposableMultiplicity R[X] _ (SqMod A) _ _
          (SqMod.isArtinian A) (SqMod Np) _ _ +
        @TauCeti.indecomposableMultiplicity R[X] _ (SqMod B) _ _
          (SqMod.isArtinian B) (SqMod Np) _ _
      have : IsNoetherian R[X] (SqMod (A + B)) := SqMod.isNoetherian (A + B)
      have : IsArtinian R[X] (SqMod (A + B)) := SqMod.isArtinian (A + B)
      have : IsNoetherian R[X] (SqMod A) := SqMod.isNoetherian A
      have : IsArtinian R[X] (SqMod A) := SqMod.isArtinian A
      have : IsNoetherian R[X] (SqMod B) := SqMod.isNoetherian B
      have : IsArtinian R[X] (SqMod B) := SqMod.isArtinian B
      rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (SqMod.addEquivProd A B)]
      exact TauCeti.indecomposableMultiplicity_prod (A := R[X])
        (M := SqMod A) (M' := SqMod B) (N := SqMod Np)
    have hmult_atom : ∀ q : atoms (SqBar R), mult q.1 = if q = p then 1 else 0 := by
      intro q
      obtain ⟨Nq, hNq⟩ := Quotient.exists_rep q.1
      change Nq.toBar = q.1 at hNq
      have hNq_ind : TauCeti.IsIndecomposableModule R[X] (SqMod Nq) :=
        SqMod.isIndecomposable_of_isAtom hproj (hNq.symm ▸ q.2)
      have : IsNoetherian R[X] (SqMod Nq) := SqMod.isNoetherian Nq
      have : IsArtinian R[X] (SqMod Nq) := SqMod.isArtinian Nq
      rw [← hNq]
      split_ifs with hqp
      · have hsim : Sq.Similar Nq Np := Sq.toBar_eq_iff.mp (by rw [hNq, hNp, hqp])
        obtain ⟨e⟩ := SqMod.linearEquivOfSimilar hsim
        exact TauCeti.indecomposableMultiplicity_self (A := R[X]) (M := SqMod Nq)
          (N := SqMod Np) hNq_ind e
      · have hempty : IsEmpty (SqMod Nq ≃ₗ[R[X]] SqMod Np) := by
          refine ⟨fun e ↦ hqp (Subtype.ext ?_)⟩
          rw [← hNq, ← hNp, Sq.toBar_eq_iff]
          exact SqMod.similar_of_linearEquiv e
        exact TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv
          (A := R[X]) (M := SqMod Nq) (N := SqMod Np) hNq_ind hempty
    have hmult_eval : ∀ u : Multiset (atoms (SqBar R)),
        mult (freeAbelianEval (atoms (SqBar R)) u) = u.count p := by
      intro u
      induction u using Multiset.induction_on with
      | empty => simp [hmult_zero]
      | cons q u ih =>
        rw [← Multiset.singleton_add, map_add, hmult_add, freeAbelianEval_singleton,
          hmult_atom, ih, Multiset.count_add, Multiset.count_singleton]
        by_cases hqp : q = p
        · subst hqp; simp
        · simp [hqp, Ne.symm hqp]
    rw [← hmult_eval s, ← hmult_eval t, hst]
  · intro x
    suffices h : ∀ n : ℕ, ∀ x : SqBar R, SqBar.dimHom R x = n →
        ∃ s : Multiset (atoms (SqBar R)), freeAbelianEval (atoms (SqBar R)) s = x by
      exact h (SqBar.dimHom R x) x rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      by_cases hn : n = 0
      · obtain ⟨A, rfl⟩ := Quotient.exists_rep x
        change SqBar.dimHom R A.toBar = n at hx
        rw [SqBar.dimHom_toBar, hn] at hx
        refine ⟨0, ?_⟩
        rw [map_zero]
        change 0 = A.toBar
        rw [sq_eq_zero_of_dim_eq_zero hx, Sq.toBar_zero]
      · by_cases hatom : IsAtom x
        · exact ⟨{⟨x, hatom⟩}, freeAbelianEval_singleton _ _⟩
        · have hx0 : x ≠ 0 := by
            intro h0
            rw [h0, map_zero] at hx
            exact hn hx.symm
          have hdecomp : ∃ a b : SqBar R, x = a + b ∧ a ≠ 0 ∧ b ≠ 0 := by
            by_contra hnone
            push Not at hnone
            exact hatom ⟨hx0, fun a b hab ↦ by
              by_cases ha : a = 0
              · exact Or.inl ha
              · exact Or.inr (hnone a b hab ha)⟩
          rcases hdecomp with ⟨a, b, rfl, ha0, hb0⟩
          have hadim_pos : 0 < SqBar.dimHom R a := by
            obtain ⟨A, rfl⟩ := Quotient.exists_rep a
            refine Nat.pos_of_ne_zero fun hA0 ↦ ha0 ?_
            change A.toBar = 0
            rw [sq_eq_zero_of_dim_eq_zero hA0, Sq.toBar_zero]
          have hbdim_pos : 0 < SqBar.dimHom R b := by
            obtain ⟨B, rfl⟩ := Quotient.exists_rep b
            refine Nat.pos_of_ne_zero fun hB0 ↦ hb0 ?_
            change B.toBar = 0
            rw [sq_eq_zero_of_dim_eq_zero hB0, Sq.toBar_zero]
          rw [map_add] at hx
          obtain ⟨sa, hsa⟩ := ih (SqBar.dimHom R a) (by omega) a rfl
          obtain ⟨sb, hsb⟩ := ih (SqBar.dimHom R b) (by omega) b rfl
          exact ⟨sa + sb, by rw [map_add, hsa, hsb]⟩

/-- Corollary of the sharp Theorem 1 repair: `SqBar R` is a free abelian monoid for every
commutative Artinian local ring `R`. -/
theorem isFreeAbelianMonoid_sqBar_of_commArtinianLocal
    (R : Type u) [CommRing R] [IsArtinianRing R] [IsLocalRing R] :
    IsFreeAbelianMonoid (SqBar R) := by
  refine isFreeAbelianMonoid_sqBar_of_isArtinianRing_of_proj_free R fun n P ⟨Q, hPQ⟩ ↦ ?_
  have hcomp : IsCompl (LinearMap.range P.subtype) Q := by simpa using hPQ
  let proj : (Fin n → R) →ₗ[R] ↥P :=
    LinearMap.linearProjOfIsCompl Q P.subtype Subtype.val_injective hcomp
  have hsplit : proj.comp P.subtype = LinearMap.id :=
    LinearMap.ext fun x ↦ LinearMap.linearProjOfIsCompl_apply_left Q P.subtype
      Subtype.val_injective hcomp x
  have : Module.Projective R ↥P := Module.Projective.of_split P.subtype proj hsplit
  have hsurj : Function.Surjective proj := Function.RightInverse.surjective
    (fun x ↦ LinearMap.linearProjOfIsCompl_apply_left Q P.subtype
      Subtype.val_injective hcomp x)
  have : Module.Finite R ↥P := Module.Finite.of_surjective proj hsurj
  have : Module.Free R ↥P := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis R ↥P
  let _ : Fintype (Module.Free.ChooseBasisIndex R ↥P) :=
    Module.Free.ChooseBasisIndex.fintype R ↥P
  let eFin : Module.Free.ChooseBasisIndex R ↥P ≃ Fin (Fintype.card _) := Fintype.equivFin _
  exact ⟨Fintype.card (Module.Free.ChooseBasisIndex R ↥P),
    ⟨b.equivFun.trans (LinearEquiv.funCongrLeft R R eFin.symm)⟩⟩

/-- Corollary of the sharp Theorem 1 repair: `SqBar R` is a free abelian monoid for every division
ring `R` (covering `ℝ`, `ℂ`, and the real quaternions `ℍ`). -/
theorem isFreeAbelianMonoid_sqBar_of_divisionRing
    (R : Type u) [DivisionRing R] :
    IsFreeAbelianMonoid (SqBar R) := by
  refine isFreeAbelianMonoid_sqBar_of_isArtinianRing_of_proj_free R fun n P _ ↦ ?_
  let b := Module.finBasis R ↥P
  exact ⟨Module.finrank R ↥P, ⟨b.equivFun⟩⟩

/-- Specialization of Theorem 1 highlighted in `svds_via_monoids.tex:300-304`:
`SqBar (DualNumber ℝ)` is a free abelian monoid. -/
theorem isFreeAbelianMonoid_sqBar_dualNumber_real :
    IsFreeAbelianMonoid (SqBar (DualNumber ℝ)) := by
  have : Module.Finite ℝ (DualNumber ℝ) := by
    let e : DualNumber ℝ ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun x ↦ (x.fst, x.snd)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv e.symm
  have : IsArtinianRing (DualNumber ℝ) :=
    isArtinianRing_iff.mpr
      (isFiniteLength_iff_isNoetherian_isArtinian.mp
        (TauCeti.isFiniteLength_of_tower (A := DualNumber ℝ) ℝ
          (TauCeti.isFiniteLength_of_finite ℝ (DualNumber ℝ)))).2
  have : Nontrivial (DualNumber ℝ) := ⟨⟨0, 1, fun h ↦
    zero_ne_one (congrArg TrivSqZeroExt.fst h)⟩⟩
  have : IsLocalRing (DualNumber ℝ) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
    by_cases ha : a.fst = 0
    · right
      let b : DualNumber ℝ := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr a.snd
      refine ⟨⟨1 - a, b, ?_, ?_⟩, rfl⟩
      · apply TrivSqZeroExt.ext
        · simp [b, TrivSqZeroExt.fst_mul, ha]
        · simp [b, TrivSqZeroExt.snd_mul, ha]
      · apply TrivSqZeroExt.ext
        · simp [b, TrivSqZeroExt.fst_mul, ha]
        · simp [b, TrivSqZeroExt.snd_mul, ha]
    · left
      let b : DualNumber ℝ :=
        TrivSqZeroExt.inl a.fst⁻¹ + TrivSqZeroExt.inr (-(a.fst⁻¹ * a.snd * a.fst⁻¹))
      refine ⟨⟨a, b, ?_, ?_⟩, rfl⟩
      · apply TrivSqZeroExt.ext
        · simp [b, TrivSqZeroExt.fst_mul, mul_inv_cancel₀ ha]
        · simp only [b, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          field_simp [ha]
          ring
      · apply TrivSqZeroExt.ext
        · simp [b, TrivSqZeroExt.fst_mul, inv_mul_cancel₀ ha]
        · simp only [b, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          field_simp [ha]
          ring
  exact isFreeAbelianMonoid_sqBar_of_commArtinianLocal (DualNumber ℝ)

/-- Specialization of Theorem 1 highlighted in `svds_via_monoids.tex:302-304`:
`SqBar (Quaternion ℝ)` is a free abelian monoid. -/
theorem isFreeAbelianMonoid_sqBar_quaternion_real :
    IsFreeAbelianMonoid (SqBar (Quaternion ℝ)) :=
  isFreeAbelianMonoid_sqBar_of_divisionRing (Quaternion ℝ)

/-! ### 4. Theorem 2 and Naturality Remark (`svds_via_monoids.tex:306-343`) -/

/-- Disproof witness showing that `swap(a, b) = (b, a)` on `R × R` is not an anti-homomorphism
when `R` is non-commutative (`R = M₂(ℝ)`). -/
theorem not_star_mul_swap_matrix_two :
    ∃ x y : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ,
      Prod.swap (x * y) ≠ Prod.swap y * Prod.swap x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
  refine ⟨(A, 0), (B, 0), fun h ↦ ?_⟩
  have h2 : (A * B) 0 0 = (B * A) 0 0 :=
    congrFun (congrFun (congrArg Prod.snd h) 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h2
  simp [A, B] at h2

private def swapOpProdFstHom {R : Type u} [Ring R] : SwapOpProd R →+* R where
  toFun := SwapOpProd.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def swapOpProdSndHom {R : Type u} [Ring R] : SwapOpProd R →+* Rᵐᵒᵖ where
  toFun := SwapOpProd.snd
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def swapOpProdToSq {R : Type u} (M : Herm (SwapOpProd R)) : Sq R :=
  ⟨M.dim, M.matrix.map SwapOpProd.fst⟩

private def sqToSwapOpProd {R : Type u} (A : Sq R) : Herm (SwapOpProd R) where
  toSq := ⟨A.dim, Matrix.of fun i j ↦ ⟨A.matrix i j, MulOpposite.op (A.matrix j i)⟩⟩
  isHermitian := by
    apply Matrix.ext
    intro i j
    apply SwapOpProd.ext <;> rfl

private lemma swapOpProdToSq_respects {R : Type u} [Ring R]
    {M N : Herm (SwapOpProd R)} (h : Herm.UnitarySim M N) :
    Sq.Similar (swapOpProdToSq M) (swapOpProdToSq N) := by
  rcases h with ⟨hd, V, hV, hmat⟩
  cases M with | mk M hM =>
  cases N with | mk N hN =>
  cases M with | mk dimM matM =>
  cases N with | mk dimN matN =>
  dsimp at hd V hV hmat
  subst hd
  simp only [castMatrix_rfl] at hmat
  let Pmat : Matrix (Fin dimM) (Fin dimM) R := V.map SwapOpProd.fst
  let Qmat : Matrix (Fin dimM) (Fin dimM) R := Vᴴ.map SwapOpProd.fst
  have hPQ : Pmat * Qmat = 1 := by
    apply Matrix.ext
    intro i j
    have h1 := congrArg swapOpProdFstHom (congrFun (congrFun hV.1 i) j)
    simpa [Pmat, Qmat, swapOpProdFstHom, Matrix.mul_apply, Matrix.one_apply, map_sum,
      map_mul, apply_ite swapOpProdFstHom] using h1
  have hQP : Qmat * Pmat = 1 := by
    apply Matrix.ext
    intro i j
    have h2 := congrArg swapOpProdFstHom (congrFun (congrFun hV.2 i) j)
    simpa [Pmat, Qmat, swapOpProdFstHom, Matrix.mul_apply, Matrix.one_apply, map_sum,
      map_mul, apply_ite swapOpProdFstHom] using h2
  let P : (Matrix (Fin dimM) (Fin dimM) R)ˣ := ⟨Pmat, Qmat, hPQ, hQP⟩
  refine ⟨rfl, P, ?_⟩
  change matM.map SwapOpProd.fst = P.val * castMatrix rfl rfl (matN.map SwapOpProd.fst) * P.inv
  rw [castMatrix_rfl]
  apply Matrix.ext
  intro i j
  have hij := congrArg swapOpProdFstHom (congrFun (congrFun hmat i) j)
  simpa [P, Pmat, Qmat, swapOpProdFstHom, Matrix.mul_apply, map_sum, map_mul] using hij

private lemma sqToSwapOpProd_respects {R : Type u} [Ring R]
    {A B : Sq R} (h : Sq.Similar A B) :
    Herm.UnitarySim (sqToSwapOpProd A) (sqToSwapOpProd B) := by
  rcases h with ⟨hd, P, hmat⟩
  cases A with | mk dimA matA =>
  cases B with | mk dimB matB =>
  dsimp at hd P hmat
  subst hd
  simp only [castMatrix_rfl] at hmat
  let V : Matrix (Fin dimA) (Fin dimA) (SwapOpProd R) :=
    Matrix.of fun i j ↦ ⟨P.val i j, MulOpposite.op (P.inv j i)⟩
  let Bmat : Matrix (Fin dimA) (Fin dimA) (SwapOpProd R) :=
    Matrix.of fun i j ↦ ⟨matB i j, MulOpposite.op (matB j i)⟩
  have hV : IsUnitaryMatrix V := by
    refine ⟨?_, ?_⟩
    · apply Matrix.ext
      intro i j
      apply SwapOpProd.ext
      · change swapOpProdFstHom ((V * Vᴴ) i j) = swapOpProdFstHom ((1 : Matrix _ _ _) i j)
        have h1 := congrFun (congrFun P.val_inv i) j
        simpa [V, swapOpProdFstHom, Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul,
          apply_ite swapOpProdFstHom] using h1
      · change swapOpProdSndHom ((V * Vᴴ) i j) = swapOpProdSndHom ((1 : Matrix _ _ _) i j)
        apply MulOpposite.unop_injective
        have h2 := congrFun (congrFun P.val_inv j) i
        simp only [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, swapOpProdSndHom,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.conjTranspose_apply, V,
          Matrix.of_apply, SwapOpProd.star_snd]
        split_ifs with hij
        · subst hij
          simpa [Matrix.mul_apply, Matrix.one_apply] using h2
        · have hji : j ≠ i := Ne.symm hij
          simpa [Matrix.mul_apply, Matrix.one_apply, hji] using h2
    · apply Matrix.ext
      intro i j
      apply SwapOpProd.ext
      · change swapOpProdFstHom ((Vᴴ * V) i j) = swapOpProdFstHom ((1 : Matrix _ _ _) i j)
        have h1 := congrFun (congrFun P.inv_val i) j
        simpa [V, swapOpProdFstHom, Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul,
          apply_ite swapOpProdFstHom] using h1
      · change swapOpProdSndHom ((Vᴴ * V) i j) = swapOpProdSndHom ((1 : Matrix _ _ _) i j)
        apply MulOpposite.unop_injective
        have h2 := congrFun (congrFun P.inv_val j) i
        simp only [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, swapOpProdSndHom,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.conjTranspose_apply, V,
          Matrix.of_apply, SwapOpProd.star_snd]
        split_ifs with hij
        · subst hij
          simpa [Matrix.mul_apply, Matrix.one_apply] using h2
        · have hji : j ≠ i := Ne.symm hij
          simpa [Matrix.mul_apply, Matrix.one_apply, hji] using h2
  refine ⟨rfl, V, hV, ?_⟩
  dsimp only [sqToSwapOpProd]
  rw [castMatrix_rfl]
  apply Matrix.ext
  intro i j
  apply SwapOpProd.ext
  · change matA i j = swapOpProdFstHom ((V * Bmat * Vᴴ) i j)
    have h1 := congrFun (congrFun hmat i) j
    rw [h1]
    simp only [Matrix.mul_apply, map_sum, map_mul]
    rfl
  · change MulOpposite.op (matA j i) = swapOpProdSndHom ((V * Bmat * Vᴴ) i j)
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_op]
    have h2 := congrFun (congrFun hmat j) i
    rw [h2]
    simp only [Matrix.mul_apply, map_sum, map_mul]
    let unopHom : Rᵐᵒᵖ →+ R := ⟨⟨MulOpposite.unop, rfl⟩, fun _ _ ↦ rfl⟩
    change ∑ k, (∑ l, P.val j l * matB l k) * P.inv k i =
      unopHom (∑ k, (∑ l, (V i l).snd * (Bmat l k).snd) * (Vᴴ k j).snd)
    rw [map_sum]
    have hinner : ∀ k, MulOpposite.unop (∑ l, (V i l).snd * (Bmat l k).snd) =
        ∑ l, matB k l * P.inv l i := by
      intro k
      change unopHom (∑ l, (V i l).snd * (Bmat l k).snd) = _
      rw [map_sum]
      simp [unopHom, V, Bmat, MulOpposite.unop_mul]
    simp only [unopHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, MulOpposite.unop_mul, hinner]
    simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply, SwapOpProd.star_snd,
      MulOpposite.unop_op, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

/-- Non-commutative generalization of Theorem 2 (`svds_via_monoids.tex:315-337`): for every
(possibly non-commutative) ring `R`, `HermBar (SwapOpProd R) ≃+ SqBar R`. -/
def hermBarSwapOpProdEquivSqBar (R : Type u) [Ring R] : HermBar (SwapOpProd R) ≃+ SqBar R where
  toFun := Quotient.map (sa := Herm.unitarySimSetoid (SwapOpProd R)) (sb := Sq.similarSetoid R)
    swapOpProdToSq fun _ _ h ↦ swapOpProdToSq_respects h
  invFun := Quotient.map (sa := Sq.similarSetoid R) (sb := Herm.unitarySimSetoid (SwapOpProd R))
    sqToSwapOpProd fun _ _ h ↦ sqToSwapOpProd_respects h
  left_inv x := Quotient.inductionOn (s := Herm.unitarySimSetoid (SwapOpProd R)) x fun M ↦ by
    change (sqToSwapOpProd (swapOpProdToSq M)).toBar = M.toBar
    congr 1
    refine Herm.ext rfl ?_
    dsimp only [sqToSwapOpProd, swapOpProdToSq]
    rw [castMatrix_rfl]
    apply Matrix.ext
    intro i j
    apply SwapOpProd.ext
    · rfl
    · have hji : (M.matrixᴴ i j).snd = (M.matrix i j).snd :=
        congrArg SwapOpProd.snd (congrFun (congrFun M.isHermitian.eq i) j)
      exact hji
  right_inv y := Quotient.inductionOn (s := Sq.similarSetoid R) y fun A ↦ rfl
  map_add' x y := Quotient.inductionOn₂ (s₁ := Herm.unitarySimSetoid (SwapOpProd R))
    (s₂ := Herm.unitarySimSetoid (SwapOpProd R)) x y fun M N ↦ by
      change (swapOpProdToSq (M + N)).toBar = (swapOpProdToSq M + swapOpProdToSq N).toBar
      congr 1
      refine Sq.ext rfl ?_
      dsimp only [swapOpProdToSq, Herm.add_dim, Herm.add_matrix, Sq.add_dim, Sq.add_matrix]
      rw [castMatrix_rfl]
      apply Matrix.ext
      intro i j
      rcases finSumFinEquiv.surjective i with ⟨i, rfl⟩
      rcases finSumFinEquiv.surjective j with ⟨j, rfl⟩
      cases i <;> cases j <;> simp [blockDiagMat_def]

@[simp]
theorem hermBarSwapOpProdEquivSqBar_toBar {R : Type u} [Ring R] (M : Herm (SwapOpProd R)) :
    hermBarSwapOpProdEquivSqBar R M.toBar =
      (⟨M.dim, M.matrix.map SwapOpProd.fst⟩ : Sq R).toBar := by
  rfl

@[simp]
theorem hermBarSwapOpProdEquivSqBar_symm_toBar {R : Type u} [Ring R] (A : Sq R) :
    (hermBarSwapOpProdEquivSqBar R).symm A.toBar =
      ({ toSq := ⟨A.dim, Matrix.of fun i j ↦ ⟨A.matrix i j, MulOpposite.op (A.matrix j i)⟩⟩
         isHermitian := by
           apply Matrix.ext; intro i j; apply SwapOpProd.ext <;> rfl } :
        Herm (SwapOpProd R)).toBar := by
  rfl

/-- Naturality of the non-commutative Theorem 2 isomorphism (`svds_via_monoids.tex:319-320`):
`hermBarSwapOpProdEquivSqBar` commutes with pushforward along any `f : R →+* S`. -/
theorem theorem_2_naturality_general {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : R →+* S) :
    (SqBar.map f : SqBar R → SqBar S) ∘ hermBarSwapOpProdEquivSqBar R =
      (hermBarSwapOpProdEquivSqBar S : HermBar (SwapOpProd S) → SqBar S) ∘
        HermBar.map (SwapOpProd.map f) (SwapOpProd.map_star f) := by
  ext x
  refine Quotient.inductionOn (s := Herm.unitarySimSetoid (SwapOpProd R)) x fun M ↦ ?_
  change (Sq.map f (swapOpProdToSq M)).toBar =
    (swapOpProdToSq (Herm.map (SwapOpProd.map f) (SwapOpProd.map_star f) M)).toBar
  congr 1
  refine Sq.ext rfl ?_
  dsimp only [swapOpProdToSq, Sq.map_dim, Sq.map_matrix, Herm.map_dim, Herm.map_matrix]
  rw [castMatrix_rfl]
  apply Matrix.ext
  intro i j
  simp [Matrix.map_apply]

private def swapProdToOpHom (R : Type u) [CommRing R] : SwapProd R →+* SwapOpProd R where
  toFun a := ⟨a.fst, MulOpposite.op a.snd⟩
  map_one' := rfl
  map_mul' a b := SwapOpProd.ext rfl (by
    change MulOpposite.op (a.snd * b.snd) = MulOpposite.op (b.snd * a.snd)
    rw [mul_comm])
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma swapProdToOpHom_star (R : Type u) [CommRing R] (a : SwapProd R) :
    swapProdToOpHom R (star a) = star (swapProdToOpHom R a) := rfl

private def swapOpToProdHom (R : Type u) [CommRing R] : SwapOpProd R →+* SwapProd R where
  toFun a := ⟨a.fst, MulOpposite.unop a.snd⟩
  map_one' := rfl
  map_mul' a b := SwapProd.ext rfl (by
    change MulOpposite.unop b.snd * MulOpposite.unop a.snd =
      MulOpposite.unop a.snd * MulOpposite.unop b.snd
    rw [mul_comm])
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma swapOpToProdHom_star (R : Type u) [CommRing R] (a : SwapOpProd R) :
    swapOpToProdHom R (star a) = star (swapOpToProdHom R a) := rfl

private def hermBarSwapProdEquivOp (R : Type u) [CommRing R] :
    HermBar (SwapProd R) ≃+ HermBar (SwapOpProd R) where
  toFun := HermBar.map (swapProdToOpHom R) (swapProdToOpHom_star R)
  invFun := HermBar.map (swapOpToProdHom R) (swapOpToProdHom_star R)
  left_inv x := Quotient.inductionOn (s := Herm.unitarySimSetoid (SwapProd R)) x fun _ ↦ rfl
  right_inv y := Quotient.inductionOn (s := Herm.unitarySimSetoid (SwapOpProd R)) y fun _ ↦ rfl
  map_add' := (HermBar.map (swapProdToOpHom R) (swapProdToOpHom_star R)).map_add

/-- Theorem 2 for commutative rings (`svds_via_monoids.tex:315-337`): the canonical additive monoid
isomorphism `HermBar (SwapProd R) ≃+ SqBar R` whose inverse is induced by `A ↦ (A, Aᵀ)`. -/
def hermBarSwapProdEquivSqBar (R : Type u) [CommRing R] : HermBar (SwapProd R) ≃+ SqBar R :=
  (hermBarSwapProdEquivOp R).trans (hermBarSwapOpProdEquivSqBar R)

@[simp]
theorem hermBarSwapProdEquivSqBar_toBar {R : Type u} [CommRing R] (M : Herm (SwapProd R)) :
    hermBarSwapProdEquivSqBar R M.toBar = (⟨M.dim, M.matrix.map SwapProd.fst⟩ : Sq R).toBar := by
  rfl

@[simp]
theorem hermBarSwapProdEquivSqBar_symm_toBar {R : Type u} [CommRing R] (A : Sq R) :
    (hermBarSwapProdEquivSqBar R).symm A.toBar =
      ({ toSq := ⟨A.dim, Matrix.of fun i j ↦ ⟨A.matrix i j, A.matrix j i⟩⟩
         isHermitian := by
           apply Matrix.ext; intro i j; apply SwapProd.ext <;> rfl } :
        Herm (SwapProd R)).toBar := by
  rfl

/-- Naturality of Theorem 2 (`svds_via_monoids.tex:319-320`) for commutative rings:
`hermBarSwapProdEquivSqBar` commutes with pushforward along any ring homomorphism `f : R →+* S`. -/
theorem theorem_2_naturality_comm {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) :
    (SqBar.map f : SqBar R → SqBar S) ∘ hermBarSwapProdEquivSqBar R =
      (hermBarSwapProdEquivSqBar S : HermBar (SwapProd S) → SqBar S) ∘
        HermBar.map (SwapProd.map f) (SwapProd.map_star f) := by
  ext x
  refine Quotient.inductionOn (s := Herm.unitarySimSetoid (SwapProd R)) x fun M ↦ ?_
  change (SqBar.map f (hermBarSwapProdEquivSqBar R M.toBar)) =
    hermBarSwapProdEquivSqBar S (HermBar.map (SwapProd.map f) (SwapProd.map_star f) M.toBar)
  simp only [hermBarSwapProdEquivSqBar_toBar, SqBar.map_toBar, HermBar.map_toBar]
  congr 1
  refine Sq.ext rfl ?_
  dsimp only [Sq.map_dim, Sq.map_matrix, Herm.map_dim, Herm.map_matrix]
  rw [castMatrix_rfl]
  apply Matrix.ext
  intro i j
  simp [Matrix.map_apply]

/-! ### 5. Section 5 Meta-Conjectures (`svds_via_monoids.tex:498-519`) -/

/-- Section 5 Meta-Conjecture 1 (`svds_via_monoids.tex:504-505`): `HermBar R` is a free abelian
monoid for a given `*-ring` `R`. -/
def MetaConjecture1 (R : Type u) [Ring R] [StarRing R] : Prop :=
  IsFreeAbelianMonoid (HermBar R)

/-- Section 5 Meta-Conjecture 2 (`svds_via_monoids.tex:507-508`): `MatBar R` is a free abelian
monoid for a given `*-ring` `R`. -/
def MetaConjecture2 (R : Type u) [Ring R] [StarRing R] : Prop :=
  IsFreeAbelianMonoid (MatBar R)

private lemma trivialStar_realProd_swap_unitary (x₁ x₂ y₁ y₂ : ℝ) :
    ∃ V : Matrix (Fin 2) (Fin 2) (TrivialStar (ℝ × ℝ)),
      IsUnitaryMatrix V ∧
      (Matrix.of ![![⟨(x₁, y₁)⟩, 0], ![0, ⟨(x₂, y₂)⟩]] :
          Matrix (Fin 2) (Fin 2) (TrivialStar (ℝ × ℝ))) =
        V * (Matrix.of ![![⟨(x₁, y₂)⟩, 0], ![0, ⟨(x₂, y₁)⟩]] :
          Matrix (Fin 2) (Fin 2) (TrivialStar (ℝ × ℝ))) * Vᴴ := by
  let e01 : TrivialStar (ℝ × ℝ) := ⟨(0, 1)⟩
  let e10 : TrivialStar (ℝ × ℝ) := ⟨(1, 0)⟩
  let V : Matrix (Fin 2) (Fin 2) (TrivialStar (ℝ × ℝ)) := ![![e10, e01], ![e01, e10]]
  have hVh : Vᴴ = V := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hVV : V * V = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> apply TrivialStar.ext <;> apply Prod.ext <;> simp [V, e01, e10]
  refine ⟨V, ⟨by rw [hVh, hVV], by rw [hVh, hVV]⟩, ?_⟩
  let D₂ : Matrix (Fin 2) (Fin 2) (TrivialStar (ℝ × ℝ)) := ![![⟨(x₁, y₂)⟩, 0], ![0, ⟨(x₂, y₁)⟩]]
  change (![![⟨(x₁, y₁)⟩, 0], ![0, ⟨(x₂, y₂)⟩]] : Matrix (Fin 2) (Fin 2) _) = V * D₂ * Vᴴ
  rw [hVh]
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> apply TrivialStar.ext <;> apply Prod.ext <;>
    simp [V, D₂, e01, e10]

/-- Counterexample showing that Meta-Conjecture 1 does not hold for all `*-rings`: over
`TrivialStar (ℝ × ℝ)`, `[(0,0)] + [(1,1)] = [(0,1)] + [(1,0)]` among distinct dimension-`1`
atoms in `HermBar (TrivialStar (ℝ × ℝ))`. -/
theorem not_metaConjecture1_real_prod_trivialStar :
    ¬ MetaConjecture1 (TrivialStar (ℝ × ℝ)) := by
  intro hfree
  let a : TrivialStar (ℝ × ℝ) := ⟨(0, 0)⟩
  let b : TrivialStar (ℝ × ℝ) := ⟨(1, 1)⟩
  let c : TrivialStar (ℝ × ℝ) := ⟨(0, 1)⟩
  let d : TrivialStar (ℝ × ℝ) := ⟨(1, 0)⟩
  obtain ⟨V, hV, hmul⟩ := trivialStar_realProd_swap_unitary 0 1 0 1
  have hsim : Herm.UnitarySim (Herm.singleton a rfl + Herm.singleton b rfl)
      (Herm.singleton c rfl + Herm.singleton d rfl) := by
    refine ⟨rfl, V, hV, ?_⟩
    change blockDiagMat (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b) =
      V * castMatrix rfl rfl
        (blockDiagMat (Matrix.of fun (_ _ : Fin 1) ↦ c) (Matrix.of fun (_ _ : Fin 1) ↦ d)) * Vᴴ
    rw [castMatrix_rfl, blockDiagMat_singleton_eq, blockDiagMat_singleton_eq]
    exact hmul
  have heq : (Herm.singleton a rfl).toBar + (Herm.singleton b rfl).toBar =
      (Herm.singleton c rfl).toBar + (Herm.singleton d rfl).toBar := by
    rw [← Herm.toBar_add, ← Herm.toBar_add, Herm.toBar_eq_iff]; exact hsim
  have hchoice := eq_or_eq_of_isAtom_add_eq hfree
    (hermBar_isAtom_of_dim_one (A := Herm.singleton a rfl) rfl)
    (hermBar_isAtom_of_dim_one (A := Herm.singleton b rfl) rfl)
    (hermBar_isAtom_of_dim_one (A := Herm.singleton c rfl) rfl)
    (hermBar_isAtom_of_dim_one (A := Herm.singleton d rfl) rfl) heq
  have hsing : ∀ x y : TrivialStar (ℝ × ℝ),
      (Herm.singleton x rfl).toBar = (Herm.singleton y rfl).toBar → x = y := by
    intro x y hxy
    rcases Herm.toBar_eq_iff.mp hxy with ⟨_, U, hU, hmat⟩
    let U' : Matrix (Fin 1) (Fin 1) (TrivialStar (ℝ × ℝ)) := U
    have h00 : x = (U' * (Matrix.of fun (_ _ : Fin 1) ↦ y) * U'ᴴ) 0 0 :=
      congrFun (congrFun hmat (0 : Fin 1)) (0 : Fin 1)
    have hu1 : (U' * U'ᴴ) 0 0 = 1 := congrFun (congrFun hU.1 (0 : Fin 1)) (0 : Fin 1)
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one] at h00
    rw [Matrix.mul_apply, Fin.sum_univ_one] at hu1
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, TrivialStar.star_eq] at h00 hu1
    calc
      x = U' 0 0 * y * U' 0 0 := h00
      _ = (U' 0 0 * U' 0 0) * y := by ring
      _ = 1 * y := by rw [hu1]
      _ = y := one_mul y
  rcases hchoice with hac | had
  · exact zero_ne_one (congrArg (fun z ↦ z.val.2) (hsing a c hac))
  · exact zero_ne_one (congrArg (fun z ↦ z.val.1) (hsing a d had))

/-- Counterexample showing that Meta-Conjecture 2 does not hold for all `*-rings`: over
`TrivialStar (ℝ × ℝ)`, `[(1,1)] + [(2,2)] = [(1,2)] + [(2,1)]` among distinct `1 × 1` nonzero
atoms in `MatBar (TrivialStar (ℝ × ℝ))`. -/
theorem not_metaConjecture2_real_prod_trivialStar :
    ¬ MetaConjecture2 (TrivialStar (ℝ × ℝ)) := by
  intro hfree
  let a : TrivialStar (ℝ × ℝ) := ⟨(1, 1)⟩
  let b : TrivialStar (ℝ × ℝ) := ⟨(2, 2)⟩
  let c : TrivialStar (ℝ × ℝ) := ⟨(1, 2)⟩
  let d : TrivialStar (ℝ × ℝ) := ⟨(2, 1)⟩
  obtain ⟨V, hV, hmul⟩ := trivialStar_realProd_swap_unitary 1 2 1 2
  have hsim : Mat.UnitaryEquiv (Mat.singleton a + Mat.singleton b)
      (Mat.singleton c + Mat.singleton d) := by
    refine ⟨rfl, rfl, V, V, hV, hV, ?_⟩
    change blockDiagMat (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b) =
      V * castMatrix rfl rfl
        (blockDiagMat (Matrix.of fun (_ _ : Fin 1) ↦ c) (Matrix.of fun (_ _ : Fin 1) ↦ d)) * Vᴴ
    rw [castMatrix_rfl, blockDiagMat_singleton_eq, blockDiagMat_singleton_eq]
    exact hmul
  have heq : (Mat.singleton a).toBar + (Mat.singleton b).toBar =
      (Mat.singleton c).toBar + (Mat.singleton d).toBar := by
    rw [← Mat.toBar_add, ← Mat.toBar_add, Mat.toBar_eq_iff]; exact hsim
  have ha0 : a ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun z ↦ z.val.1) h)
  have hb0 : b ≠ 0 := fun h ↦ by
    have h' : (2 : ℝ) = 0 := congrArg (fun z ↦ z.val.1) h; norm_num at h'
  have hc0 : c ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun z ↦ z.val.1) h)
  have hd0 : d ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun z ↦ z.val.2) h)
  have hchoice := eq_or_eq_of_isAtom_add_eq hfree
    (matBar_isAtom_singleton_of_ne_zero ha0) (matBar_isAtom_singleton_of_ne_zero hb0)
    (matBar_isAtom_singleton_of_ne_zero hc0) (matBar_isAtom_singleton_of_ne_zero hd0) heq
  have hsq : ∀ x y : TrivialStar (ℝ × ℝ),
      (Mat.singleton x).toBar = (Mat.singleton y).toBar → x * x = y * y := by
    intro x y hxy
    rcases Mat.toBar_eq_iff.mp hxy with ⟨_, _, U, W, hU, hW, hmat⟩
    let U' : Matrix (Fin 1) (Fin 1) (TrivialStar (ℝ × ℝ)) := U
    let W' : Matrix (Fin 1) (Fin 1) (TrivialStar (ℝ × ℝ)) := W
    have h00 : x = (U' * (Matrix.of fun (_ _ : Fin 1) ↦ y) * W'ᴴ) 0 0 :=
      congrFun (congrFun hmat (0 : Fin 1)) (0 : Fin 1)
    have hu1 : (U' * U'ᴴ) 0 0 = 1 := congrFun (congrFun hU.1 (0 : Fin 1)) (0 : Fin 1)
    have hw1 : (W' * W'ᴴ) 0 0 = 1 := congrFun (congrFun hW.1 (0 : Fin 1)) (0 : Fin 1)
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one] at h00
    rw [Matrix.mul_apply, Fin.sum_univ_one] at hu1 hw1
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, TrivialStar.star_eq] at h00 hu1 hw1
    calc
      x * x = (U' 0 0 * y * W' 0 0) * (U' 0 0 * y * W' 0 0) := by rw [h00]
      _ = (U' 0 0 * U' 0 0) * (y * y) * (W' 0 0 * W' 0 0) := by ring
      _ = 1 * (y * y) * 1 := by rw [hu1, hw1]
      _ = y * y := by rw [one_mul, mul_one]
  rcases hchoice with hac | had
  · have h2 : (1 : ℝ) * 1 = 2 * 2 := congrArg (fun z ↦ z.val.2) (hsq a c hac); norm_num at h2
  · have h1 : (1 : ℝ) * 1 = 2 * 2 := congrArg (fun z ↦ z.val.1) (hsq a d had); norm_num at h1

end Papers.arxiv_2112_10247
