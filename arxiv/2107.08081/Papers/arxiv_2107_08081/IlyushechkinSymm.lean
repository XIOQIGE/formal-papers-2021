module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Papers.arxiv_2107_08081.Ilyushechkin
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic

/-!
# Real Symmetric Complement to Ilyushechkin's Formula

This file formalizes the real symmetric exterior-power complement in §1.6 of Mustapha Raïs's
preprint *Discriminants et Sommes de carrés* (arXiv:2107.08081v1). Equipping the space
$\mathfrak{p} = \mathrm{Sym}_n(\mathbb{R})$ of $n \times n$ real symmetric matrices with the
Frobenius inner product and its explicit orthonormal basis $E_{ii}$, $(E_{ij} + E_{ji})/\sqrt{2}$
($i < j$), the $n$-vector $I_n \wedge X \wedge \cdots \wedge X^{n-1}$ lies in
$\bigwedge^n \mathfrak{p}$ and its squared norm equals the discriminant $D(X)$, yielding a sum of
$\binom{n(n+1)/2}{n}$ squared maximal minors.

## Main definitions

* `symmMatricesSubmodule`: the submodule $\mathfrak{p}$ of $n \times n$ symmetric matrices over
  `R`, equipped with the Frobenius inner product space structure over `ℝ`.
* `SymmMatrixIdx`, `symmMatrixBasisMatrix`, `symmMatrixBasisVec`, `symmMatricesOrthonormalBasis`:
  the upper-triangular index type of size $n(n + 1)/2$ and the explicit orthonormal basis $E_{ii}$,
  $(E_{ij} + E_{ji}) / \sqrt{2}$ ($i < j$) of real symmetric matrices.
* `symmMatrixPowFamily`, `symmIlyushechkinWedge`, `symmIlyushechkinMatrix`,
  `symmIlyushechkinMinor`: the family $k \mapsto X^k$ in $\mathfrak{p}$, the $n$-vector
  $I_n \wedge X \wedge \cdots \wedge X^{n-1}$ inside $\bigwedge^n \mathfrak{p}$, its
  $(n(n + 1)/2) \times n$ coordinate matrix in the symmetric orthonormal basis, and its maximal
  minors.

## Main results

* `finrank_symmMatricesSubmodule` and `finrank_exteriorPower_symmMatricesSubmodule`:
  $\dim \mathfrak{p} = n(n+1)/2$ and $\dim \bigwedge^n \mathfrak{p} = \binom{n(n+1)/2}{n}$.
* `ilyushechkinWedge_mem_range_map_symm` and `exteriorAlgebra_ιMulti_pow_mem_symm`:
  $I_n \wedge X \wedge \cdots \wedge X^{n-1}$ lies in the embedded exterior power
  $\bigwedge^n \mathfrak{p}$.
* `repr_exteriorPower_symmIlyushechkinWedge`: the coordinates of `symmIlyushechkinWedge hX` in the
  induced orthonormal basis of $\bigwedge^n \mathfrak{p}$ equal `symmIlyushechkinMinor X s`.
* `discr_charpoly_eq_norm_sq_symmIlyushechkinWedge` and
  `discr_charpoly_eq_sum_sq_symmIlyushechkinMinor`: for any real symmetric matrix $X$, $D(X)$
  equals $\|I_n \wedge X \wedge \cdots \wedge X^{n-1}\|^2$ and hence the sum of
  $\binom{n(n+1)/2}{n}$ squared maximal minors in the symmetric orthonormal basis.
* `exists_symm_fin_two_discr_eq_sixteen`: concrete non-diagonal $2 \times 2$ real symmetric matrix
  witness.

## Source correspondence

Formalizes `main.tex` §1.6 (lines 517–525).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08081

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### Space of Symmetric Matrices and Its Orthonormal Basis -/

section SymmetricMatricesSubmodule

/-- The submodule $\mathfrak{p}$ of $n \times n$ symmetric matrices over `R`. -/
def symmMatricesSubmodule (n : ℕ) (R : Type*) [Semiring R] :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {X : Matrix (Fin n) (Fin n) R | X.IsSymm}
  add_mem' hX hY := hX.add hY
  zero_mem' := isSymm_zero
  smul_mem' r _ hX := hX.smul r

/-- Definitional characterization of `symmMatricesSubmodule`. -/
theorem symmMatricesSubmodule_def (n : ℕ) (R : Type*) [Semiring R] :
    (symmMatricesSubmodule n R : Set (Matrix (Fin n) (Fin n) R)) = {X | X.IsSymm} := by
  rfl

/-- Membership in `symmMatricesSubmodule n R` is `X.IsSymm`. -/
@[simp, grind =]
theorem mem_symmMatricesSubmodule {n : ℕ} {R : Type*} [Semiring R]
    {X : Matrix (Fin n) (Fin n) R} :
    X ∈ symmMatricesSubmodule n R ↔ X.IsSymm := by
  rfl

/-- Every element of `symmMatricesSubmodule n R` is symmetric. -/
theorem symmMatricesSubmodule_isSymm {n : ℕ} {R : Type*} [Semiring R]
    (X : symmMatricesSubmodule n R) :
    (X : Matrix (Fin n) (Fin n) R).IsSymm := by
  exact X.2

/-- The transpose of an element of `symmMatricesSubmodule n R` equals itself. -/
theorem symmMatricesSubmodule_coe_transpose {n : ℕ} {R : Type*} [Semiring R]
    (X : symmMatricesSubmodule n R) :
    (X : Matrix (Fin n) (Fin n) R)ᵀ = (X : Matrix (Fin n) (Fin n) R) := by
  exact X.2.eq

/-- Entrywise symmetry for elements of `symmMatricesSubmodule n R`. -/
theorem symmMatricesSubmodule_apply_comm {n : ℕ} {R : Type*} [Semiring R]
    (X : symmMatricesSubmodule n R) (i j : Fin n) :
    (X : Matrix (Fin n) (Fin n) R) i j = (X : Matrix (Fin n) (Fin n) R) j i := by
  exact X.2.apply j i

/-- Over a commutative ring, `symmMatricesSubmodule n R` coincides with Mathlib's
`selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) R)`. -/
theorem symmMatricesSubmodule_eq_selfAdjointMatricesSubmodule (n : ℕ) (R : Type*) [CommRing R] :
    symmMatricesSubmodule n R = selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) R) := by
  ext X
  simp [Matrix.IsSelfAdjoint, Matrix.IsAdjointPair, Matrix.IsSymm]

/-- Frobenius normed group structure on `symmMatricesSubmodule n ℝ`. -/
scoped instance instNormedAddCommGroupSymmMatricesSubmodule (n : ℕ) :
    NormedAddCommGroup (symmMatricesSubmodule n ℝ) :=
  let _inst : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
  Submodule.normedAddCommGroup _

/-- Frobenius inner product space structure on `symmMatricesSubmodule n ℝ`. -/
scoped instance instInnerProductSpaceSymmMatricesSubmodule (n : ℕ) :
    InnerProductSpace ℝ (symmMatricesSubmodule n ℝ) :=
  let _instN : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _instS : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.frobeniusNormedSpace
  let _instI : InnerProductSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.frobeniusInnerProductSpace
  { __ := (inferInstance : Module ℝ (symmMatricesSubmodule n ℝ))
    norm_smul_le r A := norm_smul_le r (A : Matrix (Fin n) (Fin n) ℝ)
    inner A B := ⟪(A : Matrix (Fin n) (Fin n) ℝ), (B : Matrix (Fin n) (Fin n) ℝ)⟫_ℝ
    norm_sq_eq_re_inner A :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    conj_inner_symm A B :=
      InnerProductSpace.conj_inner_symm (𝕜 := ℝ) (A : Matrix (Fin n) (Fin n) ℝ) ↑B
    add_left A B C := by
      rw [Submodule.coe_add]
      exact InnerProductSpace.add_left (𝕜 := ℝ) (A : Matrix (Fin n) (Fin n) ℝ) ↑B ↑C
    smul_left A B r :=
      Matrix.frobenius_inner_smul_left r (A : Matrix (Fin n) (Fin n) ℝ) ↑B }

/-- The inner product on `symmMatricesSubmodule n ℝ` is the ambient Frobenius inner product. -/
@[simp]
theorem symmMatricesSubmodule_coe_inner {n : ℕ} (A B : symmMatricesSubmodule n ℝ) :
    ⟪A, B⟫_ℝ = ⟪(A : Matrix (Fin n) (Fin n) ℝ), (B : Matrix (Fin n) (Fin n) ℝ)⟫_ℝ := by
  rfl

/-- The norm on `symmMatricesSubmodule n ℝ` is the ambient Frobenius norm. -/
theorem symmMatricesSubmodule_coe_norm {n : ℕ} (A : symmMatricesSubmodule n ℝ) :
    ‖A‖ = ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ := by
  rfl

/-- The distance on `symmMatricesSubmodule n ℝ` is the ambient Frobenius distance. -/
theorem symmMatricesSubmodule_coe_dist {n : ℕ} (A B : symmMatricesSubmodule n ℝ) :
    dist A B = dist (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- The inner product on `symmMatricesSubmodule n ℝ` equals `\mathrm{Tr}(A B)`. -/
theorem symmMatricesSubmodule_inner_eq_trace_mul {n : ℕ} (A B : symmMatricesSubmodule n ℝ) :
    ⟪A, B⟫_ℝ = ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)).trace := by
  rw [symmMatricesSubmodule_coe_inner, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, symmMatricesSubmodule_coe_transpose]

/-- The squared norm on `symmMatricesSubmodule n ℝ` equals `\mathrm{Tr}(A^2)`. -/
theorem symmMatricesSubmodule_norm_sq_eq_trace_sq {n : ℕ} (A : symmMatricesSubmodule n ℝ) :
    ‖A‖ ^ 2 = ((A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)).trace := by
  rw [← real_inner_self_eq_norm_sq, symmMatricesSubmodule_inner_eq_trace_mul]

/-- Upper-triangular pairs `(i, j)` with `i ≤ j`, ordered lexicographically, indexing the
orthonormal basis of $n \times n$ symmetric matrices. -/
abbrev SymmMatrixIdx (n : ℕ) : Type :=
  {p : Fin n ×ₗ Fin n // (ofLex p).1 ≤ (ofLex p).2}

private lemma card_subtype_fin_ge {n : ℕ} (i : Fin n) :
    Fintype.card {j : Fin n // i ≤ j} = n - i := by
  let e : {j : Fin n // i ≤ j} ≃ Fin (n - i) :=
    { toFun := fun j ↦ ⟨(j.1 : ℕ) - i, by omega⟩
      invFun := fun k ↦ ⟨⟨(i : ℕ) + k, by omega⟩, by simp [Fin.le_def]⟩
      left_inv := fun j ↦ Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun k ↦ Fin.ext (by simp) }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma sum_range_succ_eq (n : ℕ) :
    ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hmul : n * (n + 1) / 2 + (n + 1) = (n * (n + 1) + 2 * (n + 1)) / 2 := by omega
    rw [hmul]
    congr 1
    ring

/-- The number of upper-triangular pairs `i ≤ j` in `Fin n` is `n * (n + 1) / 2`. -/
theorem card_symmMatrixIdx (n : ℕ) : Fintype.card (SymmMatrixIdx n) = n * (n + 1) / 2 := by
  let e : SymmMatrixIdx n ≃ Σ i : Fin n, {j : Fin n // i ≤ j} :=
    { toFun := fun p ↦ ⟨(ofLex p.1).1, ⟨(ofLex p.1).2, p.2⟩⟩
      invFun := fun q ↦ ⟨toLex (q.1, q.2.1), q.2.2⟩
      left_inv := fun p ↦ Subtype.ext (by cases p with | mk p hp => cases p; rfl)
      right_inv := fun q ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [card_subtype_fin_ge, Fin.sum_univ_eq_sum_range (fun i ↦ n - i)]
  have href : ∑ i ∈ Finset.range n, (n - i) = ∑ i ∈ Finset.range n, (i + 1) := by
    rw [← Finset.sum_range_reflect (fun i ↦ i + 1) n]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    omega
  rw [href, sum_range_succ_eq]

/-- The number of `n`-element subsets of `SymmMatrixIdx n` is `(n * (n + 1) / 2).choose n`. -/
theorem card_powersetCard_symmMatrixIdx (n : ℕ) :
    Fintype.card (Set.powersetCard (SymmMatrixIdx n) n) = (n * (n + 1) / 2).choose n := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
    card_symmMatrixIdx]

/-- The explicit symmetric matrix corresponding to the orthonormal basis element at `p = (i, j)`:
`E_{ii}` when `i = j`, and `(E_{ij} + E_{ji}) / √2` when `i < j`. -/
def symmMatrixBasisMatrix (n : ℕ) (p : SymmMatrixIdx n) : Matrix (Fin n) (Fin n) ℝ :=
  if (ofLex p.1).1 = (ofLex p.1).2 then
    Matrix.single (ofLex p.1).1 (ofLex p.1).1 1
  else
    (1 / Real.sqrt 2) •
      (Matrix.single (ofLex p.1).1 (ofLex p.1).2 1 +
        Matrix.single (ofLex p.1).2 (ofLex p.1).1 1)

/-- Definitional unfolding of `symmMatrixBasisMatrix`. -/
theorem symmMatrixBasisMatrix_def (n : ℕ) (p : SymmMatrixIdx n) :
    symmMatrixBasisMatrix n p =
      if (ofLex p.1).1 = (ofLex p.1).2 then
        Matrix.single (ofLex p.1).1 (ofLex p.1).1 1
      else
        (1 / Real.sqrt 2) •
          (Matrix.single (ofLex p.1).1 (ofLex p.1).2 1 +
            Matrix.single (ofLex p.1).2 (ofLex p.1).1 1) := by
  rfl

/-- Every `symmMatrixBasisMatrix n p` is symmetric. -/
theorem symmMatrixBasisMatrix_isSymm (n : ℕ) (p : SymmMatrixIdx n) :
    (symmMatrixBasisMatrix n p).IsSymm := by
  rw [symmMatrixBasisMatrix_def]
  split_ifs with hij
  · ext r c
    simp [Matrix.single_apply, and_comm]
  · ext r c
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    ring_nf
    simp [and_comm, add_comm]

/-- The element of `symmMatricesSubmodule n ℝ` given by `symmMatrixBasisMatrix n p`. -/
def symmMatrixBasisVec (n : ℕ) (p : SymmMatrixIdx n) : symmMatricesSubmodule n ℝ :=
  ⟨symmMatrixBasisMatrix n p, mem_symmMatricesSubmodule.mpr (symmMatrixBasisMatrix_isSymm n p)⟩

/-- Definitional unfolding of `symmMatrixBasisVec`. -/
theorem symmMatrixBasisVec_def (n : ℕ) (p : SymmMatrixIdx n) :
    symmMatrixBasisVec n p =
      ⟨symmMatrixBasisMatrix n p,
        mem_symmMatricesSubmodule.mpr (symmMatrixBasisMatrix_isSymm n p)⟩ := by
  rfl

/-- Coercion of `symmMatrixBasisVec n p` to `Matrix (Fin n) (Fin n) ℝ`. -/
@[simp, grind =]
theorem coe_symmMatrixBasisVec (n : ℕ) (p : SymmMatrixIdx n) :
    (symmMatrixBasisVec n p : Matrix (Fin n) (Fin n) ℝ) = symmMatrixBasisMatrix n p := by
  rfl

private lemma real_inner_single_left {n : ℕ} (i j : Fin n) (B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪Matrix.single i j (1 : ℝ), B⟫_ℝ = B i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  rw [Finset.sum_eq_single i
    (fun r _ hr ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hr.symm]) (by simp)]
  rw [Finset.sum_eq_single j (fun c _ hc ↦ by simp [hc.symm]) (by simp)]
  simp

private lemma real_inner_symmMatrixBasisMatrix_of_isSymm {n : ℕ} (p : SymmMatrixIdx n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    ⟪symmMatrixBasisMatrix n p, X⟫_ℝ =
      if (ofLex p.1).1 = (ofLex p.1).2 then X (ofLex p.1).1 (ofLex p.1).1
      else Real.sqrt 2 * X (ofLex p.1).1 (ofLex p.1).2 := by
  rw [symmMatrixBasisMatrix_def]
  split_ifs with hij
  · exact real_inner_single_left _ _ X
  · rw [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial, inner_add_left,
      real_inner_single_left, real_inner_single_left, hX.apply (ofLex p.1).1 (ofLex p.1).2]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
    rw [hsq]
    ring

private lemma symmMatrixBasisMatrix_apply_eq_zero_of_ne {n : ℕ} {p q : SymmMatrixIdx n}
    (hpq : p ≠ q) :
    symmMatrixBasisMatrix n q (ofLex p.1).1 (ofLex p.1).2 = 0 := by
  let i := (ofLex p.1).1
  let j := (ofLex p.1).2
  let a := (ofLex q.1).1
  let b := (ofLex q.1).2
  have hpi : i ≤ j := p.2
  have hqa : a ≤ b := q.2
  have hne : (i, j) ≠ (a, b) := fun h ↦ hpq (Subtype.ext (ofLex.injective h))
  rw [symmMatrixBasisMatrix_def]
  split_ifs with hab
  · simp only [Matrix.single_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro hai hbj
    exact hne (Prod.ext hai.symm (hbj.symm.trans hab))
  · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul, mul_eq_zero]
    right
    have h1 : ¬((ofLex q.1).1 = (ofLex p.1).1 ∧ (ofLex q.1).2 = (ofLex p.1).2) :=
      fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
    have h2 : ¬((ofLex q.1).2 = (ofLex p.1).1 ∧ (ofLex q.1).1 = (ofLex p.1).2) :=
      fun ⟨hbi, haj⟩ ↦ hab (le_antisymm hqa
        (show (ofLex q.1).2 ≤ (ofLex q.1).1 by rw [hbi, haj]; exact hpi))
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]

/-- The family `symmMatrixBasisVec n` is orthonormal in `symmMatricesSubmodule n ℝ` under the
Frobenius inner product. -/
theorem orthonormal_symmMatrixBasisVec (n : ℕ) : Orthonormal ℝ (symmMatrixBasisVec n) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [symmMatricesSubmodule_coe_inner, coe_symmMatrixBasisVec, coe_symmMatrixBasisVec,
    real_inner_symmMatrixBasisMatrix_of_isSymm p (symmMatrixBasisMatrix_isSymm n q)]
  rcases eq_or_ne p q with rfl | hpq
  · rw [ite_eq_left rfl]
    split_ifs with hij
    · simp [symmMatrixBasisMatrix_def, hij]
    · simp [symmMatrixBasisMatrix_def, hij, Ne.symm hij]
  · rw [ite_eq_right hpq]
    split_ifs with hij
    · nth_rw 2 [hij]
      exact symmMatrixBasisMatrix_apply_eq_zero_of_ne hpq
    · rw [symmMatrixBasisMatrix_apply_eq_zero_of_ne hpq, mul_zero]

private lemma sum_inner_smul_symmMatrixBasisVec {n : ℕ} (X : symmMatricesSubmodule n ℝ) :
    ∑ p : SymmMatrixIdx n, ⟪symmMatrixBasisVec n p, X⟫_ℝ • symmMatrixBasisVec n p = X := by
  ext r c
  rw [Submodule.coe_sum]
  simp only [Matrix.sum_apply, Submodule.coe_smul_of_tower, coe_symmMatrixBasisVec,
    Matrix.smul_apply, smul_eq_mul, symmMatricesSubmodule_coe_inner]
  rw [Finset.sum_congr rfl fun p _ ↦
    congrArg (· * symmMatrixBasisMatrix n p r c)
      (real_inner_symmMatrixBasisMatrix_of_isSymm p X.2)]
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hzero (p₀ p : SymmMatrixIdx n) (hp : p ≠ p₀) :
      symmMatrixBasisMatrix n p (ofLex p₀.1).1 (ofLex p₀.1).2 = 0 :=
    symmMatrixBasisMatrix_apply_eq_zero_of_ne hp.symm
  rcases lt_trichotomy r c with hrc | rfl | hcr
  · let p₀ : SymmMatrixIdx n := ⟨toLex (r, c), hrc.le⟩
    rw [Finset.sum_eq_single p₀]
    · simp [p₀, hrc.ne, symmMatrixBasisMatrix_def, hrc.ne.symm]; field_simp
    · intro p _ hp; rw [show symmMatrixBasisMatrix n p r c = 0 from hzero p₀ p hp, mul_zero]
    · simp
  · let p₀ : SymmMatrixIdx n := ⟨toLex (r, r), le_rfl⟩
    rw [Finset.sum_eq_single p₀]
    · simp [p₀, symmMatrixBasisMatrix_def]
    · intro p _ hp; rw [show symmMatrixBasisMatrix n p r r = 0 from hzero p₀ p hp, mul_zero]
    · simp
  · let p₀ : SymmMatrixIdx n := ⟨toLex (c, r), hcr.le⟩
    rw [Finset.sum_eq_single p₀]
    · simp [p₀, hcr.ne, symmMatrixBasisMatrix_def, hcr.ne.symm, X.2.apply r c]; field_simp
    · intro p _ hp
      rw [← (symmMatrixBasisMatrix_isSymm n p).apply r c,
        show symmMatrixBasisMatrix n p c r = 0 from hzero p₀ p hp, mul_zero]
    · simp

/-- The explicit orthonormal basis of `symmMatricesSubmodule n ℝ` under the Frobenius inner
product, consisting of `E_{ii}` and `(E_{ij} + E_{ji}) / √2` for `i < j`. -/
def symmMatricesOrthonormalBasis (n : ℕ) :
    OrthonormalBasis (SymmMatrixIdx n) ℝ (symmMatricesSubmodule n ℝ) :=
  OrthonormalBasis.mk (orthonormal_symmMatrixBasisVec n) fun X _ ↦ by
    rw [← sum_inner_smul_symmMatrixBasisVec X]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- The basis vector of `symmMatricesOrthonormalBasis n` at `p` is `symmMatrixBasisVec n p`. -/
@[simp, grind =]
theorem symmMatricesOrthonormalBasis_apply (n : ℕ) (p : SymmMatrixIdx n) :
    symmMatricesOrthonormalBasis n p = symmMatrixBasisVec n p := by
  rw [symmMatricesOrthonormalBasis, OrthonormalBasis.coe_mk]

/-- Coordinates of a symmetric matrix in `symmMatricesOrthonormalBasis n`. -/
theorem symmMatricesOrthonormalBasis_repr_apply (n : ℕ) (X : symmMatricesSubmodule n ℝ)
    (p : SymmMatrixIdx n) :
    (symmMatricesOrthonormalBasis n).repr X p =
      if (ofLex p.1).1 = (ofLex p.1).2 then
        (X : Matrix (Fin n) (Fin n) ℝ) (ofLex p.1).1 (ofLex p.1).1
      else
        Real.sqrt 2 * (X : Matrix (Fin n) (Fin n) ℝ) (ofLex p.1).1 (ofLex p.1).2 := by
  rw [OrthonormalBasis.repr_apply_apply, symmMatricesOrthonormalBasis_apply,
    symmMatricesSubmodule_coe_inner, coe_symmMatrixBasisVec,
    real_inner_symmMatrixBasisMatrix_of_isSymm p X.2]

/-- The dimension of `symmMatricesSubmodule n ℝ` is `n * (n + 1) / 2`. -/
@[simp]
theorem finrank_symmMatricesSubmodule (n : ℕ) :
    Module.finrank ℝ (symmMatricesSubmodule n ℝ) = n * (n + 1) / 2 := by
  rw [Module.finrank_eq_card_basis (symmMatricesOrthonormalBasis n).toBasis, card_symmMatrixIdx]

/-- The dimension of `\bigwedge^n (symmMatricesSubmodule n ℝ)` is `(n * (n + 1) / 2).choose n`. -/
theorem finrank_exteriorPower_symmMatricesSubmodule (n : ℕ) :
    Module.finrank ℝ (⋀[ℝ]^n (symmMatricesSubmodule n ℝ)) = (n * (n + 1) / 2).choose n := by
  have hfin : Module.Finite ℝ (symmMatricesSubmodule n ℝ) :=
    Module.Finite.of_basis (symmMatricesOrthonormalBasis n).toBasis
  rw [exteriorPower.finrank_eq ℝ (symmMatricesSubmodule n ℝ), finrank_symmMatricesSubmodule]

end SymmetricMatricesSubmodule

/-! ### Symmetric Exterior-Power Wedge and Maximal Minors -/

section SymmIlyushechkin

/-- The family `k ↦ X ^ (k : ℕ)` inside `symmMatricesSubmodule n ℝ` for symmetric `X`. -/
def symmMatrixPowFamily {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (k : Fin n) :
    symmMatricesSubmodule n ℝ :=
  ⟨X ^ (k : ℕ), mem_symmMatricesSubmodule.mpr (hX.pow k)⟩

/-- Definitional unfolding of `symmMatrixPowFamily`. -/
theorem symmMatrixPowFamily_def {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    (k : Fin n) :
    symmMatrixPowFamily hX k = ⟨X ^ (k : ℕ), mem_symmMatricesSubmodule.mpr (hX.pow k)⟩ := by
  rfl

/-- Coercion of `symmMatrixPowFamily hX k` to `Matrix (Fin n) (Fin n) ℝ`. -/
@[simp, grind =]
theorem coe_symmMatrixPowFamily {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    (k : Fin n) :
    (symmMatrixPowFamily hX k : Matrix (Fin n) (Fin n) ℝ) = X ^ (k : ℕ) := by
  rfl

/-- The $n$-vector $I_n \wedge X \wedge \cdots \wedge X^{n-1}$ inside
`⋀[ℝ]^n (symmMatricesSubmodule n ℝ)`. -/
def symmIlyushechkinWedge {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    ⋀[ℝ]^n (symmMatricesSubmodule n ℝ) :=
  exteriorPower.ιMulti ℝ n (symmMatrixPowFamily hX)

/-- Definitional unfolding of `symmIlyushechkinWedge`. -/
theorem symmIlyushechkinWedge_def {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    symmIlyushechkinWedge hX = exteriorPower.ιMulti ℝ n (symmMatrixPowFamily hX) := by
  rfl

/-- The image of `symmIlyushechkinWedge hX` in `⋀[ℝ]^n (Matrix (Fin n) (Fin n) ℝ)` is
`I_n ∧ X ∧ ⋯ ∧ X^{n-1}`. -/
theorem map_subtype_symmIlyushechkinWedge {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    exteriorPower.map n (symmMatricesSubmodule n ℝ).subtype (symmIlyushechkinWedge hX) =
      exteriorPower.ιMulti ℝ n (fun k : Fin n ↦ X ^ (k : ℕ)) := by
  rw [symmIlyushechkinWedge_def, exteriorPower.map_apply_ιMulti]
  rfl

/-- For symmetric `X`, the $n$-vector $I_n \wedge X \wedge \cdots \wedge X^{n-1}$ lies in the
image of `⋀[ℝ]^n (symmMatricesSubmodule n ℝ)` in `⋀[ℝ]^n (Matrix (Fin n) (Fin n) ℝ)`. -/
theorem ilyushechkinWedge_mem_range_map_symm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) :
    exteriorPower.ιMulti ℝ n (fun k : Fin n ↦ X ^ (k : ℕ)) ∈
      LinearMap.range (exteriorPower.map n (symmMatricesSubmodule n ℝ).subtype) :=
  ⟨symmIlyushechkinWedge hX, map_subtype_symmIlyushechkinWedge hX⟩

/-- Inside `ExteriorAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ)`, the $n$-vector
$I_n \wedge X \wedge \cdots \wedge X^{n-1}$ lies in the embedded exterior power
`⋀[ℝ]^n (symmMatricesSubmodule n ℝ)`. -/
theorem exteriorAlgebra_ιMulti_pow_mem_symm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) :
    ExteriorAlgebra.ιMulti ℝ n (fun k : Fin n ↦ X ^ (k : ℕ)) ∈
      (⋀[ℝ]^n (symmMatricesSubmodule n ℝ)).map
        (ExteriorAlgebra.map (symmMatricesSubmodule n ℝ).subtype).toLinearMap := by
  refine ⟨(symmIlyushechkinWedge hX : ExteriorAlgebra ℝ (symmMatricesSubmodule n ℝ)),
    (symmIlyushechkinWedge hX).2, ?_⟩
  rw [AlgHom.toLinearMap_apply, ← exteriorPower.coe_map, map_subtype_symmIlyushechkinWedge hX,
    exteriorPower.ιMulti_apply_coe]

/-- The `(n * (n + 1) / 2) × n` matrix of coordinates of `I_n, X, ..., X^{n-1}` in the
orthonormal basis `symmMatricesOrthonormalBasis n`. -/
def symmIlyushechkinMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (SymmMatrixIdx n) (Fin n) ℝ :=
  Matrix.of fun (p : SymmMatrixIdx n) (k : Fin n) ↦
    if (ofLex p.1).1 = (ofLex p.1).2 then (X ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).1
    else Real.sqrt 2 * (X ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).2

/-- Definitional unfolding of `symmIlyushechkinMatrix`. -/
theorem symmIlyushechkinMatrix_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    symmIlyushechkinMatrix X = Matrix.of fun (p : SymmMatrixIdx n) (k : Fin n) ↦
      if (ofLex p.1).1 = (ofLex p.1).2 then (X ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).1
      else Real.sqrt 2 * (X ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).2 := by
  rfl

/-- Entrywise evaluation of `symmIlyushechkinMatrix`. -/
@[simp, grind =]
theorem symmIlyushechkinMatrix_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (p : SymmMatrixIdx n) (k : Fin n) :
    symmIlyushechkinMatrix X p k =
      if (ofLex p.1).1 = (ofLex p.1).2 then (X ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).1
      else Real.sqrt 2 * (X ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).2 := by
  rfl

/-- Maximal minor of `symmIlyushechkinMatrix X` on an `n`-element subset `s` of
`SymmMatrixIdx n`. -/
def symmIlyushechkinMinor {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (s : Set.powersetCard (SymmMatrixIdx n) n) : ℝ :=
  ((symmIlyushechkinMatrix X).submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det

/-- Definitional unfolding of `symmIlyushechkinMinor`. -/
theorem symmIlyushechkinMinor_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (s : Set.powersetCard (SymmMatrixIdx n) n) :
    symmIlyushechkinMinor X s =
      ((symmIlyushechkinMatrix X).submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  rfl

/-- The coordinates of `symmIlyushechkinWedge hX` in the orthonormal basis of
`⋀[ℝ]^n (symmMatricesSubmodule n ℝ)` induced by `symmMatricesOrthonormalBasis n` equal the
maximal minors `symmIlyushechkinMinor X s`. -/
theorem repr_exteriorPower_symmIlyushechkinWedge {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) (s : Set.powersetCard (SymmMatrixIdx n) n) :
    ((symmMatricesOrthonormalBasis n).exteriorPower n).repr (symmIlyushechkinWedge hX) s =
      symmIlyushechkinMinor X s := by
  rw [← OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.toBasis_exteriorPower,
    symmIlyushechkinWedge_def, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, symmIlyushechkinMinor_def, ← Matrix.det_transpose]
  congr 1
  ext k l
  rw [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, symmIlyushechkinMatrix_apply,
    Matrix.of_apply, Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    symmMatricesOrthonormalBasis_repr_apply, coe_symmMatrixPowFamily]

/-- For a real symmetric matrix `X`, `X.charpoly.discr` equals the squared norm of
`I_n ∧ X ∧ ⋯ ∧ X^{n-1}` in `⋀[ℝ]^n (symmMatricesSubmodule n ℝ)` under the Frobenius inner
product. -/
theorem discr_charpoly_eq_norm_sq_symmIlyushechkinWedge {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) :
    X.charpoly.discr = ‖symmIlyushechkinWedge hX‖ ^ 2 := by
  let instLO : LinearOrder (Fin n × Fin n) := finProdLexLinearOrder n
  have hfin : Module.Finite ℝ (symmMatricesSubmodule n ℝ) :=
    Module.Finite.of_basis (symmMatricesOrthonormalBasis n).toBasis
  rw [symmIlyushechkinWedge_def, exteriorPower.norm_ιMulti_sq]
  have hgram :
      Matrix.gram ℝ (symmMatrixPowFamily hX) =
        (ilyushechkinMatrix X)ᵀ * ilyushechkinMatrix X := by
    ext k l
    rw [Matrix.gram_apply, symmMatricesSubmodule_coe_inner, coe_symmMatrixPowFamily,
      coe_symmMatrixPowFamily, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (conjTranspose_ilyushechkinMatrix_mul_self_apply X k l).symm
  have hdet :
      ((ilyushechkinMatrix X)ᵀ * ilyushechkinMatrix X).det =
        ∑ s : Set.powersetCard (Fin n × Fin n) n, (ilyushechkinMinor X s) ^ 2 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
      det_conjTranspose_ilyushechkinMatrix_mul_self X
  rw [hgram, hdet, discr_charpoly_eq_sum_sq_ilyushechkinMinor hX]

/-- **Real symmetric complement**: for any real symmetric matrix `X`, `X.charpoly.discr` equals
the sum of the `(n * (n + 1) / 2).choose n` squares of maximal minors of
`symmIlyushechkinMatrix X` in the orthonormal basis of `symmMatricesSubmodule n ℝ`. -/
theorem discr_charpoly_eq_sum_sq_symmIlyushechkinMinor {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) :
    X.charpoly.discr =
      ∑ s : Set.powersetCard (SymmMatrixIdx n) n, (symmIlyushechkinMinor X s) ^ 2 := by
  have hfin : Module.Finite ℝ (symmMatricesSubmodule n ℝ) :=
    Module.Finite.of_basis (symmMatricesOrthonormalBasis n).toBasis
  rw [discr_charpoly_eq_norm_sq_symmIlyushechkinWedge hX,
    ← ((symmMatricesOrthonormalBasis n).exteriorPower n).sum_sq_inner_right
      (symmIlyushechkinWedge hX)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← OrthonormalBasis.repr_apply_apply, repr_exteriorPower_symmIlyushechkinWedge hX s]

end SymmIlyushechkin

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness for the real symmetric complement on a non-diagonal `2 × 2` real
symmetric matrix: `[[1, 2], [2, 1]]` is symmetric, has characteristic polynomial discriminant `16`,
and its `3` squared maximal minors in the orthonormal basis of `symmMatricesSubmodule 2 ℝ` sum to
`16`. -/
theorem exists_symm_fin_two_discr_eq_sixteen :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.IsSymm ∧ X.charpoly.discr = 16 ∧
      Module.finrank ℝ (⋀[ℝ]^2 (symmMatricesSubmodule 2 ℝ)) = 3 ∧
      ∑ s : Set.powersetCard (SymmMatrixIdx 2) 2, (symmIlyushechkinMinor X s) ^ 2 = 16 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  have hX : X.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hdiscr : X.charpoly.discr = 16 := by
    change X.discr = 16
    rw [Matrix.discr_fin_two]
    simp [X, Matrix.trace, Matrix.det_fin_two]
    norm_num
  refine ⟨X, hX, hdiscr, finrank_exteriorPower_symmMatricesSubmodule 2, ?_⟩
  rw [← discr_charpoly_eq_sum_sq_symmIlyushechkinMinor hX, hdiscr]

end Witnesses

end Papers.arxiv_2107_08081
