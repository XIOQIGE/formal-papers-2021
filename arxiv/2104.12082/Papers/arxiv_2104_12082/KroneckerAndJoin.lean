module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar TK, Chithra AV, "Orderenergetic,
   hypoenergetic and equienergetic graphs resulting from some graph operations",
   arXiv:2104.12082, https://arxiv.org/abs/2104.12082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12082.Defs
public import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley

import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Kronecker Product Spectra and Graph Operation Energy Formulas

Spectral characterization of real symmetric Kronecker products, characteristic polynomial of the
complete join of regular graphs, and exact energy and spectrum formulas for the Kronecker product,
disjoint union, `m`-splitting graph, `m`-shadow graph, and bipartite duplicate graph.

## Main declarations

- **Hermitian Kronecker spectra and energy**: `roots_charpoly_kronecker_of_isHermitian`,
  `charpolyEnergy_kronecker_of_isHermitian`.
- **Kronecker product and disjoint union energy**: `energy_tensorProd`, `energy_sum`.
- **Join of regular graphs**: `charpoly_adjMatrix_join_of_regular`,
  `eval_charpoly_adjMatrix_join_of_regular`.
- **Energy and spectrum of `m`-splitting, `m`-shadow, and duplicate graphs**:
  `charpoly_splittingFactorMatrix_succ`, `energy_multiSplittingGraph`, `charpoly_shadowGraph_succ`,
  `energy_shadowGraph`, `charpoly_bipartiteDoubleCover`, `energy_bipartiteDoubleCover`.

## Source correspondence

Corresponds to `order_and_hypo_modified.tex`, Section 2
(Preliminaries):
- Proposition 2.1: `Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul` (from
  `PaperLib.LinearAlgebra.Matrix.Kronecker`).
- Lemma 2.1: `energy_tensorProd`.
- Proposition 2.2: `charpoly_adjMatrix_join_of_regular`,
  `eval_charpoly_adjMatrix_join_of_regular`.
- Proposition 2.3: `energy_multiSplittingGraph`.
- Lemma 2.2: `energy_shadowGraph`.
- Definition 2.6 Note 1: `energy_bipartiteDoubleCover`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12082

open scoped Matrix Polynomial Kronecker

/-! ### 1. Spectrum and Energy of Real Hermitian Kronecker Products -/

section HermitianKronecker

private lemma splits_charpoly_of_isHermitian {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ} (hM : M.IsHermitian) : M.charpoly.Splits := by
  rw [hM.charpoly_eq]
  exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _

private lemma multiset_sum_map_mul_left (c : ℝ) (t : Multiset ℝ) (g : ℝ → ℝ) :
    (t.map fun x ↦ c * g x).sum = c * (t.map g).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b t ih => simp [ih, mul_add]

private lemma multiset_sum_map_product (s t : Multiset ℝ) (f g : ℝ → ℝ) :
    ((s ×ˢ t).map (fun pq ↦ f pq.1 * g pq.2)).sum = (s.map f).sum * (t.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons,
      Multiset.sum_cons, add_mul, Multiset.map_map]
    simp only [Function.comp_def, multiset_sum_map_mul_left]

/-- For two real symmetric matrices `A` and `B`, the multiset of real roots of
`(A ⊗ₖ B).charpoly` is the multiset of pairwise products `α * β` over roots `α` of `A.charpoly`
and `β` of `B.charpoly`. -/
theorem roots_charpoly_kronecker_of_isHermitian {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly.roots =
      (A.charpoly.roots ×ˢ B.charpoly.roots).map (fun pq ↦ pq.1 * pq.2) := by
  rw [Matrix.charpoly_kronecker_of_splits (splits_charpoly_of_isHermitian hA)
      (splits_charpoly_of_isHermitian hB),
    Polynomial.roots_multiset_prod _ (by
      simp only [Multiset.mem_map, Prod.exists, not_exists, not_and]
      intro a b _
      exact Polynomial.X_sub_C_ne_zero _),
    Multiset.bind_map]
  have hsub (pq : ℝ × ℝ) : (Polynomial.X - Polynomial.C (pq.1 * pq.2)).roots = {pq.1 * pq.2} :=
    Polynomial.roots_X_sub_C _
  simp only [hsub, Multiset.bind_singleton]

/-- For any two real symmetric matrices `A` and `B`, the characteristic-polynomial energy of
`A ⊗ₖ B` equals `A.charpolyEnergy * B.charpolyEnergy`. -/
theorem charpolyEnergy_kronecker_of_isHermitian {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpolyEnergy = A.charpolyEnergy * B.charpolyEnergy := by
  rw [Matrix.charpolyEnergy_def, Matrix.charpolyEnergy_def, Matrix.charpolyEnergy_def,
    roots_charpoly_kronecker_of_isHermitian hA hB, Multiset.map_map]
  simpa only [Function.comp_def, abs_mul] using
    multiset_sum_map_product A.charpoly.roots B.charpoly.roots abs abs

end HermitianKronecker

/-! ### 2. Energy of Kronecker Products and Disjoint Unions -/

section KroneckerAndSumEnergy

/-- For any two finite simple graphs `G₁` and `G₂`, `(G₁.tensorProd G₂).energy` equals
`G₁.energy * G₂.energy`. -/
theorem energy_tensorProd {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (G₁.tensorProd G₂).energy = G₁.energy * G₂.energy := by
  rw [SimpleGraph.energy_eq_charpolyEnergy, SimpleGraph.adjMatrix_tensorProd,
    charpolyEnergy_kronecker_of_isHermitian G₁.isHermitian_adjMatrix_real
      G₂.isHermitian_adjMatrix_real,
    ← SimpleGraph.energy_eq_charpolyEnergy, ← SimpleGraph.energy_eq_charpolyEnergy]

/-- The graph energy of the disjoint union `G₁ ⊕g G₂` equals `G₁.energy + G₂.energy`. -/
theorem energy_sum {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (G₁ ⊕g G₂).energy = G₁.energy + G₂.energy := by
  have hadj : (G₁ ⊕g G₂).adjMatrix ℝ =
      Matrix.fromBlocks (G₁.adjMatrix ℝ) 0 0 (G₂.adjMatrix ℝ) := by
    ext (u | u) (v | v) <;> simp [SimpleGraph.adjMatrix_apply]
  rw [SimpleGraph.energy_eq_charpolyEnergy, hadj,
    Matrix.charpolyEnergy_def, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.sum_abs_roots_mul (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero,
    ← Matrix.charpolyEnergy_def, ← Matrix.charpolyEnergy_def,
    ← SimpleGraph.energy_eq_charpolyEnergy, ← SimpleGraph.energy_eq_charpolyEnergy]

end KroneckerAndSumEnergy

/-! ### 3. Characteristic Polynomial of the Join of Two Regular Graphs -/

section RegularJoinCharpoly

private lemma one_dotProduct_adjugate_charmatrix_mulVec_one_of_isRegular {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (R : Type*) [CommRing R] :
    (Polynomial.X - (r : R[X])) *
      ((fun _ : V ↦ (1 : R[X])) ⬝ᵥ
        ((G.adjMatrix R).charmatrix.adjugate *ᵥ (fun _ : V ↦ (1 : R[X])))) =
      (Fintype.card V : R[X]) * (G.adjMatrix R).charpoly := by
  have hmul_one :
      (G.adjMatrix R).charmatrix *ᵥ (fun _ : V ↦ (1 : R[X])) =
        (Polynomial.X - (r : R[X])) • (fun _ : V ↦ (1 : R[X])) := by
    ext v
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one]
    have hrow : ∑ w : V, (G.adjMatrix R).map Polynomial.C v w = (r : R[X]) := by
      have hdeg : (Finset.univ.filter (G.Adj v)).card = r := by
        rw [← hreg v, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1
        ext w
        simp [SimpleGraph.mem_neighborFinset]
      have hsum_eq :
          ∑ w : V, (G.adjMatrix R).map Polynomial.C v w =
            ∑ _w ∈ Finset.univ.filter (G.Adj v), (1 : R[X]) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hadj : G.Adj v w <;>
          simp [Matrix.map_apply, SimpleGraph.adjMatrix_apply, hadj]
      rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_one, hdeg]
    have hdiag : ∑ w : V, (if v = w then Polynomial.X else (0 : R[X])) = Polynomial.X := by
      simp
    have hsplit :
        ∑ w : V, (G.adjMatrix R).charmatrix v w =
          (∑ w : V, (if v = w then Polynomial.X else (0 : R[X]))) -
            ∑ w : V, (G.adjMatrix R).map Polynomial.C v w := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hvw : v = w <;>
        simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, hvw]
    rw [hsplit, hdiag, hrow]
  have hadj := congrArg ((G.adjMatrix R).charmatrix.adjugate *ᵥ ·) hmul_one
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.charpoly, Matrix.mulVec_smul] at hadj
  have hdot := congrArg ((fun _ : V ↦ (1 : R[X])) ⬝ᵥ ·) hadj
  have hlhs :
      (fun _ : V ↦ (1 : R[X])) ⬝ᵥ
          ((Polynomial.X - (r : R[X])) • ((G.adjMatrix R).charmatrix.adjugate *ᵥ
            (fun _ : V ↦ (1 : R[X])))) =
        (Polynomial.X - (r : R[X])) *
          ((fun _ : V ↦ (1 : R[X])) ⬝ᵥ
            ((G.adjMatrix R).charmatrix.adjugate *ᵥ (fun _ : V ↦ (1 : R[X])))) := by
    simp [dotProduct, Finset.mul_sum]
  have hrhs :
      (fun _ : V ↦ (1 : R[X])) ⬝ᵥ
          ((G.adjMatrix R).charpoly • (fun _ : V ↦ (1 : R[X]))) =
        (Fintype.card V : R[X]) * (G.adjMatrix R).charpoly := by
    simp [dotProduct, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hlhs, hrhs] at hdot
  exact hdot.symm

/-- Cleared-denominator characteristic polynomial identity for the join of two regular graphs over
any commutative ring `R`: if `G₁` is `r₁`-regular on `V₁` and `G₂` is `r₂`-regular on `V₂`, then
`(X - r₁) * (X - r₂) * χ_{G₁ ∨ G₂}(X) = χ_{G₁}(X) * χ_{G₂}(X) * ((X - r₁)(X - r₂) - |V₁||V₂|)`.
-/
theorem charpoly_adjMatrix_join_of_regular {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree r₁) (h₂ : G₂.IsRegularOfDegree r₂)
    (R : Type*) [CommRing R] :
    (Polynomial.X - (r₁ : R[X])) * (Polynomial.X - (r₂ : R[X])) *
        ((G₁.join G₂).adjMatrix R).charpoly =
      (G₁.adjMatrix R).charpoly * (G₂.adjMatrix R).charpoly *
        ((Polynomial.X - (r₁ : R[X])) * (Polynomial.X - (r₂ : R[X])) -
          (Fintype.card V₁ : R[X]) * (Fintype.card V₂ : R[X])) := by
  set p₁ := (G₁.adjMatrix R).charpoly
  set p₂ := (G₂.adjMatrix R).charpoly
  set q₁ := (-1 : R[X]) ^ Fintype.card V₁ * ((G₁ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)
  set q₂ := (-1 : R[X]) ^ Fintype.card V₂ * ((G₂ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)
  have hq₁ : (Polynomial.X - (r₁ : R[X])) * q₁ =
      (Polynomial.X - (r₁ : R[X]) + (Fintype.card V₁ : R[X])) * p₁ := by
    rw [show q₁ = p₁ + (fun _ : V₁ ↦ (1 : R[X])) ⬝ᵥ
        ((G₁.adjMatrix R).charmatrix.adjugate *ᵥ (fun _ : V₁ ↦ (1 : R[X]))) from
      G₁.charpoly_adjMatrix_compl_comp_neg_X_sub_one R, mul_add,
      one_dotProduct_adjugate_charmatrix_mulVec_one_of_isRegular h₁ R]
    ring
  have hq₂ : (Polynomial.X - (r₂ : R[X])) * q₂ =
      (Polynomial.X - (r₂ : R[X]) + (Fintype.card V₂ : R[X])) * p₂ := by
    rw [show q₂ = p₂ + (fun _ : V₂ ↦ (1 : R[X])) ⬝ᵥ
        ((G₂.adjMatrix R).charmatrix.adjugate *ᵥ (fun _ : V₂ ↦ (1 : R[X]))) from
      G₂.charpoly_adjMatrix_compl_comp_neg_X_sub_one R, mul_add,
      one_dotProduct_adjugate_charmatrix_mulVec_one_of_isRegular h₂ R]
    ring
  have hjoin := G₁.charpoly_adjMatrix_join G₂ R
  have hjoin' : ((G₁.join G₂).adjMatrix R).charpoly = p₁ * q₂ + p₂ * q₁ - q₁ * q₂ := by
    rw [hjoin, pow_add]
    dsimp [p₁, p₂, q₁, q₂]
    ring
  rw [hjoin']
  calc
    (Polynomial.X - (r₁ : R[X])) * (Polynomial.X - (r₂ : R[X])) * (p₁ * q₂ + p₂ * q₁ - q₁ * q₂)
        = p₁ * ((Polynomial.X - (r₁ : R[X])) * ((Polynomial.X - (r₂ : R[X])) * q₂)) +
          p₂ * ((Polynomial.X - (r₂ : R[X])) * ((Polynomial.X - (r₁ : R[X])) * q₁)) -
          ((Polynomial.X - (r₁ : R[X])) * q₁) * ((Polynomial.X - (r₂ : R[X])) * q₂) := by ring
    _ = p₁ * ((Polynomial.X - (r₁ : R[X])) *
          ((Polynomial.X - (r₂ : R[X]) + (Fintype.card V₂ : R[X])) * p₂)) +
        p₂ * ((Polynomial.X - (r₂ : R[X])) *
          ((Polynomial.X - (r₁ : R[X]) + (Fintype.card V₁ : R[X])) * p₁)) -
        ((Polynomial.X - (r₁ : R[X]) + (Fintype.card V₁ : R[X])) * p₁) *
          ((Polynomial.X - (r₂ : R[X]) + (Fintype.card V₂ : R[X])) * p₂) := by rw [hq₁, hq₂]
    _ = p₁ * p₂ * ((Polynomial.X - (r₁ : R[X])) * (Polynomial.X - (r₂ : R[X])) -
          (Fintype.card V₁ : R[X]) * (Fintype.card V₂ : R[X])) := by ring

/-- Pointwise fraction form of the regular-join characteristic polynomial identity over any field
`K`: for `x ≠ r₁` and `x ≠ r₂`,
`χ_{G₁ ∨ G₂}(x) = (χ_{G₁}(x) * χ_{G₂}(x)) / ((x - r₁) * (x - r₂)) * ((x - r₁)(x - r₂) - |V₁||V₂|)`.
-/
theorem eval_charpoly_adjMatrix_join_of_regular {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree r₁) (h₂ : G₂.IsRegularOfDegree r₂)
    (K : Type*) [Field K] {x : K} (hx₁ : x ≠ r₁) (hx₂ : x ≠ r₂) :
    ((G₁.join G₂).adjMatrix K).charpoly.eval x =
      ((G₁.adjMatrix K).charpoly.eval x * (G₂.adjMatrix K).charpoly.eval x) /
        ((x - r₁) * (x - r₂)) * ((x - r₁) * (x - r₂) - Fintype.card V₁ * Fintype.card V₂) := by
  have hev := congrArg (Polynomial.eval x) (charpoly_adjMatrix_join_of_regular h₁ h₂ K)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_natCast] at hev
  have hden : (x - (r₁ : K)) * (x - (r₂ : K)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂)
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm _ ((x - (r₁ : K)) * (x - (r₂ : K)))]
  exact hev

end RegularJoinCharpoly

/-! ### 4. Energy and Spectra of `m`-Splitting, `m`-Shadow, and Duplicate Graphs -/

section OperationEnergies

private lemma isHermitian_splittingFactorMatrix (m : ℕ) :
    (splittingFactorMatrix m ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext x y
  rcases x with u | i <;> rcases y with v | j
  · obtain rfl : u = () := Subsingleton.elim _ _
    obtain rfl : v = () := Subsingleton.elim _ _
    simp [Matrix.transpose_apply]
  · obtain rfl : u = () := Subsingleton.elim _ _
    simp [Matrix.transpose_apply]
  · obtain rfl : v = () := Subsingleton.elim _ _
    simp [Matrix.transpose_apply]
  · simp [Matrix.transpose_apply]

private lemma adjugate_unit {A : Type*} [CommRing A] (M : Matrix Unit Unit A) :
    M.adjugate = 1 := by
  ext ⟨⟩ ⟨⟩
  rw [Matrix.adjugate_apply, Matrix.one_apply_eq]
  have hmat : M.updateRow () (Pi.single () (1 : A)) = (1 : Matrix Unit Unit A) := by
    ext ⟨⟩ ⟨⟩
    simp
  rw [hmat, Matrix.det_one]

/-- The characteristic polynomial of the `(k + 2) × (k + 2)` splitting factor matrix is
`X ^ k * (X ^ 2 - X - (k + 1))`. -/
theorem charpoly_splittingFactorMatrix_succ (k : ℕ) :
    (splittingFactorMatrix (k + 1) ℝ).charpoly =
      Polynomial.X ^ k * (Polynomial.X ^ 2 - Polynomial.X - ((k + 1 : ℕ) : ℝ[X])) := by
  have hcm :
      (splittingFactorMatrix (k + 1) ℝ).charmatrix =
        Matrix.fromBlocks
          (Matrix.of fun _ _ : Unit ↦ Polynomial.X - 1)
          (-Matrix.vecMulVec (fun _ : Unit ↦ (1 : ℝ[X])) (fun _ : Fin (k + 1) ↦ 1))
          (-Matrix.vecMulVec (fun _ : Fin (k + 1) ↦ (1 : ℝ[X])) (fun _ : Unit ↦ 1))
          (Matrix.diagonal fun _ : Fin (k + 1) ↦ Polynomial.X) := by
    ext (a | i) (b | j)
    · cases a; cases b; simp [Matrix.charmatrix_apply_eq]
    · cases a; simp [Matrix.charmatrix_apply_ne, Matrix.vecMulVec_apply]
    · cases b; simp [Matrix.charmatrix_apply_ne, Matrix.vecMulVec_apply]
    · by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hij]
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_neg_vecMulVec,
    adjugate_unit (Matrix.of fun _ _ : Unit ↦ (Polynomial.X - 1 : ℝ[X]))]
  simp only [Matrix.det_unique, Matrix.of_apply, Matrix.one_mulVec, dotProduct,
    Finset.univ_unique, Finset.card_singleton, Nat.cast_one, one_mul, Matrix.det_diagonal,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.adjugate_diagonal,
    Matrix.mulVec_diagonal, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.sum_const, nsmul_eq_mul, Nat.add_sub_cancel]
  have hpow : (Polynomial.X : ℝ[X]) ^ (k + 1) = Polynomial.X * Polynomial.X ^ k := by ring
  rw [hpow]
  ring

private lemma charpolyEnergy_splittingFactorMatrix (m : ℕ) :
    (splittingFactorMatrix m ℝ).charpolyEnergy = Real.sqrt (1 + 4 * (m : ℝ)) := by
  rw [Matrix.charpolyEnergy_def]
  cases m with
  | zero =>
    have hcm : (splittingFactorMatrix 0 ℝ).charmatrix =
        Matrix.diagonal (fun _ : Unit ⊕ Fin 0 ↦ Polynomial.X - 1) := by
      ext (a | i) (b | j)
      · cases a; cases b; simp [Matrix.charmatrix_apply_eq]
      · exact Fin.elim0 j
      · exact Fin.elim0 i
      · exact Fin.elim0 i
    rw [Matrix.charpoly, hcm, Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_unique,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one, ← map_one Polynomial.C,
      Polynomial.roots_X_sub_C]
    simp
  | succ k =>
    rw [charpoly_splittingFactorMatrix_succ]
    set d : ℝ := Real.sqrt (1 + 4 * ((k + 1 : ℕ) : ℝ))
    have hd_sq : d ^ 2 = 1 + 4 * ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    set μ₁ : ℝ := (1 + d) / 2
    set μ₂ : ℝ := (1 - d) / 2
    have hsum : μ₁ + μ₂ = 1 := by dsimp [μ₁, μ₂]; ring
    have hprod : μ₁ * μ₂ = -((k + 1 : ℕ) : ℝ) := by
      dsimp [μ₁, μ₂]
      nlinarith [hd_sq]
    have hquad :
        Polynomial.X ^ 2 - Polynomial.X - ((k + 1 : ℕ) : ℝ[X]) =
          (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
      calc
        Polynomial.X ^ 2 - Polynomial.X - ((k + 1 : ℕ) : ℝ[X])
            = Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X +
                Polynomial.C (μ₁ * μ₂) := by
          rw [hsum, hprod, map_one, map_neg, map_natCast]
          ring
        _ = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
          rw [map_add, map_mul]
          ring
    rw [hquad,
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_pow, Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.nsmul_singleton, Multiset.map_add, Multiset.map_replicate,
      Multiset.map_singleton, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul,
      abs_zero, mul_zero, zero_add, Multiset.sum_singleton]
    have hd_gt_one : 1 < d := by
      have hpos4 : (0 : ℝ) < 4 * ((k + 1 : ℕ) : ℝ) := by positivity
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < d := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; linarith
    have hμ₂_neg : μ₂ < 0 := by dsimp [μ₂]; linarith
    rw [abs_of_pos hμ₁_pos, abs_of_neg hμ₂_neg]
    dsimp [μ₁, μ₂, d]
    ring

/-- For any finite simple graph `G` and any `m : ℕ`, the `m`-splitting graph
`G.multiSplittingGraph m` has energy `√(1 + 4m) * G.energy`. -/
theorem energy_multiSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (G.multiSplittingGraph m).energy = Real.sqrt (1 + 4 * (m : ℝ)) * G.energy := by
  rw [SimpleGraph.energy_eq_charpolyEnergy,
    ← Matrix.charpolyEnergy_reindex (splittingProdEquiv m V).symm,
    reindex_adjMatrix_multiSplittingGraph,
    charpolyEnergy_kronecker_of_isHermitian (isHermitian_splittingFactorMatrix m)
      G.isHermitian_adjMatrix_real,
    charpolyEnergy_splittingFactorMatrix, ← SimpleGraph.energy_eq_charpolyEnergy]

private def allOnesMatrix (m : ℕ) (R : Type*) [One R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun _ _ ↦ 1

private lemma isHermitian_allOnesMatrix (m : ℕ) : (allOnesMatrix m ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; rfl

private lemma charpoly_allOnesMatrix_succ (k : ℕ) :
    (allOnesMatrix (k + 1) ℝ).charpoly =
      (Polynomial.X - ((k + 1 : ℕ) : ℝ[X])) * Polynomial.X ^ k := by
  have hcm : (allOnesMatrix (k + 1) ℝ).charmatrix =
      Matrix.diagonal (fun _ : Fin (k + 1) ↦ Polynomial.X) -
        Matrix.vecMulVec (fun _ : Fin (k + 1) ↦ (1 : ℝ[X])) (fun _ ↦ 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq, allOnesMatrix, Matrix.vecMulVec_apply]
    · simp [Matrix.charmatrix_apply_ne, hij, allOnesMatrix, Matrix.vecMulVec_apply]
  rw [Matrix.charpoly, hcm, Matrix.det_diagonal_sub_vecMulVec]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.sum_const, nsmul_eq_mul,
    Nat.add_sub_cancel]
  have hpow : (Polynomial.X : ℝ[X]) ^ (k + 1) = Polynomial.X * Polynomial.X ^ k := by ring
  rw [hpow]
  ring

private lemma charpolyEnergy_allOnesMatrix (m : ℕ) :
    (allOnesMatrix m ℝ).charpolyEnergy = (m : ℝ) := by
  rw [Matrix.charpolyEnergy_def]
  cases m with
  | zero =>
    rw [Matrix.charpoly_isEmpty]
    simp
  | succ k =>
    rw [charpoly_allOnesMatrix_succ, ← Polynomial.C_eq_natCast,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (pow_ne_zero _ Polynomial.X_ne_zero)),
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X]
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton,
      Multiset.nsmul_singleton, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
      abs_zero, mul_zero, add_zero]
    exact abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1))

/-- For any finite simple graph `G` and any `m : ℕ`, the `m`-shadow graph `G.shadowGraph m` has
energy `m * G.energy`. -/
theorem energy_shadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (G.shadowGraph m).energy = (m : ℝ) * G.energy := by
  rw [SimpleGraph.energy_eq_charpolyEnergy, SimpleGraph.adjMatrix_shadowGraph]
  change (allOnesMatrix m ℝ ⊗ₖ G.adjMatrix ℝ).charpolyEnergy = _
  rw [charpolyEnergy_kronecker_of_isHermitian (isHermitian_allOnesMatrix m)
      G.isHermitian_adjMatrix_real,
    charpolyEnergy_allOnesMatrix, ← SimpleGraph.energy_eq_charpolyEnergy]

private lemma prod_kronecker_zero_left (s : Multiset ℝ) :
    (Multiset.map (fun b : ℝ ↦ (Polynomial.X : ℝ[X]) - Polynomial.C (0 * b)) s).prod =
      Polynomial.X ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, pow_succ']
    simp

private lemma prod_kronecker_replicate_zero (k : ℕ) (s : Multiset ℝ) :
    (Multiset.map (fun pq : ℝ × ℝ ↦ (Polynomial.X : ℝ[X]) - Polynomial.C (pq.1 * pq.2))
      (Multiset.replicate k (0 : ℝ) ×ˢ s)).prod =
      Polynomial.X ^ (k * s.card) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.cons_product, Multiset.map_add, Multiset.prod_add, ih,
      Multiset.map_map]
    have h0 : (Multiset.map ((fun pq : ℝ × ℝ ↦ (Polynomial.X : ℝ[X]) - Polynomial.C (pq.1 * pq.2))
        ∘ Prod.mk (0 : ℝ)) s).prod = Polynomial.X ^ s.card := by
      simpa only [Function.comp_def] using prod_kronecker_zero_left s
    rw [h0, ← pow_add, Nat.succ_mul, add_comm (k * s.card)]

/-- Exact characteristic polynomial of `G.shadowGraph (k + 1)`:
`χ_{D_{k+1}(G)}(X) = X^(k * |V|) * ∏ i, (X - (k + 1) * λ_i)`. -/
theorem charpoly_shadowGraph_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ((G.shadowGraph (k + 1)).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (k * Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (((k + 1 : ℕ) : ℝ) * G.adjEigenvalues i)) := by
  rw [SimpleGraph.adjMatrix_shadowGraph]
  change (allOnesMatrix (k + 1) ℝ ⊗ₖ G.adjMatrix ℝ).charpoly = _
  rw [Matrix.charpoly_kronecker_of_splits
    (splits_charpoly_of_isHermitian (isHermitian_allOnesMatrix (k + 1)))
    (splits_charpoly_of_isHermitian G.isHermitian_adjMatrix_real)]
  have hroots_one :
      (allOnesMatrix (k + 1) ℝ).charpoly.roots =
        ((k + 1 : ℕ) : ℝ) ::ₘ Multiset.replicate k (0 : ℝ) := by
    rw [charpoly_allOnesMatrix_succ, ← Polynomial.C_eq_natCast,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (pow_ne_zero _ Polynomial.X_ne_zero)),
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X,
      Multiset.nsmul_singleton, Multiset.singleton_add]
  rw [hroots_one, G.roots_charpoly_adjMatrix_real, Multiset.cons_product, Multiset.map_add,
    Multiset.prod_add, prod_kronecker_replicate_zero, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin]
  have htop :
      (Multiset.map (fun pq : ℝ × ℝ ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2))
        (Multiset.map (Prod.mk ((k + 1 : ℕ) : ℝ))
          (Multiset.map G.adjEigenvalues Finset.univ.val))).prod =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (((k + 1 : ℕ) : ℝ) * G.adjEigenvalues i)) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map, Multiset.map_map]
    rfl
  rw [htop, mul_comm]

private def finTwoProdEquiv (V : Type*) : Fin 2 × V ≃ V ⊕ V where
  toFun
    | (0, v) => .inl v
    | (1, v) => .inr v
  invFun
    | .inl v => (0, v)
    | .inr v => (1, v)
  left_inv
    | (0, _) => rfl
    | (1, _) => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

/-- Exact characteristic polynomial of the duplicate graph `G.bipartiteDoubleCover`:
`χ_{D(G)}(X) = (∏ i, (X - λ_i)) * (∏ i, (X + λ_i))`. -/
theorem charpoly_bipartiteDoubleCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.bipartiteDoubleCover.adjMatrix ℝ).charpoly =
      (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i))) *
        (∏ i : Fin (Fintype.card V), (Polynomial.X + Polynomial.C (G.adjEigenvalues i))) := by
  have hadj :
      (G.bipartiteDoubleCover.adjMatrix ℝ).reindex
          (finTwoProdEquiv V).symm (finTwoProdEquiv V).symm =
        (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ ⊗ₖ G.adjMatrix ℝ := by
    ext ⟨i, u⟩ ⟨j, v⟩
    rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    fin_cases i <;> fin_cases j <;> dsimp [finTwoProdEquiv]
    · simp
    · by_cases hadj : G.Adj u v <;> simp [hadj]
    · by_cases hadj : G.Adj u v <;> simp [hadj]
    · simp
  rw [← Matrix.charpoly_reindex (finTwoProdEquiv V).symm, hadj,
    Matrix.charpoly_kronecker_of_splits
      (splits_charpoly_of_isHermitian (⊤ : SimpleGraph (Fin 2)).isHermitian_adjMatrix_real)
      (splits_charpoly_of_isHermitian G.isHermitian_adjMatrix_real)]
  have htop_roots :
      ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).charpoly.roots = {(1 : ℝ), (-1 : ℝ)} := by
    rw [SimpleGraph.charpoly_adjMatrix_top (V := Fin 2) ℝ]
    have hcard : Fintype.card (Fin 2) - 1 = 1 := rfl
    have hX1 : (Polynomial.X - (1 : ℝ[X])) = Polynomial.X - Polynomial.C 1 := by rw [map_one]
    have hXm1 : (Polynomial.X + (1 : ℝ[X])) = Polynomial.X - Polynomial.C (-1) := by
      rw [map_neg, map_one, sub_neg_eq_add]
    rw [hcard, Nat.cast_one, pow_one, hX1, hXm1,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  rw [htop_roots, G.roots_charpoly_adjMatrix_real, Multiset.insert_eq_cons, Multiset.cons_product,
    ← Multiset.cons_zero (-1 : ℝ), Multiset.cons_product, Multiset.zero_product, add_zero,
    Multiset.map_add, Multiset.prod_add]
  have h1 :
      (Multiset.map (fun pq : ℝ × ℝ ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2))
        (Multiset.map (Prod.mk (1 : ℝ))
          (Multiset.map G.adjEigenvalues Finset.univ.val))).prod =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i)) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp [Function.comp_def]
  have h2 :
      (Multiset.map (fun pq : ℝ × ℝ ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2))
        (Multiset.map (Prod.mk (-1 : ℝ))
          (Multiset.map G.adjEigenvalues Finset.univ.val))).prod =
      ∏ i : Fin (Fintype.card V), (Polynomial.X + Polynomial.C (G.adjEigenvalues i)) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp [Function.comp_def, map_neg, sub_neg_eq_add]
  rw [h1, h2]

/-- The bipartite duplicate graph `G.bipartiteDoubleCover` satisfies
`G.bipartiteDoubleCover.energy = 2 * G.energy`. -/
theorem energy_bipartiteDoubleCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.bipartiteDoubleCover.energy = 2 * G.energy := by
  have hne2 : (∏ i : Fin (Fintype.card V),
      (Polynomial.X + Polynomial.C (G.adjEigenvalues i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_add_C_ne_zero _
  rw [SimpleGraph.energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _) hne2
      (charpoly_bipartiteDoubleCover G),
    ← G.charpoly_adjMatrix_real_eq_prod, ← Matrix.charpolyEnergy_def,
    ← SimpleGraph.energy_eq_charpolyEnergy]
  have h2 :
      ((∏ i : Fin (Fintype.card V),
          (Polynomial.X + Polynomial.C (G.adjEigenvalues i))).roots.map abs).sum = G.energy := by
    have hpow := Matrix.sum_abs_roots_prod_X_add_C_pow Finset.univ G.adjEigenvalues (fun _ ↦ 1)
    simp only [pow_one, Nat.cast_one, one_mul, ← SimpleGraph.energy_def] at hpow
    exact hpow
  rw [h2]
  ring

end OperationEnergies

end Papers.arxiv_2104_12082
