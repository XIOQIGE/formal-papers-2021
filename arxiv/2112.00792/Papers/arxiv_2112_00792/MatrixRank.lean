module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hitting Set Generators, Matrix Rank, and Weak Lossless Rank Condensers

This module formalizes Section 2.2 (Polynomial Identity Testing) and Section 2.3 (Matrix Rank and
Rank Condensers, except `lem:vanish on matrix generator`, which is proved in `Bideterminants.lean`
from the straightening law) of Andrews and Forbes (arXiv:2112.00792).

## Main definitions

* `Papers.arxiv_2112_00792.IsHittingSet`: a hitting set `H ⊆ F^n` for a class `C ⊆ F[x]`.
* `Papers.arxiv_2112_00792.IsHittingSetGenerator`: a polynomial map `G : F^ℓ → F^n` hitting a
  class `C ⊆ F[x]`.
* `Papers.arxiv_2112_00792.matrixGenerator`: Construction `cons:matrix generator`, the bilinear
  matrix multiplication generator `G_{n,m,r}(Y, Z) = Y Z`.
* `Papers.arxiv_2112_00792.IsWeakLosslessRankCondenser`: Definition `def:rank condenser`.
* `Papers.arxiv_2112_00792.vandermondeCondenser`: the rank condenser matrix
  `W_ω(α)_{i,j} = (ω^i α)^j`.

## Main results

* `Papers.arxiv_2112_00792.seed_length_lower_bound` (`lem:seed length lb`): any degree-`d`
  hitting set generator for a class containing all linear polynomials satisfies
  `n ≤ Nat.choose (ℓ + d) d`.
* `Papers.arxiv_2112_00792.rank_ge_iff_exists_minor_ne_zero` and
  `Papers.arxiv_2112_00792.rank_lt_iff_forall_minor_eq_zero`: minor characterization of matrix
  rank.
* `Papers.arxiv_2112_00792.matrixGenerator_surjective_rank_le`,
  `Papers.arxiv_2112_00792.matrixGenerator_support_card_le`,
  `Papers.arxiv_2112_00792.matrixGenerator_totalDegree_le`,
  `Papers.arxiv_2112_00792.matrixGenerator_formula`: Lemma `lem:matrix generator`.
* `Papers.arxiv_2112_00792.rank_condenser_construction` (`lem:rank condenser construction`):
  `{W_ω(α) : α ∈ S}` is a weak `(r, r(n - r))`-lossless rank condenser whenever `ω^0, ..., ω^{n-1}`
  are distinct and `0 ∉ S`.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Matrix Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Section 2.2: Hitting Sets and Hitting Set Generators -/

section PIT

variable {F : Type*} [Field F] {n ℓ : ℕ}

/-- A set `H ⊆ F^n` is a hitting set for a class `C ⊆ F[x_1, ..., x_n]` if every nonzero
polynomial in `C` does not vanish identically on `H`. -/
@[expose] def IsHittingSet (C : Set (MvPolynomial (Fin n) F)) (H : Set (Fin n → F)) : Prop :=
  ∀ f ∈ C, f ≠ 0 → ∃ α ∈ H, MvPolynomial.eval α f ≠ 0

/-- A polynomial map `G : Fin n → MvPolynomial (Fin ℓ) F` is a hitting set generator for a class
`C ⊆ F[x_1, ..., x_n]` if composing every nonzero `f ∈ C` with `G` produces a nonzero polynomial
in `F[y_1, ..., y_ℓ]`. -/
@[expose] def IsHittingSetGenerator (C : Set (MvPolynomial (Fin n) F))
    (G : Fin n → MvPolynomial (Fin ℓ) F) : Prop :=
  ∀ f ∈ C, f ≠ 0 → MvPolynomial.aeval G f ≠ 0

/-- The degree of a polynomial map `G : Fin n → MvPolynomial (Fin ℓ) F`. -/
@[expose] noncomputable def generatorDegree (G : Fin n → MvPolynomial (Fin ℓ) F) : ℕ :=
  Finset.univ.sup fun i => (G i).totalDegree

/-- The finite set of exponent tuples `Fin ℓ → ℕ` of total sum at most `d`. -/
private def boundedExps : (ℓ d : ℕ) → Finset (Fin ℓ → ℕ)
  | 0, _ => {Fin.elim0}
  | _ + 1, 0 => {fun _ => 0}
  | ℓ + 1, d + 1 =>
    (boundedExps ℓ (d + 1)).image (Fin.cons 0) ∪
      (boundedExps (ℓ + 1) d).image (fun f => Function.update f 0 (f 0 + 1))

private theorem mem_boundedExps :
    ∀ {ℓ d : ℕ} {f : Fin ℓ → ℕ}, f ∈ boundedExps ℓ d ↔ ∑ i, f i ≤ d
  | 0, d, f => by
    simp [boundedExps, Subsingleton.elim f Fin.elim0]
  | ℓ + 1, 0, f => by
    simp only [boundedExps, Finset.mem_singleton, Nat.le_zero, Finset.sum_eq_zero_iff,
      Finset.mem_univ, true_implies]
    exact ⟨fun h i => by rw [h], fun h => funext h⟩
  | ℓ + 1, d + 1, f => by
    simp only [boundedExps, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
      · rw [mem_boundedExps] at hg
        simpa [Fin.sum_univ_succ] using hg
      · rw [mem_boundedExps] at hg
        have hsum : ∑ i : Fin (ℓ + 1), Function.update g 0 (g 0 + 1) i = (∑ i, g i) + 1 := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp [Function.update]
          ring
        omega
    · intro hf
      by_cases h0 : f 0 = 0
      · left
        refine ⟨fun i => f i.succ, ?_, ?_⟩
        · rw [mem_boundedExps]
          rw [Fin.sum_univ_succ, h0, zero_add] at hf
          exact hf
        · ext i
          refine Fin.cases ?_ (fun j => rfl) i
          simp [h0]
      · right
        refine ⟨Function.update f 0 (f 0 - 1), ?_, ?_⟩
        · rw [mem_boundedExps]
          have hsum : ∑ i : Fin (ℓ + 1), Function.update f 0 (f 0 - 1) i + 1 = ∑ i, f i := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
            omega
          omega
        · ext i
          refine Fin.cases ?_ (fun j => by simp [Function.update]) i
          simp only [Function.update_self]
          omega

private theorem card_boundedExps : ∀ ℓ d : ℕ, (boundedExps ℓ d).card = Nat.choose (ℓ + d) d
  | 0, d => by simp [boundedExps]
  | ℓ + 1, 0 => by simp [boundedExps]
  | ℓ + 1, d + 1 => by
    have hdisj : Disjoint ((boundedExps ℓ (d + 1)).image (Fin.cons 0))
        ((boundedExps (ℓ + 1) d).image (fun f => Function.update f 0 (f 0 + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.1 hx1 with ⟨g, _, rfl⟩
      rcases Finset.mem_image.1 hx2 with ⟨h, _, hEq⟩
      have h0 := congrArg (fun u => u 0) hEq
      simp [Function.update] at h0
    have hinj1 : Function.Injective (fun g : Fin ℓ → ℕ => Fin.cons (α := fun _ => ℕ) 0 g) := by
      intro a b hab
      ext i
      simpa using congrArg (fun u => u i.succ) hab
    have hinj2 : Function.Injective
        (fun f : Fin (ℓ + 1) → ℕ => Function.update f 0 (f 0 + 1)) := by
      intro a b hab
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h0 := congrArg (fun u => u 0) hab
        simpa [Function.update] using h0
      · have hj := congrArg (fun u => u j.succ) hab
        simpa [Function.update, Fin.succ_ne_zero] using hj
    rw [boundedExps, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      card_boundedExps ℓ (d + 1), card_boundedExps (ℓ + 1) d]
    have h1 : ℓ + 1 + (d + 1) = (ℓ + d + 1) + 1 := by omega
    have h2 : ℓ + (d + 1) = ℓ + d + 1 := by omega
    have h3 : ℓ + 1 + d = ℓ + d + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ (ℓ + d + 1) d, add_comm]

/-- **Lemma `lem:seed length lb` (Andrews–Forbes, §2.2).**
If `C ⊆ F[x_1, ..., x_n]` contains all homogeneous linear polynomials and `G : F^ℓ → F^n` is a
hitting set generator for `C` of degree at most `d`, then `n ≤ Nat.choose (ℓ + d) d`. -/
theorem seed_length_lower_bound {C : Set (MvPolynomial (Fin n) F)}
    (hlin : ∀ c : Fin n → F, (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) ∈ C)
    {G : Fin n → MvPolynomial (Fin ℓ) F} {d : ℕ}
    (hG : IsHittingSetGenerator C G) (hdeg : ∀ i, (G i).totalDegree ≤ d) :
    n ≤ Nat.choose (ℓ + d) d := by
  by_contra hlt
  push Not at hlt
  let S := boundedExps ℓ d
  have hS : S.card < n := by rwa [card_boundedExps]
  let φ : (Fin n → F) →ₗ[F] (S → F) :=
    { toFun := fun c m =>
        (∑ i, MvPolynomial.C (c i) * G i).coeff (Finsupp.equivFunOnFinite.symm m.1)
      map_add' := fun a b => by
        ext m
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        ext m
        simp [MvPolynomial.C_mul, mul_assoc, Finset.mul_sum] }
  have hfin : Module.finrank F (S → F) < Module.finrank F (Fin n → F) := by
    simpa [Module.finrank_pi, Fintype.card_coe] using hS
  have hnotinj : ¬ Function.Injective φ := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hfin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨c, hc_ker, hc_ne⟩
  let L : MvPolynomial (Fin n) F := ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i
  have hL_ne : L ≠ 0 := by
    rcases Function.ne_iff.1 hc_ne with ⟨i₀, hi₀⟩
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff (Finsupp.single i₀ 1)) h0
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hzero0 : (0 : MvPolynomial (Fin n) F).coeff (Finsupp.single i₀ 1) = 0 := by simp
    rw [hzero0] at hcoeff
    have hsingle : ∀ i : Fin n,
        (MvPolynomial.C (c i) * MvPolynomial.X i).coeff (Finsupp.single i₀ 1) =
          if i = i₀ then c i₀ else 0 := by
      intro i
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · exfalso
        have := congrArg (fun f : Fin n →₀ ℕ => f i) h1
        simp [h2] at this
      · subst h2; exact absurd rfl h1
      · simp
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
    exact hi₀ hcoeff
  have haeval : MvPolynomial.aeval G L = 0 := by
    have hEq : MvPolynomial.aeval G L = ∑ i, MvPolynomial.C (c i) * G i := by
      simp [L, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
    rw [hEq]
    ext e
    have h0e : (0 : MvPolynomial (Fin ℓ) F).coeff e = 0 := by simp
    rw [h0e]
    by_cases he : ∑ j : Fin ℓ, e j ≤ d
    · have hmem : (fun j => e j) ∈ S := mem_boundedExps.2 he
      have h0 := congrArg (fun v : S → F => v ⟨fun j => e j, hmem⟩) (LinearMap.mem_ker.1 hc_ker)
      simpa [φ] using h0
    · rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MvPolynomial.coeff_C_mul]
      have hgt : (G i).totalDegree < e.sum (fun _ k => k) := by
        have hsum : e.sum (fun _ k => k) = ∑ j : Fin ℓ, e j :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        have hle := hdeg i
        omega
      have hzero : (G i).coeff e = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hne)
        omega
      rw [hzero, mul_zero]
  exact hG L (hlin c) hL_ne haeval

end PIT

/-! ### Section 2.3: Matrix Rank and the Matrix Multiplication Generator -/

section MatrixGenerator

/-- **Matrix rank via minors (Andrews–Forbes, §2.3).**
Over a field `F`, `rank A ≥ r` iff some `r × r` minor of `A` is nonzero. -/
theorem rank_ge_iff_exists_minor_ne_zero {F : Type*} [Field F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (r : ℕ) :
    r ≤ A.rank ↔ ∃ (e₁ : Fin r ↪ Fin n) (e₂ : Fin r ↪ Fin m), (A.submatrix e₁ e₂).det ≠ 0 := by
  refine ⟨fun hr => ?_, fun ⟨e₁, e₂, hdet⟩ => ?_⟩
  · obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F A.row
    have : Finite κ := Finite.of_injective a ha
    have : Fintype κ := Fintype.ofFinite κ
    have hcard : A.rank = Fintype.card κ := by
      rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan,
        Matrix.rank_eq_finrank_span_row]
    let e₁ : Fin r ↪ Fin n :=
      ((Fin.castLEEmb (hcard ▸ hr)).trans (Fintype.equivFin κ).symm.toEmbedding).trans ⟨a, ha⟩
    have hrow : LinearIndependent F (A.submatrix e₁ id).row :=
      hli.comp _ (Fin.castLEEmb _ |>.trans (Fintype.equivFin κ).symm.toEmbedding).injective
    obtain ⟨ι, b, hb, hspan', hli'⟩ := exists_linearIndependent' F (A.submatrix e₁ id).col
    have : Finite ι := Finite.of_injective b hb
    have : Fintype ι := Fintype.ofFinite ι
    have hcard' : Fintype.card (Fin r) = Fintype.card ι := by
      rw [linearIndependent_iff_card_eq_finrank_span.1 hli', Set.finrank, hspan',
        ← Matrix.rank_eq_finrank_span_cols, hrow.rank_matrix]
    let e₂ : Fin r ↪ Fin m := (Fintype.equivOfCardEq hcard').toEmbedding.trans ⟨b, hb⟩
    have hcol : LinearIndependent F ((A.submatrix e₁ id).submatrix id e₂).col :=
      hli'.comp _ (Fintype.equivOfCardEq hcard').injective
    refine ⟨e₁, e₂, ?_⟩
    rw [Matrix.submatrix_submatrix] at hcol
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_col_iff_isUnit.1 hcol)).ne_zero
  · have hunit : IsUnit (A.submatrix e₁ e₂) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    have hrank_sub : (A.submatrix e₁ e₂).rank = r := by
      rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]
    have hle : (A.submatrix e₁ e₂).rank ≤ A.rank := by
      let P : Matrix (Fin r) (Fin n) F := Matrix.of fun i k => if e₁ i = k then 1 else 0
      let Q : Matrix (Fin m) (Fin r) F := Matrix.of fun l j => if l = e₂ j then 1 else 0
      have hfac : A.submatrix e₁ e₂ = P * A * Q := by
        ext i j
        simp [P, Q, Matrix.mul_apply]
      rw [hfac]
      exact (Matrix.rank_mul_le_left (P * A) Q).trans (Matrix.rank_mul_le_right P A)
    omega

/-- **Matrix rank `< r` via vanishing minors (Andrews–Forbes, §2.3).**
Over a field `F`, `rank A < r` iff every `r × r` minor of `A` vanishes (for `r ≥ 1`, or for all
`r : ℕ` phrased as `A.rank < r ↔ ∀ e₁ e₂, (A.submatrix e₁ e₂).det = 0`). -/
theorem rank_lt_iff_forall_minor_eq_zero {F : Type*} [Field F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (r : ℕ) :
    A.rank < r ↔ ∀ (e₁ : Fin r ↪ Fin n) (e₂ : Fin r ↪ Fin m), (A.submatrix e₁ e₂).det = 0 := by
  rw [← not_le, rank_ge_iff_exists_minor_ne_zero]
  push Not
  rfl

/-- **Construction `cons:matrix generator` (Andrews–Forbes, §2.3).**
The bilinear matrix multiplication generator `G_{n,m,r}(Y, Z)_{i,j} = (Y Z)_{i,j}` viewed as a tuple
of polynomials in `MvPolynomial ((Fin n × Fin r) ⊕ (Fin r × Fin m)) R`. -/
@[expose] noncomputable def matrixGenerator (n m r : ℕ) (R : Type*) [CommRing R] :
    Fin n × Fin m → MvPolynomial ((Fin n × Fin r) ⊕ (Fin r × Fin m)) R :=
  fun p => ∑ k : Fin r, MvPolynomial.X (Sum.inl (p.1, k)) * MvPolynomial.X (Sum.inr (k, p.2))

theorem matrixGenerator_def (n m r : ℕ) (R : Type*) [CommRing R] (p : Fin n × Fin m) :
    matrixGenerator n m r R p =
      ∑ k : Fin r, MvPolynomial.X (Sum.inl (p.1, k)) * MvPolynomial.X (Sum.inr (k, p.2)) := rfl

/-- Evaluating `matrixGenerator n m r R` at a pair of matrices `(Y, Z)` yields `Y * Z`. -/
theorem eval_matrixGenerator {R : Type*} [CommRing R] {n m r : ℕ}
    (Y : Matrix (Fin n) (Fin r) R) (Z : Matrix (Fin r) (Fin m) R) (i : Fin n) (j : Fin m) :
    MvPolynomial.eval (Sum.elim (fun p => Y p.1 p.2) (fun q => Z q.1 q.2))
      (matrixGenerator n m r R (i, j)) = (Y * Z) i j := by
  simp [matrixGenerator, Matrix.mul_apply]

/-- **Lemma `lem:matrix generator` (1).**
The image of `G_{n,m,r}` contains every `n × m` matrix of rank at most `r`. -/
theorem matrixGenerator_surjective_rank_le {F : Type*} [Field F] {n m r : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (hA : A.rank ≤ r) :
    ∃ (Y : Matrix (Fin n) (Fin r) F) (Z : Matrix (Fin r) (Fin m) F),
      ∀ i j, MvPolynomial.eval (Sum.elim (fun p => Y p.1 p.2) (fun q => Z q.1 q.2))
        (matrixGenerator n m r F (i, j)) = A i j := by
  rcases A.exists_eq_mul_rank with ⟨C, D, hCD⟩
  let Y : Matrix (Fin n) (Fin r) F := Matrix.of fun i k =>
    if hk : k.1 < A.rank then C i ⟨k.1, hk⟩ else 0
  let Z : Matrix (Fin r) (Fin m) F := Matrix.of fun k j =>
    if hk : k.1 < A.rank then D ⟨k.1, hk⟩ j else 0
  refine ⟨Y, Z, fun i j => ?_⟩
  rw [eval_matrixGenerator, Matrix.mul_apply, hCD, Matrix.mul_apply]
  have hsum : ∑ k : Fin r, Y i k * Z k j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < A.rank), Y i k * Z k j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    have hge : ¬ k.1 < A.rank := fun h => hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
    simp [Y, Z, hge]
  rw [hsum]
  refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.1 hk).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin A.rank → ℕ) h))
    (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hA⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun k hk => ?_)
  have hk' : k.1 < A.rank := (Finset.mem_filter.1 hk).2
  simp [Y, Z, hk']

/-- **Lemma `lem:matrix generator` (2a) (sparsity).**
Each coordinate of `G_{n,m,r}(Y, Z)` has at most `r` (hence at most `2r`) monomials. -/
theorem matrixGenerator_support_card_le {R : Type*} [CommRing R] {n m r : ℕ}
    (p : Fin n × Fin m) :
    (matrixGenerator n m r R p).support.card ≤ r := by
  classical
  have hsub : (matrixGenerator n m r R p).support ⊆
      Finset.univ.image (fun k : Fin r =>
        Finsupp.single (Sum.inl (p.1, k) : (Fin n × Fin r) ⊕ (Fin r × Fin m)) 1 +
          Finsupp.single (Sum.inr (k, p.2)) 1) := by
    intro e he
    rw [MvPolynomial.mem_support_iff, matrixGenerator, MvPolynomial.coeff_sum] at he
    have hex : ∃ k ∈ (Finset.univ : Finset (Fin r)),
        (MvPolynomial.X (Sum.inl (p.1, k)) *
          MvPolynomial.X (Sum.inr (k, p.2)) : MvPolynomial _ R).coeff e ≠ 0 := by
      by_contra hall
      push Not at hall
      exact he (Finset.sum_eq_zero hall)
    rcases hex with ⟨k, _, hk⟩
    have hX : (MvPolynomial.X (Sum.inl (p.1, k)) *
        MvPolynomial.X (Sum.inr (k, p.2)) : MvPolynomial _ R) =
        MvPolynomial.monomial
          (Finsupp.single (Sum.inl (p.1, k)) 1 + Finsupp.single (Sum.inr (k, p.2)) 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hX, MvPolynomial.coeff_monomial] at hk
    split_ifs at hk with hEq
    · exact Finset.mem_image.2 ⟨k, Finset.mem_univ k, hEq⟩
    · exact absurd rfl hk
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- **Lemma `lem:matrix generator` (2b) (degree).**
Each coordinate of `G_{n,m,r}(Y, Z)` has total degree at most `2`. -/
theorem matrixGenerator_totalDegree_le {R : Type*} [CommRing R] {n m r : ℕ}
    (p : Fin n × Fin m) :
    (matrixGenerator n m r R p).totalDegree ≤ 2 := by
  unfold matrixGenerator
  have hdegX : ∀ v : (Fin n × Fin r) ⊕ (Fin r × Fin m),
      (MvPolynomial.X v : MvPolynomial _ R).totalDegree ≤ 1 := fun v => by
    rw [MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le (Finsupp.single v 1) (1 : R)).trans (by simp)
  have hsum_le : ∀ s : Finset (Fin r),
      (∑ k ∈ s, (MvPolynomial.X (Sum.inl (p.1, k)) *
        MvPolynomial.X (Sum.inr (k, p.2)) : MvPolynomial _ R)).totalDegree ≤ 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s' hk ih =>
      rw [Finset.sum_cons]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
      calc (MvPolynomial.X (Sum.inl (p.1, k)) *
            MvPolynomial.X (Sum.inr (k, p.2)) : MvPolynomial _ R).totalDegree
          ≤ (MvPolynomial.X (Sum.inl (p.1, k)) : MvPolynomial _ R).totalDegree +
              (MvPolynomial.X (Sum.inr (k, p.2)) : MvPolynomial _ R).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + 1 := add_le_add (hdegX _) (hdegX _)
        _ = 2 := rfl
  exact hsum_le Finset.univ

/-- Equivalence flattening the `(Y, Z)` seed variables into `Fin (n * r + r * m)`. -/
@[expose] def matrixSeedEquiv (n m r : ℕ) :
    ((Fin n × Fin r) ⊕ (Fin r × Fin m)) ≃ Fin (n * r + r * m) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- **Lemma `lem:matrix generator` (3) (product-depth-1 formula for each coordinate).**
Each coordinate `(i, j)` of `G_{n,m,r}(Y, Z)` is computed by an explicit ΣΠ formula of product-depth
at most `1` and `3 * r + 1` nodes (with `r` binary product gates and `1` top sum gate). -/
@[expose] def matrixGeneratorFormula (n m r : ℕ) (R : Type*) [CommRing R]
    (p : Fin n × Fin m) : SPFormula R (n * r + r * m) :=
  SPFormula.add (fun _ : Fin r => (1 : R)) fun k =>
    SPFormula.mul ![Formula.input (matrixSeedEquiv n m r (Sum.inl (p.1, k))),
      Formula.input (matrixSeedEquiv n m r (Sum.inr (k, p.2)))]

theorem polynomial_matrixGeneratorFormula {R : Type*} [CommRing R] {n m r : ℕ}
    (p : Fin n × Fin m) :
    (matrixGeneratorFormula n m r R p).polynomial =
      MvPolynomial.rename (matrixSeedEquiv n m r) (matrixGenerator n m r R p) := by
  simp [matrixGeneratorFormula, matrixGenerator, SPFormula.polynomial_add,
    SPFormula.polynomial_mul, Fin.prod_univ_two, map_sum, map_mul, MvPolynomial.rename_X]

theorem productDepth_matrixGeneratorFormula_le {R : Type*} [CommRing R] {n m r : ℕ}
    (p : Fin n × Fin m) :
    (matrixGeneratorFormula n m r R p).productDepth ≤ 1 := by
  unfold matrixGeneratorFormula SPFormula.productDepth SPFormula.add SPFormula.mul
  simp only [Formula.depthWith_gate, SigmaPiOp.mulCost_add, add_zero]
  refine Finset.sup_le fun k _ => ?_
  simp only [SigmaPiOp.mulCost_mul]
  have h0 : (Finset.univ.sup fun j : Fin 2 =>
      (![Formula.input (matrixSeedEquiv n m r (Sum.inl (p.1, k))),
        Formula.input (matrixSeedEquiv n m r (Sum.inr (k, p.2)))] j :
        SPFormula R (n * r + r * m)).depthWith SigmaPiOp.mulCost) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by fin_cases j <;> simp)
  rw [h0]

theorem nodeCount_matrixGeneratorFormula {R : Type*} [CommRing R] {n m r : ℕ}
    (p : Fin n × Fin m) :
    (matrixGeneratorFormula n m r R p).nodeCount = 3 * r + 1 := by
  unfold matrixGeneratorFormula SPFormula.add SPFormula.mul
  simp only [Formula.nodeCount_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Formula.nodeCount_input, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, SigmaPiOp.arity]
  omega

end MatrixGenerator

/-! ### Section 2.3: Weak Lossless Rank Condensers -/

section RankCondenser

variable {F : Type*} [Field F]

/-- **Definition `def:rank condenser` (Andrews–Forbes, §2.3).**
A finite collection `E ⊆ F^{t × n}` of matrices is a weak `(r, L)`-lossless rank condenser if for
every `A ∈ F^{n × r}` of full column rank `r`, at most `L` matrices `M ∈ E` satisfy
`rank(M A) < r`. -/
@[expose] def IsWeakLosslessRankCondenser {t n : ℕ} (r L : ℕ)
    (E : Finset (Matrix (Fin t) (Fin n) F)) : Prop :=
  ∀ A : Matrix (Fin n) (Fin r) F, A.rank = r →
    (E.filter fun M => (M * A).rank < r).card ≤ L

/-- The polynomial rank condenser matrix `W_ω(x) ∈ F[x]^{r × n}` with entries
`(W_ω(x))_{i,j} = (ω^i x)^j`. -/
@[expose] noncomputable def vandermondeCondenserPoly (r n : ℕ) (ω : F) :
    Matrix (Fin r) (Fin n) (Polynomial F) :=
  Matrix.of fun i j => (Polynomial.C (ω ^ (i : ℕ)) * Polynomial.X) ^ (j : ℕ)

/-- The evaluated rank condenser matrix `W_ω(α) ∈ F^{r × n}` with entries
`(W_ω(α))_{i,j} = (ω^i α)^j`. -/
@[expose] def vandermondeCondenser (r n : ℕ) (ω α : F) : Matrix (Fin r) (Fin n) F :=
  Matrix.of fun i j => (ω ^ (i : ℕ) * α) ^ (j : ℕ)

theorem vandermondeCondenser_def (r n : ℕ) (ω α : F) :
    vandermondeCondenser r n ω α =
      Matrix.of fun (i : Fin r) (j : Fin n) => (ω ^ (i : ℕ) * α) ^ (j : ℕ) := rfl

/-- Evaluating `vandermondeCondenserPoly r n ω` at `α` yields `vandermondeCondenser r n ω α`. -/
theorem map_evalRingHom_vandermondeCondenserPoly (r n : ℕ) (ω α : F) :
    (vandermondeCondenserPoly r n ω).map (Polynomial.evalRingHom α) =
      vandermondeCondenser r n ω α := by
  ext i j
  simp [vandermondeCondenserPoly, vandermondeCondenser]

/-- If `ω` has finite multiplicative order at least `n`, then `j ↦ ω^j` is injective on `Fin n`. -/
theorem pow_injective_of_orderOf_ge {n : ℕ} {ω : F} (hord : n ≤ orderOf ω) :
    Function.Injective (fun j : Fin n => ω ^ (j : ℕ)) := by
  intro a b hab
  have hω : ω ≠ 0 := by
    intro h0
    subst h0
    have h1 : orderOf (0 : F) = 0 := orderOf_zero F
    by_cases hn : n = 0
    · subst hn; exact Fin.elim0 a
    · omega
  wlog hle : (a : ℕ) ≤ b generalizing a b
  · exact (this hab.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : (a : ℕ) < b := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
  have hpow : ω ^ ((b : ℕ) - a) = 1 := by
    have hab' : ω ^ (a : ℕ) = ω ^ (b : ℕ) := hab
    have hmul : ω ^ (a : ℕ) * ω ^ ((b : ℕ) - a) = ω ^ (a : ℕ) * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hab']
    exact mul_left_cancel₀ (pow_ne_zero _ hω) hmul
  have hle_ord : orderOf ω ≤ (b : ℕ) - a := orderOf_le_of_pow_eq_one (by omega) hpow
  omega

/-- If `ω ≠ 0` has infinite multiplicative order (`orderOf ω = 0`), then `j ↦ ω^j` is injective on
`Fin n`. -/
theorem pow_injective_of_orderOf_eq_zero {n : ℕ} {ω : F} (hω : ω ≠ 0) (hord : orderOf ω = 0) :
    Function.Injective (fun j : Fin n => ω ^ (j : ℕ)) := by
  intro a b hab
  wlog hle : (a : ℕ) ≤ b generalizing a b
  · exact (this hab.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : (a : ℕ) < b := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
  have hpow : ω ^ ((b : ℕ) - a) = 1 := by
    have hab' : ω ^ (a : ℕ) = ω ^ (b : ℕ) := hab
    have hmul : ω ^ (a : ℕ) * ω ^ ((b : ℕ) - a) = ω ^ (a : ℕ) * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hab']
    exact mul_left_cancel₀ (pow_ne_zero _ hω) hmul
  have hfin : IsOfFinOrder ω := isOfFinOrder_iff_pow_eq_one.2 ⟨(b : ℕ) - a, by omega, hpow⟩
  exact absurd hord (Nat.pos_iff_ne_zero.1 hfin.orderOf_pos)

/-- Column-echelon reduction: every full-column-rank `n × r` matrix `A` over a field `F` can be
right-multiplied by an invertible `r × r` matrix `U` so that `B = A * U` has strictly increasing
pivot rows `p : Fin r ↪o Fin n` with `B (p k) k ≠ 0` and `B i k = 0` for all `i < p k`. -/
private theorem exists_column_echelon {n : ℕ} :
    ∀ {r : ℕ} (A : Matrix (Fin n) (Fin r) F),
      LinearIndependent F A.col →
      ∃ (U : Matrix (Fin r) (Fin r) F) (p : Fin r ↪o Fin n),
        U.det ≠ 0 ∧
        (∀ k, (A * U) (p k) k ≠ 0) ∧
        (∀ k i, i < p k → (A * U) i k = 0)
  | 0, _, _ =>
    ⟨1, ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, @fun a _ => Fin.elim0 a⟩,
      by simp, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | r + 1, A, hli => by
    classical
    -- Column `0` is nonzero, so `A` has at least one nonzero row.
    have hcol0 : A.col 0 ≠ 0 := hli.ne_zero 0
    have hex_row : ∃ i : Fin n, ∃ j : Fin (r + 1), A i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hcol0 (funext fun i => h i 0)
    -- Let `i₀` be the minimal row with a nonzero entry.
    let S : Finset (Fin n) := Finset.univ.filter fun i => ∃ j, A i j ≠ 0
    have hS : S.Nonempty := by
      rcases hex_row with ⟨i, hj⟩
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hj⟩⟩
    let i₀ : Fin n := S.min' hS
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
    have hi₀_min : ∀ i < i₀, ∀ j, A i j = 0 := by
      intro i hi j
      by_contra hne
      have himem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, j, hne⟩
      exact not_le_of_gt hi (Finset.min'_le S i himem)
    rcases (Finset.mem_filter.1 hi₀_mem).2 with ⟨j₀, hj₀⟩
    -- Step 1: swap column `0` with `j₀` via permutation matrix `P`.
    let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 j₀
    let P : Matrix (Fin (r + 1)) (Fin (r + 1)) F := (1 : Matrix _ _ F).submatrix id σ
    have hP_det : P.det ≠ 0 := by
      have hPt : P.transpose = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F).submatrix σ id := by
        ext a b
        simp [P, Matrix.one_apply, eq_comm]
      rw [← Matrix.det_transpose, hPt, Matrix.det_permute, Matrix.det_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] <;> simp
    let A₁ : Matrix (Fin n) (Fin (r + 1)) F := A * P
    have hA₁_entry : ∀ i j, A₁ i j = A i (σ j) := by
      intro i j
      simp only [A₁, P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ j)]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    have hA₁_piv : A₁ i₀ 0 ≠ 0 := by
      rw [hA₁_entry]
      simpa [σ] using hj₀
    have hA₁_lt : ∀ i < i₀, ∀ j, A₁ i j = 0 := fun i hi j => by
      rw [hA₁_entry]; exact hi₀_min i hi (σ j)
    -- Step 2: clear row `i₀` in columns `j > 0` by upper-triangular matrix `E`.
    let E : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
      Matrix.of fun a b =>
        if a = b then 1 else if a = 0 then -(A₁ i₀ b / A₁ i₀ 0) else 0
    have hE_tri : E.BlockTriangular id := by
      intro a b hab
      simp only [E, Matrix.of_apply]
      have hne : a ≠ b := ne_of_gt hab
      have ha0 : a ≠ 0 := by
        intro h0; subst h0; exact not_lt_of_ge (Fin.zero_le b) hab
      simp [hne, ha0]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hE_tri]
      simp [E]
    let A₂ : Matrix (Fin n) (Fin (r + 1)) F := A₁ * E
    have hA₂_col0 : ∀ i, A₂ i 0 = A₁ i 0 := by
      intro i
      simp only [A₂, Matrix.mul_apply]
      rw [Finset.sum_eq_single 0]
      · simp [E]
      · intro k _ hk0
        have hk : k ≠ 0 := hk0
        simp [E, hk]
      · simp
    have hA₂_col_succ : ∀ i (j : Fin r),
        A₂ i j.succ = A₁ i j.succ - (A₁ i₀ j.succ / A₁ i₀ 0) * A₁ i 0 := by
      intro i j
      simp only [A₂, Matrix.mul_apply]
      rw [Fin.sum_univ_succ]
      have htail : ∑ k : Fin r, A₁ i k.succ * E k.succ j.succ = A₁ i j.succ := by
        rw [Finset.sum_eq_single j]
        · simp [E]
        · intro k _ hkj
          have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
          simp [E, hne, Fin.succ_ne_zero]
        · simp
      rw [htail]
      simp [E, (Fin.succ_ne_zero j).symm]
      ring
    have hA₂_piv : A₂ i₀ 0 ≠ 0 := by rw [hA₂_col0]; exact hA₁_piv
    have hA₂_lt : ∀ i < i₀, ∀ j, A₂ i j = 0 := by
      intro i hi j
      refine Fin.cases ?_ (fun k => ?_) j
      · rw [hA₂_col0]; exact hA₁_lt i hi 0
      · rw [hA₂_col_succ, hA₁_lt i hi k.succ, hA₁_lt i hi 0]; ring
    have hA₂_row_i₀ : ∀ j : Fin r, A₂ i₀ j.succ = 0 := by
      intro j
      rw [hA₂_col_succ, div_mul_cancel₀ _ hA₁_piv, sub_self]
    -- The columns of `A₂ = A * (P * E)` are still linearly independent.
    have hPE_det : (P * E).det ≠ 0 := by
      rw [Matrix.det_mul, hE_det, mul_one]; exact hP_det
    have hA₂_li : LinearIndependent F A₂.col := by
      have hA₂_eq : A₂ = A * (P * E) := by simp [A₂, A₁, Matrix.mul_assoc]
      have hunit : IsUnit (P * E) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hPE_det)
      rcases hunit with ⟨u, hu⟩
      have hsum_col : ∀ (M : Matrix (Fin n) (Fin (r + 1)) F) (g : Fin (r + 1) → F),
          ∑ k, g k • M.col k = M.mulVec g := by
        intro M g
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro g hg
      have hmul : A.mulVec ((P * E).mulVec g) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hA₂_eq, ← hsum_col A₂ g, hg]
      have hPEg : (P * E).mulVec g = 0 := by
        ext k
        exact hli ((P * E).mulVec g) (by rw [hsum_col A, hmul]) k
      have hg0 : g = 0 := by
        let uInv : Matrix (Fin (r + 1)) (Fin (r + 1)) F := ↑u⁻¹
        have hinv : uInv * (P * E) = 1 := by
          rw [← hu]
          exact Units.inv_mul u
        have h1 := congrArg (Matrix.mulVec uInv) hPEg
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      intro j
      exact congrArg (fun v : Fin (r + 1) → F => v j) hg0
    -- Apply IH to the last `r` columns of `A₂`.
    let A_tail : Matrix (Fin n) (Fin r) F := Matrix.of fun i j => A₂ i j.succ
    have htail_li : LinearIndependent F A_tail.col := by
      have hcomp : A_tail.col = A₂.col ∘ Fin.succ := by ext j i; rfl
      rw [hcomp]
      exact hA₂_li.comp Fin.succ (Fin.succ_injective r)
    rcases exists_column_echelon A_tail htail_li with ⟨U₂, p', hU₂_det, hp'_piv, hp'_lt⟩
    -- Build block-diagonal extension `U_ext = diag(1, U₂)`.
    let U_ext : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
      Matrix.of fun a b =>
        Fin.cases (Fin.cases 1 (fun _ => 0) b)
          (fun a' => Fin.cases 0 (fun b' => U₂ a' b') b) a
    have hU_ext_det : U_ext.det = U₂.det := by
      rw [Matrix.det_succ_row_zero]
      rw [Fin.sum_univ_succ]
      have htail0 : ∑ j : Fin r, (-1 : F) ^ (j.succ : ℕ) * U_ext 0 j.succ *
          (U_ext.submatrix Fin.succ j.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [U_ext]
      rw [htail0, add_zero]
      have hsub : U_ext.submatrix Fin.succ (Fin.succAbove 0) = U₂ := by
        ext a b
        simp [U_ext]
      rw [hsub]
      simp [U_ext]
    let U : Matrix (Fin (r + 1)) (Fin (r + 1)) F := P * E * U_ext
    have hU_det : U.det ≠ 0 := by
      rw [Matrix.det_mul, hU_ext_det]
      exact mul_ne_zero hPE_det hU₂_det
    have hAU : A * U = A₂ * U_ext := by
      simp [U, A₂, A₁, Matrix.mul_assoc]
    have hAU_col0 : ∀ i, (A * U) i 0 = A₂ i 0 := by
      intro i
      rw [hAU, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [U_ext]
    have hAU_col_succ : ∀ i (k : Fin r), (A * U) i k.succ = (A_tail * U₂) i k := by
      intro i k
      rw [hAU, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [U_ext, A_tail, Matrix.mul_apply]
    -- Every pivot `p' k` must be strictly greater than `i₀` because `A_tail` vanishes on `≤ i₀`.
    have hi₀_lt_p' : ∀ k : Fin r, i₀ < p' k := by
      intro k
      by_contra hle
      push Not at hle
      have hzero : (A_tail * U₂) (p' k) k = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hAt : A_tail (p' k) j = 0 := by
          change A₂ (p' k) j.succ = 0
          rcases lt_or_eq_of_le hle with hlt | hEq
          · exact hA₂_lt _ hlt _
          · rw [hEq]; exact hA₂_row_i₀ j
        rw [hAt, zero_mul]
      exact hp'_piv k hzero
    -- Combine `i₀` and `p'` into an order embedding `p : Fin (r + 1) ↪o Fin n`.
    let pFun : Fin (r + 1) → Fin n := Fin.cons i₀ p'
    have hpStrict : StrictMono pFun := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl 0)
        | succ b' => simpa [pFun] using hi₀_lt_p' b'
      | succ a' =>
        cases b using Fin.cases with
        | zero => exact absurd hab (not_lt_of_ge (Fin.zero_le _))
        | succ b' =>
          have hab' : a' < b' := Fin.succ_lt_succ_iff.1 hab
          simpa [pFun] using p'.strictMono hab'
    let p : Fin (r + 1) ↪o Fin n := OrderEmbedding.ofStrictMono pFun hpStrict
    refine ⟨U, p, hU_det, ?_, ?_⟩
    · intro k
      cases k using Fin.cases with
      | zero => rw [hAU_col0]; simpa [p, pFun] using hA₂_piv
      | succ k' => rw [hAU_col_succ]; simpa [p, pFun] using hp'_piv k'
    · intro k i hi
      cases k using Fin.cases with
      | zero => rw [hAU_col0]; exact hA₂_lt i (by simpa [p, pFun] using hi) 0
      | succ k' => rw [hAU_col_succ]; exact hp'_lt k' i (by simpa [p, pFun] using hi)

/-- Determinant of a column-submatrix of `W_ω(x)` on `f : Fin r → Fin n` factors as
`X ^ (∑ j, f j)` times a nonzero scalar Vandermonde determinant. -/
private theorem det_submatrix_vandermondeCondenserPoly {r n : ℕ} (ω : F) (f : Fin r → Fin n) :
    ((vandermondeCondenserPoly r n ω).submatrix id f).det =
      Polynomial.C (Matrix.vandermonde (fun j : Fin r => ω ^ (f j : ℕ))).det *
        Polynomial.X ^ (∑ j : Fin r, (f j : ℕ)) := by
  classical
  let M := (vandermondeCondenserPoly r n ω).submatrix id f
  let V : Matrix (Fin r) (Fin r) (Polynomial F) :=
    (Matrix.vandermonde (fun j : Fin r => ω ^ (f j : ℕ))).transpose.map Polynomial.C
  have hM : M = V * Matrix.diagonal (fun j : Fin r => Polynomial.X ^ (f j : ℕ)) := by
    refine Matrix.ext fun i j => ?_
    simp only [M, V, vandermondeCondenserPoly, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      Matrix.mul_diagonal, Matrix.map_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) (f j : ℕ), pow_mul]
  change M.det = _
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hV : V.det = Polynomial.C (Matrix.vandermonde (fun j : Fin r => ω ^ (f j : ℕ))).det := by
    rw [← Matrix.det_transpose (Matrix.vandermonde (fun j : Fin r => ω ^ (f j : ℕ)))]
    exact (RingHom.map_det Polynomial.C _).symm
  rw [hV]

/-- For any strictly increasing `f : Fin r ↪o Fin n`, its index sum satisfies
`∑ k : Fin r, k ≤ ∑ k, f k` and `∑ k, f k ≤ ∑ k : Fin r, (n - r + k)`. -/
private theorem sum_orderEmbedding_bounds {r n : ℕ} (hrn : r ≤ n) (f : Fin r ↪o Fin n) :
    (∑ k : Fin r, (k : ℕ)) ≤ ∑ k : Fin r, (f k : ℕ) ∧
    (∑ k : Fin r, (f k : ℕ)) ≤ ∑ k : Fin r, (n - r + (k : ℕ)) := by
  have hlo : ∀ k : Fin r, (k : ℕ) ≤ (f k : ℕ) := by
    intro k
    induction hk : (k : ℕ) generalizing k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hk_lt : (k : ℕ) < r := k.isLt
      have hm : m < r := by omega
      let k' : Fin r := ⟨m, hm⟩
      have hlt : k' < k := by simp [Fin.lt_def, k', hk]
      have hfl := f.strictMono hlt
      have hih := ih k' rfl
      change (k' : ℕ) < (k : ℕ) at hlt
      change (f k' : ℕ) < (f k : ℕ) at hfl
      omega
  have hhi : ∀ k : Fin r, (f k : ℕ) + (r - 1 - (k : ℕ)) ≤ n - 1 := by
    intro k
    have hk_lt : (k : ℕ) < r := k.isLt
    have hstep : ∀ d : ℕ, (hd : (k : ℕ) + d < r) →
        (f k : ℕ) + d ≤ (f ⟨(k : ℕ) + d, hd⟩ : ℕ) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hd' : (k : ℕ) + d < r := by omega
        have h1 := ih hd'
        have hlt : (⟨(k : ℕ) + d, hd'⟩ : Fin r) < ⟨(k : ℕ) + (d + 1), hd⟩ := by
          simp [Fin.lt_def]
        have hfl : (f ⟨(k : ℕ) + d, hd'⟩ : ℕ) < (f ⟨(k : ℕ) + (d + 1), hd⟩ : ℕ) :=
          f.strictMono hlt
        omega
    have hlast := hstep (r - 1 - (k : ℕ)) (by omega)
    have hlt_n := (f ⟨(k : ℕ) + (r - 1 - (k : ℕ)), by omega⟩).isLt
    omega
  constructor
  · exact Finset.sum_le_sum fun k _ => hlo k
  · exact Finset.sum_le_sum fun k _ => by have := hhi k; have := k.isLt; omega

/-- **Lemma `lem:rank condenser construction` (Andrews–Forbes, §2.3; Forbes–Shpilka 2012,
Forbes–Guruswami 2015).**
Let `r ≤ n` and let `ω ∈ F` have `j ↦ ω^j` injective on `Fin n` (for instance, `n ≤ orderOf ω`, or
`ω ≠ 0` and `orderOf ω = 0`). For any finite set `S ⊆ F \ {0}`, the family
`{W_ω(α) : α ∈ S} ⊆ F^{r × n}` is a weak `(r, r * (n - r))`-lossless rank condenser. -/
theorem rank_condenser_construction [DecidableEq F] {r n : ℕ} (hrn : r ≤ n) {ω : F}
    (hω : Function.Injective (fun j : Fin n => ω ^ (j : ℕ)))
    (S : Finset F) (hS : (0 : F) ∉ S) :
    IsWeakLosslessRankCondenser r (r * (n - r)) (S.image (vandermondeCondenser r n ω)) := by
  classical
  intro A hArank
  -- Full column rank `r` means the columns of `A` are linearly independent.
  have hli : LinearIndependent F A.col := by
    have h1 : Module.finrank F (Submodule.span F (Set.range A.col)) = Fintype.card (Fin r) := by
      rw [← Matrix.rank_eq_finrank_span_cols, hArank, Fintype.card_fin]
    exact linearIndependent_iff_card_eq_finrank_span.2 (by rw [Set.finrank, h1])
  rcases exists_column_echelon A hli with ⟨U, p, hU_det, hp_piv, hp_lt⟩
  let B : Matrix (Fin n) (Fin r) F := A * U
  -- The pivot subset `s₀ : Set.powersetCard (Fin n) r` has `det (B_{s₀, id}) ≠ 0`.
  let s₀ : Set.powersetCard (Fin n) r := Set.powersetCard.ofFinEmbEquiv p
  have hs₀_emb : Set.powersetCard.ofFinEmbEquiv.symm s₀ = p :=
    Equiv.symm_apply_apply _ p
  have hB_s₀_tri : (B.submatrix p id).BlockTriangular (OrderDual.toDual : Fin r → (Fin r)ᵒᵈ) := by
    intro a b hab
    have hlt : a < b := hab
    exact hp_lt b (p a) (p.strictMono hlt)
  have hB_s₀_det : (B.submatrix p id).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ hB_s₀_tri]
    exact Finset.prod_ne_zero_iff.2 fun k _ => hp_piv k
  -- Every subset `s` with `det (B_{s, id}) ≠ 0` has exponent sum `≥ ∑ k, p k`, with strict
  -- inequality unless `s = s₀`.
  let sumExp (s : Set.powersetCard (Fin n) r) : ℕ :=
    ∑ k : Fin r, ((Set.powersetCard.ofFinEmbEquiv.symm s k : Fin n) : ℕ)
  have hexp_ge : ∀ s : Set.powersetCard (Fin n) r,
      (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det ≠ 0 →
      sumExp s₀ ≤ sumExp s ∧ (sumExp s = sumExp s₀ → s = s₀) := by
    intro s hdet
    let f := Set.powersetCard.ofFinEmbEquiv.symm s
    rw [Matrix.det_apply'] at hdet
    have hex_perm : ∃ σ : Equiv.Perm (Fin r),
        ∀ k : Fin r, B (f (σ k)) k ≠ 0 := by
      by_contra h
      push Not at h
      refine hdet (Finset.sum_eq_zero fun σ _ => ?_)
      rcases h σ with ⟨k, hk⟩
      have hprod : ∏ j : Fin r, B (f (σ j)) j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hk
      change (Equiv.Perm.sign σ : F) * ∏ j : Fin r, B (f (σ j)) j = 0
      rw [hprod, mul_zero]
    rcases hex_perm with ⟨σ, hσ⟩
    have hle_k : ∀ k : Fin r, (p k : ℕ) ≤ (f (σ k) : ℕ) := by
      intro k
      by_contra hlt
      exact hσ k (hp_lt k (f (σ k)) (lt_of_not_ge hlt))
    have hsum_perm : ∑ k : Fin r, (f (σ k) : ℕ) = sumExp s :=
      Equiv.sum_comp σ (fun k => (f k : ℕ))
    have hsum_s₀ : sumExp s₀ = ∑ k : Fin r, (p k : ℕ) := by
      simp [sumExp, hs₀_emb]
    have hle : sumExp s₀ ≤ sumExp s := by
      rw [hsum_s₀, ← hsum_perm]
      exact Finset.sum_le_sum fun k _ => hle_k k
    refine ⟨hle, fun hEq => ?_⟩
    have hEq_k : ∀ k : Fin r, (p k : ℕ) = (f (σ k) : ℕ) := by
      have hsum_eq : ∑ k : Fin r, (p k : ℕ) = ∑ k : Fin r, (f (σ k) : ℕ) := by
        rw [← hsum_s₀, hsum_perm, hEq]
      have hsub := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun k : Fin r => (p k : ℕ)) (g := fun k : Fin r => (f (σ k) : ℕ))
        (fun k _ => hle_k k)
      exact fun k => hsub.1 hsum_eq k (Finset.mem_univ k)
    -- Therefore `range f = range p`, so `s = s₀`.
    apply Subtype.ext
    ext x
    have hmem_s : x ∈ s ↔ ∃ k, f k = x := by
      have h := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x
      simpa [f, Set.mem_range] using h.symm
    have hmem_s₀ : x ∈ s₀ ↔ ∃ k, p k = x := by
      have h := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s₀ x
      simpa [hs₀_emb, Set.mem_range] using h.symm
    change x ∈ s ↔ x ∈ s₀
    rw [hmem_s, hmem_s₀]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨σ.symm k, Fin.ext (by simpa using hEq_k (σ.symm k))⟩
    · rintro ⟨k, rfl⟩
      exact ⟨σ k, Fin.ext (hEq_k k).symm⟩
  -- Define `q(X)` so that `det (W_ω(X) * B) = X ^ (sumExp s₀) * q(X)`.
  let cTerm (s : Set.powersetCard (Fin n) r) : F :=
    (Matrix.vandermonde (fun j : Fin r =>
      ω ^ ((Set.powersetCard.ofFinEmbEquiv.symm s j : Fin n) : ℕ))).det *
      (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det
  let q : Polynomial F :=
    ∑ s : Set.powersetCard (Fin n) r,
      Polynomial.C (cTerm s) * Polynomial.X ^ (sumExp s - sumExp s₀)
  have hdet_factor :
      ((vandermondeCondenserPoly r n ω) * B.map Polynomial.C).det =
        Polynomial.X ^ (sumExp s₀) * q := by
    rw [Matrix.det_mul_eq_sum_powersetCard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [det_submatrix_vandermondeCondenserPoly]
    have hBmap : ((B.map Polynomial.C).submatrix
        (Set.powersetCard.ofFinEmbEquiv.symm s) id).det =
        Polynomial.C (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det :=
      (RingHom.map_det Polynomial.C
        (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id)).symm
    rw [hBmap]
    by_cases hB0 : (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det = 0
    · simp [cTerm, hB0]
    · have hge := (hexp_ge s hB0).1
      have hpow : Polynomial.X ^ (sumExp s₀) * Polynomial.X ^ (sumExp s - sumExp s₀) =
          (Polynomial.X : Polynomial F) ^ (sumExp s) := by
        rw [← pow_add, Nat.add_sub_cancel' hge]
      simp only [cTerm, map_mul]
      rw [← hpow]
      ring
  -- `q(0) = cTerm s₀ ≠ 0`, hence `q ≠ 0`.
  have hq_eval_zero : q.eval 0 = cTerm s₀ := by
    change Polynomial.evalRingHom 0 q = cTerm s₀
    simp only [q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro s _ hne
      by_cases hB0 : (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det = 0
      · simp [cTerm, hB0]
      · have hgt : sumExp s₀ < sumExp s :=
          lt_of_le_of_ne (hexp_ge s hB0).1 (fun h => hne ((hexp_ge s hB0).2 h.symm))
        have hpos : sumExp s - sumExp s₀ ≠ 0 := by omega
        rw [zero_pow hpos, mul_zero]
    · simp
  have hcTerm_s₀_ne : cTerm s₀ ≠ 0 := by
    refine mul_ne_zero ?_ (by simpa [hs₀_emb] using hB_s₀_det)
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    have h1 := hω hab
    exact (Set.powersetCard.ofFinEmbEquiv.symm s₀).injective h1
  have hq_ne : q ≠ 0 := fun h0 => hcTerm_s₀_ne (by rw [← hq_eval_zero, h0, Polynomial.eval_zero])
  -- Degree bound: `q.natDegree ≤ r * (n - r)`.
  have hq_deg : q.natDegree ≤ r * (n - r) := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun s _ => ?_⟩
    refine (Polynomial.natDegree_C_mul_X_pow_le (cTerm s) (sumExp s - sumExp s₀)).trans ?_
    have hhi := (sum_orderEmbedding_bounds hrn (Set.powersetCard.ofFinEmbEquiv.symm s)).2
    have hlo := (sum_orderEmbedding_bounds hrn (Set.powersetCard.ofFinEmbEquiv.symm s₀)).1
    have hdiff : (∑ k : Fin r, (n - r + (k : ℕ))) - (∑ k : Fin r, (k : ℕ)) = r * (n - r) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.add_sub_cancel]
    have h1 : sumExp s ≤ ∑ k : Fin r, (n - r + (k : ℕ)) := hhi
    have h2 : ∑ k : Fin r, (k : ℕ) ≤ sumExp s₀ := hlo
    omega
  -- Any `α ∈ S` with `rank (W_ω(α) * A) < r` must be a root of `q`.
  let badS : Finset F := S.filter fun α => (vandermondeCondenser r n ω α * A).rank < r
  have hbad_sub : badS.val ⊆ q.roots := by
    intro α hα
    rw [Finset.mem_val, Finset.mem_filter] at hα
    rcases hα with ⟨hαS, hrank_lt⟩
    have hα_ne : α ≠ 0 := fun h0 => hS (h0 ▸ hαS)
    have hdet0 : (vandermondeCondenser r n ω α * A).det = 0 := by
      by_contra hne
      have hfull : r ≤ (vandermondeCondenser r n ω α * A).rank := by
        rw [rank_ge_iff_exists_minor_ne_zero]
        exact ⟨Function.Embedding.refl _, Function.Embedding.refl _, hne⟩
      omega
    have hdetB0 : (vandermondeCondenser r n ω α * B).det = 0 := by
      rw [show vandermondeCondenser r n ω α * B = (vandermondeCondenser r n ω α * A) * U by
        simp [B, Matrix.mul_assoc], Matrix.det_mul, hdet0, zero_mul]
    have heval : Polynomial.eval α (((vandermondeCondenserPoly r n ω) * B.map Polynomial.C).det) =
        (vandermondeCondenser r n ω α * B).det := by
      change Polynomial.evalRingHom α _ = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      change Polynomial.evalRingHom α _ = _
      simp [vandermondeCondenserPoly, vandermondeCondenser, Matrix.mul_apply,
        map_sum, map_mul, map_pow]
    rw [hdet_factor, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at heval
    have hq0 : q.eval α = 0 := by
      have hmul0 : α ^ sumExp s₀ * q.eval α = 0 := heval.trans hdetB0
      exact (mul_eq_zero.1 hmul0).resolve_left (pow_ne_zero _ hα_ne)
    exact (Polynomial.mem_roots hq_ne).2 hq0
  have hbad_card : badS.card ≤ r * (n - r) := by
    calc badS.card = badS.val.card := rfl
      _ ≤ q.roots.card := Multiset.card_le_card (Multiset.le_iff_subset badS.nodup |>.2 hbad_sub)
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ r * (n - r) := hq_deg
  have himg : ((S.image (vandermondeCondenser r n ω)).filter fun M => (M * A).rank < r) ⊆
      badS.image (vandermondeCondenser r n ω) := by
    intro M hM
    rw [Finset.mem_filter, Finset.mem_image] at hM
    rcases hM with ⟨⟨α, hαS, rfl⟩, hlt⟩
    exact Finset.mem_image.2 ⟨α, Finset.mem_filter.2 ⟨hαS, hlt⟩, rfl⟩
  exact (Finset.card_le_card himg).trans (Finset.card_image_le.trans hbad_card)

end RankCondenser

end Papers.arxiv_2112_00792
