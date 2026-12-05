module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of Matrices into Potent and Square-Zero Matrices", arXiv:2102.10460v1,
   https://arxiv.org/abs/2102.10460v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10460.Basic

import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases

/-!
# Potent-Plus-Square-Zero Decomposition of Matrices over Finite Fields

This module proves that every square matrix over a field is von Neumann regular and establishes the
primary rational canonical form decomposition of square matrices over finite fields into a potent
matrix and a square-zero matrix sharing an idempotent corner, formalized in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2102.10460».isVonNeumannRegularElem_matrix_of_field`: every square matrix over a
  field admits an inner inverse.
* `Papers.«arxiv-2102.10460».IsMPotent.isUnit_compress`,
  `Papers.«arxiv-2102.10460».IsMPotent.exists_commute_innerInverse`: any `k`-potent element `P` is
  invertible in the corner ring of `P ^ (k - 1)` and strongly regular.
* `Papers.«arxiv-2102.10460».exists_potent_sqZero_decomp_of_finite_field`,
  `Papers.«arxiv-2102.10460».exists_potent_sqZero_decomp_fin_of_finite_field`: over a finite field,
  every matrix `A` decomposes as `A = P + N` with `2 ≤ k`, `N ^ 2 = 0`, `P ^ k = P`, and
  idempotent `E = P ^ (k - 1)` satisfying `P * E = E * P = P` and `E * N = N * E = N`.
* `Papers.«arxiv-2102.10460».isPotentAddSquareZero_matrix_of_finite_field`,
  `Papers.«arxiv-2102.10460».isPotentAddSquareZero_matrix_fin_of_finite_field`: every square matrix
  over a finite field is potent plus square-zero.

## Source correspondence

In `main.tex` (arXiv:2102.10460v1):

* Proposition 2.2 (lines 97–193):
  `exists_potent_sqZero_decomp_of_finite_field`,
  `exists_potent_sqZero_decomp_fin_of_finite_field`,
  `isPotentAddSquareZero_matrix_of_finite_field`,
  `isPotentAddSquareZero_matrix_fin_of_finite_field`,
  `IsMPotent.isUnit_compress`,
  `IsMPotent.exists_commute_innerInverse`,
  `isVonNeumannRegularElem_matrix_of_field`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10460

open PaperLib Polynomial
open scoped Matrix DirectSum

/-! ### Von Neumann regularity over fields and corner regularity of potent elements -/

section FieldRegularity

private lemma isVonNeumannRegularElem_end_of_divisionRing {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (f : Module.End K V) : IsVonNeumannRegularElem f := by
  let _ : Module.Free K (LinearMap.range f) := Module.Free.of_divisionRing K (LinearMap.range f)
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨q, hcompl⟩ := Submodule.exists_isCompl (LinearMap.range f)
  refine ⟨g ∘ₗ (LinearMap.range f).projectionOnto q hcompl, ?_⟩
  rw [isInnerInverse_iff]
  ext v
  change f (g ((LinearMap.range f).projectionOnto q hcompl (f v))) = f v
  have hmem : f v ∈ LinearMap.range f := ⟨v, rfl⟩
  rw [(LinearMap.range f).projectionOnto_apply_of_mem_left hcompl hmem]
  exact congrArg Subtype.val (DFunLike.congr_fun hg ⟨f v, hmem⟩)

/-- Every finite square matrix over a field is von Neumann regular. -/
theorem isVonNeumannRegularElem_matrix_of_field {F ι : Type*} [Field F] [Fintype ι]
    (A : Matrix ι ι F) : IsVonNeumannRegularElem A := by
  classical
  let eqv : Matrix ι ι F ≃+* Module.End F (ι → F) :=
    (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toRingEquiv
  exact eqv.isVonNeumannRegularElem_iff.mp
    (isVonNeumannRegularElem_end_of_divisionRing (eqv A))

private lemma corner_val_pow {R : Type*} [Semiring R] {e : R} (he : IsIdempotentElem e)
    (b : he.Corner) : ∀ {m : ℕ}, 1 ≤ m → (b ^ m).1 = b.1 ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    conv_lhs => rw [pow_succ, IsIdempotentElem.Corner.val_mul, corner_val_pow he b (by omega)]
    rw [← pow_succ]

/-- If `P` is `k`-potent in a semiring `R`, then `P` (which satisfies `E * P * E = P` for
`E = P ^ (k - 1)`) is invertible in the corner ring `E R E`. -/
theorem IsMPotent.isUnit_compress {R : Type*} [Semiring R] {k : ℕ} {P : R} (h : IsMPotent k P) :
    IsUnit (h.isIdempotentElem_pow_sub_one.compress P) := by
  let he := h.isIdempotentElem_pow_sub_one
  have hk : 2 ≤ k := h.two_le
  have hk1 : 1 ≤ k - 1 := by omega
  have hP_corner : P ^ (k - 1) * P * P ^ (k - 1) = P := by
    rw [h.pow_sub_one_mul, h.mul_pow_sub_one]
  have hpow : (he.compress P) ^ (k - 1) = 1 := by
    apply Subtype.ext
    rw [corner_val_pow he (he.compress P) hk1, IsIdempotentElem.val_compress, hP_corner,
      IsIdempotentElem.Corner.val_one]
  refine isUnit_iff_exists.mpr ⟨(he.compress P) ^ (k - 2), ?_, ?_⟩
  · rw [← pow_succ', show (k - 2) + 1 = k - 1 by omega, hpow]
  · rw [← pow_succ, show (k - 2) + 1 = k - 1 by omega, hpow]

/-- Every `k`-potent element `P` of a monoid is strongly regular: there exists an element `x`
commuting with `P` such that `P * x * P = P`, `P ^ 2 * x = P`, and `x * P ^ 2 = P`. -/
theorem IsMPotent.exists_commute_innerInverse {M : Type*} [Monoid M] {k : ℕ} {P : M}
    (h : IsMPotent k P) :
    ∃ x : M, Commute P x ∧ IsInnerInverse P x ∧ P ^ 2 * x = P ∧ x * P ^ 2 = P := by
  have hk : 2 ≤ k := h.two_le
  rcases eq_or_lt_of_le hk with hk2 | hk3
  · have hP2 : P ^ 2 = P := hk2 ▸ h.pow_eq
    refine ⟨P, Commute.refl P, ?_, ?_, ?_⟩
    · rw [isInnerInverse_iff, ← pow_two, hP2, ← pow_two, hP2]
    · rw [hP2, ← pow_two, hP2]
    · rw [hP2, ← pow_two, hP2]
  · refine ⟨P ^ (k - 2), Commute.pow_right (Commute.refl P) (k - 2), ?_, ?_, ?_⟩
    · rw [isInnerInverse_iff, ← pow_succ', ← pow_succ, show k - 2 + 1 + 1 = k by omega, h.pow_eq]
    · rw [← pow_add, show 2 + (k - 2) = k by omega, h.pow_eq]
    · rw [← pow_add, show (k - 2) + 2 = k by omega, h.pow_eq]

end FieldRegularity

/-! ### Companion-block decompositions and primary rational canonical form -/

section CompanionBlockDecomp

private def HasBlockDecomp {R : Type*} [Semiring R] (a : R) : Prop :=
  ∃ (k : ℕ) (p n : R),
    2 ≤ k ∧
      a = p + n ∧
      n ^ 2 = 0 ∧
      p ^ k = p ∧
      IsIdempotentElem (p ^ (k - 1)) ∧
      p * p ^ (k - 1) = p ∧
      p ^ (k - 1) * p = p ∧
      p ^ (k - 1) * n = n ∧
      n * p ^ (k - 1) = n

private lemma HasBlockDecomp.map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {a : R}
    (ha : HasBlockDecomp a) : HasBlockDecomp (f a) := by
  rcases ha with ⟨k, p, n, hk, hsum, hsq, hpow, he, hpe, hep, hen, hne⟩
  refine ⟨k, f p, f n, hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum, map_add]
  · rw [← map_pow, hsq, map_zero]
  · rw [← map_pow, hpow]
  · rw [← map_pow]
    exact he.map f
  · rw [← map_pow, ← map_mul, hpe]
  · rw [← map_pow, ← map_mul, hep]
  · rw [← map_pow, ← map_mul, hen]
  · rw [← map_pow, ← map_mul, hne]

private lemma hasBlockDecomp_ringEquiv_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) {a : R} : HasBlockDecomp (e a) ↔ HasBlockDecomp a :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

private lemma hasBlockDecomp_of_subsingleton {R : Type*} [Semiring R] [Subsingleton R] (a : R) :
    HasBlockDecomp a := by
  refine ⟨2, 0, 0, le_rfl, ?_, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp⟩
  exact Subsingleton.elim a (0 + 0)

private lemma isIdempotentElem_pow_eq {R : Type*} [Monoid R] {e : R} (he : IsIdempotentElem e) :
    ∀ {m : ℕ}, 1 ≤ m → e ^ m = e
  | 0, hm => by omega
  | 1, _ => pow_one e
  | m + 2, _ => by
    rw [pow_succ, isIdempotentElem_pow_eq he (by omega : 1 ≤ m + 1), he.eq]

private lemma hasBlockDecomp_pi {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, Semiring (R i)]
    {a : ∀ i, R i} (ha : ∀ i, HasBlockDecomp (a i)) : HasBlockDecomp a := by
  classical
  have _ := Fintype.ofFinite ι
  choose k p n hk hsum hsq hpow he hpe hep hen hne using ha
  let Pprod : ℕ := ∏ i : ι, (k i - 1)
  have hPprod : 1 ≤ Pprod := Finset.one_le_prod fun i _ ↦ by have := hk i; omega
  have hP_pow : ∀ i : ι, p i ^ Pprod = p i ^ (k i - 1) := by
    intro i
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun j ↦ k j - 1) (Finset.mem_univ i)
    change Pprod = (k i - 1) * d at hd
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, mul_zero] at hd
      omega
    rw [hd, pow_mul]
    exact isIdempotentElem_pow_eq (he i) hd_pos
  refine ⟨1 + Pprod, p, n, Nat.add_le_add_left hPprod 1, funext hsum, funext hsq, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · funext i
    rw [Pi.pow_apply, Nat.add_comm 1 Pprod, pow_succ, hP_pow i, hep i]
  · rw [IsIdempotentElem]
    funext i
    rw [Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel_left, hP_pow i]
    exact (he i).eq
  · funext i
    rw [Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel_left, hP_pow i, hpe i]
  · funext i
    rw [Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel_left, hP_pow i, hep i]
  · funext i
    rw [Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel_left, hP_pow i, hen i]
  · funext i
    rw [Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel_left, hP_pow i, hne i]

private lemma hasBlockDecomp_matrix_one {F : Type*} [Field F] [Finite F]
    (M : Matrix (Fin 1) (Fin 1) F) : HasBlockDecomp M := by
  by_cases h0 : M 0 0 = 0
  · have hM : M = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      exact h0
    subst hM
    exact ⟨2, 0, 0, le_rfl, by simp, by simp, by simp, by simpa using IsIdempotentElem.zero,
      by simp, by simp, by simp, by simp⟩
  · let Minv : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ ↦ (M 0 0)⁻¹
    have hmul1 : M * Minv = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Minv, Matrix.mul_apply, mul_inv_cancel₀ h0]
    have hmul2 : Minv * M = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Minv, Matrix.mul_apply, inv_mul_cancel₀ h0]
    have hunit : IsUnit M := ⟨⟨M, Minv, hmul1, hmul2⟩, rfl⟩
    obtain ⟨k, hk, hE1, hMk⟩ := exists_pow_eq_one_of_isUnit_matrix_fin hunit
    refine ⟨k, M, 0, hk, (add_zero M).symm, zero_pow (by decide), hMk, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hE1]
      exact IsIdempotentElem.one
    · rw [hE1, mul_one]
    · rw [hE1, one_mul]
    · rw [mul_zero]
    · rw [zero_mul]

private lemma hasBlockDecomp_companion_of_coeff_ne_zero {F : Type*} [Field F] [Finite F]
    (d : ℕ) (q : F[X]) (hc : q.coeff 0 ≠ 0) :
    HasBlockDecomp (Matrix.companion (d + 1) q) := by
  have hu : IsUnit (q.coeff 0) := Ne.isUnit hc
  have hCunit : IsUnit (Matrix.companion (d + 1) q) := by
    simpa only [Matrix.coe_companionGL] using (Matrix.companionGL d q hu).isUnit
  obtain ⟨k, hk, hE1, hCk⟩ := exists_pow_eq_one_of_isUnit_matrix_fin hCunit
  refine ⟨k, Matrix.companion (d + 1) q, 0, hk, (add_zero _).symm, zero_pow (by decide), hCk,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE1]
    exact IsIdempotentElem.one
  · rw [hE1, mul_one]
  · rw [hE1, one_mul]
  · rw [mul_zero]
  · rw [zero_mul]

private lemma hasBlockDecomp_companion_X_pow {F : Type*} [Field F] [Finite F] (d : ℕ) :
    HasBlockDecomp (Matrix.companion (d + 2) (X ^ (d + 2) : F[X])) := by
  let P : Matrix (Fin (d + 2)) (Fin (d + 2)) F := Matrix.companion (d + 2) (X ^ (d + 2) - 1)
  let N : Matrix (Fin (d + 2)) (Fin (d + 2)) F :=
    -Matrix.single (0 : Fin (d + 2)) (Fin.last (d + 1)) (1 : F)
  have hc : IsUnit ((X ^ (d + 2) - 1 : F[X]).coeff 0) := by
    rw [coeff_sub, coeff_X_pow, ite_eq_right (by omega : 0 ≠ d + 2), coeff_one,
      ite_eq_left rfl, zero_sub]
    exact isUnit_one.neg
  have hPunit : IsUnit P := by
    simpa only [P, Matrix.coe_companionGL] using
      (Matrix.companionGL (d + 1) (X ^ (d + 2) - 1) hc).isUnit
  obtain ⟨k, hk, hE1, hPk⟩ := exists_pow_eq_one_of_isUnit_matrix_fin hPunit
  have hsum : Matrix.companion (d + 2) (X ^ (d + 2) : F[X]) = P + N := by
    ext i j
    rw [Matrix.add_apply]
    dsimp only [P, N]
    rw [Matrix.neg_apply, Matrix.companion_apply, Matrix.companion_apply]
    by_cases hj : j.1 + 1 < d + 2
    · have hj_ne : Fin.last (d + 1) ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        rw [Fin.val_last] at hv
        omega
      simp only [hj, ↓reduceIte, Matrix.single_apply, hj_ne, and_false, neg_zero, add_zero]
    · have hj_eq : j = Fin.last (d + 1) := by
        ext
        have hjlt := j.2
        rw [Fin.val_last]
        omega
      subst hj_eq
      simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceIte, coeff_X_pow, coeff_sub, coeff_one]
      by_cases hi : i = 0
      · subst hi
        simp
      · have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hi_lt : i.1 ≠ d + 2 := by omega
        simp [Ne.symm hi, hi0, hi_lt]
  have hsq : N ^ 2 = 0 := by
    have hne : Fin.last (d + 1) ≠ (0 : Fin (d + 2)) := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_last, Fin.val_zero] at hv
      omega
    rw [sq, neg_mul_neg]
    exact Matrix.single_mul_single_of_ne (1 : F) 0 (Fin.last (d + 1)) 0 hne (1 : F)
  refine ⟨k, P, N, hk, hsum, hsq, hPk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE1]
    exact IsIdempotentElem.one
  · rw [hE1, mul_one]
  · rw [hE1, one_mul]
  · rw [hE1, one_mul]
  · rw [hE1, mul_one]

private def piEndRingHom {R ι : Type*} [Semiring R] {W : ι → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)] :
    (∀ i, Module.End R (W i)) →+* Module.End R (∀ i, W i) where
  toFun g :=
    { toFun := fun v i ↦ g i (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add (g i) (u i) (v i)
      map_smul' := fun c v ↦ funext fun i ↦ map_smul (g i) c (v i) }
  map_one' := by apply LinearMap.ext; intro v; rfl
  map_mul' f g := by apply LinearMap.ext; intro v; rfl
  map_zero' := by apply LinearMap.ext; intro v; rfl
  map_add' f g := by apply LinearMap.ext; intro v; rfl

private def conjEndRingEquiv {R V₁ V₂ : Type*} [Semiring R]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    (e : V₁ ≃ₗ[R] V₂) : Module.End R V₁ ≃+* Module.End R V₂ where
  toFun f := e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap
  invFun g := e.symm.toLinearMap ∘ₗ g ∘ₗ e.toLinearMap
  left_inv f := by apply LinearMap.ext; intro x; simp
  right_inv g := by apply LinearMap.ext; intro y; simp
  map_mul' f₁ f₂ := by apply LinearMap.ext; intro y; simp
  map_add' f₁ f₂ := by apply LinearMap.ext; intro y; simp

private noncomputable def cyclicQuotCompanionEquiv {K : Type*} [Field K] {d : ℕ} {q : K[X]}
    (hq : q.Monic) (hdeg : q.degree = (d + 1 : ℕ)) :
    (K[X] ⧸ Ideal.span ({q} : Set K[X])) ≃ₗ[K] (Fin (d + 1) → K) := by
  let C := Matrix.companion (d + 1) q
  let ev : K[X] →ₗ[K] (Fin (d + 1) → K) :=
    { toFun := fun f ↦ (Polynomial.aeval C f) *ᵥ Pi.single 0 1
      map_add' := fun f₁ f₂ ↦ by rw [map_add, Matrix.add_mulVec]
      map_smul' := fun c f ↦ by
        rw [AlgHom.map_smul_of_tower, Matrix.smul_mulVec, RingHom.id_apply] }
  have hker : ∀ f : K[X], f ∈ Ideal.span ({q} : Set K[X]) ↔ ev f = 0 := by
    intro f
    rw [Ideal.mem_span_singleton, ← Matrix.aeval_companion_eq_zero_iff_dvd hq hdeg]
    refine ⟨fun h ↦ by dsimp only [ev, LinearMap.coe_mk, AddHom.coe_mk]; rw [h, Matrix.zero_mulVec],
      fun h ↦ ?_⟩
    have hq_eval : Polynomial.aeval C q = 0 :=
      (Matrix.aeval_companion_eq_zero_iff_dvd hq hdeg q).mpr dvd_rfl
    have hdiv := Polynomial.modByMonic_add_div f q
    have hrem_vec : (Polynomial.aeval C (f %ₘ q)) *ᵥ Pi.single 0 1 = 0 := by
      have h1 : Polynomial.aeval C f = Polynomial.aeval C (f %ₘ q) := by
        conv_lhs => rw [← hdiv]
        rw [map_add, map_mul, hq_eval, zero_mul, add_zero]
      rw [← h1]
      exact h
    have hrem_deg : (f %ₘ q).degree < (d + 1 : ℕ) := hdeg ▸ Polynomial.degree_modByMonic_lt f hq
    have hrem_zero : f %ₘ q = 0 := by
      ext m
      rw [Polynomial.coeff_zero]
      by_cases hm : m < d + 1
      · have hi := Matrix.aeval_companion_mulVec_single_zero_of_degree_lt q hrem_deg ⟨m, hm⟩
        rw [hrem_vec, Pi.zero_apply] at hi
        exact hi.symm
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hrem_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hm)))
    have hq_dvd : q ∣ f := (Polynomial.modByMonic_eq_zero_iff_dvd hq).mp hrem_zero
    exact (Matrix.aeval_companion_eq_zero_iff_dvd hq hdeg f).mpr hq_dvd
  let desc : (K[X] ⧸ Ideal.span ({q} : Set K[X])) →ₗ[K] (Fin (d + 1) → K) :=
    { toFun := Quotient.lift ev fun f₁ f₂ hrel ↦ by
        have hsub : f₁ - f₂ ∈ Ideal.span ({q} : Set K[X]) :=
          (Submodule.quotientRel_def _).mp hrel
        exact sub_eq_zero.mp (by rw [← map_sub]; exact (hker (f₁ - f₂)).mp hsub)
      map_add' := fun x y ↦ by
        obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_add ev f₁ f₂
      map_smul' := fun c x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact map_smul ev c f }
  refine LinearEquiv.ofBijective desc ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h0 : ev (f₁ - f₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hxy
    exact Ideal.Quotient.eq.mpr ((hker (f₁ - f₂)).mpr h0)
  · obtain ⟨f, hf⟩ := Matrix.surjective_aeval_companion_mulVec_single_zero d q v
    exact ⟨Ideal.Quotient.mk _ f, hf⟩

private lemma cyclicQuotCompanionEquiv_X_smul {K : Type*} [Field K] {d : ℕ} {q : K[X]}
    (hq : q.Monic) (hdeg : q.degree = (d + 1 : ℕ))
    (x : K[X] ⧸ Ideal.span ({q} : Set K[X])) :
    cyclicQuotCompanionEquiv hq hdeg ((X : K[X]) • x) =
      (Matrix.companion (d + 1) q).mulVecLin (cyclicQuotCompanionEquiv hq hdeg x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hsmul : (X : K[X]) • Ideal.Quotient.mk (Ideal.span ({q} : Set K[X])) f =
      Ideal.Quotient.mk (Ideal.span ({q} : Set K[X])) (X * f) := rfl
  rw [hsmul]
  change (Polynomial.aeval (Matrix.companion (d + 1) q) (X * f)) *ᵥ Pi.single 0 1 =
    Matrix.companion (d + 1) q *ᵥ
      ((Polynomial.aeval (Matrix.companion (d + 1) q) f) *ᵥ Pi.single 0 1)
  rw [map_mul, Polynomial.aeval_X, Matrix.mulVec_mulVec]

private lemma hasBlockDecomp_X_smul_quotient_monic {F : Type*} [Field F] [Finite F]
    (p₀ : F[X]) (hp₀_monic : p₀.Monic) (hp₀_irr : Irreducible p₀) (e : ℕ) :
    HasBlockDecomp
      ({ toFun := fun x : F[X] ⧸ Ideal.span ({p₀ ^ e} : Set F[X]) ↦ (X : F[X]) • x
         map_add' := fun x y ↦ smul_add X x y
         map_smul' := fun c x ↦ smul_comm X c x } :
        Module.End F (F[X] ⧸ Ideal.span ({p₀ ^ e} : Set F[X]))) := by
  set q : F[X] := p₀ ^ e
  have hq_monic : q.Monic := hp₀_monic.pow e
  cases hd : q.natDegree with
  | zero =>
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hd
    have htop : Ideal.span ({q} : Set F[X]) = ⊤ := by
      rw [hq1, Ideal.span_singleton_one]
    have _ : Subsingleton (F[X] ⧸ Ideal.span ({q} : Set F[X])) := by
      rw [htop]
      infer_instance
    exact hasBlockDecomp_of_subsingleton _
  | succ m =>
    have hdeg : q.degree = (m + 1 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero, hd]
    let eqvC := cyclicQuotCompanionEquiv hq_monic hdeg
    rw [← hasBlockDecomp_ringEquiv_iff (conjEndRingEquiv eqvC)]
    have hconj : conjEndRingEquiv eqvC
        { toFun := fun x ↦ (X : F[X]) • x
          map_add' := fun x y ↦ smul_add X x y
          map_smul' := fun c x ↦ smul_comm X c x } =
        (Matrix.companion (m + 1) q).mulVecLin := by
      apply LinearMap.ext
      intro v
      simp only [conjEndRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.coe_mk, AddHom.coe_mk]
      rw [cyclicQuotCompanionEquiv_X_smul hq_monic hdeg (eqvC.symm v), eqvC.apply_symm_apply]
    rw [hconj]
    have hmat : HasBlockDecomp (Matrix.companion (m + 1) q) := by
      cases m with
      | zero => exact hasBlockDecomp_matrix_one (Matrix.companion 1 q)
      | succ d =>
        by_cases hc0 : q.coeff 0 = 0
        · have he_ne : e ≠ 0 := by
            intro he0
            have hq1 : q = 1 := by simp [q, he0]
            rw [hq1, Polynomial.natDegree_one] at hd
            omega
          have hpow0 : (p₀.eval 0) ^ e = 0 := by
            rw [← Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
            exact hc0
          have hp0 : p₀.coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero]
            exact eq_zero_of_pow_eq_zero hpow0
          obtain ⟨u, hu⟩ := Polynomial.X_dvd_iff.mpr hp0
          have hu_unit : IsUnit u := by
            rcases hp₀_irr.isUnit_or_isUnit hu with hX | hU
            · exact absurd hX Polynomial.not_isUnit_X
            · exact hU
          have hassoc : Associated X p₀ := ⟨hu_unit.unit, by rw [hu, IsUnit.unit_spec]⟩
          have hp₀_eq : p₀ = X :=
            (Polynomial.eq_of_monic_of_associated Polynomial.monic_X hp₀_monic hassoc).symm
          have hq_eq : q = X ^ e := by simp only [q, hp₀_eq]
          have he_eq : e = d + 2 := by
            have hdeg_X : (X ^ e : F[X]).natDegree = e := Polynomial.natDegree_X_pow e
            rw [← hq_eq, hd] at hdeg_X
            exact hdeg_X.symm
          rw [hq_eq, he_eq]
          exact hasBlockDecomp_companion_X_pow d
        · exact hasBlockDecomp_companion_of_coeff_ne_zero (d + 1) q hc0
    exact (hasBlockDecomp_ringEquiv_iff Matrix.toLinAlgEquiv'.toRingEquiv).mpr hmat

private lemma hasBlockDecomp_X_smul_quotient {F : Type*} [Field F] [Finite F]
    (p : F[X]) (hp : Irreducible p) (e : ℕ) :
    HasBlockDecomp
      ({ toFun := fun x : F[X] ⧸ Ideal.span ({p ^ e} : Set F[X]) ↦ (X : F[X]) • x
         map_add' := fun x y ↦ smul_add X x y
         map_smul' := fun c x ↦ smul_comm X c x } :
        Module.End F (F[X] ⧸ Ideal.span ({p ^ e} : Set F[X]))) := by
  classical
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
  let u₀ : F[X] := C p.leadingCoeff⁻¹
  have hu₀ : IsUnit u₀ := Polynomial.isUnit_C.mpr (Ne.isUnit (inv_ne_zero hlc))
  let p₀ : F[X] := p * u₀
  have hp₀_monic : p₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact mul_inv_cancel₀ hlc
  have hassoc₁ : Associated p p₀ := ⟨hu₀.unit, by rw [IsUnit.unit_spec]⟩
  have hp₀_irr : Irreducible p₀ := hassoc₁.irreducible_iff.mp hp
  have hassoc : Associated (p ^ e) (p₀ ^ e) :=
    ⟨(hu₀.pow e).unit, by rw [IsUnit.unit_spec, ← mul_pow]⟩
  have hspan : Ideal.span ({p ^ e} : Set F[X]) = Ideal.span ({p₀ ^ e} : Set F[X]) :=
    Ideal.span_singleton_eq_span_singleton.mpr hassoc
  let qEquiv : (F[X] ⧸ Ideal.span ({p ^ e} : Set F[X])) ≃ₗ[F[X]]
      (F[X] ⧸ Ideal.span ({p₀ ^ e} : Set F[X])) :=
    Submodule.quotEquivOfEq (Ideal.span ({p ^ e} : Set F[X]))
      (Ideal.span ({p₀ ^ e} : Set F[X])) hspan
  let eNorm : (F[X] ⧸ Ideal.span ({p ^ e} : Set F[X])) ≃ₗ[F]
      (F[X] ⧸ Ideal.span ({p₀ ^ e} : Set F[X])) :=
    qEquiv.restrictScalars F
  rw [← hasBlockDecomp_ringEquiv_iff (conjEndRingEquiv eNorm)]
  have hconj : conjEndRingEquiv eNorm
      { toFun := fun x ↦ (X : F[X]) • x
        map_add' := fun x y ↦ smul_add X x y
        map_smul' := fun c x ↦ smul_comm X c x } =
      { toFun := fun x ↦ (X : F[X]) • x
        map_add' := fun x y ↦ smul_add X x y
        map_smul' := fun c x ↦ smul_comm X c x } := by
    apply LinearMap.ext
    intro y
    simp only [conjEndRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.coe_mk, AddHom.coe_mk]
    change qEquiv ((X : F[X]) • qEquiv.symm y) = (X : F[X]) • y
    rw [map_smul, LinearEquiv.apply_symm_apply]
  rw [hconj]
  exact hasBlockDecomp_X_smul_quotient_monic p₀ hp₀_monic hp₀_irr e

private lemma hasBlockDecomp_end_of_finite_field {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] (φ : Module.End F V) :
    HasBlockDecomp φ := by
  let _ := Module.Free.of_divisionRing F V
  have htor : Module.IsTorsion F[X] (Module.AEval' φ) := by
    intro m
    refine ⟨⟨LinearMap.charpoly φ, (LinearMap.charpoly_monic φ).mem_nonZeroDivisors⟩, ?_⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of φ).surjective m
    change (LinearMap.charpoly φ : F[X]) • Module.AEval'.of φ v = 0
    rw [← Module.AEval.of_aeval_smul, LinearMap.aeval_self_charpoly φ, zero_smul, map_zero]
  obtain ⟨ι, fι, p, hp, e, ⟨iso⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := F[X]) (M := Module.AEval' φ) htor
  let _ : Fintype ι := fι
  classical
  let W : ι → Type _ := fun i ↦ F[X] ⧸ Ideal.span ({p i ^ e i} : Set F[X])
  let dsEqv : (⨁ i : ι, W i) ≃ₗ[F] ∀ i : ι, W i :=
    DirectSum.linearEquivFunOnFintype F ι W
  let eK : V ≃ₗ[F] ∀ i : ι, W i :=
    (Module.AEval'.of φ).trans ((iso.restrictScalars F).trans dsEqv)
  let g : ∀ i : ι, Module.End F (W i) := fun i ↦
    { toFun := fun w ↦ (X : F[X]) • w
      map_add' := fun x y ↦ smul_add X x y
      map_smul' := fun c x ↦ smul_comm X c x }
  have htuple : HasBlockDecomp g :=
    hasBlockDecomp_pi fun i ↦ hasBlockDecomp_X_smul_quotient (p i) (hp i) (e i)
  have hconj : conjEndRingEquiv eK φ = piEndRingHom g := by
    apply LinearMap.ext
    intro u
    obtain ⟨d, rfl⟩ := dsEqv.surjective u
    ext i
    have hsymm : eK.symm (dsEqv d) = (Module.AEval'.of φ).symm (iso.symm d) := by
      simp [eK]
    change eK (φ (eK.symm (dsEqv d))) i = (X : F[X]) • (dsEqv d i)
    rw [hsymm]
    have h1 : Module.AEval'.of φ (φ ((Module.AEval'.of φ).symm (iso.symm d))) =
        (X : F[X]) • iso.symm d := by
      rw [← Module.AEval'.X_smul_of, LinearEquiv.apply_symm_apply]
    have h2 : eK (φ ((Module.AEval'.of φ).symm (iso.symm d))) =
        dsEqv ((X : F[X]) • d) := by
      simp only [eK, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
      rw [h1, map_smul, LinearEquiv.apply_symm_apply]
    rw [h2]
    exact DFinsupp.smul_apply (X : F[X]) d i
  exact (hasBlockDecomp_ringEquiv_iff (conjEndRingEquiv eK)).mp
    (hconj.symm ▸ htuple.map piEndRingHom)

end CompanionBlockDecomp

/-! ### Decomposition theorems over finite fields -/

section FieldDecompositionMain

/-- Over a finite field `F`, every square matrix `A : Matrix ι ι F` decomposes as `A = P + N`
where `k ≥ 2`, `N ^ 2 = 0`, `P ^ k = P`, and `E = P ^ (k - 1)` is an idempotent satisfying
`P * E = E * P = P` and `E * N = N * E = N`. -/
theorem exists_potent_sqZero_decomp_of_finite_field {F ι : Type*} [Field F] [Finite F]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) :
    ∃ (k : ℕ) (P N : Matrix ι ι F),
      2 ≤ k ∧
        A = P + N ∧
        N ^ 2 = 0 ∧
        P ^ k = P ∧
        IsIdempotentElem (P ^ (k - 1)) ∧
        P * P ^ (k - 1) = P ∧
        P ^ (k - 1) * P = P ∧
        P ^ (k - 1) * N = N ∧
        N * P ^ (k - 1) = N := by
  let eqv : Matrix ι ι F ≃+* Module.End F (ι → F) :=
    (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toRingEquiv
  exact (hasBlockDecomp_ringEquiv_iff eqv).mp (hasBlockDecomp_end_of_finite_field (eqv A))

/-- Over a finite field `F`, every matrix `A : Matrix (Fin n) (Fin n) F` decomposes as `A = P + N`
where `k ≥ 2`, `N ^ 2 = 0`, `P ^ k = P`, and `E = P ^ (k - 1)` is an idempotent satisfying
`P * E = E * P = P` and `E * N = N * E = N`. -/
theorem exists_potent_sqZero_decomp_fin_of_finite_field {F : Type*} [Field F] [Finite F]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∃ (k : ℕ) (P N : Matrix (Fin n) (Fin n) F),
      2 ≤ k ∧
        A = P + N ∧
        N ^ 2 = 0 ∧
        P ^ k = P ∧
        IsIdempotentElem (P ^ (k - 1)) ∧
        P * P ^ (k - 1) = P ∧
        P ^ (k - 1) * P = P ∧
        P ^ (k - 1) * N = N ∧
        N * P ^ (k - 1) = N :=
  exists_potent_sqZero_decomp_of_finite_field A

/-- Every finite square matrix over a finite field is the sum of a potent matrix and a
square-zero matrix. -/
theorem isPotentAddSquareZero_matrix_of_finite_field {F ι : Type*} [Field F] [Finite F]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) : IsPotentAddSquareZero A := by
  obtain ⟨k, P, N, hk, hsum, hsq, hpow, _, _, _, _, _⟩ :=
    exists_potent_sqZero_decomp_of_finite_field A
  exact ⟨P, N, ⟨k, hk, hpow⟩, hsq, hsum⟩

/-- Every matrix in `Matrix (Fin n) (Fin n) F` over a finite field `F` is the sum of a potent
matrix and a square-zero matrix. -/
theorem isPotentAddSquareZero_matrix_fin_of_finite_field {F : Type*} [Field F] [Finite F]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : IsPotentAddSquareZero A :=
  isPotentAddSquareZero_matrix_of_finite_field A

end FieldDecompositionMain

/-! ### Concrete decomposition and corner witnesses -/

section ConcreteWitnesses

/-- Concrete witness over `ZMod 2`: the nilpotent `2 × 2` lower-triangular Jordan block `A` splits
as `P + N` with `P` the swap matrix (`3`-potent, `P ^ 2 = 1`) and `N` the upper-right matrix unit
(`N ^ 2 = 0`, `1 * N = N * 1 = N`). -/
theorem jordan_two_decomp_zmod_two :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let N : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    A = P + N ∧
      N ^ 2 = 0 ∧
      P ^ 3 = P ∧
      IsIdempotentElem (P ^ (3 - 1)) ∧
      IsUnit ((IsMPotent.isIdempotentElem_pow_sub_one (⟨by decide, by
        ext i j; fin_cases i <;> fin_cases j <;> decide⟩ : IsMPotent 3 P)).compress P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;> decide
  · exact IsMPotent.isUnit_compress
      ⟨by decide, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

end ConcreteWitnesses

end Papers.arxiv_2102_10460
