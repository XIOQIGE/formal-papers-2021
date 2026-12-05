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

public import Papers.arxiv_2112_00792.PfaffianCongruence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pfaffian Row/Column Congruence Transform (`lem:pfaffian row/col transform`)

This module proves Lemma `lem:pfaffian row/col transform` of Andrews–Forbes
(`arXiv:2112.00792`, §4.1) over every commutative ring `R`, computing the exact signed leading
coefficient of `f(M(Λ) X M(Λ)ᵀ)` under the lexicographic order on `Λ`, together with a compiling
`2 × 2` witness documenting the sign factor omitted in the source text.
-/

public section

namespace Papers.arxiv_2112_00792

open scoped BigOperators Matrix MonomialOrder
open MvPolynomial Matrix

section PfaffianRowTransform

/-- Lift `f(X)` to `f(M X Mᵀ) ∈ (R[X])[Λ]` for
`M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R)`. -/
@[expose] noncomputable def evalCongrPoly {R : Type*} [CommRing R] {m L : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R)) :
    MvPolynomial (StrictUpper m) R →+*
      MvPolynomial (Fin L) (MvPolynomial (StrictUpper m) R) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) fun p =>
    ∑ k : Fin m, ∑ l : Fin m,
      (M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
        MvPolynomial.C (genericSkewMatrix R m k l)

theorem evalCongrPoly_def {R : Type*} [CommRing R] {m L : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R)) :
    evalCongrPoly M =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) fun p =>
        ∑ k : Fin m, ∑ l : Fin m,
          (M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
            MvPolynomial.C (genericSkewMatrix R m k l) := rfl

/-- Coefficient-wise congruence action by a constant matrix `M : Matrix (Fin m) (Fin m) R`. -/
@[expose] noncomputable def mapCoeffSubstCongr {R : Type*} [CommRing R] {m L : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    MvPolynomial (Fin L) (MvPolynomial (StrictUpper m) R) →+*
      MvPolynomial (Fin L) (MvPolynomial (StrictUpper m) R) :=
  MvPolynomial.map (substCongrMat M).toRingHom

/-- Applying `X ↦ E_{i,j}(Λ_v) X E_{i,j}(Λ_v)ᵀ` to the coefficients of `g ∈ (R[X])[Λ]`. -/
@[expose] noncomputable def applyCongrElemPoly {R : Type*} [CommRing R] {m L : ℕ}
    (i j : Fin m) (v : Fin L) :
    MvPolynomial (Fin L) (MvPolynomial (StrictUpper m) R) →+*
      MvPolynomial (Fin L) (MvPolynomial (StrictUpper m) R) :=
  MvPolynomial.eval₂Hom
    (evalCongrPoly (elemMat m i j (MvPolynomial.X v)))
    MvPolynomial.X

private theorem pfaff_mem_support_of_C_mul {R σ : Type*} [CommRing R] {c : R}
    {p : MvPolynomial σ R} {e : σ →₀ ℕ} (h : e ∈ (MvPolynomial.C c * p).support) :
    e ∈ p.support :=
  MvPolynomial.mem_support_iff.2 fun h0 =>
    MvPolynomial.mem_support_iff.1 h (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])

private theorem pfaff_eq_zero_of_mem_support_C {R σ : Type*} [CommRing R] {c : R} {e : σ →₀ ℕ}
    (h : e ∈ (MvPolynomial.C c : MvPolynomial σ R).support) : e = 0 := by
  classical
  by_contra hne
  exact MvPolynomial.mem_support_iff.1 h (by rw [MvPolynomial.coeff_C]; simp [Ne.symm hne])

theorem evalCongrPoly_genericSkew_entry {R : Type*} [CommRing R] {m L : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R)) (a b : Fin m) :
    evalCongrPoly M (genericSkewMatrix R m a b) =
      ∑ k : Fin m, ∑ l : Fin m,
        (M a k * M b l).map MvPolynomial.C *
          MvPolynomial.C (genericSkewMatrix R m k l) := by
  have halt := genericSkewMatrix_isAlternating R m
  by_cases hlt : a < b
  · have hX : genericSkewMatrix R m a b = MvPolynomial.X ⟨(a, b), hlt⟩ := by
      simp [genericSkewMatrix_def, hlt]
    rw [hX, evalCongrPoly, MvPolynomial.eval₂Hom_X']
  · by_cases hgt : b < a
    · have hX : genericSkewMatrix R m a b = -MvPolynomial.X ⟨(b, a), hgt⟩ := by
        simp [genericSkewMatrix_def, hlt, hgt]
      rw [hX, map_neg, evalCongrPoly, MvPolynomial.eval₂Hom_X', ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [halt.2 l k, map_neg]; dsimp only; rw [mul_comm (M b k) (M a l)]; ring
    · have hab : a = b := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      subst hab
      rw [halt.1 a, map_zero]
      let S := MvPolynomial (Fin L) (MvPolynomial (StrictUpper m) R)
      let M' : Matrix (Fin m) (Fin m) S := M.map (MvPolynomial.map MvPolynomial.C)
      let X' : Matrix (Fin m) (Fin m) S := (genericSkewMatrix R m).map MvPolynomial.C
      have hX' : IsAlternating X' :=
        isAlternating_map (MvPolynomial.C : MvPolynomial (StrictUpper m) R →+* S) halt
      have h0 : (M' * X' * M'ᵀ) a a = 0 := (isAlternating_congruence hX' M').1 a
      rw [← h0]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M', X', Matrix.map_apply, map_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem applyCongrElemPoly_evalCongrPoly {R : Type*} [CommRing R] {m L : ℕ}
    (i j : Fin m) (v : Fin L)
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R))
    (f : MvPolynomial (StrictUpper m) R) :
    applyCongrElemPoly i j v (evalCongrPoly M f) =
      evalCongrPoly (M * elemMat m i j (MvPolynomial.X v)) f := by
  have hmap_id : ∀ q : MvPolynomial (Fin L) R,
      applyCongrElemPoly (m := m) i j v (q.map MvPolynomial.C) = q.map MvPolynomial.C := by
    intro q
    have hEq : (applyCongrElemPoly (R := R) (m := m) i j v).comp
        (MvPolynomial.map MvPolynomial.C) = MvPolynomial.map MvPolynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [applyCongrElemPoly, evalCongrPoly]
      · intro l; simp [applyCongrElemPoly]
    exact congrArg (fun φ => φ q) hEq
  have h : (applyCongrElemPoly (R := R) (m := m) i j v).comp (evalCongrPoly M) =
      evalCongrPoly (M * elemMat m i j (MvPolynomial.X v)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [applyCongrElemPoly, evalCongrPoly]
    · intro p
      simp only [RingHom.comp_apply, evalCongrPoly, MvPolynomial.eval₂Hom_X', map_sum]
      have hterm : ∀ k l : Fin m,
          applyCongrElemPoly i j v
            ((M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
              MvPolynomial.C (genericSkewMatrix R m k l)) =
          ∑ u : Fin m, ∑ w : Fin m,
            (M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
              ((elemMat m i j (MvPolynomial.X v) k u *
                elemMat m i j (MvPolynomial.X v) l w).map MvPolynomial.C *
                MvPolynomial.C (genericSkewMatrix R m u w)) := by
        intro k l
        rw [map_mul, hmap_id]
        have hev : applyCongrElemPoly i j v (MvPolynomial.C (genericSkewMatrix R m k l)) =
            ∑ u : Fin m, ∑ w : Fin m,
              (elemMat m i j (MvPolynomial.X v) k u *
                elemMat m i j (MvPolynomial.X v) l w).map MvPolynomial.C *
                MvPolynomial.C (genericSkewMatrix R m u w) := by
          simp only [applyCongrElemPoly, MvPolynomial.eval₂Hom_C]
          exact evalCongrPoly_genericSkew_entry (elemMat m i j (MvPolynomial.X v)) k l
        rw [hev, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.mul_sum ..
      calc ∑ k : Fin m, ∑ l : Fin m,
            applyCongrElemPoly i j v
              ((M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
                MvPolynomial.C (genericSkewMatrix R m k l))
          = ∑ k : Fin m, ∑ l : Fin m, ∑ u : Fin m, ∑ w : Fin m,
              (M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
                ((elemMat m i j (MvPolynomial.X v) k u *
                  elemMat m i j (MvPolynomial.X v) l w).map MvPolynomial.C *
                  MvPolynomial.C (genericSkewMatrix R m u w)) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hterm k l
        _ = ∑ u : Fin m, ∑ w : Fin m, ∑ k : Fin m, ∑ l : Fin m,
              (M p.1.1 k * elemMat m i j (MvPolynomial.X v) k u *
                (M p.1.2 l * elemMat m i j (MvPolynomial.X v) l w)).map MvPolynomial.C *
                MvPolynomial.C (genericSkewMatrix R m u w) := by
            rw [Finset.sum_comm]
            trans ∑ l : Fin m, ∑ u : Fin m, ∑ w : Fin m, ∑ k : Fin m,
                (M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
                  ((elemMat m i j (MvPolynomial.X v) k u *
                    elemMat m i j (MvPolynomial.X v) l w).map MvPolynomial.C *
                    MvPolynomial.C (genericSkewMatrix R m u w))
            · refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun l _ => by
                  simp only [map_mul]; ring
        _ = ∑ u : Fin m, ∑ w : Fin m,
              (((M * elemMat m i j (MvPolynomial.X v) :
                  Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R)) p.1.1 u) *
                ((M * elemMat m i j (MvPolynomial.X v) :
                  Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R)) p.1.2 w)).map MvPolynomial.C *
                MvPolynomial.C (genericSkewMatrix R m u w) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
            simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
            exact Finset.sum_comm
  exact congrArg (fun φ => φ f) h

theorem mapCoeffSubstCongr_evalCongrPoly {R : Type*} [CommRing R] {m L : ℕ}
    (M₀ : Matrix (Fin m) (Fin m) R)
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R))
    (f : MvPolynomial (StrictUpper m) R) :
    mapCoeffSubstCongr M₀ (evalCongrPoly M f) =
      evalCongrPoly (M * M₀.map MvPolynomial.C) f := by
  let M0P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R) := M₀.map MvPolynomial.C
  have hmap_c : ∀ q : MvPolynomial (Fin L) R,
      mapCoeffSubstCongr M₀ (q.map MvPolynomial.C) = q.map MvPolynomial.C := by
    intro q
    unfold mapCoeffSubstCongr
    rw [MvPolynomial.map_map]
    exact congrArg (fun φ => MvPolynomial.map φ q) (RingHom.ext fun r => by simp)
  have h : (mapCoeffSubstCongr M₀).comp (evalCongrPoly M) =
      evalCongrPoly (M * M0P) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [mapCoeffSubstCongr, evalCongrPoly]
    · intro p
      simp only [RingHom.comp_apply, evalCongrPoly, MvPolynomial.eval₂Hom_X', map_sum]
      have hterm : ∀ k l : Fin m,
          mapCoeffSubstCongr M₀ ((M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
              MvPolynomial.C (genericSkewMatrix R m k l)) =
          ∑ u : Fin m, ∑ w : Fin m,
            (M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
              ((M0P k u * M0P l w).map MvPolynomial.C *
                MvPolynomial.C (genericSkewMatrix R m u w)) := by
        intro k l
        rw [map_mul, hmap_c]
        have hev : mapCoeffSubstCongr M₀ (MvPolynomial.C (genericSkewMatrix R m k l)) =
            ∑ u : Fin m, ∑ w : Fin m,
              (M0P k u * M0P l w).map MvPolynomial.C *
                MvPolynomial.C (genericSkewMatrix R m u w) := by
          unfold mapCoeffSubstCongr
          rw [MvPolynomial.map_C]
          have hsub := congrFun (congrFun (substCongrMat_genericSkewMatrix M₀) k) l
          simp only [AlgHom.mapMatrix_apply, Matrix.map_apply] at hsub
          change MvPolynomial.C (substCongrMat M₀ (genericSkewMatrix R m k l)) = _
          rw [hsub]
          simp only [M0P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, map_sum,
            map_mul, MvPolynomial.map_C, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
        rw [hev, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.mul_sum ..
      calc ∑ k : Fin m, ∑ l : Fin m,
            mapCoeffSubstCongr M₀ ((M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
              MvPolynomial.C (genericSkewMatrix R m k l))
          = ∑ k : Fin m, ∑ l : Fin m, ∑ u : Fin m, ∑ w : Fin m,
              (M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
                ((M0P k u * M0P l w).map MvPolynomial.C *
                  MvPolynomial.C (genericSkewMatrix R m u w)) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hterm k l
        _ = ∑ u : Fin m, ∑ w : Fin m, ∑ k : Fin m, ∑ l : Fin m,
              (M p.1.1 k * M0P k u * (M p.1.2 l * M0P l w)).map MvPolynomial.C *
                MvPolynomial.C (genericSkewMatrix R m u w) := by
            rw [Finset.sum_comm]
            trans ∑ l : Fin m, ∑ u : Fin m, ∑ w : Fin m, ∑ k : Fin m,
                (M p.1.1 k * M p.1.2 l).map MvPolynomial.C *
                  ((M0P k u * M0P l w).map MvPolynomial.C *
                    MvPolynomial.C (genericSkewMatrix R m u w))
            · refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun l _ => by
                  simp only [map_mul]; ring
        _ = ∑ u : Fin m, ∑ w : Fin m,
              ((M * M0P) p.1.1 u * (M * M0P) p.1.2 w).map MvPolynomial.C *
                MvPolynomial.C (genericSkewMatrix R m u w) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
            simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
            exact Finset.sum_comm
  exact congrArg (fun φ => φ f) h

/-- Single-step elementary congruence action on a Pfaffian monomial in `(R[X])[Λ]`:
every monomial is `Finsupp.single v d` with `d ≤ subCount i j S`, and the coefficient of
`Finsupp.single v (subCount i j S)` is `(tabSubSign i j S : ℤ) * pfaffMonomial R (tabSub i j S)`.
-/
theorem evalCongrPoly_elemMat_pfaffMonomial {R : Type*} [CommRing R] {m L : ℕ}
    {i j : Fin m} (hij : i < j) (v : Fin L)
    (S : List (List (Fin m))) (hinc : ∀ r ∈ S, r.Pairwise (· < ·)) :
    let P := evalCongrPoly (elemMat m i j (MvPolynomial.X v)) (pfaffMonomial R S)
    (∀ e ∈ P.support, ∃ d ≤ subCount i j S, e = Finsupp.single v d) ∧
    P.coeff (Finsupp.single v (subCount i j S)) =
      ((tabSubSign i j S : ℤ) : MvPolynomial (StrictUpper m) R) *
        pfaffMonomial R (tabSub i j S) := by
  classical
  have hsingle : ∀ r : List (Fin m), r.Pairwise (· < ·) →
      evalCongrPoly (elemMat m i j (MvPolynomial.X v)) (pfaffList (genericSkewMatrix R m) r) =
        MvPolynomial.C (pfaffList (genericSkewMatrix R m) r) +
          if i ∈ r ∧ j ∉ r then
            MvPolynomial.X v *
              MvPolynomial.C (((rowSubSign i j r : ℤ) : MvPolynomial (StrictUpper m) R) *
                pfaffList (genericSkewMatrix R m) (rowSub i j r))
          else 0 := by
    intro r hr
    let Epoly : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) (MvPolynomial (StrictUpper m) R)) :=
      elemMat m i j (MvPolynomial.X v)
    let Xpoly : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) (MvPolynomial (StrictUpper m) R)) :=
      (genericSkewMatrix R m).map MvPolynomial.C
    have hmap : (genericSkewMatrix R m).map
        (evalCongrPoly (elemMat m i j (MvPolynomial.X v))) = Epoly * Xpoly * Epolyᵀ := by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.map_apply, evalCongrPoly_genericSkew_entry]
      have hE_eq : ∀ u w : Fin m,
          (elemMat m i j (MvPolynomial.X v) u w).map MvPolynomial.C = Epoly u w := by
        intro u w
        simp only [Epoly, elemMat_def, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
          Matrix.single, Matrix.of_apply, map_add]
        congr 1 <;> split_ifs <;> simp
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Xpoly, Matrix.map_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hE_eq a l, hE_eq b k]; ring
    rw [← pfaffList_map, hmap, pfaffList_elemMat_congr
      (isAlternating_map MvPolynomial.C (genericSkewMatrix_isAlternating R m)) hij
      (MvPolynomial.X v) hr]
    rw [pfaffList_map MvPolynomial.C, pfaffList_map MvPolynomial.C]
    congr 1
    split_ifs <;> simp [map_mul, map_intCast, mul_assoc]
  induction S with
  | nil =>
    simp only [pfaffMonomial_nil, map_one, subCount_def, tabSubSign_def, tabSub_def, List.map_nil,
      List.filter_nil, List.length_nil, List.prod_nil, Finsupp.single_zero, Units.val_one,
      Int.cast_one, one_mul]
    refine ⟨fun e he => ⟨0, le_rfl, by simpa using pfaff_eq_zero_of_mem_support_C he⟩, ?_⟩
    simp
  | cons r tl ih =>
    have hr := hinc r (List.mem_cons_self ..)
    have htl := ih (fun x hx => hinc x (List.mem_cons_of_mem _ hx))
    dsimp only at htl ⊢
    rw [pfaffMonomial_cons, map_mul, hsingle r hr]
    set Q := evalCongrPoly (elemMat m i j (MvPolynomial.X v)) (pfaffMonomial R tl)
    set ntl := subCount i j tl
    by_cases hcond : i ∈ r ∧ j ∉ r
    · have hcnt : subCount i j (r :: tl) = ntl + 1 := by
        simp [subCount_def, ntl, hcond, add_comm]
      have htab : tabSub i j (r :: tl) = rowSub i j r :: tabSub i j tl := rfl
      have hsgn : tabSubSign i j (r :: tl) = rowSubSign i j r * tabSubSign i j tl := by
        simp [tabSubSign_def]
      simp only [hcond.1, hcond.2, not_false_eq_true, and_self, ↓reduceIte]
      rw [add_mul, hcnt, htab, hsgn, pfaffMonomial_cons]
      have hcoeff_fst : (MvPolynomial.C (pfaffList (genericSkewMatrix R m) r) * Q).coeff
          (Finsupp.single v (ntl + 1)) = 0 := by
        rw [MvPolynomial.coeff_C_mul]
        have hq0 : Q.coeff (Finsupp.single v (ntl + 1)) = 0 := by
          by_contra hne
          rcases htl.1 _ (MvPolynomial.mem_support_iff.2 hne) with ⟨d, hd, hEq⟩
          have hv := congrArg (fun f : Fin L →₀ ℕ => f v) hEq
          simp only [Finsupp.single_eq_same] at hv
          omega
        rw [hq0, mul_zero]
      have hcoeff_snd : (MvPolynomial.X v * MvPolynomial.C (((rowSubSign i j r : ℤ) :
          MvPolynomial (StrictUpper m) R) *
            pfaffList (genericSkewMatrix R m) (rowSub i j r)) * Q).coeff
          (Finsupp.single v (ntl + 1)) =
          ((rowSubSign i j r : ℤ) : MvPolynomial (StrictUpper m) R) *
            pfaffList (genericSkewMatrix R m) (rowSub i j r) *
            Q.coeff (Finsupp.single v ntl) := by
        have hrew : MvPolynomial.X v * MvPolynomial.C (((rowSubSign i j r : ℤ) :
            MvPolynomial (StrictUpper m) R) *
              pfaffList (genericSkewMatrix R m) (rowSub i j r)) * Q =
            MvPolynomial.C (((rowSubSign i j r : ℤ) : MvPolynomial (StrictUpper m) R) *
              pfaffList (genericSkewMatrix R m) (rowSub i j r)) *
              (MvPolynomial.X v * Q) := by ring
        rw [hrew, MvPolynomial.coeff_C_mul]
        have hsingle_add : Finsupp.single v (ntl + 1) =
            Finsupp.single v 1 + Finsupp.single v ntl := by
          rw [← Finsupp.single_add]; congr 1; omega
        rw [hsingle_add, MvPolynomial.coeff_X_mul]
      constructor
      · intro e he
        rcases Finset.mem_union.1 (MvPolynomial.support_add he) with h1 | h2
        · rcases htl.1 e (pfaff_mem_support_of_C_mul h1) with ⟨d, hd, rfl⟩
          exact ⟨d, by omega, rfl⟩
        · have hrew : MvPolynomial.X v * MvPolynomial.C (((rowSubSign i j r : ℤ) :
              MvPolynomial (StrictUpper m) R) *
                pfaffList (genericSkewMatrix R m) (rowSub i j r)) * Q =
              MvPolynomial.C (((rowSubSign i j r : ℤ) : MvPolynomial (StrictUpper m) R) *
                pfaffList (genericSkewMatrix R m) (rowSub i j r)) *
                (MvPolynomial.X v * Q) := by ring
          rw [hrew] at h2
          have h2' := pfaff_mem_support_of_C_mul h2
          rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ h2') with ⟨e₁, he₁, e₂, he₂, rfl⟩
          have he₁' : e₁ = Finsupp.single v 1 := by
            rw [MvPolynomial.X] at he₁
            simpa using MvPolynomial.support_monomial_subset he₁
          rcases htl.1 e₂ he₂ with ⟨d, hd, rfl⟩
          refine ⟨d + 1, by omega, ?_⟩
          rw [he₁', ← Finsupp.single_add]; congr 1; omega
      · change (MvPolynomial.C (pfaffList (genericSkewMatrix R m) r) * Q).coeff
            (Finsupp.single v (ntl + 1)) +
          (MvPolynomial.X v * MvPolynomial.C (((rowSubSign i j r : ℤ) :
            MvPolynomial (StrictUpper m) R) *
              pfaffList (genericSkewMatrix R m) (rowSub i j r)) * Q).coeff
            (Finsupp.single v (ntl + 1)) = _
        rw [hcoeff_fst, zero_add, hcoeff_snd, htl.2]
        simp only [Units.val_mul, Int.cast_mul]; ring
    · have hcnt : subCount i j (r :: tl) = ntl := by simp [subCount_def, ntl, hcond]
      have hr_sub : rowSub i j r = r := by simp only [rowSub_def]; simp [hcond]
      have hr_sgn : rowSubSign i j r = 1 := by simp only [rowSubSign_def]; simp [hcond]
      have htab : tabSub i j (r :: tl) = r :: tabSub i j tl := by simp [tabSub_def, hr_sub]
      have hsgn : tabSubSign i j (r :: tl) = tabSubSign i j tl := by simp [tabSubSign_def, hr_sgn]
      simp only [hcond, ↓reduceIte]
      rw [add_zero, hcnt, htab, hsgn, pfaffMonomial_cons]
      constructor
      · intro e he
        exact htl.1 e (pfaff_mem_support_of_C_mul he)
      · rw [MvPolynomial.coeff_C_mul, htl.2]; ring

/-- Every monomial in `evalCongrPoly (elemMat m i j (X v)) f` is a pure power of `X v`. -/
private theorem evalCongrPoly_elemMat_support_single {R : Type*} [CommRing R] {m L : ℕ}
    {i j : Fin m} (hij : i < j) (v : Fin L)
    (f : MvPolynomial (StrictUpper m) R) (w : Fin L →₀ ℕ)
    (hw : w ∈ (evalCongrPoly (elemMat m i j (MvPolynomial.X v)) f).support) :
    ∃ d : ℕ, w = Finsupp.single v d := by
  classical
  have hX_single : ∀ (q : StrictUpper m) (w' : Fin L →₀ ℕ),
      w' ∈ (evalCongrPoly (elemMat m i j (MvPolynomial.X v))
        (MvPolynomial.X q : MvPolynomial (StrictUpper m) R)).support →
      ∃ d : ℕ, w' = Finsupp.single v d := by
    intro q w' hw''
    have hXq : (MvPolynomial.X q : MvPolynomial (StrictUpper m) R) =
        pfaffMonomial R [[q.1.1, q.1.2]] := by
      simp [pfaffMonomial_def, pfaffList_pair_genericSkew R q.2]
    have hpair_inc : ([q.1.1, q.1.2] : List (Fin m)).Pairwise (· < ·) := by simp [q.2]
    rw [hXq] at hw''
    rcases (evalCongrPoly_elemMat_pfaffMonomial (R := R) hij v [[q.1.1, q.1.2]]
      (by simp [hpair_inc])).1 w' hw'' with ⟨d, _, rfl⟩
    exact ⟨d, rfl⟩
  have hpow_single : ∀ (q : StrictUpper m) (r : ℕ) (w' : Fin L →₀ ℕ),
      w' ∈ ((evalCongrPoly (elemMat m i j (MvPolynomial.X v))
        (MvPolynomial.X q : MvPolynomial (StrictUpper m) R)) ^ r).support →
      ∃ d : ℕ, w' = Finsupp.single v d := by
    intro q r
    induction r with
    | zero =>
      intro w' hw''
      simp only [pow_zero] at hw''
      exact ⟨0, by simpa using pfaff_eq_zero_of_mem_support_C hw''⟩
    | succ r ihr =>
      intro w' hw''
      rw [pow_succ] at hw''
      rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ hw'') with
        ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rcases ihr a₁ ha₁ with ⟨d₁, rfl⟩
      rcases hX_single q a₂ ha₂ with ⟨d₂, rfl⟩
      exact ⟨d₁ + d₂, (Finsupp.single_add v d₁ d₂).symm⟩
  induction f using MvPolynomial.induction_on' generalizing w with
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add] at hw
    rcases Finset.mem_union.1 (MvPolynomial.support_add hw) with h1 | h2
    · exact hf₁ w h1
    · exact hf₂ w h2
  | monomial ex c =>
    have hcm : (MvPolynomial.monomial ex c : MvPolynomial (StrictUpper m) R) =
        MvPolynomial.C c * MvPolynomial.monomial ex (1 : R) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hcm, map_mul] at hw
    have hw' : w ∈ (evalCongrPoly (elemMat m i j (MvPolynomial.X v))
        (MvPolynomial.monomial ex (1 : R))).support := by
      have hC : evalCongrPoly (elemMat m i j (MvPolynomial.X v))
          (MvPolynomial.C c : MvPolynomial (StrictUpper m) R) =
          MvPolynomial.C (MvPolynomial.C c) := by simp [evalCongrPoly]
      rw [hC] at hw
      exact pfaff_mem_support_of_C_mul hw
    clear hw hcm c
    induction ex using Finsupp.induction generalizing w with
    | zero =>
      simp only [MvPolynomial.monomial_zero', map_one] at hw'
      exact ⟨0, by simpa using pfaff_eq_zero_of_mem_support_C hw'⟩
    | single_add q n ex' _ _ ihex =>
      have hmon : (MvPolynomial.monomial (Finsupp.single q n + ex') (1 : R) :
            MvPolynomial (StrictUpper m) R) =
          (MvPolynomial.X q) ^ n * MvPolynomial.monomial ex' (1 : R) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmon, map_mul, map_pow] at hw'
      rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ hw') with
        ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rcases ihex w₂ hw₂ with ⟨d₂, rfl⟩
      rcases hpow_single q n w₁ hw₁ with ⟨d₁, rfl⟩
      exact ⟨d₁ + d₂, (Finsupp.single_add v d₁ d₂).symm⟩

/-- Inductive prefix product action of `prefixElemMat R m k hk` on `pfaffMonomial R S`. -/
theorem evalCongrPoly_prefixElemMat_pfaffMonomial {R : Type*} [CommRing R] {m : ℕ}
    (S : List (List (Fin m))) (hinc : ∀ r ∈ S, r.Pairwise (· < ·)) :
    ∀ (k : ℕ) (hk : k ≤ (orderedPairs m).length),
      let P := evalCongrPoly (prefixElemMat R m k hk) (pfaffMonomial R S)
      let eTop := prefixTraceExp k S
      let sgn : ℤˣ := ((List.finRange k).map fun (j : Fin k) =>
        let p : Fin m × Fin m := (orderedPairs m)[j.1]'(lt_of_lt_of_le j.2 hk)
        tabSubSign p.1 p.2 (applySubList ((orderedPairs m).take j.1) S)).prod
      (∀ e ∈ P.support,
        (∀ l : Fin (orderedPairs m).length, k ≤ l.1 → e l = 0) ∧
        e ≼[MonomialOrder.lex] eTop) ∧
      P.coeff eTop =
        ((sgn : ℤ) : MvPolynomial (StrictUpper m) R) *
          pfaffMonomial R (applySubList ((orderedPairs m).take k) S) := by
  classical
  intro k
  induction k with
  | zero =>
    intro hk
    have hpre0 : prefixElemMat R m 0 hk = 1 := rfl
    have hev1 : evalCongrPoly (1 : Matrix (Fin m) (Fin m) (MvPolynomial
        (Fin (orderedPairs m).length) R)) (pfaffMonomial R S) =
        MvPolynomial.C (pfaffMonomial R S) := by
      have h : evalCongrPoly (1 : Matrix (Fin m) (Fin m) (MvPolynomial
          (Fin (orderedPairs m).length) R)) = MvPolynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [evalCongrPoly]
        · intro p
          simp only [evalCongrPoly, MvPolynomial.eval₂Hom_X', Matrix.one_apply]
          rw [Finset.sum_eq_single p.1.1]
          · rw [Finset.sum_eq_single p.1.2]
            · simp [genericSkewMatrix_def, p.2]
            · intro l _ hl; simp [Ne.symm hl]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk; rw [Finset.sum_eq_zero]; intro l _; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
      exact congrArg (fun φ => φ (pfaffMonomial R S)) h
    have he0 : prefixTraceExp 0 S = 0 := by ext l; simp [prefixTraceExp_def]
    dsimp only
    rw [hpre0, hev1, he0]
    refine ⟨fun e he => ?_, ?_⟩
    · have h0 := pfaff_eq_zero_of_mem_support_C he
      subst h0
      exact ⟨fun _ _ => rfl, le_rfl⟩
    · simp [applySubList_def]
  | succ k ih =>
    intro hk
    have hk' : k ≤ (orderedPairs m).length := Nat.le_of_succ_le hk
    have hih := ih hk'
    dsimp only at hih ⊢
    set P := evalCongrPoly (prefixElemMat R m k hk') (pfaffMonomial R S)
    set eTop := prefixTraceExp k S
    set S_k := applySubList ((orderedPairs m).take k) S
    set p : Fin m × Fin m := (orderedPairs m)[k]'hk
    have hp_lt : p.1 < p.2 := by
      have hmem : p ∈ orderedPairs m := List.getElem_mem hk
      rcases by simpa [orderedPairs_def] using hmem with ⟨a, b, hab, hEq⟩
      have h1 : p.1 = a := congrArg Prod.fst hEq.symm
      have h2 : p.2 = b := congrArg Prod.snd hEq.symm
      rw [h1, h2]; exact hab
    let v : Fin (orderedPairs m).length := ⟨k, hk⟩
    have hstep_eq : evalCongrPoly (prefixElemMat R m (k + 1) hk) (pfaffMonomial R S) =
        applyCongrElemPoly p.1 p.2 v P := by
      change evalCongrPoly (prefixElemMat R m k hk' * elemMat m p.1 p.2 (MvPolynomial.X v))
        (pfaffMonomial R S) = _
      exact (applyCongrElemPoly_evalCongrPoly p.1 p.2 v _ _).symm
    have hSk_inc : ∀ r ∈ S_k, r.Pairwise (· < ·) := by
      have haux : ∀ (L : List (Fin m × Fin m)) (T : List (List (Fin m))),
          (∀ r ∈ T, r.Pairwise (· < ·)) → ∀ r ∈ applySubList L T, r.Pairwise (· < ·) := by
        intro L
        induction L with
        | nil => intro T hT; exact hT
        | cons q tl ihL =>
          intro T hT
          exact ihL _ fun r hr => by
            rcases List.mem_map.1 hr with ⟨r', hr', rfl⟩
            exact pairwise_lt_rowSub (hT r' hr')
      exact haux _ S hinc
    let c_top := subCount p.1 p.2 S_k
    have heTop_next : prefixTraceExp (k + 1) S = eTop + Finsupp.single v c_top := by
      ext l
      simp only [prefixTraceExp_def, traceExp_def, eTop, Finsupp.add_apply, Finsupp.single_apply,
        v, c_top, S_k, p]
      change (if l.1 < k + 1 then _ else 0) = (if l.1 < k then _ else 0) + _
      by_cases hl : l.1 < k
      · have hl1 : l.1 < k + 1 := by omega
        have hne : (⟨k, hk⟩ : Fin (orderedPairs m).length) ≠ l := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hl, hl1, hne]
      · by_cases hlk : l.1 = k
        · have hlEq : l = (⟨k, hk⟩ : Fin (orderedPairs m).length) := Fin.ext hlk
          rw [hlEq]; simp
        · have hl1 : ¬ l.1 < k + 1 := by omega
          have hne : (⟨k, hk⟩ : Fin (orderedPairs m).length) ≠ l := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hl, hl1, hne]
    have hSk_next : applySubList ((orderedPairs m).take (k + 1)) S = tabSub p.1 p.2 S_k := by
      rw [List.take_succ_eq_append_getElem hk, applySubList_def, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      rfl
    have hev_mon : ∀ (e : Fin (orderedPairs m).length →₀ ℕ)
        (g : MvPolynomial (StrictUpper m) R),
        applyCongrElemPoly p.1 p.2 v (MvPolynomial.monomial e g) =
          MvPolynomial.monomial e 1 * evalCongrPoly (elemMat m p.1 p.2 (MvPolynomial.X v)) g := by
      intro e g
      have hcm : MvPolynomial.monomial e g = MvPolynomial.C g * MvPolynomial.monomial e 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hcm, map_mul, mul_comm]
      congr 1
      · rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd]
        simp only [applyCongrElemPoly, MvPolynomial.eval₂Hom_X', map_pow]
      · simp [applyCongrElemPoly]
    have hterm_supp : ∀ (e : Fin (orderedPairs m).length →₀ ℕ)
        (g : MvPolynomial (StrictUpper m) R) (u : Fin (orderedPairs m).length →₀ ℕ),
        u ∈ (applyCongrElemPoly p.1 p.2 v (MvPolynomial.monomial e g)).support →
        ∃ d : ℕ, u = e + Finsupp.single v d := by
      intro e g u hu
      rw [hev_mon] at hu
      rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ hu) with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      have hu₁' : u₁ = e := by simpa using MvPolynomial.support_monomial_subset hu₁
      rcases evalCongrPoly_elemMat_support_single hp_lt v g u₂ hu₂ with ⟨d, rfl⟩
      exact ⟨d, by rw [hu₁']⟩
    let Prest := P - MvPolynomial.monomial eTop (P.coeff eTop)
    have hP_split : P = MvPolynomial.monomial eTop (P.coeff eTop) + Prest := by simp [Prest]
    have hPrest_lt : ∀ e ∈ Prest.support,
        (∀ l : Fin (orderedPairs m).length, k ≤ l.1 → e l = 0) ∧
        e ≺[MonomialOrder.lex] eTop := by
      intro e he
      have hne : e ≠ eTop := fun hEq => by
        subst hEq; exact MvPolynomial.mem_support_iff.1 he (by simp [Prest])
      have heP : e ∈ P.support := by
        by_contra hnot
        exact MvPolynomial.mem_support_iff.1 he
          (by simp [Prest, MvPolynomial.notMem_support_iff.1 hnot, hne.symm])
      exact ⟨(hih.1 e heP).1,
        lt_of_le_of_ne (hih.1 e heP).2 fun hEq => hne (MonomialOrder.lex.toSyn.injective hEq)⟩
    have hPrest_img : ∀ u ∈ (applyCongrElemPoly p.1 p.2 v Prest).support,
        (∀ l : Fin (orderedPairs m).length, k + 1 ≤ l.1 → u l = 0) ∧
        u ≺[MonomialOrder.lex] eTop + Finsupp.single v c_top := by
      intro u hu
      rw [Prest.as_sum, map_sum] at hu
      rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum hu) with ⟨e, he, hue⟩
      rcases hterm_supp e (Prest.coeff e) u hue with ⟨d, rfl⟩
      obtain ⟨he0, helt⟩ := hPrest_lt e he
      constructor
      · intro l hl
        have hne : v ≠ l := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
        simp [he0 l (by omega), hne]
      · rw [MonomialOrder.lex_lt_iff] at helt ⊢
        rcases helt with ⟨l₀, hl₀_eq, hl₀_lt⟩
        have hl₀_lt_k : l₀.1 < k := by
          by_contra hge
          have h1 := he0 l₀ (not_lt.1 hge)
          have h2 : eTop l₀ = 0 := by simp [eTop, prefixTraceExp_def, not_lt.1 hge]
          change e l₀ < eTop l₀ at hl₀_lt
          rw [h1, h2] at hl₀_lt; exact lt_irrefl 0 hl₀_lt
        refine ⟨l₀, fun l hl => ?_, ?_⟩
        · have hne : v ≠ l := fun h => by
            have := congrArg Fin.val h; dsimp [v] at this
            have : l.1 < l₀.1 := hl; omega
          simp only [toLex_add, ofLex_add, ofLex_toLex, Finsupp.coe_add, Pi.add_apply,
            Finsupp.single_eq_of_ne hne.symm, add_zero]
          exact hl₀_eq l hl
        · have hne : v ≠ l₀ := fun h => by
            have := congrArg Fin.val h; dsimp [v] at this; omega
          simp only [toLex_add, ofLex_add, ofLex_toLex, Finsupp.coe_add, Pi.add_apply,
            Finsupp.single_eq_of_ne hne.symm, add_zero]
          exact hl₀_lt
    have htop_eval := evalCongrPoly_elemMat_pfaffMonomial (R := R) hp_lt v S_k hSk_inc
    let sgnPrev : ℤˣ := ((List.finRange k).map fun (j : Fin k) =>
      let q : Fin m × Fin m := (orderedPairs m)[j.1]'(lt_of_lt_of_le j.2 hk')
      tabSubSign q.1 q.2 (applySubList ((orderedPairs m).take j.1) S)).prod
    have htop_part : applyCongrElemPoly p.1 p.2 v (MvPolynomial.monomial eTop (P.coeff eTop)) =
        MvPolynomial.monomial eTop ((sgnPrev : ℤ) : MvPolynomial (StrictUpper m) R) *
          evalCongrPoly (elemMat m p.1 p.2 (MvPolynomial.X v)) (pfaffMonomial R S_k) := by
      rw [hev_mon, hih.2]
      have hCint : ∀ (z : ℤ) (g : MvPolynomial (StrictUpper m) R),
          evalCongrPoly (elemMat m p.1 p.2 (MvPolynomial.X v))
            ((z : MvPolynomial (StrictUpper m) R) * g) =
          MvPolynomial.C (z : MvPolynomial (StrictUpper m) R) *
            evalCongrPoly (elemMat m p.1 p.2 (MvPolynomial.X v)) g := by
        intro z g; rw [map_mul, map_intCast, map_intCast]
      rw [hCint]
      have hmul : MvPolynomial.monomial eTop (1 : MvPolynomial (StrictUpper m) R) *
          MvPolynomial.C ((sgnPrev : ℤ) : MvPolynomial (StrictUpper m) R) =
          MvPolynomial.monomial eTop ((sgnPrev : ℤ) : MvPolynomial (StrictUpper m) R) := by
        rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]
      rw [← mul_assoc, hmul]
    rw [hstep_eq, hP_split, map_add, heTop_next, hSk_next]
    constructor
    · intro u hu
      rcases Finset.mem_union.1 (MvPolynomial.support_add hu) with h1 | h2
      · rw [htop_part] at h1
        rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ h1) with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        have hu₁' : u₁ = eTop := by simpa using MvPolynomial.support_monomial_subset hu₁
        rcases htop_eval.1 u₂ hu₂ with ⟨d, hd, rfl⟩
        rw [hu₁']
        constructor
        · intro l hl
          have hne : v ≠ l := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
          have he0 : eTop l = 0 := by simp [eTop, prefixTraceExp_def, show ¬ l.1 < k by omega]
          simp [he0, hne]
        · rcases eq_or_lt_of_le hd with rfl | hlt
          · exact le_rfl
          · apply le_of_lt
            rw [MonomialOrder.lex_lt_iff]
            refine ⟨v, fun l hl => ?_, ?_⟩
            · have hne : v ≠ l := ne_of_gt hl
              simp [hne]
            · simp only [toLex_add, ofLex_add, ofLex_toLex, Finsupp.coe_add, Pi.add_apply,
                Finsupp.single_eq_same, add_lt_add_iff_left]
              exact hlt
      · exact ⟨(hPrest_img u h2).1, le_of_lt (hPrest_img u h2).2⟩
    · change (applyCongrElemPoly p.1 p.2 v (MvPolynomial.monomial eTop (P.coeff eTop))).coeff
          (eTop + Finsupp.single v c_top) +
        (applyCongrElemPoly p.1 p.2 v Prest).coeff (eTop + Finsupp.single v c_top) = _
      have hrest0 : (applyCongrElemPoly p.1 p.2 v Prest).coeff
          (eTop + Finsupp.single v c_top) = 0 := by
        by_contra hne
        exact lt_irrefl _ (hPrest_img _ (MvPolynomial.mem_support_iff.2 hne)).2
      rw [hrest0, add_zero, htop_part, MvPolynomial.coeff_monomial_mul']
      simp only [le_self_add, ↓reduceIte, add_tsub_cancel_left]
      rw [htop_eval.2]
      have hfinRange : (List.finRange (k + 1)).map (fun j : Fin (k + 1) =>
          let q : Fin m × Fin m := (orderedPairs m)[j.1]'(lt_of_lt_of_le j.2 hk)
          tabSubSign q.1 q.2 (applySubList ((orderedPairs m).take j.1) S)) =
          ((List.finRange k).map fun j : Fin k =>
            let q : Fin m × Fin m := (orderedPairs m)[j.1]'(lt_of_lt_of_le j.2 hk')
            tabSubSign q.1 q.2 (applySubList ((orderedPairs m).take j.1) S)) ++
            [tabSubSign p.1 p.2 S_k] := by
        apply List.ext_getElem (by simp)
        intro u hu₁ hu₂
        simp only [List.length_map, List.length_finRange] at hu₁
        by_cases huk : u < k
        · rw [List.getElem_append_left (by simp [huk])]
          simp
        · have heq : u = k := by omega
          subst heq
          rw [List.getElem_append_right (by simp)]
          simp [p, S_k]
      rw [hfinRange, List.prod_append, List.prod_singleton, Units.val_mul, Int.cast_mul]
      ring

/-- Single-monomial action of `leftTransformMat R m` (`M(Λ)`) by congruence on a standard Pfaffian
monomial `[S](X)`: every monomial is `≼[lex] traceExp S` and the coefficient at `traceExp S` is
`(compositeSign S : ℤ) * [K_{shape S}](X)`. -/
theorem evalCongrPoly_leftTransformMat_pfaffMonomial {R : Type*} [CommRing R] {m : ℕ}
    (S : List (List (Fin m))) (hstd : IsStandardPfaffTab S) :
    let P := evalCongrPoly (leftTransformMat R m) (pfaffMonomial R S)
    (∀ e ∈ P.support, e ≼[MonomialOrder.lex] traceExp S) ∧
    P.coeff (traceExp S) =
      ((compositeSign S : ℤ) : MvPolynomial (StrictUpper m) R) *
        pfaffMonomial R (canonTab m (tabShape S)) := by
  have hrev_eq : leftTransformMat R m =
      prefixElemMat R m (orderedPairs m).length le_rfl *
        (revMat (S := R) m).map MvPolynomial.C := by
    simp only [leftTransformMat_def]
    congr 1; ext a b; simp [revMat_def, Matrix.map_apply]
  have hmap_eq : evalCongrPoly (leftTransformMat R m) (pfaffMonomial R S) =
      mapCoeffSubstCongr (revMat (S := R) m)
        (evalCongrPoly (prefixElemMat R m (orderedPairs m).length le_rfl) (pfaffMonomial R S)) := by
    rw [hrev_eq, mapCoeffSubstCongr_evalCongrPoly]
  have hpre := evalCongrPoly_prefixElemMat_pfaffMonomial (R := R) S hstd.1.2.1
    (orderedPairs m).length le_rfl
  have heTop : prefixTraceExp (orderedPairs m).length S = traceExp S := by
    ext j; simp [prefixTraceExp_def]
  have hbd : ∀ x ∈ tabShape S, x ≤ m := tabShape_le_of_isConjSemistandard hstd.1
  have heven : ∀ x ∈ tabShape S, x % 2 = 0 := fun x hx => by
    rcases List.mem_map.1 hx with ⟨r, hr, rfl⟩
    exact hstd.2 r hr
  have hcomp : applySubList ((orderedPairs m).take (orderedPairs m).length) S =
      revCanonTableau m (tabShape S) hbd := by
    rw [List.take_length]
    exact compositeSub_eq_revCanon hstd.1
  dsimp only at hpre ⊢
  rw [hmap_eq]
  constructor
  · intro e he
    have he_pre := MvPolynomial.support_map_subset _ _ he
    simpa [heTop] using (hpre.1 e he_pre).2
  · unfold mapCoeffSubstCongr
    rw [MvPolynomial.coeff_map, ← heTop, hpre.2, hcomp]
    let sgn0 : ℤˣ := ((List.finRange (orderedPairs m).length).map
      fun (j : Fin (orderedPairs m).length) =>
        let p : Fin m × Fin m := (orderedPairs m)[j.1]'j.2
        tabSubSign p.1 p.2 (applySubList ((orderedPairs m).take j.1) S)).prod
    change substCongrMat (revMat (S := R) m)
      (((sgn0 : ℤ) : MvPolynomial (StrictUpper m) R) *
        pfaffMonomial R (revCanonTableau m (tabShape S) hbd)) = _
    rw [map_mul, map_intCast,
      substCongrMat_revMat_pfaffMonomial_revCanon (tabShape S) hbd heven,
      ← canonTab_eq_stdCanonTab _ hbd]
    have hCint : MvPolynomial.C ((revTabSign (tabShape S) : ℤ) : R) =
        ((revTabSign (tabShape S) : ℤ) : MvPolynomial (StrictUpper m) R) := by simp
    rw [hCint]
    simp only [compositeSign_def, sgn0, Units.val_mul, Int.cast_mul, Fin.getElem_fin]
    ring

/-- **Lemma `lem:pfaffian row/col transform` (exact signed form)** over every commutative ring `R`:
for any finite nonempty linear combination `f = ∑_{k ∈ s} α_k [S_k](X)` of standard Pfaffian
monomials, let `eMax` be the lex-maximum of `traceExp S_k` over `k ∈ s` and
`A = {k ∈ s | traceExp S_k = eMax}`. Then `A` is nonempty, every monomial in
`evalCongrPoly (leftTransformMat R m) f` is `≼[lex] eMax`, and its coefficient at `eMax` is
`∑_{k ∈ A} C ((compositeSign (S k) : ℤ) * α k) * [K_{shape (S k)}](X)`. -/
theorem pfaffian_row_transform_top_coeff {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (α : ι → R)
    (S : ι → List (List (Fin m)))
    (hstd : ∀ k ∈ s, IsStandardPfaffTab (S k)) :
    let eMax : Fin (orderedPairs m).length →₀ ℕ :=
      MonomialOrder.lex.toSyn.symm
        (s.sup' hs fun k => MonomialOrder.lex.toSyn (traceExp (S k)))
    let A : Finset ι := s.filter fun k => traceExp (S k) = eMax
    let F := evalCongrPoly (leftTransformMat R m)
      (∑ k ∈ s, MvPolynomial.C (α k) * pfaffMonomial R (S k))
    A.Nonempty ∧
    (∀ e ∈ F.support, e ≼[MonomialOrder.lex] eMax) ∧
    F.coeff eMax = ∑ k ∈ A,
      MvPolynomial.C (((compositeSign (S k) : ℤ) : R) * α k) *
        pfaffMonomial R (canonTab m (tabShape (S k))) := by
  classical
  dsimp only
  set eMax := MonomialOrder.lex.toSyn.symm
    (s.sup' hs fun k => MonomialOrder.lex.toSyn (traceExp (S k)))
  set A := s.filter fun k => traceExp (S k) = eMax
  have hle_max : ∀ k ∈ s, traceExp (S k) ≼[MonomialOrder.lex] eMax := fun k hk =>
    Finset.le_sup' (fun k => MonomialOrder.lex.toSyn (traceExp (S k))) hk
  have hA_ne : A.Nonempty := by
    obtain ⟨k₀, hk₀, hEq⟩ := Finset.exists_mem_eq_sup' hs
      (fun k => MonomialOrder.lex.toSyn (traceExp (S k)))
    refine ⟨k₀, Finset.mem_filter.2 ⟨hk₀, ?_⟩⟩
    exact MonomialOrder.lex.toSyn.injective hEq.symm
  have hF_sum : evalCongrPoly (leftTransformMat R m)
      (∑ k ∈ s, MvPolynomial.C (α k) * pfaffMonomial R (S k)) =
      ∑ k ∈ s, MvPolynomial.C (MvPolynomial.C (α k)) *
        evalCongrPoly (leftTransformMat R m) (pfaffMonomial R (S k)) := by
    simp only [evalCongrPoly, map_sum, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  refine ⟨hA_ne, ?_, ?_⟩
  · intro e he
    rw [hF_sum] at he
    rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum he) with ⟨k, hk, hek⟩
    exact le_trans
      ((evalCongrPoly_leftTransformMat_pfaffMonomial (R := R) (S k) (hstd k hk)).1 e
        (pfaff_mem_support_of_C_mul hek))
      (hle_max k hk)
  · rw [hF_sum, MvPolynomial.coeff_sum, ← Finset.sum_filter_add_sum_filter_not s
      (fun k => traceExp (S k) = eMax)]
    have hzero : ∑ k ∈ s.filter (fun k => ¬ traceExp (S k) = eMax),
        (MvPolynomial.C (MvPolynomial.C (α k)) *
          evalCongrPoly (leftTransformMat R m) (pfaffMonomial R (S k))).coeff eMax = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_filter] at hk
      rw [MvPolynomial.coeff_C_mul]
      have h0 : (evalCongrPoly (leftTransformMat R m) (pfaffMonomial R (S k))).coeff eMax = 0 := by
        by_contra hne
        have hle := (evalCongrPoly_leftTransformMat_pfaffMonomial (R := R) (S k)
          (hstd k hk.1)).1 eMax (MvPolynomial.mem_support_iff.2 hne)
        exact hk.2 (MonomialOrder.lex.toSyn.injective (le_antisymm (hle_max k hk.1) hle))
      rw [h0, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    rw [MvPolynomial.coeff_C_mul, ← hk.2,
      (evalCongrPoly_leftTransformMat_pfaffMonomial (R := R) (S k) (hstd k hk.1)).2]
    simp only [map_mul, map_intCast]; ring

/-- **Compiling witness for the omitted sign in `lem:pfaffian row/col transform`
(Andrews–Forbes, L1757 & L1802).** For `m = 2` and `f(X) = [[0, 1]](X) = X_{0,1}`,
`M(Λ) = E_{0,1}(λ) · J_2` has `det(M(Λ)) = -1`, so
`LC(f(M(Λ) X M(Λ)ᵀ)) = -[K_{[2]}](X) ≠ [K_{[2]}](X)` over `ℤ`. -/
theorem pfaffian_row_transform_sign_counterexample :
    let S : List (List (Fin 2)) := [[0, 1]]
    let F := evalCongrPoly (leftTransformMat ℤ 2) (pfaffMonomial ℤ S)
    F.coeff (traceExp S) = - pfaffMonomial ℤ (canonTab 2 [2]) ∧
    F.coeff (traceExp S) ≠ pfaffMonomial ℤ (canonTab 2 [2]) := by
  let S : List (List (Fin 2)) := [[0, 1]]
  have hstd : IsStandardPfaffTab S := by
    refine ⟨⟨⟨by decide, by decide⟩, ?_, ?_⟩, ?_⟩
    · intro r hr; simp only [S, List.mem_singleton] at hr; subst hr; decide
    · intro i₁ i₂ h₁ h₂ _ j _ _
      have : i₁ = 0 := by simp [S] at h₁; omega
      have : i₂ = 0 := by simp [S] at h₂; omega
      subst_vars; exact le_rfl
    · intro r hr; simp only [S, List.mem_singleton] at hr; subst hr; decide
  have hres := evalCongrPoly_leftTransformMat_pfaffMonomial (R := ℤ) S hstd
  have hsgn : compositeSign S = -1 := by decide
  have hsh : tabShape S = [2] := rfl
  have hEq : (evalCongrPoly (leftTransformMat ℤ 2) (pfaffMonomial ℤ S)).coeff (traceExp S) =
      - pfaffMonomial ℤ (canonTab 2 [2]) := by
    rw [hres.2, hsgn, hsh]; simp
  refine ⟨hEq, ?_⟩
  rw [hEq]
  intro hneg
  have hev := congrArg (MvPolynomial.eval fun _ : StrictUpper 2 => (1 : ℤ)) hneg
  have h1 : MvPolynomial.eval (fun _ : StrictUpper 2 => (1 : ℤ))
      (pfaffMonomial ℤ (canonTab 2 [2])) = 1 := by
    have hcan : canonTab 2 [2] = S := by decide
    rw [hcan]
    simp [S, pfaffMonomial_def, pfaffList_pair_genericSkew]
  rw [map_neg, h1] at hev
  omega

end PfaffianRowTransform

end Papers.arxiv_2112_00792
