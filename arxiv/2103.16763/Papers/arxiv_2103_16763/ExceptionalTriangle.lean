module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tori Braun, James Carzon, Jenna Gorham,
   Kelly Jabbusch, "Classifying toric 3-fold codes of dimensions 4 and 5", arXiv:2103.16763,
   https://arxiv.org/abs/2103.16763. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldWeil
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveModel
public import Papers.arxiv_2103_16763.Defs
public import TauCeti.FieldTheory.FunctionField.Consequences.RiemannInequality
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Hasse--Weil Zero Bound for the Exceptional Triangle $P^{(4)}_4$

This module proves that every nonzero Laurent polynomial supported on the exceptional planar
$4$-point triangle $P^{(4)}_4 = \mathrm{conv}\{(0,0), (1,0), (0,1), (-1,-1)\}$ over
$\mathbb{F}_q$ ($q \ge 3$) has strictly fewer than $1 + q + 2\sqrt{q}$ zeros in
$(\mathbb{F}_q^*)^2$ (`sec. 2`, leading to `ineq:mindistP4`).
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

open MvPolynomial
open scoped IntermediateField Polynomial

section ExceptionalTriangle

variable (F : Type*) [Field F]

/-- The cleared-denominator cubic $b X_0^2 X_1 + c X_0 X_1^2 + a X_0 X_1 + d \in F[X_0, X_1]$
of the exceptional triangle $P^{(4)}_4$ is absolutely irreducible over any field $F$ whenever
$b, c, d \neq 0$. -/
private lemma isAbsolutelyIrreducible_exceptionalTriangle (a b c d : F)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 + C d :
      MvPolynomial (Fin 2) F).IsAbsolutelyIrreducible := by
  classical
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have hbL : ι b ≠ 0 := (map_ne_zero ι).mpr hb
  have hcL : ι c ≠ 0 := (map_ne_zero ι).mpr hc
  have hdL : ι d ≠ 0 := (map_ne_zero ι).mpr hd
  let e := Polynomial.Bivariate.equivMvPolynomial L
  let Q : Polynomial (Polynomial L) :=
    Polynomial.C (Polynomial.C (ι c) * Polynomial.X) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C (ι b) * Polynomial.X ^ 2 + Polynomial.C (ι a) * Polynomial.X) *
        Polynomial.X +
      Polynomial.C (Polynomial.C (ι d))
  have hQ_map : e.symm ((C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 + C d :
      MvPolynomial (Fin 2) F).map ι) = Q := by
    dsimp only [e, Q]
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.Bivariate.equivMvPolynomial_symm_C,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_1]
    ring
  have hQ_deg : Q.natDegree = 2 := by
    have hlead_ne : Polynomial.C (ι c) * (Polynomial.X : L[X]) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hcL) Polynomial.X_ne_zero
    have hdeg_le : Q.natDegree ≤ 2 := by
      dsimp only [Q]; compute_degree!
    have hcoeff2 : Q.coeff 2 = Polynomial.C (ι c) * Polynomial.X := by
      dsimp only [Q]; compute_degree!
    exact le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (hcoeff2 ▸ hlead_ne))
  have hQ_prim : Q.IsPrimitive := by
    intro g hg
    obtain ⟨R, hR⟩ := hg
    have hg0 : g ∣ Q.coeff 0 := ⟨R.coeff 0, by rw [hR, Polynomial.coeff_C_mul]⟩
    have hc0 : Q.coeff 0 = Polynomial.C (ι d) := by
      dsimp only [Q]
      simp
    rw [hc0] at hg0
    exact isUnit_of_dvd_unit hg0 (Polynomial.isUnit_C.mpr hdL.isUnit)
  have hQ_irr_frac : Irreducible (Q.map (algebraMap L[X] (RatFunc L))) := by
    let QK := Q.map (algebraMap L[X] (RatFunc L))
    have hdeg_frac : QK.natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective
        (IsFractionRing.injective L[X] (RatFunc L)), hQ_deg]
    have hQK_ne : QK ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg_frac; omega
    have hno_root : ∀ r : RatFunc L, QK.eval r ≠ 0 := by
      intro r hr
      obtain ⟨u, v, hv0, rfl⟩ := IsFractionRing.div_surjective (A := L[X]) r
      have hv_ne : v ≠ 0 := nonZeroDivisors.ne_zero hv0
      have hgcd_ne : gcd u v ≠ 0 := fun h0 ↦ hv_ne (eq_zero_of_zero_dvd (h0 ▸ gcd_dvd_right u v))
      let u₀ : L[X] := u / gcd u v
      let v₀ : L[X] := v / gcd u v
      have hu_eq : u = gcd u v * u₀ :=
        (EuclideanDomain.mul_div_cancel' hgcd_ne (gcd_dvd_left u v)).symm
      have hv_eq : v = gcd u v * v₀ :=
        (EuclideanDomain.mul_div_cancel' hgcd_ne (gcd_dvd_right u v)).symm
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv_ne (by rw [hv_eq, h0, mul_zero])
      have hcop_uv : IsCoprime u₀ v₀ :=
        _root_.isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hgcd_ne
      have hgcd_frac : algebraMap L[X] (RatFunc L) (gcd u v) ≠ 0 := fun h0 ↦
        hgcd_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mp h0)
      have hu_map : algebraMap L[X] (RatFunc L) u =
          algebraMap L[X] (RatFunc L) (gcd u v) * algebraMap L[X] (RatFunc L) u₀ := by
        conv_lhs => rw [hu_eq, map_mul]
      have hv_map : algebraMap L[X] (RatFunc L) v =
          algebraMap L[X] (RatFunc L) (gcd u v) * algebraMap L[X] (RatFunc L) v₀ := by
        conv_lhs => rw [hv_eq, map_mul]
      have hmk_eq : algebraMap L[X] (RatFunc L) u / algebraMap L[X] (RatFunc L) v =
          algebraMap L[X] (RatFunc L) u₀ / algebraMap L[X] (RatFunc L) v₀ := by
        rw [hu_map, hv_map, mul_div_mul_left (algebraMap L[X] (RatFunc L) u₀)
          (algebraMap L[X] (RatFunc L) v₀) hgcd_frac]
      rw [hmk_eq, Polynomial.eval_map] at hr
      have hclear : algebraMap L[X] (RatFunc L)
          ((Polynomial.C (ι c) * Polynomial.X) * u₀ ^ 2 +
            (Polynomial.C (ι b) * Polynomial.X ^ 2 + Polynomial.C (ι a) * Polynomial.X) * u₀ * v₀ +
            Polynomial.C (ι d) * v₀ ^ 2) = 0 := by
        have hv₀_frac : algebraMap L[X] (RatFunc L) v₀ ≠ 0 := fun h0 ↦
          hv₀_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mp h0)
        dsimp only [Q] at hr
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X, Polynomial.eval₂_pow] at hr
        simp only [map_add, map_mul, map_pow]
        have hr2 : (algebraMap L[X] (RatFunc L) v₀) ^ 2 *
            (algebraMap L[X] (RatFunc L) (Polynomial.C (ι c) * Polynomial.X) *
                (algebraMap L[X] (RatFunc L) u₀ / algebraMap L[X] (RatFunc L) v₀) ^ 2 +
              algebraMap L[X] (RatFunc L)
                  (Polynomial.C (ι b) * Polynomial.X ^ 2 + Polynomial.C (ι a) * Polynomial.X) *
                (algebraMap L[X] (RatFunc L) u₀ / algebraMap L[X] (RatFunc L) v₀) +
              algebraMap L[X] (RatFunc L) (Polynomial.C (ι d))) = 0 := by
          rw [hr, mul_zero]
        field_simp [hv₀_frac] at hr2
        simp only [map_add, map_mul, map_pow] at hr2
        linear_combination hr2
      have hpoly0 : (Polynomial.C (ι c) * Polynomial.X) * u₀ ^ 2 +
          (Polynomial.C (ι b) * Polynomial.X ^ 2 + Polynomial.C (ι a) * Polynomial.X) * u₀ * v₀ +
          Polynomial.C (ι d) * v₀ ^ 2 = 0 :=
        (map_eq_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mp hclear
      have hX_prime : Prime (Polynomial.X : L[X]) := Polynomial.prime_X
      have hX_dvd_dv2 : (Polynomial.X : L[X]) ∣ Polynomial.C (ι d) * v₀ ^ 2 := by
        refine ⟨-(Polynomial.C (ι c) * u₀ ^ 2 +
          (Polynomial.C (ι b) * Polynomial.X + Polynomial.C (ι a)) * u₀ * v₀), ?_⟩
        linear_combination hpoly0
      have hX_ndvd_d : ¬ ((Polynomial.X : L[X]) ∣ Polynomial.C (ι d)) := by
        intro hdvd
        have hunit := isUnit_of_dvd_unit hdvd (Polynomial.isUnit_C.mpr hdL.isUnit)
        exact Polynomial.not_isUnit_X hunit
      have hX_dvd_v₀ : (Polynomial.X : L[X]) ∣ v₀ :=
        hX_prime.dvd_of_dvd_pow ((hX_prime.dvd_or_dvd hX_dvd_dv2).resolve_left hX_ndvd_d)
      obtain ⟨w, hw_eq⟩ := id hX_dvd_v₀
      have hX2_dvd : (Polynomial.X : L[X]) ^ 2 ∣ (Polynomial.C (ι c) * Polynomial.X) * u₀ ^ 2 := by
        refine ⟨-((Polynomial.C (ι b) * Polynomial.X + Polynomial.C (ι a)) * u₀ * w +
          Polynomial.C (ι d) * w ^ 2), ?_⟩
        rw [hw_eq] at hpoly0
        linear_combination hpoly0
      have hX_dvd_cu2 : (Polynomial.X : L[X]) ∣ Polynomial.C (ι c) * u₀ ^ 2 := by
        obtain ⟨q, hq⟩ := hX2_dvd
        refine ⟨q, ?_⟩
        have hq' : Polynomial.X * (Polynomial.C (ι c) * u₀ ^ 2) =
            Polynomial.X * (Polynomial.X * q) := by
          linear_combination hq
        exact mul_left_cancel₀ Polynomial.X_ne_zero hq'
      have hX_ndvd_c : ¬ ((Polynomial.X : L[X]) ∣ Polynomial.C (ι c)) := by
        intro hdvd
        exact Polynomial.not_isUnit_X
          (isUnit_of_dvd_unit hdvd (Polynomial.isUnit_C.mpr hcL.isUnit))
      have hX_dvd_u₀ : (Polynomial.X : L[X]) ∣ u₀ :=
        hX_prime.dvd_of_dvd_pow ((hX_prime.dvd_or_dvd hX_dvd_cu2).resolve_left hX_ndvd_c)
      exact Polynomial.not_isUnit_X (hcop_uv.isUnit_of_dvd' hX_dvd_u₀ hX_dvd_v₀)
    refine ⟨fun hu ↦ by
      rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at hdeg_frac
      exact absurd hdeg_frac (by decide), ?_⟩
    intro A B hAB
    have hA_ne : A ≠ 0 := fun h0 ↦ hQK_ne (by dsimp only [QK]; rw [hAB, h0, zero_mul])
    have hB_ne : B ≠ 0 := fun h0 ↦ hQK_ne (by dsimp only [QK]; rw [hAB, h0, mul_zero])
    have hdeg_sum : A.natDegree + B.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hAB, hdeg_frac]
    by_cases hA0 : A.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hA0]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hA_ne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, h0, map_zero]))
    · by_cases hB0 : B.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hB0]
        exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hB_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hB0, h0, map_zero]))
      · exfalso
        have hApos : 0 < A.natDegree := Nat.pos_of_ne_zero hA0
        have hBpos : 0 < B.natDegree := Nat.pos_of_ne_zero hB0
        have hA1 : A.natDegree = 1 := by omega
        have hlead : A.coeff 1 ≠ 0 := by
          rw [← hA1]; exact Polynomial.leadingCoeff_ne_zero.mpr hA_ne
        let r : RatFunc L := -A.coeff 0 / A.coeff 1
        have hAr : A.eval r = 0 := by
          rw [Polynomial.eval_eq_sum_range, hA1, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [pow_zero, mul_one, pow_one, r]
          rw [mul_div_cancel₀ _ hlead, add_neg_cancel]
        exact hno_root r (by dsimp only [QK]; rw [hAB, Polynomial.eval_mul, hAr, zero_mul])
  have hQ_irr : Irreducible Q := by
    refine ⟨fun hu ↦ hQ_irr_frac.1 (hu.map (Polynomial.mapRingHom (algebraMap L[X] (RatFunc L)))),
      fun A B hAB ↦ ?_⟩
    have hAB_K : Q.map (algebraMap L[X] (RatFunc L)) =
        A.map (algebraMap L[X] (RatFunc L)) * B.map (algebraMap L[X] (RatFunc L)) := by
      rw [hAB, Polynomial.map_mul]
    rcases hQ_irr_frac.2 hAB_K with hAK | hBK
    · left
      have hAdeg : A.natDegree = 0 := by
        rw [← Polynomial.natDegree_map_eq_of_injective
          (IsFractionRing.injective L[X] (RatFunc L))]
        exact Polynomial.natDegree_eq_zero_of_isUnit hAK
      rw [Polynomial.eq_C_of_natDegree_eq_zero hAdeg] at hAB ⊢
      exact Polynomial.isUnit_C.mpr (hQ_prim (A.coeff 0) ⟨B, hAB⟩)
    · right
      have hBdeg : B.natDegree = 0 := by
        rw [← Polynomial.natDegree_map_eq_of_injective
          (IsFractionRing.injective L[X] (RatFunc L))]
        exact Polynomial.natDegree_eq_zero_of_isUnit hBK
      rw [Polynomial.eq_C_of_natDegree_eq_zero hBdeg] at hAB ⊢
      exact Polynomial.isUnit_C.mpr (hQ_prim (B.coeff 0) ⟨A, by rw [mul_comm]; exact hAB⟩)
  have hPL_irr : Irreducible ((C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 +
      C c * X 0 * X 1 ^ 2 + C d : MvPolynomial (Fin 2) F).map ι) := by
    have hsymm_irr : Irreducible (e.symm ((C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 +
        C c * X 0 * X 1 ^ 2 + C d : MvPolynomial (Fin 2) F).map ι)) := by
      rw [hQ_map]; exact hQ_irr
    exact (MulEquiv.irreducible_iff e.symm.toMulEquiv).mp hsymm_irr
  exact ⟨hPL_irr⟩

private lemma planarFour_three_poly_props (a b cc d : F) (hb : b ≠ 0) (hcc : cc ≠ 0) (hd : d ≠ 0) :
    let P : MvPolynomial (Fin 2) F :=
      C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C cc * X 0 * X 1 ^ 2 + C d
    P.IsAbsolutelyIrreducible ∧ P.coeff 0 = d ∧ P ≠ 0 ∧ P.totalDegree = 3 := by
  intro P
  have hP_abs : P.IsAbsolutelyIrreducible :=
    isAbsolutelyIrreducible_exceptionalTriangle F a b cc d hb hcc hd
  have hP_coeff0 : P.coeff 0 = d := by
    dsimp only [P]
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.add_apply]
    have hne1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    have hne2 : (2 • Finsupp.single (0 : Fin 2) 1) + Finsupp.single 1 1 ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    have hne3 : Finsupp.single (0 : Fin 2) 1 + (2 • Finsupp.single 1 1) ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    have c1 : (C a * X (0 : Fin 2) * X 1).coeff 0 = 0 := by
      rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      simp only [hne1, ↓reduceIte, mul_zero]
    have c2 : (C b * X (0 : Fin 2) ^ 2 * X 1).coeff 0 = 0 := by
      rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, one_pow, one_mul,
        MvPolynomial.coeff_monomial]
      simp only [hne2, ↓reduceIte, mul_zero]
    have c3 : (C cc * X (0 : Fin 2) * X 1 ^ 2).coeff 0 = 0 := by
      rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, one_pow, one_mul,
        MvPolynomial.coeff_monomial]
      simp only [hne3, ↓reduceIte, mul_zero]
    have c4 : (C d : MvPolynomial (Fin 2) F).coeff 0 = d := by
      rw [MvPolynomial.coeff_C]
      simp only [↓reduceIte]
    rw [c1, c2, c3, c4]
    ring
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have hc0 : P.coeff 0 = 0 := by rw [h0]; rfl
    exact hd (hP_coeff0.symm.trans hc0)
  have hP_deg : P.totalDegree = 3 := by
    have hle : P.totalDegree ≤ 3 := by
      dsimp only [P]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by
            have h1 : (C a * X (0 : Fin 2)).totalDegree ≤ 1 :=
              (MvPolynomial.totalDegree_mul _ _).trans (by simp)
            have h2 : (X (1 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by simp
            omega)
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by
            have h1 : (C b * X (0 : Fin 2) ^ 2).totalDegree ≤ 2 :=
              (MvPolynomial.totalDegree_mul _ _).trans
                (by simp [MvPolynomial.totalDegree_X_pow])
            have h2 : (X (1 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by simp
            omega)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          have h1 : (C cc * X (0 : Fin 2)).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_mul _ _).trans (by simp)
          have h2 : (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) F).totalDegree ≤ 2 := by
            simp [MvPolynomial.totalDegree_X_pow]
          omega)
    let s : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
    have hcoeff_b : P.coeff s = b := by
      dsimp only [P, s]
      rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.add_apply]
      have hne1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠
          Finsupp.single 0 2 + Finsupp.single 1 1 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      have heq2 : (2 • Finsupp.single (0 : Fin 2) 1) + Finsupp.single 1 1 =
          Finsupp.single 0 2 + Finsupp.single 1 1 := by
        ext i; fin_cases i <;> simp
      have hne3 : Finsupp.single (0 : Fin 2) 1 + (2 • Finsupp.single 1 1) ≠
          Finsupp.single 0 2 + Finsupp.single 1 1 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      have hne4 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 + Finsupp.single 1 1 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      have t1 : (C a * X (0 : Fin 2) * X 1).coeff
          (Finsupp.single 0 2 + Finsupp.single 1 1) = 0 := by
        rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
        simp only [hne1, ↓reduceIte, mul_zero]
      have t2 : (C b * X (0 : Fin 2) ^ 2 * X 1).coeff
          (Finsupp.single 0 2 + Finsupp.single 1 1) = b := by
        rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, one_pow, one_mul,
          MvPolynomial.coeff_monomial]
        simp only [heq2, ↓reduceIte, mul_one]
      have t3 : (C cc * X (0 : Fin 2) * X 1 ^ 2).coeff
          (Finsupp.single 0 2 + Finsupp.single 1 1) = 0 := by
        rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, one_pow, one_mul,
          MvPolynomial.coeff_monomial]
        simp only [hne3, ↓reduceIte, mul_zero]
      have t4 : (C d : MvPolynomial (Fin 2) F).coeff
          (Finsupp.single 0 2 + Finsupp.single 1 1) = 0 := by
        rw [MvPolynomial.coeff_C]
        simp only [hne4, ↓reduceIte]
      rw [t1, t2, t3, t4]
      ring
    have hs_mem : s ∈ P.support := by
      rw [mem_support_iff, hcoeff_b]
      exact hb
    have hge : 3 ≤ P.totalDegree := by
      have hs_sum : s.sum (fun _ e ↦ e) = 3 := by
        dsimp only [s]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      calc
        3 = s.sum (fun _ e ↦ e) := hs_sum.symm
        _ ≤ P.totalDegree := Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e) hs_mem
    exact le_antisymm hle hge
  exact ⟨hP_abs, hP_coeff0, hP_ne0, hP_deg⟩

private lemma planarFour_three_curve_setup (a b cc d : F) (hb : b ≠ 0) (hcc : cc ≠ 0)
    {K : Type*} [Field K] [Algebra F K] (x y : K)
    (hker : RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K) =
      Ideal.span {C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C cc * X 0 * X 1 ^ 2 + C d})
    (hgen : F⟮x, y⟯ = ⊤) (hx_tr : Transcendental F x) (hy_tr : Transcendental F y)
    (hK : TauCeti.IsFunctionField F K) :
    (algebraMap F K a * x * y + algebraMap F K b * x ^ 2 * y +
      algebraMap F K cc * x * y ^ 2 + algebraMap F K d = 0) ∧
    x ≠ 0 ∧ y ≠ 0 ∧
    Module.finrank F⟮x⟯ K ≤ 2 ∧
    Module.finrank F⟮y⟯ K ≤ 2 := by
  classical
  let P : MvPolynomial (Fin 2) F :=
    C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C cc * X 0 * X 1 ^ 2 + C d
  have hPxy : aeval ![x, y] P = 0 := by
    have : P ∈ RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K) := by
      rw [hker]; exact Ideal.subset_span rfl
    exact this
  have hrel : algebraMap F K a * x * y + algebraMap F K b * x ^ 2 * y +
      algebraMap F K cc * x * y ^ 2 + algebraMap F K d = 0 := by
    simpa [P] using hPxy
  have hx_ne : x ≠ 0 := hx_tr.ne_zero
  have hy_ne : y ≠ 0 := hy_tr.ne_zero
  have hrank_x : Module.finrank F⟮x⟯ K ≤ 2 := by
    let S : Submodule F⟮x⟯ K := Submodule.span F⟮x⟯ ({(1 : K), y} : Set K)
    have h1S : (1 : K) ∈ S := Submodule.subset_span (by simp)
    have hyS : y ∈ S := Submodule.subset_span (by simp)
    have hy2S : y ^ 2 ∈ S := by
      have hcx_ne : algebraMap F K cc * x ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hcc) hx_ne
      let c1 : F⟮x⟯ :=
        -(algebraMap F F⟮x⟯ b * (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯) +
            algebraMap F F⟮x⟯ a) / algebraMap F F⟮x⟯ cc
      let c0 : F⟮x⟯ :=
        -algebraMap F F⟮x⟯ d /
          (algebraMap F F⟮x⟯ cc * (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯))
      have hy2_eq : y ^ 2 = c1 • y + c0 • (1 : K) := by
        apply mul_left_cancel₀ hcx_ne
        have hc1_val : algebraMap (↥F⟮x⟯) K c1 =
            -(algebraMap F K b * x + algebraMap F K a) / algebraMap F K cc := by
          simp [c1]
        have hc0_val : algebraMap (↥F⟮x⟯) K c0 =
            -algebraMap F K d / (algebraMap F K cc * x) := by
          simp [c0]
        rw [mul_add, Algebra.smul_def, Algebra.smul_def, hc1_val, hc0_val, mul_one]
        have hccK : algebraMap F K cc ≠ 0 := (map_ne_zero _).mpr hcc
        field_simp [hccK, hx_ne]
        linear_combination hrel
      rw [hy2_eq]
      exact S.add_mem (S.smul_mem c1 hyS) (S.smul_mem c0 h1S)
    have hmul_y : ∀ z ∈ S, y * z ∈ S := by
      intro z hz
      refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S.add_mem hu hv)
        (fun r u _ hu ↦ by
          have hsm : y * (r • u) = r • (y * u) := mul_smul_comm r y u
          rw [hsm]
          exact S.smul_mem r hu) hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · simpa using hyS
      · simpa [sq] using hy2S
    have hmul_S : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
      intro u hu v hv
      refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact S.add_mem ha hb)
        (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact S.smul_mem r ha) hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · simpa using hv
      · exact hmul_y v hv
    let SAlg : Subalgebra F⟮x⟯ K := S.toSubalgebra h1S (fun {a b} ha hb ↦ hmul_S a ha b hb)
    have hK_eq_top : F⟮x⟯⟮y⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz_xy : z ∈ F⟮x, y⟯ := by rw [hgen]; exact IntermediateField.mem_top
      have hle_xy : F⟮x, y⟯ ≤ (F⟮x⟯⟮y⟯).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w (hw1 | hw2)
        · rw [hw1]
          exact IntermediateField.algebraMap_mem _
            (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯)
        · rw [hw2]
          exact IntermediateField.mem_adjoin_simple_self _ y
      exact hle_xy hz_xy
    have hS_top : S = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hwK : w ∈ F⟮x⟯⟮y⟯ := by rw [hK_eq_top]; exact IntermediateField.mem_top
      have hy_alg : IsAlgebraic F⟮x⟯ y := by
        have : FiniteDimensional F⟮x⟯ K := hK.finiteDimensional_adjoin hx_tr
        exact Algebra.IsAlgebraic.isAlgebraic y
      have hle_alg : F⟮x⟯⟮y⟯.toSubalgebra ≤ SAlg := by
        rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hy_alg]
        refine Algebra.adjoin_le fun u hu ↦ ?_
        simp only [Set.mem_singleton_iff] at hu
        subst hu
        exact hyS
      exact hle_alg hwK
    calc
      Module.finrank F⟮x⟯ K = Module.finrank F⟮x⟯ S := by rw [hS_top]; simp
      _ ≤ ({(1 : K), y} : Finset K).card := by
          simpa using finrank_span_le_card (R := F⟮x⟯) ({(1 : K), y} : Set K)
      _ ≤ 2 := Finset.card_insert_le _ _
  have hrank_y : Module.finrank F⟮y⟯ K ≤ 2 := by
    let S : Submodule F⟮y⟯ K := Submodule.span F⟮y⟯ ({(1 : K), x} : Set K)
    have h1S : (1 : K) ∈ S := Submodule.subset_span (by simp)
    have hxS : x ∈ S := Submodule.subset_span (by simp)
    have hx2S : x ^ 2 ∈ S := by
      have hby_ne : algebraMap F K b * y ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hb) hy_ne
      let c1 : F⟮y⟯ :=
        -(algebraMap F F⟮y⟯ cc * (⟨y, IntermediateField.mem_adjoin_simple_self F y⟩ : F⟮y⟯) +
            algebraMap F F⟮y⟯ a) / algebraMap F F⟮y⟯ b
      let c0 : F⟮y⟯ :=
        -algebraMap F F⟮y⟯ d /
          (algebraMap F F⟮y⟯ b * (⟨y, IntermediateField.mem_adjoin_simple_self F y⟩ : F⟮y⟯))
      have hx2_eq : x ^ 2 = c1 • x + c0 • (1 : K) := by
        apply mul_left_cancel₀ hby_ne
        have hc1_val : algebraMap (↥F⟮y⟯) K c1 =
            -(algebraMap F K cc * y + algebraMap F K a) / algebraMap F K b := by
          simp [c1]
        have hc0_val : algebraMap (↥F⟮y⟯) K c0 =
            -algebraMap F K d / (algebraMap F K b * y) := by
          simp [c0]
        rw [mul_add, Algebra.smul_def, Algebra.smul_def, hc1_val, hc0_val, mul_one]
        have hbK : algebraMap F K b ≠ 0 := (map_ne_zero _).mpr hb
        field_simp [hbK, hy_ne]
        linear_combination hrel
      rw [hx2_eq]
      exact S.add_mem (S.smul_mem c1 hxS) (S.smul_mem c0 h1S)
    have hmul_x : ∀ z ∈ S, x * z ∈ S := by
      intro z hz
      refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S.add_mem hu hv)
        (fun r u _ hu ↦ by
          have hsm : x * (r • u) = r • (x * u) := mul_smul_comm r x u
          rw [hsm]
          exact S.smul_mem r hu) hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · simpa using hxS
      · simpa [sq] using hx2S
    have hmul_S : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
      intro u hu v hv
      refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact S.add_mem ha hb)
        (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact S.smul_mem r ha) hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · simpa using hv
      · exact hmul_x v hv
    let SAlg : Subalgebra F⟮y⟯ K := S.toSubalgebra h1S (fun {a b} ha hb ↦ hmul_S a ha b hb)
    have hK_eq_top : F⟮y⟯⟮x⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz_xy : z ∈ F⟮x, y⟯ := by rw [hgen]; exact IntermediateField.mem_top
      have hle_xy : F⟮x, y⟯ ≤ (F⟮y⟯⟮x⟯).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w (hw1 | hw2)
        · rw [hw1]
          exact IntermediateField.mem_adjoin_simple_self _ x
        · rw [hw2]
          exact IntermediateField.algebraMap_mem _
            (⟨y, IntermediateField.mem_adjoin_simple_self F y⟩ : F⟮y⟯)
      exact hle_xy hz_xy
    have hS_top : S = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hwK : w ∈ F⟮y⟯⟮x⟯ := by rw [hK_eq_top]; exact IntermediateField.mem_top
      have hx_alg : IsAlgebraic F⟮y⟯ x := by
        have : FiniteDimensional F⟮y⟯ K := hK.finiteDimensional_adjoin hy_tr
        exact Algebra.IsAlgebraic.isAlgebraic x
      have hle_alg : F⟮y⟯⟮x⟯.toSubalgebra ≤ SAlg := by
        rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hx_alg]
        refine Algebra.adjoin_le fun u hu ↦ ?_
        simp only [Set.mem_singleton_iff] at hu
        subst hu
        exact hxS
      exact hle_alg hwK
    calc
      Module.finrank F⟮y⟯ K = Module.finrank F⟮y⟯ S := by rw [hS_top]; simp
      _ ≤ ({(1 : K), x} : Finset K).card := by
          simpa using finrank_span_le_card (R := F⟮y⟯) ({(1 : K), x} : Set K)
      _ ≤ 2 := Finset.card_insert_le _ _
  exact ⟨hrel, hx_ne, hy_ne, hrank_x, hrank_y⟩

private lemma deg1_of_two_places_over_ratfunc {K : Type*} [Field K] [Algebra F K]
    (x : K) (hx_tr : Transcendental F x) (hrank_x : Module.finrank F⟮x⟯ K ≤ 2)
    [FiniteDimensional F⟮x⟯ K]
    (Q₀ : TauCeti.Place F F⟮x⟯) (hQ₀ : Q₀.degree = 1)
    (P₁ P₂ : TauCeti.Place F K) (hne : P₁ ≠ P₂)
    (h1 : P₁.restrict F F⟮x⟯ = Q₀) (h2 : P₂.restrict F F⟮x⟯ = Q₀) :
    P₁.degree = 1 ∧ P₂.degree = 1 := by
  classical
  let hfin : ({Q : TauCeti.Place F K | Q.restrict F F⟮x⟯ = Q₀} :
      Set (TauCeti.Place F K)).Finite :=
    TauCeti.Place.finite_setOf_restrict_eq F F⟮x⟯ Q₀
  let fib := hfin.toFinset
  have hfib_mem : ∀ Q : TauCeti.Place F K, Q ∈ fib ↔ Q.restrict F F⟮x⟯ = Q₀ := fun Q ↦
    Set.Finite.mem_toFinset _
  have hsum := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    F F⟮x⟯ hx_tr.isFunctionField_adjoin Q₀ hfib_mem
  have hsub : ({P₁, P₂} : Finset (TauCeti.Place F K)) ⊆ fib := by
    intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with hQ1 | hQ2
    · rw [hQ1]; exact (hfib_mem P₁).mpr h1
    · rw [hQ2]; exact (hfib_mem P₂).mpr h2
  have hle_sum :
      TauCeti.Place.ramificationIdx F⟮x⟯ P₁ * TauCeti.Place.relativeDegree F F⟮x⟯ P₁ +
      TauCeti.Place.ramificationIdx F⟮x⟯ P₂ * TauCeti.Place.relativeDegree F F⟮x⟯ P₂ ≤ 2 := by
    calc
      _ = ∑ Q ∈ ({P₁, P₂} : Finset (TauCeti.Place F K)),
            TauCeti.Place.ramificationIdx F⟮x⟯ Q *
              TauCeti.Place.relativeDegree F F⟮x⟯ Q := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ Q ∈ fib,
            TauCeti.Place.ramificationIdx F⟮x⟯ Q *
              TauCeti.Place.relativeDegree F F⟮x⟯ Q :=
          Finset.sum_le_sum_of_subset hsub
      _ = Module.finrank F⟮x⟯ K := hsum
      _ ≤ 2 := hrank_x
  have he₁ : 1 ≤ TauCeti.Place.ramificationIdx F⟮x⟯ P₁ :=
    TauCeti.Place.ramificationIdx_pos F⟮x⟯ P₁
  have he₂ : 1 ≤ TauCeti.Place.ramificationIdx F⟮x⟯ P₂ :=
    TauCeti.Place.ramificationIdx_pos F⟮x⟯ P₂
  have hf₁ := TauCeti.Place.one_le_relativeDegree F F⟮x⟯ P₁
  have hf₂ := TauCeti.Place.one_le_relativeDegree F F⟮x⟯ P₂
  have hef₁ : 1 ≤ TauCeti.Place.ramificationIdx F⟮x⟯ P₁ *
      TauCeti.Place.relativeDegree F F⟮x⟯ P₁ := Nat.mul_pos he₁ hf₁
  have hef₂ : 1 ≤ TauCeti.Place.ramificationIdx F⟮x⟯ P₂ *
      TauCeti.Place.relativeDegree F F⟮x⟯ P₂ := Nat.mul_pos he₂ hf₂
  have heq₁ : TauCeti.Place.ramificationIdx F⟮x⟯ P₁ *
      TauCeti.Place.relativeDegree F F⟮x⟯ P₁ = 1 := by omega
  have heq₂ : TauCeti.Place.ramificationIdx F⟮x⟯ P₂ *
      TauCeti.Place.relativeDegree F F⟮x⟯ P₂ = 1 := by omega
  have hrel₁ : TauCeti.Place.relativeDegree F F⟮x⟯ P₁ = 1 := by
    by_contra h
    have : 2 ≤ TauCeti.Place.relativeDegree F F⟮x⟯ P₁ := by omega
    nlinarith
  have hrel₂ : TauCeti.Place.relativeDegree F F⟮x⟯ P₂ = 1 := by
    by_contra h
    have : 2 ≤ TauCeti.Place.relativeDegree F F⟮x⟯ P₂ := by omega
    nlinarith
  have hdeg₁ : P₁.degree = 1 * TauCeti.Place.relativeDegree F F⟮x⟯ P₁ := by
    rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F F⟮x⟯ P₁, h1, hQ₀]
  have hdeg₂ : P₂.degree = 1 * TauCeti.Place.relativeDegree F F⟮x⟯ P₂ := by
    rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F F⟮x⟯ P₂, h2, hQ₀]
  exact ⟨by rw [hdeg₁, hrel₁, mul_one], by rw [hdeg₂, hrel₂, mul_one]⟩

private lemma restrict_eq_of_pole_over_ratfunc {K : Type*} [Field K] [Algebra F K]
    (x : K) (hx_tr : Transcendental F x) [Algebra.IsIntegral F⟮x⟯ K]
    (Q₁ Q₂ : TauCeti.Place F K)
    (hQ₁ : 1 < Q₁.valuation x) (hQ₂ : 1 < Q₂.valuation x) :
    Q₁.restrict F F⟮x⟯ = Q₂.restrict F F⟮x⟯ ∧ (Q₁.restrict F F⟮x⟯).degree = 1 := by
  let eRat : RatFunc F ≃ₐ[F] F⟮x⟯ := RatFunc.algEquivOfTranscendental x hx_tr
  let φ : TauCeti.Place F F⟮x⟯ ≃ TauCeti.Place F (RatFunc F) :=
    TauCeti.Place.equivOfRingEquiv (RingEquiv.refl F) eRat.symm.toRingEquiv
      (fun c ↦ by simp)
  have heRat_X : (eRat RatFunc.X : K) = x := by
    have h1 : eRat RatFunc.X = IntermediateField.AdjoinSimple.gen F x := by
      apply eRat.symm.injective
      rw [eRat.symm_apply_apply, RatFunc.algEquivOfTranscendental_symm_gen]
    exact congrArg Subtype.val h1
  have h_to_inf : ∀ Q : TauCeti.Place F K, 1 < Q.valuation x →
      φ (Q.restrict F F⟮x⟯) = TauCeti.Place.infty F := by
    intro Q hQ
    have hvalX : 1 < (φ (Q.restrict F F⟮x⟯)).valuation RatFunc.X := by
      have hval_eq := TauCeti.Place.valuation_equivOfRingEquiv
        (RingEquiv.refl F) eRat.symm.toRingEquiv (fun c ↦ by simp)
        (Q.restrict F F⟮x⟯) RatFunc.X
      dsimp only [φ]
      rw [hval_eq]
      have hrest_pow :
          Q.valuation (eRat RatFunc.X : K) =
            (Q.restrict F F⟮x⟯).valuation (eRat RatFunc.X) ^
              TauCeti.Place.ramificationIdx F⟮x⟯ Q :=
        TauCeti.Place.valuation_algebraMap_restrict F F⟮x⟯ Q (eRat RatFunc.X)
      have hgt1 : 1 < (Q.restrict F F⟮x⟯).valuation (eRat RatFunc.X) ^
          TauCeti.Place.ramificationIdx F⟮x⟯ Q := by
        rw [← hrest_pow, heRat_X]; exact hQ
      exact (one_lt_pow_iff_of_nonneg zero_le
        (TauCeti.Place.ramificationIdx_pos F⟮x⟯ Q).ne').mp hgt1
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible
        (φ (Q.restrict F F⟮x⟯)) with hinf | ⟨q, hq, hadic⟩
    · exact hinf
    · exfalso
      have hle : (φ (Q.restrict F F⟮x⟯)).valuation RatFunc.X ≤ 1 := by
        rw [hadic]
        exact (TauCeti.Place.adicOfIrreducible hq).mem_integers_iff.mp
          (TauCeti.Place.X_mem_integers_adicOfIrreducible hq)
      exact not_lt_of_ge hle hvalX
  have h1_inf := h_to_inf Q₁ hQ₁
  have h2_inf := h_to_inf Q₂ hQ₂
  refine ⟨φ.injective (h1_inf.trans h2_inf.symm), ?_⟩
  have hdeg : (φ (Q₁.restrict F F⟮x⟯)).degree = (Q₁.restrict F F⟮x⟯).degree := by
    dsimp only [φ]
    exact TauCeti.Place.degree_equivOfRingEquiv (RingEquiv.refl F) eRat.symm.toRingEquiv
      (fun c ↦ by simp) (Q₁.restrict F F⟮x⟯)
  rw [← hdeg, h1_inf, TauCeti.Place.degree_infty]

private lemma restrict_eq_of_center_over_ratfunc {K : Type*} [Field K] [Algebra F K]
    (z : K) (hz : Transcendental F z) [Algebra.IsIntegral F⟮z⟯ K] (c : F)
    (Q₁ Q₂ : TauCeti.Place F K)
    (hQ₁ : Q₁.valuation (z - algebraMap F K c) < 1)
    (hQ₂ : Q₂.valuation (z - algebraMap F K c) < 1) :
    Q₁.restrict F F⟮z⟯ = Q₂.restrict F F⟮z⟯ ∧ (Q₁.restrict F F⟮z⟯).degree = 1 := by
  let eRat : RatFunc F ≃ₐ[F] F⟮z⟯ := RatFunc.algEquivOfTranscendental z hz
  let φ : TauCeti.Place F F⟮z⟯ ≃ TauCeti.Place F (RatFunc F) :=
    TauCeti.Place.equivOfRingEquiv (RingEquiv.refl F) eRat.symm.toRingEquiv
      (fun r ↦ by simp [AlgEquiv.commutes])
  have heRat_sub : (eRat (RatFunc.X - RatFunc.C c) : K) = z - algebraMap F K c := by
    have h1 : eRat (RatFunc.X - RatFunc.C c) =
        IntermediateField.AdjoinSimple.gen F z - algebraMap F F⟮z⟯ c := by
      apply eRat.symm.injective
      rw [eRat.symm_apply_apply, map_sub, RatFunc.algEquivOfTranscendental_symm_gen,
        AlgEquiv.commutes]
      rfl
    exact congrArg Subtype.val h1
  have hsub_ne : (RatFunc.X - RatFunc.C c : RatFunc F) ≠ 0 := by
    have hp : (Polynomial.X - Polynomial.C c : F[X]) ≠ 0 :=
      (Polynomial.irreducible_X_sub_C c).ne_zero
    intro h0
    apply hp
    apply IsFractionRing.injective F[X] (RatFunc F)
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h0
  have h_to_adic : ∀ Q : TauCeti.Place F K,
      Q.valuation (z - algebraMap F K c) < 1 →
      φ (Q.restrict F F⟮z⟯) =
        TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C c) := by
    intro Q hQ
    have hval : (φ (Q.restrict F F⟮z⟯)).valuation (RatFunc.X - RatFunc.C c) < 1 := by
      have hval_eq := TauCeti.Place.valuation_equivOfRingEquiv
        (RingEquiv.refl F) eRat.symm.toRingEquiv (fun r ↦ by simp [AlgEquiv.commutes])
        (Q.restrict F F⟮z⟯) (RatFunc.X - RatFunc.C c)
      dsimp only [φ]
      rw [hval_eq]
      have hrest_pow :
          Q.valuation (eRat (RatFunc.X - RatFunc.C c) : K) =
            (Q.restrict F F⟮z⟯).valuation (eRat (RatFunc.X - RatFunc.C c)) ^
              TauCeti.Place.ramificationIdx F⟮z⟯ Q :=
        TauCeti.Place.valuation_algebraMap_restrict
          F F⟮z⟯ Q (eRat (RatFunc.X - RatFunc.C c))
      have hlt1 : (Q.restrict F F⟮z⟯).valuation (eRat (RatFunc.X - RatFunc.C c)) ^
          TauCeti.Place.ramificationIdx F⟮z⟯ Q < 1 := by
        rw [← hrest_pow, heRat_sub]; exact hQ
      exact (pow_lt_one_iff_of_nonneg zero_le
        (TauCeti.Place.ramificationIdx_pos F⟮z⟯ Q).ne').mp hlt1
    exact TauCeti.Place.ord_X_sub_C_pos_iff.mp
      ((TauCeti.Place.valuation_lt_one_iff_ord_pos (φ (Q.restrict F F⟮z⟯)) hsub_ne).mp hval)
  have h1_ad := h_to_adic Q₁ hQ₁
  have h2_ad := h_to_adic Q₂ hQ₂
  refine ⟨φ.injective (h1_ad.trans h2_ad.symm), ?_⟩
  have hdeg : (φ (Q₁.restrict F F⟮z⟯)).degree = (Q₁.restrict F F⟮z⟯).degree := by
    dsimp only [φ]
    exact TauCeti.Place.degree_equivOfRingEquiv (RingEquiv.refl F) eRat.symm.toRingEquiv
      (fun r ↦ by simp [AlgEquiv.commutes]) (Q₁.restrict F F⟮z⟯)
  rw [← hdeg, h1_ad, TauCeti.Place.degree_adicOfIrreducible_X_sub_C]

private lemma homEval_def (P : MvPolynomial (Fin 2) F) (z : Fin 3 → F) :
    homEval P z = homEvalDeg P.totalDegree P z := rfl

private lemma exists_two_inf_places_exceptional [Finite F]
    (a b cc d : F) (hb : b ≠ 0) (hcc : cc ≠ 0) (hd : d ≠ 0)
    {K : Type*} [Field K] [Algebra F K] (x y : K)
    (hK : TauCeti.IsFunctionField F K)
    (hx_tr : Transcendental F x) (hy_tr : Transcendental F y)
    (hrank_x : Module.finrank F⟮x⟯ K ≤ 2)
    (hker : RingHom.ker (aeval ![x, y]) =
      Ideal.span ({C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C cc * X 0 * X 1 ^ 2 + C d} :
        Set (MvPolynomial (Fin 2) F))) :
    ∃ P_inf1 P_inf2 : TauCeti.Place F K,
      P_inf1 ≠ P_inf2 ∧
      IsPlaceCenterAt x y P_inf1 ![1, 0, 0] ∧
      IsPlaceCenterAt x y P_inf2 ![-cc * b⁻¹, 1, 0] ∧
      P_inf1.degree = 1 ∧
      P_inf2.degree = 1 := by
  classical
  let _instF : Fintype F := Fintype.ofFinite F
  have hq : 3 ≤ Fintype.card F ∨ 2 ≤ Fintype.card F :=
    Or.inr (Fintype.one_lt_card : 1 < Fintype.card F)
  have : FiniteDimensional F⟮x⟯ K := hK.finiteDimensional_adjoin hx_tr
  let P : MvPolynomial (Fin 2) F :=
    C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C cc * X 0 * X 1 ^ 2 + C d
  obtain ⟨_, _, hP_ne0, hP_deg⟩ :=
    planarFour_three_poly_props F a b cc d hb hcc hd
  have hP_ne_zero : P ≠ 0 := hP_ne0
  have hP_coeff : ∀ m : Fin 2 →₀ ℕ, P.coeff m =
      (if Finsupp.single 0 1 + Finsupp.single 1 1 = m then a else 0) +
      (if Finsupp.single 0 2 + Finsupp.single 1 1 = m then b else 0) +
      (if Finsupp.single 0 1 + Finsupp.single 1 2 = m then cc else 0) +
      (if (0 : Fin 2 →₀ ℕ) = m then d else 0) := by
    intro m
    dsimp only [P]
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.add_apply]
    have heq2 : (2 • Finsupp.single (0 : Fin 2) 1) + Finsupp.single 1 1 =
        Finsupp.single 0 2 + Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp
    have heq3 : Finsupp.single (0 : Fin 2) 1 + (2 • Finsupp.single 1 1) =
        Finsupp.single 0 1 + Finsupp.single 1 2 := by
      ext i; fin_cases i <;> simp
    have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) F) =
        monomial (Finsupp.single 0 1) 1 := rfl
    have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) F) =
        monomial (Finsupp.single 1 1) 1 := rfl
    rw [mul_assoc, MvPolynomial.coeff_C_mul, hX0, hX1,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
      mul_assoc, MvPolynomial.coeff_C_mul,
      MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, one_pow, one_mul,
      MvPolynomial.coeff_monomial,
      mul_assoc, MvPolynomial.coeff_C_mul,
      MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, one_pow, one_mul,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_C, heq2, heq3]
    simp only [mul_ite, mul_one, mul_zero]
  have hnorm_inf1 : IsNormalizedProj (![1, 0, 0] : Fin 3 → F) := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  have hhom_inf1 : homEval P ![1, 0, 0] = 0 := by
    rw [homEval_def, homEvalDeg_inf_zero (by omega), hP_deg, hP_coeff]
    simp [Finsupp.ext_iff]
  obtain ⟨P_inf1, hP_inf1⟩ :=
    exists_place_isPlaceCenterAt hK hP_ne_zero hx_tr hy_tr hker hnorm_inf1 hhom_inf1
  have hnorm_inf2 : IsNormalizedProj (![-cc * b⁻¹, 1, 0] : Fin 3 → F) :=
    Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hhom_inf2 : homEval P ![-cc * b⁻¹, 1, 0] = 0 := by
    rw [homEval_def, homEvalDeg_inf_one (by omega), hP_deg]
    let S4 : Finset (Fin 2 →₀ ℕ) :=
      {Finsupp.single 0 1 + Finsupp.single 1 1,
       Finsupp.single 0 2 + Finsupp.single 1 1,
       Finsupp.single 0 1 + Finsupp.single 1 2, 0}
    have hsupp_sub : P.support ⊆ S4 := by
      intro s hs
      by_contra hnot
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h0 : P.coeff s = 0 := by
        rw [hP_coeff]
        simp only [Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2.1, Ne.symm hnot.2.2.2,
          ↓reduceIte, add_zero]
      exact notMem_support_iff.mpr h0 hs
    have hsum_eq : (∑ s ∈ P.support with s 0 + s 1 = 3, P.coeff s * (-cc * b⁻¹) ^ s 0) =
        ∑ s ∈ S4, if s 0 + s 1 = 3 then P.coeff s * (-cc * b⁻¹) ^ s 0 else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_subset hsupp_sub fun s _ hs ↦ ?_
      rw [notMem_support_iff.mp hs, zero_mul, ite_self]
    rw [hsum_eq]
    dsimp only [S4]
    rw [Finset.sum_insert (by simp [Finsupp.ext_iff]),
      Finset.sum_insert (by simp [Finsupp.ext_iff]),
      Finset.sum_pair (by simp [Finsupp.ext_iff])]
    simp only [hP_coeff, Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one,
      not_false_eq_true, Finsupp.single_eq_of_ne, one_ne_zero, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.ext_iff]
    simp only [Fin.forall_fin_two, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    norm_num
    field_simp [hb]
    ring
  obtain ⟨P_inf2, hP_inf2⟩ :=
    exists_place_isPlaceCenterAt hK hP_ne_zero hx_tr hy_tr hker hnorm_inf2 hhom_inf2
  have hinf12_ne : P_inf1 ≠ P_inf2 := by
    intro heq
    have h := hP_inf1.unique (heq ▸ hP_inf2)
    exact one_ne_zero (congrFun h 1).symm
  have hx_pole1 : 1 < P_inf1.valuation x := by
    rcases hP_inf1 with ⟨h2, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, hpx, _⟩
    · simp at h2
    · simp at h1
    · exact hpx
  have hx_pole2 : 1 < P_inf2.valuation x := by
    rcases hP_inf2 with ⟨h2, _⟩ | ⟨_, _, hy_gt, hpx⟩ | ⟨_, h1, _⟩
    · simp at h2
    · simp only [Matrix.cons_val_zero] at hpx
      have hc_ne : (-cc * b⁻¹ : F) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hcc) (inv_ne_zero hb)
      have hc_val1 : P_inf2.valuation (algebraMap F K (-cc * b⁻¹)) = 1 := by
        have hpow : (P_inf2.valuation (algebraMap F K (-cc * b⁻¹))) ^
            (Fintype.card F - 1) = 1 := by
          rw [← map_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ hc_ne,
            map_one, map_one]
        have hn0 : Fintype.card F - 1 ≠ 0 := by omega
        refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
        · exact not_lt_of_ge hpow.le (one_lt_pow₀ hgt hn0)
        · exact not_lt_of_ge hpow.ge (pow_lt_one₀ zero_le hlt hn0)
      have hxy_val1 : P_inf2.valuation (x / y) = 1 := by
        have hdecomp : x / y =
            (x / y - algebraMap F K (-cc * b⁻¹)) + algebraMap F K (-cc * b⁻¹) := by ring
        rw [hdecomp,
          Valuation.map_add_eq_of_lt_right P_inf2.valuation (hpx.trans_eq hc_val1.symm),
          hc_val1]
      have hy0 : y ≠ 0 := by
        intro hy_zero
        rw [hy_zero, map_zero] at hy_gt
        exact lt_irrefl 0 (zero_lt_one.trans hy_gt)
      have hx_eq : x = (x / y) * y := (div_mul_cancel₀ x hy0).symm
      rw [hx_eq, map_mul, hxy_val1, one_mul]
      exact hy_gt
    · simp at h1
  obtain ⟨hrest_eq_inf, hQinf_deg⟩ :=
    restrict_eq_of_pole_over_ratfunc F x hx_tr P_inf1 P_inf2 hx_pole1 hx_pole2
  obtain ⟨hdeg_inf1, hdeg_inf2⟩ :=
    deg1_of_two_places_over_ratfunc F x hx_tr hrank_x _ hQinf_deg P_inf1 P_inf2 hinf12_ne
      rfl hrest_eq_inf.symm
  exact ⟨P_inf1, P_inf2, hinf12_ne, hP_inf1, hP_inf2, hdeg_inf1, hdeg_inf2⟩

private lemma affineHypersurfaceCard_exceptional_lt [Fintype F]
    (a b cc d : F) (hb : b ≠ 0) (hcc : cc ≠ 0) (hd : d ≠ 0)
    {K : Type*} [Field K] [Algebra F K] (x y : K)
    (hK : TauCeti.IsFunctionField F K)
    (hex : IsIntegrallyClosedIn F K)
    (hx_tr : Transcendental F x) (hy_tr : Transcendental F y)
    (hker : RingHom.ker (aeval ![x, y]) =
      Ideal.span ({C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C cc * X 0 * X 1 ^ 2 + C d} :
        Set (MvPolynomial (Fin 2) F)))
    (hgen : IntermediateField.adjoin F ({x, y} : Set K) = ⊤) :
    (affineHypersurfaceCard F
        (C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C cc * X 0 * X 1 ^ 2 + C d :
          MvPolynomial (Fin 2) F) : ℝ) <
      1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F) := by
  · classical
    have hq : 3 ≤ Fintype.card F ∨ 2 ≤ Fintype.card F :=
      Or.inr (Fintype.one_lt_card : 1 < Fintype.card F)
    let P : MvPolynomial (Fin 2) F :=
      C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C cc * X 0 * X 1 ^ 2 + C d
    have hP_eval : ∀ u v : F, eval ![u, v] P =
        a * u * v + b * u ^ 2 * v + cc * u * v ^ 2 + d := fun u v ↦ by
      dsimp only [P]
      rw [eval_add, eval_add, eval_add, eval_mul, eval_mul, eval_mul, eval_mul,
        eval_mul, eval_mul, eval_pow, eval_pow, eval_C, eval_C, eval_C, eval_C,
        eval_X, eval_X]
      simp
    obtain ⟨hP_abs, _, hP_ne0, _⟩ :=
      planarFour_three_poly_props F a b cc d hb hcc hd
    have hP_ne_zero : P ≠ 0 := hP_ne0
    have : (Ideal.span ({P} : Set (MvPolynomial (Fin 2) F))).IsPrime :=
      (Ideal.span_singleton_prime hP_ne0).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_abs.irreducible)
    obtain ⟨_, _, _, hrank_x, hrank_y⟩ :=
      planarFour_three_curve_setup F a b cc d hb hcc x y hker hgen hx_tr hy_tr hK
    have hgenus_le1 : TauCeti.genus F K ≤ 1 := by
      calc
        TauCeti.genus F K ≤
            (Module.finrank F⟮x⟯ K - 1) * (Module.finrank F⟮y⟯ K - 1) :=
          TauCeti.genus_le_finrank_sub_one_mul_finrank_sub_one hK hex hx_tr hy_tr hgen
        _ ≤ (2 - 1) * (2 - 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = 1 := rfl
    let instRat : Fintype ({Q : TauCeti.Place F K | Q.degree = 1} :
        Set (TauCeti.Place F K)) :=
      (TauCeti.finite_setOf_degree_eq_one hK).fintype
    let numRat : ℕ := @Fintype.card _ instRat
    let _inst := instRat;
      · have hHW := TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hK hex
        rw [Nat.card_eq_fintype_card] at hHW
        change |(numRat : ℝ) - (↑(Nat.card F) + 1)| ≤
          2 * ↑(TauCeti.genus F K) * Real.sqrt ↑(Nat.card F) at hHW
        have : FiniteDimensional F⟮x⟯ K := hK.finiteDimensional_adjoin hx_tr
        have : FiniteDimensional F⟮y⟯ K := hK.finiteDimensional_adjoin hy_tr
        have h_deg1_of_two_places := deg1_of_two_places_over_ratfunc F x hx_tr hrank_x
        have h_restrict_eq_of_center := @restrict_eq_of_center_over_ratfunc F _ K _ _
        obtain ⟨P_inf1, P_inf2, hinf12_ne, hP_inf1, hP_inf2, hdeg_inf1, hdeg_inf2⟩ :=
          exists_two_inf_places_exceptional F a b cc d hb hcc hd x y hK hx_tr hy_tr hrank_x hker
        have haff_lt : (affineHypersurfaceCard F P : ℝ) <
            1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F) := by
          let Q_of_pt : (Fin 2 → F) → TauCeti.Place F K := fun pt ↦
            if hpt : eval pt P = 0 then
              Classical.choose (exists_place_isPlaceCenterAt hK hP_ne_zero hx_tr hy_tr hker
                (Or.inl rfl : IsNormalizedProj ![pt 0, pt 1, 1])
                (by rw [homEval_def, homEvalDeg_eq_eval]; convert hpt; ext i; fin_cases i <;> rfl))
            else P_inf1
          have hQ_center : ∀ pt ∈ affineHypersurfaceZeroFinset F P,
              IsPlaceCenterAt x y (Q_of_pt pt) ![pt 0, pt 1, 1] := by
            intro pt hpt
            have hev : eval pt P = 0 := (mem_affineHypersurfaceZeroFinset_iff P pt).mp hpt
            simp only [Q_of_pt, hev, ↓reduceDIte]
            exact Classical.choose_spec (exists_place_isPlaceCenterAt hK hP_ne_zero hx_tr hy_tr hker
              (Or.inl rfl : IsNormalizedProj ![pt 0, pt 1, 1])
              (by rw [homEval_def, homEvalDeg_eq_eval]; convert hev; ext i; fin_cases i <;> rfl))
          have hQ_inj : Set.InjOn Q_of_pt (affineHypersurfaceZeroFinset F P) := by
            intro pt₁ hpt₁ pt₂ hpt₂ heq
            have h1 := hQ_center pt₁ hpt₁
            have h2 := hQ_center pt₂ hpt₂
            have hvec := h1.unique (heq ▸ h2)
            ext i
            fin_cases i
            · exact congrFun hvec 0
            · exact congrFun hvec 1
          have hQ_ne_inf1 : ∀ pt ∈ affineHypersurfaceZeroFinset F P, Q_of_pt pt ≠ P_inf1 := by
            intro pt hpt heq
            have hvec := (hQ_center pt hpt).unique (heq ▸ hP_inf1)
            exact one_ne_zero (congrFun hvec 2)
          have hQ_ne_inf2 : ∀ pt ∈ affineHypersurfaceZeroFinset F P, Q_of_pt pt ≠ P_inf2 := by
            intro pt hpt heq
            have hvec := (hQ_center pt hpt).unique (heq ▸ hP_inf2)
            exact one_ne_zero (congrFun hvec 2)
          let Bad := (affineHypersurfaceZeroFinset F P).filter fun pt ↦ (Q_of_pt pt).degree ≠ 1
          let Good := (affineHypersurfaceZeroFinset F P).filter fun pt ↦ (Q_of_pt pt).degree = 1
          have hsplit_aff : affineHypersurfaceCard F P = Good.card + Bad.card := by
            rw [affineHypersurfaceCard_eq_card_zeroFinset]
            exact (Finset.card_filter_add_card_filter_not (fun pt ↦ (Q_of_pt pt).degree = 1)).symm
          let _instFintype :
              Fintype ({Q : TauCeti.Place F K | Q.degree = 1} : Set (TauCeti.Place F K)) :=
            (TauCeti.finite_setOf_degree_eq_one hK).fintype
          have hGood_le : Good.card + 2 ≤
              Fintype.card ({Q : TauCeti.Place F K | Q.degree = 1} :
                Set (TauCeti.Place F K)) := by
            let GoodPlaces : Finset (TauCeti.Place F K) :=
              insert P_inf1 (insert P_inf2 (Good.image Q_of_pt))
            have hcard_GP : GoodPlaces.card = Good.card + 2 := by
              have hnot1 : P_inf1 ∉ insert P_inf2 (Good.image Q_of_pt) := by
                simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
                refine ⟨hinf12_ne, fun pt hpt heq ↦
                  hQ_ne_inf1 pt (Finset.mem_of_mem_filter pt hpt) heq⟩
              have hnot2 : P_inf2 ∉ Good.image Q_of_pt := by
                simp only [Finset.mem_image, not_exists, not_and]
                exact fun pt hpt heq ↦ hQ_ne_inf2 pt (Finset.mem_of_mem_filter pt hpt) heq
              rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
                Finset.card_image_of_injOn (hQ_inj.mono (Finset.filter_subset _ _))]
            have hsub_rat : ∀ Q ∈ GoodPlaces, Q.degree = 1 := by
              intro Q hQ
              simp only [GoodPlaces, Finset.mem_insert, Finset.mem_image] at hQ
              rcases hQ with rfl | rfl | ⟨pt, hpt_good, rfl⟩
              · exact hdeg_inf1
              · exact hdeg_inf2
              · exact (Finset.mem_filter.mp hpt_good).2
            calc
              Good.card + 2 = GoodPlaces.card := hcard_GP.symm
              _ = (GoodPlaces.attach.image fun Q ↦
                    (⟨Q.1, hsub_rat Q.1 Q.2⟩ :
                      ({Q : TauCeti.Place F K | Q.degree = 1} :
                        Set (TauCeti.Place F K)))).card := by
                  rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Subtype.mk.inj h)),
                    Finset.card_attach]
              _ ≤ numRat := @Finset.card_le_univ _ instRat _
          have hBad_le : Bad.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro pt₁ hpt₁ pt₂ hpt₂
            simp only [Bad, Finset.mem_filter, mem_affineHypersurfaceZeroFinset_iff] at hpt₁ hpt₂
            have hpt_double : ∀ pt : Fin 2 → F,
                a * pt 0 * pt 1 + b * pt 0 ^ 2 * pt 1 + cc * pt 0 * pt 1 ^ 2 + d = 0 →
                (Q_of_pt pt).degree ≠ 1 →
                pt 0 ≠ 0 ∧ pt 1 ≠ 0 ∧
                (2 : F) * cc * pt 1 = -(b * pt 0 + a) ∧
                (2 : F) * b * pt 0 = -(cc * pt 1 + a) := by
              intro pt hev hdeg_ne
              have hx0 : pt 0 ≠ 0 := by
                intro h0; rw [h0] at hev; simp [hd] at hev
              have hy0 : pt 1 ≠ 0 := by
                intro h0; rw [h0] at hev; simp [hd] at hev
              have hpt_vec : ![pt 0, pt 1] = pt := by ext i; fin_cases i <;> rfl
              refine ⟨hx0, hy0, ?_, ?_⟩
              · by_contra hnot_dbl_y
                let y₁ : F := -(b * pt 0 + a) * cc⁻¹ - pt 1
                have hy₁_ne : y₁ ≠ pt 1 := by
                  intro heq
                  apply hnot_dbl_y
                  have h1 : (2 : F) * cc * pt 1 + (b * pt 0 + a) =
                      cc * (pt 1 - y₁) := by
                    dsimp only [y₁]
                    field_simp [hcc]
                    ring
                  rw [heq, sub_self, mul_zero] at h1
                  exact eq_neg_of_add_eq_zero_left h1
                have hev₁ : eval ![pt 0, y₁] P = 0 := by
                  rw [hP_eval]
                  dsimp only [y₁]
                  have hcc_ne : cc ≠ 0 := hcc
                  calc
                    a * pt 0 * (-(b * pt 0 + a) * cc⁻¹ - pt 1) +
                        b * pt 0 ^ 2 * (-(b * pt 0 + a) * cc⁻¹ - pt 1) +
                        cc * pt 0 * (-(b * pt 0 + a) * cc⁻¹ - pt 1) ^ 2 + d
                        = a * pt 0 * pt 1 + b * pt 0 ^ 2 * pt 1 +
                            cc * pt 0 * pt 1 ^ 2 + d := by
                          field_simp [hcc_ne]
                          ring
                    _ = 0 := hev
                let pt' : Fin 2 → F := ![pt 0, y₁]
                have hpt'_mem : pt' ∈ affineHypersurfaceZeroFinset F P :=
                  (mem_affineHypersurfaceZeroFinset_iff P pt').mpr hev₁
                have hpt_mem : pt ∈ affineHypersurfaceZeroFinset F P :=
                  (mem_affineHypersurfaceZeroFinset_iff P pt).mpr
                    (by rw [← hpt_vec, hP_eval]; exact hev)
                have hne_Q : Q_of_pt pt ≠ Q_of_pt pt' := fun h ↦
                  hy₁_ne (congrFun (hQ_inj hpt_mem hpt'_mem h) 1).symm
                have hpx1 : (Q_of_pt pt).valuation (x - algebraMap F K (pt 0)) < 1 := by
                  rcases hQ_center pt hpt_mem with ⟨_, hpx, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
                  · simpa using hpx
                  · simp at h2
                  · simp at h2
                have hpx2 : (Q_of_pt pt').valuation (x - algebraMap F K (pt 0)) < 1 := by
                  rcases hQ_center pt' hpt'_mem with ⟨_, hpx, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
                  · simpa [pt'] using hpx
                  · simp at h2
                  · simp at h2
                obtain ⟨hrest_eq, hQx_deg⟩ :=
                  h_restrict_eq_of_center x hx_tr
                    (pt 0) (Q_of_pt pt) (Q_of_pt pt') hpx1 hpx2
                exact hdeg_ne (h_deg1_of_two_places _ hQx_deg _ _ hne_Q rfl hrest_eq.symm).1
              · by_contra hnot_dbl_x
                let x₁ : F := -(cc * pt 1 + a) * b⁻¹ - pt 0
                have hx₁_ne : x₁ ≠ pt 0 := by
                  intro heq
                  apply hnot_dbl_x
                  have h1 : (2 : F) * b * pt 0 + (cc * pt 1 + a) =
                      b * (pt 0 - x₁) := by
                    dsimp only [x₁]
                    field_simp [hb]
                    ring
                  rw [heq, sub_self, mul_zero] at h1
                  exact eq_neg_of_add_eq_zero_left h1
                have hev₁ : eval ![x₁, pt 1] P = 0 := by
                  rw [hP_eval]
                  dsimp only [x₁]
                  calc
                    a * (-(cc * pt 1 + a) * b⁻¹ - pt 0) * pt 1 +
                        b * (-(cc * pt 1 + a) * b⁻¹ - pt 0) ^ 2 * pt 1 +
                        cc * (-(cc * pt 1 + a) * b⁻¹ - pt 0) * pt 1 ^ 2 + d
                        = a * pt 0 * pt 1 + b * pt 0 ^ 2 * pt 1 +
                            cc * pt 0 * pt 1 ^ 2 + d := by
                          field_simp [hb]
                          ring
                    _ = 0 := hev
                let pt' : Fin 2 → F := ![x₁, pt 1]
                have hpt'_mem : pt' ∈ affineHypersurfaceZeroFinset F P :=
                  (mem_affineHypersurfaceZeroFinset_iff P pt').mpr hev₁
                have hpt_mem : pt ∈ affineHypersurfaceZeroFinset F P :=
                  (mem_affineHypersurfaceZeroFinset_iff P pt).mpr
                    (by rw [← hpt_vec, hP_eval]; exact hev)
                have hne_Q : Q_of_pt pt ≠ Q_of_pt pt' := fun h ↦
                  hx₁_ne (congrFun (hQ_inj hpt_mem hpt'_mem h) 0).symm
                have hpy1 : (Q_of_pt pt).valuation (y - algebraMap F K (pt 1)) < 1 := by
                  rcases hQ_center pt hpt_mem with ⟨_, _, hpy⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
                  · simpa using hpy
                  · simp at h2
                  · simp at h2
                have hpy2 : (Q_of_pt pt').valuation (y - algebraMap F K (pt 1)) < 1 := by
                  rcases hQ_center pt' hpt'_mem with ⟨_, _, hpy⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
                  · simpa [pt'] using hpy
                  · simp at h2
                  · simp at h2
                obtain ⟨hrest_eq, hQy_deg⟩ :=
                  h_restrict_eq_of_center y hy_tr
                    (pt 1) (Q_of_pt pt) (Q_of_pt pt') hpy1 hpy2
                let fib : Finset (TauCeti.Place F K) :=
                  (TauCeti.Place.finite_setOf_restrict_eq F F⟮y⟯
                    ((Q_of_pt pt).restrict F F⟮y⟯)).toFinset
                have hfib_mem : ∀ Q : TauCeti.Place F K,
                    Q ∈ fib ↔ Q.restrict F F⟮y⟯ = (Q_of_pt pt).restrict F F⟮y⟯ := fun Q ↦
                  Set.Finite.mem_toFinset _
                have hsum :=
                  TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
                    F F⟮y⟯ hy_tr.isFunctionField_adjoin
                    ((Q_of_pt pt).restrict F F⟮y⟯) hfib_mem
                have hsub : ({Q_of_pt pt, Q_of_pt pt'} : Finset (TauCeti.Place F K)) ⊆ fib := by
                  intro Q hQ
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
                  rcases hQ with rfl | rfl
                  · exact (hfib_mem _).mpr rfl
                  · exact (hfib_mem _).mpr hrest_eq.symm
                have hle_sum :
                    TauCeti.Place.ramificationIdx F⟮y⟯ (Q_of_pt pt) *
                      TauCeti.Place.relativeDegree F F⟮y⟯ (Q_of_pt pt) +
                    TauCeti.Place.ramificationIdx F⟮y⟯ (Q_of_pt pt') *
                      TauCeti.Place.relativeDegree F F⟮y⟯ (Q_of_pt pt') ≤ 2 := by
                  calc
                    _ = ∑ Q ∈ ({Q_of_pt pt, Q_of_pt pt'} : Finset (TauCeti.Place F K)),
                          TauCeti.Place.ramificationIdx F⟮y⟯ Q *
                            TauCeti.Place.relativeDegree F F⟮y⟯ Q := by
                        rw [Finset.sum_pair hne_Q]
                    _ ≤ ∑ Q ∈ fib,
                          TauCeti.Place.ramificationIdx F⟮y⟯ Q *
                            TauCeti.Place.relativeDegree F F⟮y⟯ Q :=
                        Finset.sum_le_sum_of_subset hsub
                    _ = Module.finrank F⟮y⟯ K := hsum
                    _ ≤ 2 := hrank_y
                have he₁ := TauCeti.Place.ramificationIdx_pos F⟮y⟯ (Q_of_pt pt)
                have he₂ := TauCeti.Place.ramificationIdx_pos F⟮y⟯ (Q_of_pt pt')
                have hf₁ := TauCeti.Place.one_le_relativeDegree F F⟮y⟯ (Q_of_pt pt)
                have hf₂ := TauCeti.Place.one_le_relativeDegree F F⟮y⟯ (Q_of_pt pt')
                have hdeg₁ : (Q_of_pt pt).degree =
                    1 * TauCeti.Place.relativeDegree F F⟮y⟯ (Q_of_pt pt) := by
                  rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree
                    F F⟮y⟯ (Q_of_pt pt), hQy_deg]
                apply hdeg_ne
                nlinarith
            have hpt1_vec : ![pt₁ 0, pt₁ 1] = pt₁ := by ext i; fin_cases i <;> rfl
            have hpt2_vec : ![pt₂ 0, pt₂ 1] = pt₂ := by ext i; fin_cases i <;> rfl
            obtain ⟨hx₁, hy₁, h1y, h1x⟩ :=
              hpt_double pt₁ (by rw [← hP_eval, hpt1_vec]; exact hpt₁.1) hpt₁.2
            obtain ⟨hx₂, hy₂, h2y, h2x⟩ :=
              hpt_double pt₂ (by rw [← hP_eval, hpt2_vec]; exact hpt₂.1) hpt₂.2
            have hbc1 : b * pt₁ 0 = cc * pt₁ 1 :=
              sub_eq_zero.mp (by linear_combination h1x - h1y)
            have hbc2 : b * pt₂ 0 = cc * pt₂ 1 :=
              sub_eq_zero.mp (by linear_combination h2x - h2y)
            by_cases h3 : (3 : F) = 0
            · -- Characteristic 3: `a = 0`, `c y = b x`, and `2 b^2 x^3 + c d = 0`.
              have ha0 : a = 0 := by
                have hsum : (3 : F) * (b * pt₁ 0 + cc * pt₁ 1) + (2 : F) * a = 0 := by
                  linear_combination h1x + h1y
                rw [h3, zero_mul, zero_add] at hsum
                have h2ne : (2 : F) ≠ 0 := by
                  intro h20
                  have h10 : (1 : F) = 0 := by linear_combination h3 - h20
                  exact one_ne_zero h10
                exact (mul_eq_zero.mp hsum).resolve_left h2ne
              have hcube1 : (2 : F) * b ^ 2 * pt₁ 0 ^ 3 + cc * d = 0 := by
                have hev := hpt₁.1
                rw [← hpt1_vec, hP_eval, ha0] at hev
                have hmul : cc * (0 * pt₁ 0 * pt₁ 1 + b * pt₁ 0 ^ 2 * pt₁ 1 +
                    cc * pt₁ 0 * pt₁ 1 ^ 2 + d) = 0 := by rw [hev, mul_zero]
                linear_combination hmul + (2 * b * pt₁ 0 ^ 2 + cc * pt₁ 0 * pt₁ 1) * hbc1
              have hcube2 : (2 : F) * b ^ 2 * pt₂ 0 ^ 3 + cc * d = 0 := by
                have hev := hpt₂.1
                rw [← hpt2_vec, hP_eval, ha0] at hev
                have hmul : cc * (0 * pt₂ 0 * pt₂ 1 + b * pt₂ 0 ^ 2 * pt₂ 1 +
                    cc * pt₂ 0 * pt₂ 1 ^ 2 + d) = 0 := by rw [hev, mul_zero]
                linear_combination hmul + (2 * b * pt₂ 0 ^ 2 + cc * pt₂ 0 * pt₂ 1) * hbc2
              have h2b2 : (2 : F) * b ^ 2 ≠ 0 := by
                refine mul_ne_zero ?_ (pow_ne_zero 2 hb)
                intro h20
                exact one_ne_zero (by linear_combination h3 - h20)
              have hx_cube : pt₁ 0 ^ 3 = pt₂ 0 ^ 3 :=
                mul_left_cancel₀ h2b2 (by linear_combination hcube1 - hcube2)
              have hx_eq : pt₁ 0 = pt₂ 0 := by
                have hsub3 : (pt₁ 0 - pt₂ 0) ^ 3 = 0 := by
                  calc
                    (pt₁ 0 - pt₂ 0) ^ 3 =
                        (pt₁ 0 ^ 3 - pt₂ 0 ^ 3) +
                          (3 : F) * (-pt₁ 0 ^ 2 * pt₂ 0 + pt₁ 0 * pt₂ 0 ^ 2) := by ring
                    _ = 0 := by rw [hx_cube, h3]; ring
                exact sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hsub3)
              have hy_eq : pt₁ 1 = pt₂ 1 :=
                mul_left_cancel₀ hcc (by rw [← hbc1, ← hbc2, hx_eq])
              ext i; fin_cases i <;> simp [hx_eq, hy_eq]
            · -- Characteristic ≠ 3: `b x = c y` and `3 b x = -a`.
              have h3bx1 : (3 : F) * b * pt₁ 0 = -a := by
                have : (2 : F) * b * pt₁ 0 = -(b * pt₁ 0 + a) := by rw [hbc1]; exact h1x
                linear_combination this
              have h3bx2 : (3 : F) * b * pt₂ 0 = -a := by
                have : (2 : F) * b * pt₂ 0 = -(b * pt₂ 0 + a) := by rw [hbc2]; exact h2x
                linear_combination this
              have hx_eq : pt₁ 0 = pt₂ 0 :=
                mul_left_cancel₀ (mul_ne_zero h3 hb) (h3bx1.trans h3bx2.symm)
              have hy_eq : pt₁ 1 = pt₂ 1 :=
                mul_left_cancel₀ hcc (by rw [← hbc1, ← hbc2, hx_eq])
              ext i; fin_cases i <;> simp [hx_eq, hy_eq]
          have hHW_upper : (numRat : ℝ) ≤
              (Fintype.card F : ℝ) + 1 + 2 * Real.sqrt (Fintype.card F) := by
            have hle := (abs_le.mp hHW).2
            rw [Nat.card_eq_fintype_card] at hle
            have hg_real : (TauCeti.genus F K : ℝ) ≤ 1 := by exact_mod_cast hgenus_le1
            have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (Fintype.card F) := Real.sqrt_nonneg _
            nlinarith
          have haff_real : (affineHypersurfaceCard F P : ℝ) ≤ (numRat : ℝ) - 1 := by
            have hnat : affineHypersurfaceCard F P + 1 ≤ numRat := by omega
            have hcast : ((affineHypersurfaceCard F P + 1 : ℕ) : ℝ) ≤ (numRat : ℝ) := by
              exact_mod_cast hnat
            push_cast at hcast
            linarith
          linarith
        exact haff_lt

/-- **Exceptional triangle Hasse--Weil zero bound (`sec. 2`, `P^{(4)}_4`)**: over any finite field
$F$ of cardinality $q \ge 3$, every nonzero linear combination on $P^{(4)}_4$ has strictly fewer
than $1 + q + 2\sqrt{q}$ zeros in $(F^*)^2$. -/
theorem toricZeroCount_planarFour_three_lt [Fintype F] [DecidableEq F] (hq : 3 ≤ Fintype.card F)
    (c₀ : planarFourVertices 3 → F) (hc₀ : c₀ ≠ 0) :
    (toricZeroCount F (planarFourVertices 3) c₀ : ℝ) <
      1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F) := by
  classical
  let a := c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩
  let b := c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩
  let cc := c₀ ⟨![0, 1], by simp [planarFourVertices_def]⟩
  let d := c₀ ⟨![-1, -1], by simp [planarFourVertices_def]⟩
  have heval2 : ∀ (x y : Fˣ), toricPolyEval F c₀ ![x, y] =
      a + b * (x : F) + cc * (y : F) + d * ((x : F)⁻¹ * (y : F)⁻¹) := by
    intro x y
    simp only [toricPolyEval_apply]
    have h01 : (![0, 0] : Fin 2 → ℤ) ∉ ({![1, 0], ![0, 1], ![-1, -1]} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 1) (by decide)
      · intro h; exact absurd (congrFun h 0) (by decide)
    have h12 : (![1, 0] : Fin 2 → ℤ) ∉ ({![0, 1], ![-1, -1]} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 0) (by decide)
    have h23 : (![0, 1] : Fin 2 → ℤ) ≠ ![-1, -1] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have hattach : (∑ p : planarFourVertices 3, c₀ p * toricMonomial F p.1 ![x, y]) =
        ∑ q ∈ planarFourVertices 3,
          if hq : q ∈ planarFourVertices 3 then c₀ ⟨q, hq⟩ * toricMonomial F q ![x, y] else 0 := by
      rw [← Finset.sum_attach (planarFourVertices 3)]
      refine Finset.sum_congr rfl fun q _ ↦ by simp [q.2]
    rw [hattach]
    rw (occs := [1]) [planarFourVertices_def]
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_pair h23]
    simp only [planarFourVertices_def, Finset.mem_insert, Finset.mem_singleton, true_or,
      or_true, ↓reduceDIte]
    have hm0 : toricMonomial F ![0, 0] ![x, y] = 1 := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    have hm1 : toricMonomial F ![1, 0] ![x, y] = (x : F) := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    have hm2 : toricMonomial F ![0, 1] ![x, y] = (y : F) := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    have hm3 : toricMonomial F ![-1, -1] ![x, y] = (x : F)⁻¹ * (y : F)⁻¹ := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    rw [hm0, hm1, hm2, hm3]
    simp only [a, b, cc, d]
    ac_rfl
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (Fintype.card F) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Fintype.card F))
  have hq_sub_lt : ((Fintype.card F - 1 : ℕ) : ℝ) <
      1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F) := by
    have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hlin_bound : ∀ (u v w : F), (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
      (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
        u + v * (xy.1 : F) + w * (xy.2 : F) = 0).card ≤ Fintype.card F - 1 := by
    intro u v w huvw
    by_cases hw : w = 0
    · by_cases hv : v = 0
      · have hu : u ≠ 0 := by rcases huvw with h | h | h <;> tauto
        have hemp : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
            u + v * (xy.1 : F) + w * (xy.2 : F) = 0) = ∅ := by
          ext xy; simp [hv, hw, hu]
        simp [hemp]
      · refine le_trans (Finset.card_le_card_of_injOn (fun xy : Fˣ × Fˣ ↦ xy.2)
          (fun _ _ ↦ Finset.mem_univ _) (fun xy₁ hxy₁ xy₂ hxy₂ hy ↦ ?_)) ?_
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hw,
            zero_mul, add_zero] at hxy₁ hxy₂
          have h1 : v * ((xy₁.1 : F) - (xy₂.1 : F)) = 0 := by linear_combination hxy₁ - hxy₂
          have hx : xy₁.1 = xy₂.1 :=
            Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hv))
          exact Prod.ext hx hy
        · simp [Fintype.card_units]
    · refine le_trans (Finset.card_le_card_of_injOn (fun xy : Fˣ × Fˣ ↦ xy.1)
        (fun _ _ ↦ Finset.mem_univ _) (fun xy₁ hxy₁ xy₂ hxy₂ hx ↦ ?_)) ?_
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy₁ hxy₂
        dsimp only at hx
        rw [hx] at hxy₁
        have h1 : w * ((xy₁.2 : F) - (xy₂.2 : F)) = 0 := by linear_combination hxy₁ - hxy₂
        have hy : xy₁.2 = xy₂.2 :=
          Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hw))
        exact Prod.ext hx hy
      · simp [Fintype.card_units]
  let e2 : (Fin 2 → Fˣ) ≃ Fˣ × Fˣ :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun t ↦ ![t.1, t.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hcount_eq : toricZeroCount F (planarFourVertices 3) c₀ =
      (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
        a + b * (xy.1 : F) + cc * (xy.2 : F) + d * ((xy.1 : F)⁻¹ * (xy.2 : F)⁻¹) = 0).card := by
    simp only [toricZeroCount_def]
    refine Finset.card_bij (fun v _ ↦ e2 v) (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ e2.injective h)
      (fun xy hxy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hv_vec : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
      rw [← hv_vec] at hv
      change toricPolyEval F c₀ ![v 0, v 1] = 0 at hv
      rw [heval2] at hv
      exact hv
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      refine ⟨e2.symm xy, ?_, e2.apply_symm_apply xy⟩
      change toricPolyEval F c₀ ![xy.1, xy.2] = 0
      rw [heval2]
      exact hxy
  have habcd_ne : a ≠ 0 ∨ b ≠ 0 ∨ cc ≠ 0 ∨ d ≠ 0 := by
    by_contra h0
    push Not at h0
    rcases h0 with ⟨ha, hb, hcc, hd⟩
    apply hc₀
    ext p
    have hp := p.2
    simp only [planarFourVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h
    · have hp_eq : p = ⟨![0, 0], by simp [planarFourVertices_def]⟩ := Subtype.ext h
      subst hp_eq; exact ha
    · have hp_eq : p = ⟨![1, 0], by simp [planarFourVertices_def]⟩ := Subtype.ext h
      subst hp_eq; exact hb
    · have hp_eq : p = ⟨![0, 1], by simp [planarFourVertices_def]⟩ := Subtype.ext h
      subst hp_eq; exact hcc
    · have hp_eq : p = ⟨![-1, -1], by simp [planarFourVertices_def]⟩ := Subtype.ext h
      subst hp_eq; exact hd
  by_cases hd : d = 0
  · have habc : a ≠ 0 ∨ b ≠ 0 ∨ cc ≠ 0 := by
      rcases habcd_ne with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd hd h
    have hle : toricZeroCount F (planarFourVertices 3) c₀ ≤ Fintype.card F - 1 := by
      rw [hcount_eq]
      convert hlin_bound a b cc habc using 2
      ext xy; simp [hd]
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) hq_sub_lt
  · by_cases hb : b = 0
    · have hle : toricZeroCount F (planarFourVertices 3) c₀ ≤ Fintype.card F - 1 := by
        rw [hcount_eq]
        refine le_trans (Finset.card_le_card_of_injOn (fun xy : Fˣ × Fˣ ↦ xy.2)
          (fun _ _ ↦ Finset.mem_univ _) (fun xy₁ hxy₁ xy₂ hxy₂ hy ↦ ?_))
          (by simp [Fintype.card_units])
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hb,
          zero_mul, add_zero] at hxy₁ hxy₂
        dsimp only at hy
        rw [hy] at hxy₁
        have h1 : d * (xy₂.2 : F)⁻¹ * (xy₁.1 : F)⁻¹ = d * (xy₂.2 : F)⁻¹ * (xy₂.1 : F)⁻¹ := by
          linear_combination hxy₁ - hxy₂
        have hcoeff_ne : d * (xy₂.2 : F)⁻¹ ≠ 0 := mul_ne_zero hd (inv_ne_zero (Units.ne_zero _))
        have hinv_eq : (xy₁.1 : F)⁻¹ = (xy₂.1 : F)⁻¹ := mul_left_cancel₀ hcoeff_ne h1
        exact Prod.ext (Units.ext (inv_injective hinv_eq)) hy
      exact lt_of_le_of_lt (Nat.cast_le.mpr hle) hq_sub_lt
    · by_cases hcc : cc = 0
      · have hle : toricZeroCount F (planarFourVertices 3) c₀ ≤ Fintype.card F - 1 := by
          rw [hcount_eq]
          refine le_trans (Finset.card_le_card_of_injOn (fun xy : Fˣ × Fˣ ↦ xy.1)
            (fun _ _ ↦ Finset.mem_univ _) (fun xy₁ hxy₁ xy₂ hxy₂ hx ↦ ?_))
            (by simp [Fintype.card_units])
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hcc,
            zero_mul, add_zero] at hxy₁ hxy₂
          dsimp only at hx
          rw [hx] at hxy₁
          have h1 : d * (xy₂.1 : F)⁻¹ * (xy₁.2 : F)⁻¹ = d * (xy₂.1 : F)⁻¹ * (xy₂.2 : F)⁻¹ := by
            linear_combination hxy₁ - hxy₂
          have hcoeff_ne : d * (xy₂.1 : F)⁻¹ ≠ 0 := mul_ne_zero hd (inv_ne_zero (Units.ne_zero _))
          have hinv_eq : (xy₁.2 : F)⁻¹ = (xy₂.2 : F)⁻¹ := mul_left_cancel₀ hcoeff_ne h1
          exact Prod.ext hx (Units.ext (inv_injective hinv_eq))
        exact lt_of_le_of_lt (Nat.cast_le.mpr hle) hq_sub_lt
      · let P : MvPolynomial (Fin 2) F :=
          C a * X 0 * X 1 + C b * X 0 ^ 2 * X 1 + C cc * X 0 * X 1 ^ 2 + C d
        have hP_eval : ∀ u v : F, eval ![u, v] P =
            a * u * v + b * u ^ 2 * v + cc * u * v ^ 2 + d := fun u v ↦ by
          dsimp only [P]
          rw [eval_add, eval_add, eval_add, eval_mul, eval_mul, eval_mul, eval_mul,
            eval_mul, eval_mul, eval_pow, eval_pow, eval_C, eval_C, eval_C, eval_C,
            eval_X, eval_X]
          simp
        have hcount_le_aff : toricZeroCount F (planarFourVertices 3) c₀ ≤
            affineHypersurfaceCard F P := by
          rw [hcount_eq, affineHypersurfaceCard_eq_card_zeroFinset]
          refine Finset.card_le_card_of_injOn (fun xy : Fˣ × Fˣ ↦ ![(xy.1 : F), (xy.2 : F)])
            (fun xy hxy ↦ ?_) (fun xy₁ _ xy₂ _ h ↦ ?_)
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
            rw [mem_affineHypersurfaceZeroFinset_iff, hP_eval]
            have hx0 : (xy.1 : F) ≠ 0 := Units.ne_zero _
            have hy0 : (xy.2 : F) ≠ 0 := Units.ne_zero _
            calc
              a * (xy.1 : F) * (xy.2 : F) + b * (xy.1 : F) ^ 2 * (xy.2 : F) +
                  cc * (xy.1 : F) * (xy.2 : F) ^ 2 + d
                  = ((xy.1 : F) * (xy.2 : F)) *
                      (a + b * (xy.1 : F) + cc * (xy.2 : F) +
                        d * ((xy.1 : F)⁻¹ * (xy.2 : F)⁻¹)) := by
                    field_simp [hx0, hy0]
              _ = 0 := by rw [hxy, mul_zero]
          · have h0 := congrFun h 0
            have h1 := congrFun h 1
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
            exact Prod.ext (Units.ext h0) (Units.ext h1)
        obtain ⟨hP_abs, _, hP_ne0, hP_deg⟩ :=
          planarFour_three_poly_props F a b cc d hb hcc hd
        have : (Ideal.span ({P} : Set (MvPolynomial (Fin 2) F))).IsPrime :=
          (Ideal.span_singleton_prime hP_ne0).mpr
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_abs.irreducible)
        obtain ⟨_, hker, hgen, hx_tr, hy_tr, hK, hex⟩ :=
          curveFunctionField_data hP_abs (by rw [hP_deg]; decide : 2 ≤ P.totalDegree)
        exact lt_of_le_of_lt (Nat.cast_le.mpr hcount_le_aff)
          (affineHypersurfaceCard_exceptional_lt F a b cc d hb hcc hd _ _
            hK hex hx_tr hy_tr hker hgen)


end ExceptionalTriangle

end

end Papers.arxiv_2103_16763
