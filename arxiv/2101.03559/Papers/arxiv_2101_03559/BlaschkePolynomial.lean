/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abate, "Multipoint Julia theorems",
   arXiv:2101.03559, https://arxiv.org/abs/2101.03559, DOI: https://doi.org/10.4171/rlm/950.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Reverse
public import Papers.arxiv_2101_03559.BlaschkeFactorization

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Reciprocal-Conjugate Polynomials, Left Automorphism Composition, and Boundary Fibers

Formalizes the numerator and denominator polynomials of finite Blaschke products, reciprocal
conjugate reflection `p ↦ z^m conj(p(1 / conj z))`, degree preservation under left composition
with unit-disc automorphisms, and the `≤ d` cardinality bound on boundary `1`-fibers of degree-`d`
Blaschke products, proved under standard Lean axioms.

## Main declarations

* `conjReflect`, `blaschkeDen`,
  `blaschkeNumBase`, `blaschkeNum`,
  `isBlaschkeOfDegree_of_conjReflect_div`:
  reciprocal-conjugate polynomial reflection and rational characterization of finite Blaschke
  products and their boundary `1`-fibers.
* `IsDiscAut.comp_isBlaschkeOfDegree`,
  `IsClosedDiscBlaschke.comp_isBlaschkeOfDegree`:
  postcomposing a finite Blaschke product with a unit-disc automorphism preserves its degree.
* `card_boundary_fiber_one_le_of_isBlaschkeOfDegree`,
  `finite_and_ncard_boundary_fiber_one_le_of_isBlaschkeOfDegree`:
  any degree-`d` Blaschke product not identically `1` takes nontangential boundary value `1` at
  most `d` times on `Metric.sphere (0 : ℂ) 1`.

## Source correspondence

Corresponds to Section 2 of Marco Abate, *Multipoint Julia theorems* (`arXiv:2101.03559`):

* `\label{th:I.2.Blaschke}`: `IsDiscAut.comp_isBlaschkeOfDegree`,
  `IsClosedDiscBlaschke.comp_isBlaschkeOfDegree`.
* Boundary `1`-fiber cardinality bound used in `\label{th:1.Bz}` and `\label{th:2.CPgenz}`:
  `card_boundary_fiber_one_le_of_isBlaschkeOfDegree`,
  `finite_and_ncard_boundary_fiber_one_le_of_isBlaschkeOfDegree`.
-/

public section

namespace Papers.arxiv_2101_03559

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Polynomial Root Multiplicity and Reciprocal-Conjugate Reflection -/

section PolynomialInfrastructure

private lemma analyticOrderAt_multiset_prod_sub {M : Multiset ℂ} (w : ℂ) :
    analyticOrderAt (fun z : ℂ ↦ (M.map fun a ↦ z - a).prod) w = (M.count w : ℕ∞) := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.count_zero, Nat.cast_zero]
    exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) w).analyticOrderAt_eq_zero.mpr
      one_ne_zero
  | @cons a s ih =>
    have hfun : (fun z : ℂ ↦ ((a ::ₘ s).map fun c ↦ z - c).prod) =
        (fun z : ℂ ↦ z - a) * (fun z : ℂ ↦ (s.map fun c ↦ z - c).prod) := by
      ext z
      simp [Multiset.map_cons, Multiset.prod_cons]
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ z - a) w := analyticAt_id.sub analyticAt_const
    have hs : AnalyticAt ℂ (fun z : ℂ ↦ (s.map fun c ↦ z - c).prod) w := by
      have hpoly : (fun z : ℂ ↦ (s.map fun c ↦ z - c).prod) =
          fun z : ℂ ↦ ((s.map fun c ↦ Polynomial.X - Polynomial.C c).prod).eval z := by
        ext z
        simp [Polynomial.eval_multiset_prod]
      rw [hpoly]
      exact AnalyticOnNhd.eval_polynomial _ w trivial
    rw [hfun, analyticOrderAt_mul ha hs, ih]
    by_cases hw : w = a
    · subst hw
      rw [analyticOrderAt_id_sub_const_self, Multiset.count_cons_self, Nat.cast_succ, add_comm]
    · rw [analyticOrderAt_id_sub_const_of_ne hw, zero_add, Multiset.count_cons_of_ne hw]

private lemma analyticOrderNatAt_eval_polynomial {p : Polynomial ℂ} (hp : p ≠ 0) (w : ℂ) :
    analyticOrderNatAt (fun z : ℂ ↦ p.eval z) w = p.roots.count w := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hfun : (fun z : ℂ ↦ p.eval z) =
      (fun _ : ℂ ↦ p.leadingCoeff) * (fun z : ℂ ↦ (p.roots.map fun a ↦ z - a).prod) := by
    ext z
    exact hsplit.eval_eq_prod_roots z
  have hlc : AnalyticAt ℂ (fun _ : ℂ ↦ p.leadingCoeff) w := analyticAt_const
  have hprod : AnalyticAt ℂ (fun z : ℂ ↦ (p.roots.map fun a ↦ z - a).prod) w := by
    have hpoly : (fun z : ℂ ↦ (p.roots.map fun a ↦ z - a).prod) =
        fun z : ℂ ↦ ((p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval z := by
      ext z
      simp [Polynomial.eval_multiset_prod]
    rw [hpoly]
    exact AnalyticOnNhd.eval_polynomial _ w trivial
  have hord_lc : analyticOrderAt (fun _ : ℂ ↦ p.leadingCoeff) w = 0 :=
    hlc.analyticOrderAt_eq_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hord : analyticOrderAt (fun z : ℂ ↦ p.eval z) w = (p.roots.count w : ℕ∞) := by
    rw [hfun, analyticOrderAt_mul hlc hprod, hord_lc, zero_add,
      analyticOrderAt_multiset_prod_sub w]
  simp [analyticOrderNatAt, hord]

private lemma finsum_multiset_count_ball {M : Multiset ℂ}
    (hM : ∀ z ∈ M, z ∈ ball (0 : ℂ) 1) :
    (∑ᶠ z ∈ ball (0 : ℂ) 1, M.count z) = M.card := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a ∈ ball (0 : ℂ) 1 := hM a (Multiset.mem_cons_self a s)
    have hs : ∀ z ∈ s, z ∈ ball (0 : ℂ) 1 := fun z hz ↦ hM z (Multiset.mem_cons_of_mem hz)
    have hpt : ∀ z ∈ ball (0 : ℂ) 1, (a ::ₘ s).count z =
        (if z = a then (1 : ℕ) else 0) + s.count z := by
      intro z _
      by_cases hz : z = a <;> simp [hz, add_comm]
    have hsupp1 : (ball (0 : ℂ) 1 ∩
        Function.support (fun z : ℂ ↦ if z = a then (1 : ℕ) else 0)).Finite :=
      (finite_singleton a).subset fun z hz ↦ by
        simp only [mem_inter_iff, Function.mem_support, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not, mem_singleton_iff] at hz ⊢
        exact hz.2
    have hsupp2 : (ball (0 : ℂ) 1 ∩ Function.support (fun z : ℂ ↦ s.count z)).Finite :=
      s.toFinset.finite_toSet.subset fun z hz ↦ by
        simpa [Multiset.mem_toFinset, Multiset.count_ne_zero] using hz.2
    have hsum1 : (∑ᶠ z ∈ ball (0 : ℂ) 1, if z = a then (1 : ℕ) else 0) = 1 := by
      rw [← finsum_mem_inter_support, show ball (0 : ℂ) 1 ∩
          Function.support (fun z : ℂ ↦ if z = a then (1 : ℕ) else 0) = {a} by
        ext z
        simp only [mem_inter_iff, Function.mem_support, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not, mem_singleton_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ha, h⟩⟩, finsum_mem_singleton]
      simp
    rw [finsum_mem_congr rfl hpt, finsum_mem_add_distrib' hsupp1 hsupp2, hsum1, ih hs,
      Multiset.card_cons, add_comm]


/-- Reciprocal-conjugate reflection `z^m * conj (p (1 / conj z))` of a complex polynomial `p` at
formal degree `m`. -/
noncomputable def conjReflect (m : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  (p.map (starRingEnd ℂ)).reflect m

/-- Defining formula for `conjReflect`. -/
theorem conjReflect_def (m : ℕ) (p : Polynomial ℂ) :
    conjReflect m p = (p.map (starRingEnd ℂ)).reflect m := by
  rfl

/-- `conjReflect` distributes over polynomial addition. -/
theorem conjReflect_add (m : ℕ) (p q : Polynomial ℂ) :
    conjReflect m (p + q) = conjReflect m p + conjReflect m q := by
  ext k
  simp [conjReflect]

private lemma conjReflect_neg (m : ℕ) (p : Polynomial ℂ) :
    conjReflect m (-p) = -conjReflect m p := by
  ext k
  simp [conjReflect]

/-- `conjReflect` distributes over polynomial subtraction. -/
theorem conjReflect_sub (m : ℕ) (p q : Polynomial ℂ) :
    conjReflect m (p - q) = conjReflect m p - conjReflect m q := by
  ext k
  simp [conjReflect]

/-- `conjReflect` conjugates scalar polynomial factors. -/
theorem conjReflect_C_mul (m : ℕ) (c : ℂ) (p : Polynomial ℂ) :
    conjReflect m (Polynomial.C c * p) = Polynomial.C (starRingEnd ℂ c) * conjReflect m p := by
  ext k
  simp [conjReflect]

/-- Multiplicativity of `conjReflect` on polynomials of bounded
`Polynomial.degree`. -/
theorem conjReflect_mul {F G : ℕ} {p q : Polynomial ℂ}
    (hp : p.degree ≤ F) (hq : q.degree ≤ G) :
    conjReflect (F + G) (p * q) = conjReflect F p * conjReflect G q := by
  have hp' : (p.map (starRingEnd ℂ)).natDegree ≤ F :=
    Polynomial.natDegree_map_le.trans (Polynomial.natDegree_le_iff_degree_le.mpr hp)
  have hq' : (q.map (starRingEnd ℂ)).natDegree ≤ G :=
    Polynomial.natDegree_map_le.trans (Polynomial.natDegree_le_iff_degree_le.mpr hq)
  simpa [conjReflect, Polynomial.map_mul] using
    Polynomial.reflect_mul (p.map (starRingEnd ℂ)) (q.map (starRingEnd ℂ)) hp' hq'

private lemma conjReflect_conjReflect (m : ℕ) (p : Polynomial ℂ) :
    conjReflect m (conjReflect m p) = p := by
  ext k
  simp [conjReflect]

/-- Explicit degree-`1` reciprocal-conjugate reflection of an affine polynomial `c + d * X`. -/
theorem conjReflect_one_linear (c d : ℂ) :
    conjReflect 1 (Polynomial.C c + Polynomial.C d * Polynomial.X) =
      Polynomial.C (starRingEnd ℂ d) + Polynomial.C (starRingEnd ℂ c) * Polynomial.X := by
  ext k
  simp only [conjReflect, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.coeff_reflect]
  rcases k with _ | _ | k
  · simp [Polynomial.revAt_le (by omega : 0 ≤ 1)]
  · simp [Polynomial.revAt_le (by omega : 1 ≤ 1)]
  · simp [Polynomial.revAt_eq_self_of_lt (by omega : 1 < k + 1 + 1)]

private lemma natDegree_conjReflect_le {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    (conjReflect m p).natDegree ≤ m := by
  have h1 : (conjReflect m p).natDegree ≤ max m (p.map (starRingEnd ℂ)).natDegree :=
    Polynomial.natDegree_reflect_le
  have h2 : (p.map (starRingEnd ℂ)).natDegree ≤ m := Polynomial.natDegree_map_le.trans hp
  exact h1.trans (max_le le_rfl h2)

private lemma coeff_conjReflect_self (m : ℕ) (p : Polynomial ℂ) :
    (conjReflect m p).coeff m = starRingEnd ℂ (p.eval 0) := by
  simp [conjReflect, Polynomial.coeff_zero_eq_eval_zero]

private lemma eval_conjReflect_of_ne_zero {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m)
    {z : ℂ} (hz : z ≠ 0) :
    (conjReflect m p).eval z = z ^ m * starRingEnd ℂ (p.eval (starRingEnd ℂ z)⁻¹) := by
  have hp' : (p.map (starRingEnd ℂ)).natDegree ≤ m :=
    Polynomial.natDegree_map_le.trans hp
  let : Invertible z⁻¹ := ⟨z, mul_inv_cancel₀ hz, inv_mul_cancel₀ hz⟩
  have hinv : ⅟(z⁻¹) = z := rfl
  have hrefl := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) (z⁻¹) m
    (p.map (starRingEnd ℂ)) hp'
  simp only [Polynomial.eval₂_id, hinv] at hrefl
  have hmul : (conjReflect m p).eval z =
      z ^ m * (p.map (starRingEnd ℂ)).eval (z⁻¹) := by
    calc (conjReflect m p).eval z
        = ((Polynomial.reflect m (p.map (starRingEnd ℂ))).eval z * (z⁻¹) ^ m) * z ^ m := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]; rfl
      _ = (p.map (starRingEnd ℂ)).eval (z⁻¹) * z ^ m := by rw [hrefl]
      _ = z ^ m * (p.map (starRingEnd ℂ)).eval (z⁻¹) := mul_comm _ _
  rw [hmul]
  congr 1
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_pow, map_inv₀, starRingEnd_self_apply]

private lemma eval_conjReflect_sphere {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (conjReflect m p).eval ζ = ζ ^ m * starRingEnd ℂ (p.eval ζ) := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
  have hinv : (starRingEnd ℂ ζ)⁻¹ = ζ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [Complex.conj_mul', hζ_norm]
    norm_num
  rw [eval_conjReflect_of_ne_zero hp hζ_ne, hinv]


/-- Denominator polynomial `∏ a ∈ A, (1 - conj a * X)` of a finite Blaschke product with zero
multiset `A`. -/
noncomputable def blaschkeDen (A : Multiset ℂ) : Polynomial ℂ :=
  (A.map fun a ↦ 1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).prod

/-- Defining formula for `blaschkeDen`. -/
theorem blaschkeDen_def (A : Multiset ℂ) :
    blaschkeDen A = (A.map fun a ↦ 1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).prod := by
  rfl

/-- `blaschkeDen` of the empty multiset is `1`. -/
@[simp, grind =]
theorem blaschkeDen_zero : blaschkeDen 0 = 1 := by
  simp only [blaschkeDen, Multiset.map_zero, Multiset.prod_zero]

/-- `blaschkeDen` on `a ::ₘ s`. -/
@[simp, grind =]
theorem blaschkeDen_cons (a : ℂ) (s : Multiset ℂ) :
    blaschkeDen (a ::ₘ s) =
      (1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X) * blaschkeDen s := by
  simp only [blaschkeDen, Multiset.map_cons, Multiset.prod_cons]

/-- Monic numerator polynomial `∏ a ∈ A, (X - a)` of a finite Blaschke product with zero
multiset `A`. -/
noncomputable def blaschkeNumBase (A : Multiset ℂ) : Polynomial ℂ :=
  (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod

/-- Defining formula for `blaschkeNumBase`. -/
theorem blaschkeNumBase_def (A : Multiset ℂ) :
    blaschkeNumBase A = (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
  rfl

/-- `blaschkeNumBase` of the empty multiset is `1`. -/
@[simp, grind =]
theorem blaschkeNumBase_zero : blaschkeNumBase 0 = 1 := by
  simp only [blaschkeNumBase, Multiset.map_zero, Multiset.prod_zero]

/-- `blaschkeNumBase` on `a ::ₘ s`. -/
@[simp, grind =]
theorem blaschkeNumBase_cons (a : ℂ) (s : Multiset ℂ) :
    blaschkeNumBase (a ::ₘ s) = (Polynomial.X - Polynomial.C a) * blaschkeNumBase s := by
  simp only [blaschkeNumBase, Multiset.map_cons, Multiset.prod_cons]

/-- Numerator polynomial `u * ∏ a ∈ A, (X - a)` of `Complex.blaschkeProduct u A`. -/
noncomputable def blaschkeNum (u : Circle) (A : Multiset ℂ) : Polynomial ℂ :=
  Polynomial.C (u : ℂ) * blaschkeNumBase A

/-- Defining formula for `blaschkeNum`. -/
theorem blaschkeNum_def (u : Circle) (A : Multiset ℂ) :
    blaschkeNum u A = Polynomial.C (u : ℂ) * blaschkeNumBase A := by
  rfl

/-- `blaschkeNum` of the empty multiset is `Polynomial.C (u : ℂ)`. -/
@[simp, grind =]
theorem blaschkeNum_zero (u : Circle) : blaschkeNum u 0 = Polynomial.C (u : ℂ) := by
  rw [blaschkeNum_def, blaschkeNumBase_zero, mul_one]

/-- `blaschkeNum` on `a ::ₘ s`. -/
@[simp, grind =]
theorem blaschkeNum_cons (u : Circle) (a : ℂ) (s : Multiset ℂ) :
    blaschkeNum u (a ::ₘ s) = (Polynomial.X - Polynomial.C a) * blaschkeNum u s := by
  rw [blaschkeNum_def, blaschkeNum_def, blaschkeNumBase_cons]
  ring

private lemma natDegree_blaschkeDen_le (A : Multiset ℂ) :
    (blaschkeDen A).natDegree ≤ A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hfac : (1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).natDegree ≤ 1 := by
      compute_degree!
    rw [blaschkeDen_cons, Multiset.card_cons]
    exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- The polynomial degree of `blaschkeDen A` is at most `A.card`. -/
theorem degree_blaschkeDen_le (A : Multiset ℂ) :
    (blaschkeDen A).degree ≤ A.card :=
  Polynomial.natDegree_le_iff_degree_le.mp (natDegree_blaschkeDen_le A)

private lemma natDegree_blaschkeNum_le (u : Circle) (A : Multiset ℂ) :
    (blaschkeNum u A).natDegree ≤ A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hfac : (Polynomial.X - Polynomial.C a).natDegree ≤ 1 := by compute_degree!
    rw [blaschkeNum_cons, Multiset.card_cons]
    exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- The polynomial degree of `blaschkeNum u A` is at most `A.card`. -/
theorem degree_blaschkeNum_le (u : Circle) (A : Multiset ℂ) :
    (blaschkeNum u A).degree ≤ A.card :=
  Polynomial.natDegree_le_iff_degree_le.mp (natDegree_blaschkeNum_le u A)

/-- Reciprocal-conjugate reflection turns `blaschkeDen A` into `blaschkeNum u A`. -/
theorem conjReflect_blaschkeDen (u : Circle) (A : Multiset ℂ) :
    Polynomial.C (u : ℂ) * conjReflect A.card (blaschkeDen A) = blaschkeNum u A := by
  induction A using Multiset.induction_on with
  | empty =>
    simp [conjReflect]
  | cons a s ih =>
    have hfac_deg :
        (1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
      Polynomial.natDegree_le_iff_degree_le.mp (by compute_degree!)
    have hfac_refl : conjReflect 1 (1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X) =
        Polynomial.X - Polynomial.C a := by
      ext k
      simp only [conjReflect]
      rcases k with _ | _ | k <;> simp
    rw [blaschkeDen_cons, Multiset.card_cons, add_comm s.card 1,
      conjReflect_mul hfac_deg (degree_blaschkeDen_le s), hfac_refl, blaschkeNum_cons,
      ← mul_assoc, mul_comm (Polynomial.C (u : ℂ)) (Polynomial.X - Polynomial.C a),
      mul_assoc, ih]

/-- Reciprocal-conjugate reflection turns `blaschkeNum u A` into `conj u * blaschkeDen A`. -/
theorem conjReflect_blaschkeNum (u : Circle) (A : Multiset ℂ) :
    conjReflect A.card (blaschkeNum u A) =
      Polynomial.C (starRingEnd ℂ (u : ℂ)) * blaschkeDen A := by
  have h := congrArg (conjReflect A.card) (conjReflect_blaschkeDen u A)
  rw [conjReflect_C_mul, conjReflect_conjReflect] at h
  exact h.symm

/-- `blaschkeDen A` has no zeros on `Metric.closedBall (0 : ℂ) 1` when all elements
of `A` lie in `Metric.ball (0 : ℂ) 1`. -/
theorem blaschkeDen_eval_ne_zero {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (blaschkeDen A).eval z ≠ 0 := by
  rw [blaschkeDen, Polynomial.eval_multiset_prod]
  intro h0
  obtain ⟨p, hp, hq0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hq0
  exact Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA ha hz hq0

/-- Rational quotient representation
`Complex.blaschkeProduct u A z = (blaschkeNum u A).eval z / (blaschkeDen A).eval z`. -/
theorem blaschkeProduct_eq_div (u : Circle) (A : Multiset ℂ) (z : ℂ) :
    Complex.blaschkeProduct u A z = (blaschkeNum u A).eval z / (blaschkeDen A).eval z := by
  induction A using Multiset.induction_on with
  | empty =>
    simp [Complex.blaschkeProduct_zero]
  | cons a s ih =>
    rw [Complex.blaschkeProduct_cons, ih, Complex.blaschkeFactor_def, blaschkeNum_cons,
      blaschkeDen_cons, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_mul_div_comm]

/-- A rational quotient `N / D` with `N.degree ≤ m`, `D.degree ≤ m`, `N = w * conjReflect m D`, and
`D ≠ 0` on `Metric.closedBall (0 : ℂ) 1` defines a Blaschke product of exact degree `m` whose
boundary `1`-fiber is `{ζ ∈ sphere 0 1 | N.eval ζ = D.eval ζ}`. -/
theorem isBlaschkeOfDegree_of_conjReflect_div {m : ℕ} {w : Circle}
    {N D : Polynomial ℂ} {h : ℂ → ℂ}
    (hN_deg_le : N.degree ≤ m) (hD_deg_le : D.degree ≤ m)
    (hND : N = Polynomial.C (w : ℂ) * conjReflect m D)
    (hD_ne : ∀ z ∈ closedBall (0 : ℂ) 1, D.eval z ≠ 0)
    (hh : EqOn h (fun z ↦ N.eval z / D.eval z) (ball (0 : ℂ) 1)) :
    IsBlaschkeOfDegree h m ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1,
        Complex.HasNontangentialLimit h ζ 1 ↔ N.eval ζ = D.eval ζ) := by
  have hN_deg : N.natDegree ≤ m := Polynomial.natDegree_le_iff_degree_le.mpr hN_deg_le
  have hD_deg : D.natDegree ≤ m := Polynomial.natDegree_le_iff_degree_le.mpr hD_deg_le
  have hD0 : D.eval 0 ≠ 0 := hD_ne 0 (mem_closedBall_self zero_le_one)
  have hN_coeff : N.coeff m = (w : ℂ) * starRingEnd ℂ (D.eval 0) := by
    rw [hND, Polynomial.coeff_C_mul, coeff_conjReflect_self]
  have hN_coeff_ne : N.coeff m ≠ 0 := by
    rw [hN_coeff]
    exact mul_ne_zero (Circle.coe_ne_zero w) ((map_ne_zero (starRingEnd ℂ)).mpr hD0)
  have hN_ne : N ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hN_coeff_ne
    exact hN_coeff_ne rfl
  have hN_deg_eq : N.natDegree = m :=
    le_antisymm hN_deg (Polynomial.le_natDegree_of_ne_zero hN_coeff_ne)
  let h₁ : ℂ → ℂ := fun z ↦ N.eval z / D.eval z
  have hh₁_cl : IsClosedDiscBlaschke h₁ := by
    refine isClosedDiscBlaschke_iff.mpr
      ⟨N.continuous.continuousOn.div D.continuous.continuousOn hD_ne, ?_, ?_⟩
    · refine ((AnalyticOnNhd.eval_polynomial N).differentiableOn.mono (subset_univ _)).div
        ((AnalyticOnNhd.eval_polynomial D).differentiableOn.mono (subset_univ _))
        fun z hz ↦ hD_ne z (ball_subset_closedBall hz)
    · intro ζ hζ
      have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hev : N.eval ζ = (w : ℂ) * ζ ^ m * starRingEnd ℂ (D.eval ζ) := by
        rw [hND, Polynomial.eval_mul, Polynomial.eval_C, eval_conjReflect_sphere hD_deg hζ]
        ring
      have hnorm : ‖N.eval ζ‖ = ‖D.eval ζ‖ := by
        rw [hev, norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_pow, hζ_norm, one_pow,
          one_mul, Complex.norm_conj]
      rw [mem_sphere_zero_iff_norm]
      change ‖N.eval ζ / D.eval ζ‖ = 1
      rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr (hD_ne ζ (sphere_subset_closedBall hζ)))]
  have hroots_ball : ∀ z ∈ N.roots, z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have hNz : N.eval z = 0 := (Polynomial.mem_roots hN_ne).mp hz
    rw [mem_ball_zero_iff]
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with hgt | heq
    · have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hinv_ball : (starRingEnd ℂ z)⁻¹ ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_conj]
        exact (inv_lt_one_of_one_lt₀ hgt).le
      have hDinv := hD_ne _ hinv_ball
      rw [hND, Polynomial.eval_mul, Polynomial.eval_C,
        eval_conjReflect_of_ne_zero hD_deg hz_ne] at hNz
      have hprod_ne : (w : ℂ) * (z ^ m * starRingEnd ℂ (D.eval (starRingEnd ℂ z)⁻¹)) ≠ 0 :=
        mul_ne_zero (Circle.coe_ne_zero w)
          (mul_ne_zero (pow_ne_zero m hz_ne) ((map_ne_zero (starRingEnd ℂ)).mpr hDinv))
      exact hprod_ne hNz
    · have hnorm_one : ‖h₁ z‖ = 1 :=
        mem_sphere_zero_iff_norm.mp
          (hh₁_cl.mapsTo_sphere (mem_sphere_zero_iff_norm.mpr heq.symm))
      change ‖N.eval z / D.eval z‖ = 1 at hnorm_one
      rw [hNz, zero_div, norm_zero] at hnorm_one
      norm_num at hnorm_one
  have hord_eq : ∀ z ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt h₁ z = N.roots.count z := by
    intro z hz
    have hNz_an : AnalyticAt ℂ (fun x : ℂ ↦ N.eval x) z :=
      AnalyticOnNhd.eval_polynomial N z trivial
    have hDz_ne : D.eval z ≠ 0 := hD_ne z (ball_subset_closedBall hz)
    have hDinv_an : AnalyticAt ℂ (fun x : ℂ ↦ (D.eval x)⁻¹) z :=
      (AnalyticOnNhd.eval_polynomial D z trivial).inv hDz_ne
    have hDinv_ord : analyticOrderAt (fun x : ℂ ↦ (D.eval x)⁻¹) z = 0 :=
      hDinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero hDz_ne)
    have hfun : h₁ = (fun x : ℂ ↦ N.eval x) * (fun x : ℂ ↦ (D.eval x)⁻¹) := by
      ext x
      simp [h₁, div_eq_mul_inv]
    rw [hfun]
    simp only [analyticOrderNatAt, analyticOrderAt_mul hNz_an hDinv_an, hDinv_ord, add_zero]
    exact analyticOrderNatAt_eval_polynomial hN_ne z
  have hcount : discZeroCount h₁ = m := by
    rw [discZeroCount_def, finsum_mem_congr rfl hord_eq,
      finsum_multiset_count_ball hroots_ball, IsAlgClosed.card_roots_eq_natDegree, hN_deg_eq]
  refine ⟨isBlaschkeOfDegree_iff.mpr ⟨h₁, hh₁_cl, hh.symm, hcount⟩, fun ζ hζ ↦ ?_⟩
  have hlim := (hasNontangentialLimit_of_isClosedDiscBlaschke hh₁_cl hh.symm hζ).1
  have hDζ : D.eval ζ ≠ 0 := hD_ne ζ (sphere_subset_closedBall hζ)
  constructor
  · intro h1
    have heq := hlim.unique (mem_sphere_zero_iff_norm.mp hζ) h1
    change N.eval ζ / D.eval ζ = 1 at heq
    exact (div_eq_one_iff_eq hDζ).mp heq
  · intro hNDζ
    have heq : h₁ ζ = 1 := (div_eq_one_iff_eq hDζ).mpr hNDζ
    rwa [heq] at hlim


private lemma mapsTo_closedBall_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    MapsTo (Complex.blaschkeProduct u A) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hlt | heq
  · exact Complex.norm_blaschkeProduct_le_one u hA (mem_ball_zero_iff.mpr hlt)
  · exact (Complex.norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr heq)).le

/-- Postcomposing a finite Blaschke product of degree `1 ≤ d` with a unit-disc automorphism
preserves its degree `d`. -/
theorem IsDiscAut.comp_isBlaschkeOfDegree {γ B : ℂ → ℂ} {d : ℕ}
    (hγ : IsDiscAut γ) (hB : IsBlaschkeOfDegree B d) (hd : 1 ≤ d) :
    IsBlaschkeOfDegree (γ ∘ B) d := by
  obtain ⟨v, b, hb, hγeq⟩ := isDiscAut_iff_exists_blaschkeProduct.mp hγ
  obtain ⟨u, A, hA, rfl, hBeq⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp hB
  have hb' : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hB_maps : MapsTo B (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    (isBlaschkeOfDegree_blaschkeProduct u hA).congr hBeq.symm |>.mapsTo_ball hd
  let B₀ : ℂ → ℂ := Complex.blaschkeProduct u A
  let P : Polynomial ℂ := blaschkeNum u A
  let Q : Polynomial ℂ := blaschkeDen A
  let N₁ : Polynomial ℂ := Polynomial.C (v : ℂ) * (P - Polynomial.C b * Q)
  let D₁ : Polynomial ℂ := Q - Polynomial.C (starRingEnd ℂ b) * P
  have hN₁_deg : N₁.natDegree ≤ A.card := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hCv : (Polynomial.C (v : ℂ)).natDegree = 0 := Polynomial.natDegree_C _
    have hCb : (Polynomial.C b * Q).natDegree ≤ A.card :=
      Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, zero_add]; exact natDegree_blaschkeDen_le A)
    rw [hCv, zero_add]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_blaschkeNum_le u A) hCb)
  have hD₁_deg : D₁.natDegree ≤ A.card := by
    have hCb : (Polynomial.C (starRingEnd ℂ b) * P).natDegree ≤ A.card :=
      Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, zero_add]; exact natDegree_blaschkeNum_le u A)
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_blaschkeDen_le A) hCb)
  have hND : N₁ = Polynomial.C ((v * u : Circle) : ℂ) * conjReflect A.card D₁ := by
    have hconj_u : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]
      norm_num
    have hQ : conjReflect A.card Q = Polynomial.C (starRingEnd ℂ (u : ℂ)) * P := by
      have h := congrArg (fun p ↦ Polynomial.C (starRingEnd ℂ (u : ℂ)) * p)
        (conjReflect_blaschkeDen u A)
      rw [← mul_assoc, ← Polynomial.C_mul, hconj_u, Polynomial.C_1, one_mul] at h
      exact h
    have hP : conjReflect A.card P = Polynomial.C (starRingEnd ℂ (u : ℂ)) * Q :=
      conjReflect_blaschkeNum u A
    rw [show D₁ = Q - Polynomial.C (starRingEnd ℂ b) * P from rfl, conjReflect_sub,
      conjReflect_C_mul, starRingEnd_self_apply, hQ, hP]
    simp only [N₁, Circle.coe_mul, Polynomial.C_mul]
    have hu_conj : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by rw [mul_comm, hconj_u]
    have hCu : Polynomial.C (u : ℂ) * Polynomial.C (starRingEnd ℂ (u : ℂ)) = 1 := by
      rw [← Polynomial.C_mul, hu_conj, Polynomial.C_1]
    calc Polynomial.C (v : ℂ) * (P - Polynomial.C b * Q)
        = Polynomial.C (v : ℂ) * (1 * P - Polynomial.C b * (1 * Q)) := by
          simp only [one_mul]
      _ = Polynomial.C (v : ℂ) *
            ((Polynomial.C (u : ℂ) * Polynomial.C (starRingEnd ℂ (u : ℂ))) * P -
              Polynomial.C b *
                ((Polynomial.C (u : ℂ) * Polynomial.C (starRingEnd ℂ (u : ℂ))) * Q)) := by
          rw [hCu]
      _ = Polynomial.C (v : ℂ) * Polynomial.C (u : ℂ) *
            (Polynomial.C (starRingEnd ℂ (u : ℂ)) * P -
              Polynomial.C b * (Polynomial.C (starRingEnd ℂ (u : ℂ)) * Q)) := by ring
  have hD₁_ne : ∀ z ∈ closedBall (0 : ℂ) 1, D₁.eval z ≠ 0 := by
    intro z hz
    have hQz : Q.eval z ≠ 0 := blaschkeDen_eval_ne_zero hA hz
    have hB₀z : ‖B₀ z‖ ≤ 1 := by
      simpa [mem_closedBall_zero_iff] using mapsTo_closedBall_blaschkeProduct u hA hz
    have hfac : 1 - starRingEnd ℂ b * B₀ z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hB₀z hb'
    have hval : D₁.eval z = Q.eval z * (1 - starRingEnd ℂ b * B₀ z) := by
      have hBP : B₀ z = P.eval z / Q.eval z := blaschkeProduct_eq_div u A z
      simp only [D₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      rw [hBP]
      field_simp [hQz]
    rw [hval]
    exact mul_ne_zero hQz hfac
  have hh_eq : EqOn (γ ∘ B) (fun z ↦ N₁.eval z / D₁.eval z) (ball (0 : ℂ) 1) := by
    intro z hz
    have hBz : B z ∈ ball (0 : ℂ) 1 := hB_maps hz
    have hQz : Q.eval z ≠ 0 := blaschkeDen_eval_ne_zero hA (ball_subset_closedBall hz)
    simp only [Function.comp_apply]
    rw [hγeq hBz, Complex.blaschkeProduct_singleton, Complex.blaschkeFactor_def, hBeq hz]
    change (v : ℂ) * ((B₀ z - b) / (1 - starRingEnd ℂ b * B₀ z)) = N₁.eval z / D₁.eval z
    have hBP : B₀ z = P.eval z / Q.eval z := blaschkeProduct_eq_div u A z
    simp only [N₁, D₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]
    rw [hBP]
    have hden1 : 1 - starRingEnd ℂ b * (P.eval z / Q.eval z) ≠ 0 := by
      rw [← hBP]
      have hB₀z : ‖B₀ z‖ ≤ 1 := by
        simpa [mem_closedBall_zero_iff] using
          mapsTo_closedBall_blaschkeProduct u hA (ball_subset_closedBall hz)
      exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hB₀z hb'
    have hD₁z : Q.eval z - starRingEnd ℂ b * P.eval z ≠ 0 := by
      simpa [D₁] using hD₁_ne z (ball_subset_closedBall hz)
    field_simp [hQz, hden1, hD₁z]
  exact (isBlaschkeOfDegree_of_conjReflect_div
    (Polynomial.natDegree_le_iff_degree_le.mp hN₁_deg)
    (Polynomial.natDegree_le_iff_degree_le.mp hD₁_deg) hND hD₁_ne hh_eq).1

/-- Postcomposing any finite Blaschke product of degree `d ≥ 0` with a closed-disc Blaschke
automorphism preserves its degree `d`. -/
theorem IsClosedDiscBlaschke.comp_isBlaschkeOfDegree {γ B : ℂ → ℂ} {d : ℕ}
    (hγ_cl : IsClosedDiscBlaschke γ) (hγ_aut : IsDiscAut γ) (hB : IsBlaschkeOfDegree B d) :
    IsBlaschkeOfDegree (γ ∘ B) d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨c, hc, hBc⟩ := isBlaschkeOfDegree_zero_iff.mp hB
    have hγc : γ c ∈ sphere (0 : ℂ) 1 := hγ_cl.mapsTo_sphere (mem_sphere_zero_iff_norm.mpr hc)
    rw [isBlaschkeOfDegree_zero_iff]
    refine ⟨γ c, mem_sphere_zero_iff_norm.mp hγc, fun z hz ↦ ?_⟩
    simp only [Function.comp_apply, hBc hz]
  · exact hγ_aut.comp_isBlaschkeOfDegree hB hd


end PolynomialInfrastructure

/-! ### Section 2: Boundary `1`-Fiber Cardinality Bounds -/

section BoundaryFibers

/-- Any finite Blaschke product of degree `d` that is not identically `1` on
`Metric.ball (0 : ℂ) 1` takes nontangential boundary value `1` at most `d` times on
`Metric.sphere (0 : ℂ) 1` (finite-set cardinality form). -/
theorem card_boundary_fiber_one_le_of_isBlaschkeOfDegree {B : ℂ → ℂ} {d : ℕ}
    (hB : IsBlaschkeOfDegree B d)
    (hB_ne : ¬ EqOn B (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1))
    (S : Finset ℂ)
    (hS : ∀ σ ∈ S, σ ∈ sphere (0 : ℂ) 1 ∧ Complex.HasNontangentialLimit B σ 1) :
    S.card ≤ d := by
  classical
  obtain ⟨u, A, hA, rfl, hBeq⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp hB
  let P : Polynomial ℂ := blaschkeNum u A
  let Q : Polynomial ℂ := blaschkeDen A
  let R : Polynomial ℂ := Q - P
  have hR_ne : R ≠ 0 := by
    intro h0
    apply hB_ne
    intro z hz
    have hPQ : P.eval z = Q.eval z := by
      have hev := congrArg (Polynomial.eval z) h0
      simp only [R, Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero] at hev
      exact hev.symm
    rw [hBeq hz, blaschkeProduct_eq_div, hPQ,
      div_self (blaschkeDen_eval_ne_zero hA (ball_subset_closedBall hz))]
  have hR_deg : R.natDegree ≤ A.card :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_blaschkeDen_le A) (natDegree_blaschkeNum_le u A))
  have hsub : S ⊆ R.roots.toFinset := by
    intro σ hσ
    obtain ⟨hσ_sph, hσ_lim⟩ := hS σ hσ
    have hB₀_lim := (hasNontangentialLimit_of_isClosedDiscBlaschke
      (isClosedDiscBlaschke_blaschkeProduct u hA) hBeq.symm hσ_sph).1
    have hval : Complex.blaschkeProduct u A σ = 1 :=
      hB₀_lim.unique (mem_sphere_zero_iff_norm.mp hσ_sph) hσ_lim
    rw [blaschkeProduct_eq_div] at hval
    have hQσ : Q.eval σ ≠ 0 := blaschkeDen_eval_ne_zero hA (sphere_subset_closedBall hσ_sph)
    have hRσ : R.eval σ = 0 := by
      simp only [R, Polynomial.eval_sub, sub_eq_zero]
      exact ((div_eq_one_iff_eq hQσ).mp hval).symm
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr hRσ)
  calc S.card
      ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.roots.card := Multiset.toFinset_card_le R.roots
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ ≤ A.card := hR_deg

/-- The boundary fiber `{σ ∈ sphere (0 : ℂ) 1 | Complex.HasNontangentialLimit B σ 1}` of a
finite Blaschke product `B` of degree `d` not identically `1` is finite and has `Set.ncard`
at most `d`. -/
theorem finite_and_ncard_boundary_fiber_one_le_of_isBlaschkeOfDegree {B : ℂ → ℂ} {d : ℕ}
    (hB : IsBlaschkeOfDegree B d)
    (hB_ne : ¬ EqOn B (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1)) :
    {σ ∈ sphere (0 : ℂ) 1 | Complex.HasNontangentialLimit B σ 1}.Finite ∧
      {σ ∈ sphere (0 : ℂ) 1 | Complex.HasNontangentialLimit B σ 1}.ncard ≤ d := by
  classical
  obtain ⟨u, A, hA, rfl, hBeq⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp hB
  let P : Polynomial ℂ := blaschkeNum u A
  let Q : Polynomial ℂ := blaschkeDen A
  let R : Polynomial ℂ := Q - P
  have hR_ne : R ≠ 0 := by
    intro h0
    apply hB_ne
    intro z hz
    have hPQ : P.eval z = Q.eval z := by
      have hev := congrArg (Polynomial.eval z) h0
      simp only [R, Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero] at hev
      exact hev.symm
    rw [hBeq hz, blaschkeProduct_eq_div, hPQ,
      div_self (blaschkeDen_eval_ne_zero hA (ball_subset_closedBall hz))]
  have hsub : {σ ∈ sphere (0 : ℂ) 1 | Complex.HasNontangentialLimit B σ 1} ⊆
      (R.roots.toFinset : Set ℂ) := by
    intro σ ⟨hσ_sph, hσ_lim⟩
    have hB₀_lim := (hasNontangentialLimit_of_isClosedDiscBlaschke
      (isClosedDiscBlaschke_blaschkeProduct u hA) hBeq.symm hσ_sph).1
    have hval : Complex.blaschkeProduct u A σ = 1 :=
      hB₀_lim.unique (mem_sphere_zero_iff_norm.mp hσ_sph) hσ_lim
    rw [blaschkeProduct_eq_div] at hval
    have hQσ : Q.eval σ ≠ 0 := blaschkeDen_eval_ne_zero hA (sphere_subset_closedBall hσ_sph)
    have hRσ : R.eval σ = 0 := by
      simp only [R, Polynomial.eval_sub, sub_eq_zero]
      exact ((div_eq_one_iff_eq hQσ).mp hval).symm
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr hRσ))
  have hfin : {σ ∈ sphere (0 : ℂ) 1 | Complex.HasNontangentialLimit B σ 1}.Finite :=
    R.roots.toFinset.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset]
  rw [Set.ncard_coe_finset]
  exact card_boundary_fiber_one_le_of_isBlaschkeOfDegree
    ((isBlaschkeOfDegree_blaschkeProduct u hA).congr hBeq.symm) hB_ne hfin.toFinset
    fun σ hσ ↦ (hfin.mem_toFinset.mp hσ)


end BoundaryFibers

end Papers.arxiv_2101_03559
