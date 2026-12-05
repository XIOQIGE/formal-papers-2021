module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Santilli, Daniele Taufer,
   "First-degree prime ideals of composite extensions", arXiv:2111.04660,
   https://arxiv.org/abs/2111.04660, DOI: https://doi.org/10.1515/jmc-2024-0036. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Norm.Defs
public import Papers.arxiv_2111_04660.FirstDegreePrimes
public import Papers.arxiv_2111_04660.LinearDisjoint

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Relrank
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Principal Ideal Intersections and Norms in Composite Extensions

Principal-ideal intersections with monogenic subrings and relative/rational norm identities from
Section 4 of Giordano Santilli and Daniele Taufer, *First-degree prime ideals of composite
extensions* (`arXiv:2111.04660v3`, `main.tex`, lines 535–629 and
742–752), proved under standard Lean axioms.

## Main declarations

* `chiPoly`, `aeval_chiPoly`, `linearGen`, `subringGen`, `subringGen_eq_aeval_chiPoly`,
  `coe_mem_intermediateField_adjoin`.
* `mem_span_subringGen_of_mem_span_linearGen`, `comap_span_adjoin_pair_eq_span_subringGen`,
  `comap_span_linearGen_eq_span_subringGen_of_adjoin_eq`,
  `sqrt_two_sqrt_five_not_mem_span_linearGen`, `not_forall_subringGen_mem_span_linearGen`.
* `subringGen_eq_prod_of_split`, `norm_rel_linearGen_eq_subringGen`,
  `norm_rat_linearGen_eq_norm_subringGen`.

## Source correspondence and formalization notes

* `main.tex`, lines 535–629, 742–752 (Theorem 4.1,
  equation (3), and Lemma 4.8; Theorem 4.1 proved without `IsIntegral ℤ α`).
* Theorem 4.1 (`main.tex`, lines 535–629): `(⊇)` fails when `ℤ[α + β] ⊊ ℤ[α, β]`
  (`sqrt_two_sqrt_five_not_mem_span_linearGen` on `α = √2`, `β = √5`, `e = d = 1`); `(⊆)` holds
  unconditionally in `ℤ[α + β]`, and equality holds in `ℤ[α, β]` and when `ℤ[α + β] = ℤ[α, β]`.
-/

public section

namespace Papers.arxiv_2111_04660

open Polynomial
open scoped IntermediateField

section Generators

/-- Polynomial `∑_{i = 0}^m (-d)^i b_{m - i} (e + d X)^{m - i}` evaluating at `α` to `χ_α`. -/
noncomputable def chiPoly (g : ℤ[X]) (e d : ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range (g.natDegree + 1),
    C ((-d) ^ i * g.coeff (g.natDegree - i)) * (C e + C d * X) ^ (g.natDegree - i)
/-- Unfolding formula for `chiPoly`. -/
theorem chiPoly_def (g : ℤ[X]) (e d : ℤ) :
    chiPoly g e d = ∑ i ∈ Finset.range (g.natDegree + 1),
      C ((-d) ^ i * g.coeff (g.natDegree - i)) * (C e + C d * X) ^ (g.natDegree - i) := by
  rw [chiPoly]
@[simp, grind =]
theorem aeval_chiPoly {A : Type*} [CommRing A] (x : A) (g : ℤ[X]) (e d : ℤ) :
    aeval x (chiPoly g e d) = ∑ i ∈ Finset.range (g.natDegree + 1),
      (-d : A) ^ i * ((e : A) + (d : A) * x) ^ (g.natDegree - i) *
        (g.coeff (g.natDegree - i) : A) := by
  rw [chiPoly_def, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
/-- If `(-d) * y = e + d * x`, then `aeval x (chiPoly g e d) = (-d) ^ g.natDegree * aeval y g`. -/
theorem aeval_chiPoly_of_neg_mul_eq {A : Type*} [CommRing A] {x y : A} (g : ℤ[X]) (e d : ℤ)
    (hy : (-d : A) * y = (e : A) + (d : A) * x) :
    aeval x (chiPoly g e d) = (-d : A) ^ g.natDegree * aeval y g := by
  rw [aeval_chiPoly, ← Finset.sum_range_reflect, aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hle, ← hy, mul_pow, zsmul_eq_mul, ← mul_assoc,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]; ring
variable {E : Type*} [Field E]
/-- For `θ : E` and `e, d : ℤ`, the linear generator `ξ = e + d θ` in `ℤ[θ]`. -/
def linearGen (θ : E) (e d : ℤ) : ↥(Algebra.adjoin ℤ ({θ} : Set E)) :=
  (e : _) + (d : _) * ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩
/-- Unfolding formula for `linearGen`. -/
theorem linearGen_def (θ : E) (e d : ℤ) :
    linearGen θ e d = (e : _) + (d : _) * ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ := by
  rw [linearGen]
@[simp, grind =]
theorem coe_linearGen (θ : E) (e d : ℤ) :
    (linearGen θ e d : E) = (e : E) + (d : E) * θ := by rw [linearGen_def]; simp
/-- Polynomial-evaluation representation of `linearGen θ e d` as `aeval θ (C e + C d * X)`. -/
theorem linearGen_eq_aeval (θ : E) (e d : ℤ) :
    linearGen θ e d = ⟨aeval θ (C e + C d * X), aeval_mem_adjoin_singleton ℤ θ⟩ := by
  apply Subtype.ext; simp
/-- Subring generator `χ = ∑_{i = 0}^m (-d)^i (e + d α)^{m - i} b_{m - i}` in `ℤ[α]`. -/
noncomputable def subringGen (α : E) (g : ℤ[X]) (e d : ℤ) : ↥(Algebra.adjoin ℤ ({α} : Set E)) :=
  ∑ i ∈ Finset.range (g.natDegree + 1), (-d : _) ^ i *
    ((e : _) + (d : _) * ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩) ^ (g.natDegree - i) *
    (g.coeff (g.natDegree - i) : _)
/-- Unfolding formula for `subringGen`. -/
theorem subringGen_def (α : E) (g : ℤ[X]) (e d : ℤ) :
    subringGen α g e d = (∑ i ∈ Finset.range (g.natDegree + 1), (-d : _) ^ i *
      ((e : _) + (d : _) * ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩) ^ (g.natDegree - i) *
      (g.coeff (g.natDegree - i) : _) : ↥(Algebra.adjoin ℤ ({α} : Set E))) := by rw [subringGen]
@[simp, grind =]
theorem coe_subringGen (α : E) (g : ℤ[X]) (e d : ℤ) :
    (subringGen α g e d : E) = ∑ i ∈ Finset.range (g.natDegree + 1),
      (-d : E) ^ i * ((e : E) + (d : E) * α) ^ (g.natDegree - i) *
        (g.coeff (g.natDegree - i) : E) := by
  change (Algebra.adjoin ℤ ({α} : Set E)).val (subringGen α g e d) = _
  rw [subringGen_def, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
/-- Identification of `subringGen α g e d` with `aeval α (chiPoly g e d)` in `ℤ[α]`. -/
theorem subringGen_eq_aeval_chiPoly (α : E) (g : ℤ[X]) (e d : ℤ) :
    subringGen α g e d = ⟨aeval α (chiPoly g e d), aeval_mem_adjoin_singleton ℤ α⟩ :=
  Subtype.ext (by change (subringGen α g e d : E) = aeval α (chiPoly g e d); simp)
/-- Quadratic specialization of `subringGen` on `X ^ 2 - C b`: `χ_α = (e + d α)^2 - d^2 b`. -/
theorem coe_subringGen_X_sq_sub_C (α : E) (b e d : ℤ) :
    (subringGen α (X ^ 2 - C b) e d : E) =
      ((e : E) + (d : E) * α) ^ 2 - (d : E) ^ 2 * (b : E) := by
  have hc2 : (X ^ 2 - C b : ℤ[X]).coeff 2 = 1 := by rw [coeff_sub, coeff_X_pow, coeff_C]; norm_num
  have hc1 : (X ^ 2 - C b : ℤ[X]).coeff 1 = 0 := by rw [coeff_sub, coeff_X_pow, coeff_C]; norm_num
  have hc0 : (X ^ 2 - C b).coeff 0 = -b := by rw [coeff_sub, coeff_X_pow, coeff_C]; norm_num
  rw [coe_subringGen, natDegree_X_pow_sub_C (n := 2) (a := b)]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    show 2 - 1 = 1 from rfl, Nat.sub_self, hc2, hc1, hc0, Int.cast_one, Int.cast_zero,
    Int.cast_neg]; ring
/-- Every element of `ℤ[θ]` lies in `ℚ⟮θ⟯` when `E` has characteristic zero. -/
theorem coe_mem_intermediateField_adjoin [CharZero E] (θ : E)
    (x : ↥(Algebra.adjoin ℤ ({θ} : Set E))) : (x : E) ∈ ℚ⟮θ⟯ :=
  Algebra.adjoin_le (S := ℚ⟮θ⟯.toSubalgebra.restrictScalars ℤ)
    (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℚ θ)) x.2

end Generators

section PrincipalIntersection

variable {E : Type*} [Field E] [CharZero E]

private lemma exists_adjoin_pair_repr_range {α β : E} (hβ : IsIntegral ℤ β)
    (w : ↥(Algebra.adjoin ℤ ({α, β} : Set E))) :
    ∃ lam : ℕ → ↥(Algebra.adjoin ℤ ({α} : Set E)),
      (w : E) = ∑ i ∈ Finset.range (minpoly ℤ β).natDegree, (lam i : E) * β ^ i := by
  let A := ↥(Algebra.adjoin ℤ ({α} : Set E))
  have hm_pos : 0 < (minpoly ℤ β).natDegree := by
    rw [← (minpoly.monic hβ).natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ]
    exact minpoly.natDegree_pos hβ.tower_top
  have hle : Algebra.adjoin ℤ ({α, β} : Set E) ≤
      (Algebra.adjoin A ({β} : Set E)).restrictScalars ℤ := by
    rw [Algebra.adjoin_le_iff]; intro x hx; rcases Set.mem_insert_iff.mp hx with hEq | hx
    · rw [hEq]; exact (Algebra.adjoin A ({β} : Set E)).algebraMap_mem
        ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact Algebra.self_mem_adjoin_singleton A β
  obtain ⟨P, hP⟩ := (aeval (R := A) β).mem_range.mp
    (Algebra.adjoin_singleton_eq_range_aeval A β ▸ hle w.2)
  let gA : A[X] := (minpoly ℤ β).map (algebraMap ℤ A)
  have hgA_monic : gA.Monic := (minpoly.monic hβ).map _
  have hgA_deg : gA.natDegree = (minpoly ℤ β).natDegree := (minpoly.monic hβ).natDegree_map _
  have hgA_ne1 : gA ≠ 1 := fun h1 ↦ by
    have hd := congrArg natDegree h1; rw [hgA_deg, natDegree_one] at hd; omega
  have haev_gA : aeval β gA = 0 := by
    rw [aeval_def, eval₂_map, Subsingleton.elim ((algebraMap A E).comp (algebraMap ℤ A))
      (algebraMap ℤ E), ← aeval_def, minpoly.aeval]
  refine ⟨fun i ↦ (P %ₘ gA).coeff i, ?_⟩
  rw [← hP]; conv_lhs => rw [← modByMonic_add_div P gA]
  rw [map_add, map_mul, haev_gA, zero_mul, add_zero,
    aeval_eq_sum_range' (hgA_deg ▸ natDegree_modByMonic_lt P hgA_monic hgA_ne1)]; rfl
private lemma adjoin_pair_repr_range_unique {α β : E} (hβ : IsIntegral ℤ β)
    (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) {l₁ l₂ : ℕ → ↥(Algebra.adjoin ℤ ({α} : Set E))}
    (hEq : ∑ i ∈ Finset.range (minpoly ℤ β).natDegree, (l₁ i : E) * β ^ i =
      ∑ i ∈ Finset.range (minpoly ℤ β).natDegree, (l₂ i : E) * β ^ i) :
    ∀ i < (minpoly ℤ β).natDegree, l₁ i = l₂ i := by
  have hβQ : IsIntegral ℚ β := hβ.tower_top; let pb := IntermediateField.adjoin.powerBasis hβQ
  have hm_eq : (minpoly ℤ β).natDegree = pb.dim := by
    rw [IntermediateField.adjoin.powerBasis_dim hβQ,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ, (minpoly.monic hβ).natDegree_map]
  have hli : LinearIndependent ↥ℚ⟮α⟯.toSubalgebra (fun j : Fin pb.dim ↦ (pb.basis j : E)) :=
    (IntermediateField.linearDisjoint_iff'.mp hdisj).linearIndependent_right_of_flat
      pb.basis.linearIndependent
  have hcomb : ∑ j : Fin pb.dim,
      (⟨(l₁ j : E) - (l₂ j : E), sub_mem (coe_mem_intermediateField_adjoin α _)
        (coe_mem_intermediateField_adjoin α _)⟩ : ↥ℚ⟮α⟯.toSubalgebra) • (pb.basis j : E) = 0 := by
    have hsum : ∑ i ∈ Finset.range pb.dim, ((l₁ i : E) - (l₂ i : E)) * β ^ i = 0 := by
      rw [← hm_eq]; simp_rw [sub_mul, Finset.sum_sub_distrib, hEq, sub_self]
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ((l₁ i : E) - (l₂ i : E)) * β ^ i) pb.dim] at hsum
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    rw [pb.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen hβQ]; rfl
  have hall := Fintype.linearIndependent_iff.mp hli _ hcomb
  intro i hi; apply Subtype.ext
  simpa [sub_eq_zero] using congrArg Subtype.val (hall ⟨i, hm_eq ▸ hi⟩)
private lemma mem_span_subringGen_of_adjoin_pair_mul {α β : E} (hβ : IsIntegral ℤ β)
    (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) {e d : ℤ} (hcop : IsCoprime e d)
    {z : ↥(Algebra.adjoin ℤ ({α} : Set E))} {u : ↥(Algebra.adjoin ℤ ({α, β} : Set E))}
    (hzu : (z : E) = ((e : E) + (d : E) * (α + β)) * (u : E)) :
    z ∈ Ideal.span {subringGen α (minpoly ℤ β) e d} := by
  let A := ↥(Algebra.adjoin ℤ ({α} : Set E)); let g := minpoly ℤ β
  let φ : A →+* E := (Algebra.adjoin ℤ ({α} : Set E)).toSubring.subtype
  have hm_pos : 0 < g.natDegree := by
    dsimp [g]; rw [← (minpoly.monic hβ).natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ]
    exact minpoly.natDegree_pos hβ.tower_top
  rcases eq_or_ne d 0 with rfl | hd
  · have he_unit : IsUnit e := isCoprime_zero_right.mp hcop
    have hχ_eq : subringGen α g e 0 = (e : A) ^ g.natDegree := Subtype.ext (by
      change (subringGen α g e 0 : E) = φ ((e : A) ^ g.natDegree)
      rw [coe_subringGen, map_pow, map_intCast, Finset.sum_eq_single 0
        (fun _ _ hi0 ↦ by rw [Int.cast_zero, neg_zero, zero_pow hi0, zero_mul, zero_mul])
        (by simp)]
      have hlead : g.coeff g.natDegree = 1 := minpoly.monic hβ; simp [hlead])
    rw [Ideal.span_singleton_eq_top.mpr (hχ_eq ▸ (he_unit.map (Int.castRingHom A)).pow _)]
    trivial
  obtain ⟨lam, hu_lam⟩ := exists_adjoin_pair_repr_range hβ u
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := (minpoly ℤ β).natDegree) hm_pos.ne'
  have hn_g : g.natDegree = n + 1 := hn
  let α_A : A := ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩; let Ω : A := linearGen α e d
  have hβ_pow : β ^ (n + 1) = - ∑ r ∈ Finset.range (n + 1), (g.coeff r : E) * β ^ r := by
    have h0_ev : aeval β g = 0 := minpoly.aeval ℤ β
    rw [aeval_eq_sum_range, hn_g, Finset.sum_range_succ] at h0_ev
    have hlead : g.coeff (n + 1) = 1 := hn_g ▸ minpoly.monic hβ
    simp only [zsmul_eq_mul, hlead, Int.cast_one, one_mul] at h0_ev; linear_combination h0_ev
  let rhsCoeff : ℕ → A := fun r ↦
    (lam r * Ω + (if r = 0 then 0 else (d : A) * lam (r - 1))) - lam n * (d : A) * (g.coeff r : A)
  let lhsCoeff : ℕ → A := fun r ↦ if r = 0 then z else 0
  have hprod_expand : ∑ r ∈ Finset.range (minpoly ℤ β).natDegree, (lhsCoeff r : E) * β ^ r =
      ∑ r ∈ Finset.range (minpoly ℤ β).natDegree, (rhsCoeff r : E) * β ^ r := by
    have hlhs : ∑ r ∈ Finset.range (minpoly ℤ β).natDegree,
        (lhsCoeff r : E) * β ^ r = (z : E) := by
      rw [Finset.sum_eq_single 0 (fun _ _ hr0 ↦ by simp [lhsCoeff, hr0])
        (fun h0 ↦ absurd (Finset.mem_range.mpr hm_pos) h0)]; simp [lhsCoeff]
    rw [hlhs, hzu, hu_lam, show (e : E) + (d : E) * (α + β) = (Ω : E) + (d : E) * β by
      rw [coe_linearGen]; ring, add_mul, Finset.mul_sum, Finset.mul_sum, hn]
    have hsecond : ∑ i ∈ Finset.range (n + 1), (d : E) * β * ((lam i : E) * β ^ i) =
        (∑ r ∈ Finset.range (n + 1),
          (if r = 0 then (0 : E) else (d : E) * (lam (r - 1) : E)) * β ^ r) -
        ∑ r ∈ Finset.range (n + 1), (lam n : E) * (d : E) * (g.coeff r : E) * β ^ r := by
      rw [Finset.sum_range_succ, sub_eq_add_neg]; congr 1
      · rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring
      · rw [show (d : E) * β * ((lam n : E) * β ^ n) = (lam n : E) * (d : E) * β ^ (n + 1) by
          rw [pow_succ]; ring, hβ_pow, mul_neg, Finset.mul_sum]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hsecond, ← add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcoe : (rhsCoeff r : E) =
        ((lam r : E) * (Ω : E) + (if r = 0 then (0 : E) else (d : E) * (lam (r - 1) : E))) -
          (lam n : E) * (d : E) * (g.coeff r : E) := by
      change φ (rhsCoeff r) = _; dsimp only [rhsCoeff]
      rw [map_sub, map_add, map_mul, map_mul, map_mul, map_intCast, map_intCast]
      split_ifs <;> rfl
    rw [hcoe]; ring
  have hcoeff_eq := adjoin_pair_repr_range_unique hβ hdisj hprod_expand
  have heq0 : z = lam 0 * Ω - lam n * (d : A) * (g.coeff 0 : A) := by
    simpa [lhsCoeff, rhsCoeff] using hcoeff_eq 0 hm_pos
  have hsys : ∀ r < n,
      lam (r + 1) * Ω + (d : A) * lam r - lam n * (d : A) * (g.coeff (r + 1) : A) = 0 :=
    fun r _ ↦ by simpa [lhsCoeff, rhsCoeff] using (hcoeff_eq (r + 1) (by omega)).symm
  have hcopA : IsCoprime (e : A) (d : A) := hcop.map (Int.castRingHom A)
  have hdvd : ∀ (j i : ℕ), i ≤ n → j ≤ i → (d : A) ^ j ∣ lam i := by
    intro j; induction j with
    | zero => intro _ _ _; simp
    | succ j ih =>
      intro i hi hji; obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
      have hs := hsys r (by omega)
      rw [show Ω = (e : A) + (d : A) * α_A from linearGen_def α e d] at hs
      have hrel : (e : A) * lam (r + 1) =
          (d : A) * (lam n * (g.coeff (r + 1) : A) - lam r - α_A * lam (r + 1)) := by
        linear_combination hs
      exact hcopA.symm.pow_left.dvd_of_dvd_mul_left (by
        rw [hrel, pow_succ']; exact mul_dvd_mul_left (d : A)
          (dvd_sub (dvd_sub ((ih n le_rfl (by omega)).mul_right _) (ih r (by omega) (by omega)))
            ((ih (r + 1) hi (by omega)).mul_left _)))
  obtain ⟨μ, hμ⟩ := hdvd n n le_rfl le_rfl
  have hdA : (d : A) ≠ 0 := fun hd0 ↦ hd (Int.cast_eq_zero.mp (congrArg Subtype.val hd0))
  let S : ℕ → A := fun t ↦
    ∑ j ∈ Finset.range (t + 1), (-d : A) ^ j * Ω ^ (t - j) * (g.coeff (n + 1 - j) : A)
  have hS_Ω : ∀ t, S t * Ω = ∑ j ∈ Finset.range (t + 1),
      (-d : A) ^ j * Ω ^ (t + 1 - j) * (g.coeff (n + 1 - j) : A) := fun t ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have _ := Finset.mem_range.mp hj
    rw [show t + 1 - j = t - j + 1 by omega, pow_succ]; ring
  have hformula : ∀ t ≤ n, lam (n - t) = (-1 : A) ^ t * (d : A) ^ (n - t) * μ * S t := by
    intro t; induction t with
    | zero => intro _; have hl : g.coeff (n + 1) = 1 := hn_g ▸ minpoly.monic hβ; simp [S, hl, hμ]
    | succ t ih =>
      intro ht; have hstep : n - (t + 1) + 1 = n - t := by omega
      have hs := hsys (n - (t + 1)) (by omega); rw [hstep] at hs
      have hlhs : (d : A) * lam (n - (t + 1)) =
          lam n * (d : A) * (g.coeff (n - t) : A) - lam (n - t) * Ω := by linear_combination hs
      have hS_succ : S (t + 1) = S t * Ω + (-d : A) ^ (t + 1) * (g.coeff (n - t) : A) := by
        dsimp only [S]; rw [Finset.sum_range_succ, ← hS_Ω t,
          show n + 1 - (t + 1) = n - t by omega, Nat.sub_self, pow_zero, mul_one]
      have hsign : (-1 : A) ^ (t + 1) * (-d : A) ^ (t + 1) = (d : A) ^ (t + 1) := by
        rw [← mul_pow]; ring
      apply mul_left_cancel₀ hdA
      rw [hlhs, hμ, ih (by omega), hS_succ,
        show (d : A) ^ (n - t) = (d : A) * (d : A) ^ (n - (t + 1)) by rw [← pow_succ', hstep],
        show (d : A) ^ n = (d : A) ^ (n - (t + 1)) * (d : A) ^ (t + 1) by
          rw [← pow_add, Nat.sub_add_cancel ht], ← hsign, pow_succ (-1 : A) t]; ring
  have hlam0 := hformula n le_rfl; rw [Nat.sub_self, pow_zero, mul_one] at hlam0
  have hsub_S : subringGen α g e d = S n * Ω + (-d : A) ^ (n + 1) * (g.coeff 0 : A) := by
    rw [subringGen_def, hn_g, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      ← show Ω = (e : A) + (d : A) * α_A from linearGen_def α e d]
    simp_rw [Int.cast_neg]; rw [← hS_Ω n]
  have hsign_n : (-1 : A) ^ n * (-d : A) ^ (n + 1) = -(d : A) ^ n * (d : A) := by
    rw [pow_succ (-d : A) n, ← mul_assoc, ← mul_pow, show (-1 : A) * (-d : A) = d by ring]; ring
  refine Ideal.mem_span_singleton.mpr ⟨(-1 : A) ^ n * μ, ?_⟩
  rw [heq0, hlam0, hμ, hsub_S, show (S n * Ω + (-d : A) ^ (n + 1) * (g.coeff 0 : A)) *
      ((-1 : A) ^ n * μ) = (-1 : A) ^ n * μ * S n * Ω +
        ((-1 : A) ^ n * (-d : A) ^ (n + 1)) * μ * (g.coeff 0 : A) by ring, hsign_n]; ring
omit [CharZero E] in
private lemma exists_adjoin_pair_mul_eq_subringGen {α β : E} (e d : ℤ) :
    ∃ Q : ↥(Algebra.adjoin ℤ ({α, β} : Set E)),
      (subringGen α (minpoly ℤ β) e d : E) = ((e : E) + (d : E) * (α + β)) * (Q : E) := by
  let AB := ↥(Algebra.adjoin ℤ ({α, β} : Set E)); let g := minpoly ℤ β
  let α_AB : AB := ⟨α, Algebra.subset_adjoin (Set.mem_insert α {β})⟩
  let β_AB : AB := ⟨β, Algebra.subset_adjoin (Set.mem_insert_of_mem α (Set.mem_singleton β))⟩
  let ξ_AB : AB := (e : AB) + (d : AB) * (α_AB + β_AB)
  let I : Ideal AB := Ideal.span {ξ_AB}; let π : AB →+* AB ⧸ I := Ideal.Quotient.mk I
  have hπ_aeval : π (aeval α_AB (chiPoly g e d)) = aeval (π α_AB) (chiPoly g e d) := by
    rw [aeval_def, aeval_def, hom_eval₂, Subsingleton.elim (π.comp _) (algebraMap ℤ (AB ⧸ I))]
  have hπ_ξ : π ξ_AB = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hrel : (-d : AB ⧸ I) * π β_AB = (e : AB ⧸ I) + (d : AB ⧸ I) * π α_AB := by
    have h1 : (e : AB ⧸ I) + (d : AB ⧸ I) * (π α_AB + π β_AB) = 0 := by simpa [ξ_AB] using hπ_ξ
    linear_combination -h1
  have haev_β : aeval (π β_AB) g = 0 := by
    have hβ0 : aeval β_AB g = 0 := Subtype.ext (by
      change (Algebra.adjoin ℤ ({α, β} : Set E)).val (aeval β_AB g) = 0
      rw [← aeval_algHom_apply (Algebra.adjoin ℤ ({α, β} : Set E)).val β_AB g]
      exact minpoly.aeval ℤ β)
    rw [aeval_def, ← Subsingleton.elim (π.comp (algebraMap ℤ AB)) (algebraMap ℤ (AB ⧸ I)),
      ← hom_eval₂, ← aeval_def, hβ0, map_zero]
  have hchi : aeval (π α_AB) (chiPoly g e d) =
      (-d : AB ⧸ I) ^ g.natDegree * aeval (π β_AB) g := by
    convert aeval_chiPoly_of_neg_mul_eq g e d hrel <;> exact Subsingleton.elim _ _
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [hπ_aeval, hchi, haev_β, mul_zero] : π (aeval α_AB (chiPoly g e d)) = 0))
  refine ⟨Q, ?_⟩
  have hQ_val := congrArg (Algebra.adjoin ℤ ({α, β} : Set E)).val hQ
  have hξ_val : (Algebra.adjoin ℤ ({α, β} : Set E)).val ξ_AB = (e : E) + (d : E) * (α + β) := by
    dsimp only [ξ_AB]; rw [map_add, map_mul, map_add, map_intCast, map_intCast]; rfl
  rw [← aeval_algHom_apply (Algebra.adjoin ℤ ({α, β} : Set E)).val α_AB (chiPoly g e d),
    show (Algebra.adjoin ℤ ({α, β} : Set E)).val α_AB = α from rfl, aeval_chiPoly,
    ← coe_subringGen, map_mul, hξ_val] at hQ_val
  exact hQ_val

/-- Unconditional `(⊆)` inclusion for principal-ideal intersections with `ℤ[α]` in `ℤ[α + β]`. -/
theorem mem_span_subringGen_of_mem_span_linearGen {α β : E} (hβ : IsIntegral ℤ β)
    (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) {e d : ℤ} (hcop : IsCoprime e d)
    {z : ↥(Algebra.adjoin ℤ ({α} : Set E))}
    (hz : ∃ w ∈ (Ideal.span {linearGen (α + β) e d} :
        Ideal ↥(Algebra.adjoin ℤ ({α + β} : Set E))), (z : E) = (w : E)) :
    z ∈ Ideal.span {subringGen α (minpoly ℤ β) e d} := by
  obtain ⟨w, hw, hzw⟩ := hz; obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hw
  have hle : Algebra.adjoin ℤ ({α + β} : Set E) ≤ Algebra.adjoin ℤ ({α, β} : Set E) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      (add_mem (Algebra.subset_adjoin (Set.mem_insert α {β}))
        (Algebra.subset_adjoin (Set.mem_insert_of_mem α (Set.mem_singleton β)))))
  refine mem_span_subringGen_of_adjoin_pair_mul hβ hdisj hcop (u := ⟨(u : E), hle u.2⟩) ?_
  rw [hzw, MulMemClass.coe_mul, coe_linearGen]
/-- Unconditional exact principal-ideal intersection in `ℤ[α, β]`. -/
theorem comap_span_adjoin_pair_eq_span_subringGen {α β : E} (hβ : IsIntegral ℤ β)
    (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) {e d : ℤ} (hcop : IsCoprime e d) :
    (Ideal.span {(e : ↥(Algebra.adjoin ℤ ({α, β} : Set E))) +
      (d : ↥(Algebra.adjoin ℤ ({α, β} : Set E))) *
        (⟨α, Algebra.subset_adjoin (Set.mem_insert α {β})⟩ +
          ⟨β, Algebra.subset_adjoin (Set.mem_insert_of_mem α (Set.mem_singleton β))⟩)}).comap
      (Subalgebra.inclusion
        (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert α {β})))).toRingHom =
      Ideal.span {subringGen α (minpoly ℤ β) e d} := by
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hz)
    exact mem_span_subringGen_of_adjoin_pair_mul hβ hdisj hcop (u := u)
      (by simpa using congrArg Subtype.val hu)
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    obtain ⟨Q, hQ⟩ := exists_adjoin_pair_mul_eq_subringGen (α := α) (β := β) e d
    exact Ideal.mem_span_singleton.mpr ⟨Q, Subtype.ext (by simpa using hQ)⟩
/-- Exact principal-ideal intersection with `ℤ[α]` in `ℤ[α + β]` when `ℤ[α + β] = ℤ[α, β]`. -/
theorem comap_span_linearGen_eq_span_subringGen_of_adjoin_eq {α β : E} (hβ : IsIntegral ℤ β)
    (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) {e d : ℤ} (hcop : IsCoprime e d)
    (hadj : Algebra.adjoin ℤ ({α + β} : Set E) = Algebra.adjoin ℤ ({α, β} : Set E))
    (hsub : Algebra.adjoin ℤ ({α} : Set E) ≤ Algebra.adjoin ℤ ({α + β} : Set E)) :
    (Ideal.span {linearGen (α + β) e d}).comap (Subalgebra.inclusion hsub).toRingHom =
      Ideal.span {subringGen α (minpoly ℤ β) e d} := by
  refine le_antisymm (fun z hz ↦
    mem_span_subringGen_of_mem_span_linearGen hβ hdisj hcop ⟨_, Ideal.mem_comap.mp hz, rfl⟩) ?_
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  obtain ⟨Q, hQ⟩ := exists_adjoin_pair_mul_eq_subringGen (α := α) (β := β) e d
  exact Ideal.mem_span_singleton.mpr ⟨⟨(Q : E), hadj.symm ▸ Q.2⟩,
    Subtype.ext (by simpa [coe_linearGen] using hQ)⟩

end PrincipalIntersection

section Counterexample

private lemma minpoly_rat_and_int_sqrt {z : ℤ} (hz : 0 ≤ z) (hirr : Irrational (Real.sqrt z)) :
    IsIntegral ℤ (Real.sqrt z) ∧ minpoly ℚ (Real.sqrt z) = X ^ 2 - C (z : ℚ) ∧
      minpoly ℤ (Real.sqrt z) = X ^ 2 - C z := by
  have hdeg : (X ^ 2 - C (z : ℚ)).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := (z : ℚ))
  have hmonQ : (X ^ 2 - C (z : ℚ)).Monic := monic_X_pow_sub_C (n := 2) (z : ℚ) (by norm_num)
  have hirrQ : Irreducible (X ^ 2 - C (z : ℚ)) :=
    (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
      (Multiset.eq_zero_of_forall_notMem fun r hr ↦ hirr ⟨|r|, by
        have hr2 : (r : ℝ) ^ 2 = (z : ℝ) := by
          exact_mod_cast sub_eq_zero.mp (by simpa [IsRoot] using (mem_roots hmonQ.ne_zero).mp hr)
        rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hr2]⟩)
  have hsq : Real.sqrt z ^ 2 = (z : ℝ) := Real.sq_sqrt (by exact_mod_cast hz)
  have haevZ : aeval (Real.sqrt z) (X ^ 2 - C z) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, eq_intCast, hsq, sub_self]
  have haevQ : aeval (Real.sqrt z) (X ^ 2 - C (z : ℚ)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_intCast, hsq, sub_self]
  have hintZ :=
    isIntegral_of_monic_aeval_eq_zero (monic_X_pow_sub_C (n := 2) z (by norm_num)) haevZ
  have hminQ := (minpoly.eq_of_irreducible_of_monic hirrQ haevQ hmonQ).symm
  refine ⟨hintZ, hminQ, Polynomial.map_injective (algebraMap ℤ ℚ)
    (FaithfulSMul.algebraMap_injective ℤ ℚ) ?_⟩
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hintZ, hminQ]; simp
private lemma rat_add_mul_sqrt_two_eq_zero {u v : ℚ} (h : (u : ℝ) + (v : ℝ) * Real.sqrt 2 = 0) :
    u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hv0; refine irrational_sqrt_two ⟨-u / v, ?_⟩
    rw [Rat.cast_div, Rat.cast_neg]; symm
    exact eq_div_of_mul_eq (by exact_mod_cast hv0) (by linarith)
  exact ⟨by exact_mod_cast (by rw [hv, Rat.cast_zero, zero_mul, add_zero] at h; exact h :
    (u : ℝ) = 0), hv⟩
private lemma sqrt_five_ne_rat_add_mul_sqrt_two (p q : ℚ) :
    Real.sqrt 5 ≠ (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by
  intro hEq; have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hexp : ((p ^ 2 + 2 * q ^ 2 - 5 : ℚ) : ℝ) + ((2 * p * q : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    push_cast; linear_combination ((p : ℝ) + (q : ℝ) * Real.sqrt 2 + Real.sqrt 5) * hEq.symm -
      (q : ℝ) ^ 2 * h2sq + h5sq
  obtain ⟨_, hpq2⟩ := rat_add_mul_sqrt_two_eq_zero hexp
  rcases mul_eq_zero.mp (show p * q = 0 by linarith) with rfl | rfl
  · refine (by simpa using irrational_sqrt_natCast_iff.mpr (by norm_num : ¬ IsSquare (10 : ℕ)) :
        Irrational (Real.sqrt 10)) ⟨2 * q, ?_⟩
    have h10 : Real.sqrt 10 = Real.sqrt 5 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h10, hEq, Rat.cast_zero, zero_add, mul_assoc, ← sq, h2sq]; push_cast; ring
  · rw [Rat.cast_zero, zero_mul, add_zero] at hEq
    exact (by simpa using Nat.prime_five.irrational_sqrt : Irrational (Real.sqrt 5)) ⟨p, hEq.symm⟩
private lemma sqrt_five_notMem_adjoin_sqrt_two : Real.sqrt 5 ∉ ℚ⟮Real.sqrt 2⟯ := by
  obtain ⟨h2Z, _, _⟩ :=
    minpoly_rat_and_int_sqrt (z := 2) (by norm_num) (by simpa using irrational_sqrt_two)
  intro hmem; have h2intQ : IsIntegral ℚ (Real.sqrt 2) := by simpa using h2Z.tower_top (A := ℚ)
  have hadj : Real.sqrt 5 ∈ Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ) := by
    rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h2intQ.isAlgebraic]
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℚ, Real.sqrt 5 = (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by
    refine Algebra.adjoin_induction (p := fun x _ ↦ ∃ p q : ℚ, x = p + q * Real.sqrt 2)
      (fun x hx ↦ ⟨0, 1, by rw [Set.mem_singleton_iff.mp hx]; simp⟩) (fun r ↦ ⟨r, 0, by simp⟩)
      (fun _ _ _ _ ⟨p₁, q₁, h₁⟩ ⟨p₂, q₂, h₂⟩ ↦
        ⟨p₁ + p₂, q₁ + q₂, by rw [h₁, h₂]; push_cast; ring⟩)
      (fun _ _ _ _ ⟨p₁, q₁, h₁⟩ ⟨p₂, q₂, h₂⟩ ↦
        ⟨p₁ * p₂ + 2 * q₁ * q₂, p₁ * q₂ + q₁ * p₂, ?_⟩) hadj
    rw [h₁, h₂]; push_cast
    linear_combination (q₁ * q₂ : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  exact sqrt_five_ne_rat_add_mul_sqrt_two p q hpq

/-- Concrete biquadratic counterexample on `α = √2`, `β = √5` in `ℝ` with `e = d = 1`: all
standing hypotheses hold, yet `χ_α ∉ (1 + √2 + √5) ℤ[√2 + √5]`. -/
theorem sqrt_two_sqrt_five_not_mem_span_linearGen :
    IsIntegral ℤ (Real.sqrt 2) ∧ IsIntegral ℤ (Real.sqrt 5) ∧
      minpoly ℤ (Real.sqrt 2) = X ^ 2 - 2 ∧ minpoly ℤ (Real.sqrt 5) = X ^ 2 - 5 ∧
      ℚ⟮Real.sqrt 2⟯.LinearDisjoint ℚ⟮Real.sqrt 5⟯ ∧ IsCoprime (1 : ℤ) 1 ∧
      ¬ ∃ w ∈ (Ideal.span {linearGen (Real.sqrt 2 + Real.sqrt 5) 1 1} :
          Ideal ↥(Algebra.adjoin ℤ ({Real.sqrt 2 + Real.sqrt 5} : Set ℝ))),
        (subringGen (Real.sqrt 2) (X ^ 2 - 5) 1 1 : ℝ) = (w : ℝ) := by
  let α := Real.sqrt 2; let β := Real.sqrt 5; let θ := α + β
  obtain ⟨h2Z, h2Q, h2minZ0⟩ :=
    minpoly_rat_and_int_sqrt (z := 2) (by norm_num) (by simpa using irrational_sqrt_two)
  obtain ⟨h5Z0, h5Q, h5minZ0⟩ := minpoly_rat_and_int_sqrt (z := 5) (by norm_num)
    (by simpa using Nat.prime_five.irrational_sqrt)
  have h5Z : IsIntegral ℤ β := by simpa [β] using h5Z0
  have _ := IntermediateField.adjoin.finiteDimensional (h2Z.tower_top (A := ℚ))
  have _ := IntermediateField.adjoin.finiteDimensional (h5Z.tower_top (A := ℚ))
  have _ : FiniteDimensional ℚ ↥(ℚ⟮α⟯ ⊔ ℚ⟮β⟯) := IntermediateField.finiteDimensional_sup _ _
  have hfin2 : Module.finrank ℚ ℚ⟮α⟯ = 2 := (IntermediateField.adjoin.finrank h2Z.tower_top).trans
    (h2Q ▸ natDegree_X_pow_sub_C (n := 2) (a := (2 : ℚ)))
  have hfin5 : Module.finrank ℚ ℚ⟮β⟯ = 2 := (IntermediateField.adjoin.finrank h5Z.tower_top).trans
    ((by simpa [β] using h5Q : minpoly ℚ β = X ^ 2 - C (5 : ℚ)) ▸
      natDegree_X_pow_sub_C (n := 2) (a := (5 : ℚ)))
  have hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ := by
    rw [linearDisjoint_iff_finrank_sup, hfin2, hfin5]
    have hle4 := (IntermediateField.finrank_sup_le ℚ⟮α⟯ ℚ⟮β⟯).trans (by rw [hfin2, hfin5])
    have hmul : 2 * ℚ⟮α⟯.relfinrank (ℚ⟮α⟯ ⊔ ℚ⟮β⟯) = Module.finrank ℚ ↥(ℚ⟮α⟯ ⊔ ℚ⟮β⟯) := by
      rw [← hfin2, ← IntermediateField.relfinrank_bot_left ℚ⟮α⟯,
        ← IntermediateField.relfinrank_bot_left (ℚ⟮α⟯ ⊔ ℚ⟮β⟯)]
      exact IntermediateField.relfinrank_mul_relfinrank bot_le le_sup_left
    have hne2 : Module.finrank ℚ ↥(ℚ⟮α⟯ ⊔ ℚ⟮β⟯) ≠ 2 := fun h2eq ↦
      sqrt_five_notMem_adjoin_sqrt_two
        (IntermediateField.eq_of_le_of_finrank_eq le_sup_left (hfin2.trans h2eq.symm) ▸
          (le_sup_right : ℚ⟮β⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ β))
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮α⟯ ⊔ ℚ⟮β⟯) := Module.finrank_pos; omega
  refine ⟨h2Z, h5Z, by simpa using h2minZ0, by simpa using h5minZ0, hdisj, isCoprime_one_left, ?_⟩
  rintro ⟨w, hw, hw_eq⟩; obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hw
  have h2sq : α ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5sq : β ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let Q_mod3 : ℝ → Prop := fun x ↦ ∃ a b c d : ℤ, (3 : ℤ) ∣ (b - c) ∧
    x = (a : ℝ) + (b : ℝ) * α + (c : ℝ) * β + (d : ℝ) * (α * β)
  have hu_mod3 : Q_mod3 (u : ℝ) := by
    refine Algebra.adjoin_induction (p := fun x _ ↦ Q_mod3 x) ?_ ?_ ?_ ?_ u.2
    · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, 1, 0, dvd_zero 3, by simp; rfl⟩
    · exact fun z ↦ ⟨z, 0, 0, 0, dvd_zero 3, by simp⟩
    · rintro _ _ _ _ ⟨a₁, b₁, c₁, d₁, h₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, h₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂,
        by rw [show b₁ + b₂ - (c₁ + c₂) = (b₁ - c₁) + (b₂ - c₂) by ring]; exact dvd_add h₁ h₂,
        by push_cast; ring⟩
    · rintro _ _ _ _ ⟨a₁, b₁, c₁, d₁, ⟨k₁, hk₁⟩, rfl⟩ ⟨a₂, b₂, c₂, d₂, ⟨k₂, hk₂⟩, rfl⟩
      refine ⟨a₁ * a₂ + 2 * b₁ * b₂ + 5 * c₁ * c₂ + 10 * d₁ * d₂,
        a₁ * b₂ + b₁ * a₂ + 5 * c₁ * d₂ + 5 * d₁ * c₂,
        a₁ * c₂ + c₁ * a₂ + 2 * b₁ * d₂ + 2 * d₁ * b₂,
        a₁ * d₂ + d₁ * a₂ + b₁ * c₂ + c₁ * b₂,
        ⟨a₁ * k₂ + a₂ * k₁ - 2 * d₂ * k₁ - 2 * d₁ * k₂ + c₁ * d₂ + d₁ * c₂,
          by linear_combination (a₁ - 2 * d₁) * hk₂ + (a₂ - 2 * d₂) * hk₁⟩, ?_⟩
      push_cast; linear_combination
        ((b₁ * b₂ : ℝ) + d₁ * d₂ * β ^ 2 + (b₁ * d₂ + d₁ * b₂) * β) * h2sq +
        ((c₁ * c₂ + 2 * d₁ * d₂ : ℝ) + (c₁ * d₂ + d₁ * c₂) * α) * h5sq
  have hχ : (subringGen α (X ^ 2 - 5) 1 1 : ℝ) = (1 + θ) * (1 + α - β) := by
    rw [show (X ^ 2 - 5 : ℤ[X]) = X ^ 2 - C 5 by simp, coe_subringGen_X_sq_sub_C]
    simp only [Int.cast_one, Int.cast_ofNat, one_mul, one_pow]; dsimp [θ]; linear_combination h5sq
  have hξw : ((linearGen θ 1 1 * u : ↥(Algebra.adjoin ℤ ({θ} : Set ℝ))) : ℝ) =
      (1 + θ) * (u : ℝ) := by rw [MulMemClass.coe_mul, coe_linearGen]; simp
  have h1θ_pos : (0 : ℝ) < 1 + θ := by dsimp [θ, α, β]; positivity
  have hu_eq : 1 + α - β = (u : ℝ) := mul_left_cancel₀ h1θ_pos.ne' (by rw [← hχ, hw_eq, hξw])
  obtain ⟨a, b, c, d, hdvd3, hu_repr⟩ := hu_mod3
  let A2 := ↥(Algebra.adjoin ℤ ({α} : Set ℝ))
  let α_A : A2 := ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩
  let l₁ : ℕ → A2 := fun i ↦ if i = 0 then 1 + α_A else -1
  let l₂ : ℕ → A2 := fun i ↦
    if i = 0 then (a : A2) + (b : A2) * α_A else (c : A2) + (d : A2) * α_A
  have hdeg5 : (minpoly ℤ β).natDegree = 2 := by
    rw [show minpoly ℤ β = X ^ 2 - C 5 by simpa [β] using h5minZ0]
    exact natDegree_X_pow_sub_C (n := 2) (a := (5 : ℤ))
  have huniq := adjoin_pair_repr_range_unique h5Z hdisj (l₁ := l₁) (l₂ := l₂) (by
    rw [hdeg5, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    change (Algebra.adjoin ℤ ({α} : Set ℝ)).val (l₁ 0) * β ^ 0 +
        (Algebra.adjoin ℤ ({α} : Set ℝ)).val (l₁ 1) * β ^ 1 =
      (Algebra.adjoin ℤ ({α} : Set ℝ)).val (l₂ 0) * β ^ 0 +
        (Algebra.adjoin ℤ ({α} : Set ℝ)).val (l₂ 1) * β ^ 1
    simp only [l₁, l₂, ↓reduceIte, one_ne_zero, pow_zero, pow_one, map_add, map_one, map_neg,
      map_mul, map_intCast]
    change (1 + α) * 1 + (-1 : ℝ) * β = ((a : ℝ) + (b : ℝ) * α) * 1 + ((c : ℝ) + (d : ℝ) * α) * β
    linarith [hu_eq.trans hu_repr])
  have h0 : (((a - 1 : ℤ) : ℚ) : ℝ) + (((b - 1 : ℤ) : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    have h := congrArg (Algebra.adjoin ℤ ({α} : Set ℝ)).val (huniq 0 (by omega))
    simp only [l₁, l₂, ↓reduceIte, map_add, map_one, map_mul, map_intCast] at h
    change 1 + Real.sqrt 2 = (a : ℝ) + (b : ℝ) * Real.sqrt 2 at h; push_cast; linarith
  have h1 : (((c + 1 : ℤ) : ℚ) : ℝ) + (((d : ℤ) : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    have h := congrArg (Algebra.adjoin ℤ ({α} : Set ℝ)).val (huniq 1 (by omega))
    simp only [l₁, l₂, one_ne_zero, ↓reduceIte, map_neg, map_one, map_add, map_mul,
      map_intCast] at h
    change (-1 : ℝ) = (c : ℝ) + (d : ℝ) * Real.sqrt 2 at h; push_cast; linarith
  have hb0 : b - 1 = 0 := by exact_mod_cast (rat_add_mul_sqrt_two_eq_zero h0).2
  have hc0 : c + 1 = 0 := by exact_mod_cast (rat_add_mul_sqrt_two_eq_zero h1).1
  omega
/-- Negation of the unguarded universal monogenic intersection inclusion `(⊇)` in `ℤ[α + β]`. -/
theorem not_forall_subringGen_mem_span_linearGen :
    ¬ ∀ (α β : ℝ) (e d : ℤ),
      IsIntegral ℤ α → IsIntegral ℤ β → ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯ → IsCoprime e d →
      ∃ w ∈ (Ideal.span {linearGen (α + β) e d} :
          Ideal ↥(Algebra.adjoin ℤ ({α + β} : Set ℝ))),
        (subringGen α (minpoly ℤ β) e d : ℝ) = (w : ℝ) := by
  intro hall
  obtain ⟨h2, h5, _, h5min, hdisj, hcop, hnot⟩ := sqrt_two_sqrt_five_not_mem_span_linearGen
  exact hnot (h5min ▸ hall (Real.sqrt 2) (Real.sqrt 5) 1 1 h2 h5 hdisj hcop)

end Counterexample

section Norms

/-- Split-root product formula for `subringGen α g e d` over a splitting extension `L / E`. -/
theorem subringGen_eq_prod_of_split {E L : Type*} [Field E] [Field L] [Algebra E L]
    (α : E) {g : ℤ[X]} (e d : ℤ) {β_root : Fin g.natDegree → L}
    (hg : g.map (algebraMap ℤ L) = ∏ j : Fin g.natDegree, (X - C (β_root j))) :
    algebraMap E L (subringGen α g e d : E) =
      ∏ j : Fin g.natDegree, (algebraMap E L ((e : E) + (d : E) * α) + (d : L) * β_root j) := by
  let Ω_L : L := algebraMap E L ((e : E) + (d : E) * α)
  have hΩ_L : Ω_L = (e : L) + (d : L) * algebraMap E L α := by simp [Ω_L]
  have hmap_sub : algebraMap E L (subringGen α g e d : E) =
      aeval (algebraMap E L α) (chiPoly g e d) := by
    rw [coe_subringGen, map_sum, aeval_chiPoly]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  by_cases hd0 : (d : L) = 0
  · rw [hmap_sub, aeval_chiPoly, Finset.sum_eq_single 0
      (fun _ _ hi0 ↦ by rw [hd0, neg_zero, zero_pow hi0, zero_mul, zero_mul]) (by simp)]
    have hmon : (g.map (algebraMap ℤ L)).Monic :=
      hg ▸ monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (β_root j)
    have hdeg : (g.map (algebraMap ℤ L)).natDegree = g.natDegree := by
      rw [hg, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (β_root j)]; simp
    have h1 : (g.map (algebraMap ℤ L)).coeff g.natDegree = 1 := hdeg ▸ hmon.leadingCoeff
    have hlead : (g.coeff g.natDegree : L) = 1 := by simpa [coeff_map] using h1
    rw [← hΩ_L, Nat.sub_zero, pow_zero, one_mul, hlead, mul_one,
      show ∏ j : Fin g.natDegree, (Ω_L + (d : L) * β_root j) = Ω_L ^ g.natDegree by simp [hd0]]
  · let y : L := -Ω_L / (d : L)
    have hy : (-d : L) * y = (e : L) + (d : L) * algebraMap E L α := by
      rw [← hΩ_L]; dsimp [y]; field_simp [hd0]
    have haev_g : aeval y g = ∏ j : Fin g.natDegree, (y - β_root j) := by
      rw [← eval_map_algebraMap, hg, eval_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
    rw [hmap_sub, aeval_chiPoly_of_neg_mul_eq g e d hy, haev_g,
      show (-d : L) ^ g.natDegree = ∏ _j : Fin g.natDegree, (-d : L) by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by dsimp [y]; field_simp [hd0]; ring

variable {E : Type*} [Field E] [CharZero E]

/-- Relative norm formula `N_{ℚ(α + β) / ℚ(α)}(e + d(α + β)) = χ_α`. -/
theorem norm_rel_linearGen_eq_subringGen {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β)
    (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) (e d : ℤ) (hsub : ℚ⟮α⟯ ≤ ℚ⟮α + β⟯) :
    Algebra.norm ℚ⟮α⟯
      (⟨(linearGen (α + β) e d : E), (IntermediateField.mem_extendScalars hsub).mpr
        (coe_mem_intermediateField_adjoin (α + β) (linearGen (α + β) e d))⟩ :
        ↥(IntermediateField.extendScalars hsub)) =
      ⟨(subringGen α (minpoly ℤ β) e d : E),
        coe_mem_intermediateField_adjoin α (subringGen α (minpoly ℤ β) e d)⟩ := by
  classical
  let K : IntermediateField ℚ E := ℚ⟮α⟯; let L : IntermediateField K E := .extendScalars hsub
  have hαQ : IsIntegral ℚ α := hα.tower_top; have hβQ : IsIntegral ℚ β := hβ.tower_top
  have hβK : IsIntegral K β := hβ.tower_top
  have hsup : ℚ⟮α⟯ ⊔ ℚ⟮β⟯ = ℚ⟮α + β⟯ :=
    adjoin_sup_adjoin_eq_adjoin_add hαQ.isAlgebraic hβQ.isAlgebraic hdisj
  have hLKβ : L = K⟮β⟯ := le_antisymm
    (by rw [IntermediateField.extendScalars_le_iff, IntermediateField.adjoin_simple_le_iff,
          IntermediateField.mem_restrictScalars]
        exact add_mem (K⟮β⟯.algebraMap_mem ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩)
          (IntermediateField.mem_adjoin_simple_self K β))
    (by rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_extendScalars, ← hsup]
        exact (le_sup_right : ℚ⟮β⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ β))
  let e_L : L ≃ₐ[K] K⟮β⟯ := IntermediateField.equivOfEq hLKβ
  let g := minpoly ℤ β; let m := g.natDegree; have hg_monic : g.Monic := minpoly.monic hβ
  have _ := IntermediateField.adjoin.finiteDimensional hαQ
  have _ := IntermediateField.adjoin.finiteDimensional hβQ
  have _ := IntermediateField.adjoin.finiteDimensional hβK
  have _ : FiniteDimensional K L := FiniteDimensional.of_injective e_L.toLinearMap e_L.injective
  have hfin_KL : Module.finrank K K⟮β⟯ = m := by
    let e_LM :=
      IntermediateField.equivOfEq (IntermediateField.extendScalars_restrictScalars hsub)
    have hfin_M : Module.finrank ℚ ℚ⟮α + β⟯ = Module.finrank ℚ K * m := by
      rw [← hsup, hdisj.finrank_sup, IntermediateField.adjoin.finrank hβQ,
        minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ, hg_monic.natDegree_map]
    exact e_L.symm.toLinearEquiv.finrank_eq.trans (Nat.eq_of_mul_eq_mul_left Module.finrank_pos
      ((Module.finrank_mul_finrank ℚ K L).trans (e_LM.toLinearEquiv.finrank_eq.trans hfin_M)))
  have hminK : minpoly K β = g.map (algebraMap ℤ K) :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβK) (hg_monic.map _)
      (minpoly.dvd K β (by rw [aeval_map_algebraMap]; exact minpoly.aeval ℤ β))
      (by rw [← IntermediateField.adjoin.finrank hβK, hfin_KL, hg_monic.natDegree_map])).symm
  let pb := IntermediateField.adjoin.powerBasis hβK
  have hgenE : (pb.gen : E) = β := by rw [IntermediateField.adjoin.powerBasis_gen hβK]; rfl
  have hmin_pb : minpoly K pb.gen = minpoly K β := (minpoly.eq_of_irreducible_of_monic
    (minpoly.irreducible hβK) (K⟮β⟯.val.injective (by
      change K⟮β⟯.val (aeval pb.gen (minpoly K β)) = K⟮β⟯.val 0
      rw [map_zero, ← aeval_algHom_apply K⟮β⟯.val pb.gen (minpoly K β),
        show K⟮β⟯.val pb.gen = β from hgenE, minpoly.aeval])) (minpoly.monic hβK)).symm
  let ξ_L : L := ⟨(linearGen (α + β) e d : E), (IntermediateField.mem_extendScalars hsub).mpr
    (coe_mem_intermediateField_adjoin (α + β) (linearGen (α + β) e d))⟩
  let α_K : K := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩; let Ω_K : K := e + d * α_K
  have hξ_eq : e_L ξ_L = algebraMap K K⟮β⟯ Ω_K + (d : K⟮β⟯) * pb.gen := Subtype.ext (by
    change (linearGen (α + β) e d : E) = K⟮β⟯.val (algebraMap K K⟮β⟯ Ω_K + (d : K⟮β⟯) * pb.gen)
    rw [coe_linearGen, map_add, map_mul, map_intCast, show K⟮β⟯.val (algebraMap K K⟮β⟯ Ω_K) =
      (e : E) + (d : E) * α by change (Ω_K : E) = _; simp [Ω_K, α_K],
      show K⟮β⟯.val pb.gen = β from hgenE]; ring)
  let Ω_alg := AlgebraicClosure K; apply RingHom.injective (algebraMap K Ω_alg)
  rw [← Algebra.norm_eq_of_algEquiv e_L ξ_L,
    Algebra.norm_eq_prod_embeddings (K := K) (L := K⟮β⟯) (E := Ω_alg) (e_L ξ_L)]
  let p_Ω : Ω_alg[X] := g.map (algebraMap ℤ Ω_alg)
  have hp_map : p_Ω = (minpoly K β).map (algebraMap K Ω_alg) := by
    rw [hminK, Polynomial.map_map]; congr 1
  have hp_monic : p_Ω.Monic := hg_monic.map _; have hp_splits : p_Ω.Splits := IsAlgClosed.splits _
  let S : Finset Ω_alg := p_Ω.roots.toFinset
  have hS_val : S.val = p_Ω.roots := (Multiset.toFinset_val _).trans
    (Multiset.dedup_eq_self.mpr (nodup_roots (hp_map ▸ (minpoly.irreducible hβK).separable.map)))
  have hS_card : Fintype.card ↥S = m := by
    rw [Fintype.card_coe, Finset.card_def, hS_val, ← hp_splits.natDegree_eq_card_roots,
      hg_monic.natDegree_map]
  let eqv : Fin m ≃ ↥S := (Fintype.equivFinOfCardEq hS_card).symm
  have hp_prod : p_Ω = ∏ j : Fin m, (X - C (eqv j).1) := by
    rw [hp_splits.eq_prod_roots_of_monic hp_monic,
      show (p_Ω.roots.map (X - C ·)).prod = ∏ r ∈ S, (X - C r) by
        rw [Finset.prod_eq_multiset_prod, hS_val], ← Finset.prod_coe_sort S (fun r ↦ X - C r)]
    exact (Equiv.prod_comp eqv (fun r : ↥S ↦ X - C r.1)).symm
  have hmem_S_iff : ∀ y : Ω_alg, aeval y (minpoly K pb.gen) = 0 ↔ y ∈ S := fun y ↦ by
    rw [hmin_pb, Multiset.mem_toFinset, mem_roots hp_monic.ne_zero, IsRoot, hp_map,
      eval_map_algebraMap]
  let embEquiv : (K⟮β⟯ →ₐ[K] Ω_alg) ≃ Fin m :=
    pb.liftEquiv.trans ((Equiv.subtypeEquivRight hmem_S_iff).trans eqv.symm)
  have hprod_emb : (∏ σ : K⟮β⟯ →ₐ[K] Ω_alg, σ (e_L ξ_L)) =
      ∏ j : Fin m, (algebraMap K Ω_alg Ω_K + (d : Ω_alg) * (eqv j).1) := by
    rw [← Equiv.prod_comp embEquiv.symm]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    let σ := embEquiv.symm j
    have h3 : eqv (embEquiv σ) = ⟨(pb.liftEquiv σ).1, (hmem_S_iff _).mp (pb.liftEquiv σ).2⟩ := by
      simp [embEquiv]; rfl
    rw [embEquiv.apply_symm_apply j] at h3
    rw [show embEquiv.symm j = σ from rfl, hξ_eq, map_add, AlgHom.commutes, map_mul, map_intCast,
      (PowerBasis.liftEquiv_apply_coe pb σ).symm.trans (congrArg Subtype.val h3).symm]
  have hχ_K : (⟨(subringGen α g e d : E),
      coe_mem_intermediateField_adjoin α (subringGen α g e d)⟩ : K) =
      (subringGen α_K g e d : K) := Subtype.ext (by
    change (subringGen α g e d : E) = K.val (subringGen α_K g e d : K)
    rw [coe_subringGen, coe_subringGen, map_sum K.val]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [α_K])
  rw [hprod_emb, hχ_K]; exact (subringGen_eq_prod_of_split α_K e d hp_prod).symm
private lemma norm_rat_linearGen_eq_left {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β)
    (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) (e d : ℤ) :
    Algebra.norm ℚ (⟨(linearGen (α + β) e d : E),
      coe_mem_intermediateField_adjoin (α + β) (linearGen (α + β) e d)⟩ : ℚ⟮α + β⟯) =
      Algebra.norm ℚ (⟨(subringGen α (minpoly ℤ β) e d : E),
        coe_mem_intermediateField_adjoin α (subringGen α (minpoly ℤ β) e d)⟩ : ℚ⟮α⟯) := by
  have hsub : ℚ⟮α⟯ ≤ ℚ⟮α + β⟯ :=
    adjoin_sup_adjoin_eq_adjoin_add (hα.tower_top (A := ℚ)).isAlgebraic
      (hβ.tower_top (A := ℚ)).isAlgebraic hdisj ▸ le_sup_left
  let e_rel : ↥(IntermediateField.extendScalars hsub) ≃ₐ[ℚ] ℚ⟮α + β⟯ :=
    IntermediateField.equivOfEq (IntermediateField.extendScalars_restrictScalars hsub)
  let ξ_rel : ↥(IntermediateField.extendScalars hsub) := ⟨(linearGen (α + β) e d : E),
    (IntermediateField.mem_extendScalars hsub).mpr
      (coe_mem_intermediateField_adjoin (α + β) (linearGen (α + β) e d))⟩
  rw [show (⟨(linearGen (α + β) e d : E), _⟩ : ℚ⟮α + β⟯) = e_rel ξ_rel from rfl,
    Algebra.norm_eq_of_algEquiv e_rel ξ_rel,
    ← Algebra.norm_norm (R := ℚ) (S := ↥ℚ⟮α⟯) (a := ξ_rel),
    norm_rel_linearGen_eq_subringGen hα hβ hdisj e d hsub]
/-- Rational norm equality for linearly disjoint number fields `ℚ(α)` and `ℚ(β)`:
`N_{ℚ(α + β) / ℚ}(ξ) = N_{ℚ(α) / ℚ}(χ_α) = N_{ℚ(β) / ℚ}(χ_β)` for all `e, d : ℤ`. -/
theorem norm_rat_linearGen_eq_norm_subringGen {α β : E} (hα : IsIntegral ℤ α)
    (hβ : IsIntegral ℤ β) (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯) (e d : ℤ) :
    Algebra.norm ℚ (⟨(linearGen (α + β) e d : E),
        coe_mem_intermediateField_adjoin (α + β) (linearGen (α + β) e d)⟩ : ℚ⟮α + β⟯) =
      Algebra.norm ℚ (⟨(subringGen α (minpoly ℤ β) e d : E),
        coe_mem_intermediateField_adjoin α (subringGen α (minpoly ℤ β) e d)⟩ : ℚ⟮α⟯) ∧
    Algebra.norm ℚ (⟨(linearGen (α + β) e d : E),
        coe_mem_intermediateField_adjoin (α + β) (linearGen (α + β) e d)⟩ : ℚ⟮α + β⟯) =
      Algebra.norm ℚ (⟨(subringGen β (minpoly ℤ α) e d : E),
        coe_mem_intermediateField_adjoin β (subringGen β (minpoly ℤ α) e d)⟩ : ℚ⟮β⟯) := by
  refine ⟨norm_rat_linearGen_eq_left hα hβ hdisj e d, ?_⟩
  let e_comm : ℚ⟮α + β⟯ ≃ₐ[ℚ] ℚ⟮β + α⟯ := IntermediateField.equivOfEq (by rw [add_comm])
  let ξ_ab : ℚ⟮α + β⟯ := ⟨(linearGen (α + β) e d : E),
    coe_mem_intermediateField_adjoin (α + β) (linearGen (α + β) e d)⟩
  have he_comm : e_comm ξ_ab = ⟨(linearGen (β + α) e d : E),
      coe_mem_intermediateField_adjoin (β + α) (linearGen (β + α) e d)⟩ := Subtype.ext (by
    change (linearGen (α + β) e d : E) = (linearGen (β + α) e d : E); simp [add_comm])
  rw [← Algebra.norm_eq_of_algEquiv e_comm ξ_ab, he_comm]
  exact norm_rat_linearGen_eq_left hβ hα hdisj.symm e d

end Norms
end Papers.arxiv_2111_04660
end
