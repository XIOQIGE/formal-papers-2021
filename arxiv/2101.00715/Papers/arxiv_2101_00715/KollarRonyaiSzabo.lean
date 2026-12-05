module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmin Pohoata, Dmitriy Zakharov, "Norm
   hypergraphs", arXiv:2101.00715, https://arxiv.org/abs/2101.00715. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The Kollár–Rónyai–Szabó polynomial system bound

This file formalizes the Kollár–Rónyai–Szabó bound on the number of common solutions of a
factored system of multivariate polynomial equations over an arbitrary field, proved under standard
Lean axioms. Given field elements $a_{ij}, b_i \in \mathbb{F}$ ($1 \le i, j \le s$)
with columnwise distinct shifts ($a_{ij} \neq a_{i'j}$ for $i \neq i'$), the system
$\prod_{j=1}^s (x_j - a_{ij}) = b_i$ ($1 \le i \le s$) has at most $s!$ solutions in
$\mathbb{F}^s$.

## Main declarations

* `Papers.arxiv_2101_00715.krsSolutionSet`: the solution set in `Fin s → F` of the
  system `∀ i, ∏ j, (x j - a i j) = b i`.
* `Papers.arxiv_2101_00715.card_solutions_krs_le_factorial`: any finite set of solutions to
  `∀ i, ∏ j, (x j - a i j) = b i` under columnwise distinctness has cardinality at most `s!`.
* `Papers.arxiv_2101_00715.finite_krsSolutionSet`: `krsSolutionSet a b` is finite when each
  column of `a` has pairwise distinct entries.
* `Papers.arxiv_2101_00715.ncard_krsSolutionSet_le_factorial`: `(krsSolutionSet a b).ncard`
  is at most `s!`.
* `Papers.arxiv_2101_00715.card_solutions_krs_rect_le_factorial`: rectangular index-type
  version over `ι` equations in `κ` variables when `Fintype.card κ ≤ Fintype.card ι`.
* `Papers.arxiv_2101_00715.ncard_krsSolutionSet_diagonal_eq_factorial`: sharpness witness
  over `ℚ` achieving `s!` solutions when `a i j = i` and `b i = 0`.

## Source correspondence

* Section 2, Lemma 1 in `main.tex` (lines 119–129),
  originally proved by Kollár, Rónyai, and Szabó (1996).
-/

public section

namespace Papers.arxiv_2101_00715

open scoped Finset

/-- The set of solutions `x : Fin s → F` to the factored polynomial system
`∀ i : Fin s, (∏ j : Fin s, (x j - a i j)) = b i`. -/
def krsSolutionSet {F : Type*} [Field F] {s : ℕ} (a : Fin s → Fin s → F) (b : Fin s → F) :
    Set (Fin s → F) :=
  {x : Fin s → F | ∀ i : Fin s, (∏ j : Fin s, (x j - a i j)) = b i}

/-- Unfolding equation for `krsSolutionSet`. -/
lemma krsSolutionSet_def {F : Type*} [Field F] {s : ℕ} (a : Fin s → Fin s → F)
    (b : Fin s → F) :
    krsSolutionSet a b = {x : Fin s → F | ∀ i : Fin s, (∏ j : Fin s, (x j - a i j)) = b i} := by
  rfl

/-- Membership in `krsSolutionSet a b` holds if and only if all `s` factored equations hold. -/
@[simp, grind =]
lemma mem_krsSolutionSet_iff {F : Type*} [Field F] {s : ℕ} {a : Fin s → Fin s → F}
    {b : Fin s → F} {x : Fin s → F} :
    x ∈ krsSolutionSet a b ↔ ∀ i : Fin s, (∏ j : Fin s, (x j - a i j)) = b i := by
  rfl

/-! ### Step A: Module finiteness via bihomogeneous Nullstellensatz -/

private noncomputable def krsPoly {K : Type*} [CommRing K] {s : ℕ}
    (a : Fin s → Fin s → K) (i : Fin s) : MvPolynomial (Fin s) K :=
  ∏ j : Fin s, (MvPolynomial.X j - MvPolynomial.C (a i j))

private noncomputable def krsSubalgebra {K : Type*} [CommRing K] {s : ℕ}
    (a : Fin s → Fin s → K) : Subalgebra K (MvPolynomial (Fin s) K) :=
  (MvPolynomial.aeval (krsPoly a)).range

private noncomputable def krsHomPoly {K : Type*} [CommRing K] {s : ℕ}
    (a : Fin s → Fin s → K) (i : Fin s) : MvPolynomial (Fin s ⊕ Fin s) K :=
  ∏ j : Fin s,
    (MvPolynomial.X (Sum.inl j) - MvPolynomial.C (a i j) * MvPolynomial.X (Sum.inr j))

private noncomputable def krsYProd {K : Type*} [CommRing K] (s : ℕ) :
    MvPolynomial (Fin s ⊕ Fin s) K :=
  ∏ j : Fin s, MvPolynomial.X (Sum.inr j)

private noncomputable def krsHomIdeal {K : Type*} [CommRing K] {s : ℕ}
    (a : Fin s → Fin s → K) : Ideal (MvPolynomial (Fin s ⊕ Fin s) K) :=
  Ideal.span (Set.range (krsHomPoly a) ∪ {krsYProd s})

private noncomputable def krsBoolMonomial {K : Type*} [CommRing K] {s : ℕ}
    (ε : Fin s → Bool) : MvPolynomial (Fin s ⊕ Fin s) K :=
  ∏ j : Fin s, if ε j then MvPolynomial.X (Sum.inl j) else MvPolynomial.X (Sum.inr j)

private lemma exists_common_zero_of_mem_zeroLocus_krsHomIdeal
    {K : Type*} [Field K] {s : ℕ} (a : Fin s → Fin s → K)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j)
    {z : Fin s ⊕ Fin s → K} (hz : z ∈ MvPolynomial.zeroLocus K (krsHomIdeal a)) :
    ∃ j : Fin s, z (Sum.inl j) = 0 ∧ z (Sum.inr j) = 0 := by
  by_contra! hno
  rw [krsHomIdeal, MvPolynomial.zeroLocus_span] at hz
  have hy0 : (MvPolynomial.aeval z) (krsYProd s) = 0 :=
    hz (krsYProd s) (Set.mem_union_right _ (Set.mem_singleton _))
  simp only [krsYProd, map_prod, MvPolynomial.aeval_X, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and] at hy0
  obtain ⟨j₀, hj₀⟩ := hy0
  classical
  let U : Finset (Fin s) := Finset.univ.filter fun j ↦ z (Sum.inr j) ≠ 0
  have hU_lt : U.card < s := by
    have hj₀_not : j₀ ∉ U := by simp [U, hj₀]
    have hss : U ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun hU ↦ hj₀_not (hU.symm ▸ Finset.mem_univ j₀)
    simpa using Finset.card_lt_card hss
  have hex : ∀ i : Fin s, ∃ j : U, a i j.1 = z (Sum.inl j.1) / z (Sum.inr j.1) := by
    intro i
    have hi : (MvPolynomial.aeval z) (krsHomPoly a i) = 0 :=
      hz (krsHomPoly a i) (Set.mem_union_left _ ⟨i, rfl⟩)
    simp only [krsHomPoly, map_prod, map_sub, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero] at hi
    obtain ⟨j, hj⟩ := hi
    by_cases hzj : z (Sum.inr j) = 0
    · rw [hzj, mul_zero] at hj
      exact absurd hzj (hno j hj)
    · refine ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩⟩, ?_⟩
      rw [hj, mul_div_cancel_right₀ _ hzj]
  choose f hf using hex
  have hcard : Fintype.card U < Fintype.card (Fin s) := by simpa using hU_lt
  obtain ⟨i, i', hii', hff⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  exact ha i i' (f i).1 hii' (by rw [hf i, hff, ← hf i'])

private lemma exists_pow_krsBoolMonomial_mem
    {K : Type*} [Field K] [IsAlgClosed K] {s : ℕ} (a : Fin s → Fin s → K)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) (ε : Fin s → Bool) :
    ∃ n : ℕ, (krsBoolMonomial (K := K) ε) ^ n ∈ krsHomIdeal a := by
  have hmem : krsBoolMonomial (K := K) ε ∈
      MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K (krsHomIdeal a)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    obtain ⟨j, hzl, hzr⟩ := exists_common_zero_of_mem_zeroLocus_krsHomIdeal a ha hz
    simp only [krsBoolMonomial, map_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    exact ⟨j, by cases ε j <;> simp [hzl, hzr]⟩
  rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, Ideal.mem_radical_iff] at hmem

private lemma monomial_eq_prod_krsBoolMonomial
    {K : Type*} [CommRing K] {s N : ℕ} (d : Fin s ⊕ Fin s →₀ ℕ)
    (hd : ∀ j : Fin s, d (Sum.inl j) + d (Sum.inr j) = N) :
    MvPolynomial.monomial d (1 : K) =
      ∏ r : Fin N, krsBoolMonomial (fun j ↦ decide (r.1 < d (Sum.inl j))) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _),
    Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  simp only [krsBoolMonomial]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  classical
  have hdj := hd j
  have hle : d (Sum.inl j) ≤ N := by omega
  let S_lt := Finset.univ.filter (fun r : Fin N ↦ r.1 < d (Sum.inl j))
  let S_ge := Finset.univ.filter (fun r : Fin N ↦ ¬ r.1 < d (Sum.inl j))
  have hpart : (Finset.univ : Finset (Fin N)) = S_lt ∪ S_ge := by
    ext r
    simp only [S_lt, S_ge, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    exact em _
  have hdisj : Disjoint S_lt S_ge := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hc1 : S_lt.card = d (Sum.inl j) := by
    have himg : S_lt = Finset.univ.map (Fin.castLEEmb hle) := by
      ext r
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩
    rw [himg, Finset.card_map, Finset.card_fin]
  have hc2 : S_ge.card = d (Sum.inr j) := by
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [← hpart, Finset.card_fin, hc1] at hcu
    omega
  conv_rhs => rw [hpart, Finset.prod_union hdisj]
  congr 1
  · conv_lhs => rw [← hc1]
    exact (Finset.prod_eq_pow_card fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]).symm
  · conv_lhs => rw [← hc2]
    exact (Finset.prod_eq_pow_card fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]).symm

private lemma exists_multideg_monomials_mem_krsHomIdeal
    {K : Type*} [Field K] [IsAlgClosed K] {s : ℕ} (a : Fin s → Fin s → K)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ d : Fin s ⊕ Fin s →₀ ℕ,
      (∀ j : Fin s, d (Sum.inl j) + d (Sum.inr j) = N) →
      MvPolynomial.monomial d (1 : K) ∈ krsHomIdeal a := by
  classical
  choose n hn using exists_pow_krsBoolMonomial_mem a ha
  let M_max := (Finset.univ : Finset (Fin s → Bool)).sup n
  let N := 2 ^ s * M_max + 1
  refine ⟨N, Nat.le_add_left 1 _, fun d hd ↦ ?_⟩
  rw [monomial_eq_prod_krsBoolMonomial d hd]
  let g : Fin N → (Fin s → Bool) := fun r j ↦ decide (r.1 < d (Sum.inl j))
  have hcard_lt : (Finset.univ : Finset (Fin s → Bool)).card * M_max <
      (Finset.univ : Finset (Fin N)).card := by
    simp [N]
  obtain ⟨ε₀, _, hlt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := g) (fun _ _ ↦ Finset.mem_univ _) hcard_lt
  let F₀ := (Finset.univ : Finset (Fin N)).filter (fun r ↦ g r = ε₀)
  have hpart : (Finset.univ : Finset (Fin N)) = F₀ ∪ (Finset.univ \ F₀) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ F₀)).symm
  rw [hpart, Finset.prod_union Finset.disjoint_sdiff]
  refine Ideal.mul_mem_right _ _ ?_
  have hcongr : ∀ r ∈ F₀, krsBoolMonomial (K := K) (g r) = krsBoolMonomial ε₀ := by
    intro r hr
    simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [hr]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  have hn_le : n ε₀ ≤ F₀.card := by
    have hsup : n ε₀ ≤ M_max := Finset.le_sup (Finset.mem_univ ε₀)
    have hF₀ : M_max < F₀.card := hlt
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn_le
  rw [hk, pow_add]
  exact Ideal.mul_mem_right _ _ (hn ε₀)

private noncomputable def krsMultidegWeight (s : ℕ) : Fin s ⊕ Fin s → Fin s → ℕ :=
  Sum.elim (fun j ↦ Pi.single j 1) (fun j ↦ Pi.single j 1)

private lemma weight_krsMultidegWeight_eq {s : ℕ} (d : Fin s ⊕ Fin s →₀ ℕ) (j : Fin s) :
    Finsupp.weight (krsMultidegWeight s) d j = d (Sum.inl j) + d (Sum.inr j) := by
  have hw : Finsupp.weight (krsMultidegWeight s) d =
      ∑ v : Fin s ⊕ Fin s, d v • krsMultidegWeight s v := by
    rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset d (Finset.subset_univ d.support)
      (fun v c ↦ c • krsMultidegWeight s v) (fun v _ ↦ zero_smul _ _)]
  rw [hw, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  simp [krsMultidegWeight, Pi.single_apply]

private lemma isWeightedHomogeneous_krsHomPoly {K : Type*} [CommRing K] {s : ℕ}
    (a : Fin s → Fin s → K) (i : Fin s) :
    (krsHomPoly a i).IsWeightedHomogeneous (krsMultidegWeight s) (fun _ ↦ 1) := by
  have h1 : (fun _ : Fin s ↦ (1 : ℕ)) = ∑ j : Fin s, Pi.single j 1 := by
    ext k
    simp [Pi.single_apply]
  rw [h1, krsHomPoly]
  refine MvPolynomial.IsWeightedHomogeneous.prod Finset.univ _ _ fun j _ ↦ ?_
  refine MvPolynomial.IsWeightedHomogeneous.sub ?_ ?_
  · simpa [krsMultidegWeight] using
      MvPolynomial.isWeightedHomogeneous_X K (krsMultidegWeight s) (Sum.inl j)
  · exact MvPolynomial.IsWeightedHomogeneous.C_mul
      (by simpa [krsMultidegWeight] using
        MvPolynomial.isWeightedHomogeneous_X K (krsMultidegWeight s) (Sum.inr j))
      (a i j)

private lemma isWeightedHomogeneous_krsYProd {K : Type*} [CommRing K] (s : ℕ) :
    (krsYProd (K := K) s).IsWeightedHomogeneous (krsMultidegWeight s) (fun _ ↦ 1) := by
  have h1 : (fun _ : Fin s ↦ (1 : ℕ)) = ∑ j : Fin s, Pi.single j 1 := by
    ext k
    simp [Pi.single_apply]
  rw [h1, krsYProd]
  refine MvPolynomial.IsWeightedHomogeneous.prod Finset.univ _ _ fun j _ ↦ ?_
  simpa [krsMultidegWeight] using
    MvPolynomial.isWeightedHomogeneous_X K (krsMultidegWeight s) (Sum.inr j)

private lemma weightedHomogeneousComponent_mul_ones
    {K : Type*} [CommRing K] {s : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (Q G : MvPolynomial (Fin s ⊕ Fin s) K)
    (hG : G.IsWeightedHomogeneous (krsMultidegWeight s) (fun _ ↦ 1)) :
    MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s) (fun _ ↦ m) (Q * G) =
      MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s) (fun _ ↦ m - 1) Q * G := by
  classical
  have hdecomp := (MvPolynomial.sum_weightedHomogeneousComponent (krsMultidegWeight s) Q).symm
  conv_lhs => rw [hdecomp]
  rw [finsum_eq_sum _ (MvPolynomial.weightedHomogeneousComponent_finsupp Q), Finset.sum_mul,
    map_sum]
  have hterm : ∀ u : Fin s → ℕ,
      MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s) (fun _ ↦ m)
        (MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s) u Q * G) =
      if u = (fun _ ↦ m - 1) then
        MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s) (fun _ ↦ m - 1) Q * G
      else 0 := by
    intro u
    have huG : (MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s) u Q * G) ∈
        MvPolynomial.weightedHomogeneousSubmodule K (krsMultidegWeight s) (u + fun _ ↦ 1) :=
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous u Q).mul hG
    rw [MvPolynomial.weightedHomogeneousComponent_of_mem huG]
    have heq : ((fun _ : Fin s ↦ m) = u + fun _ ↦ 1) ↔ u = fun _ ↦ m - 1 := by
      simp only [funext_iff, Pi.add_apply]
      refine forall_congr' fun j ↦ ?_
      omega
    by_cases hu : u = fun _ ↦ m - 1
    · have hu' : (fun _ : Fin s ↦ m) = u + fun _ ↦ 1 := heq.mpr hu
      rw [ite_eq_left hu', ite_eq_left hu, hu]
    · have hu' : (fun _ : Fin s ↦ m) ≠ u + fun _ ↦ 1 := mt heq.mp hu
      rw [ite_eq_right hu', ite_eq_right hu]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have hz : MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s)
        (fun _ ↦ m - 1) Q = 0 := by
      by_contra hne
      exact hmem ((Set.Finite.mem_toFinset _).mpr hne)
    rw [hz, zero_mul]

private noncomputable def krsBoxSubmodule {K : Type*} [CommRing K] (s M : ℕ) :
    Submodule K (MvPolynomial (Fin s) K) :=
  Submodule.span K {p | ∃ d : Fin s →₀ ℕ, (∀ j, d j ≤ M) ∧ p = MvPolynomial.monomial d 1}

private lemma monomial_mem_krsBoxSubmodule {K : Type*} [CommRing K] {s M : ℕ}
    (d : Fin s →₀ ℕ) (r : K) (hd : ∀ j, d j ≤ M) :
    MvPolynomial.monomial d r ∈ krsBoxSubmodule (K := K) s M := by
  have hr : MvPolynomial.monomial d r = r • MvPolynomial.monomial d (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hr]
  exact Submodule.smul_mem _ r (Submodule.subset_span ⟨d, hd, rfl⟩)

private lemma dehomogenize_weightedHomogeneous_mem_krsBoxSubmodule
    {K : Type*} [CommRing K] {s M : ℕ} (f : MvPolynomial (Fin s ⊕ Fin s) K)
    (hf : f.IsWeightedHomogeneous (krsMultidegWeight s) (fun _ ↦ M)) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ (1 : MvPolynomial (Fin s) K))) f ∈
      krsBoxSubmodule (K := K) s M := by
  refine MvPolynomial.IsWeightedHomogeneous.induction_on
    (motive := fun p _ ↦
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ (1 : MvPolynomial (Fin s) K))) p ∈
        krsBoxSubmodule (K := K) s M)
    (by rw [map_zero]; exact zero_mem _)
    (fun p q _ _ hp hq ↦ by rw [map_add]; exact add_mem hp hq)
    (fun d r hr ↦ ?_) hf
  rw [MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, mul_one,
    Algebra.algebraMap_eq_smul_one]
  let d_inl : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ d (Sum.inl j))
  have hd_inl : ∀ j, d_inl j = d (Sum.inl j) := fun j ↦
    congr_fun (Finsupp.coe_equivFunOnFinite_symm _) j
  have hprod : (∏ x : Fin s, (MvPolynomial.X x : MvPolynomial (Fin s) K) ^ d (Sum.inl x)) =
      MvPolynomial.monomial d_inl 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset d_inl (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hd_inl]
  rw [hprod, ← MvPolynomial.C_eq_smul_one, MvPolynomial.C_mul_monomial, mul_one]
  refine monomial_mem_krsBoxSubmodule d_inl r fun j ↦ ?_
  have hj := congr_fun hr j
  rw [weight_krsMultidegWeight_eq] at hj
  rw [hd_inl j]
  omega

private lemma box_step_reduction
    {K : Type*} [Field K] [IsAlgClosed K] {s : ℕ} (a : Fin s → Fin s → K)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ e : Fin s →₀ ℕ, (∀ j, e j ≤ N) →
      ∃ q : Fin s → MvPolynomial (Fin s) K, ∃ q₀ : MvPolynomial (Fin s) K,
        (∀ i, q i ∈ krsBoxSubmodule (K := K) s (N - 1)) ∧
        q₀ ∈ krsBoxSubmodule (K := K) s (N - 1) ∧
        MvPolynomial.monomial e (1 : K) = (∑ i : Fin s, q i * krsPoly a i) + q₀ := by
  obtain ⟨N, hN1, hmon⟩ := exists_multideg_monomials_mem_krsHomIdeal a ha
  refine ⟨N, hN1, fun e he ↦ ?_⟩
  let d : Fin s ⊕ Fin s →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Sum.elim (fun j ↦ e j) (fun j ↦ N - e j))
  have hd_inl : ∀ j : Fin s, d (Sum.inl j) = e j := fun j ↦
    congr_fun (Finsupp.coe_equivFunOnFinite_symm _) (Sum.inl j)
  have hd_inr : ∀ j : Fin s, d (Sum.inr j) = N - e j := fun j ↦
    congr_fun (Finsupp.coe_equivFunOnFinite_symm _) (Sum.inr j)
  have hd : ∀ j : Fin s, d (Sum.inl j) + d (Sum.inr j) = N := by
    intro j
    have hej := he j
    rw [hd_inl, hd_inr]
    omega
  have hd_mem := hmon d hd
  let S : Set (MvPolynomial (Fin s ⊕ Fin s) K) := Set.range (krsHomPoly a) ∪ {krsYProd s}
  rw [krsHomIdeal, Ideal.span, Finsupp.mem_span_iff_linearCombination] at hd_mem
  obtain ⟨l, hl⟩ := hd_mem
  let dehom : MvPolynomial (Fin s ⊕ Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ 1))
  have hproj_mon : MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s) (fun _ ↦ N)
      (MvPolynomial.monomial d (1 : K)) = MvPolynomial.monomial d 1 := by
    refine MvPolynomial.weightedHomogeneousComponent_eq_self ?_
    refine MvPolynomial.isWeightedHomogeneous_monomial _ d 1 ?_
    ext j
    rw [weight_krsMultidegWeight_eq, hd j]
  have hl_proj := congr_arg
    (MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s) (fun _ ↦ N)) hl
  rw [hproj_mon, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hl_proj
  classical
  have hdehom_mon : dehom (MvPolynomial.monomial d (1 : K)) = MvPolynomial.monomial e 1 := by
    simp only [dehom, MvPolynomial.aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, mul_one]
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hd_inl]
  have hdehom_homPoly : ∀ i : Fin s, dehom (krsHomPoly a i) = krsPoly a i := by
    intro i
    simp [dehom, krsHomPoly, krsPoly]
  have hdehom_YProd : dehom (krsYProd s) = 1 := by
    simp [dehom, krsYProd]
  have hterm_mem : ∀ g : S,
      ∃ q_g : Fin s → MvPolynomial (Fin s) K, ∃ q0_g : MvPolynomial (Fin s) K,
        (∀ i, q_g i ∈ krsBoxSubmodule (K := K) s (N - 1)) ∧
        q0_g ∈ krsBoxSubmodule (K := K) s (N - 1) ∧
        dehom (MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s) (fun _ ↦ N)
          (l g • g.1)) = (∑ i, q_g i * krsPoly a i) + q0_g := by
    intro g
    rcases g.2 with ⟨i₀, hi₀⟩ | hY
    · have hG : g.1.IsWeightedHomogeneous (krsMultidegWeight s) (fun _ ↦ 1) :=
        hi₀ ▸ isWeightedHomogeneous_krsHomPoly a i₀
      rw [smul_eq_mul, weightedHomogeneousComponent_mul_ones N hN1 (l g) g.1 hG, map_mul,
        ← hi₀, hdehom_homPoly i₀]
      let c := dehom (MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s)
        (fun _ ↦ N - 1) (l g))
      have hc : c ∈ krsBoxSubmodule (K := K) s (N - 1) :=
        dehomogenize_weightedHomogeneous_mem_krsBoxSubmodule _
          (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _)
      refine ⟨fun i ↦ if i = i₀ then c else 0, 0, fun i ↦ ?_, zero_mem _, ?_⟩
      · dsimp only
        split_ifs <;> [exact hc; exact zero_mem _]
      · simp [ite_mul, c]
    · rw [Set.mem_singleton_iff] at hY
      have hG : g.1.IsWeightedHomogeneous (krsMultidegWeight s) (fun _ ↦ 1) :=
        hY ▸ isWeightedHomogeneous_krsYProd s
      rw [smul_eq_mul, weightedHomogeneousComponent_mul_ones N hN1 (l g) g.1 hG, map_mul,
        hY, hdehom_YProd, mul_one]
      let c := dehom (MvPolynomial.weightedHomogeneousComponent (krsMultidegWeight s)
        (fun _ ↦ N - 1) (l g))
      have hc : c ∈ krsBoxSubmodule (K := K) s (N - 1) :=
        dehomogenize_weightedHomogeneous_mem_krsBoxSubmodule _
          (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _)
      refine ⟨fun _ ↦ 0, c, fun _ ↦ zero_mem _, hc, ?_⟩
      simp [c]
  choose q_g q0_g hq_g hq0_g h_eq_g using hterm_mem
  refine ⟨fun i ↦ ∑ g ∈ l.support, q_g g i, ∑ g ∈ l.support, q0_g g,
    fun i ↦ Submodule.sum_mem _ fun g _ ↦ hq_g g i,
    Submodule.sum_mem _ fun g _ ↦ hq0_g g, ?_⟩
  have hl_dehom := congr_arg dehom hl_proj.symm
  rw [hdehom_mon, map_sum] at hl_dehom
  rw [hl_dehom]
  simp_rw [h_eq_g, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private lemma mul_krsBoxSubmodule_mem_span
    {K : Type*} [CommRing K] {s N : ℕ} (a : Fin s → Fin s → K)
    {S₀ : Set (MvPolynomial (Fin s) K)}
    (e_lo : Fin s →₀ ℕ) (q : MvPolynomial (Fin s) K)
    (hq : q ∈ krsBoxSubmodule (K := K) s (N - 1))
    (h_ind : ∀ w : Fin s →₀ ℕ, (∀ j, w j ≤ N - 1) →
      MvPolynomial.monomial (e_lo + w) (1 : K) ∈ Submodule.span (krsSubalgebra a) S₀) :
    MvPolynomial.monomial e_lo 1 * q ∈ Submodule.span (krsSubalgebra a) S₀ := by
  let M_sub : Submodule K (MvPolynomial (Fin s) K) :=
    { carrier := {p | MvPolynomial.monomial e_lo 1 * p ∈ Submodule.span (krsSubalgebra a) S₀}
      add_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq, mul_add]
        exact add_mem hx hy
      zero_mem' := by
        rw [Set.mem_ofPred_eq, mul_zero]
        exact zero_mem _
      smul_mem' := fun r x hx ↦ by
        rw [Set.mem_ofPred_eq]
        have hsmul : MvPolynomial.monomial e_lo 1 * (r • x) =
            (algebraMap K (krsSubalgebra a) r) • (MvPolynomial.monomial e_lo 1 * x) := by
          rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
          rfl
        rw [hsmul]
        exact Submodule.smul_mem _ _ hx }
  refine Submodule.span_le (p := M_sub).mpr ?_ hq
  rintro p ⟨w, hw, rfl⟩
  change MvPolynomial.monomial e_lo 1 * MvPolynomial.monomial w 1 ∈
    Submodule.span (krsSubalgebra a) S₀
  rw [MvPolynomial.monomial_mul_monomial, mul_one]
  exact h_ind w hw

private lemma module_finite_krsSubalgebra
    {K : Type*} [Field K] [IsAlgClosed K] {s : ℕ} (a : Fin s → Fin s → K)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) :
    Module.Finite (krsSubalgebra a) (MvPolynomial (Fin s) K) := by
  classical
  obtain ⟨N, hN1, hred⟩ := box_step_reduction a ha
  let B_fin : Finset (Fin s → Fin N) := Finset.univ
  let gen : (Fin s → Fin N) → MvPolynomial (Fin s) K := fun f ↦
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j ↦ (f j).1)) 1
  let S₀ : Finset (MvPolynomial (Fin s) K) := B_fin.image gen
  refine ⟨⟨S₀, eq_top_iff.mpr ?_⟩⟩
  suffices hmon_mem : ∀ (M : ℕ) (e : Fin s →₀ ℕ), (∀ j, e j ≤ M) →
      MvPolynomial.monomial e (1 : K) ∈ Submodule.span (krsSubalgebra a) (S₀ : Set _) by
    intro f _
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    have he : MvPolynomial.monomial e (f.coeff e) =
        (algebraMap K (krsSubalgebra a) (f.coeff e)) • MvPolynomial.monomial e 1 := by
      change MvPolynomial.monomial e (f.coeff e) =
        MvPolynomial.C (f.coeff e) * MvPolynomial.monomial e 1
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [he]
    exact Submodule.smul_mem _ _
      (hmon_mem ((Finset.univ : Finset (Fin s)).sup fun j ↦ e j) e
        fun j ↦ Finset.le_sup (f := fun j ↦ e j) (Finset.mem_univ j))
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro e he
    by_cases hlt : M < N
    · refine Submodule.subset_span ?_
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨fun j ↦ ⟨e j, lt_of_le_of_lt (he j) hlt⟩, Finset.mem_univ _, ?_⟩
      simp only [gen]
      exact congr_arg (fun d ↦ MvPolynomial.monomial d 1)
        (Finsupp.ext fun j ↦ congr_fun (Finsupp.coe_equivFunOnFinite_symm _) j)
    · push Not at hlt
      let e_lo : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ min (e j) (M - N))
      let u : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ e j - min (e j) (M - N))
      have he_lo : ∀ j, e_lo j = min (e j) (M - N) := fun j ↦
        congr_fun (Finsupp.coe_equivFunOnFinite_symm _) j
      have hu_ap : ∀ j, u j = e j - min (e j) (M - N) := fun j ↦
        congr_fun (Finsupp.coe_equivFunOnFinite_symm _) j
      have he_split : e = e_lo + u := by
        ext j
        rw [Finsupp.add_apply, he_lo, hu_ap]
        omega
      have hu_le : ∀ j, u j ≤ N := by
        intro j
        have hej := he j
        rw [hu_ap]
        omega
      obtain ⟨q, q₀, hq, hq₀, hu_eq⟩ := hred u hu_le
      have hmon_split : MvPolynomial.monomial e (1 : K) =
          MvPolynomial.monomial e_lo 1 * MvPolynomial.monomial u 1 := by
        rw [MvPolynomial.monomial_mul_monomial, mul_one, ← he_split]
      rw [hmon_split, hu_eq, mul_add, Finset.mul_sum]
      have hind_step : ∀ w : Fin s →₀ ℕ, (∀ j, w j ≤ N - 1) →
          MvPolynomial.monomial (e_lo + w) (1 : K) ∈
            Submodule.span (krsSubalgebra a) (S₀ : Set _) := by
        intro w hw
        refine ih (M - 1) (by omega) (e_lo + w) fun j ↦ ?_
        have hwj := hw j
        rw [Finsupp.add_apply, he_lo]
        omega
      refine add_mem (Submodule.sum_mem _ fun i _ ↦ ?_)
        (mul_krsBoxSubmodule_mem_span a e_lo q₀ hq₀ hind_step)
      have hmul_P : MvPolynomial.monomial e_lo 1 * (q i * krsPoly a i) =
          (⟨krsPoly a i, ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ i⟩⟩ : krsSubalgebra a) •
            (MvPolynomial.monomial e_lo 1 * q i) := by
        change MvPolynomial.monomial e_lo 1 * (q i * krsPoly a i) =
          krsPoly a i * (MvPolynomial.monomial e_lo 1 * q i)
        ring
      rw [hmul_P]
      exact Submodule.smul_mem _ _ (mul_krsBoxSubmodule_mem_span a e_lo (q i) (hq i) hind_step)

/-! ### Step B: Algebraic independence of `krsPoly` and integral closedness -/

private noncomputable def krsDiagCoeff {K : Type*} [CommRing K] {s : ℕ}
    [DecidableEq (Fin s)] (a : Fin s → Fin s → K) (i : Fin s) : K :=
  ∏ j ∈ Finset.univ.erase i, (a j j - a i j)

private lemma krsDiagCoeff_ne_zero {K : Type*} [Field K] {s : ℕ}
    [DecidableEq (Fin s)] (a : Fin s → Fin s → K)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) (i : Fin s) :
    krsDiagCoeff a i ≠ 0 := by
  rw [krsDiagCoeff, Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_erase] at hj
  exact sub_ne_zero.mpr (ha j i j hj.1)

private lemma krsPoly_line_expansion {K : Type*} [CommRing K] {s : ℕ}
    [DecidableEq (Fin s)] (a : Fin s → Fin s → K) (v : Fin s → K) (i : Fin s) :
    ∃ R_i : Polynomial K,
      MvPolynomial.aeval (fun j ↦ Polynomial.C (a j j) + Polynomial.C (v j) * Polynomial.X)
        (krsPoly a i) =
      Polynomial.C (krsDiagCoeff a i * v i) * Polynomial.X + Polynomial.X ^ 2 * R_i := by
  have hmap : MvPolynomial.aeval
      (fun j ↦ Polynomial.C (a j j) + Polynomial.C (v j) * Polynomial.X) (krsPoly a i) =
      ∏ j : Fin s, (Polynomial.C (a j j - a i j) + Polynomial.C (v j) * Polynomial.X) := by
    simp only [krsPoly, map_prod, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Polynomial.algebraMap_eq]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hmap, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [sub_self, map_zero, zero_add]
  -- Expand ∏_{j ≠ i} (C(a j j - a i j) + C(v j) * X) modulo X
  have hprod : ∀ S : Finset (Fin s),
      ∃ T : Polynomial K,
        (∏ j ∈ S, (Polynomial.C (a j j - a i j) + Polynomial.C (v j) * Polynomial.X)) =
        Polynomial.C (∏ j ∈ S, (a j j - a i j)) + Polynomial.X * T := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨0, by simp⟩
    | insert k S hk ih =>
      obtain ⟨T, hT⟩ := ih
      rw [Finset.prod_insert hk, Finset.prod_insert hk, hT, map_mul]
      exact ⟨Polynomial.C (a k k - a i k) * T +
        Polynomial.C (v k) * Polynomial.C (∏ j ∈ S, (a j j - a i j)) +
        Polynomial.C (v k) * Polynomial.X * T, by ring⟩
  obtain ⟨T, hT⟩ := hprod (Finset.univ.erase i)
  refine ⟨Polynomial.C (v i) * T, ?_⟩
  rw [hT, krsDiagCoeff, map_mul]
  ring

private lemma coeff_aeval_homogeneous_line {K : Type*} [CommRing K] {s d : ℕ}
    [DecidableEq (Fin s)] (a : Fin s → Fin s → K) (v : Fin s → K)
    {H : MvPolynomial (Fin s) K} (hH : H.IsHomogeneous d) :
    (MvPolynomial.aeval (fun i ↦
      MvPolynomial.aeval (fun j ↦ Polynomial.C (a j j) + Polynomial.C (v j) * Polynomial.X)
        (krsPoly a i)) H).coeff d =
    MvPolynomial.eval (fun i ↦ krsDiagCoeff a i * v i) H := by
  choose R hR using krsPoly_line_expansion a v
  have hdvd : Polynomial.X ^ (d + 1) ∣
      MvPolynomial.aeval (fun i ↦
        MvPolynomial.aeval (fun j ↦ Polynomial.C (a j j) + Polynomial.C (v j) * Polynomial.X)
          (krsPoly a i)) H -
      Polynomial.C (MvPolynomial.eval (fun i ↦ krsDiagCoeff a i * v i) H) * Polynomial.X ^ d := by
    refine MvPolynomial.IsWeightedHomogeneous.induction_on (w := 1) (m := d) (motive := fun P _ ↦
      Polynomial.X ^ (d + 1) ∣
        MvPolynomial.aeval (fun i ↦
          MvPolynomial.aeval (fun j ↦ Polynomial.C (a j j) + Polynomial.C (v j) * Polynomial.X)
            (krsPoly a i)) P -
        Polynomial.C (MvPolynomial.eval (fun i ↦ krsDiagCoeff a i * v i) P) * Polynomial.X ^ d)
      (by simp)
      (fun p q _ _ hp hq ↦ by
        rw [map_add, map_add, map_add, add_mul, add_sub_add_comm]
        exact dvd_add hp hq)
      (fun m r hm ↦ ?_) hH
    rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
    simp only [Polynomial.algebraMap_eq, map_mul]
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    have hpull_r :
        Polynomial.C r *
          (∏ x : Fin s,
            (MvPolynomial.aeval fun j ↦ Polynomial.C (a j j) + Polynomial.C (v j) * Polynomial.X)
              (krsPoly a x) ^ m x) -
        Polynomial.C r * Polynomial.C (∏ x : Fin s, (krsDiagCoeff a x * v x) ^ m x) *
          Polynomial.X ^ d =
        Polynomial.C r *
          ((∏ x : Fin s,
            (MvPolynomial.aeval fun j ↦ Polynomial.C (a j j) + Polynomial.C (v j) * Polynomial.X)
              (krsPoly a x) ^ m x) -
          Polynomial.C (∏ x : Fin s, (krsDiagCoeff a x * v x) ^ m x) * Polynomial.X ^ d) := by
      ring
    rw [hpull_r]
    refine dvd_mul_of_dvd_right ?_ _
    have hm_sum : ∑ i : Fin s, m i = d := by
      rw [← hm, Finsupp.weight_apply, Finsupp.sum_of_support_subset m
        (Finset.subset_univ m.support) (fun i c ↦ c • (1 : Fin s → ℕ) i)
        (fun i _ ↦ zero_smul _ _)]
      simp
    simp_rw [hR]
    have hfactor : ∀ i : Fin s,
        (Polynomial.C (krsDiagCoeff a i * v i) * Polynomial.X + Polynomial.X ^ 2 * R i) ^ m i =
        Polynomial.X ^ m i *
          (Polynomial.C (krsDiagCoeff a i * v i) + Polynomial.X * R i) ^ m i := by
      intro i
      rw [← mul_pow]
      congr 1
      ring
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm_sum, map_prod,
      map_pow]
    have h1 : (∏ x : Fin s, Polynomial.C (krsDiagCoeff a x * v x) ^ m x) * Polynomial.X ^ d =
        Polynomial.X ^ d * ∏ x : Fin s, Polynomial.C (krsDiagCoeff a x * v x) ^ m x :=
      mul_comm _ _
    rw [h1, ← mul_sub, pow_succ]
    refine mul_dvd_mul_left (Polynomial.X ^ d) ?_
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, sub_eq_zero,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_prod, Polynomial.eval_prod]
    simp
  rw [Polynomial.X_pow_dvd_iff] at hdvd
  have hd0 := hdvd d (Nat.lt_succ_self d)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
    sub_eq_zero] at hd0
  exact hd0

private lemma aeval_krsPoly_injective
    {K : Type*} [Field K] [Infinite K] {s : ℕ} (a : Fin s → Fin s → K)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) :
    Function.Injective (MvPolynomial.aeval (krsPoly a) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K) := by
  classical
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro Q hQ
  by_contra hQ0
  have hsum := MvPolynomial.sum_homogeneousComponent Q
  have hex : ∃ d ∈ Finset.range (Q.totalDegree + 1),
      MvPolynomial.homogeneousComponent d Q ≠ 0 := by
    by_contra! hall
    exact hQ0 (hsum ▸ Finset.sum_eq_zero hall)
  let P_pred : ℕ → Prop := fun d ↦ MvPolynomial.homogeneousComponent d Q ≠ 0
  have hex' : ∃ d, P_pred d := let ⟨d, _, hd⟩ := hex; ⟨d, hd⟩
  let d₀ := Nat.find hex'
  have hd₀_ne : MvPolynomial.homogeneousComponent d₀ Q ≠ 0 := Nat.find_spec hex'
  have hd₀_min : ∀ k < d₀, MvPolynomial.homogeneousComponent k Q = 0 := by
    intro k hk
    by_contra hne
    exact Nat.find_min hex' hk hne
  have heval_zero : ∀ w : Fin s → K,
      MvPolynomial.eval w (MvPolynomial.homogeneousComponent d₀ Q) = 0 := by
    intro w
    let v : Fin s → K := fun i ↦ w i / krsDiagCoeff a i
    have hv : (fun i ↦ krsDiagCoeff a i * v i) = w := by
      ext i
      exact mul_div_cancel₀ (w i) (krsDiagCoeff_ne_zero a ha i)
    rw [← hv]
    let lineEval : MvPolynomial (Fin s) K →ₐ[K] Polynomial K :=
      MvPolynomial.aeval (fun j ↦ Polynomial.C (a j j) + Polynomial.C (v j) * Polynomial.X)
    have hcomp : lineEval (MvPolynomial.aeval (krsPoly a) Q) = 0 := by
      rw [hQ, map_zero]
    have hcomp_eq : lineEval (MvPolynomial.aeval (krsPoly a) Q) =
        MvPolynomial.aeval (fun i ↦ lineEval (krsPoly a i)) Q := by
      rw [← AlgHom.comp_apply]
      congr 1
      ext i
      simp
    rw [hcomp_eq, ← hsum, map_sum] at hcomp
    have hcoeff_d0 :
        (∑ k ∈ Finset.range (Q.totalDegree + 1),
          MvPolynomial.aeval (fun i ↦ lineEval (krsPoly a i))
            (MvPolynomial.homogeneousComponent k Q)).coeff d₀ = 0 := by
      rw [hcomp, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hcoeff_d0
    have hd₀_mem : d₀ ∈ Finset.range (Q.totalDegree + 1) := by
      rw [Finset.mem_range]
      by_contra! hge
      exact hd₀_ne (MvPolynomial.homogeneousComponent_eq_zero d₀ Q (by omega))
    rw [← Finset.add_sum_erase _ _ hd₀_mem] at hcoeff_d0
    have herase_zero : ∑ k ∈ (Finset.range (Q.totalDegree + 1)).erase d₀,
        (MvPolynomial.aeval (fun i ↦ lineEval (krsPoly a i))
          (MvPolynomial.homogeneousComponent k Q)).coeff d₀ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase] at hk
      rcases lt_or_gt_of_ne hk.1 with hlt | hgt
      · rw [hd₀_min k hlt, map_zero, Polynomial.coeff_zero]
      · have hdvd_k : Polynomial.X ^ k ∣
            MvPolynomial.aeval (fun i ↦ lineEval (krsPoly a i))
              (MvPolynomial.homogeneousComponent k Q) := by
          refine MvPolynomial.IsWeightedHomogeneous.induction_on (w := 1) (m := k)
            (motive := fun P _ ↦ Polynomial.X ^ k ∣
              MvPolynomial.aeval (fun i ↦ lineEval (krsPoly a i)) P)
            (by simp)
            (fun p q _ _ hp hq ↦ by rw [map_add]; exact dvd_add hp hq)
            (fun m r hm ↦ ?_)
            (MvPolynomial.homogeneousComponent_isHomogeneous k Q)
          rw [MvPolynomial.aeval_monomial]
          refine dvd_mul_of_dvd_right ?_ _
          have hm_sum : ∑ i : Fin s, m i = k := by
            rw [← hm, Finsupp.weight_apply, Finsupp.sum_of_support_subset m
              (Finset.subset_univ m.support) (fun i c ↦ c • (1 : Fin s → ℕ) i)
              (fun i _ ↦ zero_smul _ _)]
            simp
          rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
            ← hm_sum, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd ?_ (m i)
          obtain ⟨R_i, hR_i⟩ := krsPoly_line_expansion a v i
          dsimp only [lineEval]
          rw [hR_i]
          exact ⟨Polynomial.C (krsDiagCoeff a i * v i) + Polynomial.X * R_i, by ring⟩
        rw [Polynomial.X_pow_dvd_iff] at hdvd_k
        exact hdvd_k d₀ hgt
    rw [herase_zero, add_zero] at hcoeff_d0
    have hcoeff_eq := coeff_aeval_homogeneous_line a v
      (MvPolynomial.homogeneousComponent_isHomogeneous d₀ Q)
    exact hcoeff_eq.symm.trans hcoeff_d0
  have hhom_eq_zero : MvPolynomial.homogeneousComponent d₀ Q = 0 :=
    MvPolynomial.funext fun w ↦ by rw [heval_zero w, map_zero]
  exact hd₀_ne hhom_eq_zero

private lemma isIntegrallyClosed_krsSubalgebra
    {K : Type*} [Field K] [Infinite K] {s : ℕ} (a : Fin s → Fin s → K)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) :
    IsIntegrallyClosed (krsSubalgebra a) :=
  IsIntegrallyClosed.of_equiv
    (AlgEquiv.ofInjective (MvPolynomial.aeval (krsPoly a))
      (aeval_krsPoly_injective a ha)).toRingEquiv

/-! ### Step C: Unramified zero-fiber, Chinese remainder, and Nakayama bound on fraction fields -/

private noncomputable def krsZeroIdeal {K : Type*} [CommRing K] {s : ℕ}
    (a : Fin s → Fin s → K) : Ideal (MvPolynomial (Fin s) K) :=
  Ideal.span (Set.range (krsPoly a))

private def krsPermPoint {K : Type*} {s : ℕ} (a : Fin s → Fin s → K)
    (σ : Equiv.Perm (Fin s)) : Fin s → K :=
  fun j ↦ a (σ.symm j) j

private noncomputable def krsZeroFiberFinset {K : Type*} [DecidableEq K] {s : ℕ}
    (a : Fin s → Fin s → K) : Finset (Fin s → K) :=
  Finset.univ.image (krsPermPoint a)

private lemma card_krsZeroFiberFinset_le_factorial {K : Type*} [DecidableEq K] {s : ℕ}
    (a : Fin s → Fin s → K) :
    (krsZeroFiberFinset a).card ≤ s.factorial := by
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_perm]

private lemma zeroLocus_krsZeroIdeal_subset {K : Type*} [Field K] [DecidableEq K] {s : ℕ}
    (a : Fin s → Fin s → K) (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) :
    MvPolynomial.zeroLocus K (krsZeroIdeal a) ⊆ (krsZeroFiberFinset a : Set (Fin s → K)) := by
  intro x hx
  rw [krsZeroIdeal, MvPolynomial.zeroLocus_span] at hx
  have hex : ∀ i : Fin s, ∃ j : Fin s, x j = a i j := by
    intro i
    have hi := hx (krsPoly a i) ⟨i, rfl⟩
    simp only [krsPoly, map_prod, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_eq_zero_iff, Finset.mem_univ,
      true_and, sub_eq_zero] at hi
    exact hi
  choose τ hτ using hex
  have hτ_inj : Function.Injective τ := by
    intro i i' heq
    by_contra hii'
    have hcol : a i (τ i) = a i' (τ i) := by
      rw [← hτ i, heq, hτ i']
    exact ha i i' (τ i) hii' hcol
  let σ : Equiv.Perm (Fin s) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  rw [Finset.mem_coe, krsZeroFiberFinset, Finset.mem_image]
  refine ⟨σ, Finset.mem_univ σ, ?_⟩
  ext j
  change a (σ.symm j) j = x j
  have hσj : τ (σ.symm j) = j := σ.apply_symm_apply j
  have h1 := hτ (σ.symm j)
  rw [hσj] at h1
  exact h1.symm

private lemma vanishingIdeal_singleton_eq_span_X_sub_C
    {K : Type*} [Field K] {s : ℕ} (q : Fin s → K) :
    MvPolynomial.vanishingIdeal K {q} =
      Ideal.span (Set.range fun j : Fin s ↦ MvPolynomial.X j - MvPolynomial.C (q j)) := by
  let shift : MvPolynomial (Fin s) K ≃ₐ[K] MvPolynomial (Fin s) K :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval (R := K) fun j ↦ MvPolynomial.X j + MvPolynomial.C (q j))
      (MvPolynomial.aeval (R := K) fun j ↦ MvPolynomial.X j - MvPolynomial.C (q j))
      (by ext j; simp)
      (by ext j; simp)
  apply le_antisymm
  · intro f hf
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hf
    have hf0 : MvPolynomial.aeval (0 : Fin s → K) (shift f) = 0 := by
      have hcomp : MvPolynomial.aeval (0 : Fin s → K) (shift f) = MvPolynomial.aeval q f := by
        change (MvPolynomial.aeval (0 : Fin s → K)).comp shift.toAlgHom f = _
        congr 1
        ext j
        simp [shift]
      rw [hcomp, hf]
    have hmem_vars : shift f ∈ MvPolynomial.idealOfVars (Fin s) K := by
      classical
      rw [MvPolynomial.idealOfVars, ← Set.image_univ,
        MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
      simpa using hf0
    have himg : shift.symm '' Set.range (MvPolynomial.X : Fin s → MvPolynomial (Fin s) K) =
        Set.range fun j : Fin s ↦ MvPolynomial.X j - MvPolynomial.C (q j) := by
      ext p
      simp [shift]
    have hf_back : shift.symm (shift f) ∈
        Ideal.map shift.symm.toRingHom (MvPolynomial.idealOfVars (Fin s) K) :=
      Ideal.mem_map_of_mem _ hmem_vars
    rw [shift.symm_apply_apply, MvPolynomial.idealOfVars, Ideal.map_span] at hf_back
    exact himg ▸ hf_back
  · rw [Ideal.span_le]
    rintro p ⟨j, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp

private lemma fg_vanishingIdeal_singleton {K : Type*} [Field K] {s : ℕ} (q : Fin s → K) :
    (MvPolynomial.vanishingIdeal K {q}).FG := by
  rw [vanishingIdeal_singleton_eq_span_X_sub_C]
  exact Submodule.fg_span (Set.finite_range _)

private lemma vanishingIdeal_le_krsZeroIdeal_sup_sq
    {K : Type*} [Field K] [DecidableEq K] {s : ℕ}
    (a : Fin s → Fin s → K) (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j)
    {q : Fin s → K} (hq : q ∈ krsZeroFiberFinset a) :
    MvPolynomial.vanishingIdeal K {q} ≤
      krsZeroIdeal a ⊔ (MvPolynomial.vanishingIdeal K {q}) ^ 2 := by
  rw [krsZeroFiberFinset, Finset.mem_image] at hq
  obtain ⟨σ, _, rfl⟩ := hq
  nth_rw 1 [vanishingIdeal_singleton_eq_span_X_sub_C]
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe]
  dsimp only
  have hσi : σ (σ.symm j) = j := σ.apply_symm_apply j
  have hu_mem : ∀ t : Fin s,
      MvPolynomial.X t - MvPolynomial.C (krsPermPoint a σ t) ∈
        MvPolynomial.vanishingIdeal K {krsPermPoint a σ} := by
    intro t
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  have hpoly_split : krsPoly a (σ.symm j) =
      (MvPolynomial.X j - MvPolynomial.C (krsPermPoint a σ j)) *
        ∏ t ∈ Finset.univ.erase j,
          ((MvPolynomial.X t - MvPolynomial.C (krsPermPoint a σ t)) +
            MvPolynomial.C (krsPermPoint a σ t - a (σ.symm j) t)) := by
    rw [krsPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [map_sub]
    ring
  have hc_ne : (∏ t ∈ Finset.univ.erase j, (krsPermPoint a σ t - a (σ.symm j) t)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    rw [Finset.mem_erase] at ht
    have hne_idx : σ.symm t ≠ σ.symm j := fun heq ↦
      ht.1 (by rw [← hσi, ← heq, σ.apply_symm_apply])
    exact sub_ne_zero.mpr (ha (σ.symm t) (σ.symm j) t hne_idx)
  obtain ⟨c, hc_eq⟩ : ∃ c : K,
      c = ∏ t ∈ Finset.univ.erase j, (krsPermPoint a σ t - a (σ.symm j) t) := ⟨_, rfl⟩
  rw [← hc_eq] at hc_ne
  obtain ⟨rem, hrem_eq⟩ : ∃ rem : MvPolynomial (Fin s) K,
      rem = (∏ t ∈ Finset.univ.erase j,
        ((MvPolynomial.X t - MvPolynomial.C (krsPermPoint a σ t)) +
          MvPolynomial.C (krsPermPoint a σ t - a (σ.symm j) t))) - MvPolynomial.C c := ⟨_, rfl⟩
  have hprod_mod : rem ∈ MvPolynomial.vanishingIdeal K {krsPermPoint a σ} := by
    rw [hrem_eq, hc_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  have hrem_mem : (MvPolynomial.X j - MvPolynomial.C (krsPermPoint a σ j)) * rem ∈
      (MvPolynomial.vanishingIdeal K {krsPermPoint a σ}) ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul (hu_mem j) hprod_mod
  have h1 : krsPoly a (σ.symm j) =
      MvPolynomial.C c * (MvPolynomial.X j - MvPolynomial.C (krsPermPoint a σ j)) +
        (MvPolynomial.X j - MvPolynomial.C (krsPermPoint a σ j)) * rem := by
    rw [hpoly_split, hrem_eq]
    ring
  have hrel : MvPolynomial.X j - MvPolynomial.C (krsPermPoint a σ j) =
      MvPolynomial.C c⁻¹ * krsPoly a (σ.symm j) -
        MvPolynomial.C c⁻¹ * ((MvPolynomial.X j - MvPolynomial.C (krsPermPoint a σ j)) * rem) := by
    rw [h1, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul,
      add_sub_cancel_right]
  rw [hrel]
  refine sub_mem ?_ ?_
  · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σ.symm j, rfl⟩))
  · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hrem_mem)

private lemma vanishingIdeal_le_krsZeroIdeal_sup_pow
    {K : Type*} [Field K] [DecidableEq K] {s : ℕ}
    (a : Fin s → Fin s → K) (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j)
    {q : Fin s → K} (hq : q ∈ krsZeroFiberFinset a) :
    ∀ k : ℕ, 1 ≤ k → MvPolynomial.vanishingIdeal K {q} ≤
      krsZeroIdeal a ⊔ (MvPolynomial.vanishingIdeal K {q}) ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one]
    exact le_sup_right
  | succ k hk ih =>
    have hstep := vanishingIdeal_le_krsZeroIdeal_sup_sq a ha hq
    refine hstep.trans (sup_le le_sup_left ?_)
    rw [sq]
    refine (Ideal.mul_mono_right ih).trans ?_
    rw [Submodule.mul_sup]
    refine sup_le ?_ ?_
    · exact Ideal.mul_le_right.trans le_sup_left
    · rw [← pow_succ']
      exact le_sup_right

private lemma exists_mvPolynomial_delta
    {K : Type*} [Field K] [DecidableEq K] {s : ℕ}
    (S : Finset (Fin s → K)) (q : Fin s → K) :
    ∃ δ : MvPolynomial (Fin s) K,
      MvPolynomial.eval q δ = 1 ∧ ∀ q' ∈ S.erase q, MvPolynomial.eval q' δ = 0 := by
  have hdiff : ∀ q' ∈ S.erase q, ∃ j : Fin s, q j ≠ q' j := by
    intro q' hq'
    rw [Finset.mem_erase] at hq'
    by_contra! hall
    exact hq'.1 (funext hall).symm
  choose idx hidx using hdiff
  refine ⟨∏ q' : S.erase q,
      MvPolynomial.C (q (idx q'.1 q'.2) - q'.1 (idx q'.1 q'.2))⁻¹ *
        (MvPolynomial.X (idx q'.1 q'.2) - MvPolynomial.C (q'.1 (idx q'.1 q'.2))),
    ?_, ?_⟩
  · rw [map_prod]
    refine Finset.prod_eq_one fun q' _ ↦ ?_
    simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (hidx q'.1 q'.2))
  · intro q' hq'
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨⟨q', hq'⟩, Finset.mem_univ _, ?_⟩
    simp

private lemma exists_mvPolynomial_interpolant
    {K : Type*} [Field K] {s : ℕ}
    (S : Finset (Fin s → K)) (val : (Fin s → K) → K) :
    ∃ g : MvPolynomial (Fin s) K, ∀ q ∈ S, MvPolynomial.eval q g = val q := by
  classical
  have hδ : ∀ q : S, ∃ δ : MvPolynomial (Fin s) K,
      MvPolynomial.eval q.1 δ = 1 ∧ ∀ q' ∈ S.erase q.1, MvPolynomial.eval q' δ = 0 :=
    fun q ↦ exists_mvPolynomial_delta S q.1
  choose δ hδ1 hδ0 using hδ
  refine ⟨∑ q : S, MvPolynomial.C (val q.1) * δ q, fun q hq ↦ ?_⟩
  rw [map_sum, Finset.sum_eq_single ⟨q, hq⟩]
  · simp [(hδ1 ⟨q, hq⟩)]
  · intro q' _ hne
    have hq_mem : q ∈ S.erase q'.1 := by
      rw [Finset.mem_erase]
      exact ⟨fun h ↦ hne (Subtype.ext h.symm), hq⟩
    simp [hδ0 q' q hq_mem]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

private lemma one_sub_pow_dvd {R : Type*} [CommRing R] (T : R) (k : ℕ) :
    T ∣ 1 - (1 - T) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 1 - (1 - T) ^ (k + 1) = (1 - (1 - T) ^ k) + T * (1 - T) ^ k := by ring
    rw [hstep]
    exact dvd_add ih (dvd_mul_right T _)

private lemma exists_krsSubalgebra_annihilator_mod_span
    {K : Type*} [Field K] [IsAlgClosed K] {s : ℕ}
    (a : Fin s → Fin s → K) (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) :
    ∃ (E_fin : Finset (MvPolynomial (Fin s) K)) (r : krsSubalgebra a),
      #E_fin ≤ s.factorial ∧ r ≠ 0 ∧
      ∀ f : MvPolynomial (Fin s) K,
        r • f ∈ Submodule.span (krsSubalgebra a) (E_fin : Set (MvPolynomial (Fin s) K)) := by
  classical
  let S₀ := krsZeroFiberFinset a
  let M : (Fin s → K) → Ideal (MvPolynomial (Fin s) K) := fun q ↦
    MvPolynomial.vanishingIdeal K {q}
  let J_prod : Ideal (MvPolynomial (Fin s) K) := ∏ q ∈ S₀, M q
  have hJ_fg : J_prod.FG := by
    dsimp only [J_prod]
    induction S₀ using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact ⟨{1}, by simp⟩
    | insert q S hq ih =>
      rw [Finset.prod_insert hq]
      exact Submodule.FG.mul (fg_vanishingIdeal_singleton q) ih
  have hJ_le_rad : J_prod ≤ (krsZeroIdeal a).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro f hf x hx
    have hx_mem : x ∈ S₀ := zeroLocus_krsZeroIdeal_subset a ha hx
    have hle : J_prod ≤ M x :=
      Ideal.prod_le_inf.trans (Finset.inf_le hx_mem)
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).mp (hle hf)
  obtain ⟨k₀, hk₀⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ_le_rad hJ_fg
  let k := k₀ + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 k₀
  have hprod_pow_le : (∏ q ∈ S₀, M q ^ k) ≤ krsZeroIdeal a := by
    have hpow_eq : (∏ q ∈ S₀, M q ^ k) = J_prod ^ k := Finset.prod_pow S₀ k M
    rw [hpow_eq]
    exact (Ideal.pow_le_pow_right (Nat.le_succ k₀)).trans hk₀
  have hδ : ∀ q : S₀, ∃ δ : MvPolynomial (Fin s) K,
      MvPolynomial.eval q.1 δ = 1 ∧ ∀ q' ∈ S₀.erase q.1, MvPolynomial.eval q' δ = 0 :=
    fun q ↦ exists_mvPolynomial_delta S₀ q.1
  choose δ hδ1 hδ0 using hδ
  let e : S₀ → MvPolynomial (Fin s) K := fun q ↦ 1 - (1 - (δ q) ^ k) ^ k
  have he_self : ∀ q : S₀, 1 - e q ∈ M q ^ k := by
    intro q
    have h1 : 1 - e q = (1 - (δ q) ^ k) ^ k := by simp [e]
    rw [h1]
    refine Ideal.pow_mem_pow ?_ k
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp [hδ1 q]
  have he_other : ∀ (q q' : S₀), q ≠ q' → e q ∈ M q'.1 ^ k := by
    intro q q' hne
    obtain ⟨u, hu⟩ := one_sub_pow_dvd ((δ q) ^ k) k
    change 1 - (1 - (δ q) ^ k) ^ k ∈ M q'.1 ^ k
    rw [hu]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ k)
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    have hq'_mem : q'.1 ∈ S₀.erase q.1 := by
      rw [Finset.mem_erase]
      exact ⟨fun h ↦ hne (Subtype.ext h.symm), q'.2⟩
    simpa using hδ0 q q'.1 hq'_mem
  have hcoprime : (S₀ : Set (Fin s → K)).Pairwise
      (Function.onFun IsCoprime fun q ↦ krsZeroIdeal a ⊔ M q ^ k) := by
    intro q₁ hq₁ q₂ hq₂ hne
    have hmax_ne : M q₁ ≠ M q₂ := by
      intro heq
      obtain ⟨δ₁, h1, h0⟩ := exists_mvPolynomial_delta {q₁, q₂} q₁
      have hmem1 : δ₁ - 1 ∈ M q₁ := by
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        simp [h1]
      rw [heq, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem1
      have hq2_erase : q₂ ∈ ({q₁, q₂} : Finset _).erase q₁ := by simp [hne.symm]
      have h0' := h0 q₂ hq2_erase
      simp only [map_sub, map_one, MvPolynomial.aeval_eq_eval, h0', zero_sub, neg_eq_zero] at hmem1
      exact one_ne_zero hmem1
    have hcop_M : IsCoprime (M q₁) (M q₂) := Ideal.isCoprime_of_isMaximal hmax_ne
    have hcop_pow : IsCoprime (M q₁ ^ k) (M q₂ ^ k) := hcop_M.pow
    change IsCoprime (krsZeroIdeal a ⊔ M q₁ ^ k) (krsZeroIdeal a ⊔ M q₂ ^ k)
    rw [Ideal.isCoprime_iff_sup_eq] at hcop_pow ⊢
    calc
      (krsZeroIdeal a ⊔ M q₁ ^ k) ⊔ (krsZeroIdeal a ⊔ M q₂ ^ k) =
          krsZeroIdeal a ⊔ (M q₁ ^ k ⊔ M q₂ ^ k) := by ac_rfl
      _ = ⊤ := by rw [hcop_pow, sup_top_eq]
  have hmod_I₀ : ∀ f : MvPolynomial (Fin s) K,
      f - ∑ q : S₀, MvPolynomial.C (MvPolynomial.eval q.1 f) * e q ∈ krsZeroIdeal a := by
    intro f
    let h := f - ∑ q : S₀, MvPolynomial.C (MvPolynomial.eval q.1 f) * e q
    have hh_each : ∀ q₀ ∈ S₀, h ∈ krsZeroIdeal a ⊔ M q₀ ^ k := by
      intro q₀ hq₀
      let q_sub : S₀ := ⟨q₀, hq₀⟩
      have hsplit : h =
          (f - MvPolynomial.C (MvPolynomial.eval q₀ f)) +
          MvPolynomial.C (MvPolynomial.eval q₀ f) * (1 - e q_sub) -
          ∑ q ∈ Finset.univ.erase q_sub,
            MvPolynomial.C (MvPolynomial.eval q.1 f) * e q := by
        dsimp only [h]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q_sub)]
        ring
      rw [hsplit]
      refine sub_mem (add_mem ?_ ?_) ?_
      · refine vanishingIdeal_le_krsZeroIdeal_sup_pow a ha hq₀ k hk1 ?_
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        simp
      · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (he_self q_sub))
      · refine Submodule.sum_mem _ fun q hq ↦ ?_
        rw [Finset.mem_erase] at hq
        exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (he_other q q_sub hq.1))
    have hh_inf : h ∈ ⨅ q₀ ∈ S₀, (krsZeroIdeal a ⊔ M q₀ ^ k) :=
       Ideal.mem_iInf.mpr fun q₀ ↦ Ideal.mem_iInf.mpr fun hq₀ ↦ hh_each q₀ hq₀
    rw [← Ideal.prod_eq_iInf_of_pairwise_isCoprime hcoprime] at hh_inf
    have hprod_sup_le : ∀ T : Finset (Fin s → K),
        (∏ q ∈ T, (krsZeroIdeal a ⊔ M q ^ k)) ≤ krsZeroIdeal a ⊔ ∏ q ∈ T, M q ^ k := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert q T hq ih =>
        rw [Finset.prod_insert hq, Finset.prod_insert hq]
        refine (Ideal.mul_mono_right ih).trans ?_
        rw [Submodule.mul_sup, Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
        · exact Ideal.mul_le_right.trans le_sup_left
        · exact Ideal.mul_le_right.trans le_sup_left
        · exact Ideal.mul_le_left.trans le_sup_left
        · exact le_sup_right
    have hsup_eq : krsZeroIdeal a ⊔ ∏ q ∈ S₀, M q ^ k = krsZeroIdeal a :=
      sup_eq_left.mpr hprod_pow_le
    exact hsup_eq ▸ hprod_sup_le S₀ hh_inf
  let E_fin : Finset (MvPolynomial (Fin s) K) := Finset.univ.image e
  have hE_card : #E_fin ≤ s.factorial :=
    Finset.card_image_le.trans (by simpa [S₀] using card_krsZeroFiberFinset_le_factorial a)
  let W : Submodule (krsSubalgebra a) (MvPolynomial (Fin s) K) :=
    Submodule.span (krsSubalgebra a) (E_fin : Set _)
  let P_sub : Fin s → krsSubalgebra a := fun i ↦
    ⟨krsPoly a i, ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ i⟩⟩
  let m₀ : Ideal (krsSubalgebra a) := Ideal.span (Set.range P_sub)
  have hI₀_le : ∀ g ∈ krsZeroIdeal a,
      g ∈ (m₀ • (⊤ : Submodule (krsSubalgebra a) (MvPolynomial (Fin s) K))) := by
    intro g hg
    rw [krsZeroIdeal, Ideal.span, Finsupp.mem_span_iff_linearCombination] at hg
    obtain ⟨l, rfl⟩ := hg
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    obtain ⟨i, hi⟩ := p.2
    have hterm : l p • p.1 = (P_sub i) • (l p) := by
      change l p * p.1 = krsPoly a i * l p
      rw [hi, mul_comm]
    rw [hterm]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top
  have htop_le : (⊤ : Submodule (krsSubalgebra a) (MvPolynomial (Fin s) K)) ≤
      W ⊔ m₀ • ⊤ := by
    intro f _
    have hsum_mem : (∑ q : S₀, MvPolynomial.C (MvPolynomial.eval q.1 f) * e q) ∈ W := by
      refine Submodule.sum_mem _ fun q _ ↦ ?_
      have hsmul : MvPolynomial.C (MvPolynomial.eval q.1 f) * e q =
          (algebraMap K (krsSubalgebra a) (MvPolynomial.eval q.1 f)) • e q := rfl
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem e (Finset.mem_univ q))))
    have hf_decomp : f = (∑ q : S₀, MvPolynomial.C (MvPolynomial.eval q.1 f) * e q) +
        (f - ∑ q : S₀, MvPolynomial.C (MvPolynomial.eval q.1 f) * e q) := by ring
    rw [hf_decomp]
    exact Submodule.mem_sup.mpr ⟨_, hsum_mem, _, hI₀_le _ (hmod_I₀ f), rfl⟩
  have hfin_B : Module.Finite (krsSubalgebra a) (MvPolynomial (Fin s) K) :=
    module_finite_krsSubalgebra a ha
  obtain ⟨r, hr_mem, hr_smul⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (P := ⊤) Module.Finite.fg_top le_rfl htop_le
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_sub] at hr_mem
    have h1_mem : (1 : krsSubalgebra a) ∈ m₀ := neg_mem_iff.mp hr_mem
    let p_id : Fin s → K := fun j ↦ a j j
    have hm₀_vanish : ∀ u ∈ m₀, MvPolynomial.eval p_id u.1 = 0 := by
      intro u hu
      refine Submodule.span_induction
        (p := fun u _ ↦ MvPolynomial.eval p_id u.1 = 0) ?_ (by simp)
        (fun x y _ _ hx hy ↦ by simp [hx, hy])
        (fun c x _ hx ↦ by
          change MvPolynomial.eval p_id (c.1 * x.1) = 0
          rw [map_mul, hx, mul_zero]) hu
      rintro _ ⟨i, rfl⟩
      simp only [P_sub, krsPoly, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      rw [Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ i, sub_self (a i i)⟩
    have h1_zero := hm₀_vanish 1 h1_mem
    simp at h1_zero
  exact ⟨E_fin, r, hE_card, hr_ne, fun f ↦
    hr_smul (Submodule.smul_mem_pointwise_smul f r ⊤ Submodule.mem_top)⟩

/-! ### Step D: Minimal polynomial degree bound and proof of main theorem -/

private lemma card_solutions_krs_algClosed_le_factorial
    {K : Type*} [Field K] [IsAlgClosed K] {s : ℕ}
    (a : Fin s → Fin s → K) (b : Fin s → K)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j)
    (Z : Finset (Fin s → K))
    (hZ : ∀ x ∈ Z, ∀ i : Fin s, (∏ j : Fin s, (x j - a i j)) = b i) :
    #Z ≤ s.factorial := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  let A := krsSubalgebra a
  let B := MvPolynomial (Fin s) K
  have hfin_AB : Module.Finite A B := module_finite_krsSubalgebra a ha
  have hint_AB : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have halg_AB : Algebra.IsAlgebraic A B := Algebra.IsIntegral.isAlgebraic
  have hic_A : IsIntegrallyClosed A := isIntegrallyClosed_krsSubalgebra a ha
  obtain ⟨E_fin, r, hE_card, hr_ne, hr_span⟩ := exists_krsSubalgebra_annihilator_mod_span a ha
  let E := FractionRing A
  let L := FractionRing B
  let _ : Algebra E L := FractionRing.liftAlgebra A L
  have _ : IsScalarTower A E L := FractionRing.isScalarTower_liftAlgebra A L
  have hspan_top : Submodule.span E ((algebraMap B L) '' (E_fin : Set B)) = ⊤ := by
    rw [eq_top_iff]
    have hsub_ideal : (Ideal.span ({r.1} : Set B) : Set B) ⊆ Submodule.span A (E_fin : Set B) := by
      intro x hx
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      exact hr_span y
    have hinj_AL : Function.Injective (algebraMap A L) := by
      rw [IsScalarTower.algebraMap_eq A B L]
      exact (IsFractionRing.injective B L).comp Subtype.val_injective
    have hfrac_sub := IsFractionRing.ideal_span_singleton_map_subset A (K := E) (L := L)
      hinj_AL hsub_ideal
    have hrL_ne : algebraMap B L r.1 ≠ 0 := by
      intro h0
      apply hr_ne
      apply Subtype.ext
      exact (IsFractionRing.injective B L) (by simpa using h0)
    have hspan_L_top : Ideal.span ({algebraMap B L r.1} : Set L) = ⊤ :=
      Ideal.span_singleton_eq_top.mpr (IsUnit.mk0 _ hrL_ne)
    intro x _
    have hx_mem : x ∈ (Ideal.span ({algebraMap B L r.1} : Set L) : Set L) := by
      rw [hspan_L_top]
      trivial
    exact hfrac_sub hx_mem
  let S_L : Finset L := E_fin.image (algebraMap B L)
  have hS_L_coe : (S_L : Set L) = (algebraMap B L) '' (E_fin : Set B) := Finset.coe_image
  have hfin_EL : Module.Finite E L := ⟨⟨S_L, hS_L_coe.symm ▸ hspan_top⟩⟩
  have hfinrank_le : Module.finrank E L ≤ s.factorial := by
    have h1 : Module.finrank E (Submodule.span E (S_L : Set L)) ≤ #S_L := by
      convert finrank_span_le_card (R := E) (S_L : Set L)
      simp
    rw [hS_L_coe, hspan_top, finrank_top] at h1
    exact h1.trans (Finset.card_image_le.trans hE_card)
  obtain ⟨γ_emb⟩ : Nonempty (Z ↪ K) :=
    ⟨(Fintype.equivFin Z).toEmbedding.trans
      ((Fin.valEmbedding).trans (Infinite.natEmbedding K))⟩
  obtain ⟨g, hg_eval⟩ := exists_mvPolynomial_interpolant Z
    (fun z ↦ if hz : z ∈ Z then γ_emb ⟨z, hz⟩ else 0)
  have hg_inj : Set.InjOn (fun z ↦ MvPolynomial.eval z g) (Z : Set (Fin s → K)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    have h1 := (hg_eval z₁ hz₁).trans (dite_eq_left hz₁)
    have h2 := (hg_eval z₂ hz₂).trans (dite_eq_left hz₂)
    rw [h1, h2] at heq
    exact congr_arg Subtype.val (γ_emb.injective heq)
  have hg_int : IsIntegral A g := Algebra.IsIntegral.isIntegral g
  let μ_A : Polynomial A := minpoly A g
  let μ_E : Polynomial E := minpoly E (algebraMap B L g)
  have hμ_eq : μ_E = μ_A.map (algebraMap A E) :=
    minpoly.isIntegrallyClosed_eq_field_fractions E L hg_int
  have hμ_monic : μ_A.Monic := minpoly.monic hg_int
  have hμ_aeval : Polynomial.aeval g μ_A = 0 := minpoly.aeval A g
  have hμ_deg : μ_A.natDegree ≤ s.factorial := by
    have hdeg_map : μ_E.natDegree = μ_A.natDegree := by
      rw [hμ_eq]
      exact hμ_monic.natDegree_map (algebraMap A E)
    rw [← hdeg_map]
    exact (minpoly.natDegree_le (algebraMap B L g)).trans hfinrank_le
  have heval_A_const : ∀ z ∈ Z, ∀ u : A, MvPolynomial.eval z u.1 = MvPolynomial.eval z₀ u.1 := by
    intro z hz u
    obtain ⟨q, hq⟩ := u.2
    have h_z : ∀ x ∈ Z, MvPolynomial.eval x (MvPolynomial.aeval (krsPoly a) q) =
        MvPolynomial.eval b q := by
      intro x hx
      change (MvPolynomial.eval x).comp (MvPolynomial.aeval (krsPoly a)).toRingHom q = _
      have hhom : (MvPolynomial.eval x).comp (MvPolynomial.aeval (krsPoly a)).toRingHom =
          MvPolynomial.eval b := by
        ext i
        · simp
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.aeval_X, MvPolynomial.eval_X, krsPoly, map_prod, map_sub,
            MvPolynomial.eval_C]
          exact hZ x hx i
      rw [hhom]
    have hqu : MvPolynomial.aeval (krsPoly a) q = u.1 := hq
    rw [← hqu, h_z z hz, h_z z₀ hz₀]
  let ψ : A →+* K := (MvPolynomial.eval z₀).comp (Subalgebra.val A)
  let μ_K : Polynomial K := μ_A.map ψ
  have hμ_K_monic : μ_K.Monic := hμ_monic.map ψ
  have hμ_K_ne : μ_K ≠ 0 := hμ_K_monic.ne_zero
  have hμ_K_deg : μ_K.natDegree = μ_A.natDegree := hμ_monic.natDegree_map ψ
  have hroots : ∀ z ∈ Z, MvPolynomial.eval z g ∈ μ_K.roots := by
    intro z hz
    rw [Polynomial.mem_roots hμ_K_ne, Polynomial.IsRoot.def]
    have hψ_eq : ψ = (MvPolynomial.eval z).comp (Subalgebra.val A) := by
      ext u
      exact (heval_A_const z hz u).symm
    have heval_map : Polynomial.eval (MvPolynomial.eval z g) μ_K =
        MvPolynomial.eval z (Polynomial.aeval g μ_A) := by
      dsimp only [μ_K]
      rw [hψ_eq, Polynomial.eval_map, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
        Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp
    rw [heval_map, hμ_aeval, map_zero]
  have himg_sub : Z.image (fun z ↦ MvPolynomial.eval z g) ⊆ μ_K.roots.toFinset := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    exact Multiset.mem_toFinset.mpr (hroots z hz)
  calc
    #Z = #(Z.image (fun z ↦ MvPolynomial.eval z g)) :=
      (Finset.card_image_of_injOn hg_inj).symm
    _ ≤ μ_K.roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ μ_K.roots.card := Multiset.toFinset_card_le _
    _ ≤ μ_K.natDegree := Polynomial.card_roots' μ_K
    _ = μ_A.natDegree := hμ_K_deg
    _ ≤ s.factorial := hμ_deg

/-- Over any field `F`, if the shift matrix `a : Fin s → Fin s → F` has pairwise distinct entries
in every column (`a i j ≠ a i' j` for `i ≠ i'`), then any finite set `Z` of common solutions to
`∀ i, (∏ j, (x j - a i j)) = b i` has cardinality at most `s!`. -/
theorem card_solutions_krs_le_factorial {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (b : Fin s → F)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j)
    (Z : Finset (Fin s → F))
    (hZ : ∀ x ∈ Z, ∀ i : Fin s, (∏ j : Fin s, (x j - a i j)) = b i) :
    #Z ≤ s.factorial := by
  classical
  let K := AlgebraicClosure F
  let emb : (Fin s → F) → (Fin s → K) := fun x j ↦ algebraMap F K (x j)
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    ext j
    exact (algebraMap F K).injective (congr_fun hxy j)
  let Z_K : Finset (Fin s → K) := Z.image emb
  have ha_K : ∀ i i' j : Fin s, i ≠ i' →
      algebraMap F K (a i j) ≠ algebraMap F K (a i' j) :=
    fun i i' j hii' heq ↦ ha i i' j hii' ((algebraMap F K).injective heq)
  have hZ_K : ∀ y ∈ Z_K, ∀ i : Fin s,
      (∏ j : Fin s, (y j - algebraMap F K (a i j))) = algebraMap F K (b i) := by
    intro y hy i
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [emb, ← map_sub, ← map_prod]
    rw [hZ x hx i]
  rw [← Finset.card_image_of_injective Z hemb_inj]
  exact card_solutions_krs_algClosed_le_factorial
    (fun i j ↦ algebraMap F K (a i j)) (fun i ↦ algebraMap F K (b i)) ha_K Z_K hZ_K

/-- Over any field `F`, the solution set `krsSolutionSet a b` is finite whenever each column of
`a` has pairwise distinct entries. -/
theorem finite_krsSolutionSet {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (b : Fin s → F)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) :
    (krsSolutionSet a b).Finite := by
  by_contra hinf
  obtain ⟨Z, hZ_sub, hZ_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (s.factorial + 1)
  have hle := card_solutions_krs_le_factorial a b ha Z fun x hx ↦ hZ_sub hx
  omega

/-- Over any field `F`, if each column of `a : Fin s → Fin s → F` has pairwise distinct entries,
then the cardinal `(krsSolutionSet a b).ncard` is at most `s!`. -/
theorem ncard_krsSolutionSet_le_factorial {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (b : Fin s → F)
    (ha : ∀ i i' j : Fin s, i ≠ i' → a i j ≠ a i' j) :
    (krsSolutionSet a b).ncard ≤ s.factorial := by
  have hfin := finite_krsSolutionSet a b ha
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_solutions_krs_le_factorial a b ha hfin.toFinset fun x hx ↦
    (Set.Finite.mem_toFinset hfin).mp hx

/-- Rectangular index-type version of the Kollár–Rónyai–Szabó bound: given `ι`-many factored
equations in `κ`-many variables over `F` with `Fintype.card κ ≤ Fintype.card ι` and columnwise
distinct shifts `a : ι → κ → F`, any finite set `Z` of common solutions has cardinality at most
`(Fintype.card κ)!`. -/
theorem card_solutions_krs_rect_le_factorial {F : Type*} [Field F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (hle : Fintype.card κ ≤ Fintype.card ι)
    (a : ι → κ → F) (b : ι → F)
    (ha : ∀ i i' : ι, ∀ j : κ, i ≠ i' → a i j ≠ a i' j)
    (Z : Finset (κ → F))
    (hZ : ∀ x ∈ Z, ∀ i : ι, (∏ j : κ, (x j - a i j)) = b i) :
    #Z ≤ (Fintype.card κ).factorial := by
  classical
  let s := Fintype.card κ
  let eκ : κ ≃ Fin s := Fintype.equivFin κ
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let rowEmb : Fin s ↪ ι := (Fin.castLEEmb hle).trans eι.toEmbedding
  let a' : Fin s → Fin s → F := fun i j ↦ a (rowEmb i) (eκ.symm j)
  let b' : Fin s → F := fun i ↦ b (rowEmb i)
  have ha' : ∀ i i' j : Fin s, i ≠ i' → a' i j ≠ a' i' j :=
    fun i i' j hii' ↦ ha (rowEmb i) (rowEmb i') (eκ.symm j) (rowEmb.injective.ne hii')
  let varEquiv : (κ → F) ≃ (Fin s → F) := Equiv.arrowCongr eκ (Equiv.refl F)
  let Z' : Finset (Fin s → F) := Z.map varEquiv.toEmbedding
  have hZ' : ∀ y ∈ Z', ∀ i : Fin s, (∏ j : Fin s, (y j - a' i j)) = b' i := by
    intro y hy i
    rw [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change (∏ j : Fin s, (varEquiv x j - a' i j)) = b' i
    have hprod : (∏ j : Fin s, (varEquiv x j - a' i j)) =
        ∏ k : κ, (x k - a (rowEmb i) k) := by
      rw [← eκ.prod_comp]
      refine Fintype.prod_congr _ _ fun k ↦ ?_
      simp [varEquiv, a']
    rw [hprod, hZ x hx (rowEmb i)]
  rw [← Finset.card_map varEquiv.toEmbedding]
  exact card_solutions_krs_le_factorial a' b' ha' Z' hZ'

/-- Sharpness and non-vacuity witness over `ℚ`: when `a i j = i` and `b i = 0`, the solution set
`krsSolutionSet` consists of all permutations of `{0, …, s - 1}` and has exact cardinality `s!`. -/
theorem ncard_krsSolutionSet_diagonal_eq_factorial (s : ℕ) :
    (krsSolutionSet (fun i (_ : Fin s) ↦ (i.1 : ℚ)) (fun _ ↦ 0)).ncard = s.factorial := by
  let a : Fin s → Fin s → ℚ := fun i _ ↦ (i.1 : ℚ)
  let b : Fin s → ℚ := fun _ ↦ 0
  let toSol : Equiv.Perm (Fin s) → (Fin s → ℚ) := fun σ j ↦ ((σ j).1 : ℚ)
  have htoSol_inj : Function.Injective toSol := fun σ₁ σ₂ h ↦
    Equiv.ext fun j ↦ Fin.ext (Nat.cast_injective (congr_fun h j))
  have hset_eq : krsSolutionSet a b = Set.range toSol := by
    ext x
    simp only [mem_krsSolutionSet_iff, Set.mem_range]
    constructor
    · intro hx
      have hex : ∀ i : Fin s, ∃ j : Fin s, x j = (i.1 : ℚ) := fun i ↦ by
        have hi := hx i
        simp only [a, b, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero] at hi
        exact hi
      choose τ hτ using hex
      have hτ_inj : Function.Injective τ := fun i₁ i₂ heq ↦
        Fin.ext (Nat.cast_injective (by rw [← hτ i₁, heq, hτ i₂] : (i₁.1 : ℚ) = (i₂.1 : ℚ)))
      let σ : Equiv.Perm (Fin s) :=
        (Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)).symm
      refine ⟨σ, funext fun j ↦ ?_⟩
      have hτj : τ (σ j) = j := Equiv.ofBijective_apply_symm_apply τ _ j
      have hx_eq := hτ (σ j)
      rw [hτj] at hx_eq
      exact hx_eq.symm
    · rintro ⟨σ, rfl⟩ i
      simp only [toSol, a, b, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
      exact ⟨σ.symm i, by simp⟩
  rw [hset_eq, Set.ncard_range_of_injective htoSol_inj, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

end Papers.arxiv_2101_00715
