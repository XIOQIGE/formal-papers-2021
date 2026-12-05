module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John R. Doyle, Paul Fili, Trevor Hyde,
   "Dynatomic polynomials, necklace operators, and universal relations for dynamical units",
   arXiv:2108.09333 (v1), https://arxiv.org/abs/2108.09333. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09333.DynatomicMultiplicity

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Polynomiality of Dynatomic Polynomials over Fields

This module constructs the $n$-th dynatomic polynomial $\Phi_{f,n}(x) \in F[x]$ over any field $F$
from the Möbius products $\Phi_{f,n}^\pm(x)$ and root-multiplicity bounds in
`DynatomicMultiplicity.lean`, and proves the product identity
$f^n(x) - x = \prod_{d \mid n} \Phi_{f,d}(x)$.

## Main declarations
- `Papers.arxiv_2108_09333.dynatomicPolyField`: the $n$-th dynatomic polynomial
  $\Phi_{f,n}(x) \in F[x]$ over a field $F$.
- `Papers.arxiv_2108_09333.dynatomicNegProd_mul_dynatomicPolyField`: the defining
  factorization $\Phi_{f,n}^-(x) \Phi_{f,n}(x) = \Phi_{f,n}^+(x)$ over a field $F$.
- `Papers.arxiv_2108_09333.prod_dynatomicPolyField`: the Möbius product identity
  $\prod_{d \mid n} \Phi_{f,d}(x) = f^n(x) - x$ over a field $F$.

## Source correspondence
- Section 2.4 (`\eqref{eqn dynamic factor}`): `dynatomicPolyField`,
  `dynatomicNegProd_mul_dynatomicPolyField`, `prod_dynatomicPolyField`.
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial

section FieldPolynomiality

private lemma dynatomicNegProd_dvd_dynatomicPosProd_field {F : Type*} [Field F] {f : F[X]}
    (hf_deg : 2 ≤ f.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    dynatomicNegProd f n ∣ dynatomicPosProd f n := by
  classical
  let K := AlgebraicClosure F
  let φ : F →+* K := algebraMap F K
  have hf_lc : IsUnit f.leadingCoeff :=
    Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega))
  have hD_unit : IsUnit (dynatomicNegProd f n).leadingCoeff :=
    isUnit_leadingCoeff_dynatomicNegProd hf_deg hf_lc hn
  have hD0 : dynatomicNegProd f n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hD_unit.ne_zero
  let D₁ := dynatomicNegProd f n * Polynomial.C (dynatomicNegProd f n).leadingCoeff⁻¹
  have hD₁_monic : D₁.Monic := Polynomial.monic_mul_leadingCoeff_inv hD0
  suffices D₁ ∣ dynatomicPosProd f n from dvd_trans (dvd_mul_right _ _) this
  rw [← Polynomial.map_dvd_map φ φ.injective hD₁_monic]
  have hD₁m0 : D₁.map φ ≠ 0 := Polynomial.map_ne_zero hD₁_monic.ne_zero
  have hsplits : (D₁.map φ).Splits := IsAlgClosed.splits (D₁.map φ)
  rw [hsplits.eq_prod_roots]
  have hprod_dvd : ∀ ms : Multiset K,
      (∀ α ∈ ms, (Polynomial.X - Polynomial.C α) ^ ms.count α ∣ (dynatomicPosProd f n).map φ) →
      (ms.map fun α ↦ Polynomial.X - Polynomial.C α).prod ∣ (dynatomicPosProd f n).map φ := by
    intro ms
    induction hcard : ms.card using Nat.strong_induction_on generalizing ms with
    | ind k ih =>
      intro hms
      by_cases hemp : ms = 0
      · subst hemp; simp
      · obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hemp
        let rest := ms.filter (· ≠ α)
        have hms_eq : ms = Multiset.replicate (ms.count α) α + rest := by
          ext x
          by_cases hxa : x = α
          · subst hxa
            dsimp only [rest]
            rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_filter,
              ite_not, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_zero]
          · dsimp only [rest]
            rw [Multiset.count_add, Multiset.count_filter_of_pos (p := fun y ↦ y ≠ α) hxa,
              Multiset.count_eq_zero.mpr (fun h ↦ hxa (Multiset.mem_replicate.mp h).2), zero_add]
        have hlt_card : rest.card < k := by
          rw [← hcard, hms_eq, Multiset.card_add, Multiset.card_replicate]
          have : 0 < ms.count α := Multiset.count_pos.mpr hα
          omega
        have hrest_dvd : (rest.map fun x ↦ Polynomial.X - Polynomial.C x).prod ∣
            (dynatomicPosProd f n).map φ := by
          refine ih rest.card hlt_card rest rfl fun x hx ↦ ?_
          have hxm : x ∈ ms := (Multiset.mem_filter.mp hx).1
          have hcnt : rest.count x = ms.count x := by
            dsimp only [rest]
            exact Multiset.count_filter_of_pos (Multiset.mem_filter.mp hx).2
          rw [hcnt]
          exact hms x hxm
        have hα_dvd : (Polynomial.X - Polynomial.C α) ^ ms.count α ∣
            (dynatomicPosProd f n).map φ := hms α hα
        have hcop : IsCoprime ((Polynomial.X - Polynomial.C α) ^ ms.count α)
            (rest.map fun x ↦ Polynomial.X - Polynomial.C x).prod := by
          refine IsCoprime.pow_left ?_
          suffices ∀ rs : Multiset K, (∀ x ∈ rs, α ≠ x) →
              IsCoprime (Polynomial.X - Polynomial.C α)
                (rs.map fun x ↦ Polynomial.X - Polynomial.C x).prod from
            this rest fun x hx ↦ (Multiset.mem_filter.mp hx).2.symm
          intro rs hrs
          induction rs using Multiset.induction_on with
          | empty => exact isCoprime_one_right
          | cons b t iht =>
            rw [Multiset.map_cons, Multiset.prod_cons]
            exact IsCoprime.mul_right
              (Polynomial.pairwise_coprime_X_sub_C (fun x y hxy ↦ hxy)
                (hrs b (Multiset.mem_cons_self b t)))
              (iht fun x hx ↦ hrs x (Multiset.mem_cons_of_mem hx))
        conv_lhs => rw [hms_eq, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
          Multiset.prod_replicate]
        exact hcop.mul_dvd hα_dvd hrest_dvd
  have hDm0 : (dynatomicNegProd f n).map φ ≠ 0 := Polynomial.map_ne_zero hD0
  refine (Polynomial.isUnit_C.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr hD₁m0).isUnit).mul_left_dvd.mpr ?_
  refine hprod_dvd _ fun α _ ↦ ?_
  have hcnt_le : (D₁.map φ).roots.count α ≤ ((dynatomicNegProd f n).map φ).rootMultiplicity α := by
    rw [← Polynomial.count_roots ((dynatomicNegProd f n).map φ)]
    have hD₁_eq : D₁.map φ = (dynatomicNegProd f n).map φ *
        Polynomial.C (φ (dynatomicNegProd f n).leadingCoeff⁻¹) := by
      dsimp only [D₁]
      rw [Polynomial.map_mul, Polynomial.map_C]
    rw [hD₁_eq, Polynomial.roots_mul (hD₁_eq ▸ hD₁m0), Polynomial.roots_C, add_zero]
  have hg_deg : 2 ≤ (f.map φ).natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective φ.injective]
  have hfφ_lc : IsUnit (f.map φ).leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective φ.injective]
    exact hf_lc.map φ
  have hnonneg := moebius_sum_rootMultiplicity_nonneg (f.map φ) hg_deg α hn
  have hpos_mult : (((dynatomicPosProd f n).map φ).rootMultiplicity α : ℤ) =
      ∑ e ∈ n.divisors with ArithmeticFunction.moebius e = 1,
        (((f.map φ).polyIterate (n / e) - Polynomial.X).rootMultiplicity α : ℤ) := by
    rw [dynatomicPosProd_map, dynatomicPosProd_eq_prod]
    have hprod_ne : (∏ e ∈ n.divisors with ArithmeticFunction.moebius e = 1,
        ((f.map φ).polyIterate (n / e) - Polynomial.X)) ≠ 0 := by
      rw [← dynatomicPosProd_eq_prod]
      exact Polynomial.leadingCoeff_ne_zero.mp
        (isUnit_leadingCoeff_dynatomicPosProd hg_deg hfφ_lc hn).ne_zero
    generalize n.divisors.filter (fun e ↦ ArithmeticFunction.moebius e = 1) = S at hprod_ne ⊢
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha] at hprod_ne
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.rootMultiplicity_mul hprod_ne,
        Nat.cast_add, ih (right_ne_zero_of_mul hprod_ne)]
  have hneg_mult : (((dynatomicNegProd f n).map φ).rootMultiplicity α : ℤ) =
      ∑ e ∈ n.divisors with ArithmeticFunction.moebius e = -1,
        (((f.map φ).polyIterate (n / e) - Polynomial.X).rootMultiplicity α : ℤ) := by
    rw [dynatomicNegProd_map, dynatomicNegProd_eq_prod]
    have hneg_ne : (∏ e ∈ n.divisors with ArithmeticFunction.moebius e = -1,
        ((f.map φ).polyIterate (n / e) - Polynomial.X)) ≠ 0 := by
      rw [← dynatomicNegProd_eq_prod]
      exact Polynomial.leadingCoeff_ne_zero.mp
        (isUnit_leadingCoeff_dynatomicNegProd hg_deg hfφ_lc hn).ne_zero
    generalize n.divisors.filter (fun e ↦ ArithmeticFunction.moebius e = -1) = S at hneg_ne ⊢
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha] at hneg_ne
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.rootMultiplicity_mul hneg_ne,
        Nat.cast_add, ih (right_ne_zero_of_mul hneg_ne)]
  have hsum_split : ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℤ) *
      (((f.map φ).polyIterate (n / e) - Polynomial.X).rootMultiplicity α : ℤ) =
      (((dynatomicPosProd f n).map φ).rootMultiplicity α : ℤ) -
        (((dynatomicNegProd f n).map φ).rootMultiplicity α : ℤ) := by
    rw [hpos_mult, hneg_mult, ← Finset.sum_filter_add_sum_filter_not n.divisors
      (fun e ↦ ArithmeticFunction.moebius e = 1)]
    congr 1
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [(Finset.mem_filter.mp he).2, one_mul]
    · rw [← Finset.sum_filter_add_sum_filter_not
        (n.divisors.filter fun e ↦ ¬ ArithmeticFunction.moebius e = 1)
        (fun e ↦ ArithmeticFunction.moebius e = -1)]
      have hrest0 : ∑ x ∈ (n.divisors.filter fun e ↦ ¬ ArithmeticFunction.moebius e = 1).filter
          (fun e ↦ ¬ ArithmeticFunction.moebius e = -1),
          (ArithmeticFunction.moebius x : ℤ) *
            (((f.map φ).polyIterate (n / x) - Polynomial.X).rootMultiplicity α : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_filter, Finset.mem_filter] at hx
        have h0 : ArithmeticFunction.moebius x = 0 := by
          have habs := ArithmeticFunction.abs_moebius_le_one (n := x)
          rw [abs_le] at habs
          rcases Int.natAbs_eq (ArithmeticFunction.moebius x) with h | h <;> omega
        rw [h0, zero_mul]
      rw [hrest0, add_zero, ← Finset.sum_neg_distrib]
      have hfilt_eq : (n.divisors.filter fun e ↦ ¬ ArithmeticFunction.moebius e = 1).filter
          (fun e ↦ ArithmeticFunction.moebius e = -1) =
          n.divisors.filter (fun e ↦ ArithmeticFunction.moebius e = -1) := by
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨he, _⟩, hm1⟩
          exact ⟨he, hm1⟩
        · rintro ⟨he, hm1⟩
          exact ⟨⟨he, by omega⟩, hm1⟩
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [(Finset.mem_filter.mp he).2]
      ring
  have hle_pos : (D₁.map φ).roots.count α ≤ ((dynatomicPosProd f n).map φ).rootMultiplicity α := by
    omega
  exact dvd_trans (pow_dvd_pow _ hle_pos) (Polynomial.pow_rootMultiplicity_dvd _ α)

/-- Over a field `F`, the `n`-th dynatomic polynomial `Φ_{f,n}(x) ∈ F[X]`. -/
noncomputable def dynatomicPolyField {F : Type*} [Field F] (f : F[X]) (n : ℕ) : F[X] :=
  dynatomicPosProd f n / dynatomicNegProd f n

lemma dynatomicNegProd_mul_dynatomicPolyField {F : Type*} [Field F] {f : F[X]}
    (hf_deg : 2 ≤ f.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    dynatomicNegProd f n * dynatomicPolyField f n = dynatomicPosProd f n := by
  have hf_lc : IsUnit f.leadingCoeff :=
    Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega))
  have hD0 : dynatomicNegProd f n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp
    (isUnit_leadingCoeff_dynatomicNegProd hf_deg hf_lc hn).ne_zero
  obtain ⟨Q, hQ⟩ := dynatomicNegProd_dvd_dynatomicPosProd_field hf_deg hn
  dsimp only [dynatomicPolyField]
  rw [hQ, mul_div_cancel_left₀ _ hD0]

lemma prod_dynatomicPolyField {F : Type*} [Field F] {f : F[X]}
    (hf_deg : 2 ≤ f.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, dynatomicPolyField f d = f.polyIterate n - Polynomial.X := by
  classical
  let RF := RatFunc F
  let ι : F[X] →+* RF := algebraMap F[X] RF
  have hinj : Function.Injective ι := IsFractionRing.injective F[X] RF
  apply hinj
  rw [map_prod]
  let g : ℕ → RF := fun d ↦ ι (f.polyIterate d - Polynomial.X)
  let φ : ℕ → RF := fun d ↦ if 1 ≤ d then ι (dynatomicPolyField f d) else 1
  have hφ_eq : ∀ d > 0, φ d = ι (dynatomicPolyField f d) := fun d hd ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd hd hnot
  have hprod_eq : ∏ d ∈ n.divisors, ι (dynatomicPolyField f d) = ∏ d ∈ n.divisors, φ d := by
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    exact (hφ_eq d (Nat.pos_of_mem_divisors hd)).symm
  rw [hprod_eq]
  have hf_lc : IsUnit f.leadingCoeff :=
    Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega))
  have hmoeb_inv := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero
    (f := φ) (g := g)
    (fun d hd ↦ by
      rw [hφ_eq d hd]
      intro h0
      have hdvd := dynatomicNegProd_mul_dynatomicPolyField hf_deg hd
      rw [hinj (h0.trans (map_zero ι).symm), mul_zero] at hdvd
      have hN0 : dynatomicPosProd f d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp
        (isUnit_leadingCoeff_dynatomicPosProd hf_deg hf_lc hd).ne_zero
      exact hN0 hdvd.symm)
    (fun d hd ↦ by
      dsimp only [g]
      intro h0
      have hsub0 := hinj (h0.trans (map_zero ι).symm)
      have hdeg := (isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc hd).2
      rw [hsub0, Polynomial.natDegree_zero] at hdeg
      have : 0 < f.natDegree ^ d := Nat.pow_pos (by omega)
      omega)).mpr ?_
  · exact hmoeb_inv n hn
  · intro d hd
    rw [hφ_eq d hd]
    have hanti : ∏ x ∈ d.divisorsAntidiagonal, g x.2 ^ ArithmeticFunction.moebius x.1 =
        ∏ e ∈ d.divisors, g (d / e) ^ ArithmeticFunction.moebius e := by
      refine Finset.prod_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
      · intro x hx
        exact Nat.fst_mem_divisors_of_mem_antidiagonal hx
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Nat.mem_divisorsAntidiagonal.mp hx₁).1
        have h2 := (Nat.mem_divisorsAntidiagonal.mp hx₂).1
        rw [heq] at h1
        have hx2_pos : 0 < x₂.1 :=
          Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx₂)
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hx2_pos (h1.trans h2.symm))
      · intro e he
        refine ⟨(e, d / e), Nat.mem_divisorsAntidiagonal.mpr
          ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he), by omega⟩, rfl⟩
      · intro x hx
        have h1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hx1_pos : 0 < x.1 :=
          Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)
        have hdiv : d / x.1 = x.2 := by
          rw [← h1, Nat.mul_div_cancel_left _ hx1_pos]
        rw [hdiv]
    rw [hanti]
    have hmul_neg : ι (dynatomicNegProd f d) *
        ∏ e ∈ d.divisors, g (d / e) ^ ArithmeticFunction.moebius e =
        ι (dynatomicPosProd f d) := by
      dsimp only [g]
      rw [dynatomicPosProd_eq_prod, dynatomicNegProd_eq_prod, map_prod, map_prod]
      have hsplit : ∏ e ∈ d.divisors, ι (f.polyIterate (d / e) - Polynomial.X) ^
          ArithmeticFunction.moebius e =
          (∏ e ∈ d.divisors with ArithmeticFunction.moebius e = 1,
            ι (f.polyIterate (d / e) - Polynomial.X)) *
          (∏ e ∈ d.divisors with ArithmeticFunction.moebius e = -1,
            ι (f.polyIterate (d / e) - Polynomial.X))⁻¹ := by
        rw [← Finset.prod_filter_mul_prod_filter_not d.divisors
          (fun e ↦ ArithmeticFunction.moebius e = 1)]
        congr 1
        · refine Finset.prod_congr rfl fun e he ↦ ?_
          rw [(Finset.mem_filter.mp he).2, zpow_one]
        · rw [← Finset.prod_filter_mul_prod_filter_not
            (d.divisors.filter fun e ↦ ¬ ArithmeticFunction.moebius e = 1)
            (fun e ↦ ArithmeticFunction.moebius e = -1)]
          have hrest1 : ∏ x ∈ (d.divisors.filter fun e ↦ ¬ ArithmeticFunction.moebius e = 1).filter
              (fun e ↦ ¬ ArithmeticFunction.moebius e = -1),
              ι (f.polyIterate (d / x) - Polynomial.X) ^ ArithmeticFunction.moebius x = 1 := by
            refine Finset.prod_eq_one fun x hx ↦ ?_
            rw [Finset.mem_filter, Finset.mem_filter] at hx
            have h0 : ArithmeticFunction.moebius x = 0 := by
              have habs := ArithmeticFunction.abs_moebius_le_one (n := x)
              rw [abs_le] at habs
              rcases Int.natAbs_eq (ArithmeticFunction.moebius x) with h | h <;> omega
            rw [h0, zpow_zero]
          rw [hrest1, mul_one, ← Finset.prod_inv_distrib]
          have hfilt_eq : (d.divisors.filter fun e ↦ ¬ ArithmeticFunction.moebius e = 1).filter
              (fun e ↦ ArithmeticFunction.moebius e = -1) =
              d.divisors.filter (fun e ↦ ArithmeticFunction.moebius e = -1) := by
            ext e
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨he, _⟩, hm1⟩
              exact ⟨he, hm1⟩
            · rintro ⟨he, hm1⟩
              exact ⟨⟨he, by omega⟩, hm1⟩
          rw [hfilt_eq]
          refine Finset.prod_congr rfl fun e he ↦ ?_
          rw [(Finset.mem_filter.mp he).2, zpow_neg_one]
      have hneg0 : (∏ e ∈ d.divisors with ArithmeticFunction.moebius e = -1,
          ι (f.polyIterate (d / e) - Polynomial.X)) ≠ 0 := by
        rw [← map_prod]
        intro h0
        have hD0 := hinj (h0.trans (map_zero ι).symm)
        exact Polynomial.leadingCoeff_ne_zero.mp
          (isUnit_leadingCoeff_dynatomicNegProd hf_deg hf_lc hd).ne_zero hD0
      rw [hsplit, mul_comm (∏ e ∈ d.divisors with ArithmeticFunction.moebius e = 1, _),
        ← mul_assoc, mul_inv_cancel₀ hneg0, one_mul]
    have hneg0 : ι (dynatomicNegProd f d) ≠ 0 := by
      intro h0
      exact Polynomial.leadingCoeff_ne_zero.mp
        (isUnit_leadingCoeff_dynatomicNegProd hf_deg hf_lc hd).ne_zero
        (hinj (h0.trans (map_zero ι).symm))
    have hmul_poly : ι (dynatomicNegProd f d) * ι (dynatomicPolyField f d) =
        ι (dynatomicPosProd f d) := by
      rw [← map_mul, dynatomicNegProd_mul_dynatomicPolyField hf_deg hd]
    exact mul_left_cancel₀ hneg0 (hmul_neg.trans hmul_poly.symm)

end FieldPolynomiality

end Papers.arxiv_2108_09333
