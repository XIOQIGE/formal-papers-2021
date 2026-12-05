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

public import Papers.arxiv_2108_09333.DynamicalUnits

import Mathlib.RingTheory.Valuation.LocalSubring
import Papers.arxiv_2108_09333.Cyclotomic105Example
import Papers.arxiv_2108_09333.NecklaceExamples

/-!
# Explicit Cyclotomic-Dynatomic Examples and Generic Necessity

Formalization of Examples 1.3, 3.14, and 3.2 (``) of
Doyle–Fili–Hyde (`arXiv:2108.09333v1`) under standard Lean axioms:
- **Example 1.3**: `example_105_dynatomic_divisibility` ($d = 105$, $n \in \{1, 2, 3, 4, 6, 8\}$).
- **Example 3.14 (``)**: `example_65_dynatomic_divisibility` ($n = 65$,
  $d = 440512358437$ with $m \le 47$ and the three squarefree covering arrangements
  $d_1, d_2, d_3$).
- **Example 3.2 (``)**:
  `not_dynatomicPoly_dvd_sub_one_generic_of_one_or_eq`,
  `not_dynatomicPoly_dvd_sub_one_generic_of_char_dvd`,
  `not_dynatomicPoly_dvd_sub_one_generic_of_not_char_dvd`, and
  `not_dynatomicPoly_dvd_sub_one_generic` showing unconditionally that when $n \mid d$,
  $\Phi_{f,n}(x)$ does not generically divide $\Phi_{f,d}(x) - 1$ over any field $K$.

-/

@[expose] public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial
open Polynomial
open ArithmeticFunction (moebius)

section Helpers

private lemma monic_X_pow_add_C {S : Type*} [CommRing S] {k : ℕ} (hk : 2 ≤ k)
    (c : S) : (X ^ k + C c : S[X]).Monic :=
  monic_X_pow_add
    (lt_of_le_of_lt (degree_C_le (a := c)) (WithBot.coe_lt_coe.mpr (by omega : 0 < k)))

private lemma monic_X_pow_add_C_mul_X {S : Type*} [CommRing S] {k : ℕ} (hk : 2 ≤ k)
    (c : S) : (X ^ k + C c * X : S[X]).Monic :=
  monic_X_pow_add (lt_of_le_of_lt (degree_C_mul_X_le c) (WithBot.coe_lt_coe.mpr (by omega : 1 < k)))

private lemma natDegree_X_pow_add_of_degree_lt {S : Type*} [Semiring S] [Nontrivial S] {k : ℕ}
    {q : S[X]} (hq : q.degree < k) : (X ^ k + q).natDegree = k := by
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private lemma isUnit_lc_of_natDegree_ge_two {F : Type*} [Field F] {f : F[X]}
    (hf_deg : 2 ≤ f.natDegree) : IsUnit f.leadingCoeff :=
  Ne.isUnit (leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [h0, natDegree_zero] at hf_deg; omega)

private lemma natDegree_X_pow_add_C {S : Type*} [CommRing S] [Nontrivial S] {k : ℕ} (hk : 2 ≤ k)
    (c : S) : (X ^ k + C c : S[X]).natDegree = k :=
  natDegree_X_pow_add_of_degree_lt
    (lt_of_le_of_lt (degree_C_le (a := c)) (WithBot.coe_lt_coe.mpr (by omega : 0 < k)))

private lemma natDegree_X_pow_add_C_mul_X {S : Type*} [CommRing S] [Nontrivial S] {k : ℕ}
    (hk : 2 ≤ k) (c : S) : (X ^ k + C c * X : S[X]).natDegree = k :=
  natDegree_X_pow_add_of_degree_lt
    (lt_of_le_of_lt (degree_C_mul_X_le c) (WithBot.coe_lt_coe.mpr (by omega : 1 < k)))

private lemma two_le_natDegree_polyIterate {F : Type*} [Field F] {f : F[X]}
    (hf_deg : 2 ≤ f.natDegree) {r : ℕ} (hr : 1 ≤ r) : 2 ≤ (f.polyIterate r).natDegree := by
  rw [natDegree_polyIterate]; exact le_trans hf_deg (Nat.le_self_pow (by omega) _)

private lemma polyIterate_eval_eq_of_dynatomicPoly_eval_eq_zero {F : Type*} [Field F]
    {f : F[X]} (hf_deg : 2 ≤ f.natDegree) {n : ℕ} (hn : 1 ≤ n)
    {α : F} (hα : (dynatomicPoly f n).eval α = 0) : (f.polyIterate n).eval α = α := by
  obtain ⟨U, hU⟩ : dynatomicPoly f n ∣ f.polyIterate n - X :=
    (prod_dynatomicPoly hf_deg (isUnit_lc_of_natDegree_ge_two hf_deg) hn) ▸
      Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)
  have hev := congr_arg (eval α) hU
  rwa [eval_sub, eval_X, eval_mul, hα, zero_mul, sub_eq_zero] at hev

private lemma polyIterate_mul_eval_of_fixed {F : Type*} [Field F] (f : F[X])
    {r : ℕ} {x : F} (hfix : (f.polyIterate r).eval x = x) (t : ℕ) :
    (f.polyIterate (t * r)).eval x = x := by
  induction t with | zero => simp | succ k ihk =>
    rw [Nat.succ_mul, polyIterate_add, eval_comp, hfix, ihk]

private lemma polyIterate_mul_derivative_eval_of_fixed {F : Type*} [Field F] (f : F[X])
    {r : ℕ} {x : F} (hfix : (f.polyIterate r).eval x = x) (t : ℕ) :
    ((f.polyIterate (t * r)).derivative).eval x = (((f.polyIterate r).derivative).eval x) ^ t := by
  induction t with | zero => simp | succ t iht =>
    rw [Nat.succ_mul, polyIterate_add, derivative_comp, eval_mul, eval_comp, hfix, iht, pow_succ']

end Helpers

/-! ### Examples 1.3 and 3.14: Explicit universal dynatomic divisibilities -/

section ExplicitExamples

/-- Example 1.3: for any `f ∈ R[X]` of degree at least `2` with unit leading coefficient,
`Φ_{f,1,n}(x) ∣ Φ_{f,105}(x) - 1` for `n ∈ {1, 2, 3, 4, 6, 8}` and
`Φ_{f,0,n}(x) ∣ Φ_{f,105}(x) - 1` for `n ∈ {2, 4, 6, 8}`. -/
theorem example_105_dynatomic_divisibility {R : Type*} [CommRing R]
    {f : R[X]} (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) :
    (∀ n ∈ ({1, 2, 3, 4, 6, 8} : Finset ℕ), genDynatomicPoly f 1 n ∣ dynatomicPoly f 105 - 1) ∧
    (∀ n ∈ ({2, 4, 6, 8} : Finset ℕ), genDynatomicPoly f 0 n ∣ dynatomicPoly f 105 - 1) := by
  have hsf105 : Squarefree (105 : ℕ) := by
    rw [Nat.squarefree_iff_prime_squarefree]; intro p hp hp2
    have hle : p * p ≤ 105 := Nat.le_of_dvd (by decide) hp2
    have hp2' := hp.two_le; have hp11 : p ≤ 11 := by nlinarith
    interval_cases p <;> norm_num at hp2
  have hcore105 : core 105 = 105 := dvd_antisymm (core_dvd 105)
    ((UniqueFactorizationMonoid.dvd_radical_iff hsf105.isRadical (by decide)).mpr (dvd_refl 105))
  have hcoc105 : cocore 105 = 1 := by change 105 / core 105 = 1; rw [hcore105]
  have hdvd105 := X_pow_sub_one_dvd_necklacePoly_105.2; refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [← genDynatomicPoly_zero f 105]; exact genDynatomicPoly_dvd_genDynatomicPoly_sub_one
      hf_deg hf_lc (by decide) (by fin_cases hn <;> decide) (Or.inl (by decide))
      (by rw [hcoc105]) (hdvd105 n hn)
  · rw [← genDynatomicPoly_zero f 105]; exact genDynatomicPoly_dvd_genDynatomicPoly_sub_one
      hf_deg hf_lc (by decide) (by fin_cases hn <;> decide) (Or.inr (by fin_cases hn <;> decide))
      (by rw [hcoc105]; decide) (hdvd105 n (by fin_cases hn <;> decide))

/-- Example 3.14: for any `f ∈ R[X]` of degree at least `2` with unit leading coefficient,
`Φ_{f,m,65}(x) ∣ Φ_{f,440512358437}(x) - 1` for all `m ≤ 47`, and
`Φ_{f,m,65}(x) ∣ Φ_{f,d_i}(x) - 1` for `m ∈ {0, 1}` and each
`d_i ∈ {157 * 181 * 337 * 389, 79 * 181 * 389, 47 * 109 * 151 * 157 * 317 * 337}`. -/
theorem example_65_dynatomic_divisibility {R : Type*} [CommRing R]
    {f : R[X]} (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) :
    (∀ m : ℕ, m ≤ 47 → genDynatomicPoly f m 65 ∣ dynatomicPoly f 440512358437 - 1) ∧
    (∀ m ∈ ({0, 1} : Finset ℕ), ∀ d ∈ ({157 * 181 * 337 * 389, 79 * 181 * 389,
        47 * 109 * 151 * 157 * 317 * 337} : Finset ℕ),
        genDynatomicPoly f m 65 ∣ dynatomicPoly f d - 1) := by
  obtain ⟨hcoc_big, _, hdvd_big⟩ := example_65_covering
  obtain ⟨⟨hcoc1, hdvd1⟩, ⟨hcoc2, hdvd2⟩, ⟨hcoc3, hdvd3⟩⟩ := example_65_arrangements
  refine ⟨fun m hm ↦ ?_, fun m hm d hd ↦ ?_⟩
  · rw [← genDynatomicPoly_zero f 440512358437]; exact genDynatomicPoly_dvd_genDynatomicPoly_sub_one
      hf_deg hf_lc (by norm_num) (by decide) (Or.inr (by norm_num))
      (by rw [hcoc_big]; simpa using hm) hdvd_big
  · have hm_le : m ≤ 1 := by fin_cases hm <;> decide
    have hstep : ∀ d : ℕ, 1 ≤ d → ¬ (65 ∣ d) → cocore d = 1 →
        ((X ^ 65 - 1 : ℚ[X]) ∣ necklacePoly d) →
        genDynatomicPoly f m 65 ∣ dynatomicPoly f d - 1 := fun d hd1 hnd hcoc hdvd ↦ by
      rw [← genDynatomicPoly_zero f d]; exact genDynatomicPoly_dvd_genDynatomicPoly_sub_one
        hf_deg hf_lc hd1 (by decide) (Or.inr hnd) (by rw [hcoc]; simpa using hm_le) hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> exact hstep _ (by norm_num) (by norm_num) ‹_› ‹_›

end ExplicitExamples

/-! ### Example 3.2: Generic necessity of `m > c ∨ ¬ (n ∣ d)` -/

section NecessaryCondition

private lemma one_le_natDegree_dynatomicPoly {F : Type*} [Field F] {f : F[X]}
    (hf_deg : 2 ≤ f.natDegree) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (dynatomicPoly f n).natDegree := by
  have hf_lc := isUnit_lc_of_natDegree_ge_two hf_deg; set deg := f.natDegree
  have hdeg_eq := congr_arg natDegree (dynatomicNegProd_mul_dynatomicPoly hf_deg hf_lc hn)
  rw [natDegree_mul
    (leadingCoeff_ne_zero.mp (isUnit_leadingCoeff_dynatomicNegProd hf_deg hf_lc hn).ne_zero)
    (leadingCoeff_ne_zero.mp (isUnit_leadingCoeff_dynatomicPoly hf_deg hf_lc hn).ne_zero)]
    at hdeg_eq
  have hdeg_prod : ∀ s : Finset ℕ, (∀ e ∈ s, e ∣ n) →
      (∏ e ∈ s, (f.polyIterate (n / e) - X)).natDegree = ∑ e ∈ s, deg ^ (n / e) := fun s hs ↦ by
    induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_dvd := hs a (Finset.mem_insert_self a s)
      have h1 := isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc
        (Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) (Nat.pos_of_dvd_of_pos ha_dvd (by omega)))
      have hne : (∏ e ∈ s, (f.polyIterate (n / e) - X)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun e he ↦ leadingCoeff_ne_zero.mp
          (isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc (Nat.div_pos (Nat.le_of_dvd
            (by omega) (hs e (Finset.mem_insert_of_mem he)))
            (Nat.pos_of_dvd_of_pos (hs e (Finset.mem_insert_of_mem he)) (by omega)))).1.ne_zero
      rw [natDegree_mul (leadingCoeff_ne_zero.mp h1.1.ne_zero) hne, h1.2,
        ih fun e he ↦ hs e (Finset.mem_insert_of_mem he)]
  change (∏ e ∈ n.divisors with moebius e = -1, (f.polyIterate (n / e) - X)).natDegree +
      (dynatomicPoly f n).natDegree =
    (∏ e ∈ n.divisors with moebius e = 1, (f.polyIterate (n / e) - X)).natDegree at hdeg_eq
  rw [hdeg_prod _ (fun _ he ↦ Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1),
    hdeg_prod _ (fun _ he ↦ Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1)] at hdeg_eq
  have hpos_ge : deg ^ n ≤ ∑ e ∈ n.divisors with moebius e = 1, deg ^ (n / e) := by
    simpa [Nat.div_one] using Finset.single_le_sum (f := fun e ↦ deg ^ (n / e))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr
        ⟨Nat.one_mem_divisors.mpr (by omega), ArithmeticFunction.moebius_apply_one⟩)
  have hneg_lt : (∑ e ∈ n.divisors with moebius e = -1, deg ^ (n / e)) < deg ^ n := by
    let S := n.divisors.filter fun e ↦ moebius e = -1
    have hinj : Set.InjOn (fun e ↦ n / e) S := fun e₁ he₁ e₂ he₂ hdiv ↦ by
      have hd₁ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1
      have hd₂ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).1
      exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (by omega) hd₂)
        (Nat.pos_of_dvd_of_pos hd₂ (by omega)))
        (((congr_arg (· * e₁) hdiv).symm.trans (Nat.div_mul_cancel hd₁)).trans
          (Nat.div_mul_cancel hd₂).symm)
    have hsub : S.image (fun e ↦ n / e) ⊆ Finset.range n := fun q hq ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq; rw [Finset.mem_filter, Nat.mem_divisors] at he
      have he1 : e ≠ 1 := fun h1 ↦ by simp [h1] at he
      exact Finset.mem_range.mpr
        (Nat.div_lt_self (by omega) (by have := Nat.pos_of_dvd_of_pos he.1.1 (by omega); omega))
    have hgeom : ∀ m : ℕ, 1 ≤ m → (deg - 1) * ∑ q ∈ Finset.range m, deg ^ q < deg ^ m := by
      intro m hm; induction m with | zero => omega | succ m ih =>
        have hstep : (deg - 1) * deg ^ m + deg ^ m = deg ^ (m + 1) := by
          calc _ = (deg - 1 + 1) * deg ^ m := by ring
            _ = _ := by rw [Nat.sub_add_cancel (by omega), pow_succ']
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp; omega
        · rw [Finset.sum_range_succ, Nat.mul_add]; linarith [ih hm_pos]
    exact lt_of_le_of_lt ((Finset.sum_image hinj).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _))
      (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) (hgeom n hn))
  omega

private lemma dynatomicPoly_iterate_eq_prod {F : Type*} [Field F] {f : F[X]}
    (hf_deg : 2 ≤ f.natDegree) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    dynatomicPoly (f.polyIterate n) m =
      ∏ e ∈ (n * m).divisors with e / Nat.gcd e n = m, dynatomicPoly f e := by
  have hf_lc := isUnit_lc_of_natDegree_ge_two hf_deg
  have hfn_deg := two_le_natDegree_polyIterate hf_deg hn
  have hfn_lc : IsUnit (f.polyIterate n).leadingCoeff := by
    have h1 := isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc hn
    have hlt : (X : F[X]).natDegree < (f.polyIterate n).natDegree := by
      rw [natDegree_X]; exact lt_of_lt_of_le Nat.one_lt_two hfn_deg
    have hsub : (f.polyIterate n - X).leadingCoeff = (f.polyIterate n).leadingCoeff := by
      rw [leadingCoeff, natDegree_sub_eq_left_of_natDegree_lt hlt, coeff_sub,
        coeff_X_of_ne_one (by omega), sub_zero]; rfl
    exact hsub ▸ h1.1
  have hpart : ∀ r : ℕ, 1 ≤ r →
      (∏ j ∈ r.divisors, ∏ e ∈ (n * r).divisors with e / Nat.gcd e n = j, dynatomicPoly f e) =
      ∏ e ∈ (n * r).divisors, dynatomicPoly f e := fun r hr ↦
    Finset.prod_fiberwise_of_maps_to (fun e he ↦ by
      rw [Nat.mem_divisors] at he ⊢; obtain ⟨c, hc⟩ := he.1
      have hg_pos : 0 < Nat.gcd e n := Nat.gcd_pos_of_pos_right e (by omega)
      have hdvd_mul : (e / Nat.gcd e n) * Nat.gcd e n ∣ (r * (n / Nat.gcd e n)) * Nat.gcd e n := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left e n), mul_assoc,
          Nat.div_mul_cancel (Nat.gcd_dvd_right e n), mul_comm r n]; exact ⟨c, hc⟩
      exact ⟨(Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_right
        (Nat.dvd_of_mul_dvd_mul_right hg_pos hdvd_mul), (by omega : r ≠ 0)⟩) _
  revert hm; induction m using Nat.strong_induction_on with | ind r ih =>
    intro hr; have hprod1 := prod_dynatomicPoly hfn_deg hfn_lc hr
    rw [← polyIterate_mul, ← prod_dynatomicPoly hf_deg hf_lc (Nat.mul_pos hn hr), ← hpart r hr]
      at hprod1
    have hr_mem := Nat.mem_divisors.mpr ⟨dvd_refl r, (by omega : r ≠ 0)⟩
    rw [← Finset.mul_prod_erase r.divisors _ hr_mem, ← Finset.mul_prod_erase r.divisors _ hr_mem]
      at hprod1
    have hrest : (∏ j ∈ r.divisors.erase r, dynatomicPoly (f.polyIterate n) j) =
        ∏ j ∈ r.divisors.erase r,
          ∏ e ∈ (n * r).divisors with e / Nat.gcd e n = j, dynatomicPoly f e := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_; rw [Finset.mem_erase, Nat.mem_divisors] at hj
      rw [ih j (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hj.2.1) hj.1)
        (Nat.pos_of_dvd_of_pos hj.2.1 (by omega))]
      congr 1; ext e; simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨⟨hej, _⟩, hgcd⟩ ↦ ⟨⟨dvd_trans hej (Nat.mul_dvd_mul_left n hj.2.1),
        Nat.mul_ne_zero (by omega : n ≠ 0) (by omega : r ≠ 0)⟩, hgcd⟩,
        fun ⟨_, hgcd⟩ ↦ ⟨⟨?_, Nat.mul_ne_zero (by omega : n ≠ 0)
          (ne_zero_of_dvd_ne_zero hj.2.2 hj.2.1)⟩, hgcd⟩⟩
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left e n), hgcd, mul_comm n j]
      exact mul_dvd_mul_left j (Nat.gcd_dvd_right e n)
    rw [hrest] at hprod1
    have hrest_ne : (∏ j ∈ r.divisors.erase r,
          ∏ e ∈ (n * r).divisors with e / Nat.gcd e n = j, dynatomicPoly f e) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun e he ↦ by
        rw [Finset.mem_filter, Nat.mem_divisors] at he
        exact leadingCoeff_ne_zero.mp (isUnit_leadingCoeff_dynatomicPoly hf_deg hf_lc
          (Nat.pos_of_dvd_of_pos he.1.1 (Nat.mul_pos (by omega) (by omega)))).ne_zero
    exact mul_right_cancel₀ hrest_ne hprod1

private lemma dynatomicPoly_dvd_dynatomicPoly_iterate {F : Type*} [Field F] {f : F[X]}
    (hf_deg : 2 ≤ f.natDegree) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    dynatomicPoly f (n * m) ∣ dynatomicPoly (f.polyIterate n) m := by
  rw [dynatomicPoly_iterate_eq_prod hf_deg hn hm]
  refine Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_refl (n * m), Nat.mul_ne_zero (by omega) (by omega)⟩, ?_⟩)
  rw [Nat.gcd_eq_right (dvd_mul_right n m), Nat.mul_div_cancel_left m (by omega)]

private lemma away_localization_dvd_specialize {R L E : Type*} [CommRing R] [IsDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] [Field E]
    {fR : R[X]} {n d : ℕ} (hk : 2 ≤ fR.natDegree) (hn : 1 ≤ n)
    (ak : R) (hak_lc : fR.leadingCoeff = ak) (hak_ne : ak ≠ 0)
    (hdvd : dynatomicPoly (fR.map (algebraMap R L)) n ∣
      dynatomicPoly (fR.map (algebraMap R L)) d - 1)
    (ev : R →+* E) (hev_ak : IsUnit (ev ak)) :
    dynatomicPoly (fR.map ev) n ∣ dynatomicPoly (fR.map ev) d - 1 := by
  let S := Localization.Away ak; let ιRS : R →+* S := algebraMap R S
  have hinj_RS : Function.Injective ιRS :=
    IsLocalization.injective S (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hak_ne))
  let fS : S[X] := fR.map ιRS
  have hfS_deg : 2 ≤ fS.natDegree := by
    rw [natDegree_map_eq_of_injective hinj_RS]; exact hk
  have hfS_lc : IsUnit fS.leadingCoeff := by
    dsimp only [fS]; rw [leadingCoeff_map_of_injective hinj_RS, hak_lc]
    exact IsLocalization.Away.algebraMap_isUnit ak
  have hak_L : IsUnit (algebraMap R L ak) := IsUnit.mk0 _ (map_ne_zero_of_mem_nonZeroDivisors _
    (FaithfulSMul.algebraMap_injective R L) (mem_nonZeroDivisors_of_ne_zero hak_ne))
  let ιSL : S →+* L := IsLocalization.Away.lift ak hak_L
  have hcomp_SL : ιSL.comp ιRS = algebraMap R L := IsLocalization.Away.lift_comp ak hak_L
  have hinj_SL : Function.Injective ιSL := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro x hx
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers ak) x
    dsimp only at hx ⊢
    have hmul := congr_arg (· * algebraMap R L s.1) hx
    have hspec := congr_arg ιSL (IsLocalization.mk'_spec' S r s)
    rw [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hcomp_SL, mul_comm] at hspec
    rw [hspec, zero_mul] at hmul
    rw [FaithfulSMul.algebraMap_injective R L (hmul.trans (map_zero _).symm),
      IsLocalization.mk'_zero]
  let u : Sˣ := (isUnit_leadingCoeff_dynatomicPoly hfS_deg hfS_lc hn).unit
  have hpoly_mon : (C (u⁻¹ : Sˣ).1 * dynatomicPoly fS n).Monic :=
    monic_of_natDegree_le_of_coeff_eq_one _ (natDegree_C_mul_le _ _) (by
      rw [coeff_C_mul, ← leadingCoeff]; exact u.inv_mul)
  have hS_dvd : dynatomicPoly fS n ∣ dynatomicPoly fS d - 1 := by
    refine dvd_trans (dvd_mul_left (dynatomicPoly fS n) (C (u⁻¹ : Sˣ).1)) ?_
    rw [← map_dvd_map ιSL hinj_SL hpoly_mon, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_one, dynatomicPoly_map ιSL hfS_deg hfS_lc n,
      dynatomicPoly_map ιSL hfS_deg hfS_lc d,
      show fS.map ιSL = fR.map (algebraMap R L) by dsimp only [fS]; rw [map_map, hcomp_SL]]
    obtain ⟨Q, hQ⟩ := hdvd; refine ⟨C (ιSL u.1) * Q, ?_⟩
    rw [← mul_assoc _ (C _) Q, mul_right_comm ((C (u⁻¹ : Sˣ).1).map ιSL) _ (C _),
      ← Polynomial.map_C, ← Polynomial.map_mul, ← C_mul, Units.inv_mul, C_1,
      Polynomial.map_one, one_mul, hQ]
  let evS : S →+* E := IsLocalization.Away.lift ak hev_ak
  have hE_dvd := map_dvd evS hS_dvd; rwa [Polynomial.map_sub, Polynomial.map_one,
    dynatomicPoly_map evS hfS_deg hfS_lc n, dynatomicPoly_map evS hfS_deg hfS_lc d,
    show fS.map evS = fR.map ev by dsimp only [fS]; rw [map_map, IsLocalization.Away.lift_comp]]
    at hE_dvd

private lemma genericPoly_dvd_specialize {K E : Type*} [Field K] [Field E] [Algebra K E]
    {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hdvd : let R := MvPolynomial (Fin (k + 1)) K; let L := FractionRing R
      let fL : L[X] := (genericPoly K k).map (algebraMap R L)
      dynatomicPoly fL n ∣ dynatomicPoly fL d - 1)
    {f : E[X]} (hf_deg : f.natDegree = k) (hf_monic : f.Monic) :
    dynatomicPoly f n ∣ dynatomicPoly f d - 1 := by
  dsimp only at hdvd
  set ak : MvPolynomial (Fin (k + 1)) K := MvPolynomial.X ⟨k, Nat.lt_succ_self k⟩
  set fR : (MvPolynomial (Fin (k + 1)) K)[X] := genericPoly K k
  let ev : MvPolynomial (Fin (k + 1)) K →+* E :=
    MvPolynomial.eval₂Hom (algebraMap K E) fun i : Fin (k + 1) ↦ f.coeff i.val
  have hev_ak : IsUnit (ev ak) := by
    rw [show ev ak = f.leadingCoeff by
      dsimp only [ev, ak]; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, leadingCoeff,
        hf_deg]]
    exact monic_isUnit_lc hf_monic
  have hspec := away_localization_dvd_specialize (fR := fR)
    (by dsimp only [fR]; rw [natDegree_genericPoly]; exact hk) hn
    ak (by dsimp only [fR, ak]; exact leadingCoeff_genericPoly K k)
    (by dsimp only [ak]; exact MvPolynomial.X_ne_zero _) hdvd ev hev_ak
  dsimp only [fR] at hspec
  rwa [genericPoly_map_eval (algebraMap K E) f hf_deg.le] at hspec

private lemma not_dvd_of_common_root_algClosed {K E : Type*} [Field K] [Field E] [Algebra K E]
    {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hgen : let R := MvPolynomial (Fin (k + 1)) K; let L := FractionRing R
      let fL : L[X] := (genericPoly K k).map (algebraMap R L)
      dynatomicPoly fL n ∣ dynatomicPoly fL d - 1)
    {f : E[X]} (hf_deg : f.natDegree = k) (hf_monic : f.Monic)
    {α : E} (hαn : (dynatomicPoly f n).eval α = 0)
    (hαd : (dynatomicPoly f d).eval α = 0) : False := by
  have h1 := eval_eq_one_of_dvd_sub_one (genericPoly_dvd_specialize hk hn hgen hf_deg hf_monic) hαn
  rw [hαd] at h1; exact zero_ne_one h1

private lemma exists_root_dynatomicPoly {E : Type*} [Field E] [IsAlgClosed E] {f : E[X]}
    (hf_deg : 2 ≤ f.natDegree) {n : ℕ} (hn : 1 ≤ n) : ∃ α : E, (dynatomicPoly f n).eval α = 0 :=
  IsAlgClosed.exists_root (dynatomicPoly f n) (by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp
      (isUnit_leadingCoeff_dynatomicPoly hf_deg (isUnit_lc_of_natDegree_ge_two hf_deg) hn).ne_zero)]
    exact Nat.cast_ne_zero.mpr (by have := one_le_natDegree_dynatomicPoly hf_deg hn; omega))

private lemma dynatomicPoly_eq_zero_of_exact_period_and_iterate {F : Type*} [Field F]
    {f : F[X]} (hf_deg : 2 ≤ f.natDegree) {n d : ℕ} (hn : 1 ≤ n) (hnd_lt : n < d) (hnd : n ∣ d)
    {α : F} (hfix_n : (f.polyIterate n).eval α = α)
    (hexact : ∀ r : ℕ, 1 ≤ r → r < n → r ∣ n → (f.polyIterate r).eval α ≠ α)
    (hiter_dn : (dynatomicPoly (f.polyIterate n) (d / n)).eval α = 0) :
    (dynatomicPoly f d).eval α = 0 := by
  have hdn_pos : 1 ≤ d / n := Nat.div_pos (Nat.le_of_dvd (by omega) hnd) (by omega)
  rw [dynatomicPoly_iterate_eq_prod hf_deg hn hdn_pos, Nat.mul_div_cancel' hnd, eval_prod,
    Finset.prod_eq_zero_iff] at hiter_dn
  obtain ⟨e, he_mem, hαe⟩ := hiter_dn; rw [Finset.mem_filter, Nat.mem_divisors] at he_mem
  have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_mem.1.1 (by omega)
  have hfix_e := polyIterate_eval_eq_of_dynatomicPoly_eval_eq_zero hf_deg he_pos hαe
  have hdiv_eq := he_mem.2; clear he_mem
  have hn_dvd_e : n ∣ e := by
    set g := Nat.gcd e n; have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right e (by omega)
    refine Nat.gcd_eq_right_iff_dvd.mp (by
      by_contra hne; refine hexact g hg_pos
        (lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right e n)) hne)
        (Nat.gcd_dvd_right e n) ?_
      have hbez := Nat.gcd_eq_gcd_ab e n; dsimp only [g] at hg_pos
      have he0 : (0 : ℤ) ≤ e := Nat.cast_nonneg e
      have hn0 : (0 : ℤ) < n := Nat.cast_pos.mpr (by omega)
      rcases le_or_gt (Nat.gcdA e n) 0 with ha0 | ha0
      · have hb0 : 0 ≤ Nat.gcdB e n := by
          have : (0 : ℤ) < Nat.gcd e n := Nat.cast_pos.mpr hg_pos; nlinarith
        have h2 : n * (Nat.gcdB e n).natAbs = g + e * (Nat.gcdA e n).natAbs := by
          zify [Int.ofNat_natAbs_of_nonpos ha0, Int.ofNat_natAbs_of_nonneg hb0]; linarith
        have h_lhs := polyIterate_mul_eval_of_fixed f hfix_n (Nat.gcdB e n).natAbs
        rwa [mul_comm, h2, polyIterate_add, eval_comp, mul_comm e _,
          polyIterate_mul_eval_of_fixed f hfix_e] at h_lhs
      · have hb0 : Nat.gcdB e n ≤ 0 := by
          have hgle : (Nat.gcd e n : ℤ) ≤ e := Nat.cast_le.mpr (Nat.gcd_le_left n (by omega))
          have h1 : (1 : ℤ) ≤ Nat.gcdA e n := by omega
          nlinarith
        have h1 : e * (Nat.gcdA e n).natAbs = g + n * (Nat.gcdB e n).natAbs := by
          zify [Int.ofNat_natAbs_of_nonneg ha0.le, Int.ofNat_natAbs_of_nonpos hb0]; linarith
        have h_lhs := polyIterate_mul_eval_of_fixed f hfix_e (Nat.gcdA e n).natAbs
        rwa [mul_comm, h1, polyIterate_add, eval_comp, mul_comm n _,
          polyIterate_mul_eval_of_fixed f hfix_n] at h_lhs)
  rw [Nat.gcd_eq_right hn_dvd_e] at hdiv_eq
  rwa [show e = d by rw [← Nat.div_mul_cancel hn_dvd_e, hdiv_eq, Nat.div_mul_cancel hnd]] at hαe

private lemma dynatomicPoly_eval_eq_zero_of_primitiveRoot_multiplier {E : Type*} [Field E]
    {f : E[X]} (hf_deg : 2 ≤ f.natDegree) {n d q : ℕ} (hn : 1 ≤ n) (hnd_lt : n < d)
    (hnd : n ∣ d) (hq : 2 ≤ q) {ζ : E} (hζ_prim : IsPrimitiveRoot ζ q)
    {α : E} (hαn : (dynatomicPoly f n).eval α = 0)
    (hderiv_n : ((f.polyIterate n).derivative).eval α = ζ)
    (hcyc_dn : (cyclotomic (d / n) E).eval ζ = 0) : (dynatomicPoly f d).eval α = 0 := by
  have hfix_n := polyIterate_eval_eq_of_dynatomicPoly_eval_eq_zero hf_deg hn hαn
  have hexact : ∀ r : ℕ, 1 ≤ r → r < n → r ∣ n → (f.polyIterate r).eval α ≠ α :=
    fun r hr hlt hrd hfix_r ↦ by
      have hnr_pos : 1 ≤ n / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrd) hr
      have hev_r := eval_dynatomicPoly_fixedPoint (two_le_natDegree_polyIterate hf_deg hr)
        hfix_r (one_lt_div_of_dvd_of_lt hr hrd hlt)
      obtain ⟨U, hU⟩ : dynatomicPoly f n ∣ dynatomicPoly (f.polyIterate r) (n / r) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hrd]
        exact dynatomicPoly_dvd_dynatomicPoly_iterate hf_deg hr hnr_pos
      have h0 := congr_arg (eval α) hU; rw [eval_mul, hαn, zero_mul, hev_r] at h0
      obtain ⟨W, hW⟩ := cyclotomic.dvd_X_pow_sub_one (n / r) E
      have hw := congr_arg (eval (((f.polyIterate r).derivative).eval α)) hW
      rw [eval_sub, eval_X_pow, eval_one, eval_mul, h0, zero_mul, sub_eq_zero] at hw
      have hchain := polyIterate_mul_derivative_eval_of_fixed f hfix_r (n / r)
      rw [Nat.div_mul_cancel hrd, hderiv_n, hw] at hchain; exact hζ_prim.ne_one (by omega) hchain
  have hev_dn := eval_dynatomicPoly_fixedPoint (two_le_natDegree_polyIterate hf_deg hn)
    hfix_n (one_lt_div_of_dvd_of_lt hn hnd hnd_lt); rw [hderiv_n, hcyc_dn] at hev_dn
  exact dynatomicPoly_eq_zero_of_exact_period_and_iterate hf_deg hn hnd_lt hnd hfix_n hexact hev_dn

private lemma cyclotomic_prime_pow_mul_charP {E : Type*} [Field E] {p : ℕ} (hp : p.Prime)
    [CharP E p] (s u : ℕ) (hu : 1 ≤ u) (hpu : ¬ p ∣ u) :
    cyclotomic (p ^ s * u) E = (cyclotomic u E) ^ (Nat.totient (p ^ s)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos; have hp_ne : ∀ m, p ^ m ≠ 0 := fun m ↦ (Nat.pow_pos hp_pos).ne'
  have hsub_pow : ∀ r u' : ℕ, (X ^ (p ^ r * u') - 1 : E[X]) = (X ^ u' - 1 : E[X]) ^ (p ^ r) :=
    fun r u' ↦ by
      induction r with | zero => simp | succ r ihr =>
        calc (X ^ (p ^ (r + 1) * u') - 1 : E[X])
            = (X ^ (p ^ r * u')) ^ p - 1 ^ p := by rw [pow_succ, mul_right_comm, ← pow_mul, one_pow]
          _ = (X ^ (p ^ r * u') - 1 : E[X]) ^ p := (sub_pow_char _ _).symm
          _ = ((X ^ u' - 1 : E[X]) ^ (p ^ r)) ^ p := by rw [ihr]
          _ = (X ^ u' - 1 : E[X]) ^ (p ^ (r + 1)) := by rw [← pow_mul, ← pow_succ]
  have hmain : ∀ N s u : ℕ, N = p ^ s * u → 1 ≤ u → ¬ p ∣ u →
      cyclotomic (p ^ s * u) E = (cyclotomic u E) ^ (Nat.totient (p ^ s)) := by
    intro N; induction N using Nat.strong_induction_on with | ind N ih =>
    rintro s u rfl hu hpu; have hprod_all :=
      @prod_cyclotomic_eq_X_pow_sub_one (p ^ s * u) (Nat.mul_pos (Nat.pow_pos hp_pos) hu) E _
    rw [hsub_pow s u, ← prod_cyclotomic_eq_X_pow_sub_one hu E] at hprod_all
    have hdiv_bij : (∏ d ∈ (p ^ s * u).divisors, cyclotomic d E) =
        ∏ x ∈ Finset.range (s + 1) ×ˢ u.divisors, cyclotomic (p ^ x.1 * x.2) E := by
      refine Finset.prod_nbij (fun d ↦ (d.factorization p, d / p ^ (d.factorization p))) ?_ ?_ ?_ ?_
      · intro d hd; rw [Nat.mem_divisors] at hd
        rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors]
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hd.2 hd.1
        have hfac_le : d.factorization p ≤ (p ^ s * u).factorization p :=
          (Nat.factorization_le_iff_dvd hd0 (Nat.mul_ne_zero (hp_ne s) (by omega))).mpr hd.1 p
        rw [Nat.factorization_mul (hp_ne s) (by omega), Finsupp.add_apply, hp.factorization_pow,
          Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpu, add_zero] at hfac_le
        have hd_eq : (d / p ^ d.factorization p) * p ^ d.factorization p = d := by
          rw [mul_comm, Nat.mul_div_cancel' (Nat.ordProj_dvd d p)]
        have hcop_left : Nat.Coprime (d / p ^ d.factorization p) (p ^ s) :=
          ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hd0)).symm.pow_right s)
        exact ⟨by omega, hcop_left.dvd_of_dvd_mul_left (dvd_trans ⟨_, hd_eq.symm⟩ hd.1), by omega⟩
      · intro d₁ _ d₂ _ heq; dsimp only at heq
        rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd d₁ p),
          ← Nat.mul_div_cancel' (Nat.ordProj_dvd d₂ p)]
        congr 1; exacts [congr_arg (p ^ ·) (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      · rintro ⟨t, i⟩ hx
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hx
        have hi_pos : 0 < i := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
        have hpi : ¬ p ∣ i := fun hpi ↦ hpu (dvd_trans hpi hx.2.1)
        refine ⟨p ^ t * i, Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) hx.2.1,
          Nat.mul_ne_zero (hp_ne s) (by omega)⟩, ?_⟩
        have hfac : (p ^ t * i).factorization p = t := by
          rw [Nat.factorization_mul (hp_ne t) hi_pos.ne', Finsupp.add_apply, hp.factorization_pow,
            Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpi, add_zero]
        ext <;> simp [hfac, Nat.mul_div_cancel_left i (Nat.pow_pos hp_pos)]
      · intro d _; rw [Nat.mul_div_cancel' (Nat.ordProj_dvd d p)]
    rw [hdiv_bij, Finset.prod_product] at hprod_all
    have hu_mem := Nat.mem_divisors.mpr ⟨dvd_refl u, (by omega : u ≠ 0)⟩
    rw [Finset.prod_range_succ, ← Finset.mul_prod_erase u.divisors _ hu_mem] at hprod_all
    have hlower_t : (∏ t ∈ Finset.range s, ∏ i ∈ u.divisors, cyclotomic (p ^ t * i) E) =
        (∏ i ∈ u.divisors, cyclotomic i E) ^ (p ^ s - Nat.totient (p ^ s)) := by
      have hinner : ∀ t ∈ Finset.range s, (∏ i ∈ u.divisors, cyclotomic (p ^ t * i) E) =
          (∏ i ∈ u.divisors, cyclotomic i E) ^ (Nat.totient (p ^ t)) := fun t ht ↦ by
        rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Nat.mem_divisors] at hi; have hi_pos : 1 ≤ i := Nat.pos_of_dvd_of_pos hi.1 (by omega)
        exact ih (p ^ t * i) (Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_right hp.one_lt
          (Finset.mem_range.mp ht)) (Nat.le_of_dvd (by omega) hi.1) (by omega))
          t i rfl hi_pos (fun hpi ↦ hpu (dvd_trans hpi hi.1))
      rw [Finset.prod_congr rfl hinner, Finset.prod_pow_eq_pow_sum]; congr 1
      have hsum_tot := Nat.sum_totient (p ^ s)
      rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk,
        Finset.sum_range_succ] at hsum_tot; omega
    have hlower_i : (∏ i ∈ u.divisors.erase u, cyclotomic (p ^ s * i) E) =
        (∏ i ∈ u.divisors.erase u, cyclotomic i E) ^ (Nat.totient (p ^ s)) := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_erase, Nat.mem_divisors] at hi
      exact ih (p ^ s * i) (Nat.mul_lt_mul_of_pos_left
        (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hi.2.1) hi.1) (Nat.pow_pos hp_pos))
        s i rfl (Nat.pos_of_dvd_of_pos hi.2.1 (by omega)) (fun hpi ↦ hpu (dvd_trans hpi hi.2.1))
    set Q := cyclotomic u E * ∏ i ∈ u.divisors.erase u, cyclotomic i E
    have hQ_pow : Q ^ (p ^ s) = Q ^ (p ^ s - Nat.totient (p ^ s)) *
        ((cyclotomic u E) ^ (Nat.totient (p ^ s)) *
          (∏ i ∈ u.divisors.erase u, cyclotomic i E) ^ (Nat.totient (p ^ s))) := by
      dsimp only [Q]; rw [← mul_pow, ← pow_add, Nat.sub_add_cancel (Nat.totient_le _)]
    rw [hlower_t, hlower_i, ← Finset.mul_prod_erase u.divisors _ hu_mem, hQ_pow] at hprod_all
    have hc1 := mul_left_cancel_of_monic
      (((cyclotomic.monic u E).mul (monic_prod_of_monic _ _ fun i _ ↦ cyclotomic.monic i E)).pow _)
      hprod_all
    rw [mul_comm (cyclotomic (p ^ s * u) E), mul_comm ((cyclotomic u E) ^ _)] at hc1
    exact mul_left_cancel_of_monic
      ((monic_prod_of_monic _ _ fun i _ ↦ cyclotomic.monic i E).pow (Nat.totient (p ^ s))) hc1
  exact hmain (p ^ s * u) s u rfl hu hpu

private lemma not_dynatomicPoly_dvd_sub_one_eq {F : Type*} [Field F] {f : F[X]}
    (hf_deg : 2 ≤ f.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    ¬ (dynatomicPoly f n ∣ dynatomicPoly f n - 1) := by
  intro hdvd; have hdvd1 : dynatomicPoly f n ∣ 1 := by
    simpa using dvd_sub (dvd_refl (dynatomicPoly f n)) hdvd
  have := one_le_natDegree_dynatomicPoly hf_deg hn
  have hdeg_le := natDegree_le_of_dvd hdvd1 one_ne_zero; rw [natDegree_one] at hdeg_le; omega

private lemma exists_primitiveRoot_of_not_ringChar_dvd (E : Type*) [Field E] [IsAlgClosed E]
    {q : ℕ} (hq : 1 ≤ q) (hq_char : (q : E) ≠ 0) : ∃ ζ : E, IsPrimitiveRoot ζ q := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic q E)
    (degree_cyclotomic_pos q E (by omega)).ne'
  have : NeZero (q : E) := ⟨hq_char⟩; exact ⟨ζ, isRoot_cyclotomic_iff.mp hζ⟩

/-- Example 3.2 (boundary case `n = 1 ∨ n = d`): for `k ≥ 2`, `1 ≤ n`, `1 ≤ d`, `n ∣ d`, and
`n = 1 ∨ n = d`, `Φ_{f,n}(x)` does not divide `Φ_{f,d}(x) - 1` for the generic degree-`k`
polynomial over `K`. -/
theorem not_dynatomicPoly_dvd_sub_one_generic_of_one_or_eq {K : Type*} [Field K]
    {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) (hnd : n ∣ d) (hor : n = 1 ∨ n = d) :
    let R := MvPolynomial (Fin (k + 1)) K; let L := FractionRing R
    let fL : L[X] := (genericPoly K k).map (algebraMap R L)
    ¬ (dynatomicPoly fL n ∣ dynatomicPoly fL d - 1) := by
  dsimp only; set R := MvPolynomial (Fin (k + 1)) K; set L := FractionRing R
  set fL : L[X] := (genericPoly K k).map (algebraMap R L); have hfL_deg : fL.natDegree = k := by
    dsimp only [fL]; rw [natDegree_map_eq_of_injective
      (FaithfulSMul.algebraMap_injective _ _), natDegree_genericPoly]
  intro hdvd; rcases hor with rfl | rfl
  · rcases eq_or_lt_of_le hd with rfl | hd2
    · exact not_dynatomicPoly_dvd_sub_one_eq (by rw [hfL_deg]; exact hk) le_rfl hdvd
    · have hd2' : 2 ≤ d := hd2; let F := RatFunc K
      let ft : F[X] := X ^ k + (C RatFunc.X * X - C RatFunc.X)
      have hq_lt : (C RatFunc.X * X - C RatFunc.X : F[X]).degree < k :=
        lt_of_le_of_lt (degree_sub_le _ _) (max_lt
          (lt_of_le_of_lt (degree_C_mul_X_le RatFunc.X) (WithBot.coe_lt_coe.mpr (by omega : 1 < k)))
          (lt_of_le_of_lt (degree_C_le (a := RatFunc.X))
            (WithBot.coe_lt_coe.mpr (by omega : 0 < k))))
      have hft_monic : ft.Monic := monic_X_pow_add hq_lt
      have hft_deg : ft.natDegree = k := natDegree_X_pow_add_of_degree_lt hq_lt
      have hft_deg_ge : 2 ≤ ft.natDegree := by rw [hft_deg]; exact hk
      have hft_fix : ft.eval 1 = 1 := by dsimp only [ft]; simp
      have hev1 := eval_eq_one_of_dvd_sub_one
        (genericPoly_dvd_specialize hk le_rfl hdvd hft_deg hft_monic) (by
          rw [dynatomicPoly_one hft_deg_ge (monic_isUnit_lc hft_monic), eval_sub, eval_X,
            hft_fix, sub_self])
      rw [eval_dynatomicPoly_fixedPoint hft_deg_ge hft_fix hd2',
        show ft.derivative.eval 1 = (k : F) + RatFunc.X by
          dsimp only [ft]; rw [derivative_add, derivative_sub, derivative_X_pow,
            derivative_C_mul_X, derivative_C, sub_zero]; simp] at hev1
      have hrat_eq : ∀ g : K[X], algebraMap K[X] F g = g.eval₂ (algebraMap K F) RatFunc.X :=
        fun g ↦ by rw [← RatFunc.algebraMap_X, ← aeval_def, aeval_algebraMap_apply,
          aeval_X_left, AlgHom.id_apply]
      have hcyc_comp : (cyclotomic d K).comp (X + C (k : K)) = 1 := by
        apply IsFractionRing.injective K[X] F
        rw [← map_cyclotomic d (algebraMap K F), eval_map] at hev1
        rw [hrat_eq, hrat_eq, eval₂_one, eval₂_comp, eval₂_add, eval₂_X, eval₂_C, map_natCast,
          add_comm]; exact hev1
      have hdeg0 := congr_arg natDegree hcyc_comp
      rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_one, natDegree_cyclotomic] at hdeg0
      exact (Nat.totient_pos.mpr (by omega)).ne' hdeg0
  · exact not_dynatomicPoly_dvd_sub_one_eq (by rw [hfL_deg]; exact hk) hn hdvd

/-- Example 3.2 (positive characteristic `char(K) ∣ k`): for `k ≥ 2` with `(k : K) = 0` and
`1 ≤ n`, `1 ≤ d`, `n ∣ d`, `Φ_{f,n}(x)` does not divide `Φ_{f,d}(x) - 1` for the generic
degree-`k` polynomial over `K`. -/
theorem not_dynatomicPoly_dvd_sub_one_generic_of_char_dvd {K : Type*} [Field K]
    {k n d : ℕ} (hk : 2 ≤ k) (hk0 : (k : K) = 0) (hn : 1 ≤ n) (hd : 1 ≤ d) (hnd : n ∣ d) :
    let R := MvPolynomial (Fin (k + 1)) K; let L := FractionRing R
    let fL : L[X] := (genericPoly K k).map (algebraMap R L)
    ¬ (dynatomicPoly fL n ∣ dynatomicPoly fL d - 1) := by
  by_cases hor : n = 1 ∨ n = d
  · exact not_dynatomicPoly_dvd_sub_one_generic_of_one_or_eq hk hn hd hnd hor
  push Not at hor; obtain ⟨hn_ne1, hnd_ne⟩ := hor; have hn2 : 2 ≤ n := by omega
  have hnd_lt : n < d := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hnd) hnd_ne
  dsimp only; intro hdvd; let E := AlgebraicClosure K
  have hkE0 : (k : E) = 0 := by simpa using congr_arg (algebraMap K E) hk0
  set p := ringChar E; have hp_dvd_k : p ∣ k := ringChar.dvd hkE0
  let instCharP : CharP E p := ringChar.charP E
  have hp_prime : p.Prime := (@CharP.char_is_prime_or_zero E _ _ _ p instCharP).resolve_right
    (fun hp0 ↦ by rw [hp0, zero_dvd_iff] at hp_dvd_k; omega)
  set a := n.factorization p; set n₀ := n / p ^ a; set b := d.factorization p; set d₀ := d / p ^ b
  have hn_split : p ^ a * n₀ = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hd_split : p ^ b * d₀ = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
  have hpn₀ : ¬ p ∣ n₀ := Nat.not_dvd_ordCompl hp_prime (by omega)
  have hpd₀ : ¬ p ∣ d₀ := Nat.not_dvd_ordCompl hp_prime (by omega)
  have hn₀_pos : 1 ≤ n₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)) (Nat.pow_pos hp_prime.pos)
  have hd₀_pos : 1 ≤ d₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)) (Nat.pow_pos hp_prime.pos)
  have hn₀_dvd_d₀ : n₀ ∣ d₀ :=
    (((hp_prime.coprime_iff_not_dvd.mpr hpn₀).symm).pow_right b).dvd_of_dvd_mul_right
      (dvd_trans ⟨p ^ a, by rw [mul_comm, hn_split]⟩
        (by rwa [← hd_split, mul_comm (p ^ b) d₀] at hnd : n ∣ d₀ * p ^ b))
  by_cases hn₀d₀ : n₀ = d₀
  · obtain ⟨c, hc⟩ :=
      IsAlgClosed.exists_root (cyclotomic n E) (degree_cyclotomic_pos n E (by omega)).ne'
    let f : E[X] := X ^ k + C c * X
    have hf_deg : f.natDegree = k := natDegree_X_pow_add_C_mul_X hk c
    have hf_deg_ge : 2 ≤ f.natDegree := by rw [hf_deg]; exact hk
    have hf_fix : f.eval 0 = 0 := by dsimp only [f]; simp [zero_pow (by omega : k ≠ 0)]
    have hf_deriv : f.derivative.eval 0 = c := by
      dsimp only [f]; rw [derivative_add, derivative_X_pow, derivative_C_mul_X]; simp [hkE0]
    exact not_dvd_of_common_root_algClosed hk hn hdvd hf_deg (monic_X_pow_add_C_mul_X hk c)
      (by rw [eval_dynatomicPoly_fixedPoint hf_deg_ge hf_fix hn2, hf_deriv]; exact hc)
      (by
        rw [eval_dynatomicPoly_fixedPoint hf_deg_ge hf_fix (by omega : 2 ≤ d), hf_deriv]
        have hcycn := @cyclotomic_prime_pow_mul_charP E _ p hp_prime instCharP a n₀ hn₀_pos hpn₀
        have hcycd := @cyclotomic_prime_pow_mul_charP E _ p hp_prime instCharP b d₀ hd₀_pos hpd₀
        rw [hn_split] at hcycn; rw [hd_split, ← hn₀d₀] at hcycd
        rw [hcycn, IsRoot.def, eval_pow] at hc; rw [hcycd, eval_pow,
          (pow_eq_zero_iff (a := (cyclotomic n₀ E).eval c)
            (Nat.totient_pos.mpr (Nat.pow_pos hp_prime.pos)).ne').mp hc,
          zero_pow (Nat.totient_pos.mpr (Nat.pow_pos hp_prime.pos)).ne'])
  · have hn₀_lt_d₀ := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hn₀_dvd_d₀) hn₀d₀
    have hdn₀_gt1 := one_lt_div_of_dvd_of_lt hn₀_pos hn₀_dvd_d₀ hn₀_lt_d₀
    obtain ⟨ζ, hζ_prim⟩ := exists_primitiveRoot_of_not_ringChar_dvd E hd₀_pos
      fun hd0 ↦ hpd₀ (ringChar.dvd hd0)
    let f : E[X] := X ^ k + C ζ * X
    have hf_deg : f.natDegree = k := natDegree_X_pow_add_C_mul_X hk ζ
    have hf_deg_ge : 2 ≤ f.natDegree := by rw [hf_deg]; exact hk
    have hf_deriv : f.derivative = C ζ := by
      dsimp only [f]; rw [derivative_add, derivative_X_pow, derivative_C_mul_X]; simp [hkE0]
    have hiter_deriv : ∀ r : ℕ, (f.polyIterate r).derivative = C (ζ ^ r) := fun r ↦ by
      induction r with | zero => simp | succ r ih =>
        rw [polyIterate_succ, derivative_comp, hf_deriv, ih, C_comp, ← C_mul, pow_succ]
    obtain ⟨α, hαn⟩ := exists_root_dynatomicPoly hf_deg_ge hn
    have ha_le_b : a ≤ b := (Nat.factorization_le_iff_dvd (by omega) (by omega) |>.mpr hnd) p
    have hdn_split : d / n = p ^ (b - a) * (d₀ / n₀) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n); rw [Nat.mul_div_cancel' hnd]
      calc d = (p ^ a * p ^ (b - a)) * (n₀ * (d₀ / n₀)) := by
            rw [← pow_add, Nat.add_sub_of_le ha_le_b, Nat.mul_div_cancel' hn₀_dvd_d₀, hd_split]
        _ = n * (p ^ (b - a) * (d₀ / n₀)) := by rw [← hn_split]; ring
    have hζn_prim : IsPrimitiveRoot (ζ ^ n) (d₀ / n₀) := by
      have h1 : IsPrimitiveRoot (ζ ^ n₀) (d₀ / n₀) := by
        have h := hζ_prim.pow_div_gcd n₀ (by rw [Nat.gcd_eq_right hn₀_dvd_d₀]; omega)
        rwa [Nat.gcd_eq_right hn₀_dvd_d₀] at h
      have hcop_pa := ((hp_prime.coprime_iff_not_dvd.mpr hpd₀).coprime_dvd_right
        (Nat.div_dvd_of_dvd hn₀_dvd_d₀)).pow_left a
      have h2 := h1.pow_of_coprime (p ^ a) hcop_pa; rwa [← pow_mul, mul_comm n₀, hn_split] at h2
    exact not_dvd_of_common_root_algClosed hk hn hdvd hf_deg (monic_X_pow_add_C_mul_X hk ζ) hαn
      (dynatomicPoly_eval_eq_zero_of_primitiveRoot_multiplier hf_deg_ge hn hnd_lt hnd
        (by omega) hζn_prim hαn (by rw [hiter_deriv n, eval_C]) (by
          rw [hdn_split, @cyclotomic_prime_pow_mul_charP E _ p hp_prime instCharP
            (b - a) (d₀ / n₀) (by omega)
            (fun hpq ↦ hpd₀ (dvd_trans hpq (Nat.div_dvd_of_dvd hn₀_dvd_d₀))),
            eval_pow, hζn_prim.isRoot_cyclotomic (by omega),
            zero_pow (Nat.totient_pos.mpr (Nat.pow_pos hp_prime.pos)).ne']))

private lemma ratFunc_X_mem_integralClosure_of_multiplier (K : Type*) [Field K] {k n : ℕ}
    (hk : 2 ≤ k) (hk0 : (k : K) ≠ 0) (hn : 2 ≤ n) :
    let E := AlgebraicClosure K; let RF := RatFunc E; let F := AlgebraicClosure RF
    let ιE : E →+* F := (algebraMap RF F).comp (algebraMap E RF)
    let a : F := algebraMap RF F RatFunc.X; let fa : F[X] := X ^ k + C a
    ∀ {α : F}, (fa.polyIterate n).eval α = α → a ∈ integralClosure
      (Subring.closure (Set.range ιE ∪ {((fa.polyIterate n).derivative).eval α})) F := by
  dsimp only; set E := AlgebraicClosure K; set RF := RatFunc E; set F := AlgebraicClosure RF
  let ιE : E →+* F := (algebraMap RF F).comp (algebraMap E RF)
  set a : F := algebraMap RF F RatFunc.X; set fa : F[X] := X ^ k + C a
  have hkE : (k : E) ≠ 0 := fun h ↦ hk0 ((algebraMap K E).injective (by simpa using h))
  intro α hfix_n; set Λ : F := ((fa.polyIterate n).derivative).eval α
  have hfa_eval : ∀ y : F, fa.eval y = y ^ k + a := fun y ↦ by dsimp only [fa]; simp
  have hiter_deriv_eval : ∀ r : ℕ, ((fa.polyIterate r).derivative).eval α =
      (k : F) ^ r * ∏ j ∈ Finset.range r, ((fa.polyIterate j).eval α) ^ (k - 1) := fun r ↦ by
    induction r with | zero => simp | succ r ih =>
      rw [polyIterate_succ, derivative_comp, eval_mul, eval_comp, Finset.prod_range_succ, ih,
        show fa.derivative = C (k : F) * X ^ (k - 1) by
          dsimp only [fa]; rw [derivative_add, derivative_X_pow, derivative_C, add_zero],
        eval_mul, eval_C, eval_pow, eval_X, pow_succ']; ring
  rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset]; simp only [Subring.mem_iInf]
  intro ⟨V, hV⟩; dsimp only; by_contra ha_not; set v := V.valuation
  have hva_gt : 1 < v a := lt_of_not_ge ((V.valuation_le_one_iff a).not.mpr ha_not)
  have hvΛ_le : v Λ ≤ 1 :=
    (V.valuation_le_one_iff Λ).mpr (hV (Set.subset_union_right (Set.mem_singleton Λ)))
  have hvk_eq : v (k : F) = 1 := by
    let uk : Eˣ := Units.mk0 _ hkE
    have hvk_le : v (k : F) ≤ 1 := by
      have hm := (V.valuation_le_one_iff (ιE uk)).mpr (hV (Set.subset_union_left ⟨uk, rfl⟩))
      rwa [show ιE uk = (k : F) from map_natCast ιE k] at hm
    have hvk_inv : (v (k : F))⁻¹ ≤ 1 := by
      have hm := (V.valuation_le_one_iff (ιE (uk⁻¹ : Eˣ))).mpr
        (hV (Set.subset_union_left ⟨uk⁻¹, rfl⟩))
      rw [← map_inv₀ v]; convert hm using 2; simp [uk]
    refine le_antisymm hvk_le (by
      by_contra hlt; push Not at hlt
      have hvk_pos : 0 < v (k : F) := (Valuation.pos_iff v).mpr (by
        rw [show (k : F) = ιE (k : E) from (map_natCast ιE k).symm]; exact (map_ne_zero ιE).mpr hkE)
      have h1 := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hvk_pos)
      rw [mul_inv_cancel₀ hvk_pos.ne', one_mul] at h1; exact not_lt.mpr hvk_inv h1)
  have hgrow : ∀ y : F, 1 < v y → v a < (v y) ^ k →
      ∀ m : ℕ, 1 ≤ m → v ((fa.polyIterate m).eval y) = (v y) ^ (k ^ m) := by
    intro y hy1 hyk m hm; induction m with | zero => omega | succ m ihm =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [polyIterate_one, hfa_eval,
          v.map_add_of_distinct_val (by rw [map_pow]; exact hyk.ne'), map_pow, pow_one]
        exact max_eq_left hyk.le
      · rw [polyIterate_succ, eval_comp, hfa_eval]
        have hpow_gt : v a < (v ((fa.polyIterate m).eval y)) ^ k := by
          rw [ihm hm_pos, ← pow_mul]; refine lt_trans hyk (pow_lt_pow_right₀ hy1 ?_)
          have h1 : 1 < k ^ m := one_lt_pow₀ (by omega) (by omega); nlinarith
        rw [v.map_add_of_distinct_val (by rw [map_pow]; exact hpow_gt.ne'), map_pow,
          ihm hm_pos, ← pow_mul, pow_succ]
        exact max_eq_left (le_of_lt (by rwa [ihm hm_pos, ← pow_mul] at hpow_gt))
  have hval_j : ∀ j : ℕ, (v ((fa.polyIterate j).eval α)) ^ k = v a := by
    intro j; set x := (fa.polyIterate j).eval α
    have hx_fix : (fa.polyIterate n).eval x = x := by dsimp only [x]; rw [← eval_comp,
      ← polyIterate_add, Nat.add_comm n j, polyIterate_add, eval_comp, hfix_n]
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfx_val : v (fa.eval x) = v a := by
        rw [hfa_eval, add_comm, v.map_add_of_distinct_val (by rw [map_pow]; exact hlt.ne'), map_pow]
        exact max_eq_left hlt.le
      have hn_val : v ((fa.polyIterate n).eval x) = (v (fa.eval x)) ^ (k ^ (n - 1)) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, polyIterate_succ_right, eval_comp]
        exact hgrow _ (hfx_val.symm ▸ hva_gt)
          (hfx_val.symm ▸ lt_of_eq_of_lt (pow_one _).symm (pow_lt_pow_right₀ hva_gt (by omega)))
          (n - 1) (by omega)
      rw [hx_fix, hfx_val] at hn_val
      have hgt_a : v a < v x := hn_val ▸ lt_of_eq_of_lt (pow_one _).symm
        (pow_lt_pow_right₀ hva_gt (one_lt_pow₀ (by omega) (by omega)))
      exact absurd (lt_trans hgt_a (lt_of_le_of_lt
        (le_self_pow₀ (lt_trans hva_gt hgt_a).le (by omega)) hlt)) (lt_irrefl _)
    · have h1_lt_vx : 1 < v x := by
        by_contra hle; push Not at hle
        exact absurd (lt_trans hva_gt hgt) (not_lt.mpr (pow_le_one₀ zero_le hle))
      exact absurd (hx_fix ▸ hgrow x h1_lt_vx hgt n (by omega)) (lt_of_eq_of_lt (pow_one _).symm
        (pow_lt_pow_right₀ h1_lt_vx (one_lt_pow₀ (by omega) (by omega)))).ne
  have hvΛ_pow : (v Λ) ^ k = (v a) ^ (n * (k - 1)) := by
    dsimp only [Λ]; rw [hiter_deriv_eval n, map_mul, map_pow, hvk_eq, one_pow, one_mul, map_prod,
      ← Finset.prod_pow, Finset.prod_congr rfl fun j _ ↦ by
        rw [map_pow, ← pow_mul, mul_comm (k - 1) k, pow_mul, hval_j j],
      Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  exact absurd (lt_of_lt_of_le (by
    by_contra hle; push Not at hle
    have hpow_le : (v Λ) ^ k ≤ 1 := pow_le_one₀ zero_le hle; rw [hvΛ_pow] at hpow_le
    exact absurd (lt_of_lt_of_le
      (one_lt_pow₀ hva_gt (Nat.ne_of_gt (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < k - 1))))
      hpow_le) (lt_irrefl _)) hvΛ_le) (lt_irrefl _)

private lemma specialize_adjoin_eq {B E F : Type*} [CommRing B] [Nontrivial B] [Field E] [Field F]
    (ι : B →+* F) (hinj : Function.Injective ι) (φ : B →+* E)
    {k n : ℕ} (hk : 2 ≤ k) (aB αB ΛB : B) (ζ : E) (hφ_Λ : φ ΛB = ζ)
    (hαn : (dynatomicPoly (X ^ k + C (ι aB) : F[X]) n).eval (ι αB) = 0)
    (hderiv : (((X ^ k + C (ι aB) : F[X]).polyIterate n).derivative).eval (ι αB) = ι ΛB) :
    (dynatomicPoly (X ^ k + C (φ aB) : E[X]) n).eval (φ αB) = 0 ∧
      (((X ^ k + C (φ aB) : E[X]).polyIterate n).derivative).eval (φ αB) = ζ := by
  let fB : B[X] := X ^ k + C aB; have hfB_mon := monic_X_pow_add_C hk aB
  have hfB_deg_ge : 2 ≤ fB.natDegree := by rw [natDegree_X_pow_add_C hk aB]; exact hk
  have hfB_ι : fB.map ι = X ^ k + C (ι aB) := by dsimp only [fB]; simp
  have hfB_φ : fB.map φ = X ^ k + C (φ aB) := by dsimp only [fB]; simp
  have hB_α : (dynatomicPoly fB n).eval αB = 0 := hinj (by
    rw [map_zero, ← eval_map_apply,
      dynatomicPoly_map ι hfB_deg_ge (monic_isUnit_lc hfB_mon) n, hfB_ι]; exact hαn)
  have hB_d : ((fB.polyIterate n).derivative).eval αB = ΛB := hinj (by
    rw [← eval_map_apply, ← derivative_map, ← polyIterate_map, hfB_ι]; exact hderiv)
  exact ⟨hfB_φ ▸ by rw [← dynatomicPoly_map φ hfB_deg_ge (monic_isUnit_lc hfB_mon) n,
    eval_map_apply, hB_α, map_zero],
    by rw [← hfB_φ, polyIterate_map, derivative_map, eval_map_apply, hB_d, hφ_Λ]⟩

private lemma exists_specialization_over_algClosed {E F : Type*} [Field E] [IsAlgClosed E]
    [Field F] [Algebra E F] {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {a α Λ : F}
    (hΛ_trans : Transcendental E Λ) (ha_int : IsIntegral (Algebra.adjoin E {Λ}) a)
    (hfix_n : ((X ^ k + C a : F[X]).polyIterate n).eval α = α)
    (hαn : (dynatomicPoly (X ^ k + C a : F[X]) n).eval α = 0)
    (hderiv : (((X ^ k + C a : F[X]).polyIterate n).derivative).eval α = Λ) (ζE : E) :
    ∃ c αE : E, (dynatomicPoly (X ^ k + C c : E[X]) n).eval αE = 0 ∧
      (((X ^ k + C c : E[X]).polyIterate n).derivative).eval αE = ζE := by
  let A : Subalgebra E F := Algebra.adjoin E {Λ}
  let ΛA : A := ⟨Λ, Algebra.subset_adjoin (Set.mem_singleton Λ)⟩; let evΛ : E[X] →ₐ[E] A := aeval ΛA
  have hbi : Function.Bijective evΛ := ⟨by
      rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro P hP
      by_contra hP0; have hv := congr_arg (Subalgebra.val A) hP
      rw [map_zero, ← aeval_algHom_apply (Subalgebra.val A)] at hv; exact hΛ_trans ⟨P, hP0, hv⟩,
    fun x ↦ by
      obtain ⟨P, hP⟩ := (Algebra.adjoin_singleton_eq_range_aeval E Λ ▸ x.2 :
        x.1 ∈ (aeval (R := E) Λ).range)
      refine ⟨P, Subtype.ext ?_⟩; change (Subalgebra.val A) (evΛ P) = x.1
      rw [← aeval_algHom_apply (Subalgebra.val A)]; exact hP⟩
  let eΛ : E[X] ≃+* A := RingEquiv.ofBijective evΛ hbi
  have hm₀_max : (Ideal.map eΛ (Ideal.span {X - C ζE})).IsMaximal := by
    rw [Ideal.isMaximal_iff]; refine ⟨fun h1 ↦ ?_, fun J y hy_le hy_not hyJ ↦ ?_⟩
    · obtain ⟨x, hxI, hxe⟩ := (Ideal.mem_map_iff_of_surjective eΛ eΛ.surjective).mp h1
      have hx1 : x = 1 := eΛ.injective (hxe.trans (map_one eΛ).symm)
      exact not_isUnit_X_sub_C ζE (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp (hx1 ▸ hxI)))
    · obtain ⟨x, rfl⟩ := eΛ.surjective y
      have hx_not : x ∉ Ideal.span {X - C ζE} := fun hxI ↦ hy_not (Ideal.mem_map_of_mem eΛ hxI)
      obtain ⟨u, w, huw⟩ :=
        (irreducible_X_sub_C ζE).coprime_iff_not_dvd.mpr (Ideal.mem_span_singleton.not.mp hx_not)
      have h1 := congr_arg eΛ huw; rw [map_one, map_add, map_mul, map_mul] at h1; rw [← h1]
      exact J.add_mem (J.mul_mem_left (eΛ u) (hy_le (Ideal.mem_map_of_mem eΛ
        (Ideal.subset_span (Set.mem_singleton _))))) (J.mul_mem_left (eΛ w) hyJ)
  set B : Subalgebra A F := Algebra.adjoin A ({a, α} : Set F)
  have hα_int_B : IsIntegral A α := by
    let Aa : Subring F := Subring.closure (Set.range (algebraMap A F) ∪ {a})
    let ιA_Aa : A →+* Aa := (algebraMap A F).codRestrict Aa fun x ↦
      Subring.subset_closure (Or.inl ⟨x, rfl⟩)
    let instAlgA_Aa : Algebra A Aa := RingHom.toAlgebra ιA_Aa
    let aAa : Aa := ⟨a, Subring.subset_closure (Or.inr rfl)⟩
    have : IsScalarTower A Aa F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsIntegral A Aa := by
      rw [Algebra.isIntegral_def]; rintro ⟨y, hy⟩
      induction hy using Subring.closure_induction with
      | mem z hz =>
        rcases hz with ⟨x, hx⟩ | hz1
        · exact (Subtype.ext hx.symm : (⟨z, Subring.subset_closure (Or.inl ⟨x, hx⟩)⟩ : Aa) =
            algebraMap A Aa x) ▸ isIntegral_algebraMap
        · exact (Subtype.ext hz1 : (⟨z, Subring.subset_closure (Or.inr hz1)⟩ : Aa) = aAa) ▸
            (isIntegral_algHom_iff (IsScalarTower.toAlgHom A Aa F)
              Subtype.val_injective).mp ha_int
      | zero => exact isIntegral_zero
      | one => exact isIntegral_one
      | add _ _ _ _ h1 h2 => exact h1.add h2
      | neg _ _ h => exact h.neg
      | mul _ _ _ _ h1 h2 => exact h1.mul h2
    have : Nontrivial Aa := ⟨⟨1, 0, fun h ↦ one_ne_zero (congr_arg Subtype.val h)⟩⟩
    let fa_Aa : Aa[X] := X ^ k + C aAa; have hfa_Aa_mon := monic_X_pow_add_C hk aAa
    have hiter : ∀ m, (fa_Aa.polyIterate m).Monic ∧ (fa_Aa.polyIterate m).natDegree = k ^ m := by
      intro m; induction m with | zero => exact ⟨monic_X, natDegree_X⟩ | succ m ih =>
        rw [polyIterate_succ, pow_succ']
        exact ⟨hfa_Aa_mon.comp ih.1 (by rw [ih.2]; exact pow_ne_zero m (by omega : k ≠ 0)),
          by rw [natDegree_comp, natDegree_X_pow_add_C hk aAa, ih.2, mul_comm]⟩
    have hmon_n : (fa_Aa.polyIterate n - X).Monic := (hiter n).1.sub_of_left (by
      rw [degree_X, Polynomial.degree_eq_natDegree (hiter n).1.ne_zero, (hiter n).2]
      exact WithBot.coe_lt_coe.mpr (Nat.one_lt_pow (by omega : n ≠ 0) (by omega : 1 < k)))
    have hmap_fa : fa_Aa.map (algebraMap Aa F) = X ^ k + C a := by
      dsimp only [fa_Aa, aAa]; simp only [Polynomial.map_add, Polynomial.map_pow, map_X, map_C]
      rfl
    exact isIntegral_trans (R := A) (A := Aa) (B := F) α ⟨fa_Aa.polyIterate n - X, hmon_n, by
      rw [eval₂_sub, eval₂_X, eval₂_eq_eval_map, ← polyIterate_map, hmap_fa, hfix_n, sub_self]⟩
  have hB_int : Algebra.IsIntegral A B := Algebra.isIntegral_def.mpr fun x ↦ by
    obtain ⟨y, hy⟩ := x
    refine Algebra.adjoin_induction (p := fun y hy ↦ IsIntegral A (⟨y, hy⟩ : B))
      (fun z hz ↦ ?_) (fun r ↦ isIntegral_algebraMap)
      (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun _ _ _ _ h1 h2 ↦ h1.mul h2) hy
    have hlift : ∀ w : F, IsIntegral A w → ∀ hw : w ∈ B, IsIntegral A (⟨w, hw⟩ : B) :=
      fun w hw hwB ↦ (isIntegral_algHom_iff (Subalgebra.val B) Subtype.val_injective).mp hw
    rcases hz with rfl | hz
    · exact hlift z ha_int _
    · rw [Set.mem_singleton_iff] at hz; subst hz; exact hlift z hα_int_B _
  let instCommB : CommRing B := (inferInstance : CommRing B.toSubring)
  let instAlgAB : Algebra A B := Subalgebra.algebra B
  have hfaithful : @FaithfulSMul A B instAlgAB.toSMul :=
    @FaithfulSMul.mk A B instAlgAB.toSMul fun {a₁ a₂} h ↦ Subtype.ext (by
      have h1 := congr_arg (Subtype.val : B → F) (h ⟨1, B.one_mem⟩)
      change Subtype.val a₁ * (1 : F) = Subtype.val a₂ * (1 : F) at h1
      rwa [mul_one, mul_one] at h1)
  obtain ⟨𝔪, instMaxM, hm_lies⟩ :=
    @Ideal.exists_maximal_ideal_liesOver_of_isIntegral A _ B instCommB instAlgAB hB_int hfaithful
      (Ideal.map eΛ (Ideal.span {X - C ζE})) hm₀_max
  have hm_over : Ideal.comap (algebraMap A B) 𝔪 = Ideal.map eΛ (Ideal.span {X - C ζE}) :=
    hm_lies.over.symm
  let L' := B ⧸ 𝔪; let π : B →+* L' := Ideal.Quotient.mk 𝔪
  let instFieldL' : Field L' := Ideal.Quotient.field 𝔪
  have hL'_int : Algebra.IsIntegral E L' := by
    rw [Algebra.isIntegral_def]; intro y; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, hP_mon, hP_eval⟩ := hB_int.isIntegral b
    let evζ : A →+* E := (evalRingHom ζE).comp eΛ.symm.toRingHom
    refine ⟨P.map evζ, hP_mon.map evζ, ?_⟩; rw [eval₂_map,
      show ((algebraMap E L').comp evζ) = π.comp (algebraMap A B) from RingHom.ext fun r ↦ by
        obtain ⟨Q, rfl⟩ := eΛ.surjective r
        change algebraMap E L' (evζ (eΛ Q)) = π (algebraMap A B (eΛ Q))
        rw [show evζ (eΛ Q) = Q.eval ζE by dsimp only [evζ]; simp, eq_comm,
          show (algebraMap E L') (Q.eval ζE) = Ideal.Quotient.mk 𝔪 (algebraMap E B (Q.eval ζE)) from
            rfl, Ideal.Quotient.eq,
          show (algebraMap E B) (Q.eval ζE) = (algebraMap A B) ((algebraMap E A) (Q.eval ζE)) from
            rfl, ← (algebraMap A B).map_sub, ← Ideal.mem_comap, hm_over,
          show algebraMap E A (Q.eval ζE) = eΛ (C (Q.eval ζE)) from Subtype.ext (by
            change algebraMap E F (Q.eval ζE) = (evΛ (C (Q.eval ζE))).1; simp [evΛ]),
          ← eΛ.map_sub]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr (dvd_iff_isRoot.mpr (by simp)))]
    have h := congr_arg π hP_eval; rwa [map_zero, hom_eval₂] at h
  have instAlgic : Algebra.IsAlgebraic E L' := ⟨fun y ↦ (hL'_int.isIntegral y).isAlgebraic⟩
  let ψ : L' →ₐ[E] E := IsAlgClosed.lift (R := E) (S := L') (M := E)
  let φ : B →+* E := ψ.toRingHom.comp π; let ΛB : B := algebraMap A B ΛA
  have hφ_Λ : φ ΛB = ζE := by
    have hπ_eq : π (algebraMap A B (eΛ X)) = π (algebraMap A B (eΛ (C ζE))) := by
      dsimp only [π]; rw [← sub_eq_zero, ← (Ideal.Quotient.mk 𝔪).map_sub,
        ← (algebraMap A B).map_sub, ← eΛ.map_sub, Ideal.Quotient.eq_zero_iff_mem,
        ← Ideal.mem_comap, hm_over]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))
    have hΛ_eq : algebraMap A B (eΛ X) = ΛB := congr_arg (algebraMap A B) (Subtype.ext (by
      change (evΛ X).1 = Λ; simp [evΛ, ΛA]))
    have hζ_eq : algebraMap A B (eΛ (C ζE)) = algebraMap E B ζE := Subtype.ext (by
      change (evΛ (C ζE)).1 = algebraMap E F ζE; simp [evΛ])
    rw [hΛ_eq, hζ_eq] at hπ_eq; exact (congr_arg ψ.toRingHom hπ_eq).trans (ψ.commutes ζE)
  let aB : B := ⟨a, Algebra.subset_adjoin (Set.mem_insert a {α})⟩
  let αB : B := ⟨α, Algebra.subset_adjoin (Set.mem_insert_of_mem a (Set.mem_singleton α))⟩
  exact ⟨φ aB, φ αB, specialize_adjoin_eq (algebraMap B F)
    (FaithfulSMul.algebraMap_injective B F) φ hk aB αB ΛB ζE hφ_Λ hαn hderiv⟩

/-- Example 3.2 (characteristic not dividing `k`): for any field `K` with `(k : K) ≠ 0`,
`k ≥ 2`, `1 ≤ n`, `1 ≤ d`, and `n ∣ d`, `Φ_{f,n}(x)` does not divide `Φ_{f,d}(x) - 1` for the
generic degree-`k` polynomial over `K`. -/
theorem not_dynatomicPoly_dvd_sub_one_generic_of_not_char_dvd {K : Type*} [Field K]
    {k n d : ℕ} (hk : 2 ≤ k) (hk0 : (k : K) ≠ 0) (hn : 1 ≤ n) (hd : 1 ≤ d) (hnd : n ∣ d) :
    let R := MvPolynomial (Fin (k + 1)) K; let L := FractionRing R
    let fL : L[X] := (genericPoly K k).map (algebraMap R L)
    ¬ (dynatomicPoly fL n ∣ dynatomicPoly fL d - 1) := by
  by_cases hor : n = 1 ∨ n = d
  · exact not_dynatomicPoly_dvd_sub_one_generic_of_one_or_eq hk hn hd hnd hor
  push Not at hor; obtain ⟨hn_ne1, hnd_ne⟩ := hor; have hn2 : 2 ≤ n := by omega
  have hnd_lt : n < d := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hnd) hnd_ne
  dsimp only; intro hdvd; let E := AlgebraicClosure K; let RF := RatFunc E
  let F := AlgebraicClosure RF; let ιE : E →+* F := (algebraMap RF F).comp (algebraMap E RF)
  let a : F := algebraMap RF F RatFunc.X; let fa : F[X] := X ^ k + C a
  have hfa_deg_ge : 2 ≤ fa.natDegree := by rw [natDegree_X_pow_add_C hk a]; exact hk
  obtain ⟨α, hαn⟩ := exists_root_dynatomicPoly hfa_deg_ge hn
  have hfix_n := polyIterate_eval_eq_of_dynatomicPoly_eval_eq_zero hfa_deg_ge hn hαn
  let Λ : F := ((fa.polyIterate n).derivative).eval α
  let A : Subalgebra E F := Algebra.adjoin E {Λ}; have ha_int_A : IsIntegral A a := by
    let S0 : Subring F := Subring.closure (Set.range ιE ∪ {Λ})
    obtain ⟨P, hP_mon, hP_eval⟩ := (mem_integralClosure_iff (R := S0) (A := F)).mp
      (ratFunc_X_mem_integralClosure_of_multiplier K hk hk0 hn2 hfix_n)
    have hsub : S0 ≤ A.toSubring := Subring.closure_le.mpr fun x hx ↦
      hx.elim (fun ⟨c, hc⟩ ↦ hc ▸ A.algebraMap_mem c)
        (fun hx1 ↦ hx1 ▸ Algebra.subset_adjoin (Set.mem_singleton Λ))
    exact ⟨P.map (Subring.inclusion hsub), hP_mon.map _, by rw [eval₂_map]; exact hP_eval⟩
  have hΛ_trans : Transcendental E Λ := fun halg ↦ by
    have : Algebra.IsIntegral E A := Algebra.IsIntegral.adjoin fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; exact hx ▸ halg.isIntegral
    have : IsScalarTower E A F := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower E RF F := IsScalarTower.of_algebraMap_eq' rfl
    obtain ⟨P, hP_mon, hP_eval⟩ := isIntegral_trans (R := E) (A := A) (B := F) a ha_int_A
    have hP_EX : (algebraMap E[X] RF) (P.eval₂ C X) = 0 := (algebraMap RF F).injective (by
      have hcomp : (algebraMap RF F).comp ((algebraMap E[X] RF).comp C) = algebraMap E F :=
        RingHom.ext fun _ ↦ rfl
      rw [map_zero, hom_eval₂, hom_eval₂, RatFunc.algebraMap_X, hcomp]; exact hP_eval)
    rw [eval₂_C_X] at hP_EX
    exact hP_mon.ne_zero (IsFractionRing.injective E[X] RF (hP_EX.trans (map_zero _).symm))
  have hdn_pos : 1 ≤ d / n := Nat.div_pos (Nat.le_of_dvd (by omega) hnd) (by omega)
  have hdn_gt1 := one_lt_div_of_dvd_of_lt hn hnd hnd_lt
  let instAlgEF : Algebra E F := RingHom.toAlgebra ιE
  have hchar_eq : ringChar E = ringChar K :=
    ringChar.eq_iff.mpr (charP_of_injective_algebraMap (algebraMap K E).injective (ringChar K))
  by_cases hp0 : ringChar E = 0
  · obtain ⟨ζ, hζ_prim⟩ := exists_primitiveRoot_of_not_ringChar_dvd E hdn_pos (by
      intro h; have := ringChar.dvd h; rw [hp0, zero_dvd_iff] at this; omega)
    obtain ⟨c, αE, hx₁_n, hderiv₁_n⟩ := exists_specialization_over_algClosed hk hn
      (show Transcendental E Λ from hΛ_trans) ha_int_A hfix_n hαn rfl ζ
    exact not_dvd_of_common_root_algClosed hk hn hdvd (natDegree_X_pow_add_C hk c)
      (monic_X_pow_add_C hk c) hx₁_n
      (dynatomicPoly_eval_eq_zero_of_primitiveRoot_multiplier
        (by rw [natDegree_X_pow_add_C hk c]; exact hk) hn hnd_lt hnd (by omega)
        hζ_prim hx₁_n hderiv₁_n (hζ_prim.isRoot_cyclotomic (by omega)))
  · set p := ringChar E; let instCharP : CharP E p := ringChar.charP E
    have hp_prime : p.Prime := (@CharP.char_is_prime_or_zero E _ _ _ p instCharP).resolve_right hp0
    set q := d / n; set s := q.factorization p; set u := q / p ^ s
    have hq_split : p ^ s * u = q := Nat.mul_div_cancel' (Nat.ordProj_dvd q p)
    have hpu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp_prime (by omega)
    have hu_pos : 1 ≤ u :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd q p)) (Nat.pow_pos hp_prime.pos)
    by_cases hu1 : u = 1
    · have hs_pos : 1 ≤ s := by
        by_contra hs0; push Not at hs0; have hs0' : s = 0 := by omega
        rw [hs0', pow_zero, one_mul, hu1] at hq_split; omega
      obtain ⟨c, αE, hx₁_n, hderiv₁_n⟩ := exists_specialization_over_algClosed hk hn
        (show Transcendental E Λ from hΛ_trans) ha_int_A hfix_n hαn rfl (1 : E)
      let f₁ : E[X] := X ^ k + C c
      have hf₁_deg : f₁.natDegree = k := natDegree_X_pow_add_C hk c
      have hf₁_deg_ge : 2 ≤ f₁.natDegree := by rw [hf₁_deg]; exact hk
      have hfix_n₁ := polyIterate_eval_eq_of_dynatomicPoly_eval_eq_zero hf₁_deg_ge hn hx₁_n
      let hex : ∃ r : ℕ, 1 ≤ r ∧ (f₁.polyIterate r).eval αE = αE := ⟨n, hn, hfix_n₁⟩
      set m := @Nat.find (fun r ↦ 1 ≤ r ∧ (f₁.polyIterate r).eval αE = αE)
        (Classical.decPred _) hex
      have hm_pos : 1 ≤ m := (@Nat.find_spec _ (Classical.decPred _) hex).1
      have hfix_m : (f₁.polyIterate m).eval αE = αE :=
        (@Nat.find_spec _ (Classical.decPred _) hex).2
      have hexact_m : ∀ r : ℕ, 1 ≤ r → r < m → r ∣ m → (f₁.polyIterate r).eval αE ≠ αE :=
        fun r hr hlt _ hfix_r ↦
          @Nat.find_min _ (Classical.decPred _) hex r hlt ⟨hr, hfix_r⟩
      have hm_dvd_n : m ∣ n := by
        set g := Nat.gcd m n; have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right m (by omega)
        refine Nat.gcd_eq_right_iff_dvd.mp (by
          by_contra hne
          rw [Nat.gcd_comm] at hne
          change g ≠ m at hne
          have hlt_g : g < m :=
            lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m n)) hne
          refine hexact_m g hg_pos hlt_g (Nat.gcd_dvd_left m n) ?_
          have hbez := Nat.gcd_eq_gcd_ab m n; dsimp only [g] at hg_pos
          have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
          have hn0 : (0 : ℤ) < n := Nat.cast_pos.mpr (by omega)
          rcases le_or_gt (Nat.gcdA m n) 0 with ha0 | ha0
          · have hb0 : 0 ≤ Nat.gcdB m n := by
              have : (0 : ℤ) < Nat.gcd m n := Nat.cast_pos.mpr hg_pos; nlinarith
            have h2 : n * (Nat.gcdB m n).natAbs = g + m * (Nat.gcdA m n).natAbs := by
              zify [Int.ofNat_natAbs_of_nonpos ha0, Int.ofNat_natAbs_of_nonneg hb0]; linarith
            have h_lhs := polyIterate_mul_eval_of_fixed f₁ hfix_n₁ (Nat.gcdB m n).natAbs
            rwa [mul_comm, h2, polyIterate_add, eval_comp, mul_comm m _,
              polyIterate_mul_eval_of_fixed f₁ hfix_m] at h_lhs
          · have hb0 : Nat.gcdB m n ≤ 0 := by
              have hgle : (Nat.gcd m n : ℤ) ≤ m := Nat.cast_le.mpr (Nat.gcd_le_left n (by omega))
              have h1 : (1 : ℤ) ≤ Nat.gcdA m n := by omega
              nlinarith
            have h1 : m * (Nat.gcdA m n).natAbs = g + n * (Nat.gcdB m n).natAbs := by
              zify [Int.ofNat_natAbs_of_nonneg ha0.le, Int.ofNat_natAbs_of_nonpos hb0]; linarith
            have h_lhs := polyIterate_mul_eval_of_fixed f₁ hfix_m (Nat.gcdA m n).natAbs
            rwa [mul_comm, h1, polyIterate_add, eval_comp, mul_comm n _,
              polyIterate_mul_eval_of_fixed f₁ hfix_n₁] at h_lhs)
      have hm_dvd_d : m ∣ d := dvd_trans hm_dvd_n hnd
      have hm_lt_d : m < d := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hm_dvd_n) hnd_lt
      set μ := ((f₁.polyIterate m).derivative).eval αE
      have hev_dm := eval_dynatomicPoly_fixedPoint (two_le_natDegree_polyIterate hf₁_deg_ge hm_pos)
        hfix_m (one_lt_div_of_dvd_of_lt hm_pos hm_dvd_d hm_lt_d)
      change (dynatomicPoly (f₁.polyIterate m) (d / m)).eval αE = (cyclotomic (d / m) E).eval μ
        at hev_dm
      by_cases hmn : m = n
      · have hμ_eq_one : μ = 1 := by dsimp only [μ]; rw [hmn, hderiv₁_n]
        have hdm_eq : d / m = p ^ s * 1 := by rw [hmn, ← hu1]; exact hq_split.symm
        conv_rhs at hev_dm => rw [hμ_eq_one, hdm_eq]
        rw [@cyclotomic_prime_pow_mul_charP E _ p hp_prime instCharP s 1 le_rfl
            (by simp [hp_prime.ne_one]), eval_pow, cyclotomic_one, eval_sub, eval_X, eval_one,
          sub_self, zero_pow (Nat.totient_pos.mpr (Nat.pow_pos hp_prime.pos)).ne'] at hev_dm
        exact not_dvd_of_common_root_algClosed hk hn hdvd hf₁_deg (monic_X_pow_add_C hk c) hx₁_n
          (dynatomicPoly_eq_zero_of_exact_period_and_iterate hf₁_deg_ge hm_pos hm_lt_d hm_dvd_d
            hfix_m hexact_m hev_dm)
      · have hm_lt_n : m < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hm_dvd_n) hmn
        have hnm_gt1 : 1 < n / m := one_lt_div_of_dvd_of_lt hm_pos hm_dvd_n hm_lt_n
        have hnm_pos : 1 ≤ n / m := by omega
        obtain ⟨U, hU⟩ : dynatomicPoly f₁ n ∣ dynatomicPoly (f₁.polyIterate m) (n / m) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hm_dvd_n]
          exact dynatomicPoly_dvd_dynatomicPoly_iterate hf₁_deg_ge hm_pos hnm_pos
        have hiter_nm : (dynatomicPoly (f₁.polyIterate m) (n / m)).eval αE = 0 := by
          have h0 := congr_arg (eval αE) hU
          rwa [eval_mul, hx₁_n, zero_mul] at h0
        have hev_nm := eval_dynatomicPoly_fixedPoint
          (two_le_natDegree_polyIterate hf₁_deg_ge hm_pos) hfix_m hnm_gt1
        change (dynatomicPoly (f₁.polyIterate m) (n / m)).eval αE = (cyclotomic (n / m) E).eval μ
          at hev_nm
        have hcyc_nm : (cyclotomic (n / m) E).eval μ = 0 := hev_nm.symm.trans hiter_nm
        set r := (n / m).factorization p
        set v := (n / m) / p ^ r
        have hnm_split : p ^ r * v = n / m := Nat.mul_div_cancel' (Nat.ordProj_dvd (n / m) p)
        have hpv : ¬ p ∣ v := Nat.not_dvd_ordCompl hp_prime (by omega)
        have hv_pos : 1 ≤ v :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (n / m) p))
            (Nat.pow_pos hp_prime.pos)
        have hcyc_v : (cyclotomic v E).eval μ = 0 := by
          have hpow0 : ((cyclotomic v E).eval μ) ^ Nat.totient (p ^ r) = 0 := by
            rw [← eval_pow,
              ← @cyclotomic_prime_pow_mul_charP E _ p hp_prime instCharP r v hv_pos hpv,
              hnm_split]
            exact hcyc_nm
          exact eq_zero_of_pow_eq_zero hpow0
        have hdm_split : d / m = p ^ (s + r) * v := by
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
          calc m * (d / m) = d := Nat.mul_div_cancel' hm_dvd_d
            _ = n * q := (Nat.mul_div_cancel' hnd).symm
            _ = (m * (n / m)) * (p ^ s * u) := by rw [Nat.mul_div_cancel' hm_dvd_n, hq_split]
            _ = m * (p ^ (s + r) * v) := by
              rw [← hnm_split, hu1, mul_one, pow_add]; ring
        conv_rhs at hev_dm => rw [hdm_split]
        rw [@cyclotomic_prime_pow_mul_charP E _ p hp_prime instCharP (s + r) v hv_pos hpv,
          eval_pow, hcyc_v, zero_pow (Nat.totient_pos.mpr (Nat.pow_pos hp_prime.pos)).ne'] at hev_dm
        exact not_dvd_of_common_root_algClosed hk hn hdvd hf₁_deg (monic_X_pow_add_C hk c) hx₁_n
          (dynatomicPoly_eq_zero_of_exact_period_and_iterate hf₁_deg_ge hm_pos hm_lt_d hm_dvd_d
            hfix_m hexact_m hev_dm)
    · obtain ⟨ζ, hζ_prim⟩ := exists_primitiveRoot_of_not_ringChar_dvd E hu_pos
        fun hu0 ↦ hpu (ringChar.dvd hu0)
      obtain ⟨c, αE, hx₁_n, hderiv₁_n⟩ := exists_specialization_over_algClosed hk hn
        (show Transcendental E Λ from hΛ_trans) ha_int_A hfix_n hαn rfl ζ
      exact not_dvd_of_common_root_algClosed hk hn hdvd (natDegree_X_pow_add_C hk c)
        (monic_X_pow_add_C hk c) hx₁_n
        (dynatomicPoly_eval_eq_zero_of_primitiveRoot_multiplier
          (by rw [natDegree_X_pow_add_C hk c]; exact hk) hn hnd_lt hnd (by omega)
          hζ_prim hx₁_n hderiv₁_n (by
            change (cyclotomic q E).eval ζ = 0
            rw [← hq_split, @cyclotomic_prime_pow_mul_charP E _ p hp_prime instCharP s u hu_pos hpu,
              eval_pow, hζ_prim.isRoot_cyclotomic (by omega),
              zero_pow (Nat.totient_pos.mpr (Nat.pow_pos hp_prime.pos)).ne']))

/-- Example 3.2 (characteristic zero `[CharZero K]`): for `k ≥ 2`, `1 ≤ n`, `1 ≤ d`, and `n ∣ d`,
`Φ_{f,n}(x)` does not divide `Φ_{f,d}(x) - 1` for the generic degree-`k` polynomial over `K`. -/
theorem not_dynatomicPoly_dvd_sub_one_generic_of_charZero {K : Type*} [Field K] [CharZero K]
    {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) (hnd : n ∣ d) :
    let R := MvPolynomial (Fin (k + 1)) K; let L := FractionRing R
    let fL : L[X] := (genericPoly K k).map (algebraMap R L)
    ¬ (dynatomicPoly fL n ∣ dynatomicPoly fL d - 1) :=
  not_dynatomicPoly_dvd_sub_one_generic_of_not_char_dvd hk
    (Nat.cast_ne_zero.mpr (by omega)) hn hd hnd

/-- Example 3.2 (unconditional characteristic-free statement): for any field `K`, `k ≥ 2`,
`1 ≤ n`, `1 ≤ d`, and `n ∣ d`, `Φ_{f,n}(x)` does not divide `Φ_{f,d}(x) - 1` for the generic
degree-`k` polynomial over `K`. -/
theorem not_dynatomicPoly_dvd_sub_one_generic {K : Type*} [Field K]
    {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) (hnd : n ∣ d) :
    let R := MvPolynomial (Fin (k + 1)) K; let L := FractionRing R
    let fL : L[X] := (genericPoly K k).map (algebraMap R L)
    ¬ (dynatomicPoly fL n ∣ dynatomicPoly fL d - 1) := by
  by_cases hk0 : (k : K) = 0
  · exact not_dynatomicPoly_dvd_sub_one_generic_of_char_dvd hk hk0 hn hd hnd
  · exact not_dynatomicPoly_dvd_sub_one_generic_of_not_char_dvd hk hk0 hn hd hnd

end NecessaryCondition

end Papers.arxiv_2108_09333
