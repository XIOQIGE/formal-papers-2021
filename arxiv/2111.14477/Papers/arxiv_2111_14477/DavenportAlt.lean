module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "Zero-sum constants related to the Jacobi symbol", arXiv:2111.14477,
   https://arxiv.org/abs/2111.14477. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14477.DavenportJacobi

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Subgroup Index and Zero-Sum Lemma for `L(n; p')` (`arXiv:2111.14477v3`, Sections 4–5)

This module formalizes the subgroup-index proposition for `L(n; p')` and the weighted zero-sum
lemma from Sections 4–5 of `main.tex` (`arXiv:2111.14477v3`):
`indexl` and `gl` (with first-disjunct helper `gl_of_atMostOneUnit`, literal-statement
counterexample `gl_literal_counterexample`, direct refutation `gl_literal_false`, and
second-disjunct witness `gl_second_disjunct_witness`), under standard Lean axioms. The
Davenport-constant evaluations `ld` and `ld2` live in `DavenportAltEval`.

## Main declarations

- **Subgroup index proposition**: `indexl`.
- **Zero-sum lemma (Lemma 5.1), refutation, and witnesses**: `gl_of_atMostOneUnit`, `gl`,
  `gl_literal_counterexample`, `gl_literal_false`, `gl_second_disjunct_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.14477v3`):
- Section 4 Proposition 4.2 (`main.tex:365-389`): `indexl`.
- Section 5 Lemma 5.1 (`main.tex:449-461`): `gl_of_atMostOneUnit`, `gl` (repaired second
  disjunct), `gl_literal_counterexample`, `gl_literal_false`, `gl_second_disjunct_witness`.
- Section 5 Theorems 5.2 and 5.3 (`main.tex:465-526`): formalized in
  `DavenportAltEval`.

## Formalization notes

- **Omitted `7 ≤ p` hypothesis in Lemma 5.1 (`main.tex:449-451`, `arXiv:2111.14477v3`)**: The
  second disjunct added in `v3` ("or suppose there is a prime divisor `p` of `n / p'` such that at
  least three terms of `S` are coprime to `p`") invokes Lemma 3.2 in its proof (`main.tex:458`)
  while omitting `7 ≤ p` on the chosen prime divisor `p` of `n / p'`. Literally without `7 ≤ p`,
  it fails at `n = 35`, `p' = 7`, `p = 5`, `S = [1, 1, 1]` (`gl_literal_counterexample`,
  `gl_literal_false`). The repaired statement `gl` restores the sharp `7 ≤ p` condition on `p`
  (preserving the unguarded first disjunct and not requiring other prime divisors of `n / p'` to
  be `≥ 7`).
-/

public section

namespace Papers.arxiv_2111_14477

open scoped BigOperators NumberTheorySymbols

/-! ### 1. Shared Arithmetic & Sequence Helpers -/

private lemma prime_jacobiSym_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ g : (ZMod p)ˣ, J((g : ZMod p).val | p) = -1 :=
  exists_unit_jacobiSym_neg_one (hp.eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr)
    hp.not_isSquare

private lemma coprime_castHom_prime_unitPowSet_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpd : p ∣ n) {S : List (ZMod n)}
    (h2 : 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}) :
    (S.map (ZMod.castHom hpd (ZMod p))).IsWeightedZeroSum (ZMod.unitPowSet p 1) := by
  classical
  have : NeZero n := ⟨hn⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have hpd1 : p ^ 1 ∣ n := by simpa using hpd
  let S₁ : List (ZMod (p ^ 1)) := S.map (ZMod.castHom hpd1 (ZMod (p ^ 1)))
  have hcop_eq : ∀ i : Fin S.length,
      (S₁[i.1]'(by simp [S₁])).val.Coprime p ↔ S[i].val.Coprime p := fun i ↦ by
    have hval : (S₁[i.1]'(by simp [S₁])).val = S[i].val % p := by
      simp only [S₁, List.getElem_map]
      conv_lhs => rw [← ZMod.natCast_zmod_val S[i.1]]
      rw [ZMod.castHom_apply, ZMod.cast_natCast hpd1, ZMod.val_natCast, pow_one, Fin.getElem_fin]
    rw [hval, Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.coprime_comm,
      hp.coprime_iff_not_dvd, Nat.dvd_mod_iff (dvd_refl p)]
  have hcard1 : 2 ≤ Nat.card {i : Fin S₁.length // S₁[i].val.Coprime p} := by
    refine le_trans h2 (le_of_eq ?_)
    refine Nat.card_congr (Equiv.subtypeEquiv (finCongr (by simp [S₁])) fun i ↦ ?_)
    exact (hcop_eq i).symm
  have h1 : S₁.IsWeightedZeroSum (ZMod.unitPowSet (p ^ 1) 1) := gri hp hp2 1 hcard1
  have hmap_eq : S₁.map e = S.map (ZMod.castHom hpd (ZMod p)) := by
    rw [List.map_map]
    have hcomp : RingHom.comp e.toRingHom (ZMod.castHom hpd1 (ZMod (p ^ 1))) =
        ZMod.castHom hpd (ZMod p) := Subsingleton.elim _ _
    congr 1
    exact congrArg DFunLike.coe hcomp
  have himg : e.toRingHom '' ZMod.unitPowSet (p ^ 1) 1 ⊆ ZMod.unitPowSet p 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [ZMod.unitPowSet_one_exponent] at hx ⊢
    exact hx.map e.toRingHom
  rw [← hmap_eq]
  exact h1.map_ringHom e.toRingHom himg

private lemma squarefree_div_coprime {n p : ℕ} (hsq : Squarefree n) (hp : p.Prime) (hpd : p ∣ n) :
    p.Coprime (n / p) :=
  hp.coprime_iff_not_dvd.mpr fun hdiv ↦
    hp.not_isUnit (hsq p (by
      calc
        p * p ∣ p * (n / p) := mul_dvd_mul_left p hdiv
        _ = n := Nat.mul_div_cancel' hpd))

private lemma castHom_coprime_prime_iff {n m p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hm : m ∣ n) (hpm : p ∣ m) (x : ZMod n) :
    (ZMod.castHom hm (ZMod m) x).val.Coprime p ↔ x.val.Coprime p := by
  have : NeZero n := ⟨hn⟩
  have hm0 : m ≠ 0 := fun h ↦ hn (zero_dvd_iff.mp (h ▸ hm))
  have : NeZero m := ⟨hm0⟩
  have hval : (ZMod.castHom hm (ZMod m) x).val = x.val % m := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.castHom_apply, ZMod.cast_natCast hm, ZMod.val_natCast]
  rw [hval, Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.coprime_comm,
    hp.coprime_iff_not_dvd, Nat.dvd_mod_iff hpm]

/-! ### 2. Subgroup Index Proposition and Lemma `\label{gl}` -/

/-- Section 4 Proposition (`main.tex:365-367`): for odd `n` and prime `p ∣ n`,
`L(n; p) = U(n)` if `p` is the unique prime divisor of `n` with `v_p(n)` odd, and otherwise
`L(n; p)` has index `2` in `U(n)`. -/
theorem indexl {n p : ℕ} (hn : Odd n) (hp : p.Prime) (hpd : p ∣ n) :
    ((Odd (n.factorization p) ∧ ∀ q ∈ n.primeFactors, Odd (n.factorization q) → q = p) →
        jacobiAltKernel n p = ZMod.unitPowSet n 1 ∧ (jacobiAltUnitHom n p hn hpd).ker = ⊤) ∧
    (¬ (Odd (n.factorization p) ∧ ∀ q ∈ n.primeFactors, Odd (n.factorization q) → q = p) →
        (jacobiAltUnitHom n p hn hpd).ker.index = 2) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  let r := n.factorization p
  let pr := p ^ r
  let m := ordCompl[p] n
  have hmul : pr * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : pr.Coprime m := (Nat.coprime_ordCompl hp hn0).pow_left r
  have hm_pos : 0 < m := Nat.ordCompl_pos p hn0
  have hm_odd : Odd m := hn.of_dvd_nat (Nat.ordCompl_dvd n p)
  have hr_pos : 0 < r := Nat.Prime.factorization_pos_of_dvd hp hn0 hpd
  have hpr0 : pr ≠ 0 := pow_ne_zero r hp.ne_zero
  have hm_fact : ∀ q, q ≠ p → m.factorization q = n.factorization q := fun q hqp ↦ by
    dsimp only [m]
    rw [Nat.factorization_ordCompl n p, Finsupp.erase_ne hqp]
  have h_eval : ∀ u : (ZMod n)ˣ,
      ((jacobiAltUnitHom n p hn hpd u : ℤˣ) : ℤ) =
        J((u : ZMod n).val | p) ^ (r + 1) * J((u : ZMod n).val | m) := fun u ↦ by
    rw [jacobiAltUnitHom_apply, jacobiSym_mul_of_eq hmul hpr0 hm_pos.ne', jacobiSym.pow_right]
    ring
  constructor
  · rintro ⟨hr_odd, huniq⟩
    have hm_sq : IsSquare m := by
      let k := ∏ q ∈ m.primeFactors, q ^ (m.factorization q / 2)
      refine ⟨k, ?_⟩
      have heven : ∀ q ∈ m.primeFactors, Even (m.factorization q) := fun q hq ↦ by
        have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
        have hqn : q ∣ n := dvd_trans hqm (Nat.ordCompl_dvd n p)
        have hqp : q ≠ p := fun heq ↦ by
          subst heq
          exact (Nat.Prime.dvd_iff_not_coprime hp).mp hqm (Nat.coprime_ordCompl hp hn0)
        have hq_mem : q ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqn, hn0⟩
        rw [hm_fact q hqp, ← Nat.not_odd_iff_even]
        exact fun hodd ↦ hqp (huniq q hq_mem hodd)
      calc
        m = ∏ q ∈ m.primeFactors, q ^ m.factorization q :=
            Nat.prod_primeFactors_pow_factorization hm_pos.ne'
        _ = ∏ q ∈ m.primeFactors, (q ^ (m.factorization q / 2)) ^ 2 := by
            refine Finset.prod_congr rfl fun q hq ↦ ?_
            rcases even_iff_two_dvd.mp (heven q hq) with ⟨t, ht⟩
            rw [← pow_mul]
            congr 1; omega
        _ = (∏ q ∈ m.primeFactors, q ^ (m.factorization q / 2)) ^ 2 :=
            Finset.prod_pow m.primeFactors 2 fun q ↦ q ^ (m.factorization q / 2)
        _ = k * k := sq k
    have hker : (jacobiAltUnitHom n p hn hpd).ker = ⊤ := by
      rw [eq_top_iff]
      intro u _
      rw [MonoidHom.mem_ker, Units.ext_iff, h_eval u, Units.val_one]
      have hcop_p : ((u : ZMod n).val : ℤ).gcd p = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right hpd
      have hsq_p : J((u : ZMod n).val | p) ^ (r + 1) = 1 := by
        obtain ⟨t, ht⟩ := hr_odd
        have h2t : r + 1 = 2 * (t + 1) := by omega
        rw [h2t, pow_mul, jacobiSym.sq_one hcop_p, one_pow]
      have hj_m : J((u : ZMod n).val | m) = 1 := by
        rcases hm_sq with ⟨k, hk⟩
        have hcop_k : ((u : ZMod n).val : ℤ).gcd k = 1 := by
          rw [Int.gcd_natCast_natCast]
          exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right
            (Nat.dvd_trans (Nat.dvd_trans (dvd_mul_right k k) (dvd_of_eq hk.symm))
              (Nat.ordCompl_dvd n p))
        conv_lhs => arg 2; rw [hk, ← sq]
        rw [jacobiSym.pow_right, jacobiSym.sq_one hcop_k]
      rw [hsq_p, hj_m, mul_one]
    refine ⟨?_, hker⟩
    apply Set.Subset.antisymm (jacobiAltKernel_subset_unitPowSet_one n p)
    intro a ha
    rcases ZMod.unitPowSet_one_exponent n ▸ ha with ⟨u, rfl⟩
    rw [coe_mem_jacobiAltKernel_iff_ker hn hpd u, hker]
    trivial
  · intro hnot
    have hex_neg : ∃ a : (ZMod n)ˣ, jacobiAltUnitHom n p hn hpd a = -1 := by
      by_cases hr_odd : Odd r
      · have hex_q : ∃ q ∈ n.primeFactors, Odd (n.factorization q) ∧ q ≠ p := by
          by_contra hall
          push Not at hall
          exact hnot ⟨hr_odd, fun q hq hq_odd ↦ hall q hq hq_odd⟩
        obtain ⟨q, hq_mem, hq_odd, hqp⟩ := hex_q
        have hm_nsq : ¬ IsSquare m := by
          rintro ⟨k, hk⟩
          have hq_even : Even (m.factorization q) := by
            rw [hk, ← sq, Nat.factorization_pow]
            exact ⟨k.factorization q, by simp [two_mul]⟩
          rw [hm_fact q hqp] at hq_even
          exact (Nat.not_even_iff_odd.mpr hq_odd) hq_even
        obtain ⟨c, hc⟩ := exists_unit_jacobiSym_neg_one hm_odd hm_nsq
        obtain ⟨a, ha1, ha2⟩ := exists_unit_crt hmul hcop (Nat.ordProj_dvd n p)
          (Nat.ordCompl_dvd n p) 1 c
        refine ⟨a, Units.ext ?_⟩
        rw [h_eval a]
        have hj_p : J((a : ZMod n).val | p) = 1 := by
          have hcomp : ZMod.castHom hpd (ZMod p) =
              RingHom.comp (ZMod.castHom (dvd_pow_self p hr_pos.ne') (ZMod p))
                (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod pr)) := Subsingleton.elim _ _
          rw [← jacobiSym_castHom_eq hpd (a : ZMod n), hcomp, RingHom.comp_apply, ha1]
          have : NeZero pr := ⟨hpr0⟩
          have : NeZero p := ⟨hp.ne_zero⟩
          rw [Units.val_one, map_one, ZMod.val_one'' hp.ne_one, Nat.cast_one, jacobiSym.one_left]
        have hj_m : J((a : ZMod n).val | m) = -1 := by
          rw [← jacobiSym_castHom_eq (Nat.ordCompl_dvd n p) (a : ZMod n), ha2, hc]
        rw [hj_p, one_pow, one_mul, hj_m, Units.val_neg, Units.val_one]
      · have hr_even : Even r := Nat.not_odd_iff_even.mp hr_odd
        have hp2 : p ≠ 2 := fun h ↦ by
          subst h
          exact absurd hn (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hpd))
        obtain ⟨b₀, hb₀⟩ := prime_jacobiSym_neg_one hp hp2
        have : NeZero pr := ⟨hpr0⟩
        obtain ⟨b, hb⟩ := ZMod.unitsMap_surjective (dvd_pow_self p hr_pos.ne') b₀
        obtain ⟨a, ha1, ha2⟩ := exists_unit_crt hmul hcop (Nat.ordProj_dvd n p)
          (Nat.ordCompl_dvd n p) b 1
        refine ⟨a, Units.ext ?_⟩
        rw [h_eval a]
        have hj_p : J((a : ZMod n).val | p) = -1 := by
          have hcomp : ZMod.castHom hpd (ZMod p) =
              RingHom.comp (ZMod.castHom (dvd_pow_self p hr_pos.ne') (ZMod p))
                (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod pr)) := Subsingleton.elim _ _
          have hb_val : ZMod.castHom (dvd_pow_self p hr_pos.ne') (ZMod p) (b : ZMod pr) =
              (b₀ : ZMod p) := by
            have hu := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hb
            simpa [ZMod.unitsMap_def] using hu
          rw [← jacobiSym_castHom_eq hpd (a : ZMod n), hcomp, RingHom.comp_apply, ha1, hb_val,
            hb₀]
        have hj_m : J((a : ZMod n).val | m) = 1 := by
          rw [← jacobiSym_castHom_eq (Nat.ordCompl_dvd n p) (a : ZMod n), ha2]
          rcases eq_or_ne m 1 with hm1 | hm1
          · exact (congrArg (fun k ↦ J(((1 : (ZMod m)ˣ) : ZMod m).val | k)) hm1).trans
              (jacobiSym.one_right _)
          · have : NeZero m := ⟨hm_pos.ne'⟩
            rw [Units.val_one, ZMod.val_one'' hm1, Nat.cast_one, jacobiSym.one_left]
        have hr1_odd : Odd (r + 1) := hr_even.add_one
        rw [hj_p, hr1_odd.neg_one_pow, hj_m, mul_one, Units.val_neg, Units.val_one]
    have hsurj : Function.Surjective (jacobiAltUnitHom n p hn hpd) := by
      intro y
      rcases Int.units_eq_one_or y with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact hex_neg
    let e := QuotientGroup.quotientKerEquivOfSurjective (jacobiAltUnitHom n p hn hpd) hsurj
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    decide

private lemma gl_of_castHom_jacobiKernel {n p' : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hp' : p' ∈ n.primeFactors) {S : List (ZMod n)}
    (h2_p' : 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p'})
    (hS'_wzs : (S.map (ZMod.castHom
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp'))
      (ZMod (n / p')))).IsWeightedZeroSum (jacobiKernel (n / p'))) :
    S.IsWeightedZeroSum (jacobiAltKernel n p') := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hp'_prime := Nat.prime_of_mem_primeFactors hp'
  have hp'd : p' ∣ n := Nat.dvd_of_mem_primeFactors hp'
  have hp'2 : p' ≠ 2 := fun h ↦ by
    subst h; exact absurd hn (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hp'd))
  let n' := n / p'
  have hn'd : n' ∣ n := Nat.div_dvd_of_dvd hp'd
  have hmul : n' * p' = n := Nat.div_mul_cancel hp'd
  have hcop : n'.Coprime p' := (squarefree_div_coprime hsq hp'_prime hp'd).symm
  have hSp'_wzs :
      (S.map (ZMod.castHom hp'd (ZMod p'))).IsWeightedZeroSum (ZMod.unitPowSet p' 1) :=
    coprime_castHom_prime_unitPowSet_one hn0 hp'_prime hp'2 hp'd h2_p'
  exact obs3 hmul hcop hn'd hp'd
    (fun b hb c hc ↦ crt_jacobiAltKernel hn hp'_prime hmul hcop hn'd hp'd hb hc)
    hS'_wzs hSp'_wzs

private lemma castHom_div_prime_two_coprime {n p' : ℕ} (hn0 : n ≠ 0) (hp' : p' ∈ n.primeFactors)
    {S : List (ZMod n)}
    (h2 : ∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}) :
    let hn'd : n / p' ∣ n := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')
    ∀ p ∈ (n / p').primeFactors, 2 ≤ Nat.card {i : Fin (S.map (ZMod.castHom hn'd
      (ZMod (n / p')))).length //
      (S.map (ZMod.castHom hn'd (ZMod (n / p'))))[i].val.Coprime p} := by
  classical
  intro hn'd p hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ n / p' := Nat.dvd_of_mem_primeFactors hp
  have hp_n : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hpm hn'd, hn0⟩
  refine le_trans (h2 p hp_n) (le_of_eq ?_)
  refine Nat.card_congr (Equiv.subtypeEquiv (finCongr (by simp)) fun i ↦ ?_)
  simpa using (castHom_coprime_prime_iff hn0 hp_prime hn'd hpm S[i]).symm

private lemma card_coprime_ones_triple {m : ℕ} (hm : 1 < m) (q : ℕ) :
    Nat.card {i : Fin ([1, 1, 1] : List (ZMod m)).length //
      ([1, 1, 1] : List (ZMod m))[i].val.Coprime q} = 3 := by
  have : NeZero m := ⟨by omega⟩
  have hall : ∀ i : Fin ([1, 1, 1] : List (ZMod m)).length,
      ([1, 1, 1] : List (ZMod m))[i].val.Coprime q := fun i ↦ by
    have h1 : ([1, 1, 1] : List (ZMod m))[i] = 1 := by
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · rfl
      · rfl
      · rfl
      · change k + 1 + 1 + 1 < 3 at hk; omega
    rw [h1, ZMod.val_one'' hm.ne']
    exact Nat.coprime_one_left q
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_fin]
  rfl

private lemma squarefree_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Squarefree (p * q) :=
  Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr hne, hp.squarefree, hq.squarefree⟩

/-- First disjunct of Lemma `\label{gl}` (`main.tex:449-456`): for odd squarefree `n` and prime
`p' ∈ n.primeFactors`, if every prime divisor of `n` has at least two terms of `S` coprime to it
and `S mod (n / p')` has at most one unit, then `S` is `L(n; p')`-weighted zero-sum. -/
theorem gl_of_atMostOneUnit {n p' : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hp' : p' ∈ n.primeFactors) {S : List (ZMod n)}
    (h2 : ∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p})
    (h1 : Nat.card {i : Fin (S.map (ZMod.castHom
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')) (ZMod (n / p')))).length //
      IsUnit (S.map (ZMod.castHom
        (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')) (ZMod (n / p'))))[i]} ≤ 1) :
    S.IsWeightedZeroSum (jacobiAltKernel n p') := by
  have hn'd : n / p' ∣ n := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')
  exact gl_of_castHom_jacobiKernel hn hsq hp' (h2 p' hp')
    (gs (hn.of_dvd_nat hn'd) (hsq.squarefree_of_dvd hn'd)
      (castHom_div_prime_two_coprime hn.pos.ne' hp' h2) h1)

/-- Repaired Lemma `\label{gl}` (`main.tex:449-461`): for odd squarefree `n` and prime
`p' ∈ n.primeFactors`, if every prime divisor of `n` has at least two terms of `S` coprime to it
and either `S mod (n / p')` has at most one unit or some prime divisor `p ∈ (n / p').primeFactors`
satisfies `7 ≤ p` and has at least three terms of `S` coprime to `p`, then `S` is
`L(n; p')`-weighted zero-sum. -/
theorem gl {n p' : ℕ} (hn : Odd n) (hsq : Squarefree n) (hp' : p' ∈ n.primeFactors)
    {S : List (ZMod n)}
    (h2 : ∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p})
    (hcond : Nat.card {i : Fin (S.map (ZMod.castHom
        (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')) (ZMod (n / p')))).length //
        IsUnit (S.map (ZMod.castHom
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')) (ZMod (n / p'))))[i]} ≤ 1 ∨
      (∃ p ∈ (n / p').primeFactors,
        7 ≤ p ∧ 3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p})) :
    S.IsWeightedZeroSum (jacobiAltKernel n p') := by
  rcases hcond with h1 | ⟨p₀, hp₀, hp₀7, h3⟩
  · exact gl_of_atMostOneUnit hn hsq hp' h2 h1
  · classical
    have hn0 : n ≠ 0 := hn.pos.ne'
    have hn'd : n / p' ∣ n := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')
    have hS'_3 : 3 ≤ Nat.card {i : Fin (S.map (ZMod.castHom hn'd (ZMod (n / p')))).length //
        (S.map (ZMod.castHom hn'd (ZMod (n / p'))))[i].val.Coprime p₀} := by
      refine le_trans h3 (le_of_eq ?_)
      refine Nat.card_congr (Equiv.subtypeEquiv (finCongr (by simp)) fun i ↦ ?_)
      simpa using (castHom_coprime_prime_iff hn0 (Nat.prime_of_mem_primeFactors hp₀) hn'd
        (Nat.dvd_of_mem_primeFactors hp₀) S[i]).symm
    exact gl_of_castHom_jacobiKernel hn hsq hp' (h2 p' hp')
      (isWeightedZeroSum_jacobiKernel_of_three_coprime (hn.of_dvd_nat hn'd)
        (hsq.squarefree_of_dvd hn'd) hp₀ hp₀7 (castHom_div_prime_two_coprime hn0 hp' h2) hS'_3)

/-- Literal counterexample to the unguarded statement of Lemma `\label{gl}` (`main.tex:449-451`,
`arXiv:2111.14477v3`): at `n = 35`, `p' = 7`, `p = 5`, and `S = [1, 1, 1] : List (ZMod 35)`, all
literal hypotheses of `\label{gl}` hold, yet `S` is not `L(35; 7)`-weighted zero-sum. -/
theorem gl_literal_counterexample :
    let S : List (ZMod 35) := [1, 1, 1]
    Odd 35 ∧ Squarefree 35 ∧ 7 ∈ (35 : ℕ).primeFactors ∧
      (∀ q ∈ (35 : ℕ).primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime q}) ∧
      5 ∈ (35 / 7 : ℕ).primeFactors ∧
      3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime 5} ∧
      ¬ S.IsWeightedZeroSum (jacobiAltKernel 35 7) := by
  intro S
  have hodd : Odd 35 := by decide
  have hsq : Squarefree 35 :=
    squarefree_mul_primes (p := 5) (q := 7) (by decide) (by decide) (by decide)
  have hp7 : 7 ∈ (35 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have hp5 : 5 ∈ (35 / 7 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have h2 : ∀ q ∈ (35 : ℕ).primeFactors,
      2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime q} := fun q _ ↦ by
    dsimp only [S]
    rw [card_coprime_ones_triple (by decide : 1 < 35) q]
    decide
  have h3 : 3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime 5} := by
    dsimp only [S]
    rw [card_coprime_ones_triple (by decide : 1 < 35) 5]
  refine ⟨hodd, hsq, hp7, h2, hp5, h3, ?_⟩
  intro hwzs
  let f := ZMod.castHom (by decide : 5 ∣ 35) (ZMod 5)
  have hf : f '' jacobiAltKernel 35 7 ⊆ ZMod.unitPowSet 5 2 := by
    rintro _ ⟨a, ha, rfl⟩
    rcases mem_jacobiAltKernel_iff.mp ha with ⟨u, rfl, hu⟩
    let u₅ : (ZMod 5)ˣ := ZMod.unitsMap (by decide : 5 ∣ 35) u
    have hu₅ : (u₅ : ZMod 5) = f (u : ZMod 35) := by simp [u₅, f, ZMod.unitsMap_def]
    rw [← hu₅, ← jacobiKernel_prime (by decide : Nat.Prime 5), coe_mem_jacobiKernel_iff,
      hu₅, jacobiSym_castHom_eq (by decide : 5 ∣ 35) (u : ZMod 35)]
    have hmul_57 := jacobiSym_mul_of_eq (rfl : 5 * 7 = 35) (by decide) (by decide)
      (u : ZMod 35).val
    have hcop_7 : ((u : ZMod 35).val : ℤ).gcd ((7 : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right (by decide)
    have hsq_7 : J((u : ZMod 35).val | 7) ^ 2 = 1 := jacobiSym.sq_one hcop_7
    have heq2 : J((u : ZMod 35).val | 5) * J((u : ZMod 35).val | 7) =
        J((u : ZMod 35).val | 7) := hmul_57.symm.trans hu
    calc
      J((u : ZMod 35).val | 5)
          = J((u : ZMod 35).val | 5) * 1 := (mul_one _).symm
      _ = J((u : ZMod 35).val | 5) * J((u : ZMod 35).val | 7) ^ 2 := by rw [hsq_7]
      _ = (J((u : ZMod 35).val | 5) * J((u : ZMod 35).val | 7)) * J((u : ZMod 35).val | 7) := by
          ring
      _ = J((u : ZMod 35).val | 7) * J((u : ZMod 35).val | 7) := by rw [heq2]
      _ = J((u : ZMod 35).val | 7) ^ 2 := (sq _).symm
      _ = 1 := hsq_7
  have h5 : ([1, 1, 1] : List (ZMod 5)).IsWeightedZeroSum (ZMod.unitPowSet 5 2) := by
    simpa [S, f] using hwzs.map_ringHom f hf
  exact cm_small_prime_remark.2.2 h5

/-- Direct refutation of the literal unguarded statement of Lemma `\label{gl}`
(`main.tex:449-451`, `arXiv:2111.14477v3`). -/
theorem gl_literal_false :
    ¬ (∀ {n p' : ℕ}, Odd n → Squarefree n → ∀ (hp' : p' ∈ n.primeFactors) {S : List (ZMod n)},
        (∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}) →
        (Nat.card {i : Fin (S.map (ZMod.castHom
            (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')) (ZMod (n / p')))).length //
            IsUnit (S.map (ZMod.castHom
              (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')) (ZMod (n / p'))))[i]} ≤ 1 ∨
          ∃ p ∈ (n / p').primeFactors,
            3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}) →
        S.IsWeightedZeroSum (jacobiAltKernel n p')) := by
  intro h
  rcases gl_literal_counterexample with ⟨hn, hsq, hp', h2, hp, h3, hnot⟩
  exact hnot (h hn hsq hp' h2 (Or.inr ⟨5, hp, h3⟩))

private lemma not_card_units_castHom_ones_triple_le_one {n p' : ℕ}
    (hp' : p' ∈ n.primeFactors) :
    let S : List (ZMod n) := [1, 1, 1]
    ¬ Nat.card {i : Fin (S.map (ZMod.castHom
        (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')) (ZMod (n / p')))).length //
        IsUnit (S.map (ZMod.castHom
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp'))
          (ZMod (n / p'))))[i]} ≤ 1 := by
  intro S
  let f := ZMod.castHom (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')) (ZMod (n / p'))
  change ¬ Nat.card {i : Fin (S.map f).length // IsUnit (S.map f)[i]} ≤ 1
  have hall : ∀ i : Fin (S.map f).length, IsUnit (S.map f)[i] := fun i ↦ by
    have h1 : (S.map f)[i] = 1 := by
      rw [Fin.getElem_fin, List.getElem_map]
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · exact map_one f
      · exact map_one f
      · exact map_one f
      · change k + 1 + 1 + 1 < 3 at hk; omega
    rw [h1]
    exact isUnit_one
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_fin]
  simp [S]

/-- Non-vacuity witness for the repaired second disjunct of Lemma `\label{gl}`
(`main.tex:449-451`, `arXiv:2111.14477v3`): at `n = 77`, `p' = 7`, `p = 11`, `S = [1, 1, 1]`, and
at `n = 231`, `p' = 11`, `p = 7`, `S = [1, 1, 1]` (where `n / p' = 21` has prime factor `3 < 7`),
all hypotheses of `gl`'s second disjunct hold, the first disjunct does not hold, and `S` is
`L(n; p')`-weighted zero-sum. -/
theorem gl_second_disjunct_witness :
    (let S : List (ZMod 77) := [1, 1, 1]
    ∃ (hp' : 7 ∈ (77 : ℕ).primeFactors),
      Odd 77 ∧ Squarefree 77 ∧
        (∀ q ∈ (77 : ℕ).primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime q}) ∧
        ¬ (Nat.card {i : Fin (S.map (ZMod.castHom
            (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')) (ZMod (77 / 7)))).length //
            IsUnit (S.map (ZMod.castHom
              (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp'))
              (ZMod (77 / 7))))[i]} ≤ 1) ∧
        7 ≤ 11 ∧
        11 ∈ (77 / 7 : ℕ).primeFactors ∧
        3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime 11} ∧
        S.IsWeightedZeroSum (jacobiAltKernel 77 7)) ∧
    (let S : List (ZMod 231) := [1, 1, 1]
    ∃ (hp' : 11 ∈ (231 : ℕ).primeFactors),
      Odd 231 ∧ Squarefree 231 ∧
        (∀ q ∈ (231 : ℕ).primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime q}) ∧
        ¬ (Nat.card {i : Fin (S.map (ZMod.castHom
            (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')) (ZMod (231 / 11)))).length //
            IsUnit (S.map (ZMod.castHom
              (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp'))
              (ZMod (231 / 11))))[i]} ≤ 1) ∧
        3 ∈ (231 / 11 : ℕ).primeFactors ∧
        3 < 7 ∧
        7 ∈ (231 / 11 : ℕ).primeFactors ∧
        7 ≤ 7 ∧
        3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime 7} ∧
        S.IsWeightedZeroSum (jacobiAltKernel 231 11)) := by
  constructor
  · intro S
    have hp' : 7 ∈ (77 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    have hodd : Odd 77 := by decide
    have hsq : Squarefree 77 :=
      squarefree_mul_primes (p := 7) (q := 11) (by decide) (by decide) (by decide)
    have h2 : ∀ q ∈ (77 : ℕ).primeFactors,
        2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime q} := fun q _ ↦ by
      dsimp only [S]
      rw [card_coprime_ones_triple (by decide : 1 < 77) q]
      decide
    have hp11 : 11 ∈ (77 / 7 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    have h3 : 3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime 11} := by
      dsimp only [S]
      rw [card_coprime_ones_triple (by decide : 1 < 77) 11]
    have hnot1 := not_card_units_castHom_ones_triple_le_one hp'
    exact ⟨hp', hodd, hsq, h2, hnot1, by decide, hp11, h3,
      gl hodd hsq hp' h2 (Or.inr ⟨11, hp11, by decide, h3⟩)⟩
  · intro S
    have hp' : 11 ∈ (231 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    have hodd : Odd 231 := by decide
    have hsq21 : Squarefree (3 * 7) :=
      squarefree_mul_primes (p := 3) (q := 7) (by decide) (by decide) (by decide)
    have hsq : Squarefree 231 := by
      change Squarefree ((3 * 7) * 11)
      exact Nat.squarefree_mul_iff.mpr ⟨by decide, hsq21, (by decide : Nat.Prime 11).squarefree⟩
    have h2 : ∀ q ∈ (231 : ℕ).primeFactors,
        2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime q} := fun q _ ↦ by
      dsimp only [S]
      rw [card_coprime_ones_triple (by decide : 1 < 231) q]
      decide
    have hp3 : 3 ∈ (231 / 11 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    have hp7 : 7 ∈ (231 / 11 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    have h3 : 3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime 7} := by
      dsimp only [S]
      rw [card_coprime_ones_triple (by decide : 1 < 231) 7]
    have hnot1 := not_card_units_castHom_ones_triple_le_one hp'
    exact ⟨hp', hodd, hsq, h2, hnot1, hp3, by decide, hp7, by decide, h3,
      gl hodd hsq hp' h2 (Or.inr ⟨7, hp7, by decide, h3⟩)⟩

end Papers.arxiv_2111_14477

end
