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

public import Papers.arxiv_2111_14477.UnitConsec
public import Papers.arxiv_2111_14477.DavenportJacobi

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Consecutive Zero-Sum Constants for `S(n)` over Squarefree Moduli (`arXiv:2111.14477v3`, Section 3)

This module formalizes Theorem `\label{csn}` evaluating the consecutive `S(n)`-weighted zero-sum
constant `C_{S(n)}(n)` for odd squarefree moduli `n`, under standard Lean axioms.

## Main declarations

- **Prime and composite squarefree cases**: `csn_prime`, `csn_squarefree`.
- **Combined theorem**: `csn`.
- **Non-vacuity witness**: `dsn_csn_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.14477v3`):
- Section 3 (`main.tex:316-343`, Theorem `\label{csn}`): `csn_prime`, `csn_squarefree`, `csn`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2111_14477

open scoped BigOperators ArithmeticFunction.Omega NumberTheorySymbols

private lemma odd_of_forall_primeFactors_seven_le {n : ℕ} (hn : n ≠ 0)
    (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p) : Odd n := by
  by_contra heven
  rw [Nat.not_odd_iff_even, even_iff_two_dvd] at heven
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn⟩
  have := hp7 2 h2
  omega

private lemma cardFactors_squarefree_sub_one {n p : ℕ} (hsq : Squarefree n)
    (hp : p ∈ n.primeFactors) (hΩ : 2 ≤ Ω n) : 1 ≤ Ω (n / p) ∧ Ω (n / p) + 1 = Ω n := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hdiv0 : n / p ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpd) hp_prime.pos).ne'
  have hmul : (n / p) * p = n := Nat.div_mul_cancel hpd
  have hadd : Ω (n / p) + 1 = Ω n := by
    calc
      Ω (n / p) + 1 = Ω (n / p) + Ω p := by rw [ArithmeticFunction.cardFactors_apply_prime hp_prime]
      _ = Ω ((n / p) * p) := (ArithmeticFunction.cardFactors_mul hdiv0 hp_prime.ne_zero).symm
      _ = Ω n := by rw [hmul]
  exact ⟨by omega, hadd⟩

private lemma eq_zero_of_forall_primeFactors_dvd {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n)
    {x : ZMod n} (hdvd : ∀ p ∈ n.primeFactors, p ∣ x.val) : x = 0 := by
  have : NeZero n := ⟨hn⟩
  have hprod : ∏ p ∈ n.primeFactors, p = n := by
    calc
      ∏ p ∈ n.primeFactors, p = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_congr rfl fun p hp ↦ by
          rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp), pow_one]
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  have hpdvd : (∏ p ∈ n.primeFactors, p) ∣ x.val :=
    Finset.prod_primes_dvd _ (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).prime) hdvd
  rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_trans (dvd_of_eq hprod.symm) hpdvd

private lemma zero_mem_of_squarefree_two_units_two_coprime {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n)
    {S : List (ZMod n)} (hlen : 3 ≤ S.length)
    (h_two : ∀ p ∈ n.primeFactors, Nat.card {i : Fin S.length // S[i].val.Coprime p} = 2)
    (h_units : 2 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    (0 : ZMod n) ∈ S := by
  classical
  have : NeZero n := ⟨hn⟩
  let U : Finset (Fin S.length) := Finset.univ.filter fun i ↦ IsUnit S[i]
  have hU_ge : 2 ≤ U.card := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h_units
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  have hu₁ : IsUnit S[j₁] := (Finset.mem_filter.mp hj₁).2
  have hu₂ : IsUnit S[j₂] := (Finset.mem_filter.mp hj₂).2
  have hother : ∃ j₃ : Fin S.length, j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by
    have hcard : ({j₁, j₂} : Finset (Fin S.length)).card <
        (Finset.univ : Finset (Fin S.length)).card := by
      rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_of_lt_of_le (by omega) hlen
    obtain ⟨j₃, _, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
    exact ⟨j₃, hjnot.1, hjnot.2⟩
  obtain ⟨j₃, hj₃₁, hj₃₂⟩ := hother
  have hdvd_all : ∀ p ∈ n.primeFactors, p ∣ S[j₃].val := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hcop_iff : ∀ i : Fin S.length, IsUnit S[i] → S[i].val.Coprime p := fun i hi ↦ by
      have hcn : S[i].val.Coprime n := by
        have h1 : IsUnit (S[i].val : ZMod n) := by rwa [ZMod.natCast_zmod_val]
        exact (ZMod.isUnit_iff_coprime S[i].val n).mp h1
      exact hcn.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)
    let Cp : Finset (Fin S.length) := Finset.univ.filter fun i ↦ S[i].val.Coprime p
    have hCp_card : Cp.card = 2 := by
      have h := h_two p hp
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have hsub : {j₁, j₂} ⊆ Cp := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hcop_iff j₁ hu₁⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hcop_iff j₂ hu₂⟩
    have hCp_eq : {j₁, j₂} = Cp :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hCp_card])
    by_contra hndvd
    have hj₃_mem : j₃ ∈ Cp :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr hndvd))⟩
    rw [← hCp_eq] at hj₃_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj₃_mem
    rcases hj₃_mem with h | h <;> [exact hj₃₁ h; exact hj₃₂ h]
  have hzero : S[j₃] = 0 := eq_zero_of_forall_primeFactors_dvd hn hsq hdvd_all
  exact hzero ▸ List.getElem_mem _

private lemma two_mul_lt_two_pow : ∀ k : ℕ, 3 ≤ k → 2 * k < 2 ^ k
  | 0, hk | 1, hk | 2, hk => by omega
  | 3, _ => by decide
  | k + 4, _ => by
    have ih := two_mul_lt_two_pow (k + 3) (by omega)
    rw [pow_succ']
    omega

/-- Theorem `\label{csn}` (prime case): for an odd prime `n`, `C_{S(n)}(n) = 3`. -/
theorem csn_prime {n : ℕ} (hn : Odd n) (hp : n.Prime) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (jacobiKernel n) = 3 := by
  have hn2 : n ≠ 2 := fun h ↦ by subst h; exact absurd hn (by decide)
  rw [jacobiKernel_prime hp, cq hp hn2]

/-- Theorem `\label{csn}` (composite squarefree case): for squarefree `n` with `Ω(n) ≥ 2` and
every prime divisor at least `7`, `C_{S(n)}(n) = 2 ^ Ω(n)`. -/
theorem csn_squarefree {n : ℕ} (hsq : Squarefree n) (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p)
    (hΩ : 2 ≤ Ω n) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (jacobiKernel n) = 2 ^ Ω n := by
  classical
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hn : Odd n := odd_of_forall_primeFactors_seven_le hn0 hp7
  have : NeZero n := ⟨hn0⟩
  apply le_antisymm
  · rw [Module.weightedConsecZeroSum_le_iff (jacobiKernel_nonempty n)]
    refine ⟨Nat.pow_pos (by decide), fun S hS ↦ ?_⟩
    by_cases h0 : (0 : ZMod n) ∈ S
    · exact List.hasWeightedConsecZeroSum_of_zero_mem (jacobiKernel_nonempty n) h0
    · have hSne : S ≠ [] := List.ne_nil_of_length_pos (by rw [hS]; exact Nat.pow_pos (by decide))
      by_cases hall2 : ∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}
      · by_cases hex3 : ∃ p₀ ∈ n.primeFactors,
            3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p₀}
        · obtain ⟨p₀, hp₀, h3⟩ := hex3
          exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hSne
            (gs' hsq hp7 hp₀ hall2 h3)
        · push Not at hex3
          have h_two : ∀ p ∈ n.primeFactors,
              Nat.card {i : Fin S.length // S[i].val.Coprime p} = 2 := fun p hp ↦
            le_antisymm (Nat.lt_succ_iff.mp (hex3 p hp)) (hall2 p hp)
          rcases Nat.eq_or_lt_of_le hΩ with hΩ2 | hΩ3
          · have hlen4 : S.length = 4 := by rw [hS, ← hΩ2]; decide
            by_cases hu1 : Nat.card {i : Fin S.length // IsUnit S[i]} ≤ 1
            · exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hSne (gs hn hsq hall2 hu1)
            · push Not at hu1
              exact absurd
                (zero_mem_of_squarefree_two_units_two_coprime hn0 hsq (by omega) h_two hu1) h0
          · have h_ex_cop : ∀ i : Fin S.length, ∃ p ∈ n.primeFactors, S[i].val.Coprime p := by
              intro i
              by_contra hno
              push Not at hno
              have hdvd : ∀ p ∈ n.primeFactors, p ∣ S[i].val := fun p hp ↦ by
                have hp_prime := Nat.prime_of_mem_primeFactors hp
                by_contra hndvd
                exact hno p hp (Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr hndvd))
              have hzero : S[i] = 0 := eq_zero_of_forall_primeFactors_dvd hn0 hsq hdvd
              exact h0 (hzero ▸ List.getElem_mem i.2)
            have hsub : (Finset.univ : Finset (Fin S.length)) ⊆
                n.primeFactors.biUnion (fun p ↦
                  Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p) := by
              intro i _
              obtain ⟨p, hp, hcop⟩ := h_ex_cop i
              exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcop⟩⟩
            have hle_card : S.length ≤
                ∑ p ∈ n.primeFactors,
                  (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card := by
              calc
                S.length = (Finset.univ : Finset (Fin S.length)).card := by simp
                _ ≤ (n.primeFactors.biUnion (fun p ↦
                      Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p)).card :=
                    Finset.card_le_card hsub
                _ ≤ ∑ p ∈ n.primeFactors,
                      (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card :=
                    Finset.card_biUnion_le
            have hsum_eq :
                (∑ p ∈ n.primeFactors,
                  (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card) =
                  2 * Ω n := by
              have hterm : ∀ p ∈ n.primeFactors,
                  (Finset.univ.filter fun i : Fin S.length ↦ S[i].val.Coprime p).card = 2 := by
                intro p hp
                have h := h_two p hp
                rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
              congr 1
              exact ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors.symm.trans
                ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn0).mpr hsq)
            have hlt_pow := two_mul_lt_two_pow (Ω n) hΩ3
            omega
      · push Not at hall2
        obtain ⟨p, hp, hlt2⟩ := hall2
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hcnt_lt : S.countP (fun x : ZMod n ↦ decide (¬ p ∣ x.val)) < 2 := by
          have heq : S.countP (fun x : ZMod n ↦ decide (¬ p ∣ x.val)) =
              S.countP (fun x : ZMod n ↦ decide (x.val.Coprime p)) := by
            congr 1
            ext x
            rw [decide_eq_decide, Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
          rw [heq, ← List.natCard_subtype_eq_countP (fun x : ZMod n ↦ x.val.Coprime p) S]
          exact hlt2
        obtain ⟨_, hadd⟩ := cardFactors_squarefree_sub_one hsq hp hΩ
        have hlen' : S.length = 2 * 2 ^ Ω (n / p) := by
          rw [hS, ← hadd, pow_succ']
        obtain ⟨T, hT_len, hT_inf, hT_not⟩ :=
          List.exists_infix_forall_not_of_countP_lt (fun x : ZMod n ↦ ¬ p ∣ x.val) (d := 2)
            (q := 2 ^ Ω (n / p)) (by decide) hlen' hcnt_lt
        have hT_div : ∀ x ∈ T, p ∣ x.val := fun x hx ↦ not_not.mp (hT_not x hx)
        let n' := n / p
        have hdiv_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn.pos hpd) hp_prime.pos
        have : NeZero n' := ⟨hdiv_pos.ne'⟩
        have hn' : Odd n' := hn.of_dvd_nat (Nat.div_dvd_of_dvd hpd)
        let f := ZMod.castHom (Nat.div_dvd_of_dvd hpd) (ZMod n')
        let T' := T.map f
        have hT'_consec : T'.HasWeightedConsecZeroSum (ZMod.unitPowSet n' 1) :=
          Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le
            (ZMod.unitPowSet_nonempty n' 1) (by rw [cun hn', List.length_map, hT_len])
        obtain ⟨U', hU'ne, hU'inf, hU'wzs⟩ := hT'_consec
        obtain ⟨U, hU_inf, hU_map⟩ := exists_infix_of_infix_map f hU'inf
        have hUne : U ≠ [] := fun h ↦ hU'ne (by rw [← hU_map, h, List.map_nil])
        have hU_div : ∀ x ∈ U, p ∣ x.val := fun x hx ↦ hT_div x (hU_inf.sublist.subset hx)
        have hcop_p : p.Coprime n' := hp_prime.coprime_iff_not_dvd.mpr fun hdiv ↦
          hp_prime.not_isUnit (hsq p (by
            calc
              p * p ∣ p * n' := mul_dvd_mul_left p hdiv
              _ = n := Nat.mul_div_cancel' hpd))
        have hu2s := u2s hn hpd hp_prime.not_isSquare hcop_p
        have hUwzs : U.IsWeightedZeroSum (jacobiKernel n) :=
          lifts' hn0 hpd hcop_p hU_div hu2s (hU_map.symm ▸ hU'wzs)
        exact (List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hUne hUwzs).mono
          (hU_inf.trans hT_inf)
  · calc
      2 ^ Ω n = Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) :=
          (cun hn).symm
      _ ≤ Module.weightedConsecZeroSum (ZMod n) (ZMod n) (jacobiKernel n) :=
          Module.weightedConsecZeroSum_antitone (ZMod n) (ZMod n) (jacobiKernel_nonempty n)
            (jacobiKernel_subset_unitPowSet_one n)

/-- Theorem `\label{csn}`: for odd squarefree `n`, `C_{S(n)}(n) = 3` when `n` is prime, and
`C_{S(n)}(n) = 2 ^ Ω(n)` when `n` is not prime and every prime divisor of `n` is `≥ 7`. -/
theorem csn {n : ℕ} (hn : Odd n) (hsq : Squarefree n) :
    (n.Prime → Module.weightedConsecZeroSum (ZMod n) (ZMod n) (jacobiKernel n) = 3) ∧
      (¬ n.Prime → (∀ p ∈ n.primeFactors, 7 ≤ p) →
        Module.weightedConsecZeroSum (ZMod n) (ZMod n) (jacobiKernel n) = 2 ^ Ω n) := by
  refine ⟨fun hp ↦ csn_prime hn hp, fun hnp hp7 ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [jacobiKernel_of_isSquare hn ⟨1, rfl⟩, cun hn]
  · have hΩ_ne0 : Ω n ≠ 0 := fun h ↦ by
      rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h with rfl | rfl
      · exact hn.pos.ne' rfl
      · exact hn1 rfl
    have hΩ_ne1 : Ω n ≠ 1 := fun h ↦
      hnp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
    exact csn_squarefree hsq hp7 (by omega)

/-- Unconditional non-degenerate witness showing both branches of `dsn` and `csn` are inhabited
(`n = 7` for prime, `n = 77` for non-prime squarefree with all prime divisors `≥ 7`). -/
theorem dsn_csn_nonvacuity_witness :
    Odd 7 ∧ Squarefree 7 ∧ (7 : ℕ).Prime ∧
      Module.weightedDavenport (ZMod 7) (ZMod 7) (jacobiKernel 7) = 3 ∧
      Module.weightedConsecZeroSum (ZMod 7) (ZMod 7) (jacobiKernel 7) = 3 ∧
    Odd 77 ∧ Squarefree 77 ∧ ¬ (77 : ℕ).Prime ∧
      (∀ p ∈ (77 : ℕ).primeFactors, 7 ≤ p) ∧
      Module.weightedDavenport (ZMod 77) (ZMod 77) (jacobiKernel 77) = 3 ∧
      Module.weightedConsecZeroSum (ZMod 77) (ZMod 77) (jacobiKernel 77) = 4 := by
  have h7_prime : (7 : ℕ).Prime := by decide
  have h11_prime : (11 : ℕ).Prime := by decide
  have h7_odd : Odd 7 := by decide
  have h7_sq : Squarefree 7 := h7_prime.prime.squarefree
  have h77_odd : Odd 77 := by decide
  have h77_not_prime : ¬ (77 : ℕ).Prime := by decide
  have h77_eq : (77 : ℕ) = 7 * 11 := by decide
  have h77_sq : Squarefree 77 := by
    rw [h77_eq, Nat.squarefree_mul (by decide : Nat.Coprime 7 11)]
    exact ⟨h7_prime.prime.squarefree, h11_prime.prime.squarefree⟩
  have h77_pf : (77 : ℕ).primeFactors = {7, 11} := by
    rw [h77_eq, Nat.primeFactors_mul (by decide) (by decide),
      h7_prime.primeFactors, h11_prime.primeFactors]
    rfl
  have hp7_77 : ∀ p ∈ (77 : ℕ).primeFactors, 7 ≤ p := by
    intro p hp
    rw [h77_pf, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hΩ_77 : Ω (77 : ℕ) = 2 := by
    rw [h77_eq, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime h7_prime,
      ArithmeticFunction.cardFactors_apply_prime h11_prime]
  refine ⟨h7_odd, h7_sq, h7_prime, (dsn h7_odd h7_sq).1 h7_prime,
    csn_prime h7_odd h7_prime, h77_odd, h77_sq, h77_not_prime, hp7_77, ?_, ?_⟩
  · simpa [hΩ_77] using (dsn h77_odd h77_sq).2 h77_not_prime hp7_77
  · simpa [hΩ_77] using (csn h77_odd h77_sq).2 h77_not_prime hp7_77

end Papers.arxiv_2111_14477

end
