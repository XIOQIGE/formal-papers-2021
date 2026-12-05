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

public import Papers.arxiv_2111_14477.ConsecJacobi
public import Papers.arxiv_2111_14477.DavenportAltEval

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Consecutive Zero-Sum Constants for `L(n; p')` (`arXiv:2111.14477v3`, Section 5)

This module formalizes Theorems `\label{lc}` and `\label{lc2}` evaluating the consecutive
`L(n; p')`-weighted zero-sum constant `C_{L(n; p')}(n)` for squarefree moduli `n` whose prime
divisors are at least `7`, under standard Lean axioms.

## Main declarations

- **General squarefree case**: `lc`.
- **Semiprime case**: `lc2`.
- **Non-vacuity witness**: `ld_lc_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.14477v3`):
- Section 5 (`main.tex:528-553`, Theorem `\label{lc}`): `lc`.
- Section 5 (`main.tex:555-583`, Theorem `\label{lc2}`): `lc2`.

## Formalization notes

- Uses the repaired Lemma `\label{gl}` from `DavenportAlt` (requiring `7 ≤ p` on the
  chosen prime divisor `p ∣ n / p'` in the second disjunct).
-/

public section

namespace Papers.arxiv_2111_14477

open scoped BigOperators ArithmeticFunction.Omega NumberTheorySymbols

/-! ### 1. Shared Arithmetic, Infix, and Lifting Helpers -/

private lemma odd_of_forall_primeFactors_seven_le {n : ℕ} (hn : n ≠ 0)
    (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p) : Odd n := by
  by_contra heven
  rw [Nat.not_odd_iff_even, even_iff_two_dvd] at heven
  have := hp7 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn⟩)
  omega

private lemma squarefree_div_coprime {n p : ℕ} (hsq : Squarefree n) (hp : p.Prime) (hpd : p ∣ n) :
    p.Coprime (n / p) :=
  hp.coprime_iff_not_dvd.mpr fun hdiv ↦
    hp.not_isUnit (hsq p (by
      calc p * p ∣ p * (n / p) := mul_dvd_mul_left p hdiv
        _ = n := Nat.mul_div_cancel' hpd))

private lemma cardFactors_squarefree_sub_one {n p : ℕ} (hsq : Squarefree n)
    (hp : p ∈ n.primeFactors) (hΩ : 2 ≤ Ω n) : 1 ≤ Ω (n / p) ∧ Ω (n / p) + 1 = Ω n := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hdiv0 : n / p ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hpd) hp_prime.pos).ne'
  have hadd : Ω (n / p) + 1 = Ω n := by
    calc Ω (n / p) + 1 = Ω (n / p) + Ω p := by
          rw [ArithmeticFunction.cardFactors_apply_prime hp_prime]
      _ = Ω ((n / p) * p) := (ArithmeticFunction.cardFactors_mul hdiv0 hp_prime.ne_zero).symm
      _ = Ω n := by rw [Nat.div_mul_cancel hpd]
  exact ⟨by omega, hadd⟩

private lemma countP_not_dvd_eq_natCard_coprime {n p : ℕ} (hp : p.Prime) (S : List (ZMod n)) :
    S.countP (fun x : ZMod n ↦ decide (¬ p ∣ x.val)) =
      Nat.card {i : Fin S.length // S[i].val.Coprime p} := by
  classical
  have heq : S.countP (fun x : ZMod n ↦ decide (¬ p ∣ x.val)) =
      S.countP (fun x : ZMod n ↦ decide (x.val.Coprime p)) := by
    congr 1; ext x
    rw [decide_eq_decide, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rw [heq, ← List.natCard_subtype_eq_countP (fun x : ZMod n ↦ x.val.Coprime p) S]

private lemma castHom_coprime_prime_iff {n m p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hm : m ∣ n) (hpm : p ∣ m) (x : ZMod n) :
    (ZMod.castHom hm (ZMod m) x).val.Coprime p ↔ x.val.Coprime p := by
  have : NeZero n := ⟨hn⟩
  have : NeZero m := ⟨fun h ↦ hn (zero_dvd_iff.mp (h ▸ hm))⟩
  have hval : (ZMod.castHom hm (ZMod m) x).val = x.val % m := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.castHom_apply, ZMod.cast_natCast hm, ZMod.val_natCast]
  rw [hval, Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.coprime_comm,
    hp.coprime_iff_not_dvd, Nat.dvd_mod_iff hpm]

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
    exact Nat.card_congr (Equiv.subtypeEquiv (finCongr (by simp [S₁])) fun i ↦ (hcop_eq i).symm)
  have h1 : S₁.IsWeightedZeroSum (ZMod.unitPowSet (p ^ 1) 1) := gri hp hp2 1 hcard1
  have hcomp : RingHom.comp e.toRingHom (ZMod.castHom hpd1 (ZMod (p ^ 1))) =
      ZMod.castHom hpd (ZMod p) := Subsingleton.elim _ _
  have hmap_eq : S₁.map e = S.map (ZMod.castHom hpd (ZMod p)) := by
    rw [List.map_map]; congr 1; exact congrArg DFunLike.coe hcomp
  have himg : e.toRingHom '' ZMod.unitPowSet (p ^ 1) 1 ⊆ ZMod.unitPowSet p 1 := by
    rintro _ ⟨x, hx, rfl⟩; rw [ZMod.unitPowSet_one_exponent] at hx ⊢; exact hx.map e.toRingHom
  rw [← hmap_eq]
  exact h1.map_ringHom e.toRingHom himg

private lemma two_units_two_coprime_zero_outside {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n)
    {S : List (ZMod n)}
    (h_two : ∀ p ∈ n.primeFactors, Nat.card {i : Fin S.length // S[i].val.Coprime p} = 2)
    (h_units : 2 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    ∃ j₁ j₂ : Fin S.length, j₁ ≠ j₂ ∧ ∀ j : Fin S.length, j ≠ j₁ → j ≠ j₂ → S[j] = 0 := by
  classical
  have : NeZero n := ⟨hn⟩
  let U : Finset (Fin S.length) := Finset.univ.filter fun i ↦ IsUnit S[i]
  have hU_ge : 2 ≤ U.card := by rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h_units
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  have hu₁ : IsUnit S[j₁] := (Finset.mem_filter.mp hj₁).2
  have hu₂ : IsUnit S[j₂] := (Finset.mem_filter.mp hj₂).2
  refine ⟨j₁, j₂, hne, fun j hj₁' hj₂' ↦ ?_⟩
  have hdvd_all : ∀ p ∈ n.primeFactors, p ∣ S[j].val := fun p hp ↦ by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hcop_iff : ∀ i : Fin S.length, IsUnit S[i] → S[i].val.Coprime p := fun i hi ↦ by
      have h1 : IsUnit (S[i].val : ZMod n) := by rwa [ZMod.natCast_zmod_val]
      exact ((ZMod.isUnit_iff_coprime S[i].val n).mp h1).coprime_dvd_right
        (Nat.dvd_of_mem_primeFactors hp)
    let Cp : Finset (Fin S.length) := Finset.univ.filter fun i ↦ S[i].val.Coprime p
    have hCp_card : Cp.card = 2 := by
      have h := h_two p hp; rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have hsub : {j₁, j₂} ⊆ Cp := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hcop_iff j₁ hu₁⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hcop_iff j₂ hu₂⟩
    have hCp_eq : {j₁, j₂} = Cp :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hCp_card])
    by_contra hndvd
    have hj_mem : j ∈ Cp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr hndvd)⟩
    rw [← hCp_eq, Finset.mem_insert, Finset.mem_singleton] at hj_mem
    rcases hj_mem with h | h <;> [exact hj₁' h; exact hj₂' h]
  have hprod : ∏ p ∈ n.primeFactors, p = n := by
    calc ∏ p ∈ n.primeFactors, p = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_congr rfl fun p hp ↦ by
            rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp), pow_one]
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  have hn_dvd : n ∣ S[j].val := Nat.dvd_trans (dvd_of_eq hprod.symm)
    (Finset.prod_primes_dvd _ (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).prime) hdvd_all)
  rw [← ZMod.natCast_zmod_val S[j], ZMod.natCast_eq_zero_iff]
  exact hn_dvd

private lemma lifts'_of_mul {n d m : ℕ} (hn : n ≠ 0) (hmul : d * m = n) (hcop : d.Coprime m)
    (hm : m ∣ n) {S : List (ZMod n)} (hdiv : ∀ x ∈ S, d ∣ x.val)
    {A : Set (ZMod n)} {A' : Set (ZMod m)}
    (hA : A' ⊆ ZMod.castHom hm (ZMod m) '' A)
    (hS' : (S.map (ZMod.castHom hm (ZMod m))).IsWeightedZeroSum A') :
    S.IsWeightedZeroSum A := by
  have hd : d ∣ n := hmul ▸ dvd_mul_right d m
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h ↦ by
    subst h; rw [zero_mul] at hmul; exact hn hmul.symm
  have hm_eq : n / d = m := Nat.div_eq_of_eq_mul_right hd_pos hmul.symm
  let e : ZMod m ≃+* ZMod (n / d) := ZMod.ringEquivCongr hm_eq.symm
  have hcomp : RingHom.comp e.toRingHom (ZMod.castHom hm (ZMod m)) =
      ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) := Subsingleton.elim _ _
  have hA_nd : e '' A' ⊆ ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) '' A := by
    rintro y ⟨x, hx, rfl⟩
    rcases hA hx with ⟨a, ha, rfl⟩
    exact ⟨a, ha, (RingHom.congr_fun hcomp a).symm⟩
  have hS_nd : (S.map (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)))).IsWeightedZeroSum
      (e '' A') := by
    have hmap := hS'.map_ringHom e.toRingHom Set.Subset.rfl
    rw [List.map_map] at hmap
    have hfn : (e.toRingHom : ZMod m → ZMod (n / d)) ∘ ZMod.castHom hm (ZMod m) =
        ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) := congrArg DFunLike.coe hcomp
    rwa [hfn] at hmap
  exact lifts' hn hd (hm_eq ▸ hcop) hdiv hA_nd hS_nd

private lemma exists_infix_length_two_avoiding {α : Type*} {S : List α} (h6 : 6 ≤ S.length)
    (j₁ j₂ : Fin S.length) :
    ∃ T : List α, T.length = 2 ∧ T <:+: S ∧
      ∀ x ∈ T, ∃ i : Fin S.length, i ≠ j₁ ∧ i ≠ j₂ ∧ S[i] = x := by
  classical
  let I : List (Fin S.length) := (List.finRange S.length).take 6
  have hI_len : I.length = 3 * 2 := by simp only [I, List.length_take, List.length_finRange]; omega
  have hI_inf : I <:+: List.finRange S.length :=
    (List.take_prefix 6 (List.finRange S.length)).isInfix
  have hI_nodup : I.Nodup := (List.nodup_finRange S.length).sublist (List.take_sublist _ _)
  have hcnt : I.countP (fun i : Fin S.length ↦ decide (i = j₁ ∨ i = j₂)) < 3 := by
    let F := I.filter (fun i : Fin S.length ↦ decide (i = j₁ ∨ i = j₂))
    have hF_sub : F.toFinset ⊆ ({j₁, j₂} : Finset (Fin S.length)) := fun i hi ↦ by
      have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
      simp only [decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      exact hmem
    have hcard : F.length ≤ 2 := by
      rw [← List.toFinset_card_of_nodup (hI_nodup.filter _)]
      exact (Finset.card_le_card hF_sub).trans Finset.card_le_two
    rw [List.countP_eq_length_filter]
    exact lt_of_le_of_lt hcard (by decide)
  obtain ⟨J, hJ_len, hJ_inf, hJ_not⟩ :=
    List.exists_infix_forall_not_of_countP_lt (fun i : Fin S.length ↦ i = j₁ ∨ i = j₂)
      (d := 3) (q := 2) (by decide) hI_len hcnt
  let T : List α := J.map (fun i ↦ S[i])
  refine ⟨T, by simp [T, hJ_len], ?_, ?_⟩
  · have hof : (List.finRange S.length).map (fun i : Fin S.length ↦ S[i]) = S := by
      rw [← List.ofFn_eq_map]; exact List.ofFn_getElem
    simpa [T, hof] using (hJ_inf.trans hI_inf).map (fun i : Fin S.length ↦ S[i])
  · intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hnot := hJ_not i hi
    push Not at hnot
    exact ⟨i, hnot.1, hnot.2, rfl⟩

private lemma isWeightedZeroSum_of_two_div_compl_of_zero_notMem {n p' m : ℕ} (hn : Odd n)
    (hp' : p'.Prime) (hp'2 : p' ≠ 2) (hp'd : p' ∣ n) (hmul : m * p' = n) (hcop : m.Coprime p')
    {T : List (ZMod n)} (hT_len : 2 ≤ T.length) (hT_div : ∀ x ∈ T, m ∣ x.val)
    (hT0 : (0 : ZMod n) ∉ T) :
    T.IsWeightedZeroSum (jacobiAltKernel n p') := by
  classical
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  have hT_cop : ∀ x ∈ T, x.val.Coprime p' := fun x hx ↦ by
    rw [Nat.coprime_comm, hp'.coprime_iff_not_dvd]
    intro hpx
    have hnx : n ∣ x.val :=
      Nat.dvd_trans (dvd_of_eq hmul.symm) (hcop.mul_dvd_of_dvd_of_dvd (hT_div x hx) hpx)
    have hx0 : x = 0 := by rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]; exact hnx
    exact hT0 (hx0 ▸ hx)
  have hT_card : 2 ≤ Nat.card {i : Fin T.length // T[i].val.Coprime p'} := by
    have heq : Nat.card {i : Fin T.length // T[i].val.Coprime p'} = T.length := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i : Fin T.length ↦
        hT_cop T[i] (List.getElem_mem i.2)), Nat.card_fin]
    omega
  have hTp'_wzs := coprime_castHom_prime_unitPowSet_one hn0 hp' hp'2 hp'd hT_card
  have hm_eq : n / p' = m := Nat.div_eq_of_eq_mul_left hp'.pos hmul.symm
  have hu2l := u2l hn hp' hp'd (by rw [hm_eq]; exact hcop.symm)
  exact lifts'_of_mul hn0 hmul hcop hp'd hT_div hu2l hTp'_wzs

private lemma isWeightedZeroSum_of_three_div_prime_of_zero_notMem {n p' p m : ℕ} (hn : Odd n)
    (hp' : p'.Prime) (hp'd : p' ∣ n) (hp : p.Prime) (hm : m.Prime) (hm7 : 7 ≤ m)
    (hmul : p * m = n) (hcop : p.Coprime m) {T : List (ZMod n)} (hT_len : 3 ≤ T.length)
    (hT_div : ∀ x ∈ T, p ∣ x.val) (hT0 : (0 : ZMod n) ∉ T) :
    T.IsWeightedZeroSum (jacobiAltKernel n p') := by
  classical
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  have hpd : p ∣ n := hmul ▸ dvd_mul_right p m
  have hmd : m ∣ n := hmul ▸ dvd_mul_left m p
  have : NeZero m := ⟨hm.ne_zero⟩
  let e₁ : ZMod m ≃+* ZMod (m ^ 1) := ZMod.ringEquivCongr (pow_one m).symm
  let Tm := T.map (ZMod.castHom hmd (ZMod m))
  let Tm₁ := Tm.map e₁
  have hTm_units : 3 ≤ Nat.card {i : Fin Tm₁.length // IsUnit Tm₁[i]} := by
    have hle : Fintype.card (Fin Tm₁.length) ≤
        Nat.card {i : Fin Tm₁.length // IsUnit Tm₁[i]} := by
      rw [Nat.card_eq_fintype_card]
      refine Fintype.card_le_of_injective
        (fun i : Fin Tm₁.length ↦ ⟨i, ?_⟩) (fun _ _ h ↦ congrArg Subtype.val h)
      have hiT : i.1 < T.length := by simpa [Tm₁, Tm] using i.2
      have hxi : T[i.1] ∈ T := List.getElem_mem hiT
      have hne0 : ZMod.castHom hmd (ZMod m) T[i.1] ≠ 0 := by
        intro hz
        conv_lhs at hz => rw [← ZMod.natCast_zmod_val T[i.1]]
        rw [ZMod.castHom_apply, ZMod.cast_natCast hmd, ZMod.natCast_eq_zero_iff] at hz
        have hnx : n ∣ T[i.1].val :=
          Nat.dvd_trans (dvd_of_eq hmul.symm) (hcop.mul_dvd_of_dvd_of_dvd (hT_div _ hxi) hz)
        have hx0 : T[i.1] = 0 := by
          rw [← ZMod.natCast_zmod_val T[i.1], ZMod.natCast_eq_zero_iff]; exact hnx
        exact hT0 (hx0 ▸ hxi)
      have : Fact m.Prime := ⟨hm⟩
      have hunit_m : IsUnit (ZMod.castHom hmd (ZMod m) T[i.1]) := isUnit_iff_ne_zero.mpr hne0
      have hget : Tm₁[i] = e₁ (ZMod.castHom hmd (ZMod m) T[i.1]) := by simp [Tm₁, Tm]
      rw [hget]
      exact hunit_m.map e₁.toRingHom
    have hcard_eq : Fintype.card (Fin Tm₁.length) = T.length := by simp [Tm₁, Tm]
    rw [hcard_eq] at hle
    exact hT_len.trans hle
  have hTm₁_wzs := cm hm hm7 hTm_units
  have hm_eq : n / p = m := Nat.div_eq_of_eq_mul_right hp.pos hmul.symm
  let e_div : ZMod (m ^ 1) ≃+* ZMod (n / p) := ZMod.ringEquivCongr (by rw [pow_one, hm_eq])
  have himg : e_div.toRingHom '' ZMod.unitPowSet (m ^ 1) 2 ⊆ ZMod.unitPowSet (n / p) 2 := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨Units.map e_div.toMonoidHom u, by simp [← map_pow]⟩
  have hT_div_wzs :
      (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hpd) (ZMod (n / p)))).IsWeightedZeroSum
        (ZMod.unitPowSet (n / p) 2) := by
    have hmap := hTm₁_wzs.map_ringHom e_div.toRingHom himg
    have hcomp : RingHom.comp e_div.toRingHom
        (RingHom.comp e₁.toRingHom (ZMod.castHom hmd (ZMod m))) =
        ZMod.castHom (Nat.div_dvd_of_dvd hpd) (ZMod (n / p)) := Subsingleton.elim _ _
    rw [List.map_map, List.map_map] at hmap
    have hfn : ((⇑e_div.toRingHom ∘ ⇑e₁) ∘ ⇑(ZMod.castHom hmd (ZMod m))) =
        ⇑(ZMod.castHom (Nat.div_dvd_of_dvd hpd) (ZMod (n / p))) :=
      funext fun x ↦ RingHom.congr_fun hcomp x
    rwa [hfn] at hmap
  rw [← jacobiKernel_prime (hm_eq.symm ▸ hm)] at hT_div_wzs
  exact lifts' hn0 hpd (hm_eq.symm ▸ hcop) hT_div
    (s2l hn hp' hp'd hp hpd (hm_eq.symm ▸ hcop)) hT_div_wzs

private lemma lc2_div_prime_case {p' q p m : ℕ} (hn : Odd (p' * q)) (hp' : p'.Prime)
    (hp'd : p' ∣ p' * q) (hp : p.Prime) (hm : m.Prime) (hm7 : 7 ≤ m)
    (hmul : p * m = p' * q) (hcop : p.Coprime m) {S : List (ZMod (p' * q))} (hS : S.length = 6)
    (h0 : (0 : ZMod (p' * q)) ∉ S)
    (hlt : Nat.card {i : Fin S.length // S[i].val.Coprime p} < 2) :
    S.HasWeightedConsecZeroSum (jacobiAltKernel (p' * q) p') := by
  classical
  have hcnt : S.countP (fun x : ZMod (p' * q) ↦ decide (¬ p ∣ x.val)) < 2 := by
    rwa [countP_not_dvd_eq_natCard_coprime hp]
  obtain ⟨T, hT_len, hT_inf, hT_not⟩ :=
    List.exists_infix_forall_not_of_countP_lt (fun x : ZMod (p' * q) ↦ ¬ p ∣ x.val) (d := 2)
      (q := 3) (by decide) (by omega) hcnt
  have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hT_div : ∀ x ∈ T, p ∣ x.val := fun x hx ↦ not_not.mp (hT_not x hx)
  have hT0 : (0 : ZMod (p' * q)) ∉ T := fun h ↦ h0 (hT_inf.subset h)
  have hTwzs := isWeightedZeroSum_of_three_div_prime_of_zero_notMem hn hp' hp'd hp hm hm7 hmul hcop
    (by omega) hT_div hT0
  exact (List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hTne hTwzs).mono hT_inf

private lemma jacobiAltKernel_castHom_snd_subset {p' q : ℕ} (hp' : p'.Prime) (hq : q.Prime) :
    ZMod.castHom (dvd_mul_left q p') (ZMod q) '' jacobiAltKernel (p' * q) p' ⊆
      ZMod.unitPowSet q 2 := by
  have : NeZero (p' * q) := ⟨mul_ne_zero hp'.ne_zero hq.ne_zero⟩
  have hp'd : p' ∣ p' * q := dvd_mul_right p' q
  have hqd : q ∣ p' * q := dvd_mul_left q p'
  rintro _ ⟨a, ha, rfl⟩
  rcases mem_jacobiAltKernel_iff.mp ha with ⟨u, rfl, hu⟩
  rw [← jacobiKernel_prime hq]
  let uq : (ZMod q)ˣ := ZMod.unitsMap hqd u
  have huq : (uq : ZMod q) = ZMod.castHom hqd (ZMod q) (u : ZMod (p' * q)) := by
    simp [uq, ZMod.unitsMap_def]
  rw [← huq, coe_mem_jacobiKernel_iff, huq, jacobiSym_castHom_eq]
  have hmul_qp := jacobiSym_mul_of_eq rfl hp'.ne_zero hq.ne_zero (u : ZMod (p' * q)).val
  have hcop_p : ((u : ZMod (p' * q)).val : ℤ).gcd p' = 1 := by
    rw [Int.gcd_natCast_natCast]; exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right hp'd
  have hsq_p : J((u : ZMod (p' * q)).val | p') ^ 2 = 1 := jacobiSym.sq_one hcop_p
  have heq2 := hmul_qp.symm.trans hu
  calc J((u : ZMod (p' * q)).val | q) = 1 * J((u : ZMod (p' * q)).val | q) := (one_mul _).symm
    _ = J((u : ZMod (p' * q)).val | p') ^ 2 * J((u : ZMod (p' * q)).val | q) := by rw [hsq_p]
    _ = J((u : ZMod (p' * q)).val | p') *
          (J((u : ZMod (p' * q)).val | p') * J((u : ZMod (p' * q)).val | q)) := by ring
    _ = J((u : ZMod (p' * q)).val | p') * J((u : ZMod (p' * q)).val | p') := by rw [heq2]
    _ = J((u : ZMod (p' * q)).val | p') ^ 2 := (sq _).symm
    _ = 1 := hsq_p

/-! ### 2. Consecutive Zero-Sum Theorems `\label{lc}` and `\label{lc2}` -/

/-- Theorem `\label{lc}` (`main.tex:528-553`): for squarefree `n` with all prime divisors `≥ 7`,
`p' ∈ n.primeFactors`, and `Ω(n) ≠ 2`, `C_{L(n; p')}(n) = 2 ^ Ω(n)`. -/
theorem lc {n p' : ℕ} (hsq : Squarefree n) (hp' : p' ∈ n.primeFactors)
    (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (hΩ : Ω n ≠ 2) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (jacobiAltKernel n p') = 2 ^ Ω n := by
  classical
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hn : Odd n := odd_of_forall_primeFactors_seven_le hn0 hp7
  have : NeZero n := ⟨hn0⟩
  have hp'_prime := Nat.prime_of_mem_primeFactors hp'
  have hp'd : p' ∣ n := Nat.dvd_of_mem_primeFactors hp'
  have hp'2 : p' ≠ 2 := fun h ↦ by have := hp7 p' hp'; omega
  have hΩ_pos : 1 ≤ Ω n := by
    have hdiv0 : n / p' ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn.pos hp'd) hp'_prime.pos).ne'
    rw [← Nat.div_mul_cancel hp'd, ArithmeticFunction.cardFactors_mul hdiv0 hp'_prime.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp'_prime]
    omega
  rcases eq_or_ne (Ω n) 1 with hΩ1 | hΩne1
  · have hprime : n.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩ1
    have hpeq : p' = n := (Nat.prime_dvd_prime_iff_eq hp'_prime hprime).mp hp'd
    subst hpeq
    rw [jacobiAltKernel_prime, cun hn]
  · have hΩ3 : 3 ≤ Ω n := by omega
    apply le_antisymm
    · rw [Module.weightedConsecZeroSum_le_iff (jacobiAltKernel_nonempty hp'd)]
      refine ⟨Nat.pow_pos (by decide), fun S hS ↦ ?_⟩
      by_cases h0 : (0 : ZMod n) ∈ S
      · exact List.hasWeightedConsecZeroSum_of_zero_mem (jacobiAltKernel_nonempty hp'd) h0
      · have hSne : S ≠ [] := List.ne_nil_of_length_pos (by rw [hS]; exact Nat.pow_pos (by decide))
        by_cases hall2 : ∀ p ∈ n.primeFactors,
            2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}
        · let n' := n / p'
          have hn'd : n' ∣ n := Nat.div_dvd_of_dvd hp'd
          have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn.pos hp'd) hp'_prime.pos
          have : NeZero n' := ⟨hn'_pos.ne'⟩
          have hn'_sq : Squarefree n' := hsq.squarefree_of_dvd hn'd
          have hmul : n' * p' = n := Nat.div_mul_cancel hp'd
          have hcop : n'.Coprime p' := (squarefree_div_coprime hsq hp'_prime hp'd).symm
          by_cases hex3 : ∃ p₀ ∈ n'.primeFactors,
              3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p₀}
          · obtain ⟨p₀, hp₀, h3⟩ := hex3
            exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hSne
              (gl hn hsq hp' hall2 (Or.inr ⟨p₀, hp₀,
                hp7 p₀ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp₀,
                  dvd_trans (Nat.dvd_of_mem_primeFactors hp₀) hn'd, hn0⟩), h3⟩))
          · push Not at hex3
            let f := ZMod.castHom hn'd (ZMod n')
            let S' := S.map f
            by_cases hu1 : Nat.card {i : Fin S'.length // IsUnit S'[i]} ≤ 1
            · exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hSne
                (gl_of_atMostOneUnit hn hsq hp' hall2 hu1)
            · push Not at hu1
              have h_two : ∀ p ∈ n'.primeFactors,
                  Nat.card {i : Fin S'.length // S'[i].val.Coprime p} = 2 := fun p hp ↦ by
                have hpm : p ∣ n' := Nat.dvd_of_mem_primeFactors hp
                have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
                  ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans hpm hn'd, hn0⟩
                have heq : Nat.card {i : Fin S'.length // S'[i].val.Coprime p} =
                    Nat.card {i : Fin S.length // S[i].val.Coprime p} :=
                  Nat.card_congr (Equiv.subtypeEquiv (finCongr (List.length_map f)) fun i ↦ by
                    have hget : S'[i] = f S[(finCongr (List.length_map f) i)] := by
                      simp [S']
                    rw [hget]
                    exact castHom_coprime_prime_iff hn0 (Nat.prime_of_mem_primeFactors hp) hn'd hpm
                      _)
                rw [heq]
                exact le_antisymm (Nat.lt_succ_iff.mp (hex3 p hp)) (hall2 p hpn)
              obtain ⟨j₁, j₂, _, hzero_rest⟩ :=
                two_units_two_coprime_zero_outside hn'_pos.ne' hn'_sq h_two hu1
              have hlenS' : S'.length = S.length := List.length_map _
              have h8 : 6 ≤ S.length := by
                have : 8 ≤ 2 ^ Ω n :=
                  Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hΩ3)
                omega
              obtain ⟨T, hT_len, hT_inf, hT_idx⟩ :=
                exists_infix_length_two_avoiding h8 (j₁.cast hlenS') (j₂.cast hlenS')
              have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
              have hT_div : ∀ x ∈ T, n' ∣ x.val := fun x hx ↦ by
                obtain ⟨i, hi1, hi2, rfl⟩ := hT_idx x hx
                have h1 : i.cast hlenS'.symm ≠ j₁ := fun heq ↦
                  hi1 (Fin.ext (by simpa using Fin.ext_iff.mp heq))
                have h2 : i.cast hlenS'.symm ≠ j₂ := fun heq ↦
                  hi2 (Fin.ext (by simpa using Fin.ext_iff.mp heq))
                have hf0 : f S[i] = 0 := by
                  simpa [S', f] using hzero_rest (i.cast hlenS'.symm) h1 h2
                conv_lhs at hf0 => rw [← ZMod.natCast_zmod_val S[i]]
                rw [ZMod.castHom_apply, ZMod.cast_natCast hn'd, ZMod.natCast_eq_zero_iff] at hf0
                exact hf0
              have hTwzs := isWeightedZeroSum_of_two_div_compl_of_zero_notMem hn hp'_prime hp'2
                hp'd hmul hcop (by omega) hT_div (fun h ↦ h0 (hT_inf.subset h))
              exact (List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hTne hTwzs).mono hT_inf
        · push Not at hall2
          obtain ⟨p, hp, hlt2⟩ := hall2
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
          have hcnt_lt : S.countP (fun x : ZMod n ↦ decide (¬ p ∣ x.val)) < 2 := by
            rwa [countP_not_dvd_eq_natCard_coprime hp_prime]
          obtain ⟨_, hadd⟩ := cardFactors_squarefree_sub_one hsq hp (by omega)
          have hlen' : S.length = 2 * 2 ^ Ω (n / p) := by rw [hS, ← hadd, pow_succ']
          obtain ⟨T, hT_len, hT_inf, hT_not⟩ :=
            List.exists_infix_forall_not_of_countP_lt (fun x : ZMod n ↦ ¬ p ∣ x.val) (d := 2)
              (q := 2 ^ Ω (n / p)) (by decide) hlen' hcnt_lt
          have hT_div : ∀ x ∈ T, p ∣ x.val := fun x hx ↦ not_not.mp (hT_not x hx)
          let m := n / p
          have hmd : m ∣ n := Nat.div_dvd_of_dvd hpd
          have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn.pos hpd) hp_prime.pos
          have : NeZero m := ⟨hm_pos.ne'⟩
          have hm_sq : Squarefree m := hsq.squarefree_of_dvd hmd
          have hm_7 : ∀ q ∈ m.primeFactors, 7 ≤ q := fun q hq ↦
            hp7 q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
              dvd_trans (Nat.dvd_of_mem_primeFactors hq) hmd, hn0⟩)
          have hm_Ω : 2 ≤ Ω m := by dsimp only [m]; omega
          let f := ZMod.castHom hmd (ZMod m)
          have hT'_consec : (T.map f).HasWeightedConsecZeroSum (jacobiKernel m) :=
            Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le (jacobiKernel_nonempty m)
              (by rw [csn_squarefree hm_sq hm_7 hm_Ω, List.length_map, hT_len])
          obtain ⟨U', hU'ne, hU'inf, hU'wzs⟩ := hT'_consec
          obtain ⟨U, hU_inf, hU_map⟩ := exists_infix_of_infix_map f hU'inf
          have hUne : U ≠ [] := fun h ↦ hU'ne (by rw [← hU_map, h, List.map_nil])
          have hU_div : ∀ x ∈ U, p ∣ x.val := fun x hx ↦ hT_div x (hU_inf.sublist.subset hx)
          have hcop_p : p.Coprime m := squarefree_div_coprime hsq hp_prime hpd
          have hUwzs : U.IsWeightedZeroSum (jacobiAltKernel n p') :=
            lifts' hn0 hpd hcop_p hU_div (s2l hn hp'_prime hp'd hp_prime hpd hcop_p)
              (hU_map.symm ▸ hU'wzs)
          exact (List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hUne hUwzs).mono
            (hU_inf.trans hT_inf)
    · calc 2 ^ Ω n = Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) :=
            (cun hn).symm
        _ ≤ Module.weightedConsecZeroSum (ZMod n) (ZMod n) (jacobiAltKernel n p') :=
            Module.weightedConsecZeroSum_antitone (ZMod n) (ZMod n) (jacobiAltKernel_nonempty hp'd)
              (jacobiAltKernel_subset_unitPowSet_one n p')

/-- Theorem `\label{lc2}` (`main.tex:555-583`): when `n = p' * q` for distinct primes `p', q ≥ 7`,
`C_{L(n; p')}(n) = 6`. -/
theorem lc2 {n p' q : ℕ} (hp' : p'.Prime) (hq : q.Prime) (hp'7 : 7 ≤ p') (hq7 : 7 ≤ q)
    (hne : p' ≠ q) (heq : n = p' * q) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (jacobiAltKernel n p') = 6 := by
  classical
  subst heq
  have hp'2 : p' ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have : NeZero p' := ⟨hp'.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hn0 : p' * q ≠ 0 := mul_ne_zero hp'.ne_zero hq.ne_zero
  have : NeZero (p' * q) := ⟨hn0⟩
  have hp'd : p' ∣ p' * q := dvd_mul_right p' q
  have hqd : q ∣ p' * q := dvd_mul_left q p'
  have hp'_odd : Odd p' := hp'.eq_two_or_odd.resolve_left hp'2 |> Nat.odd_iff.mpr
  have hq_odd : Odd q := hq.eq_two_or_odd.resolve_left hq2 |> Nat.odd_iff.mpr
  have hn : Odd (p' * q) := hp'_odd.mul hq_odd
  have hcop_p'q : p'.Coprime q := (Nat.coprime_primes hp' hq).mpr hne
  have hsq : Squarefree (p' * q) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop_p'q, hp'.squarefree, hq.squarefree⟩
  have hp'_mem : p' ∈ (p' * q).primeFactors := Nat.mem_primeFactors.mpr ⟨hp', hp'd, hn0⟩
  apply le_antisymm
  · rw [Module.weightedConsecZeroSum_le_iff (jacobiAltKernel_nonempty hp'd)]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    by_cases h0 : (0 : ZMod (p' * q)) ∈ S
    · exact List.hasWeightedConsecZeroSum_of_zero_mem (jacobiAltKernel_nonempty hp'd) h0
    · have hSne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
      by_cases hall2 : 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p'} ∧
          2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime q}
      · by_cases h3q : 3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime q}
        · have hall_pf : ∀ p ∈ (p' * q).primeFactors,
              2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p} := fun p hp ↦ by
            rw [Nat.primeFactors_mul hp'.ne_zero hq.ne_zero, hp'.primeFactors, hq.primeFactors,
              Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> [exact hall2.1; exact hall2.2]
          have hdiv_eq : (p' * q) / p' = q := Nat.mul_div_cancel_left q hp'.pos
          have hq_div : q ∈ ((p' * q) / p').primeFactors := by
            rw [hdiv_eq, hq.primeFactors]; exact Finset.mem_singleton_self q
          exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hSne
            (gl hn hsq hp'_mem hall_pf (Or.inr ⟨q, hq_div, hq7, h3q⟩))
        · push Not at h3q
          let Cq : Finset (Fin S.length) := Finset.univ.filter fun i ↦ S[i].val.Coprime q
          have hCq_card : Cq.card = 2 := by
            have h2 : Nat.card {i : Fin S.length // S[i].val.Coprime q} = 2 :=
              le_antisymm (Nat.lt_succ_iff.mp h3q) hall2.2
            rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
          obtain ⟨j₁, j₂, _, hCq_eq⟩ := Finset.card_eq_two.mp hCq_card
          obtain ⟨T, hT_len, hT_inf, hT_idx⟩ :=
            exists_infix_length_two_avoiding (by omega : 6 ≤ S.length) j₁ j₂
          have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hT_div : ∀ x ∈ T, q ∣ x.val := fun x hx ↦ by
            obtain ⟨i, hi1, hi2, rfl⟩ := hT_idx x hx
            by_contra hndvd
            have hi_mem : i ∈ Cq := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.coprime_comm.mpr (hq.coprime_iff_not_dvd.mpr hndvd)⟩
            rw [hCq_eq, Finset.mem_insert, Finset.mem_singleton] at hi_mem
            rcases hi_mem with rfl | rfl <;> contradiction
          have hTwzs := isWeightedZeroSum_of_two_div_compl_of_zero_notMem hn hp' hp'2 hp'd
            (mul_comm q p') hcop_p'q.symm (by omega) hT_div (fun h ↦ h0 (hT_inf.subset h))
          exact (List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hTne hTwzs).mono hT_inf
      · rcases not_and_or.mp hall2 with hlt | hlt
        · exact lc2_div_prime_case hn hp' hp'd hp' hq hq7 rfl hcop_p'q hS h0 (by omega)
        · exact lc2_div_prime_case hn hp' hp'd hq hp' hp'7 (mul_comm q p') hcop_p'q.symm
            hS h0 (by omega)
  · have hf₁ : ZMod.castHom hp'd (ZMod p') '' jacobiAltKernel (p' * q) p' ⊆
        ZMod.unitPowSet p' 1 := by
      rintro _ ⟨a, ha, rfl⟩
      rcases mem_jacobiAltKernel_iff.mp ha with ⟨u, rfl, _⟩
      rw [ZMod.unitPowSet_one_exponent]
      exact u.isUnit.map _
    have hclb := clb (jacobiAltKernel_nonempty hp'd) hf₁ (jacobiAltKernel_castHom_snd_subset hp' hq)
    rw [cun hp'_odd, ArithmeticFunction.cardFactors_apply_prime hp', pow_one, cq hq hq2] at hclb
    exact hclb

/-! ### 3. Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness inhabiting `ld`/`lc` at `n = 7, p' = 7` and
`n = 1001, p' = 7` (`7 * 11 * 13`), and `ld2`/`lc2` at `n = 77, p' = 7, q = 11`. -/
theorem ld_lc_nonvacuity_witness :
    (Squarefree 7 ∧ 7 ∈ (7 : ℕ).primeFactors ∧ (∀ p ∈ (7 : ℕ).primeFactors, 7 ≤ p) ∧
      Ω (7 : ℕ) ≠ 2 ∧
      Module.weightedDavenport (ZMod 7) (ZMod 7) (jacobiAltKernel 7 7) = 2 ∧
      Module.weightedConsecZeroSum (ZMod 7) (ZMod 7) (jacobiAltKernel 7 7) = 2) ∧
    (Squarefree 1001 ∧ 7 ∈ (1001 : ℕ).primeFactors ∧
      (∀ p ∈ (1001 : ℕ).primeFactors, 7 ≤ p) ∧ Ω (1001 : ℕ) ≠ 2 ∧
      Module.weightedDavenport (ZMod 1001) (ZMod 1001) (jacobiAltKernel 1001 7) = 4 ∧
      Module.weightedConsecZeroSum (ZMod 1001) (ZMod 1001) (jacobiAltKernel 1001 7) = 8) ∧
    ((7 : ℕ).Prime ∧ (11 : ℕ).Prime ∧ (7 : ℕ) ≠ 11 ∧ (77 : ℕ) = 7 * 11 ∧
      Module.weightedDavenport (ZMod 77) (ZMod 77) (jacobiAltKernel 77 7) = 4 ∧
      Module.weightedConsecZeroSum (ZMod 77) (ZMod 77) (jacobiAltKernel 77 7) = 6) := by
  have h7_prime : (7 : ℕ).Prime := by decide
  have h11_prime : (11 : ℕ).Prime := by decide
  have h13_prime : (13 : ℕ).Prime := by decide
  have h7_sq : Squarefree 7 := h7_prime.squarefree
  have h7_mem7 : 7 ∈ (7 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h7_prime, dvd_refl 7, by decide⟩
  have hp7_7 : ∀ p ∈ (7 : ℕ).primeFactors, 7 ≤ p := fun p hp ↦ by
    rw [h7_prime.primeFactors, Finset.mem_singleton] at hp; omega
  have hΩ_7 : Ω (7 : ℕ) = 1 := ArithmeticFunction.cardFactors_apply_prime h7_prime
  have h1001_eq : (1001 : ℕ) = 7 * (11 * 13) := by decide
  have h143_sq : Squarefree (11 * 13) :=
    Nat.squarefree_mul_iff.mpr ⟨by decide, h11_prime.squarefree, h13_prime.squarefree⟩
  have h1001_sq : Squarefree 1001 := by
    rw [h1001_eq]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, h7_prime.squarefree, h143_sq⟩
  have h7_mem1001 : 7 ∈ (1001 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h7_prime, by decide, by decide⟩
  have h1001_pf : (1001 : ℕ).primeFactors = {7, 11, 13} := by
    rw [h1001_eq, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), h7_prime.primeFactors,
      h11_prime.primeFactors, h13_prime.primeFactors]
    rfl
  have hp7_1001 : ∀ p ∈ (1001 : ℕ).primeFactors, 7 ≤ p := fun p hp ↦ by
    rw [h1001_pf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hΩ_1001 : Ω (1001 : ℕ) = 3 := by
    rw [h1001_eq, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime h7_prime,
      ArithmeticFunction.cardFactors_apply_prime h11_prime,
      ArithmeticFunction.cardFactors_apply_prime h13_prime]
  refine ⟨⟨h7_sq, h7_mem7, hp7_7, by omega, ?_, ?_⟩,
    ⟨h1001_sq, h7_mem1001, hp7_1001, by omega, ?_, ?_⟩,
    ⟨h7_prime, h11_prime, by decide, by decide,
      ld2 h7_prime h11_prime (by decide) (by decide) (by decide) (by decide),
      lc2 h7_prime h11_prime (by decide) (by decide) (by decide) (by decide)⟩⟩
  · simpa [hΩ_7] using ld h7_sq h7_mem7 hp7_7 (by omega)
  · simpa [hΩ_7] using lc h7_sq h7_mem7 hp7_7 (by omega)
  · simpa [hΩ_1001] using ld h1001_sq h7_mem1001 hp7_1001 (by omega)
  · simpa [hΩ_1001] using lc h1001_sq h7_mem1001 hp7_1001 (by omega)

end Papers.arxiv_2111_14477

end
