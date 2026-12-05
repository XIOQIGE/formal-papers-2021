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

public import Papers.arxiv_2111_14477.DavenportAlt

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Davenport Constant Evaluations for `L(n; p')` (`arXiv:2111.14477v3`, Section 5)

This module formalizes Theorems `\label{ld}` and `\label{ld2}` evaluating the
`L(n; p')`-weighted Davenport constant `D_{L(n; p')}(n)` for squarefree moduli `n` whose
prime divisors are at least `7`, under standard Lean axioms.

## Main declarations

- **General squarefree case**: `ld`.
- **Semiprime case**: `ld2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.14477v3`):
- Section 5 (`main.tex:465-498`, Theorem `\label{ld}`): `ld`.
- Section 5 (`main.tex:500-526`, Theorem `\label{ld2}`): `ld2`.

## Formalization notes

- Uses the repaired Lemma `\label{gl}` from `DavenportAlt` (requiring `7 ≤ p` on the
  chosen prime divisor `p ∣ n / p'` in the second disjunct).
-/

public section

namespace Papers.arxiv_2111_14477

open scoped BigOperators ArithmeticFunction.Omega NumberTheorySymbols

/-! ### 1. Shared Arithmetic & Sequence Helpers -/

private lemma odd_of_forall_primeFactors_seven_le {n : ℕ} (hn : n ≠ 0)
    (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p) : Odd n := by
  by_contra heven
  rw [Nat.not_odd_iff_even, even_iff_two_dvd] at heven
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn⟩
  have := hp7 2 h2
  omega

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

private lemma exists_sublist_of_sublist_map {α β : Type*} (f : α → β) :
    ∀ {S : List α} {T' : List β}, List.Sublist T' (S.map f) → ∃ T, List.Sublist T S ∧ T.map f = T'
  | [], _, h => by obtain rfl := List.sublist_nil.mp h; exact ⟨[], List.Sublist.refl [], rfl⟩
  | _ :: _, [], _ => ⟨[], List.nil_sublist _, rfl⟩
  | a :: S, _ :: _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons _ h_drop =>
      rcases exists_sublist_of_sublist_map f h_drop with ⟨T, hTS, hmap⟩
      exact ⟨T, List.Sublist.cons a hTS, hmap⟩
    | cons_cons _ h_keep =>
      rcases exists_sublist_of_sublist_map f h_keep with ⟨T, hTS, hmap⟩
      exact ⟨a :: T, List.Sublist.cons_cons a hTS, by simp [hmap]⟩

private lemma squarefree_div_coprime {n p : ℕ} (hsq : Squarefree n) (hp : p.Prime) (hpd : p ∣ n) :
    p.Coprime (n / p) :=
  hp.coprime_iff_not_dvd.mpr fun hdiv ↦
    hp.not_isUnit (hsq p (by
      calc
        p * p ∣ p * (n / p) := mul_dvd_mul_left p hdiv
        _ = n := Nat.mul_div_cancel' hpd))

private lemma cardFactors_squarefree_sub_one {n p : ℕ} (hsq : Squarefree n)
    (hp : p ∈ n.primeFactors) (hΩ : 2 ≤ Ω n) : 2 ≤ Ω (n / p) + 1 ∧ Ω (n / p) + 1 = Ω n := by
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
  exact ⟨hadd ▸ hΩ, hadd⟩

private lemma two_units_two_coprime_zero_outside {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n)
    {S : List (ZMod n)}
    (h_two : ∀ p ∈ n.primeFactors, Nat.card {i : Fin S.length // S[i].val.Coprime p} = 2)
    (h_units : 2 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    ∃ j₁ j₂ : Fin S.length, j₁ ≠ j₂ ∧ ∀ j : Fin S.length, j ≠ j₁ → j ≠ j₂ → S[j] = 0 := by
  classical
  have : NeZero n := ⟨hn⟩
  let U : Finset (Fin S.length) := Finset.univ.filter fun i ↦ IsUnit S[i]
  have hU_ge : 2 ≤ U.card := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h_units
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  have hu₁ : IsUnit S[j₁] := (Finset.mem_filter.mp hj₁).2
  have hu₂ : IsUnit S[j₂] := (Finset.mem_filter.mp hj₂).2
  refine ⟨j₁, j₂, hne, fun j hj₁' hj₂' ↦ ?_⟩
  have hdvd_all : ∀ p ∈ n.primeFactors, p ∣ S[j].val := by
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
    have hj_mem : j ∈ Cp :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr hndvd)⟩
    rw [← hCp_eq] at hj_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
    rcases hj_mem with h | h <;> [exact hj₁' h; exact hj₂' h]
  have hn_dvd : n ∣ S[j].val := by
    have hprod : ∏ p ∈ n.primeFactors, p = n := by
      calc
        ∏ p ∈ n.primeFactors, p = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_congr rfl fun p hp ↦ by
            rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp), pow_one]
        _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
    have hpdvd : (∏ p ∈ n.primeFactors, p) ∣ S[j].val :=
      Finset.prod_primes_dvd _ (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).prime) hdvd_all
    exact Nat.dvd_trans (dvd_of_eq hprod.symm) hpdvd
  rw [← ZMod.natCast_zmod_val S[j], ZMod.natCast_eq_zero_iff]
  exact hn_dvd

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
    refine ⟨a, ha, ?_⟩
    exact (RingHom.congr_fun hcomp a).symm
  have hS_nd : (S.map (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)))).IsWeightedZeroSum
      (e '' A') := by
    have hmap := hS'.map_ringHom e.toRingHom Set.Subset.rfl
    rw [List.map_map] at hmap
    have hfn : (e.toRingHom : ZMod m → ZMod (n / d)) ∘ ZMod.castHom hm (ZMod m) =
        ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) :=
      congrArg DFunLike.coe hcomp
    rwa [hfn] at hmap
  exact lifts' hn hd (hm_eq ▸ hcop) hdiv hA_nd hS_nd

private lemma squarefree_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Squarefree (p * q) :=
  Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr hne, hp.squarefree, hq.squarefree⟩

private lemma length_filter_dvd_add_natCard_coprime {n p : ℕ} (hp : p.Prime)
    (S : List (ZMod n)) :
    (S.filter fun x ↦ decide (p ∣ x.val)).length +
      Nat.card {i : Fin S.length // S[i].val.Coprime p} = S.length := by
  classical
  have hcp : S.length = S.countP (fun x : ZMod n ↦ decide (p ∣ x.val)) +
      S.countP (fun x : ZMod n ↦ decide (¬ decide (p ∣ x.val) = true)) :=
    List.length_eq_countP_add_countP (fun x : ZMod n ↦ decide (p ∣ x.val))
  have heq_filter : (S.filter fun x ↦ decide (p ∣ x.val)).length =
      S.countP (fun x : ZMod n ↦ decide (p ∣ x.val)) :=
    List.countP_eq_length_filter.symm
  have h2 : S.countP (fun x : ZMod n ↦ decide (x.val.Coprime p)) =
      S.countP (fun x : ZMod n ↦ decide (¬ decide (p ∣ x.val) = true)) := by
    congr 1; ext x
    by_cases hdiv : p ∣ x.val <;>
      simp [hdiv, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have hcard : Nat.card {i : Fin S.length // S[i].val.Coprime p} =
      S.countP (fun x : ZMod n ↦ decide (x.val.Coprime p)) :=
    List.natCard_subtype_eq_countP (fun x : ZMod n ↦ x.val.Coprime p) S
  omega

/-! ### 2. Davenport Constant Evaluation `\label{ld}` -/

private lemma ld_all_two_coprime_case {n p' : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hp' : p' ∈ n.primeFactors) (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (hΩ3 : 3 ≤ Ω n)
    {S : List (ZMod n)} (hS : S.length = Ω n + 1) (h0 : (0 : ZMod n) ∉ S)
    (hall2 : ∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}) :
    S.HasWeightedZeroSumSubseq (jacobiAltKernel n p') := by
  classical
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  have hp'_prime := Nat.prime_of_mem_primeFactors hp'
  have hp'd : p' ∣ n := Nat.dvd_of_mem_primeFactors hp'
  have hp'2 : p' ≠ 2 := fun h ↦ by have := hp7 p' hp'; omega
  have hne : S ≠ [] := List.ne_nil_of_length_eq_add_one hS
  let n' := n / p'
  have hn'd : n' ∣ n := Nat.div_dvd_of_dvd hp'd
  have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn.pos hp'd) hp'_prime.pos
  have : NeZero n' := ⟨hn'_pos.ne'⟩
  have hn'_sq : Squarefree n' := hsq.squarefree_of_dvd hn'd
  have hmul : n' * p' = n := Nat.div_mul_cancel hp'd
  have hcop : n'.Coprime p' := (squarefree_div_coprime hsq hp'_prime hp'd).symm
  let f := ZMod.castHom hn'd (ZMod n')
  let S' := S.map f
  by_cases hex3 : ∃ p ∈ n'.primeFactors,
      3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}
  · obtain ⟨p₀, hp₀, h3⟩ := hex3
    exact ⟨S, hne, List.Sublist.refl S,
      gl hn hsq hp' hall2 (Or.inr ⟨p₀, hp₀, hp7 p₀ (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp₀,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp₀) hn'd, hn0⟩), h3⟩)⟩
  · push Not at hex3
    by_cases hu1 : Nat.card {i : Fin S'.length // IsUnit S'[i]} ≤ 1
    · exact ⟨S, hne, List.Sublist.refl S, gl_of_atMostOneUnit hn hsq hp' hall2 hu1⟩
    · push Not at hu1
      have h_two : ∀ p ∈ n'.primeFactors,
          Nat.card {i : Fin S'.length // S'[i].val.Coprime p} = 2 := fun p hp ↦ by
        have hpm : p ∣ n' := Nat.dvd_of_mem_primeFactors hp
        have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans hpm hn'd, hn0⟩
        have heq : Nat.card {i : Fin S'.length // S'[i].val.Coprime p} =
            Nat.card {i : Fin S.length // S[i].val.Coprime p} :=
          Nat.card_congr (Equiv.subtypeEquiv
            { toFun := fun i ↦ ⟨i.1, by
                have h := i.2; simp only [S', List.length_map] at h; exact h⟩
              invFun := fun i ↦ ⟨i.1, by simp only [S', List.length_map]; exact i.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl } fun i ↦ by
            have hiS : i.1 < S.length := by
              have h := i.2; simp only [S', List.length_map] at h; exact h
            have hget : S'[i] = f (S[i.1]'hiS) := by simp [S']
            rw [hget]
            exact castHom_coprime_prime_iff hn0 (Nat.prime_of_mem_primeFactors hp) hn'd hpm
              (S[i.1]'hiS))
        rw [heq]
        exact le_antisymm (Nat.lt_succ_iff.mp (hex3 p hp)) (hall2 p hpn)
      obtain ⟨j₁, j₂, hne_j, hzero_rest⟩ :=
        two_units_two_coprime_zero_outside hn'_pos.ne' hn'_sq h_two hu1
      let hlenS' : S'.length = S.length := List.length_map _
      let j₁' : Fin S.length := j₁.cast hlenS'
      let j₂' : Fin S.length := j₂.cast hlenS'
      have hne_j' : j₁' ≠ j₂' := fun heq ↦
        hne_j (Fin.ext (by simpa [j₁', j₂'] using Fin.ext_iff.mp heq))
      let idxs := (List.finRange S.length).filter fun i ↦ i ≠ j₁' ∧ i ≠ j₂'
      let T := idxs.map fun i ↦ S[i]
      have hT_sub : List.Sublist T S := by
        have hfilt : List.Sublist idxs (List.finRange S.length) := List.filter_sublist
        have hof : (List.finRange S.length).map (fun i : Fin S.length ↦ S[i]) = S := by
          rw [← List.ofFn_eq_map]; exact List.ofFn_getElem
        simpa [T, hof] using hfilt.map fun i : Fin S.length ↦ S[i]
      have hT_len : 2 ≤ T.length := by
        have hcard_idxs : idxs.length = (Finset.univ \ {j₁', j₂'} :
            Finset (Fin S.length)).card := by
          have hnodup : idxs.Nodup := (List.nodup_finRange S.length).filter _
          rw [← List.toFinset_card_of_nodup hnodup]
          congr 1; ext i; simp [idxs]
        have hpair : ({j₁', j₂'} : Finset (Fin S.length)).card = 2 :=
          Finset.card_pair hne_j'
        have hsub : ({j₁', j₂'} : Finset (Fin S.length)) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [List.length_map, hcard_idxs, Finset.card_sdiff_of_subset hsub, Finset.card_univ,
          Fintype.card_fin, hpair, hS]
        omega
      have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hT_div : ∀ x ∈ T, n' ∣ x.val := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        have hi' := List.mem_filter.mp hi
        simp only [decide_eq_true_eq] at hi'
        have h1 : i.cast hlenS'.symm ≠ j₁ := fun heq ↦
          hi'.2.1 (Fin.ext (by simpa [j₁'] using Fin.ext_iff.mp heq))
        have h2 : i.cast hlenS'.symm ≠ j₂ := fun heq ↦
          hi'.2.2 (Fin.ext (by simpa [j₂'] using Fin.ext_iff.mp heq))
        have hz := hzero_rest (i.cast hlenS'.symm) h1 h2
        have hf0 : f S[i] = 0 := by simpa [S', f] using hz
        conv_lhs at hf0 => rw [← ZMod.natCast_zmod_val S[i]]
        rw [ZMod.castHom_apply, ZMod.cast_natCast hn'd, ZMod.natCast_eq_zero_iff] at hf0
        exact hf0
      have hT_cop : ∀ x ∈ T, x.val.Coprime p' := fun x hx ↦ by
        rw [Nat.coprime_comm, hp'_prime.coprime_iff_not_dvd]
        intro hpx
        have hnx : n ∣ x.val :=
          Nat.dvd_trans (dvd_of_eq hmul.symm)
            (hcop.mul_dvd_of_dvd_of_dvd (hT_div x hx) hpx)
        have hx0 : x = 0 := by
          rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]; exact hnx
        exact h0 (hx0 ▸ hT_sub.subset hx)
      have hT_card : 2 ≤ Nat.card {i : Fin T.length // T[i].val.Coprime p'} := by
        have heq : Nat.card {i : Fin T.length // T[i].val.Coprime p'} = T.length := by
          rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i : Fin T.length ↦
            hT_cop T[i] (List.getElem_mem i.2)), Nat.card_fin]
        omega
      have hTp'_wzs := coprime_castHom_prime_unitPowSet_one hn0 hp'_prime hp'2 hp'd hT_card
      have hu2l := u2l hn hp'_prime hp'd hcop.symm
      have hTwzs : T.IsWeightedZeroSum (jacobiAltKernel n p') :=
        lifts'_of_mul hn0 hmul hcop hp'd hT_div hu2l hTp'_wzs
      exact ⟨T, hTne, hT_sub, hTwzs⟩

private lemma ld_lt_two_coprime_case {n p' : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hp' : p' ∈ n.primeFactors) (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (hΩ3 : 3 ≤ Ω n)
    {S : List (ZMod n)} (hS : S.length = Ω n + 1)
    (hall2_not : ¬ ∀ p ∈ n.primeFactors,
      2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}) :
    S.HasWeightedZeroSumSubseq (jacobiAltKernel n p') := by
  classical
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hp'_prime := Nat.prime_of_mem_primeFactors hp'
  have hp'd : p' ∣ n := Nat.dvd_of_mem_primeFactors hp'
  push Not at hall2_not
  obtain ⟨p, hp, hlt2⟩ := hall2_not
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  let T := S.filter fun x ↦ decide (p ∣ x.val)
  have hT_sub : List.Sublist T S := List.filter_sublist
  have hT_div : ∀ x ∈ T, p ∣ x.val := fun x hx ↦
    decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  have hΩ_sub := cardFactors_squarefree_sub_one hsq hp (by omega)
  have hlen_sum := length_filter_dvd_add_natCard_coprime hp_prime S
  have hT_len : Ω (n / p) + 1 ≤ T.length := by
    change T.length + Nat.card {i : Fin S.length // S[i].val.Coprime p} = S.length at hlen_sum
    omega
  let m := n / p
  have hm_dvd : m ∣ n := Nat.div_dvd_of_dvd hpd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn.pos hpd) hp_prime.pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hm_sq : Squarefree m := hsq.squarefree_of_dvd hm_dvd
  have hm_7 : ∀ q ∈ m.primeFactors, 7 ≤ q := fun q hq ↦
    hp7 q (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_trans (Nat.dvd_of_mem_primeFactors hq) hm_dvd, hn0⟩)
  have hm_Ω : 2 ≤ Ω m := by dsimp only [m]; omega
  let f := ZMod.castHom hm_dvd (ZMod m)
  let T' := T.map f
  have hT'_len : Module.weightedDavenport (ZMod m) (ZMod m) (jacobiKernel m) ≤ T'.length := by
    rw [dsn_squarefree hm_sq hm_7 hm_Ω]; simp only [T', List.length_map]; exact hT_len
  obtain ⟨U', hU'ne, hU'sub, hU'wzs⟩ :=
    Module.hasWeightedZeroSumSubseq_of_weightedDavenport_le (jacobiKernel_nonempty m) hT'_len
  obtain ⟨U, hUT, hUmap⟩ := exists_sublist_of_sublist_map f hU'sub
  have hUne : U ≠ [] := fun h ↦ hU'ne (by rw [← hUmap, h, List.map_nil])
  have hU_div : ∀ x ∈ U, p ∣ x.val := fun x hx ↦ hT_div x (hUT.subset hx)
  have hcop_p : p.Coprime m := squarefree_div_coprime hsq hp_prime hpd
  have hs2l := s2l hn hp'_prime hp'd hp_prime hpd hcop_p
  have hUwzs : U.IsWeightedZeroSum (jacobiAltKernel n p') :=
    lifts' hn0 hpd hcop_p hU_div hs2l (hUmap.symm ▸ hU'wzs)
  exact ⟨U, hUne, hUT.trans hT_sub, hUwzs⟩

/-- Theorem `\label{ld}`: for squarefree `n` with all prime divisors `≥ 7`, `p' ∈ n.primeFactors`,
and `Ω(n) ≠ 2`, `D_{L(n; p')}(n) = Ω(n) + 1`. -/
theorem ld {n p' : ℕ} (hsq : Squarefree n) (hp' : p' ∈ n.primeFactors)
    (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (hΩ : Ω n ≠ 2) :
    Module.weightedDavenport (ZMod n) (ZMod n) (jacobiAltKernel n p') = Ω n + 1 := by
  classical
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hn : Odd n := odd_of_forall_primeFactors_seven_le hn0 hp7
  have : NeZero n := ⟨hn0⟩
  have hp'_prime := Nat.prime_of_mem_primeFactors hp'
  have hp'd : p' ∣ n := Nat.dvd_of_mem_primeFactors hp'
  have hΩ_pos : 1 ≤ Ω n := by
    have hdiv0 : n / p' ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn.pos hp'd) hp'_prime.pos).ne'
    rw [← Nat.div_mul_cancel hp'd, ArithmeticFunction.cardFactors_mul hdiv0 hp'_prime.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp'_prime]
    omega
  rcases eq_or_ne (Ω n) 1 with hΩ1 | hΩne1
  · have hprime : n.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩ1
    have hpeq : p' = n := (Nat.prime_dvd_prime_iff_eq hp'_prime hprime).mp hp'd
    subst hpeq
    rw [jacobiAltKernel_prime, dun p', hΩ1]
  · have hΩ3 : 3 ≤ Ω n := by omega
    apply le_antisymm
    · rw [Module.weightedDavenport_le_iff (jacobiAltKernel_nonempty hp'd)]
      refine ⟨Nat.succ_pos _, fun S hS ↦ ?_⟩
      by_cases h0 : (0 : ZMod n) ∈ S
      · exact List.hasWeightedZeroSumSubseq_of_zero_mem (jacobiAltKernel_nonempty hp'd) h0
      · by_cases hall2 : ∀ p ∈ n.primeFactors,
            2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}
        · exact ld_all_two_coprime_case hn hsq hp' hp7 hΩ3 hS h0 hall2
        · exact ld_lt_two_coprime_case hn hsq hp' hp7 hΩ3 hS hall2
    · calc
        Ω n + 1 = Module.weightedDavenport (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) := (dun n).symm
        _ ≤ Module.weightedDavenport (ZMod n) (ZMod n) (jacobiAltKernel n p') :=
            Module.weightedDavenport_antitone (ZMod n) (ZMod n) (jacobiAltKernel_nonempty hp'd)
              (jacobiAltKernel_subset_unitPowSet_one n p')

/-! ### 3. Semiprime Davenport Constant Evaluation `\label{ld2}` -/

private lemma ld2_filter_snd_case {p' q : ℕ} (hn : Odd (p' * q)) (hp' : p'.Prime) (hq : q.Prime)
    (hp'2 : p' ≠ 2) (hne : p' ≠ q) {S : List (ZMod (p' * q))} (hS : S.length = 4)
    (h0 : (0 : ZMod (p' * q)) ∉ S)
    (h3q_lt : Nat.card {i : Fin S.length // S[i].val.Coprime q} < 3) :
    S.HasWeightedZeroSumSubseq (jacobiAltKernel (p' * q) p') := by
  classical
  have hn0 : p' * q ≠ 0 := hn.pos.ne'
  have : NeZero (p' * q) := ⟨hn0⟩
  have hp'd : p' ∣ p' * q := dvd_mul_right p' q
  have hqd : q ∣ p' * q := dvd_mul_left q p'
  let T := S.filter fun x ↦ decide (q ∣ x.val)
  have hT_sub : List.Sublist T S := List.filter_sublist
  have hT_div : ∀ x ∈ T, q ∣ x.val := fun x hx ↦
    decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  have hlen_sum := length_filter_dvd_add_natCard_coprime hq S
  have hT_len : 2 ≤ T.length := by
    change T.length + Nat.card {i : Fin S.length // S[i].val.Coprime q} = S.length at hlen_sum
    omega
  have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hT_cop : ∀ x ∈ T, x.val.Coprime p' := fun x hx ↦ by
    rw [Nat.coprime_comm, hp'.coprime_iff_not_dvd]
    intro hpx
    have hcop_qp : q.Coprime p' := (Nat.coprime_primes hq hp').mpr hne.symm
    have hnx : p' * q ∣ x.val :=
      Nat.dvd_trans (dvd_of_eq (mul_comm p' q))
        (hcop_qp.mul_dvd_of_dvd_of_dvd (hT_div x hx) hpx)
    have hx0 : x = 0 := by
      rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]; exact hnx
    exact h0 (hx0 ▸ hT_sub.subset hx)
  have hT_card : 2 ≤ Nat.card {i : Fin T.length // T[i].val.Coprime p'} := by
    have heq : Nat.card {i : Fin T.length // T[i].val.Coprime p'} = T.length := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i : Fin T.length ↦
        hT_cop T[i] (List.getElem_mem i.2)), Nat.card_fin]
    omega
  have hTp'_wzs := coprime_castHom_prime_unitPowSet_one hn0 hp' hp'2 hp'd hT_card
  have hTq_wzs :
      (T.map (ZMod.castHom hqd (ZMod q))).IsWeightedZeroSum (jacobiKernel q) := by
    refine ⟨fun _ ↦ 1, fun _ ↦ one_mem_jacobiKernel q, ?_⟩
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmemT : T[i.1]'(by simpa using i.2) ∈ T := List.getElem_mem _
    have h0q : ZMod.castHom hqd (ZMod q) (T[i.1]'(by simpa using i.2)) = 0 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (T[i.1]'(by simpa using i.2))]
      rw [ZMod.castHom_apply, ZMod.cast_natCast hqd, ZMod.natCast_eq_zero_iff]
      exact hT_div _ hmemT
    simp only [List.getElem_map, Fin.getElem_fin, h0q, smul_zero]
  have hmul_qp : q * p' = p' * q := mul_comm q p'
  have hcop_qp : q.Coprime p' := (Nat.coprime_primes hq hp').mpr hne.symm
  exact ⟨T, hTne, hT_sub, obs3 hmul_qp hcop_qp hqd hp'd
    (fun b hb c hc ↦ crt_jacobiAltKernel hn hp' hmul_qp hcop_qp hqd hp'd hb hc)
    hTq_wzs hTp'_wzs⟩

private lemma ld2_div_prime_case {p' q p m : ℕ} (hn : Odd (p' * q)) (hp' : p'.Prime)
    (hp'd : p' ∣ p' * q) (hp : p.Prime) (hm : m.Prime) (hm7 : 7 ≤ m)
    (hmul : p * m = p' * q) (hcop : p.Coprime m) {S : List (ZMod (p' * q))} (hS : S.length = 4)
    (h0 : (0 : ZMod (p' * q)) ∉ S)
    (hlt : Nat.card {i : Fin S.length // S[i].val.Coprime p} < 2) :
    S.HasWeightedZeroSumSubseq (jacobiAltKernel (p' * q) p') := by
  classical
  have hn0 : p' * q ≠ 0 := hn.pos.ne'
  have : NeZero (p' * q) := ⟨hn0⟩
  have hpd : p ∣ p' * q := hmul ▸ dvd_mul_right p m
  have hmd : m ∣ p' * q := hmul ▸ dvd_mul_left m p
  have : NeZero m := ⟨hm.ne_zero⟩
  let T := S.filter fun x ↦ decide (p ∣ x.val)
  have hT_sub : List.Sublist T S := List.filter_sublist
  have hT_div : ∀ x ∈ T, p ∣ x.val := fun x hx ↦
    decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  have hlen_sum := length_filter_dvd_add_natCard_coprime hp S
  have hT_len : 3 ≤ T.length := by
    change T.length + Nat.card {i : Fin S.length // S[i].val.Coprime p} = S.length at hlen_sum
    omega
  have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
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
        have hnx : p' * q ∣ T[i.1].val :=
          Nat.dvd_trans (dvd_of_eq hmul.symm)
            (hcop.mul_dvd_of_dvd_of_dvd (hT_div _ hxi) hz)
        have hx0 : T[i.1] = 0 := by
          rw [← ZMod.natCast_zmod_val T[i.1], ZMod.natCast_eq_zero_iff]; exact hnx
        exact h0 (hx0 ▸ hT_sub.subset hxi)
      have : Fact m.Prime := ⟨hm⟩
      have hunit_m : IsUnit (ZMod.castHom hmd (ZMod m) T[i.1]) := isUnit_iff_ne_zero.mpr hne0
      have hget : Tm₁[i] = e₁ (ZMod.castHom hmd (ZMod m) T[i.1]) := by
        simp [Tm₁, Tm]
      rw [hget]
      exact hunit_m.map e₁.toRingHom
    have hcard_eq : Fintype.card (Fin Tm₁.length) = T.length := by simp [Tm₁, Tm]
    rw [hcard_eq] at hle
    exact hT_len.trans hle
  have hTm₁_wzs := cm hm hm7 hTm_units
  have hTm_wzs : Tm.IsWeightedZeroSum (ZMod.unitPowSet m 2) := by
    have hback := (List.isWeightedZeroSum_map_ringEquiv_iff e₁.symm).mpr hTm₁_wzs
    have hmap_id : Tm₁.map e₁.symm = Tm := by simp [Tm₁, Function.comp_def]
    have hpow_eq : e₁.symm '' ZMod.unitPowSet (m ^ 1) 2 = ZMod.unitPowSet m 2 := by
      have hsub : (e₁.symm : ZMod (m ^ 1) →+* ZMod m) =
          ZMod.castHom (dvd_pow_self m one_ne_zero) (ZMod m) := Subsingleton.elim _ _
      have : NeZero (m ^ 1) := ⟨pow_ne_zero 1 hm.ne_zero⟩
      change (e₁.symm : ZMod (m ^ 1) →+* ZMod m) '' ZMod.unitPowSet (m ^ 1) 2 =
        ZMod.unitPowSet m 2
      rw [hsub]
      exact ZMod.castHom_image_unitPowSet_eq (m := m) (n := m ^ 1) (j := 2)
        (dvd_pow_self m one_ne_zero)
    rwa [hmap_id, hpow_eq] at hback
  rw [← jacobiKernel_prime hm] at hTm_wzs
  have hm_eq : (p' * q) / p = m := Nat.div_eq_of_eq_mul_right hp.pos hmul.symm
  have hs2l_m : jacobiKernel m ⊆
      ZMod.castHom hmd (ZMod m) '' jacobiAltKernel (p' * q) p' := by
    have hs := s2l hn hp' hp'd hp hpd (hm_eq.symm ▸ hcop)
    let e_m : ZMod ((p' * q) / p) ≃+* ZMod m := ZMod.ringEquivCongr hm_eq
    rintro y hy
    rcases mem_jacobiKernel_iff.mp hy with ⟨b, rfl, hb⟩
    let b' : (ZMod ((p' * q) / p))ˣ := Units.map e_m.symm.toMonoidHom b
    have hb' : (b' : ZMod ((p' * q) / p)) ∈ jacobiKernel ((p' * q) / p) := by
      rw [coe_mem_jacobiKernel_iff]
      have hsub : (e_m.symm : ZMod m →+* ZMod ((p' * q) / p)) =
          ZMod.castHom (dvd_of_eq hm_eq) (ZMod ((p' * q) / p)) :=
        Subsingleton.elim _ _
      have hm_pos' : 0 < (p' * q) / p :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpd) hp.pos
      have : NeZero ((p' * q) / p) := ⟨hm_pos'.ne'⟩
      have hval : (b' : ZMod ((p' * q) / p)).val = (b : ZMod m).val := by
        have hcast : (b' : ZMod ((p' * q) / p)) =
            ZMod.castHom (dvd_of_eq hm_eq) (ZMod ((p' * q) / p)) (b : ZMod m) := by
          change (e_m.symm : ZMod m →+* ZMod ((p' * q) / p)) (b : ZMod m) = _
          rw [hsub]
        rw [hcast]
        conv_lhs => rw [← ZMod.natCast_zmod_val (b : ZMod m)]
        rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_of_eq hm_eq), ZMod.val_natCast,
          hm_eq, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      have hsym_eq : J(((b' : ZMod ((p' * q) / p)).val : ℤ) | (p' * q) / p) =
          J(((b : ZMod m).val : ℤ) | m) :=
        congrArg₂ jacobiSym (congrArg Nat.cast hval) hm_eq
      exact hsym_eq.trans hb
    rcases hs hb' with ⟨a, ha, hfa⟩
    refine ⟨a, ha, ?_⟩
    have hcomp : RingHom.comp e_m.toRingHom
        (ZMod.castHom (Nat.div_dvd_of_dvd hpd) (ZMod ((p' * q) / p))) =
        ZMod.castHom hmd (ZMod m) := Subsingleton.elim _ _
    have heq := congrArg e_m hfa
    change (e_m.toRingHom.comp
        (ZMod.castHom (Nat.div_dvd_of_dvd hpd) (ZMod ((p' * q) / p)))) a =
      e_m (b' : ZMod ((p' * q) / p)) at heq
    rw [hcomp] at heq
    simpa [b'] using heq
  have hTwzs : T.IsWeightedZeroSum (jacobiAltKernel (p' * q) p') :=
    lifts'_of_mul hn0 hmul hcop hmd hT_div hs2l_m hTm_wzs
  exact ⟨T, hTne, hT_sub, hTwzs⟩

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
  calc
    J((u : ZMod (p' * q)).val | q)
        = 1 * J((u : ZMod (p' * q)).val | q) := (one_mul _).symm
    _ = J((u : ZMod (p' * q)).val | p') ^ 2 * J((u : ZMod (p' * q)).val | q) := by
        rw [hsq_p]
    _ = J((u : ZMod (p' * q)).val | p') *
          (J((u : ZMod (p' * q)).val | p') * J((u : ZMod (p' * q)).val | q)) := by ring
    _ = J((u : ZMod (p' * q)).val | p') * J((u : ZMod (p' * q)).val | p') := by rw [heq2]
    _ = J((u : ZMod (p' * q)).val | p') ^ 2 := (sq _).symm
    _ = 1 := hsq_p

/-- Theorem `\label{ld2}`: when `n = p' * q` for distinct primes `p', q ≥ 7`,
`D_{L(n; p')}(n) = 4`. -/
theorem ld2 {n p' q : ℕ} (hp' : p'.Prime) (hq : q.Prime) (hp'7 : 7 ≤ p') (hq7 : 7 ≤ q)
    (hne : p' ≠ q) (heq : n = p' * q) :
    Module.weightedDavenport (ZMod n) (ZMod n) (jacobiAltKernel n p') = 4 := by
  classical
  subst heq
  have hp'2 : p' ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have : NeZero p' := ⟨hp'.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hn0 : p' * q ≠ 0 := mul_ne_zero hp'.ne_zero hq.ne_zero
  have : NeZero (p' * q) := ⟨hn0⟩
  have hp'd : p' ∣ p' * q := dvd_mul_right p' q
  have hp'_odd : Odd p' := hp'.eq_two_or_odd.resolve_left hp'2 |> Nat.odd_iff.mpr
  have hq_odd : Odd q := hq.eq_two_or_odd.resolve_left hq2 |> Nat.odd_iff.mpr
  have hn : Odd (p' * q) := hp'_odd.mul hq_odd
  apply le_antisymm
  · rw [Module.weightedDavenport_le_iff (jacobiAltKernel_nonempty hp'd)]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    by_cases h0 : (0 : ZMod (p' * q)) ∈ S
    · exact List.hasWeightedZeroSumSubseq_of_zero_mem (jacobiAltKernel_nonempty hp'd) h0
    · have hne_S : S ≠ [] := List.ne_nil_of_length_eq_add_one hS
      by_cases hall2 : 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p'} ∧
          2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime q}
      · by_cases h3q : 3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime q}
        · have hsq_pq : Squarefree (p' * q) := squarefree_mul_primes hp' hq hne
          have hpf_pq : (p' * q).primeFactors = {p', q} := by
            rw [Nat.primeFactors_mul hp'.ne_zero hq.ne_zero, hp'.primeFactors, hq.primeFactors]
            rfl
          have hp'_mem : p' ∈ (p' * q).primeFactors := by rw [hpf_pq]; simp
          have hall2_pq : ∀ p ∈ (p' * q).primeFactors,
              2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p} := fun p hp ↦ by
            rw [hpf_pq] at hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> [exact hall2.1; exact hall2.2]
          have hdiv_eq : p' * q / p' = q := Nat.mul_div_right q hp'.pos
          have hpf_q : (p' * q / p').primeFactors = {q} := by
            rw [hdiv_eq, hq.primeFactors]
          have hq_mem : q ∈ (p' * q / p').primeFactors := by
            rw [hpf_q]; exact Finset.mem_singleton_self q
          exact ⟨S, hne_S, List.Sublist.refl S,
            gl hn hsq_pq hp'_mem hall2_pq (Or.inr ⟨q, hq_mem, hq7, h3q⟩)⟩
        · exact ld2_filter_snd_case hn hp' hq hp'2 hne hS h0 (by omega)
      · rcases not_and_or.mp hall2 with hlt | hlt
        · have hcop_pq : p'.Coprime q := (Nat.coprime_primes hp' hq).mpr hne
          exact ld2_div_prime_case hn hp' hp'd hp' hq hq7 rfl hcop_pq hS h0 (by omega)
        · have hcop_qp : q.Coprime p' := (Nat.coprime_primes hq hp').mpr hne.symm
          exact ld2_div_prime_case hn hp' hp'd hq hp' hp'7 (mul_comm q p') hcop_qp hS h0 (by omega)
  · have hf₁ : ZMod.castHom hp'd (ZMod p') '' jacobiAltKernel (p' * q) p' ⊆
        ZMod.unitPowSet p' 1 := by
      rintro _ ⟨a, ha, rfl⟩
      rcases mem_jacobiAltKernel_iff.mp ha with ⟨u, rfl, _⟩
      rw [ZMod.unitPowSet_one_exponent]
      exact u.isUnit.map _
    have hdadd := dadd (jacobiAltKernel_nonempty hp'd) hf₁
      (jacobiAltKernel_castHom_snd_subset hp' hq)
    rw [dun p', ArithmeticFunction.cardFactors_apply_prime hp', dq hq hq2] at hdadd
    exact hdadd

end Papers.arxiv_2111_14477

end
