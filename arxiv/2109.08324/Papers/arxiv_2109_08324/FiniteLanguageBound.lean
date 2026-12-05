module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.RESAndRESFS
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Regular Expression Size Lower Bound for Finite Languages

This module formalizes Proposition 4.1 (`\label{thm:nonelem}`) of Miikka Vilander,
*Games for Succinctness of Regular Expressions* (`arXiv:2109.08324v1`): any regular expression
defining a finite language $L$ has size at least $\log_2 |L|$ (in fact
$|L| < 2^{\mathrm{size}(R)}$), proved via Delilah's winning strategy in the regular expression
size game $\mathrm{RES}(k, L, L^c)$.

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `RES.delilahWins_of_two_pow_le_ncard`: Delilah's invariant proof in $\mathrm{RES}(k, A, B)$.
- `ncard_lt_two_pow_reSize`: strict exponential bound $|L| < 2^{\mathrm{reSize}(R)}$.
- `logb_two_ncard_le_reSize`: **Proposition 4.1 (`\label{thm:nonelem}`)** in real base-2 logarithm
  form $\log_2 |L| \le \mathrm{reSize}(R)$.
- `natLog_two_ncard_le_reSize`: integer `Nat.log 2` version.

## Source correspondence

Corresponds to Section 4 of `regame.tex`:
- `\label{thm:nonelem}` — `logb_two_ncard_le_reSize`, `ncard_lt_two_pow_reSize`,
  `natLog_two_ncard_le_reSize`.
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability

namespace RES

variable {α : Type*}

/-- Core game invariant for **Proposition 4.1 (`\label{thm:nonelem}`)**: if `A` is finite,
`2 ^ k ≤ A.ncard` (equivalently `k ≤ log₂ |A|`), and `B` contains all words of length strictly
greater than some `N`, then Delilah wins `RES(k, A, B)`. -/
theorem delilahWins_of_two_pow_le_ncard {k : ℕ} {A B : Language α}
    (hfin : Set.Finite (A : Set (List α))) (hcard : 2 ^ k ≤ Set.ncard (A : Set (List α)))
    (hlong : ∃ N : ℕ, ∀ w : List α, N < w.length → w ∈ B) :
    DelilahWins k A B := by
  classical
  intro hS
  induction hS with
  | @charMove k A B hk a hA hB =>
    let SA : Set (List α) := A
    change 2 ^ k ≤ SA.ncard at hcard
    have hsub : SA ⊆ {a.toList} := fun w hw => hA w hw
    have hle1 : Set.ncard SA ≤ 1 := by
      calc Set.ncard SA
          ≤ Set.ncard ({a.toList} : Set (List α)) :=
            Set.ncard_le_ncard hsub (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  | @emptyMove k A B hk hA =>
    let SA : Set (List α) := A
    change 2 ^ k ≤ SA.ncard at hcard
    have h0 : Set.ncard SA = 0 := by
      have hset : SA = ∅ := hA
      rw [hset, Set.ncard_empty]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  | @unionMove k A B hk A₁ A₂ hA₁ hA₂ hU k₁ k₂ hksum h₁ h₂ ih₁ ih₂ =>
    let SA : Set (List α) := A
    let SA₁ : Set (List α) := A₁
    let SA₂ : Set (List α) := A₂
    change 2 ^ k ≤ SA.ncard at hcard
    have hfin₁ : Set.Finite SA₁ := hfin.subset hA₁
    have hfin₂ : Set.Finite SA₂ := hfin.subset hA₂
    by_cases hA₁_empty : Set.ncard SA₁ = 0
    · have hA₁_eq : SA₁ = ∅ := (Set.ncard_eq_zero (hs := hfin₁)).mp hA₁_empty
      have hA_sub : SA ⊆ SA₂ := by
        intro w hw
        have : w ∈ A₁ + A₂ := hU.symm ▸ hw
        rcases this with h1 | h2
        · exfalso; exact Set.notMem_empty w (hA₁_eq ▸ h1)
        · exact h2
      have hle : Set.ncard SA ≤ Set.ncard SA₂ := Set.ncard_le_ncard hA_sub hfin₂
      have hpow : 2 ^ k₂ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      exact ih₂ hfin₂ (hpow.trans (hcard.trans hle)) hlong
    · by_cases hA₂_empty : Set.ncard SA₂ = 0
      · have hA₂_eq : SA₂ = ∅ := (Set.ncard_eq_zero (hs := hfin₂)).mp hA₂_empty
        have hA_sub : SA ⊆ SA₁ := by
          intro w hw
          have : w ∈ A₁ + A₂ := hU.symm ▸ hw
          rcases this with h1 | h2
          · exact h1
          · exfalso; exact Set.notMem_empty w (hA₂_eq ▸ h2)
        have hle : Set.ncard SA ≤ Set.ncard SA₁ := Set.ncard_le_ncard hA_sub hfin₁
        have hpow : 2 ^ k₁ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        exact ih₁ hfin₁ (hpow.trans (hcard.trans hle)) hlong
      · have hpos₁ : 1 ≤ Set.ncard SA₁ := Nat.pos_of_ne_zero hA₁_empty
        have hpos₂ : 1 ≤ Set.ncard SA₂ := Nat.pos_of_ne_zero hA₂_empty
        have hsum_le : Set.ncard SA ≤ Set.ncard SA₁ + Set.ncard SA₂ := by
          have hset : SA = SA₁ ∪ SA₂ := hU.symm
          rw [hset]
          exact Set.ncard_union_le SA₁ SA₂
        by_cases hc1 : 2 ^ k₁ ≤ Set.ncard SA₁
        · exact ih₁ hfin₁ hc1 hlong
        · by_cases hc2 : 2 ^ k₂ ≤ Set.ncard SA₂
          · exact ih₂ hfin₂ hc2 hlong
          · have ha_lt : Set.ncard SA₁ < 2 ^ k₁ := Nat.lt_of_not_le hc1
            have hb_lt : Set.ncard SA₂ < 2 ^ k₂ := Nat.lt_of_not_le hc2
            have hp1 : 2 ≤ 2 ^ k₁ := by omega
            have hp2 : 2 ≤ 2 ^ k₂ := by omega
            have hadd_le_mul : 2 ^ k₁ + 2 ^ k₂ ≤ 2 ^ k₁ * 2 ^ k₂ := by nlinarith
            have hpow_eq : 2 ^ k = 2 * (2 ^ k₁ * 2 ^ k₂) := by
              rw [← hksum, pow_succ, pow_add]; ring
            omega
  | @catMove k A B hk splitA hsplitA chooseB k₁ k₂ hksum h₁ h₂ ih₁ ih₂ =>
    let SA : Set (List α) := A
    change 2 ^ k ≤ SA.ncard at hcard
    set A₁ : Language α := {u | ∃ w, ∃ hw : w ∈ A, (splitA w hw).1 = u}
    set A₂ : Language α := {u | ∃ w, ∃ hw : w ∈ A, (splitA w hw).2 = u}
    set B₁ : Language α := {u | ∃ v, ∃ hv : v ∈ B, ∃ v₁ v₂, ∃ h : v₁ ++ v₂ = v,
      chooseB v hv v₁ v₂ h = false ∧ v₁ = u}
    set B₂ : Language α := {u | ∃ v, ∃ hv : v ∈ B, ∃ v₁ v₂, ∃ h : v₁ ++ v₂ = v,
      chooseB v hv v₁ v₂ h = true ∧ v₂ = u}
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hA_nonempty : Set.Nonempty SA := by
      by_contra hempty
      have hset : SA = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
      have h0 : Set.ncard SA = 0 := by rw [hset, Set.ncard_empty]
      omega
    rcases hA_nonempty with ⟨w₀, hw₀⟩
    rcases hlong with ⟨N, hN⟩
    by_cases hB₁_long : ∀ w : List α, N < w.length → w ∈ B₁
    · by_cases hB₂_long : ∀ w : List α, N < w.length → w ∈ B₂
      · let S₁ : Set (List α) := A₁
        let S₂ : Set (List α) := A₂
        have hfin₁ : Set.Finite S₁ := by
          have heq : S₁ = (fun x : SA => (splitA x.1 x.2).1) '' Set.univ := by
            ext u
            simp only [S₁, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
            rfl
          rw [heq]
          have : Finite SA := hfin.to_subtype
          exact Set.finite_univ.image _
        have hfin₂ : Set.Finite S₂ := by
          have heq : S₂ = (fun x : SA => (splitA x.1 x.2).2) '' Set.univ := by
            ext u
            simp only [S₂, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
            rfl
          rw [heq]
          have : Finite SA := hfin.to_subtype
          exact Set.finite_univ.image _
        have hA_sub_prod : SA ⊆
            (fun p : List α × List α => p.1 ++ p.2) '' (S₁ ×ˢ S₂) := by
          intro w hw
          refine ⟨splitA w hw, ⟨⟨w, hw, rfl⟩, ⟨w, hw, rfl⟩⟩, hsplitA w hw⟩
        have hcard_le_prod : Set.ncard SA ≤ Set.ncard S₁ * Set.ncard S₂ := by
          calc Set.ncard SA
              ≤ Set.ncard ((fun p : List α × List α => p.1 ++ p.2) '' (S₁ ×ˢ S₂)) :=
                Set.ncard_le_ncard hA_sub_prod ((hfin₁.prod hfin₂).image _)
            _ ≤ Set.ncard (S₁ ×ˢ S₂) := Set.ncard_image_le (hfin₁.prod hfin₂)
            _ = Set.ncard S₁ * Set.ncard S₂ := Set.ncard_prod
        by_cases hc1 : 2 ^ k₁ ≤ Set.ncard S₁
        · exact ih₁ hfin₁ hc1 ⟨N, hB₁_long⟩
        · by_cases hc2 : 2 ^ k₂ ≤ Set.ncard S₂
          · exact ih₂ hfin₂ hc2 ⟨N, hB₂_long⟩
          · have ha_lt : Set.ncard S₁ < 2 ^ k₁ := Nat.lt_of_not_le hc1
            have hb_lt : Set.ncard S₂ < 2 ^ k₂ := Nat.lt_of_not_le hc2
            have hmul_lt : Set.ncard S₁ * Set.ncard S₂ < 2 ^ k₁ * 2 ^ k₂ :=
              Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
            have hpow_eq : 2 ^ k = 2 * (2 ^ k₁ * 2 ^ k₂) := by
              rw [← hksum, pow_succ, pow_add]; ring
            omega
      · push Not at hB₂_long
        rcases hB₂_long with ⟨w, hwlen, hwnB₂⟩
        set v₁ := (splitA w₀ hw₀).1
        have hu_mem : v₁ ++ w ∈ B := hN (v₁ ++ w) (by simp only [List.length_append]; omega)
        cases hc : chooseB (v₁ ++ w) hu_mem v₁ w rfl with
        | false =>
          have hv₁A : v₁ ∈ A₁ := ⟨w₀, hw₀, rfl⟩
          have hv₁B : v₁ ∈ B₁ := ⟨v₁ ++ w, hu_mem, v₁, w, rfl, hc, rfl⟩
          exact delilahWins_of_mem_inter hv₁A hv₁B h₁
        | true =>
          exact hwnB₂ ⟨v₁ ++ w, hu_mem, v₁, w, rfl, hc, rfl⟩
    · push Not at hB₁_long
      rcases hB₁_long with ⟨w, hwlen, hwnB₁⟩
      set v₂ := (splitA w₀ hw₀).2
      have hu_mem : w ++ v₂ ∈ B := hN (w ++ v₂) (by simp only [List.length_append]; omega)
      cases hc : chooseB (w ++ v₂) hu_mem w v₂ rfl with
      | false =>
        exact hwnB₁ ⟨w ++ v₂, hu_mem, w, v₂, rfl, hc, rfl⟩
      | true =>
        have hv₂A : v₂ ∈ A₂ := ⟨w₀, hw₀, rfl⟩
        have hv₂B : v₂ ∈ B₂ := ⟨w ++ v₂, hu_mem, w, v₂, rfl, hc, rfl⟩
        exact delilahWins_of_mem_inter hv₂A hv₂B h₂
  | @starMove k A B hk hnilB splitA hne hflat helem chooseB hnext _ =>
    let SA : Set (List α) := A
    change 2 ^ k ≤ SA.ncard at hcard
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hgt1 : 1 < hfin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card SA hfin]
      omega
    rcases Finset.one_lt_card.mp hgt1 with ⟨x, hx, y, hy, hxy⟩
    have hxA : x ∈ A := hfin.mem_toFinset.mp hx
    have hyA : y ∈ A := hfin.mem_toFinset.mp hy
    have hex_ne : ∃ w ∈ A, w ≠ [] := by
      by_cases hxn : x = []
      · exact ⟨y, hyA, fun hy' => hxy (hxn.trans hy'.symm)⟩
      · exact ⟨x, hxA, hxn⟩
    rcases hex_ne with ⟨w, hwA, hwne⟩
    set ws := splitA w hwA hwne
    have hws_ne : ws ≠ [] := hne w hwA hwne
    rcases List.exists_cons_of_ne_nil hws_ne with ⟨w₁, ws', hws_eq⟩
    have hw₁_mem : w₁ ∈ ws := by rw [hws_eq]; exact List.mem_cons_self
    have hw₁_ne : w₁ ≠ [] := helem w hwA hwne w₁ hw₁_mem
    have hw₁_len : 1 ≤ w₁.length := List.length_pos_of_ne_nil hw₁_ne
    rcases hlong with ⟨N, hN⟩
    set vs : List (List α) := List.replicate (N + 1) w₁
    set v : List α := vs.flatten
    have hv_len : N < v.length := by
      have hlen : v.length = (N + 1) * w₁.length := by
        simp [v, vs, List.length_flatten, List.map_replicate, List.sum_replicate]
      nlinarith
    have hvB : v ∈ B := hN v hv_len
    let idx := chooseB v hvB vs rfl
    have hget : vs.get idx = w₁ := List.eq_of_mem_replicate (List.get_mem vs idx)
    have hw₁_in_A' : w₁ ∈ {u | ∃ w, ∃ hw : w ∈ A, ∃ hne : w ≠ [], u ∈ splitA w hw hne} :=
      ⟨w, hwA, hwne, hw₁_mem⟩
    have hw₁_in_B' : w₁ ∈ {u | ∃ v, ∃ hv : v ∈ B, ∃ vs : List (List α), ∃ h : vs.flatten = v,
        vs.get (chooseB v hv vs h) = u} :=
      ⟨v, hvB, vs, rfl, hget⟩
    exact delilahWins_of_mem_inter hw₁_in_A' hw₁_in_B' hnext

end RES

section FiniteBound

variable {α : Type*}

/-- **Proposition 4.1 (`\label{thm:nonelem}`)** in strict integer exponential form: if a regular
expression `R` defines a finite language `L`, then `|L| < 2 ^ reSize R`. -/
theorem ncard_lt_two_pow_reSize {L : Language α} (hfin : Set.Finite (L : Set (List α)))
    (R : RegularExpression α) (hR : R.matches' = L) :
    Set.ncard (L : Set (List α)) < 2 ^ reSize R := by
  by_contra hle
  push Not at hle
  have hS : RES.SamsonWins (reSize R) L Lᶜ :=
    RES.samsonWins_of_exists_re ⟨R, (languageSeparates_compl_iff_eq _ _).mpr hR, le_rfl⟩
  have hlong : ∃ N : ℕ, ∀ w : List α, N < w.length → w ∈ Lᶜ := by
    classical
    set S := hfin.toFinset
    by_cases hne : S.Nonempty
    · refine ⟨(S.image List.length).max' (hne.image _), fun w hw hmem => ?_⟩
      have hmemS : w ∈ S := hfin.mem_toFinset.mpr hmem
      have hle_max : w.length ≤ (S.image List.length).max' (hne.image _) :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem _ hmemS)
      omega
    · refine ⟨0, fun w _ hmem => ?_⟩
      exact hne ⟨w, hfin.mem_toFinset.mpr hmem⟩
  exact RES.delilahWins_of_two_pow_le_ncard hfin hle hlong hS

/-- **Proposition 4.1 (`\label{thm:nonelem}`)** of Vilander (2021): a finite language $L$ cannot
be defined by a regular expression of size less than $\log_2 |L|$. -/
theorem logb_two_ncard_le_reSize {L : Language α} (hfin : Set.Finite (L : Set (List α)))
    (R : RegularExpression α) (hR : R.matches' = L) :
    Real.logb 2 (Set.ncard (L : Set (List α)) : ℝ) ≤ (reSize R : ℝ) := by
  by_cases h0 : Set.ncard (L : Set (List α)) = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Set.ncard (L : Set (List α)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hlt : (Set.ncard (L : Set (List α)) : ℝ) < (2 : ℝ) ^ (reSize R : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast ncard_lt_two_pow_reSize hfin R hR
    have hlog_lt : Real.logb 2 (Set.ncard (L : Set (List α)) : ℝ) < (reSize R : ℝ) :=
      (Real.logb_lt_iff_lt_rpow (by norm_num) hpos).mpr hlt
    exact le_of_lt hlog_lt

/-- **Proposition 4.1 (`\label{thm:nonelem}`)** in `Nat.log 2` form: for every regular expression
`R` defining a finite language `L`, `Nat.log 2 |L| ≤ reSize R`. -/
theorem natLog_two_ncard_le_reSize {L : Language α} (hfin : Set.Finite (L : Set (List α)))
    (R : RegularExpression α) (hR : R.matches' = L) :
    Nat.log 2 (Set.ncard (L : Set (List α))) ≤ reSize R := by
  by_cases h0 : Set.ncard (L : Set (List α)) = 0
  · simp [h0]
  · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by omega) h0).mpr
      (lt_trans (ncard_lt_two_pow_reSize hfin R hR)
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))))

end FiniteBound

end Papers.arxiv_2109_08324
