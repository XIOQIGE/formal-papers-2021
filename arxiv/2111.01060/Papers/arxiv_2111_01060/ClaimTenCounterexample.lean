module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_01060.AdversarialBounds
public import Papers.arxiv_2111_01060.Defs
public import Papers.arxiv_2111_01060.ErrorDistInstances
public import Papers.arxiv_2111_01060.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import all Papers.arxiv_2111_01060.ErrorDistInstances

/-!
# Claim 10 Truncated-Sum Counterexample (`clm:beta_lb`)

This module formalizes the genuine-carrier counterexample for Formalization Note 2 (`clm:beta_lb`,
`nonlinear-general_adversarial.tex:16-19`) from Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu,
*Exponential Lower Bounds for Locally Decodable and Correctable Codes for Insertions and
Deletions* (`arXiv:2111.01060`), under standard Lean axioms.

For arbitrarily large blocklength $m = 4 B$ ($B \ge 65536$, satisfying the asymptotic length
threshold $(8 / \delta^2) \ln(64 / \varepsilon) \le m$), the linear 4-block secret-sharing code
`fourBlockCode B : (Fin 3 → Bool) → (Fin (4 * B) → Bool)` is a genuine injective
$(3, 1/64, 1/4)$-non-adaptive binary insdel LDC whose truncated Claim 10 sum over
$\tau < t = \lceil \log_c(2m) \rceil$ equals `0`, strictly violating the positive Claim 10
lower bound and demonstrating the necessity of the full summation upper limit
`oblNumLayers m = ⌈log₂(2m)⌉`.

## Main declarations

* `Papers.arxiv_2111_01060.fourBlockCode`,
  `Papers.arxiv_2111_01060.fourBlockCode_injective`,
  `Papers.arxiv_2111_01060.isLinearEncoding_fourBlockCode`:
  4-block linear 3-bit code of length `4 * B`.
* `Papers.arxiv_2111_01060.fourBlockDecoder`,
  `Papers.arxiv_2111_01060.isNonAdaptiveInsdelLDC_fourBlockCode`,
  `Papers.arxiv_2111_01060.isInsdelLDC_fourBlockCode`:
  3-query non-adaptive decoder establishing `(3, 1/64, 1/4)`-insdel LDC security for `16 ≤ B`.
* `Papers.arxiv_2111_01060.gap1_ge_of_mem_advGoodGapTuples_fourBlockCode`:
  Any good 3-tuple for message bit `0` places its second gap `d₂ > B`.
* `Papers.arxiv_2111_01060.advBetaMax_fourBlockCode_eq_zero`,
  `Papers.arxiv_2111_01060.claim_beta_lb_truncated_counterexample`,
  `Papers.arxiv_2111_01060.claim_beta_lb_truncated_counterexample_concrete`:
  Vanishing of the truncated Claim 10 sum for `τ < advNumStrips (4 * B) (advGapConst 3 (1 / 4))`
  while all standing and asymptotic hypotheses of Claim 10 hold.

## Source correspondence

* Claim 10 (`\label{clm:beta_lb}`, `nonlinear-general_adversarial.tex:16-19`) ↔
  `advBetaMax_fourBlockCode_eq_zero`, `claim_beta_lb_truncated_counterexample`,
  `claim_beta_lb_truncated_counterexample_concrete`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Multi-step insdel index-matching lemma -/

private theorem singleInsdelStep_length_ne {α : Type*} :
    ∀ {u v : List α}, SingleInsdelStep u v → u.length ≠ v.length
  | _ :: _, _, .delete _ _ => by simp
  | _, _, .insert _ _ => by simp
  | _ :: _, _ :: _, .cons _ h => by
    intro heq
    simp only [List.length_cons, Nat.succ.injEq] at heq
    exact singleInsdelStep_length_ne h heq

private theorem singleInsdelStep_delete_fin_map {α : Type*} :
    ∀ {w v : List α}, SingleInsdelStep w v → v.length + 1 = w.length →
      ∃ g : Fin v.length → Fin w.length, Function.Injective g ∧
        ∀ j : Fin v.length, v[j.1]? = w[(g j).1]? ∧ ((g j).1 = j.1 ∨ (g j).1 = j.1 + 1)
  | _ :: w, _, .delete _ _, _ =>
    ⟨fun j ↦ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩,
      fun _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h)),
      fun j ↦ ⟨rfl, Or.inr rfl⟩⟩
  | _, _, .insert _ _, hlen => by
    simp only [List.length_cons] at hlen
    omega
  | _ :: w, _ :: v, .cons a h, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    obtain ⟨g, hinj, hspec⟩ := singleInsdelStep_delete_fin_map h hlen
    refine ⟨fun j ↦ if h0 : j.1 = 0 then ⟨0, Nat.succ_pos _⟩
      else ⟨(g ⟨j.1 - 1, by have := j.2; simp only [List.length_cons] at this; omega⟩).1 + 1,
        Nat.succ_lt_succ (g _).2⟩, fun j₁ j₂ heq ↦ ?_, fun j ↦ ?_⟩
    · by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
      · exact Fin.ext (by omega)
      · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at heq
        omega
      · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at heq
        omega
      · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff, Nat.succ.injEq] at heq
        have hfg := hinj (Fin.ext heq)
        have hval := congrArg Fin.val hfg
        exact Fin.ext (by dsimp only at hval; omega)
    · by_cases h0 : j.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        let j' : Fin v.length :=
          ⟨j.1 - 1, by have := j.2; simp only [List.length_cons] at this; omega⟩
        obtain ⟨hget, hpos⟩ := hspec j'
        refine ⟨?_, ?_⟩
        · have hj1 : j.1 = j'.1 + 1 := by dsimp only [j']; omega
          have hL : (a :: v)[j.1]? = v[j'.1]? := by rw [hj1, List.getElem?_cons_succ]
          have hR : (a :: w)[(g j').1 + 1]? = w[(g j').1]? := List.getElem?_cons_succ
          exact hL.trans (hget.trans hR.symm)
        · rcases hpos with h | h <;> dsimp only [j'] at h <;> [left; right] <;> omega

private theorem singleInsdelStep_insert_fin_map {α : Type*} :
    ∀ {w v : List α}, SingleInsdelStep w v → v.length = w.length + 1 →
      ∃ (p : Fin v.length) (g : {j : Fin v.length // j ≠ p} → Fin w.length),
        Function.Injective g ∧
        ∀ j : {j : Fin v.length // j ≠ p},
          v[j.1.1]? = w[(g j).1]? ∧ ((g j).1 = j.1.1 ∨ (g j).1 + 1 = j.1.1)
  | _ :: _, _, .delete _ _, hlen => by
    simp only [List.length_cons] at hlen
    omega
  | w, _, .insert a _, _ => by
    refine ⟨⟨0, Nat.succ_pos _⟩,
      fun j ↦ ⟨j.1.1 - 1, by
        have hlt := j.1.2
        simp only [List.length_cons] at hlt
        have hne : j.1.1 ≠ 0 := fun h ↦ j.2 (Fin.ext h)
        omega⟩,
      fun j₁ j₂ heq ↦ ?_, fun j ↦ ?_⟩
    · have hne1 : j₁.1.1 ≠ 0 := fun h ↦ j₁.2 (Fin.ext h)
      have hne2 : j₂.1.1 ≠ 0 := fun h ↦ j₂.2 (Fin.ext h)
      have hv := congrArg Fin.val heq
      exact Subtype.ext (Fin.ext (by dsimp only at hv; omega))
    · have hne : j.1.1 ≠ 0 := fun h ↦ j.2 (Fin.ext h)
      have hj1 : j.1.1 = (j.1.1 - 1) + 1 := by omega
      refine ⟨?_, Or.inr (by dsimp only; omega)⟩
      rw [hj1]
      rfl
  | _ :: w, _ :: v, .cons a h, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    obtain ⟨p', g', hinj', hspec'⟩ := singleInsdelStep_insert_fin_map h hlen
    let p : Fin (a :: v).length := ⟨p'.1 + 1, Nat.succ_lt_succ p'.2⟩
    refine ⟨p, fun j ↦
      if h0 : j.1.1 = 0 then ⟨0, Nat.succ_pos _⟩
      else
        let j' : Fin v.length :=
          ⟨j.1.1 - 1, by have := j.1.2; simp only [List.length_cons] at this; omega⟩
        have hj' : j' ≠ p' := fun heq ↦ j.2 (Fin.ext (by
          have := congrArg Fin.val heq
          dsimp only [j', p] at this ⊢
          omega))
        ⟨(g' ⟨j', hj'⟩).1 + 1, Nat.succ_lt_succ (g' _).2⟩,
      fun j₁ j₂ heq ↦ ?_, fun j ↦ ?_⟩
    · by_cases h1 : j₁.1.1 = 0 <;> by_cases h2 : j₂.1.1 = 0
      · exact Subtype.ext (Fin.ext (by omega))
      · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at heq
        omega
      · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at heq
        omega
      · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff, Nat.succ.injEq] at heq
        have hfg := hinj' (Fin.ext heq)
        have hv := congrArg (fun z : {j : Fin v.length // j ≠ p'} ↦ z.1.1) hfg
        exact Subtype.ext (Fin.ext (by dsimp only at hv; omega))
    · by_cases h0 : j.1.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        let j' : Fin v.length :=
          ⟨j.1.1 - 1, by have := j.1.2; simp only [List.length_cons] at this; omega⟩
        have hj' : j' ≠ p' := fun heq ↦ j.2 (Fin.ext (by
          have := congrArg Fin.val heq
          dsimp only [j', p] at this ⊢
          omega))
        obtain ⟨hget, hpos⟩ := hspec' ⟨j', hj'⟩
        refine ⟨?_, ?_⟩
        · have hj1 : j.1.1 = j'.1 + 1 := by dsimp only [j']; omega
          have hL : (a :: v)[j.1.1]? = v[j'.1]? := by rw [hj1, List.getElem?_cons_succ]
          have hR : (a :: w)[(g' ⟨j', hj'⟩).1 + 1]? = w[(g' ⟨j', hj'⟩).1]? :=
            List.getElem?_cons_succ
          exact hL.trans (hget.trans hR.symm)
        · rcases hpos with h | h <;> dsimp only [j'] at h <;> [left; right] <;> omega

private theorem hasInsdelSeq_right_step {α : Type*} {u w v : List α} {k : ℕ}
    (ih : ∃ S : Finset (Fin w.length), S.card ≤ k ∧
      ∀ b : Fin w.length, b ∉ S →
        ∃ a : ℕ, a < u.length ∧ w[b.1]? = u[a]? ∧ a ≤ b.1 + k ∧ b.1 ≤ a + k)
    (hstep : SingleInsdelStep w v) :
    ∃ S' : Finset (Fin v.length), S'.card ≤ k + 1 ∧
      ∀ j : Fin v.length, j ∉ S' →
        ∃ a : ℕ, a < u.length ∧ v[j.1]? = u[a]? ∧ a ≤ j.1 + (k + 1) ∧ j.1 ≤ a + (k + 1) := by
  obtain ⟨S, hS_card, hS_map⟩ := ih
  rcases hstep.length_sub_le with ⟨hwv, hvw⟩
  rcases Nat.lt_trichotomy v.length w.length with hlt | heq | hgt
  · have hdel : v.length + 1 = w.length := by omega
    obtain ⟨g, hinj, hspec⟩ := singleInsdelStep_delete_fin_map hstep hdel
    let S' : Finset (Fin v.length) := Finset.univ.filter fun j ↦ g j ∈ S
    refine ⟨S', ?_, fun j hj ↦ ?_⟩
    · have hle : S'.card ≤ S.card := Finset.card_le_card_of_injOn g
        (fun j hj ↦ (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ hinj h)
      exact hle.trans (hS_card.trans (Nat.le_succ k))
    · have hg_not : g j ∉ S := fun hmem ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
      obtain ⟨a, ha_lt, ha_eq, ha_lo, ha_hi⟩ := hS_map (g j) hg_not
      obtain ⟨hget, hpos⟩ := hspec j
      exact ⟨a, ha_lt, hget.trans ha_eq, by omega, by omega⟩
  · exact False.elim (singleInsdelStep_length_ne hstep heq.symm)
  · have hins : v.length = w.length + 1 := by omega
    obtain ⟨p, g, hinj, hspec⟩ := singleInsdelStep_insert_fin_map hstep hins
    let F : Finset {j : Fin v.length // j ≠ p} := Finset.univ.filter fun j ↦ g j ∈ S
    let S' : Finset (Fin v.length) := insert p (F.map ⟨Subtype.val, Subtype.val_injective⟩)
    refine ⟨S', ?_, fun j hj ↦ ?_⟩
    · have hF_le : F.card ≤ S.card := Finset.card_le_card_of_injOn g
        (fun j hj ↦ (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ hinj h)
      calc
        S'.card ≤ (F.map ⟨Subtype.val, Subtype.val_injective⟩).card + 1 :=
          Finset.card_insert_le _ _
        _ = F.card + 1 := by rw [Finset.card_map]
        _ ≤ k + 1 := Nat.add_le_add_right (hF_le.trans hS_card) 1
    · have hjp : j ≠ p := fun h ↦ hj (h ▸ Finset.mem_insert_self p _)
      have hg_not : g ⟨j, hjp⟩ ∉ S := fun hmem ↦ hj (Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨⟨j, hjp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩))
      obtain ⟨a, ha_lt, ha_eq, ha_lo, ha_hi⟩ := hS_map (g ⟨j, hjp⟩) hg_not
      obtain ⟨hget, hpos⟩ := hspec ⟨j, hjp⟩
      change (g ⟨j, hjp⟩).1 = j.1 ∨ (g ⟨j, hjp⟩).1 + 1 = j.1 at hpos
      exact ⟨a, ha_lt, hget.trans ha_eq, by omega, by omega⟩

private theorem hasInsdelSeq_index_map {α : Type*} :
    ∀ {k : ℕ} {u v : List α}, HasInsdelSeq u v k →
      ∃ S : Finset (Fin v.length), S.card ≤ k ∧
        ∀ j : Fin v.length, j ∉ S →
          ∃ a : ℕ, a < u.length ∧ v[j.1]? = u[a]? ∧ a ≤ j.1 + k ∧ j.1 ≤ a + k
  | 0, u, v, h => by
    obtain rfl : u = v := hasInsdelSeq_zero_iff.mp h
    exact ⟨∅, by simp, fun j _ ↦ ⟨j.1, j.2, rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩⟩
  | k + 1, u, v, h => by
    obtain ⟨w, hvw, hwu⟩ := hasInsdelSeq_succ_iff.mp h.symm
    exact hasInsdelSeq_right_step (hasInsdelSeq_index_map hwu.symm) hvw.symm

/-! ### 4-block secret-sharing code `fourBlockCode` -/

/-- 4-block secret-sharing binary code `fourBlockCode B : (Fin 3 → Bool) → (Fin (4 * B) → Bool)`:
repeats `x 1` on block `0`, `x 2` on block `1`, `false` on block `2`, and `x 0 ^^ x 1 ^^ x 2`
on block `3`. -/
def fourBlockCode (B : ℕ) (x : Fin 3 → Bool) (j : Fin (4 * B)) : Bool :=
  if j.1 < B then x 1
  else if j.1 < 2 * B then x 2
  else if j.1 < 3 * B then false
  else xor (xor (x 0) (x 1)) (x 2)

theorem fourBlockCode_def (B : ℕ) (x : Fin 3 → Bool) :
    fourBlockCode B x = fun j ↦
      if j.1 < B then x 1
      else if j.1 < 2 * B then x 2
      else if j.1 < 3 * B then false
      else xor (xor (x 0) (x 1)) (x 2) := by
  rfl

@[simp, grind =]
theorem fourBlockCode_apply (B : ℕ) (x : Fin 3 → Bool) (j : Fin (4 * B)) :
    fourBlockCode B x j =
      if j.1 < B then x 1
      else if j.1 < 2 * B then x 2
      else if j.1 < 3 * B then false
      else xor (xor (x 0) (x 1)) (x 2) := by
  rfl

/-- `fourBlockCode B` is injective on messages whenever `1 ≤ B`. -/
theorem fourBlockCode_injective {B : ℕ} (hB : 1 ≤ B) :
    Function.Injective (fourBlockCode B) := by
  intro x₁ x₂ h
  have h0B : 0 < B := by omega
  have h1 : x₁ 1 = x₂ 1 := by
    have h0 := congrFun h ⟨0, by omega⟩
    simpa [fourBlockCode_apply, h0B] using h0
  have h2 : x₁ 2 = x₂ 2 := by
    have hb := congrFun h ⟨B, by omega⟩
    simpa [fourBlockCode_apply, show ¬ B < B by omega, show B < 2 * B by omega] using hb
  have h3 : xor (xor (x₁ 0) (x₁ 1)) (x₁ 2) = xor (xor (x₂ 0) (x₂ 1)) (x₂ 2) := by
    have h3b := congrFun h ⟨3 * B, by omega⟩
    simpa [fourBlockCode_apply, show ¬ 3 * B < B by omega,
      show ¬ 3 * B < 2 * B by omega, show ¬ 3 * B < 3 * B by omega] using h3b
  have h0 : x₁ 0 = x₂ 0 := by
    rw [h1, h2] at h3
    cases hx1 : x₁ 0 <;> cases hx2 : x₂ 0 <;> simp_all
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- `fourBlockCode B` is a `ZMod 2`-linear binary encoding for every `B : ℕ`. -/
theorem isLinearEncoding_fourBlockCode (B : ℕ) :
    IsLinearEncoding (fourBlockCode B) := by
  rw [isLinearEncoding_def]
  let L : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin (4 * B) → ZMod 2) :=
    { toFun := fun v j ↦
        if j.1 < B then v 1
        else if j.1 < 2 * B then v 2
        else if j.1 < 3 * B then 0
        else v 0 + v 1 + v 2
      map_add' := fun u v ↦ by
        ext j
        by_cases h1 : j.1 < B
        · simp [h1]
        · by_cases h2 : j.1 < 2 * B
          · simp [h1, h2]
          · by_cases h3 : j.1 < 3 * B
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]; ring
      map_smul' := fun c v ↦ by
        ext j
        by_cases h1 : j.1 < B
        · simp [h1]
        · by_cases h2 : j.1 < 2 * B
          · simp [h1, h2]
          · by_cases h3 : j.1 < 3 * B
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]; ring }
  refine ⟨L, fun x ↦ ?_⟩
  ext j
  dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [vecToZMod2_apply, fourBlockCode_apply]
  split_ifs
  · rfl
  · rfl
  · simp
  · simp [boolEquivZMod2_xor, add_assoc]

/-! ### 3-query non-adaptive decoder and insdel LDC verification -/

private theorem bool_xor_recover (a b c : Bool) :
    xor (xor b c) (xor (xor a b) c) = a := by
  cases a <;> cases b <;> cases c <;> decide

/-- Randomized 3-query non-adaptive decoder for `fourBlockCode B`: for `16 ≤ B` and
`4 * B - B / 8 ≤ m'`, samples `r : Fin (B - 2 * (B / 8))` uniformly and queries the interior
positions `k + r`, `B + k + r`, and `3 * B + k + r` where `k = B / 8`. -/
noncomputable def fourBlockDecoder (B : ℕ) : NonAdaptiveDecoder Bool Bool 3 3 :=
  fun m' i ↦
    if hm' : 16 ≤ B ∧ 4 * B - B / 8 ≤ m' then
      let k := B / 8
      let L := B - 2 * k
      have : NeZero L := ⟨by dsimp only [L, k]; omega⟩
      (uniformFintype (Fin L)).map fun r : Fin L ↦
        let j₀ : Fin m' := ⟨k + r.1, by dsimp only [L, k] at r ⊢; omega⟩
        let j₁ : Fin m' := ⟨B + k + r.1, by dsimp only [L, k] at r ⊢; omega⟩
        let j₃ : Fin m' := ⟨3 * B + k + r.1, by dsimp only [L, k] at r ⊢; omega⟩
        let Q : Finset (Fin m') := {j₀, j₁, j₃}
        have hQ : Q.card ≤ 3 :=
          (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        NonAdaptiveRule.mk Q hQ fun v ↦
          if i.1 = 0 then
            xor (xor (v ⟨j₀, Finset.mem_insert_self _ _⟩)
              (v ⟨j₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩))
              (v ⟨j₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_singleton_self _))⟩)
          else if i.1 = 1 then
            v ⟨j₀, Finset.mem_insert_self _ _⟩
          else
            v ⟨j₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    else
      PMF.pure (NonAdaptiveRule.mk ∅ (by simp) fun _ ↦ false)

private theorem fourBlockDecoder_correct {B : ℕ} (hB : 16 ≤ B) (x : Fin 3 → Bool) {m' : ℕ}
    (y : Fin m' → Bool)
    (hy : (insdelDist (List.ofFn (fourBlockCode B x)) (List.ofFn y) : ℝ) ≤
      (1 / 64 : ℝ) * (2 * ((4 * B : ℕ) : ℝ)))
    (i : Fin 3) :
    (1 / 2 + 1 / 4 : ℝ) ≤ nonAdaptiveDecProb (fourBlockDecoder B m' i) y (x i) := by
  let k : ℕ := B / 8
  let L : ℕ := B - 2 * k
  let d : ℕ := insdelDist (List.ofFn (fourBlockCode B x)) (List.ofFn y)
  have hd_real : (d : ℝ) ≤ (B : ℝ) / 8 := by
    have h4B : ((4 * B : ℕ) : ℝ) = 4 * (B : ℝ) := by push_cast; ring
    rw [h4B] at hy
    linarith
  have hd_le_k : d ≤ k := by
    have h8d : 8 * d ≤ B := by
      have h8d_R : ((8 * d : ℕ) : ℝ) ≤ (B : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h8d_R
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by omega)
  have hseq := hasInsdelSeq_insdelDist (List.ofFn (fourBlockCode B x)) (List.ofFn y)
  have hlen := hseq.length_sub_le
  rw [List.length_ofFn, List.length_ofFn] at hlen
  have hm' : 4 * B - B / 8 ≤ m' := by omega
  have hcond : 16 ≤ B ∧ 4 * B - B / 8 ≤ m' := ⟨hB, hm'⟩
  have : NeZero L := ⟨by dsimp only [L, k]; omega⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by dsimp only [L, k]; omega)
  obtain ⟨S, hS_card, hS_map⟩ := hasInsdelSeq_index_map hseq
  let eLen : Fin (List.ofFn y).length ≃ Fin m' := finCongr (List.length_ofFn (f := y))
  let S' : Finset (Fin m') := S.map eLen.toEmbedding
  have hS'_card : S'.card ≤ k := by
    rw [Finset.card_map]
    exact hS_card.trans hd_le_k
  let j₀ (r : Fin L) : Fin m' := ⟨k + r.1, by dsimp only [L, k] at r ⊢; omega⟩
  let j₁ (r : Fin L) : Fin m' := ⟨B + k + r.1, by dsimp only [L, k] at r ⊢; omega⟩
  let j₃ (r : Fin L) : Fin m' := ⟨3 * B + k + r.1, by dsimp only [L, k] at r ⊢; omega⟩
  let rule (r : Fin L) : NonAdaptiveRule Bool Bool m' 3 :=
    let Q : Finset (Fin m') := {j₀ r, j₁ r, j₃ r}
    have hQ : Q.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    NonAdaptiveRule.mk Q hQ fun v ↦
      if i.1 = 0 then
        xor (xor (v ⟨j₀ r, Finset.mem_insert_self _ _⟩)
          (v ⟨j₁ r, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩))
          (v ⟨j₃ r, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _))⟩)
      else if i.1 = 1 then
        v ⟨j₀ r, Finset.mem_insert_self _ _⟩
      else
        v ⟨j₁ r, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hdec_eq : fourBlockDecoder B m' i = (uniformFintype (Fin L)).map rule := by
    dsimp only [fourBlockDecoder]
    simp only [hcond]
    rfl
  rw [hdec_eq, nonAdaptiveDecProb_def, pmfEventProb_map, pmfEventProb_eq_toReal_tsum, tsum_fintype,
    ENNReal.toReal_sum (fun r _ ↦ by
      split_ifs <;> [exact (uniformFintype _).apply_ne_top r; exact ENNReal.zero_ne_top])]
  let Bad : Finset (Fin L) := Finset.univ.filter fun r ↦ j₀ r ∈ S' ∨ j₁ r ∈ S' ∨ j₃ r ∈ S'
  let pick (r : Fin L) : Fin m' := if j₀ r ∈ S' then j₀ r else if j₁ r ∈ S' then j₁ r else j₃ r
  have hpick_mem : ∀ r ∈ Bad, pick r ∈ S' := fun r hr ↦ by
    rcases (Finset.mem_filter.mp hr).2 with h0 | h1 | h3
    · simp [pick, h0]
    · dsimp only [pick]
      split_ifs <;> assumption
    · dsimp only [pick]
      split_ifs <;> assumption
  have hpick_inj : Function.Injective pick := fun r₁ r₂ heq ↦ by
    have hr1 : r₁.1 < B - 2 * k := r₁.2
    have hr2 : r₂.1 < B - 2 * k := r₂.2
    dsimp only [pick] at heq
    split_ifs at heq
    all_goals
      have hval := congrArg Fin.val heq
      dsimp only [j₀, j₁, j₃] at hval
      exact Fin.ext (by omega)
  have hBad_card : Bad.card ≤ k :=
    (Finset.card_le_card_of_injOn pick hpick_mem (fun _ _ _ _ h ↦ hpick_inj h)).trans hS'_card
  have hmatch : ∀ {j : Fin m'}, j ∉ S' →
      ∃ a : ℕ, ∃ ha : a < 4 * B, y j = fourBlockCode B x ⟨a, ha⟩ ∧
        a ≤ j.1 + k ∧ j.1 ≤ a + k := fun {j} hj ↦ by
    have hj_notS : eLen.symm j ∉ S := fun hmem ↦
      hj (Finset.mem_map.mpr ⟨eLen.symm j, hmem, by simp⟩)
    obtain ⟨a, ha_lt, ha_eq, ha_lo, ha_hi⟩ := hS_map (eLen.symm j) hj_notS
    rw [List.length_ofFn] at ha_lt
    have hlt_y : (eLen.symm j).1 < (List.ofFn y).length := (eLen.symm j).2
    have hlt_c : a < (List.ofFn (fourBlockCode B x)).length := by
      rw [List.length_ofFn]; exact ha_lt
    rw [List.getElem?_eq_getElem hlt_y, List.getElem_ofFn,
      List.getElem?_eq_getElem hlt_c, List.getElem_ofFn] at ha_eq
    have hval : (eLen.symm j).1 = j.1 := rfl
    have hlt_y' : (eLen.symm j).1 < m' := hval ▸ j.2
    have hyj : y j = fourBlockCode B x ⟨a, ha_lt⟩ := by
      have hcast : y ⟨(eLen.symm j).1, hlt_y'⟩ = y j := congrArg y (Fin.ext hval)
      simpa [hcast] using Option.some.inj ha_eq
    change a ≤ (eLen.symm j).1 + d at ha_lo
    change (eLen.symm j).1 ≤ a + d at ha_hi
    exact ⟨a, ha_lt, hyj, by omega, by omega⟩
  have hgood_eval : ∀ r : Fin L, r ∉ Bad → (rule r).eval y = x i := fun r hr ↦ by
    have hnot : j₀ r ∉ S' ∧ j₁ r ∉ S' ∧ j₃ r ∉ S' := by
      simpa [Bad] using hr
    obtain ⟨a₀, ha₀_lt, ha₀_eq, ha₀_lo, _⟩ := hmatch hnot.1
    obtain ⟨a₁, ha₁_lt, ha₁_eq, ha₁_lo, ha₁_hi⟩ := hmatch hnot.2.1
    obtain ⟨a₃, ha₃_lt, ha₃_eq, _, ha₃_hi⟩ := hmatch hnot.2.2
    have hr_lt : r.1 < B - 2 * k := r.2
    have hj₀_eq : y (j₀ r) = x 1 := by
      rw [ha₀_eq, fourBlockCode_apply]
      have h0v : a₀ < B := by dsimp only [j₀] at ha₀_lo; omega
      simp [h0v]
    have hj₁_eq : y (j₁ r) = x 2 := by
      rw [ha₁_eq, fourBlockCode_apply]
      have h1v1 : ¬ a₁ < B := by dsimp only [j₁] at ha₁_hi; omega
      have h1v2 : a₁ < 2 * B := by dsimp only [j₁] at ha₁_lo; omega
      simp [h1v1, h1v2]
    have hj₃_eq : y (j₃ r) = xor (xor (x 0) (x 1)) (x 2) := by
      rw [ha₃_eq, fourBlockCode_apply]
      have h3v1 : ¬ a₃ < B := by dsimp only [j₃] at ha₃_hi; omega
      have h3v2 : ¬ a₃ < 2 * B := by dsimp only [j₃] at ha₃_hi; omega
      have h3v3 : ¬ a₃ < 3 * B := by dsimp only [j₃] at ha₃_hi; omega
      simp [h3v1, h3v2, h3v3]
    dsimp only [rule]
    rw [NonAdaptiveRule.eval_mk]
    dsimp only
    fin_cases i
    · simp only [↓reduceIte]
      rw [hj₀_eq, hj₁_eq, hj₃_eq]
      exact bool_xor_recover (x 0) (x 1) (x 2)
    · simp [hj₀_eq]
    · simp [hj₁_eq]
  have hsum_ge :
      (∑ r ∈ Badᶜ, (L : ℝ)⁻¹) ≤
        ∑ r : Fin L,
          (if (rule r).eval y = x i then uniformFintype (Fin L) r else 0).toReal := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Badᶜ)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans' ?_
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hnot : r ∉ Bad := Finset.mem_compl.mp hr
    rw [hgood_eval r hnot, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hcompl_card : (Badᶜ).card = L - Bad.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hcompl_ge : (3 / 4 : ℝ) ≤ ∑ r ∈ Badᶜ, (L : ℝ)⁻¹ := by
    rw [Finset.sum_const, nsmul_eq_mul, hcompl_card, ← div_eq_mul_inv, le_div_iff₀ hL_pos]
    have h4bad : 4 * Bad.card ≤ L := by dsimp only [L, k] at hBad_card ⊢; omega
    have hnat : 3 * L ≤ 4 * (L - Bad.card) := by omega
    have hreal : ((3 * L : ℕ) : ℝ) ≤ ((4 * (L - Bad.card) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hreal
    linarith
  linarith

/-- `fourBlockCode B` is a non-adaptive `(3, 1 / 64, 1 / 4)`-insdel LDC for all `16 ≤ B`. -/
theorem isNonAdaptiveInsdelLDC_fourBlockCode {B : ℕ} (hB : 16 ≤ B) :
    IsNonAdaptiveInsdelLDC 3 (1 / 64) (1 / 4) (fourBlockCode B) :=
  (isNonAdaptiveInsdelLDC_def 3 (1 / 64) (1 / 4) (fourBlockCode B)).mpr
    ⟨fourBlockDecoder B, fun x {_} y hy i ↦ fourBlockDecoder_correct hB x y hy i⟩

/-- `fourBlockCode B` is an adaptive `(3, 1 / 64, 1 / 4)`-insdel LDC for all `16 ≤ B`. -/
theorem isInsdelLDC_fourBlockCode {B : ℕ} (hB : 16 ≤ B) :
    IsInsdelLDC 3 (1 / 64) (1 / 4) (fourBlockCode B) :=
  (isNonAdaptiveInsdelLDC_fourBlockCode hB).isInsdelLDC

/-! ### Gap-separation property of `advGoodGapTuples` for bit `0` -/

private theorem stdGoodSet_fourBlockCode_involution_contradiction {B : ℕ}
    {Q : {Q : Finset (Fin (2 * (4 * B))) // Q.card = 3}}
    (hQ : Q ∈ stdGoodSet (fourBlockCode B) 3 (1 / 4) 0)
    (σ : (Fin 3 → Bool) → (Fin 3 → Bool)) (hσ_inv : Function.Involutive σ)
    (hσ_flip : ∀ x : Fin 3 → Bool, (σ x) 0 = !(x 0))
    (hσ_agree : ∀ (x : Fin 3 → Bool) (pad : Fin (4 * B) → Bool) (j : Q.1),
      augmentWord (fourBlockCode B (σ x)) pad j.1 = augmentWord (fourBlockCode B x) pad j.1) :
    False := by
  rw [mem_goodSet_iff, isGoodQuery_def] at hQ
  obtain ⟨g, hg⟩ := hQ
  let μPad := uniformFintype (Fin (4 * B) → Bool)
  let P (ω : (Fin 3 → Bool) × (Fin (4 * B) → Bool)) : ℝ := (msgPadPMF 3 μPad ω).toReal
  let S : ℝ := ∑ ω : (Fin 3 → Bool) × (Fin (4 * B) → Bool),
    if g (fun j ↦ augmentWord (fourBlockCode B ω.1) ω.2 j.1) = ω.1 0 then P ω else 0
  have hS_ge : (1 / 2 + (1 / 4 : ℝ) / 4) ≤ S := hg
  have hP_inv : ∀ x pad, P (σ x, pad) = P (x, pad) := fun x pad ↦ by
    dsimp only [P]
    rw [msgPadPMF_toReal, msgPadPMF_toReal]
  let e : ((Fin 3 → Bool) × (Fin (4 * B) → Bool)) ≃
      ((Fin 3 → Bool) × (Fin (4 * B) → Bool)) :=
    { toFun := fun ω ↦ (σ ω.1, ω.2)
      invFun := fun ω ↦ (σ ω.1, ω.2)
      left_inv := fun ω ↦ Prod.ext (hσ_inv ω.1) rfl
      right_inv := fun ω ↦ Prod.ext (hσ_inv ω.1) rfl }
  have hS_flip : S = ∑ ω : (Fin 3 → Bool) × (Fin (4 * B) → Bool),
      if g (fun j ↦ augmentWord (fourBlockCode B ω.1) ω.2 j.1) = !(ω.1 0) then P ω else 0 := by
    dsimp only [S]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hev : (fun j : Q.1 ↦ augmentWord (fourBlockCode B (e ω).1) (e ω).2 j.1) =
        fun j : Q.1 ↦ augmentWord (fourBlockCode B ω.1) ω.2 j.1 := by
      ext j
      exact hσ_agree ω.1 ω.2 j
    have hPe : P (e ω) = P ω := hP_inv ω.1 ω.2
    rw [hev, show (e ω).1 0 = !(ω.1 0) from hσ_flip ω.1, hPe]
  have hP_sum : (∑ ω : (Fin 3 → Bool) × (Fin (4 * B) → Bool), P ω) = 1 := by
    have hts := (msgPadPMF 3 μPad).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun ω _ ↦ (msgPadPMF 3 μPad).apply_ne_top ω), hts,
      ENNReal.toReal_one]
  have hadd : S + S = 1 := by
    calc
      S + S = (∑ ω, if g (fun j ↦ augmentWord (fourBlockCode B ω.1) ω.2 j.1) = ω.1 0
          then P ω else 0) +
          ∑ ω, if g (fun j ↦ augmentWord (fourBlockCode B ω.1) ω.2 j.1) = !(ω.1 0)
            then P ω else 0 := congrArg (S + ·) hS_flip
      _ = ∑ ω, ((if g (fun j ↦ augmentWord (fourBlockCode B ω.1) ω.2 j.1) = ω.1 0
            then P ω else 0) +
            if g (fun j ↦ augmentWord (fourBlockCode B ω.1) ω.2 j.1) = !(ω.1 0)
              then P ω else 0) := (Finset.sum_add_distrib).symm
      _ = ∑ ω, P ω := Finset.sum_congr rfl fun ω _ ↦ by
          cases g (fun j ↦ augmentWord (fourBlockCode B ω.1) ω.2 j.1) <;>
            cases ω.1 0 <;> simp
      _ = 1 := hP_sum
  linarith

private theorem mem_stdGoodSet_fourBlockCode_blocks {B : ℕ}
    {Q : {Q : Finset (Fin (2 * (4 * B))) // Q.card = 3}}
    (hQ : Q ∈ stdGoodSet (fourBlockCode B) 3 (1 / 4) 0) :
    (∃ a ∈ Q.1, a.1 < B) ∧ (∃ b ∈ Q.1, B ≤ b.1 ∧ b.1 < 2 * B) ∧
      (∃ d ∈ Q.1, 3 * B ≤ d.1 ∧ d.1 < 4 * B) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hno
    push Not at hno
    let σ₀ : (Fin 3 → Bool) → (Fin 3 → Bool) := fun x k ↦ if k = 0 ∨ k = 1 then !(x k) else x k
    refine stdGoodSet_fourBlockCode_involution_contradiction hQ σ₀
      (fun x ↦ by ext k; dsimp only [σ₀]; split_ifs <;> simp)
      (fun x ↦ by simp [σ₀]) (fun x pad j ↦ ?_)
    by_cases hj4 : j.1 < 4 * B
    · rw [augmentWord_left _ _ hj4, augmentWord_left _ _ hj4,
        fourBlockCode_apply, fourBlockCode_apply]
      have hnb : ¬ j.1 < B := fun h ↦ absurd h (not_lt.mpr (hno j j.2))
      simp only [hnb, ↓reduceIte]
      split_ifs
      · rfl
      · rfl
      · have h0 : σ₀ x 0 = !(x 0) := rfl
        have h1 : σ₀ x 1 = !(x 1) := rfl
        have h2 : σ₀ x 2 = x 2 := rfl
        rw [h0, h1, h2]
        cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
    · have hj4' : 4 * B ≤ j.1 := not_lt.mp hj4
      rw [augmentWord_right _ _ hj4', augmentWord_right _ _ hj4']
  · by_contra hno
    push Not at hno
    let σ₁ : (Fin 3 → Bool) → (Fin 3 → Bool) := fun x k ↦ if k = 0 ∨ k = 2 then !(x k) else x k
    refine stdGoodSet_fourBlockCode_involution_contradiction hQ σ₁
      (fun x ↦ by ext k; dsimp only [σ₁]; split_ifs <;> simp)
      (fun x ↦ by simp [σ₁]) (fun x pad j ↦ ?_)
    by_cases hj4 : j.1 < 4 * B
    · rw [augmentWord_left _ _ hj4, augmentWord_left _ _ hj4,
        fourBlockCode_apply, fourBlockCode_apply]
      split_ifs with h1 h2
      · rfl
      · exfalso
        exact (not_lt.mpr (hno j j.2 (not_lt.mp h1))) h2
      · rfl
      · have h0 : σ₁ x 0 = !(x 0) := rfl
        have h1 : σ₁ x 1 = x 1 := rfl
        have h2 : σ₁ x 2 = !(x 2) := rfl
        rw [h0, h1, h2]
        cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
    · have hj4' : 4 * B ≤ j.1 := not_lt.mp hj4
      rw [augmentWord_right _ _ hj4', augmentWord_right _ _ hj4']
  · by_contra hno
    push Not at hno
    let σ₃ : (Fin 3 → Bool) → (Fin 3 → Bool) := fun x k ↦ if k = 0 then !(x k) else x k
    refine stdGoodSet_fourBlockCode_involution_contradiction hQ σ₃
      (fun x ↦ by ext k; dsimp only [σ₃]; split_ifs <;> simp)
      (fun x ↦ by simp [σ₃]) (fun x pad j ↦ ?_)
    by_cases hj4 : j.1 < 4 * B
    · rw [augmentWord_left _ _ hj4, augmentWord_left _ _ hj4,
        fourBlockCode_apply, fourBlockCode_apply]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · exfalso
        exact (not_lt.mpr (hno j j.2 (not_lt.mp h3))) hj4
    · have hj4' : 4 * B ≤ j.1 := not_lt.mp hj4
      rw [augmentWord_right _ _ hj4', augmentWord_right _ _ hj4']

/-- Every good `3`-tuple `T' ∈ advGoodGapTuples (fourBlockCode B) 3 (1 / 4) 0` for message bit
`0` has second gap `T'.gaps ⟨1, by omega⟩ > B`. -/
theorem gap1_ge_of_mem_advGoodGapTuples_fourBlockCode {B : ℕ}
    {T' : GapTuple (2 * (4 * B)) 3}
    (hT' : T' ∈ advGoodGapTuples (fourBlockCode B) 3 (1 / 4) 0) :
    B < T'.gaps ⟨1, by omega⟩ := by
  rw [mem_advGoodGapTuples_iff] at hT'
  obtain ⟨⟨a, ha, ha_lt⟩, ⟨b, hb, hb_lo, hb_hi⟩, ⟨d, hd, hd_lo, hd_hi⟩⟩ :=
    mem_stdGoodSet_fourBlockCode_blocks hT'
  rw [GapTuple.mem_toFinset_iff] at ha hb hd
  rcases ha with ⟨r₀, rfl⟩
  rcases hb with ⟨r₁, rfl⟩
  rcases hd with ⟨r₂, rfl⟩
  have h01 : r₀ < r₁ :=
    (T'.coord_strictMono.lt_iff_lt).mp (Fin.lt_def.mpr (lt_of_lt_of_le ha_lt hb_lo))
  have h12 : r₁ < r₂ :=
    (T'.coord_strictMono.lt_iff_lt).mp (Fin.lt_def.mpr (lt_of_lt_of_le hb_hi (by omega)))
  have hr₀ : r₀ = 0 := Fin.ext (by omega)
  have hr₁ : r₁ = 1 := Fin.ext (by omega)
  have hr₂ : r₂ = 2 := Fin.ext (by omega)
  rw [hr₁] at hb_hi
  rw [hr₂] at hd_lo
  have hdiff : (T'.coord 2).1 = (T'.coord 1).1 + T'.gaps ⟨1, by omega⟩ := by
    rw [GapTuple.coord_def, GapTuple.coord_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_one, Fin.val_two, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte,
      lt_self_iff_false, Nat.ofNat_pos, Nat.one_lt_ofNat]
    change T'.start + (T'.gaps ⟨0, by omega⟩ + T'.gaps ⟨1, by omega⟩) =
      T'.start + (T'.gaps ⟨0, by omega⟩ + 0) + T'.gaps ⟨1, by omega⟩
    omega
  omega

/-! ### Bounds on `c = advGapConst 3 (1 / 4)` and `c ^ 2 * 2 ^ t < B` -/

/-- Lower bound `8 < advGapConst 3 (1 / 4)`. -/
theorem eight_lt_advGapConst_three_quarter :
    (8 : ℝ) < advGapConst 3 (1 / 4) := by
  rw [advGapConst_def]
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 12 := by
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    exact (pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hlog : (2 : ℝ) < Real.log 12 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp2
  have h12 : ((3 : ℕ) : ℝ) / (1 / 4 : ℝ) = 12 := by norm_num
  rw [h12]
  linarith

/-- Upper bound `advGapConst 3 (1 / 4) < 10`. -/
theorem advGapConst_three_quarter_lt_ten :
    advGapConst 3 (1 / 4) < 10 := by
  rw [advGapConst_def]
  have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow5 : (144 : ℝ) < (Real.exp 1) ^ 5 := by
    have h1 : (144 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
    exact h1.trans (pow_lt_pow_left₀ he (by norm_num) (by norm_num))
  have hexp52 : (12 : ℝ) < Real.exp (5 / 2 : ℝ) := by
    have hsq : (Real.exp (5 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    by_contra hnot
    push Not at hnot
    have hsq_le : (Real.exp (5 / 2 : ℝ)) ^ 2 ≤ (12 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hnot 2
    rw [hsq] at hsq_le
    linarith
  have hlog : Real.log 12 < 5 / 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp52
  have h12 : ((3 : ℕ) : ℝ) / (1 / 4 : ℝ) = 12 := by norm_num
  rw [h12]
  linarith

private theorem gapConst_sq_mul_two_pow_lt {B : ℕ} (hB : 8000 ≤ B) :
    let c := advGapConst 3 (1 / 4)
    let t := advNumStrips (4 * B) c
    c ^ 2 * (2 : ℝ) ^ t < (B : ℝ) := by
  intro c t
  have hc8 : 8 < c := eight_lt_advGapConst_three_quarter
  have hc10 : c < 10 := advGapConst_three_quarter_lt_ten
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have h8B_pos : (0 : ℝ) < 2 * ((4 * B : ℕ) : ℝ) := by positivity
  have h8B_eq : 2 * ((4 * B : ℕ) : ℝ) = 8 * (B : ℝ) := by push_cast; ring
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hlog8_lt_c : Real.log 8 < Real.log c := Real.log_lt_log (by norm_num) hc8
  have hlog8B_nn : 0 ≤ Real.log (2 * ((4 * B : ℕ) : ℝ)) := by
    rw [h8B_eq]
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 8 * B))
  have ht_lt : (t : ℝ) < Real.log (8 * (B : ℝ)) / Real.log 8 + 1 := by
    have hceil : (t : ℝ) < Real.logb c (2 * ((4 * B : ℕ) : ℝ)) + 1 := by
      dsimp only [t]
      rw [advNumStrips_def]
      exact Nat.ceil_lt_add_one (div_nonneg hlog8B_nn (hlog8_pos.le.trans hlog8_lt_c.le))
    have hdiv : Real.logb c (2 * ((4 * B : ℕ) : ℝ)) ≤
        Real.log (8 * (B : ℝ)) / Real.log 8 := by
      rw [Real.logb, h8B_eq]
      exact div_le_div_of_nonneg_left (by rw [← h8B_eq]; exact hlog8B_nn) hlog8_pos
        hlog8_lt_c.le
    linarith
  have hpow8_lt : (8 : ℝ) ^ t < 64 * (B : ℝ) := by
    have hmul : (t : ℝ) * Real.log 8 < Real.log (8 * (B : ℝ)) + Real.log 8 := by
      have h := mul_lt_mul_of_pos_right ht_lt hlog8_pos
      rwa [add_mul, div_mul_cancel₀ _ hlog8_pos.ne', one_mul] at h
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by norm_num),
      show (8 * (B : ℝ)) * 8 = 64 * (B : ℝ) by ring] at hmul
    exact (Real.log_lt_log_iff (pow_pos (by norm_num) t) (by positivity)).mp hmul
  have h2t_cube : ((2 : ℝ) ^ t) ^ 3 < 64 * (B : ℝ) := by
    have heq : ((2 : ℝ) ^ t) ^ 3 = (8 : ℝ) ^ t := by
      rw [← pow_mul, mul_comm t 3, pow_mul]
      norm_num
    rwa [heq]
  have hc6 : c ^ 6 < (10 : ℝ) ^ 6 := pow_lt_pow_left₀ hc10 (by linarith) (by norm_num)
  have hcube_lt : (c ^ 2 * (2 : ℝ) ^ t) ^ 3 < (B : ℝ) ^ 3 := by
    have hprod_lt : c ^ 6 * ((2 : ℝ) ^ t) ^ 3 < (10 : ℝ) ^ 6 * (64 * (B : ℝ)) :=
      mul_lt_mul' hc6.le h2t_cube (by positivity) (by norm_num)
    have hB_R : (8000 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hsq : (64000000 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
    have h64 : (10 : ℝ) ^ 6 * (64 * (B : ℝ)) ≤ (B : ℝ) ^ 3 := by nlinarith
    calc
      (c ^ 2 * (2 : ℝ) ^ t) ^ 3 = c ^ 6 * ((2 : ℝ) ^ t) ^ 3 := by ring
      _ < (10 : ℝ) ^ 6 * (64 * (B : ℝ)) := hprod_lt
      _ ≤ (B : ℝ) ^ 3 := h64
  by_contra hge
  push Not at hge
  have hpow_ge : (B : ℝ) ^ 3 ≤ (c ^ 2 * (2 : ℝ) ^ t) ^ 3 :=
    pow_le_pow_left₀ hB_pos.le hge 3
  linarith

/-! ### Main Claim 10 counterexample theorems (`clm:beta_lb`) -/

private theorem oblNumLayers_eq (m : ℕ) : oblNumLayers m = Nat.clog 2 (2 * m) :=
  rfl

/-- For every `B ≥ 8000` and every geometric strip `τ` below `advNumStrips (4 * B) c`,
the Claim 10 density `advBetaMax (fourBlockCode B) (q := 3) le_rfl (1 / 4) 0 τ` equals `0`. -/
theorem advBetaMax_fourBlockCode_eq_zero {B : ℕ} (hB : 8000 ≤ B)
    (τ : Fin (oblNumLayers (4 * B)))
    (hτ : τ.1 < advNumStrips (4 * B) (advGapConst 3 (1 / 4))) :
    advBetaMax (fourBlockCode B) (q := 3) le_rfl (1 / 4) 0 τ = 0 := by
  let c := advGapConst 3 (1 / 4)
  have hle_zero :
      advBetaMax (fourBlockCode B) (q := 3) le_rfl (1 / 4) 0 τ ≤ 0 := by
    refine (advBetaMax_le_sum (fourBlockCode B) (q := 3) le_rfl (1 / 4) 0 τ).trans_eq ?_
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    rw [advSubcubeDensity_def]
    split_ifs with h0
    · rfl
    · have hinter :
          advSubcube (4 * B) 3 c J ∩ advGoodGapTuples (fourBlockCode B) 3 (1 / 4) 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T' hT'
        rw [Finset.mem_inter] at hT'
        have hT'_sub := (mem_advSubcube_iff.mp hT'.1) ⟨1, by omega⟩
        have hJ_band := (mem_advSubcubeBand_iff (q := 3) le_rfl).mp hJ
        have hpow_le : (2 : ℝ) ^ (τ.1 + 1) ≤ (2 : ℝ) ^ advNumStrips (4 * B) c :=
          pow_le_pow_right₀ (by norm_num) hτ
        have hgap_lt : (T'.gaps ⟨1, by omega⟩ : ℝ) < (B : ℝ) := by
          have h1 := lt_of_lt_of_le hT'_sub.2 hJ_band.2
          have h2 : c ^ 2 * (2 : ℝ) ^ (τ.1 + 1) ≤ c ^ 2 * (2 : ℝ) ^ advNumStrips (4 * B) c :=
            mul_le_mul_of_nonneg_left hpow_le (sq_nonneg c)
          exact lt_trans h1 (lt_of_le_of_lt h2 (gapConst_sq_mul_two_pow_lt hB))
        have hgap_nat_lt : T'.gaps ⟨1, by omega⟩ < B := by exact_mod_cast hgap_lt
        have hgap_gt : B < T'.gaps ⟨1, by omega⟩ :=
          gap1_ge_of_mem_advGoodGapTuples_fourBlockCode hT'.2
        omega
      rw [hinter, Finset.card_empty, Nat.cast_zero, zero_div]
  exact le_antisymm hle_zero (advBetaMax_nonneg (fourBlockCode B) (q := 3) le_rfl (1 / 4) 0 τ)

/-- **Claim 10 Truncated-Sum Counterexample**
(`clm:beta_lb`, `nonlinear-general_adversarial.tex:16-19`):
for every `B ≥ 65536` (`m = 4 * B`), `fourBlockCode B` is a non-adaptive `(3, 1/64, 1/4)`-insdel
LDC satisfying the Claim 10 asymptotic length condition `(8 / δ^2) * log (64 / ε) ≤ 4 * B`,
with `advNumStrips (4 * B) (advGapConst 3 (1 / 4)) < oblNumLayers (4 * B)`, whose truncated sum
over `τ.1 < advNumStrips (4 * B) (advGapConst 3 (1 / 4))` equals `0` despite the strictly
positive Claim 10 lower bound. -/
theorem claim_beta_lb_truncated_counterexample {B : ℕ} (hB : 65536 ≤ B) :
    IsNonAdaptiveInsdelLDC 3 (1 / 64) (1 / 4) (fourBlockCode B) ∧
    (8 / (1 / 64 : ℝ) ^ 2) * Real.log (64 / (1 / 4 : ℝ)) ≤ (4 * B : ℝ) ∧
    advNumStrips (4 * B) (advGapConst 3 (1 / 4)) < oblNumLayers (4 * B) ∧
    (∑ τ : Fin (oblNumLayers (4 * B)) with
        τ.1 < advNumStrips (4 * B) (advGapConst 3 (1 / 4)),
      advBetaMax (fourBlockCode B) (q := 3) le_rfl (1 / 4) 0 τ) = 0 ∧
    0 < (1 / 4 : ℝ) / (8 * advEta 3 (1 / 64) * (2 * (advGapConst 3 (1 / 4)) ^ 2) ^ (3 - 1) *
      (Real.logb 2 (4 * B : ℝ) + 2) ^ (3 - 3)) := by
  refine ⟨isNonAdaptiveInsdelLDC_fourBlockCode (by omega), ?_, ?_, ?_, ?_⟩
  · have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog256 : Real.log (64 / (1 / 4 : ℝ)) = 8 * Real.log 2 := by
      rw [show (64 / (1 / 4 : ℝ)) = (2 : ℝ) ^ 8 by norm_num, Real.log_pow]
      norm_num
    have hB_R : (65536 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    rw [hlog256]
    nlinarith
  · let c := advGapConst 3 (1 / 4)
    have hc8 : 8 < c := eight_lt_advGapConst_three_quarter
    let K : ℕ := Nat.log 2 (4 * B)
    have hK_pow_le : 2 ^ K ≤ 4 * B := Nat.pow_log_le_self 2 (by omega)
    have hK_lt_pow : 4 * B < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 * B)
    have hK_ge : 2 ≤ K := by
      have h1 : 4 ≤ 4 * B := by omega
      simpa [K, show Nat.log 2 4 = 2 by decide] using Nat.log_mono_right (b := 2) h1
    have hK_lt_obl : K < oblNumLayers (4 * B) := by
      rw [oblNumLayers_eq, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
      omega
    have hstrips_le_K : advNumStrips (4 * B) c ≤ K := by
      rw [advNumStrips_def, Nat.ceil_le]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogc_pos : 0 < Real.log c := Real.log_pos (by linarith)
      have hlog8_lt : 3 * Real.log 2 < Real.log c := by
        have h1 : Real.log ((2 : ℝ) ^ 3) < Real.log c :=
          Real.log_lt_log (by norm_num) (by linarith)
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hlt_pow2 : 2 * ((4 * B : ℕ) : ℝ) < (2 : ℝ) ^ (K + 2) := by
        have hnat : 2 * (4 * B) < 2 ^ (K + 2) := by
          rw [show K + 2 = (K + 1) + 1 by omega, pow_succ']
          omega
        exact_mod_cast hnat
      have hlog_lt : Real.log (2 * ((4 * B : ℕ) : ℝ)) < (K + 2 : ℝ) * Real.log 2 := by
        have h := Real.log_lt_log (by positivity) hlt_pow2
        rwa [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at h
      have hK_le : (K + 2 : ℝ) ≤ 3 * (K : ℝ) := by
        have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
        linarith
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hlog_lt_Kc : Real.log (2 * ((4 * B : ℕ) : ℝ)) < (K : ℝ) * Real.log c := by
        calc
          Real.log (2 * ((4 * B : ℕ) : ℝ)) < (K + 2 : ℝ) * Real.log 2 := hlog_lt
          _ ≤ (3 * (K : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hK_le hlog2_pos.le
          _ = (K : ℝ) * (3 * Real.log 2) := by ring
          _ < (K : ℝ) * Real.log c := mul_lt_mul_of_pos_left hlog8_lt hK_pos
      rw [Real.logb, div_le_iff₀ hlogc_pos]
      exact hlog_lt_Kc.le
    exact lt_of_le_of_lt hstrips_le_K hK_lt_obl
  · refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    rw [Finset.mem_filter] at hτ
    exact advBetaMax_fourBlockCode_eq_zero (by omega) τ hτ.2
  · have heta := advEta_pos 3 (by norm_num : (0 : ℝ) < 1 / 64)
    have hc := seven_lt_advGapConst (q := 3) le_rfl (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    have hlog_nn : 0 ≤ Real.logb 2 (4 * B : ℝ) := by
      have h4B : (1 : ℝ) ≤ (4 * B : ℝ) := by
        have hBR : (65536 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        linarith
      exact div_nonneg (Real.log_nonneg h4B) (Real.log_pos (by norm_num)).le
    positivity

/-- Concrete specialization of `claim_beta_lb_truncated_counterexample` at `B = 65536`
(`m = 262144`). -/
theorem claim_beta_lb_truncated_counterexample_concrete :
    IsNonAdaptiveInsdelLDC 3 (1 / 64) (1 / 4) (fourBlockCode 65536) ∧
    (8 / (1 / 64 : ℝ) ^ 2) * Real.log (64 / (1 / 4 : ℝ)) ≤ (4 * 65536 : ℝ) ∧
    advNumStrips (4 * 65536) (advGapConst 3 (1 / 4)) < oblNumLayers (4 * 65536) ∧
    (∑ τ : Fin (oblNumLayers (4 * 65536)) with
        τ.1 < advNumStrips (4 * 65536) (advGapConst 3 (1 / 4)),
      advBetaMax (fourBlockCode 65536) (q := 3) le_rfl (1 / 4) 0 τ) = 0 ∧
    0 < (1 / 4 : ℝ) / (8 * advEta 3 (1 / 64) * (2 * (advGapConst 3 (1 / 4)) ^ 2) ^ (3 - 1) *
      (Real.logb 2 (4 * 65536 : ℝ) + 2) ^ (3 - 3)) :=
  claim_beta_lb_truncated_counterexample (B := 65536) le_rfl

end Papers.arxiv_2111_01060
