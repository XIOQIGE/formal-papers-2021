module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07833.L0SquareSystems

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Square Density on $S_n$ (`lem:L0-relative`)

Section 3.2 exact one-square and two-square inclusion probabilities
(`symProb₂_mem_squareSystem`, `symProb₂_mem_squareSystem_two`) and the relative conditional-density
lemma (`lem_l0_relative`) for random square systems on `Equiv.Perm (Fin n)`, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.symProb₂_mem_squareSystem`: exact probability
  $\lfloor n / 2 \rfloor / \binom{n}{2}^2$ that a random square system contains a fixed square.
- `Papers.arxiv_2107_07833.symProb₂_mem_squareSystem_two`: exact probability that a random
  square system contains two fixed compatible squares.
- `Papers.arxiv_2107_07833.lem_l0_relative`: Section 3.2 relative conditional-density lemma
  for one square and two compatible squares.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 3.2 (`\label{sec:L0-reduction}`, lines 785–844): `symProb₂_mem_squareSystem`,
    `symProb₂_mem_squareSystem_two`, `lem_l0_relative`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Relative Density of Bad Squares (`lem:L0-relative`) -/

section RelativeDensity

private lemma fixPrefix_coupling_bound {n m : ℕ} (hm : 2 * m + 2 ≤ n)
    (ga gb : Fin (2 * m) → Fin n) (hga : Function.Injective ga) (hgb : Function.Injective gb)
    (R R' : Finset (Finset (Fin n) × Finset (Fin n))) (hR : R ⊆ allSquares n) (hR' : R' ⊆ R)
    (hskip : ∀ a ∈ fixPrefixSet (by omega : 2 * m ≤ n) ga,
      ∀ b ∈ fixPrefixSet (by omega : 2 * m ≤ n) gb,
      ∀ t : Fin (n / 2), t.1 < m → pairSlot a b t ∉ R')
    (C : ℕ) :
    ((∑ a ∈ fixPrefixSet (by omega : 2 * m ≤ n) ga,
        ∑ b ∈ fixPrefixSet (by omega : 2 * m ≤ n) gb,
          if C < (squareSystem a b ∩ R').card then (1 : ℝ) else 0) /
        (((fixPrefixSet (by omega : 2 * m ≤ n) ga).card : ℝ) *
          ((fixPrefixSet (by omega : 2 * m ≤ n) gb).card : ℝ))) ≤
      symProb₂ (fun a b ↦ C < (squareSystem a b ∩ R).card) +
        (4 * (m : ℝ)) * ((R.card : ℝ) / ((Nat.choose (n - 2 * m) 2 : ℝ) ^ 2)) := by
  classical
  let k := 2 * m
  have hk : k ≤ n := by omega
  let Fa := fixPrefixSet hk ga
  let Fb := fixPrefixSet hk gb
  obtain ⟨ea, hea⟩ := exists_fixPrefixEquiv hk ga hga
  obtain ⟨eb, heb⟩ := exists_fixPrefixEquiv hk gb hgb
  let W := {w : Fin k → Fin n // ∀ i : Fin k, i.1 ≤ (w i).1}
  have hFa_pos : (0 : ℝ) < (Fa.card : ℝ) := by
    rw [card_fixPrefixSet hk ga hga]; exact_mod_cast Nat.factorial_pos _
  have hFb_pos : (0 : ℝ) < (Fb.card : ℝ) := by
    rw [card_fixPrefixSet hk gb hgb]; exact_mod_cast Nat.factorial_pos _
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by
    have hcard := Fintype.card_congr ea
    simp only [Fintype.card_prod, Fintype.card_coe] at hcard
    have hpos : 0 < Fintype.card W := by
      by_contra h0
      have h0' : Fintype.card W = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero] at hcard
      have : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos; omega
    exact_mod_cast hpos
  have hperm_eq : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2 =
      ((Fa.card : ℝ) * (Fb.card : ℝ)) * ((Fintype.card W : ℝ) ^ 2) := by
    have ha : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Fa.card : ℝ) * (Fintype.card W : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr ea)
    have hb : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Fb.card : ℝ) * (Fintype.card W : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr eb)
    nlinarith
  let changedSlots (wa wb : W) : Finset (Fin (n / 2)) :=
    Finset.univ.filter fun t : Fin (n / 2) ↦
      m ≤ t.1 ∧
        ((∃ i : Fin k, wa.1 i = ⟨2 * t.1, by omega⟩ ∨ wa.1 i = ⟨2 * t.1 + 1, by omega⟩) ∨
         (∃ i : Fin k, wb.1 i = ⟨2 * t.1, by omega⟩ ∨ wb.1 i = ⟨2 * t.1 + 1, by omega⟩))
  have hchanged_card : ∀ wa wb : W, (changedSlots wa wb).card ≤ 4 * m := by
    intro wa wb
    let toSlot (x : Fin n) : Finset (Fin (n / 2)) :=
      if h : x.1 / 2 < n / 2 then {⟨x.1 / 2, h⟩} else ∅
    have hmem_toSlot : ∀ (x : Fin n) (t : Fin (n / 2)),
        (x = ⟨2 * t.1, by omega⟩ ∨ x = ⟨2 * t.1 + 1, by omega⟩) → t ∈ toSlot x := by
      intro x t hx
      have hxv : x.1 = 2 * t.1 ∨ x.1 = 2 * t.1 + 1 :=
        hx.imp (fun h ↦ congrArg Fin.val h) (fun h ↦ congrArg Fin.val h)
      have hlt : x.1 / 2 < n / 2 := by rcases hxv with h | h <;> omega
      simp only [toSlot, hlt, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp; rcases hxv with h | h <;> omega)
    have hsub : changedSlots wa wb ⊆
        (Finset.univ.biUnion fun i : Fin k ↦ toSlot (wa.1 i)) ∪
        (Finset.univ.biUnion fun i : Fin k ↦ toSlot (wb.1 i)) := by
      intro t ht
      obtain ⟨_, _, hcase⟩ := Finset.mem_filter.mp ht
      rw [Finset.mem_union]
      rcases hcase with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem_toSlot (wa.1 i) t hi⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem_toSlot (wb.1 i) t hi⟩)
    have hle1 : ∀ w : W,
        (Finset.univ.biUnion fun i : Fin k ↦ toSlot (w.1 i)).card ≤ k := fun w ↦ by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ i : Fin k, (toSlot (w.1 i)).card ≤ ∑ _i : Fin k, 1 :=
            Finset.sum_le_sum fun i _ ↦ by dsimp only [toSlot]; split_ifs <;> simp
        _ = k := by simp
    calc (changedSlots wa wb).card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ k + k := Nat.add_le_add (hle1 wa) (hle1 wb)
      _ = 4 * m := by dsimp [k]; omega
  have hpt : ∀ (a' : {a // a ∈ Fa}) (b' : {b // b ∈ Fb}) (wa wb : W),
      (if C < (squareSystem a'.1 b'.1 ∩ R').card then (1 : ℝ) else 0) ≤
        (if C < (squareSystem (ea.symm (a', wa)) (eb.symm (b', wb)) ∩ R).card then 1 else 0) +
          ∑ t ∈ changedSlots wa wb,
            if pairSlot a'.1 b'.1 t ∈ R then (1 : ℝ) else 0 := by
    intro a' b' wa wb
    by_cases hbad : C < (squareSystem a'.1 b'.1 ∩ R').card
    · simp only [hbad, ↓reduceIte]
      by_cases horig : C < (squareSystem (ea.symm (a', wa)) (eb.symm (b', wb)) ∩ R).card
      · simp only [horig, ↓reduceIte]
        have hnn : 0 ≤ ∑ t ∈ changedSlots wa wb,
            if pairSlot a'.1 b'.1 t ∈ R then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        linarith
      · simp only [horig, ↓reduceIte, zero_add]
        have hex : ∃ t ∈ changedSlots wa wb, pairSlot a'.1 b'.1 t ∈ R := by
          by_contra hnone; push Not at hnone
          have hsub : squareSystem a'.1 b'.1 ∩ R' ⊆
              squareSystem (ea.symm (a', wa)) (eb.symm (b', wb)) ∩ R := by
            intro σ hσ
            obtain ⟨hsys, hmem'⟩ := Finset.mem_inter.mp hσ
            obtain ⟨t, rfl⟩ := mem_squareSystem_iff.mp hsys
            have htm : m ≤ t.1 := by
              by_contra hlt; exact hskip a'.1 a'.2 b'.1 b'.2 t (by omega) hmem'
            have hnot_cond :
                ¬ ((∃ i : Fin k, wa.1 i = ⟨2 * t.1, by omega⟩ ∨
                    wa.1 i = ⟨2 * t.1 + 1, by omega⟩) ∨
                   (∃ i : Fin k, wb.1 i = ⟨2 * t.1, by omega⟩ ∨
                    wb.1 i = ⟨2 * t.1 + 1, by omega⟩)) := fun hc ↦
              hnone t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htm, hc⟩) (hR' hmem')
            push Not at hnot_cond; obtain ⟨hwa, hwb⟩ := hnot_cond
            have ha_ev : a'.1 ⟨2 * t.1, by omega⟩ = (ea.symm (a', wa)) ⟨2 * t.1, by omega⟩ := by
              have h := hea (ea.symm (a', wa)) ⟨2 * t.1, by omega⟩ (by dsimp [k]; omega)
                (fun i ↦ by rw [ea.apply_symm_apply]; exact (hwa i).1)
              rwa [ea.apply_symm_apply] at h
            have ha_od : a'.1 ⟨2 * t.1 + 1, by omega⟩ =
                (ea.symm (a', wa)) ⟨2 * t.1 + 1, by omega⟩ := by
              have h := hea (ea.symm (a', wa)) ⟨2 * t.1 + 1, by omega⟩ (by dsimp [k]; omega)
                (fun i ↦ by rw [ea.apply_symm_apply]; exact (hwa i).2)
              rwa [ea.apply_symm_apply] at h
            have hb_ev : b'.1 ⟨2 * t.1, by omega⟩ = (eb.symm (b', wb)) ⟨2 * t.1, by omega⟩ := by
              have h := heb (eb.symm (b', wb)) ⟨2 * t.1, by omega⟩ (by dsimp [k]; omega)
                (fun i ↦ by rw [eb.apply_symm_apply]; exact (hwb i).1)
              rwa [eb.apply_symm_apply] at h
            have hb_od : b'.1 ⟨2 * t.1 + 1, by omega⟩ =
                (eb.symm (b', wb)) ⟨2 * t.1 + 1, by omega⟩ := by
              have h := heb (eb.symm (b', wb)) ⟨2 * t.1 + 1, by omega⟩ (by dsimp [k]; omega)
                (fun i ↦ by rw [eb.apply_symm_apply]; exact (hwb i).2)
              rwa [eb.apply_symm_apply] at h
            refine Finset.mem_inter.mpr ⟨mem_squareSystem_iff.mpr ⟨t, ?_⟩, hR' hmem'⟩
            simp only [pairSlot_def, ha_ev, ha_od, hb_ev, hb_od]
          exact horig (lt_of_lt_of_le hbad (Finset.card_le_card hsub))
        obtain ⟨t₀, ht₀, hmem₀⟩ := hex
        exact (by simp [hmem₀] : (1 : ℝ) = if pairSlot a'.1 b'.1 t₀ ∈ R then 1 else 0).trans_le
          (Finset.single_le_sum (f := fun t ↦ if pairSlot a'.1 b'.1 t ∈ R then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) ht₀)
    · simp only [hbad, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ if C < (squareSystem (ea.symm (a', wa)) (eb.symm (b', wb)) ∩ R).card
          then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ ∑ t ∈ changedSlots wa wb,
          if pairSlot a'.1 b'.1 t ∈ R then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      linarith
  have hsum_all :
      (∑ wa : W, ∑ wb : W, ∑ a' : {a // a ∈ Fa}, ∑ b' : {b // b ∈ Fb},
          if C < (squareSystem a'.1 b'.1 ∩ R').card then (1 : ℝ) else 0) ≤
        (∑ wa : W, ∑ wb : W, ∑ a' : {a // a ∈ Fa}, ∑ b' : {b // b ∈ Fb},
          if C < (squareSystem (ea.symm (a', wa)) (eb.symm (b', wb)) ∩ R).card then 1 else 0) +
        (∑ wa : W, ∑ wb : W, ∑ a' : {a // a ∈ Fa}, ∑ b' : {b // b ∈ Fb},
          ∑ t ∈ changedSlots wa wb, if pairSlot a'.1 b'.1 t ∈ R then (1 : ℝ) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun wa _ ↦ Finset.sum_le_sum fun wb _ ↦
      Finset.sum_le_sum fun a' _ ↦ Finset.sum_le_sum fun b' _ ↦ hpt a' b' wa wb
  have hlhs :
      (∑ wa : W, ∑ wb : W, ∑ a' : {a // a ∈ Fa}, ∑ b' : {b // b ∈ Fb},
          if C < (squareSystem a'.1 b'.1 ∩ R').card then (1 : ℝ) else 0) =
        ((Fintype.card W : ℝ) ^ 2) *
          (∑ a ∈ Fa, ∑ b ∈ Fb, if C < (squareSystem a b ∩ R').card then (1 : ℝ) else 0) := by
    have hinner :
        (∑ a' : {a // a ∈ Fa}, ∑ b' : {b // b ∈ Fb},
            if C < (squareSystem a'.1 b'.1 ∩ R').card then (1 : ℝ) else 0) =
          ∑ a ∈ Fa, ∑ b ∈ Fb, if C < (squareSystem a b ∩ R').card then (1 : ℝ) else 0 := by
      rw [Finset.sum_coe_sort Fa (fun a ↦ ∑ b' : {b // b ∈ Fb},
        if C < (squareSystem a b'.1 ∩ R').card then (1 : ℝ) else 0)]
      exact Finset.sum_congr rfl fun a _ ↦
        Finset.sum_coe_sort Fb (fun b ↦ if C < (squareSystem a b ∩ R').card then (1 : ℝ) else 0)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hrhs1 :
      (∑ wa : W, ∑ wb : W, ∑ a' : {a // a ∈ Fa}, ∑ b' : {b // b ∈ Fb},
          if C < (squareSystem (ea.symm (a', wa)) (eb.symm (b', wb)) ∩ R).card
            then 1 else 0) =
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2) *
          symProb₂ (fun a b ↦ C < (squareSystem a b ∩ R).card) := by
    rw [symProb₂_def, symExpect₂_eq_sum_div]
    have hden : ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    rw [mul_div_cancel₀ _ hden]
    let eprod : (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ≃
        (({a // a ∈ Fa} × W) × ({b // b ∈ Fb} × W)) :=
      Equiv.prodCongr ea eb
    have h1 :
        (∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            by classical exact if C < (squareSystem p.1 p.2 ∩ R).card then (1 : ℝ) else 0) =
          ∑ q : ({a // a ∈ Fa} × W) × ({b // b ∈ Fb} × W),
            if C < (squareSystem (ea.symm q.1) (eb.symm q.2) ∩ R).card then (1 : ℝ) else 0 := by
      refine (Fintype.sum_equiv eprod.symm
        (fun q ↦ if C < (squareSystem (ea.symm q.1) (eb.symm q.2) ∩ R).card
          then (1 : ℝ) else 0)
        (fun p ↦ by
          classical exact if C < (squareSystem p.1 p.2 ∩ R).card then (1 : ℝ) else 0)
        (fun q ↦ by
          dsimp only [eprod, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
          by_cases h : C < (squareSystem (ea.symm q.1) (eb.symm q.2) ∩ R).card <;>
            simp [h])).symm
    have hswap4 :
        (∑ wa : W, ∑ wb : W, ∑ a' : {a // a ∈ Fa}, ∑ b' : {b // b ∈ Fb},
            if C < (squareSystem (ea.symm (a', wa)) (eb.symm (b', wb)) ∩ R).card
              then (1 : ℝ) else 0) =
          ∑ q : ({a // a ∈ Fa} × W) × ({b // b ∈ Fb} × W),
            if C < (squareSystem (ea.symm q.1) (eb.symm q.2) ∩ R).card then (1 : ℝ) else 0 := by
      simp only [Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext wb; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun wa _ ↦ ?_
      rw [Finset.sum_comm]
    refine hswap4.trans (h1.symm.trans (Finset.sum_congr (by convert rfl) fun p _ ↦ ?_))
    by_cases h : C < (squareSystem p.1 p.2 ∩ R).card <;> simp [h]
  have hrhs2 :
      (∑ wa : W, ∑ wb : W, ∑ a' : {a // a ∈ Fa}, ∑ b' : {b // b ∈ Fb},
          ∑ t ∈ changedSlots wa wb, if pairSlot a'.1 b'.1 t ∈ R then (1 : ℝ) else 0) ≤
        ((Fintype.card W : ℝ) ^ 2) * ((Fa.card : ℝ) * (Fb.card : ℝ)) *
          ((4 * (m : ℝ)) * ((R.card : ℝ) / ((Nat.choose (n - 2 * m) 2 : ℝ) ^ 2))) := by
    have hfix_w : ∀ wa wb : W,
        (∑ a' : {a // a ∈ Fa}, ∑ b' : {b // b ∈ Fb},
            ∑ t ∈ changedSlots wa wb, if pairSlot a'.1 b'.1 t ∈ R then (1 : ℝ) else 0) ≤
          ((Fa.card : ℝ) * (Fb.card : ℝ)) *
            ((4 * (m : ℝ)) * ((R.card : ℝ) / ((Nat.choose (n - 2 * m) 2 : ℝ) ^ 2))) := by
      intro wa wb
      have hswap :
          (∑ a' : {a // a ∈ Fa}, ∑ b' : {b // b ∈ Fb},
              ∑ t ∈ changedSlots wa wb, if pairSlot a'.1 b'.1 t ∈ R then (1 : ℝ) else 0) =
            ∑ t ∈ changedSlots wa wb,
              (((Fa ×ˢ Fb).filter fun p ↦ pairSlot p.1 p.2 t ∈ R).card : ℝ) := by
        rw [Finset.sum_coe_sort Fa (fun a ↦ ∑ b' : {b // b ∈ Fb},
          ∑ t ∈ changedSlots wa wb, if pairSlot a b'.1 t ∈ R then (1 : ℝ) else 0)]
        have hcoe : (∑ a ∈ Fa, ∑ b' : {b // b ∈ Fb},
            ∑ t ∈ changedSlots wa wb, if pairSlot a b'.1 t ∈ R then (1 : ℝ) else 0) =
            ∑ a ∈ Fa, ∑ b ∈ Fb,
              ∑ t ∈ changedSlots wa wb, if pairSlot a b t ∈ R then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun a _ ↦
            Finset.sum_coe_sort Fb (fun b ↦
              ∑ t ∈ changedSlots wa wb, if pairSlot a b t ∈ R then (1 : ℝ) else 0)
        rw [hcoe]
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases h : pairSlot a b t ∈ R <;> simp [h]
      rw [hswap]
      calc
        _ ≤ ∑ _t ∈ changedSlots wa wb,
              ((Fa.card : ℝ) * (Fb.card : ℝ) *
                ((R.card : ℝ) / ((Nat.choose (n - k) 2 : ℝ) ^ 2))) :=
          Finset.sum_le_sum fun t ht ↦
            card_fixPrefixSet_slot_hit_le (by omega) ga gb hga hgb t
              (by have := (Finset.mem_filter.mp ht).2.1; omega) R hR
        _ = ((changedSlots wa wb).card : ℝ) *
              ((Fa.card : ℝ) * (Fb.card : ℝ) *
                ((R.card : ℝ) / ((Nat.choose (n - 2 * m) 2 : ℝ) ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (m : ℝ)) *
              ((Fa.card : ℝ) * (Fb.card : ℝ) *
                ((R.card : ℝ) / ((Nat.choose (n - 2 * m) 2 : ℝ) ^ 2))) := by
          have hnn : 0 ≤ (Fa.card : ℝ) * (Fb.card : ℝ) *
              ((R.card : ℝ) / ((Nat.choose (n - 2 * m) 2 : ℝ) ^ 2)) := by positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hchanged_card wa wb) hnn
        _ = _ := by ring
    calc
      _ ≤ ∑ _wa : W, ∑ _wb : W,
            ((Fa.card : ℝ) * (Fb.card : ℝ)) *
              ((4 * (m : ℝ)) * ((R.card : ℝ) / ((Nat.choose (n - 2 * m) 2 : ℝ) ^ 2))) :=
        Finset.sum_le_sum fun wa _ ↦ Finset.sum_le_sum fun wb _ ↦ hfix_w wa wb
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hlhs, hrhs1, hperm_eq] at hsum_all
  have hcomb :
      ((Fintype.card W : ℝ) ^ 2) *
          (∑ a ∈ Fa, ∑ b ∈ Fb, if C < (squareSystem a b ∩ R').card then (1 : ℝ) else 0) ≤
        ((Fintype.card W : ℝ) ^ 2) * (((Fa.card : ℝ) * (Fb.card : ℝ)) *
          (symProb₂ (fun a b ↦ C < (squareSystem a b ∩ R).card) +
            (4 * (m : ℝ)) * ((R.card : ℝ) / ((Nat.choose (n - 2 * m) 2 : ℝ) ^ 2)))) := by
    linarith
  have hden_pos : (0 : ℝ) < (Fa.card : ℝ) * (Fb.card : ℝ) := mul_pos hFa_pos hFb_pos
  have hW2_pos : (0 : ℝ) < (Fintype.card W : ℝ) ^ 2 := sq_pos_of_pos hW_pos
  have hdiv := le_of_mul_le_mul_left hcomb hW2_pos
  change (∑ a ∈ Fa, ∑ b ∈ Fb, if C < (squareSystem a b ∩ R').card then (1 : ℝ) else 0) /
    ((Fa.card : ℝ) * (Fb.card : ℝ)) ≤ _
  rw [div_le_iff₀ hden_pos]
  linarith

private lemma symCondProb₂_eq_of_squareSystem_equiv {n : ℕ}
    {I : Type*} [Finite I] [Nonempty I]
    {Fa Fb : Finset (Equiv.Perm (Fin n))}
    {Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop}
    (e : {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Q p.1 p.2} ≃
      I × ({a // a ∈ Fa} × {b // b ∈ Fb}))
    (he : ∀ p : {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Q p.1 p.2},
      squareSystem p.1.1 p.1.2 = squareSystem (e p).2.1.1 (e p).2.2.1)
    (Φ : Finset (Finset (Fin n) × Finset (Fin n)) → Prop) [DecidablePred Φ] :
    symCondProb₂ (fun a b ↦ Φ (squareSystem a b)) Q =
      (∑ a ∈ Fa, ∑ b ∈ Fb, if Φ (squareSystem a b) then (1 : ℝ) else 0) /
        ((Fa.card : ℝ) * (Fb.card : ℝ)) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  rw [symCondProb₂_def, symProb₂_eq_card_div, symProb₂_eq_card_div]
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  rw [div_div_div_cancel_right₀ hP_pos.ne']
  have hden_card :
      ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          Q p.1 p.2).card : ℝ) =
        (Fintype.card I : ℝ) * ((Fa.card : ℝ) * (Fb.card : ℝ)) := by
    have hnat : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
        Q p.1 p.2).card = Fintype.card I * (Fa.card * Fb.card) := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_coe]
    exact_mod_cast hnat
  have hnum_card :
      ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          Φ (squareSystem p.1 p.2) ∧ Q p.1 p.2).card : ℝ) =
        (Fintype.card I : ℝ) *
          (∑ a ∈ Fa, ∑ b ∈ Fb, if Φ (squareSystem a b) then (1 : ℝ) else 0) := by
    have h1 :
        ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
            Φ (squareSystem p.1 p.2) ∧ Q p.1 p.2).card : ℝ) =
          ∑ p : {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Q p.1 p.2},
            if Φ (squareSystem p.1.1 p.1.2) then (1 : ℝ) else 0 := by
      symm
      let S := Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ Q p.1 p.2
      have hsub : (∑ p : {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Q p.1 p.2},
            if Φ (squareSystem p.1.1 p.1.2) then (1 : ℝ) else 0) =
          ∑ p ∈ S, if Φ (squareSystem p.1 p.2) then (1 : ℝ) else 0 := by
        rw [← Finset.sum_coe_sort S (fun p ↦ if Φ (squareSystem p.1 p.2) then (1 : ℝ) else 0)]
        exact Fintype.sum_equiv
          (Equiv.subtypeEquivRight fun p ↦ by simp [S]) _ _ fun _ ↦ rfl
      rw [hsub, Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hq : Q p.1 p.2 <;> by_cases hφ : Φ (squareSystem p.1 p.2) <;> simp [hq, hφ]
    rw [h1]
    have h2 := Fintype.sum_equiv e
      (fun p ↦ if Φ (squareSystem p.1.1 p.1.2) then (1 : ℝ) else 0)
      (fun q ↦ if Φ (squareSystem q.2.1.1 q.2.2.1) then (1 : ℝ) else 0)
      (fun p ↦ by rw [he p])
    rw [h2, Fintype.sum_prod_type]
    have hconst :
        (∑ _i : I, ∑ y : {a // a ∈ Fa} × {b // b ∈ Fb},
            if Φ (squareSystem y.1.1 y.2.1) then (1 : ℝ) else 0) =
          (Fintype.card I : ℝ) *
            ∑ y : {a // a ∈ Fa} × {b // b ∈ Fb},
              if Φ (squareSystem y.1.1 y.2.1) then (1 : ℝ) else 0 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hconst]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_coe_sort Fa
      (fun a ↦ ∑ b' : {b // b ∈ Fb}, if Φ (squareSystem a b'.1) then (1 : ℝ) else 0)]
    exact Finset.sum_congr rfl fun a _ ↦
      Finset.sum_coe_sort Fb (fun b ↦ if Φ (squareSystem a b) then (1 : ℝ) else 0)
  rw [hnum_card, hden_card]
  have hI_pos : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_mul_left _ _ hI_pos

private def mSquareOf {n m : ℕ} (ga gb : Fin (2 * m) → Fin n) (j : Fin m) :
    Finset (Fin n) × Finset (Fin n) :=
  ({ga ⟨2 * j.1, by omega⟩, ga ⟨2 * j.1 + 1, by omega⟩},
   {gb ⟨2 * j.1, by omega⟩, gb ⟨2 * j.1 + 1, by omega⟩})

private lemma exists_mSquaresEquiv {n m : ℕ} (hm : 2 * m ≤ n)
    (ga gb : Fin (2 * m) → Fin n) (hga : Function.Injective ga) (hgb : Function.Injective gb) :
    ∃ e : {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
            ∀ j : Fin m, mSquareOf ga gb j ∈ squareSystem p.1 p.2} ≃
          ((Fin m ↪ Fin (n / 2)) × (Fin m → Bool) × (Fin m → Bool)) ×
            ({a // a ∈ fixPrefixSet hm ga} × {b // b ∈ fixPrefixSet hm gb}),
      ∀ p, squareSystem p.1.1 p.1.2 = squareSystem (e p).2.1.1 (e p).2.2.1 := by
  classical
  have hm_half : m ≤ n / 2 := by omega
  let slotPerm (t : Fin m ↪ Fin (n / 2)) : Equiv.Perm (Fin (n / 2)) :=
    Classical.choose (Finset.card_pos.mp
      (by rw [card_fixPrefixSet hm_half t t.injective]; exact Nat.factorial_pos _))
  have hsp : ∀ (t : Fin m ↪ Fin (n / 2)) (j : Fin m),
      slotPerm t ⟨j.1, by omega⟩ = t j := fun t j ↦
    mem_fixPrefixSet_iff.mp (Classical.choose_spec (Finset.card_pos.mp
      (by rw [card_fixPrefixSet hm_half t t.injective]; exact Nat.factorial_pos _))) j
  let flipM (s : Fin m → Bool) : Equiv.Perm (Fin n) :=
    flipSlot (fun u ↦ if h : u.1 < m then !s ⟨u.1, h⟩ else true)
  have hfl_ev : ∀ (s : Fin m → Bool) (j : Fin m),
      flipM s ⟨2 * j.1, by omega⟩ =
        if s j then ⟨2 * j.1 + 1, by omega⟩ else ⟨2 * j.1, by omega⟩ := fun s j ↦ by
    have h := pairSwapPerm_apply_even n
      (fun u : Fin (n / 2) ↦ if h : u.1 < m then !s ⟨u.1, h⟩ else true) ⟨j.1, by omega⟩
    cases hj : s j <;> simpa [flipM, flipSlot_def, j.2, hj] using h
  have hfl_od : ∀ (s : Fin m → Bool) (j : Fin m),
      flipM s ⟨2 * j.1 + 1, by omega⟩ =
        if s j then ⟨2 * j.1, by omega⟩ else ⟨2 * j.1 + 1, by omega⟩ := fun s j ↦ by
    have h := pairSwapPerm_apply_odd n
      (fun u : Fin (n / 2) ↦ if h : u.1 < m then !s ⟨u.1, h⟩ else true) ⟨j.1, by omega⟩
    cases hj : s j <;> simpa [flipM, flipSlot_def, j.2, hj] using h
  let fwd :
      ((Fin m ↪ Fin (n / 2)) × (Fin m → Bool) × (Fin m → Bool)) ×
          ({a // a ∈ fixPrefixSet hm ga} × {b // b ∈ fixPrefixSet hm gb}) →
        {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
          ∀ j : Fin m, mSquareOf ga gb j ∈ squareSystem p.1 p.2} :=
    fun ⟨⟨t, sa, sb⟩, ⟨a', b'⟩⟩ ↦
      let a := (liftSlotPerm (slotPerm t).symm).trans ((flipM sa).trans a'.1)
      let b := (liftSlotPerm (slotPerm t).symm).trans ((flipM sb).trans b'.1)
      ⟨(a, b), fun j ↦ by
        rw [mem_squareSystem_iff]; refine ⟨t j, ?_⟩
        rw [pairSlot_liftSlotPerm, (slotPerm t).symm_apply_eq.mpr (hsp t j).symm, pairSlot_flipSlot]
        have ha0 := mem_fixPrefixSet_iff.mp a'.2 ⟨2 * j.1, by omega⟩
        have ha1 := mem_fixPrefixSet_iff.mp a'.2 ⟨2 * j.1 + 1, by omega⟩
        have hb0 := mem_fixPrefixSet_iff.mp b'.2 ⟨2 * j.1, by omega⟩
        have hb1 := mem_fixPrefixSet_iff.mp b'.2 ⟨2 * j.1 + 1, by omega⟩
        simp [pairSlot_def, mSquareOf, ha0, ha1, hb0, hb1]⟩
  have hfwd_sys : ∀ x, squareSystem (fwd x).1.1 (fwd x).1.2 = squareSystem x.2.1.1 x.2.2.1 :=
    fun ⟨⟨t, sa, sb⟩, ⟨a', b'⟩⟩ ↦ by
      dsimp only [fwd]; rw [squareSystem_liftSlotPerm, squareSystem_flipSlot]
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · rintro ⟨⟨t₁, sa₁, sb₁⟩, ⟨a₁, b₁⟩⟩ ⟨⟨t₂, sa₂, sb₂⟩, ⟨a₂, b₂⟩⟩ heq
      have ha_eq : (liftSlotPerm (slotPerm t₁).symm).trans ((flipM sa₁).trans a₁.1) =
          (liftSlotPerm (slotPerm t₂).symm).trans ((flipM sa₂).trans a₂.1) :=
        congrArg (fun p ↦ p.1.1) heq
      have hb_eq : (liftSlotPerm (slotPerm t₁).symm).trans ((flipM sb₁).trans b₁.1) =
          (liftSlotPerm (slotPerm t₂).symm).trans ((flipM sb₂).trans b₂.1) :=
        congrArg (fun p ↦ p.1.2) heq
      have ht : t₁ = t₂ := DFunLike.ext _ _ fun j ↦ by
        have hs1 : pairSlot (fwd ((t₁, sa₁, sb₁), (a₁, b₁))).1.1
            (fwd ((t₁, sa₁, sb₁), (a₁, b₁))).1.2 (t₁ j) = mSquareOf ga gb j := by
          dsimp only [fwd]
          rw [pairSlot_liftSlotPerm, (slotPerm t₁).symm_apply_eq.mpr (hsp t₁ j).symm,
            pairSlot_flipSlot]
          simp [pairSlot_def, mSquareOf, mem_fixPrefixSet_iff.mp a₁.2 ⟨2 * j.1, by omega⟩,
            mem_fixPrefixSet_iff.mp a₁.2 ⟨2 * j.1 + 1, by omega⟩,
            mem_fixPrefixSet_iff.mp b₁.2 ⟨2 * j.1, by omega⟩,
            mem_fixPrefixSet_iff.mp b₁.2 ⟨2 * j.1 + 1, by omega⟩]
        have hs2 : pairSlot (fwd ((t₂, sa₂, sb₂), (a₂, b₂))).1.1
            (fwd ((t₂, sa₂, sb₂), (a₂, b₂))).1.2 (t₂ j) = mSquareOf ga gb j := by
          dsimp only [fwd]
          rw [pairSlot_liftSlotPerm, (slotPerm t₂).symm_apply_eq.mpr (hsp t₂ j).symm,
            pairSlot_flipSlot]
          simp [pairSlot_def, mSquareOf, mem_fixPrefixSet_iff.mp a₂.2 ⟨2 * j.1, by omega⟩,
            mem_fixPrefixSet_iff.mp a₂.2 ⟨2 * j.1 + 1, by omega⟩,
            mem_fixPrefixSet_iff.mp b₂.2 ⟨2 * j.1, by omega⟩,
            mem_fixPrefixSet_iff.mp b₂.2 ⟨2 * j.1 + 1, by omega⟩]
        rw [← heq] at hs2
        exact pairSlot_injective _ _ (hs1.trans hs2.symm)
      subst ht
      have hlift_inv : ∀ k : Fin n,
          liftSlotPerm (slotPerm t₁).symm (liftSlotPerm (slotPerm t₁) k) = k := fun k ↦ by
        rw [← liftSlotPerm_symm]
        exact (liftSlotPerm (slotPerm t₁)).symm_apply_apply k
      have hfa : (flipM sa₁).trans a₁.1 = (flipM sa₂).trans a₂.1 := Equiv.ext fun k ↦ by
        simpa [hlift_inv] using
          congrArg (fun π : Equiv.Perm (Fin n) ↦ π (liftSlotPerm (slotPerm t₁) k)) ha_eq
      have hfb : (flipM sb₁).trans b₁.1 = (flipM sb₂).trans b₂.1 := Equiv.ext fun k ↦ by
        simpa [hlift_inv] using
          congrArg (fun π : Equiv.Perm (Fin n) ↦ π (liftSlotPerm (slotPerm t₁) k)) hb_eq
      have hsa : sa₁ = sa₂ := funext fun j ↦ by
        have h0 := congrArg (fun π : Equiv.Perm (Fin n) ↦ π ⟨2 * j.1, by omega⟩) hfa
        simp only [Equiv.trans_apply, hfl_ev] at h0
        have hne : ga ⟨2 * j.1, by omega⟩ ≠ ga ⟨2 * j.1 + 1, by omega⟩ :=
          hga.ne fun e ↦ by have := Fin.mk.inj e; omega
        cases h1 : sa₁ j <;> cases h2 : sa₂ j
        · rfl
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte,
            mem_fixPrefixSet_iff.mp a₁.2 ⟨2 * j.1, by omega⟩,
            mem_fixPrefixSet_iff.mp a₂.2 ⟨2 * j.1 + 1, by omega⟩] at h0
          exact absurd h0 hne
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte,
            mem_fixPrefixSet_iff.mp a₁.2 ⟨2 * j.1 + 1, by omega⟩,
            mem_fixPrefixSet_iff.mp a₂.2 ⟨2 * j.1, by omega⟩] at h0
          exact absurd h0.symm hne
        · rfl
      have hsb : sb₁ = sb₂ := funext fun j ↦ by
        have h0 := congrArg (fun π : Equiv.Perm (Fin n) ↦ π ⟨2 * j.1, by omega⟩) hfb
        simp only [Equiv.trans_apply, hfl_ev] at h0
        have hne : gb ⟨2 * j.1, by omega⟩ ≠ gb ⟨2 * j.1 + 1, by omega⟩ :=
          hgb.ne fun e ↦ by have := Fin.mk.inj e; omega
        cases h1 : sb₁ j <;> cases h2 : sb₂ j
        · rfl
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte,
            mem_fixPrefixSet_iff.mp b₁.2 ⟨2 * j.1, by omega⟩,
            mem_fixPrefixSet_iff.mp b₂.2 ⟨2 * j.1 + 1, by omega⟩] at h0
          exact absurd h0 hne
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte,
            mem_fixPrefixSet_iff.mp b₁.2 ⟨2 * j.1 + 1, by omega⟩,
            mem_fixPrefixSet_iff.mp b₂.2 ⟨2 * j.1, by omega⟩] at h0
          exact absurd h0.symm hne
        · rfl
      subst hsa hsb
      have hfl_invol : ∀ (s : Fin m → Bool) (k : Fin n), flipM s (flipM s k) = k := fun s k ↦ by
        simpa [flipM, flipSlot_symm] using (flipM s).apply_symm_apply k
      have ha12 : a₁ = a₂ := Subtype.ext (Equiv.ext fun k ↦ by
        simpa [hfl_invol] using congrArg (fun π : Equiv.Perm (Fin n) ↦ π (flipM sa₁ k)) hfa)
      have hb12 : b₁ = b₂ := Subtype.ext (Equiv.ext fun k ↦ by
        simpa [hfl_invol] using congrArg (fun π : Equiv.Perm (Fin n) ↦ π (flipM sb₁ k)) hfb)
      subst ha12 hb12; rfl
    · intro p
      let tf : Fin m → Fin (n / 2) := fun j ↦ Classical.choose (mem_squareSystem_iff.mp (p.2 j))
      have htf : ∀ j : Fin m, pairSlot p.1.1 p.1.2 (tf j) = mSquareOf ga gb j := fun j ↦
        Classical.choose_spec (mem_squareSystem_iff.mp (p.2 j))
      have htf_inj : Function.Injective tf := fun j₁ j₂ heq ↦ by
        have hsq := (htf j₁).symm.trans ((congrArg (pairSlot p.1.1 p.1.2) heq).trans (htf j₂))
        have hf1 := congrArg Prod.fst hsq
        have hmem := (Finset.ext_iff.mp hf1 (ga ⟨2 * j₁.1, by omega⟩)).mp (by simp [mSquareOf])
        simp only [mSquareOf, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> (have := Fin.mk.inj (hga h); exact Fin.ext (by omega))
      let t : Fin m ↪ Fin (n / 2) := ⟨tf, htf_inj⟩
      let sa : Fin m → Bool :=
        fun j ↦ decide (p.1.1 ⟨2 * (t j).1, by omega⟩ = ga ⟨2 * j.1 + 1, by omega⟩)
      let sb : Fin m → Bool :=
        fun j ↦ decide (p.1.2 ⟨2 * (t j).1, by omega⟩ = gb ⟨2 * j.1 + 1, by omega⟩)
      let a' : Equiv.Perm (Fin n) := (flipM sa).trans ((liftSlotPerm (slotPerm t)).trans p.1.1)
      let b' : Equiv.Perm (Fin n) := (flipM sb).trans ((liftSlotPerm (slotPerm t)).trans p.1.2)
      have hfix : ∀ (π : Equiv.Perm (Fin n)) (g : Fin (2 * m) → Fin n)
          (hg : Function.Injective g),
          (∀ j : Fin m,
            ({π ⟨2 * (t j).1, by omega⟩, π ⟨2 * (t j).1 + 1, by omega⟩} : Finset (Fin n)) =
              {g ⟨2 * j.1, by omega⟩, g ⟨2 * j.1 + 1, by omega⟩}) →
          (flipM fun j ↦ decide (π ⟨2 * (t j).1, by omega⟩ = g ⟨2 * j.1 + 1, by omega⟩)).trans
            ((liftSlotPerm (slotPerm t)).trans π) ∈ fixPrefixSet hm g := by
        intro π g hg hpair
        rw [mem_fixPrefixSet_iff]
        intro i
        let j : Fin m := ⟨i.1 / 2, by omega⟩
        have hne_g : g ⟨2 * j.1, by omega⟩ ≠ g ⟨2 * j.1 + 1, by omega⟩ :=
          hg.ne fun e ↦ by have := Fin.mk.inj e; omega
        have hne_π : π ⟨2 * (t j).1, by omega⟩ ≠ π ⟨2 * (t j).1 + 1, by omega⟩ :=
          π.injective.ne fun e ↦ by have := Fin.mk.inj e; omega
        have hm0 := (Finset.ext_iff.mp (hpair j) (π ⟨2 * (t j).1, by omega⟩)).mp (by simp)
        have hm1 := (Finset.ext_iff.mp (hpair j) (π ⟨2 * (t j).1 + 1, by omega⟩)).mp (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
        have hle : liftSlotPerm (slotPerm t) ⟨2 * j.1, by omega⟩ = ⟨2 * (t j).1, by omega⟩ := by
          simpa [hsp t j] using liftSlotPerm_even (slotPerm t) ⟨j.1, by omega⟩
        have hlo :
            liftSlotPerm (slotPerm t) ⟨2 * j.1 + 1, by omega⟩ = ⟨2 * (t j).1 + 1, by omega⟩ := by
          simpa [hsp t j] using liftSlotPerm_odd (slotPerm t) ⟨j.1, by omega⟩
        let s : Fin m → Bool :=
          fun u ↦ decide (π ⟨2 * (t u).1, by omega⟩ = g ⟨2 * u.1 + 1, by omega⟩)
        rcases Nat.mod_two_eq_zero_or_one i.1 with hmod | hmod
        · have hi_eq : (⟨i.1, by omega⟩ : Fin n) = ⟨2 * j.1, by omega⟩ :=
            Fin.ext (by dsimp [j]; omega)
          have hg_eq : g i = g ⟨2 * j.1, by omega⟩ :=
            congrArg g (Fin.ext (by dsimp [j]; omega))
          rw [hi_eq, hg_eq, Equiv.trans_apply, Equiv.trans_apply, hfl_ev s j]
          rcases hm0 with h | h
          · have hd : s j = false := by simp [s, h, hne_g]
            simp [hd, hle, h]
          · have hd : s j = true := by simp [s, h]
            have h1' := hm1.resolve_right fun e ↦ hne_π (h.trans e.symm)
            simp [hd, hlo, h1']
        · have hi_eq : (⟨i.1, by omega⟩ : Fin n) = ⟨2 * j.1 + 1, by omega⟩ :=
            Fin.ext (by dsimp [j]; omega)
          have hg_eq : g i = g ⟨2 * j.1 + 1, by omega⟩ :=
            congrArg g (Fin.ext (by dsimp [j]; omega))
          rw [hi_eq, hg_eq, Equiv.trans_apply, Equiv.trans_apply, hfl_od s j]
          rcases hm0 with h | h
          · have hd : s j = false := by simp [s, h, hne_g]
            have h1' := hm1.resolve_left fun e ↦ hne_π (h.trans e.symm)
            simp [hd, hlo, h1']
          · have hd : s j = true := by simp [s, h]
            simp [hd, hle, h]
      refine ⟨((t, sa, sb),
        (⟨a', hfix p.1.1 ga hga fun j ↦ by
            have h := congrArg Prod.fst (htf j); rwa [pairSlot_def] at h⟩,
         ⟨b', hfix p.1.2 gb hgb fun j ↦ by
            have h := congrArg Prod.snd (htf j); rwa [pairSlot_def] at h⟩)), ?_⟩
      have hfl_invol : ∀ (s : Fin m → Bool) (x : Fin n), flipM s (flipM s x) = x :=
        fun s x ↦ by simpa [flipM, flipSlot_symm] using (flipM s).apply_symm_apply x
      have hlift_rinv : ∀ k : Fin n,
          liftSlotPerm (slotPerm t) (liftSlotPerm (slotPerm t).symm k) = k := fun k ↦ by
        rw [← liftSlotPerm_symm]
        exact (liftSlotPerm (slotPerm t)).apply_symm_apply k
      apply Subtype.ext; apply Prod.ext <;> refine Equiv.ext fun k ↦ ?_
      · dsimp only [fwd, a']
        rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
          hfl_invol, hlift_rinv]
      · dsimp only [fwd, b']
        rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
          hfl_invol, hlift_rinv]
  let e := (Equiv.ofBijective fwd hfwd_bij).symm
  refine ⟨e, fun p ↦ ?_⟩
  have h1 := hfwd_sys (e p)
  have h2 : fwd (e p) = p := Equiv.ofBijective_apply_symm_apply fwd hfwd_bij p
  simpa [h2] using h1

private lemma card_fin1_emb (m : ℕ) : Fintype.card (Fin 1 ↪ Fin m) = m := by
  have e : (Fin 1 ↪ Fin m) ≃ Fin m :=
    { toFun := fun f ↦ f 0
      invFun := fun x ↦ ⟨fun _ ↦ x, fun i j _ ↦ Subsingleton.elim i j⟩
      left_inv := fun f ↦ DFunLike.ext _ _ fun i ↦ by rw [Subsingleton.elim i 0]; rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_fin2_emb (m : ℕ) : Fintype.card (Fin 2 ↪ Fin m) = m * (m - 1) := by
  have e : (Fin 2 ↪ Fin m) ≃ {p : Fin m × Fin m // p ∈ (Finset.univ : Finset (Fin m)).offDiag} :=
    { toFun := fun f ↦ ⟨(f 0, f 1), Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, f.injective.ne (by decide)⟩⟩
      invFun := fun p ↦ ⟨![p.1.1, p.1.2], fun i j hij ↦ by
        have hne : p.1.1 ≠ p.1.2 := (Finset.mem_offDiag.mp p.2).2.2
        fin_cases i <;> fin_cases j <;> simp_all⟩
      left_inv := fun f ↦ DFunLike.ext _ _ fun i ↦ by fin_cases i <;> rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl rfl) }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin]
  cases m with
  | zero => simp
  | succ k => simp [Nat.mul_succ]

/-- Exact probability that a random square system contains a given square $\sigma$:
$\lfloor n / 2 \rfloor / \binom{n}{2}^2$. -/
theorem symProb₂_mem_squareSystem {n : ℕ} (hn : 2 ≤ n)
    {σ : Finset (Fin n) × Finset (Fin n)} (hσ : σ ∈ allSquares n) :
    symProb₂ (fun a b ↦ σ ∈ squareSystem a b) =
      ((n / 2 : ℕ) : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2) := by
  classical
  obtain ⟨a₁, a₂, ha, ha_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp hσ).1
  obtain ⟨b₁, b₂, hb, hb_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp hσ).2
  have hσ_eq : σ = ({a₁, a₂}, {b₁, b₂}) := Prod.ext ha_eq hb_eq
  subst hσ_eq
  have hga : Function.Injective ![a₁, a₂] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hgb : Function.Injective ![b₁, b₂] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨e, _⟩ := exists_mSquaresEquiv (m := 1) (by omega) ![a₁, a₂] ![b₁, b₂] hga hgb
  rw [symProb₂_eq_card_div]
  have hcard :
      (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          ({a₁, a₂}, {b₁, b₂}) ∈ squareSystem p.1 p.2).card =
        (n / 2) * 4 * ((n - 2).factorial ^ 2) := by
    have hfilt : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
        ({a₁, a₂}, {b₁, b₂}) ∈ squareSystem p.1 p.2) =
        Finset.univ.filter fun p ↦
          ∀ j : Fin 1, mSquareOf ![a₁, a₂] ![b₁, b₂] j ∈ squareSystem p.1 p.2 := by
      ext ⟨a, b⟩; simp [mSquareOf]
    rw [hfilt, ← Fintype.card_subtype, Fintype.card_congr e]
    simp only [Fintype.card_prod, card_fin1_emb, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_coe,
      card_fixPrefixSet (by omega : 2 * 1 ≤ n) ![a₁, a₂] hga,
      card_fixPrefixSet (by omega : 2 * 1 ≤ n) ![b₁, b₂] hgb]
    ring
  rw [hcard, Fintype.card_perm, Fintype.card_fin]
  have hfac : (n.factorial : ℝ) = (2 * (Nat.choose n 2 : ℝ)) * ((n - 2).factorial : ℝ) := by
    exact_mod_cast factorial_eq_two_mul_choose_two n hn
  have hfac_pos : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_pos : (Nat.choose n 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  push_cast
  rw [hfac]
  field_simp [hfac_pos, hch_pos]
  ring

/-- Exact probability that a random square system contains two given compatible squares
$\sigma_1, \sigma_2$:
$\lfloor n / 2 \rfloor (\lfloor n / 2 \rfloor - 1) / (\binom{n}{2}^2 \binom{n - 2}{2}^2)$. -/
theorem symProb₂_mem_squareSystem_two {n : ℕ}
    {σ₁ σ₂ : Finset (Fin n) × Finset (Fin n)}
    (h₁ : σ₁ ∈ allSquares n) (h₂ : σ₂ ∈ allSquares n) (hc : SquaresCompatible σ₁ σ₂) :
    symProb₂ (fun a b ↦ σ₁ ∈ squareSystem a b ∧ σ₂ ∈ squareSystem a b) =
      (((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) - 1)) /
        (((Nat.choose n 2 : ℝ) ^ 2) * ((Nat.choose (n - 2) 2 : ℝ) ^ 2)) := by
  classical
  have hn : 4 ≤ n := by
    have hu : (σ₁.1 ∪ σ₂.1).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (σ₁.1 ∪ σ₂.1)
    rw [Finset.card_union_of_disjoint (squaresCompatible_iff.mp hc).1,
      (mem_allSquares_iff.mp h₁).1, (mem_allSquares_iff.mp h₂).1] at hu
    omega
  obtain ⟨a₁, a₂, _, ha1_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp h₁).1
  obtain ⟨b₁, b₂, _, hb1_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp h₁).2
  obtain ⟨a₃, a₄, _, ha2_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp h₂).1
  obtain ⟨b₃, b₄, _, hb2_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp h₂).2
  have hσ₁ : σ₁ = ({a₁, a₂}, {b₁, b₂}) := Prod.ext ha1_eq hb1_eq
  have hσ₂ : σ₂ = ({a₃, a₄}, {b₃, b₄}) := Prod.ext ha2_eq hb2_eq
  subst hσ₁ hσ₂
  have hda := Finset.disjoint_left.mp (squaresCompatible_iff.mp hc).1
  have hdb := Finset.disjoint_left.mp (squaresCompatible_iff.mp hc).2
  let ga : Fin (2 * 2) → Fin n := ![a₁, a₂, a₃, a₄]
  let gb : Fin (2 * 2) → Fin n := ![b₁, b₂, b₃, b₄]
  have hga : Function.Injective ga := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ga]
  have hgb : Function.Injective gb := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [gb]
  obtain ⟨e, _⟩ := exists_mSquaresEquiv (m := 2) (by omega) ga gb hga hgb
  have hm0 : mSquareOf ga gb 0 = ({a₁, a₂}, {b₁, b₂}) := rfl
  have hm1 : mSquareOf ga gb 1 = ({a₃, a₄}, {b₃, b₄}) := rfl
  rw [symProb₂_eq_card_div]
  have hcard :
      (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          ({a₁, a₂}, {b₁, b₂}) ∈ squareSystem p.1 p.2 ∧
          ({a₃, a₄}, {b₃, b₄}) ∈ squareSystem p.1 p.2).card =
        (n / 2) * (n / 2 - 1) * 16 * ((n - 4).factorial ^ 2) := by
    have hfilt : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
        ({a₁, a₂}, {b₁, b₂}) ∈ squareSystem p.1 p.2 ∧
        ({a₃, a₄}, {b₃, b₄}) ∈ squareSystem p.1 p.2) =
        Finset.univ.filter fun p ↦ ∀ j : Fin 2, mSquareOf ga gb j ∈ squareSystem p.1 p.2 := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_two,
        hm0, hm1]
    rw [hfilt, ← Fintype.card_subtype, Fintype.card_congr e]
    simp only [Fintype.card_prod, card_fin2_emb, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_coe,
      card_fixPrefixSet (by omega : 2 * 2 ≤ n) ga hga,
      card_fixPrefixSet (by omega : 2 * 2 ≤ n) gb hgb]
    ring
  rw [hcard, Fintype.card_perm, Fintype.card_fin]
  have hfac : (n.factorial : ℝ) =
      (4 * (Nat.choose n 2 : ℝ) * (Nat.choose (n - 2) 2 : ℝ)) * ((n - 4).factorial : ℝ) := by
    exact_mod_cast factorial_eq_four_mul_choose_two n hn
  have hfac_pos : ((n - 4).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch1 : (Nat.choose n 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch2 : (Nat.choose (n - 2) 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hsub1 : (((n / 2 - 1 : ℕ) : ℝ)) = ((n / 2 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n / 2), Nat.cast_one]
  push_cast
  rw [hsub1, hfac]
  field_simp [hfac_pos, hch1, hch2]
  ring

/-- **Section 3.2 Relative Density Lemma (`lem:L0-relative`)**: for $n \ge 2$, any collection
$R \subseteq \mathrm{allSquares}\,n$ of density $\rho = |R| / \binom{n}{2}^2$, and any
$C \in \mathbb{N}$ with $\delta = \Pr_\Sigma[|\Sigma \cap R| > C]$, conditioning on a single
square $\sigma$ or two compatible squares $\sigma_1, \sigma_2$ increases the probability of
exceeding $C$ remaining squares in $R$ by at most $K \rho$ for an absolute constant $K > 0$. -/
theorem lem_l0_relative :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) (_hn : 2 ≤ n) (R : Finset (Finset (Fin n) × Finset (Fin n)))
        (_hR : R ⊆ allSquares n) (C : ℕ),
        let ρ : ℝ := (R.card : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2)
        let δ : ℝ := symProb₂ (fun a b ↦ C < (squareSystem a b ∩ R).card)
        (∀ σ ∈ allSquares n,
          symCondProb₂ (fun a b ↦ C < (squareSystem a b ∩ R.erase σ).card)
            (fun a b ↦ σ ∈ squareSystem a b) ≤ δ + K * ρ) ∧
        (∀ σ₁ ∈ allSquares n, ∀ σ₂ ∈ allSquares n, SquaresCompatible σ₁ σ₂ →
          symCondProb₂ (fun a b ↦ C < (squareSystem a b ∩ ((R.erase σ₁).erase σ₂)).card)
            (fun a b ↦ σ₁ ∈ squareSystem a b ∧ σ₂ ∈ squareSystem a b) ≤ δ + K * ρ) := by
  classical
  refine ⟨1800, by norm_num, fun n hn R hR C ↦ ?_⟩
  dsimp only
  have hρ_nn : 0 ≤ (R.card : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2) := by positivity
  have hδ_nn : 0 ≤ symProb₂ (fun a b ↦ C < (squareSystem a b ∩ R).card) := symProb₂_nonneg _
  refine ⟨fun σ hσ ↦ ?_, fun σ₁ hσ₁ σ₂ hσ₂ hcompat ↦ ?_⟩
  · by_cases hn4 : n < 4
    · have hzero : symProb₂ (fun a b ↦
          C < (squareSystem a b ∩ R.erase σ).card ∧ σ ∈ squareSystem a b) = 0 := by
        rw [symProb₂_def]
        convert symExpect₂_const (n := n) (0 : ℝ) with a b
        have hf : ¬ (C < (squareSystem a b ∩ R.erase σ).card ∧ σ ∈ squareSystem a b) := by
          rintro ⟨hgt, hmem⟩
          have h1 : (squareSystem a b).card = 1 := by rw [card_squareSystem]; omega
          obtain ⟨τ, hτ⟩ := Finset.card_eq_one.mp h1
          have hσ_eq : σ = τ := Finset.mem_singleton.mp (hτ ▸ hmem)
          have hemp : squareSystem a b ∩ R.erase σ = ∅ := by
            rw [hτ, ← hσ_eq]; ext x; simp
          rw [hemp, Finset.card_empty] at hgt; omega
        convert ite_eq_right_iff.mpr fun h ↦ absurd h hf
      rw [symCondProb₂_def, hzero, zero_div]
      linarith
    · push Not at hn4
      obtain ⟨a₁, a₂, _, ha_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp hσ).1
      obtain ⟨b₁, b₂, _, hb_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp hσ).2
      have hσ_eq : σ = ({a₁, a₂}, {b₁, b₂}) := Prod.ext ha_eq hb_eq
      subst hσ_eq
      have hga : Function.Injective ![a₁, a₂] := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all
      have hgb : Function.Injective ![b₁, b₂] := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all
      obtain ⟨e, he⟩ := exists_mSquaresEquiv (m := 1) (by omega) ![a₁, a₂] ![b₁, b₂] hga hgb
      have hI : Nonempty ((Fin 1 ↪ Fin (n / 2)) × (Fin 1 → Bool) × (Fin 1 → Bool)) :=
        ⟨(⟨fun _ ↦ ⟨0, by omega⟩, fun i j _ ↦ Subsingleton.elim i j⟩,
          fun _ ↦ false, fun _ ↦ false)⟩
      have hq_eq : (fun a b : Equiv.Perm (Fin n) ↦ ({a₁, a₂}, {b₁, b₂}) ∈ squareSystem a b) =
          fun a b ↦ ∀ j : Fin 1, mSquareOf ![a₁, a₂] ![b₁, b₂] j ∈ squareSystem a b :=
        funext fun a ↦ funext fun b ↦ propext (by simp [mSquareOf])
      rw [hq_eq, symCondProb₂_eq_of_squareSystem_equiv e he
        (fun S ↦ C < (S ∩ R.erase ({a₁, a₂}, {b₁, b₂})).card)]
      have hskip : ∀ a ∈ fixPrefixSet (by omega : 2 * 1 ≤ n) ![a₁, a₂],
          ∀ b ∈ fixPrefixSet (by omega : 2 * 1 ≤ n) ![b₁, b₂],
          ∀ t : Fin (n / 2), t.1 < 1 → pairSlot a b t ∉ R.erase ({a₁, a₂}, {b₁, b₂}) := by
        intro a ha' b hb' t ht
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have ha0 : a ⟨0, by omega⟩ = a₁ := mem_fixPrefixSet_iff.mp ha' 0
        have ha1 : a ⟨1, by omega⟩ = a₂ := mem_fixPrefixSet_iff.mp ha' 1
        have hb0 : b ⟨0, by omega⟩ = b₁ := mem_fixPrefixSet_iff.mp hb' 0
        have hb1 : b ⟨1, by omega⟩ = b₂ := mem_fixPrefixSet_iff.mp hb' 1
        rw [ht0]; simp [pairSlot_def, ha0, ha1, hb0, hb1]
      have hbound := fixPrefix_coupling_bound (m := 1) (by omega) ![a₁, a₂] ![b₁, b₂] hga hgb
        R (R.erase ({a₁, a₂}, {b₁, b₂})) hR (Finset.erase_subset _ _) hskip C
      have hch_ratio := choose_two_le_six_mul n hn4
      have hch2_pos : (0 : ℝ) < (Nat.choose (n - 2) 2 : ℝ) ^ 2 := by
        have : (0 : ℝ) < (Nat.choose (n - 2) 2 : ℝ) := by
          exact_mod_cast Nat.choose_pos (show 2 ≤ n - 2 by omega)
        positivity
      have hch_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) ^ 2 := by
        have : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
          exact_mod_cast Nat.choose_pos (show 2 ≤ n by omega)
        positivity
      have hfrac : (R.card : ℝ) / ((Nat.choose (n - 2) 2 : ℝ) ^ 2) ≤
          36 * ((R.card : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hch2_pos hch_pos]
        have hsq : (Nat.choose n 2 : ℝ) ^ 2 ≤ 36 * (Nat.choose (n - 2) 2 : ℝ) ^ 2 := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) R.card]
      have hmul :
          (4 : ℝ) * ((1 : ℕ) : ℝ) * ((R.card : ℝ) / ((Nat.choose (n - 2 * 1) 2 : ℝ) ^ 2)) ≤
            1800 * ((R.card : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2)) := by
        rw [Nat.cast_one, mul_one, mul_one]; linarith
      exact hbound.trans (add_le_add le_rfl hmul)
  · have hn4 : 4 ≤ n := by
      have hu : (σ₁.1 ∪ σ₂.1).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (σ₁.1 ∪ σ₂.1)
      rw [Finset.card_union_of_disjoint (squaresCompatible_iff.mp hcompat).1,
        (mem_allSquares_iff.mp hσ₁).1, (mem_allSquares_iff.mp hσ₂).1] at hu
      omega
    by_cases hn6 : n < 6
    · have hzero : symProb₂ (fun a b ↦
          C < (squareSystem a b ∩ ((R.erase σ₁).erase σ₂)).card ∧
            (σ₁ ∈ squareSystem a b ∧ σ₂ ∈ squareSystem a b)) = 0 := by
        rw [symProb₂_def]
        convert symExpect₂_const (n := n) (0 : ℝ) with a b
        have hf : ¬ (C < (squareSystem a b ∩ ((R.erase σ₁).erase σ₂)).card ∧
            (σ₁ ∈ squareSystem a b ∧ σ₂ ∈ squareSystem a b)) := by
          rintro ⟨hgt, hmem1, hmem2⟩
          have hne : σ₁ ≠ σ₂ := hcompat.ne_of_mem hσ₁
          have hsub : ({σ₁, σ₂} : Finset _) ⊆ squareSystem a b := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hcard2 : (squareSystem a b).card = 2 := by rw [card_squareSystem]; omega
          have heq : squareSystem a b = {σ₁, σ₂} :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, Finset.card_pair hne])).symm
          have hemp : squareSystem a b ∩ ((R.erase σ₁).erase σ₂) = ∅ := by
            rw [heq]; ext x; simp
          rw [hemp, Finset.card_empty] at hgt; omega
        convert ite_eq_right_iff.mpr fun h ↦ absurd h hf
      rw [symCondProb₂_def, hzero, zero_div]
      linarith
    · push Not at hn6
      obtain ⟨a₁, a₂, _, ha1_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp hσ₁).1
      obtain ⟨b₁, b₂, _, hb1_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp hσ₁).2
      obtain ⟨a₃, a₄, _, ha2_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp hσ₂).1
      obtain ⟨b₃, b₄, _, hb2_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp hσ₂).2
      have hσ₁_eq : σ₁ = ({a₁, a₂}, {b₁, b₂}) := Prod.ext ha1_eq hb1_eq
      have hσ₂_eq : σ₂ = ({a₃, a₄}, {b₃, b₄}) := Prod.ext ha2_eq hb2_eq
      subst hσ₁_eq hσ₂_eq
      have hda := Finset.disjoint_left.mp (squaresCompatible_iff.mp hcompat).1
      have hdb := Finset.disjoint_left.mp (squaresCompatible_iff.mp hcompat).2
      let ga : Fin (2 * 2) → Fin n := ![a₁, a₂, a₃, a₄]
      let gb : Fin (2 * 2) → Fin n := ![b₁, b₂, b₃, b₄]
      have hga : Function.Injective ga := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [ga]
      have hgb : Function.Injective gb := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [gb]
      obtain ⟨e, he⟩ := exists_mSquaresEquiv (m := 2) (by omega) ga gb hga hgb
      have hI : Nonempty ((Fin 2 ↪ Fin (n / 2)) × (Fin 2 → Bool) × (Fin 2 → Bool)) :=
        ⟨(⟨fun i ↦ ⟨i.1, by omega⟩,
            fun i j h ↦ Fin.ext (congrArg (Fin.val : Fin (n / 2) → ℕ) h)⟩,
          fun _ ↦ false, fun _ ↦ false)⟩
      have hm0 : mSquareOf ga gb 0 = ({a₁, a₂}, {b₁, b₂}) := rfl
      have hm1 : mSquareOf ga gb 1 = ({a₃, a₄}, {b₃, b₄}) := rfl
      have hq_eq : (fun a b : Equiv.Perm (Fin n) ↦
          ({a₁, a₂}, {b₁, b₂}) ∈ squareSystem a b ∧ ({a₃, a₄}, {b₃, b₄}) ∈ squareSystem a b) =
          fun a b ↦ ∀ j : Fin 2, mSquareOf ga gb j ∈ squareSystem a b :=
        funext fun a ↦ funext fun b ↦ propext (by simp only [Fin.forall_fin_two, hm0, hm1])
      rw [hq_eq, symCondProb₂_eq_of_squareSystem_equiv e he
        (fun S ↦ C < (S ∩ ((R.erase ({a₁, a₂}, {b₁, b₂})).erase ({a₃, a₄}, {b₃, b₄}))).card)]
      have hskip : ∀ a ∈ fixPrefixSet (by omega : 2 * 2 ≤ n) ga,
          ∀ b ∈ fixPrefixSet (by omega : 2 * 2 ≤ n) gb,
          ∀ t : Fin (n / 2), t.1 < 2 →
            pairSlot a b t ∉ ((R.erase ({a₁, a₂}, {b₁, b₂})).erase ({a₃, a₄}, {b₃, b₄})) := by
        intro a ha' b hb' t ht
        rcases show t = ⟨0, by omega⟩ ∨ t = ⟨1, by omega⟩ by
            rcases show t.1 = 0 ∨ t.1 = 1 by omega with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          with ht0 | ht1
        · have ha0 : a ⟨0, by omega⟩ = a₁ := mem_fixPrefixSet_iff.mp ha' 0
          have ha1 : a ⟨1, by omega⟩ = a₂ := mem_fixPrefixSet_iff.mp ha' 1
          have hb0 : b ⟨0, by omega⟩ = b₁ := mem_fixPrefixSet_iff.mp hb' 0
          have hb1 : b ⟨1, by omega⟩ = b₂ := mem_fixPrefixSet_iff.mp hb' 1
          rw [ht0]; simp [pairSlot_def, ha0, ha1, hb0, hb1]
        · have ha2 : a ⟨2, by omega⟩ = a₃ := mem_fixPrefixSet_iff.mp ha' 2
          have ha3 : a ⟨3, by omega⟩ = a₄ := mem_fixPrefixSet_iff.mp ha' 3
          have hb2 : b ⟨2, by omega⟩ = b₃ := mem_fixPrefixSet_iff.mp hb' 2
          have hb3 : b ⟨3, by omega⟩ = b₄ := mem_fixPrefixSet_iff.mp hb' 3
          rw [ht1]; simp [pairSlot_def, ha2, ha3, hb2, hb3]
      have hbound := fixPrefix_coupling_bound (m := 2) (by omega) ga gb
        hga hgb R ((R.erase ({a₁, a₂}, {b₁, b₂})).erase ({a₃, a₄}, {b₃, b₄})) hR
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hskip C
      have hch_ratio := choose_two_le_fifteen_mul n hn6
      have hch4_pos : (0 : ℝ) < (Nat.choose (n - 4) 2 : ℝ) ^ 2 := by
        have : (0 : ℝ) < (Nat.choose (n - 4) 2 : ℝ) := by
          exact_mod_cast Nat.choose_pos (show 2 ≤ n - 4 by omega)
        positivity
      have hch_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) ^ 2 := by
        have : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
          exact_mod_cast Nat.choose_pos (show 2 ≤ n by omega)
        positivity
      have hfrac : (R.card : ℝ) / ((Nat.choose (n - 4) 2 : ℝ) ^ 2) ≤
          225 * ((R.card : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hch4_pos hch_pos]
        have hsq : (Nat.choose n 2 : ℝ) ^ 2 ≤ 225 * (Nat.choose (n - 4) 2 : ℝ) ^ 2 := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) R.card]
      have hmul :
          (4 : ℝ) * ((2 : ℕ) : ℝ) * ((R.card : ℝ) / ((Nat.choose (n - 2 * 2) 2 : ℝ) ^ 2)) ≤
            1800 * ((R.card : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2)) := by
        rw [show 2 * 2 = 4 by norm_num, Nat.cast_ofNat]; linarith
      exact hbound.trans (add_le_add le_rfl hmul)

end RelativeDensity

end Papers.arxiv_2107_07833
