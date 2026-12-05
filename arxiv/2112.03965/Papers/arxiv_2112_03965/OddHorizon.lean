module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Prachi Shah, "Lower bound
   on size of branch-and-bound trees for solving lot-sizing problem", arXiv:2112.03965,
   https://arxiv.org/abs/2112.03965. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03965.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Horizon Adversarial Family and Midpoint LP Relaxation Witness

This module formalizes the odd-horizon adversarial family $\mathcal{S}$ and midpoint LP relaxation
witness $(\hat{x}, \hat{y})$ from Section 2 of Dey and Shah (`arXiv:2112.03965`, lines 146–195).

## Main declarations

- `Papers.arxiv_2112_03965.oddSetupVec`, `Papers.arxiv_2112_03965.oddProdVec`,
  `Papers.arxiv_2112_03965.oddPlan`, `Papers.arxiv_2112_03965.adversarialSetOdd`,
  `Papers.arxiv_2112_03965.card_adversarialSetOdd`,
  `Papers.arxiv_2112_03965.oddPlan_mem_milpFeasibleSet`: adversarial MILP-feasible family of size
  `2 ^ ((n - 1) / 2)` for odd `n`.
- `Papers.arxiv_2112_03965.midpointOddProd`, `Papers.arxiv_2112_03965.midpointOddPlan`,
  `Papers.arxiv_2112_03965.midpointOddPlan_mem_lpRelaxSet`,
  `Papers.arxiv_2112_03965.milpObj_midpointOddPlan_lt_optVal`: midpoint LP relaxation witness
  for distinct `b₁ ≠ b₂`, achieving objective strictly below `optVal n`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2112.03965`):
- Odd-horizon adversarial family $\mathcal{S}$ (line 146): `oddSetupVec`, `oddProdVec`, `oddPlan`,
  `adversarialSetOdd`, `card_adversarialSetOdd`, `oddPlan_mem_milpFeasibleSet`.
- Midpoint LP solution $(\hat{x}, \hat{y})$ and cost bound (lines 150–194): `midpointOddProd`,
  `midpointOddPlan`, `midpointOddPlan_mem_lpRelaxSet`, `milpObj_midpointOddPlan_lt_optVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03965

open Optimization PaperLib.Optimization.LotSizing

private lemma sum_range_two_mul_odd (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * k), f i =
      ∑ r : Fin k, (f (2 * (r : ℕ)) + f (2 * (r : ℕ) + 1)) := by
  induction k with
  | zero => simp
  | succ m ihm =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ihm, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring

private lemma fin_sum_eq_sum_range_dite_odd {N : ℕ} (g : Fin N → ℝ) :
    ∑ i : Fin N, g i = ∑ i ∈ Finset.range N, (if hi : i < N then g ⟨i, hi⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma finset_Iic_zero_singleton_odd {n : ℕ} (hm : 0 < n) :
    Finset.Iic (⟨0, hm⟩ : Fin n) = {⟨0, hm⟩} := by
  ext k
  simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val]
  omega

private lemma sum_Iic_fin_succ_odd {n : ℕ} (f : Fin n → ℝ) (m : ℕ) (hm : m < n) (hm_pos : 0 < m) :
    ∑ k ∈ Finset.Iic (⟨m, hm⟩ : Fin n), f k =
      f ⟨m, hm⟩ + ∑ k ∈ Finset.Iic (⟨m - 1, by omega⟩ : Fin n), f k := by
  have hsub : Finset.Iic (⟨m, hm⟩ : Fin n) =
      insert ⟨m, hm⟩ (Finset.Iic (⟨m - 1, by omega⟩ : Fin n)) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  have hnotmem : (⟨m, hm⟩ : Fin n) ∉ Finset.Iic (⟨m - 1, by omega⟩ : Fin n) := by
    simp [Fin.le_iff_val_le_val]; omega
  rw [hsub, Finset.sum_insert hnotmem]

/-- Setup vector `y ∈ {0, 1}^n` for odd `n`: `y_i = 1` on even 0-based indices (odd 1-based
periods) and `y_{2r+1} = b r` on odd 0-based indices. -/
def oddSetupVec (n : ℕ) (b : Fin ((n - 1) / 2) → Bool) (i : Fin n) : ℝ :=
  if (i : ℕ) % 2 = 0 then 1
  else if hlt : (i : ℕ) / 2 < (n - 1) / 2 then
    if b ⟨(i : ℕ) / 2, hlt⟩ then 1 else 0
  else 1

/-- Production vector `x ∈ ℝ_+^n` paired with `oddSetupVec n b` for odd `n`. -/
def oddProdVec (n : ℕ) (b : Fin ((n - 1) / 2) → Bool) (i : Fin n) : ℝ :=
  if (i : ℕ) % 2 = 0 then
    if hlt : (i : ℕ) / 2 < (n - 1) / 2 then
      if b ⟨(i : ℕ) / 2, hlt⟩ then 1 else 2
    else 1
  else if hlt : (i : ℕ) / 2 < (n - 1) / 2 then
    if b ⟨(i : ℕ) / 2, hlt⟩ then 1 else 0
  else 0

/-- Combined MILP-feasible plan `(oddProdVec n b, oddSetupVec n b)` for odd `n`. -/
def oddPlan (n : ℕ) (b : Fin ((n - 1) / 2) → Bool) : (Fin n ⊕ Fin n) → ℝ :=
  joinVars (oddProdVec n b) (oddSetupVec n b)

private lemma oddPlan_injective {n : ℕ} (hn : Odd n) : Function.Injective (oddPlan n) := by
  intro b₁ b₂ h
  ext r
  have hr : 2 * (r : ℕ) + 1 < n := by
    obtain ⟨k, rfl⟩ := hn
    have : (r : ℕ) < k := by simpa using r.2
    omega
  have hev : ¬ ((2 * (r : ℕ) + 1) % 2 = 0) := by omega
  have hdiv : (2 * (r : ℕ) + 1) / 2 = (r : ℕ) := by omega
  have hcoord := congrFun h (Sum.inr ⟨2 * (r : ℕ) + 1, hr⟩)
  simp only [oddPlan, joinVars_def, Sum.elim_inr, oddSetupVec, hev, ↓reduceIte, hdiv, r.2,
    ↓reduceDIte] at hcoord
  cases hb₁ : b₁ r <;> cases hb₂ : b₂ r <;> simp_all

/-- Adversarial set `𝒮` of `2 ^ ((n - 1) / 2)` MILP-feasible solutions for odd `n`. -/
noncomputable def adversarialSetOdd (n : ℕ) : Finset ((Fin n ⊕ Fin n) → ℝ) :=
  Finset.univ.image (oddPlan n)

/-- Membership characterization for `adversarialSetOdd n`. -/
@[simp]
lemma mem_adversarialSetOdd_iff {n : ℕ} {w : (Fin n ⊕ Fin n) → ℝ} :
    w ∈ adversarialSetOdd n ↔ ∃ b : Fin ((n - 1) / 2) → Bool, oddPlan n b = w := by
  simp [adversarialSetOdd]

/-- Cardinality of `adversarialSetOdd n` equals `2 ^ ((n - 1) / 2)` when `Odd n`. -/
theorem card_adversarialSetOdd {n : ℕ} (hn : Odd n) :
    (adversarialSetOdd n).card = 2 ^ ((n - 1) / 2) := by
  rw [adversarialSetOdd, Finset.card_image_of_injective _ (oddPlan_injective hn), Finset.card_univ]
  simp

private lemma sum_Iic_oddProd {n : ℕ} (hn : Odd n) (b : Fin ((n - 1) / 2) → Bool) (m : ℕ)
    (hm : m < n) :
    ∑ k ∈ Finset.Iic (⟨m, hm⟩ : Fin n), oddProdVec n b k =
      if m % 2 = 0 then
        if hlt : m / 2 < (n - 1) / 2 then
          (m : ℝ) + (if b ⟨m / 2, hlt⟩ then 1 else 2)
        else (m : ℝ) + 1
      else (m : ℝ) + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [finset_Iic_zero_singleton_odd hm, Finset.sum_singleton]
        by_cases hn1 : n = 1
        · subst hn1; simp [oddProdVec]
        · have h0lt : 0 < (n - 1) / 2 := by obtain ⟨k, rfl⟩ := hn; omega
          simp only [Nat.zero_mod, ↓reduceIte, oddProdVec, Nat.zero_div, dite_eq_left h0lt]
          cases hb : b ⟨0, h0lt⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> norm_num
      · rw [sum_Iic_fin_succ_odd (oddProdVec n b) m hm hm_pos, ih (m - 1) (by omega) (by omega)]
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          have : m - 1 + 1 = m := by omega
          exact_mod_cast this
        by_cases hm_odd : m % 2 = 1
        · have hev_prev : (m - 1) % 2 = 0 := by omega
          have hnot_ev : ¬ (m % 2 = 0) := by omega
          have hdiv_eq : (m - 1) / 2 = m / 2 := by omega
          have hlt_r : m / 2 < (n - 1) / 2 := by obtain ⟨k, rfl⟩ := hn; simp; omega
          have hlt_prev : (m - 1) / 2 < (n - 1) / 2 := by omega
          simp only [hev_prev, ↓reduceIte, dite_eq_left hlt_prev, hnot_ev, oddProdVec,
            dite_eq_left hlt_r]
          have hb_eq : b ⟨(m - 1) / 2, hlt_prev⟩ = b ⟨m / 2, hlt_r⟩ := by
            congr 1; exact Fin.ext hdiv_eq
          rw [hb_eq]
          cases hb : b ⟨m / 2, hlt_r⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
        · have hm_ev : m % 2 = 0 := by omega
          have hnot_ev_prev : ¬ ((m - 1) % 2 = 0) := by omega
          simp only [hm_ev, ↓reduceIte, hnot_ev_prev]
          by_cases hlt_m : m / 2 < (n - 1) / 2
          · simp only [oddProdVec, hm_ev, ↓reduceIte, dite_eq_left hlt_m]
            cases hb : b ⟨m / 2, hlt_m⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
          · simp only [oddProdVec, hm_ev, ↓reduceIte, dite_eq_right hlt_m]
            linarith

/-- Every element of `adversarialSetOdd n` is MILP-feasible when `Odd n`. -/
theorem oddPlan_mem_milpFeasibleSet {n : ℕ} (hn : Odd n) (b : Fin ((n - 1) / 2) → Bool) :
    oddPlan n b ∈ milpFeasibleSet (demand n) := by
  rw [mem_milpFeasibleSet_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i _
    rw [cumDemand_demand_zero]
    simp only [oddPlan, prodVar_joinVars]
    rw [sum_Iic_oddProd hn b i.1 i.2]
    split_ifs <;> linarith
  · obtain ⟨k, rfl⟩ := hn
    have hIic : Finset.Iic (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) = Finset.univ := by
      ext i; simp [Fin.le_iff_val_le_val]; omega
    simp only [oddPlan, prodVar_joinVars, demand_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← hIic, sum_Iic_oddProd ⟨k, rfl⟩ b (2 * k) (by omega)]
    have hev : (2 * k) % 2 = 0 := by omega
    simp [hev]
  · intro i
    rw [cumDemand_demand_last]
    simp only [oddPlan, prodVar_joinVars, setupVar_joinVars, oddProdVec, oddSetupVec]
    by_cases hev : (i : ℕ) % 2 = 0
    · simp only [hev, ↓reduceIte, mul_one]
      by_cases hlt : (i : ℕ) / 2 < (n - 1) / 2
      · simp only [dite_eq_left hlt]
        have hle : (i : ℕ) ≤ n - 3 := by obtain ⟨k, rfl⟩ := hn; simp at hlt; omega
        have : 2 ≤ n - (i : ℕ) := by omega
        have : (2 : ℝ) ≤ ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
        cases b ⟨(i : ℕ) / 2, hlt⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
      · simp only [dite_eq_right hlt]
        have : 1 ≤ n - (i : ℕ) := by omega
        have : (1 : ℝ) ≤ ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
    · simp only [hev, ↓reduceIte]
      by_cases hlt : (i : ℕ) / 2 < (n - 1) / 2
      · simp only [dite_eq_left hlt]
        have : 1 ≤ n - (i : ℕ) := by omega
        have : (1 : ℝ) ≤ ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
        cases b ⟨(i : ℕ) / 2, hlt⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, mul_one,
          mul_zero] <;> linarith
      · simp [dite_eq_right hlt]
  · intro i
    simp only [oddPlan, prodVar_joinVars, oddProdVec]
    split_ifs <;> norm_num
  · intro i
    simp only [oddPlan, setupVar_joinVars, oddSetupVec]
    split_ifs <;> constructor <;> norm_num
  · intro i
    simp only [oddPlan, setupVar_joinVars, oddSetupVec]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Midpoint production vector `x̂` for two plans `oddPlan n b₁` and `oddPlan n b₂` (equations
`(4)`–`(8)` of `main.tex`). -/
def midpointOddProd (n : ℕ) (b₁ b₂ : Fin ((n - 1) / 2) → Bool) (i : Fin n) : ℝ :=
  if (i : ℕ) % 2 = 0 then
    if hlt : (i : ℕ) / 2 < (n - 1) / 2 then
      if b₁ ⟨(i : ℕ) / 2, hlt⟩ || b₂ ⟨(i : ℕ) / 2, hlt⟩ then 1 else 2
    else 1
  else if hlt : (i : ℕ) / 2 < (n - 1) / 2 then
    if b₁ ⟨(i : ℕ) / 2, hlt⟩ || b₂ ⟨(i : ℕ) / 2, hlt⟩ then 1 else 0
  else 0

/-- Combined midpoint LP solution `(x̂, ŷ)` for `oddPlan n b₁` and `oddPlan n b₂`. -/
noncomputable def midpointOddPlan (n : ℕ) (b₁ b₂ : Fin ((n - 1) / 2) → Bool) :
    (Fin n ⊕ Fin n) → ℝ :=
  joinVars (midpointOddProd n b₁ b₂) (setupVar (midpoint ℝ (oddPlan n b₁) (oddPlan n b₂)))

/-- On setup coordinates `Sum.inr i`, `midpointOddPlan n b₁ b₂` agrees with
`midpoint ℝ (oddPlan n b₁) (oddPlan n b₂)`. -/
@[simp]
lemma midpointOddPlan_inr (n : ℕ) (b₁ b₂ : Fin ((n - 1) / 2) → Bool) (i : Fin n) :
    midpointOddPlan n b₁ b₂ (Sum.inr i) = midpoint ℝ (oddPlan n b₁) (oddPlan n b₂) (Sum.inr i) := by
  rfl

private lemma setupVar_midpointOddPlan (n : ℕ) (b₁ b₂ : Fin ((n - 1) / 2) → Bool) (i : Fin n) :
    setupVar (midpointOddPlan n b₁ b₂) i =
      if (i : ℕ) % 2 = 0 then 1
      else if hlt : (i : ℕ) / 2 < (n - 1) / 2 then
        ((if b₁ ⟨(i : ℕ) / 2, hlt⟩ then (1 : ℝ) else 0) +
          (if b₂ ⟨(i : ℕ) / 2, hlt⟩ then 1 else 0)) / 2
      else 1 := by
  simp only [midpointOddPlan, setupVar_def, midpoint_eq_smul_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, invOf_eq_inv, oddPlan, joinVars_def, Sum.elim_inr, oddSetupVec]
  split_ifs <;> ring

private lemma sum_Iic_midpointOddProd {n : ℕ} (hn : Odd n)
    (b₁ b₂ : Fin ((n - 1) / 2) → Bool) (m : ℕ) (hm : m < n) :
    ∑ k ∈ Finset.Iic (⟨m, hm⟩ : Fin n), midpointOddProd n b₁ b₂ k =
      if m % 2 = 0 then
        if hlt : m / 2 < (n - 1) / 2 then
          (m : ℝ) + (if b₁ ⟨m / 2, hlt⟩ || b₂ ⟨m / 2, hlt⟩ then 1 else 2)
        else (m : ℝ) + 1
      else (m : ℝ) + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [finset_Iic_zero_singleton_odd hm, Finset.sum_singleton]
        by_cases hn1 : n = 1
        · subst hn1; simp [midpointOddProd]
        · have h0lt : 0 < (n - 1) / 2 := by obtain ⟨k, rfl⟩ := hn; omega
          simp only [Nat.zero_mod, ↓reduceIte, midpointOddProd, Nat.zero_div, dite_eq_left h0lt]
          cases hb1 : b₁ ⟨0, h0lt⟩ <;> cases hb2 : b₂ ⟨0, h0lt⟩ <;>
            simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;> norm_num
      · rw [sum_Iic_fin_succ_odd (midpointOddProd n b₁ b₂) m hm hm_pos,
          ih (m - 1) (by omega) (by omega)]
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          have : m - 1 + 1 = m := by omega
          exact_mod_cast this
        by_cases hm_odd : m % 2 = 1
        · have hev_prev : (m - 1) % 2 = 0 := by omega
          have hnot_ev : ¬ (m % 2 = 0) := by omega
          have hdiv_eq : (m - 1) / 2 = m / 2 := by omega
          have hlt_r : m / 2 < (n - 1) / 2 := by obtain ⟨k, rfl⟩ := hn; simp; omega
          have hlt_prev : (m - 1) / 2 < (n - 1) / 2 := by omega
          simp only [hev_prev, ↓reduceIte, dite_eq_left hlt_prev, hnot_ev, midpointOddProd,
            dite_eq_left hlt_r]
          have hb_eq :
              (b₁ ⟨(m - 1) / 2, hlt_prev⟩ || b₂ ⟨(m - 1) / 2, hlt_prev⟩) =
                (b₁ ⟨m / 2, hlt_r⟩ || b₂ ⟨m / 2, hlt_r⟩) := by
            congr 2 <;> exact Fin.ext hdiv_eq
          rw [hb_eq]
          cases hb1 : b₁ ⟨m / 2, hlt_r⟩ <;> cases hb2 : b₂ ⟨m / 2, hlt_r⟩ <;>
            simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;> linarith
        · have hm_ev : m % 2 = 0 := by omega
          have hnot_ev_prev : ¬ ((m - 1) % 2 = 0) := by omega
          simp only [hm_ev, ↓reduceIte, hnot_ev_prev]
          by_cases hlt_m : m / 2 < (n - 1) / 2
          · simp only [midpointOddProd, hm_ev, ↓reduceIte, dite_eq_left hlt_m]
            cases hb1 : b₁ ⟨m / 2, hlt_m⟩ <;> cases hb2 : b₂ ⟨m / 2, hlt_m⟩ <;>
              simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;> linarith
          · simp only [midpointOddProd, hm_ev, ↓reduceIte, dite_eq_right hlt_m]
            linarith

/-- `midpointOddPlan n b₁ b₂` belongs to `lpRelaxSet (demand n)` when `Odd n`. -/
theorem midpointOddPlan_mem_lpRelaxSet {n : ℕ} (hn : Odd n)
    (b₁ b₂ : Fin ((n - 1) / 2) → Bool) :
    midpointOddPlan n b₁ b₂ ∈ lpRelaxSet (demand n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    rw [cumDemand_demand_zero]
    simp only [midpointOddPlan, prodVar_joinVars]
    rw [sum_Iic_midpointOddProd hn b₁ b₂ i.1 i.2]
    split_ifs <;> linarith
  · obtain ⟨k, rfl⟩ := hn
    have hIic : Finset.Iic (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) = Finset.univ := by
      ext i; simp [Fin.le_iff_val_le_val]; omega
    simp only [midpointOddPlan, prodVar_joinVars, demand_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← hIic, sum_Iic_midpointOddProd ⟨k, rfl⟩ b₁ b₂ (2 * k) (by omega)]
    have hev : (2 * k) % 2 = 0 := by omega
    simp [hev]
  · intro i
    rw [cumDemand_demand_last, setupVar_midpointOddPlan]
    simp only [midpointOddPlan, prodVar_joinVars, midpointOddProd]
    by_cases hev : (i : ℕ) % 2 = 0
    · simp only [hev, ↓reduceIte, mul_one]
      by_cases hlt : (i : ℕ) / 2 < (n - 1) / 2
      · simp only [dite_eq_left hlt]
        have hle : (i : ℕ) ≤ n - 3 := by obtain ⟨k, rfl⟩ := hn; simp at hlt; omega
        have : 2 ≤ n - (i : ℕ) := by omega
        have : (2 : ℝ) ≤ ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
        cases b₁ ⟨(i : ℕ) / 2, hlt⟩ <;> cases b₂ ⟨(i : ℕ) / 2, hlt⟩ <;>
          simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;> linarith
      · simp only [dite_eq_right hlt]
        have : 1 ≤ n - (i : ℕ) := by omega
        have : (1 : ℝ) ≤ ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
    · simp only [hev, ↓reduceIte]
      by_cases hlt : (i : ℕ) / 2 < (n - 1) / 2
      · simp only [dite_eq_left hlt]
        have hle : (i : ℕ) ≤ n - 2 := by obtain ⟨k, rfl⟩ := hn; simp at hlt; omega
        have : 2 ≤ n - (i : ℕ) := by omega
        have : (2 : ℝ) ≤ ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega : (i : ℕ) ≤ n)] at this
        cases b₁ ⟨(i : ℕ) / 2, hlt⟩ <;> cases b₂ ⟨(i : ℕ) / 2, hlt⟩ <;>
          simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;> norm_num <;>
          linarith
      · simp [dite_eq_right hlt]
  · intro i
    simp only [midpointOddPlan, prodVar_joinVars, midpointOddProd]
    split_ifs <;> norm_num
  · intro i
    rw [setupVar_midpointOddPlan]
    split_ifs <;> constructor <;> norm_num

/-- For `Odd n` and `b₁ ≠ b₂`, the midpoint LP plan achieves objective strictly below `optVal n`
(by `0.5` for each coordinate where `b₁` and `b₂` disagree). -/
theorem milpObj_midpointOddPlan_lt_optVal {n : ℕ} (hn : Odd n)
    {b₁ b₂ : Fin ((n - 1) / 2) → Bool} (hne : b₁ ≠ b₂) :
    milpObj (unitCost n) (fixedCost n) (midpointOddPlan n b₁ b₂) < optVal n := by
  obtain ⟨k, rfl⟩ := hn
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  rw [← milpObj_allOnesPlan (2 * k + 1)]
  simp only [milpObj_def, allOnesPlan_def, prodVar_joinVars, setupVar_joinVars, Pi.one_apply,
    mul_one, one_mul, fixedCost_apply, ← Finset.sum_add_distrib]
  have hsplit_mid :
      (∑ i : Fin (2 * k + 1),
          (unitCost (2 * k + 1) i * prodVar (midpointOddPlan (2 * k + 1) b₁ b₂) i +
            setupVar (midpointOddPlan (2 * k + 1) b₁ b₂) i)) =
        (∑ r : Fin k,
          ((unitCost (2 * k + 1) ⟨2 * (r : ℕ), by have := r.2; omega⟩ *
              prodVar (midpointOddPlan (2 * k + 1) b₁ b₂)
                ⟨2 * (r : ℕ), by have := r.2; omega⟩ +
            setupVar (midpointOddPlan (2 * k + 1) b₁ b₂)
              ⟨2 * (r : ℕ), by have := r.2; omega⟩) +
           (unitCost (2 * k + 1) ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ *
              prodVar (midpointOddPlan (2 * k + 1) b₁ b₂)
                ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ +
            setupVar (midpointOddPlan (2 * k + 1) b₁ b₂)
              ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩))) +
        (unitCost (2 * k + 1) ⟨2 * k, by omega⟩ *
            prodVar (midpointOddPlan (2 * k + 1) b₁ b₂) ⟨2 * k, by omega⟩ +
          setupVar (midpointOddPlan (2 * k + 1) b₁ b₂) ⟨2 * k, by omega⟩) := by
    rw [fin_sum_eq_sum_range_dite_odd, Finset.sum_range_succ, sum_range_two_mul_odd]
    simp only [Nat.lt_succ_self, ↓reduceDIte, add_left_inj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : 2 * (r : ℕ) < 2 * k + 1 := by have := r.2; omega
    have h2 : 2 * (r : ℕ) + 1 < 2 * k + 1 := by have := r.2; omega
    simp only [h1, h2, ↓reduceDIte]
  have hsplit_opt :
      (∑ i : Fin (2 * k + 1), (unitCost (2 * k + 1) i + 1)) =
        (∑ r : Fin k,
          ((unitCost (2 * k + 1) ⟨2 * (r : ℕ), by have := r.2; omega⟩ + 1) +
           (unitCost (2 * k + 1) ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ + 1))) +
        (unitCost (2 * k + 1) ⟨2 * k, by omega⟩ + 1) := by
    rw [fin_sum_eq_sum_range_dite_odd, Finset.sum_range_succ, sum_range_two_mul_odd]
    simp only [Nat.lt_succ_self, ↓reduceDIte, add_left_inj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : 2 * (r : ℕ) < 2 * k + 1 := by have := r.2; omega
    have h2 : 2 * (r : ℕ) + 1 < 2 * k + 1 := by have := r.2; omega
    simp only [h1, h2, ↓reduceDIte]
  rw [hsplit_mid, hsplit_opt]
  have hlast :
      unitCost (2 * k + 1) ⟨2 * k, by omega⟩ *
          prodVar (midpointOddPlan (2 * k + 1) b₁ b₂) ⟨2 * k, by omega⟩ +
        setupVar (midpointOddPlan (2 * k + 1) b₁ b₂) ⟨2 * k, by omega⟩ =
      unitCost (2 * k + 1) ⟨2 * k, by omega⟩ + 1 := by
    rw [setupVar_midpointOddPlan]
    have hev : (2 * k) % 2 = 0 := by omega
    simp [midpointOddPlan, midpointOddProd, hev]
  have hpair_le : ∀ r : Fin k,
      (unitCost (2 * k + 1) ⟨2 * (r : ℕ), by have := r.2; omega⟩ *
          prodVar (midpointOddPlan (2 * k + 1) b₁ b₂) ⟨2 * (r : ℕ), by have := r.2; omega⟩ +
        setupVar (midpointOddPlan (2 * k + 1) b₁ b₂) ⟨2 * (r : ℕ), by have := r.2; omega⟩) +
      (unitCost (2 * k + 1) ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ *
          prodVar (midpointOddPlan (2 * k + 1) b₁ b₂)
            ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ +
        setupVar (midpointOddPlan (2 * k + 1) b₁ b₂)
          ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩) ≤
      (unitCost (2 * k + 1) ⟨2 * (r : ℕ), by have := r.2; omega⟩ + 1) +
        (unitCost (2 * k + 1) ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ + 1) := by
    intro r
    have hrk : (r : ℕ) < k := r.2
    have hev : (2 * (r : ℕ)) % 2 = 0 := by omega
    have hodd : ¬ ((2 * (r : ℕ) + 1) % 2 = 0) := by omega
    have hd1 : (2 * (r : ℕ)) / 2 = (r : ℕ) := by omega
    have hd2 : (2 * (r : ℕ) + 1) / 2 = (r : ℕ) := by omega
    have hlt_r : (r : ℕ) < (2 * k + 1 - 1) / 2 := by omega
    rw [setupVar_midpointOddPlan, setupVar_midpointOddPlan]
    simp only [midpointOddPlan, prodVar_joinVars, midpointOddProd, hev, hodd, ↓reduceIte,
      hd1, hd2, hlt_r, ↓reduceDIte, unitCost_apply]
    have hu_rel :
        ((2 * k + 1 - 2 * (r : ℕ) : ℕ) : ℝ) =
          ((2 * k + 1 - (2 * (r : ℕ) + 1) : ℕ) : ℝ) + 1 := by
      have : 2 * k + 1 - 2 * (r : ℕ) = 2 * k + 1 - (2 * (r : ℕ) + 1) + 1 := by omega
      exact_mod_cast this
    cases hb1 : b₁ ⟨(r : ℕ), hlt_r⟩ <;> cases hb2 : b₂ ⟨(r : ℕ), hlt_r⟩ <;>
      simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;>
      linarith
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hne
  have hr₀_lt : (r₀ : ℕ) < k := by have := r₀.2; omega
  let r₀' : Fin k := ⟨(r₀ : ℕ), hr₀_lt⟩
  have hpair_lt :
      (unitCost (2 * k + 1) ⟨2 * (r₀' : ℕ), by have := r₀'.2; omega⟩ *
          prodVar (midpointOddPlan (2 * k + 1) b₁ b₂)
            ⟨2 * (r₀' : ℕ), by have := r₀'.2; omega⟩ +
        setupVar (midpointOddPlan (2 * k + 1) b₁ b₂)
          ⟨2 * (r₀' : ℕ), by have := r₀'.2; omega⟩) +
      (unitCost (2 * k + 1) ⟨2 * (r₀' : ℕ) + 1, by have := r₀'.2; omega⟩ *
          prodVar (midpointOddPlan (2 * k + 1) b₁ b₂)
            ⟨2 * (r₀' : ℕ) + 1, by have := r₀'.2; omega⟩ +
        setupVar (midpointOddPlan (2 * k + 1) b₁ b₂)
          ⟨2 * (r₀' : ℕ) + 1, by have := r₀'.2; omega⟩) <
      (unitCost (2 * k + 1) ⟨2 * (r₀' : ℕ), by have := r₀'.2; omega⟩ + 1) +
        (unitCost (2 * k + 1) ⟨2 * (r₀' : ℕ) + 1, by have := r₀'.2; omega⟩ + 1) := by
    have hev : (2 * (r₀' : ℕ)) % 2 = 0 := by omega
    have hodd : ¬ ((2 * (r₀' : ℕ) + 1) % 2 = 0) := by omega
    have hd1 : (2 * (r₀' : ℕ)) / 2 = (r₀' : ℕ) := by omega
    have hd2 : (2 * (r₀' : ℕ) + 1) / 2 = (r₀' : ℕ) := by omega
    have hlt_r : (r₀' : ℕ) < (2 * k + 1 - 1) / 2 := by omega
    rw [setupVar_midpointOddPlan, setupVar_midpointOddPlan]
    simp only [midpointOddPlan, prodVar_joinVars, midpointOddProd, hev, hodd, ↓reduceIte,
      hd1, hd2, hlt_r, ↓reduceDIte, unitCost_apply]
    have hb1_eq : b₁ ⟨(r₀' : ℕ), hlt_r⟩ = b₁ r₀ := by congr 1
    have hb2_eq : b₂ ⟨(r₀' : ℕ), hlt_r⟩ = b₂ r₀ := by congr 1
    rw [hb1_eq, hb2_eq]
    cases hb₁ : b₁ r₀ <;> cases hb₂ : b₂ r₀ <;> simp_all <;> norm_num
  have hsum_lt := Finset.sum_lt_sum (fun r _ ↦ hpair_le r) ⟨r₀', Finset.mem_univ _, hpair_lt⟩
  linarith

end Papers.arxiv_2112_03965
