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
# Even-Horizon Adversarial Family and Midpoint LP Relaxation Witness

This module formalizes the even-horizon adversarial family $\mathcal{S}$ and midpoint LP
relaxation witness $(\hat{x}, \hat{y})$ from Section 2 of Dey and Shah (`arXiv:2112.03965`,
lines 196–200).

## Main declarations

- `Papers.arxiv_2112_03965.evenSetupVec`, `Papers.arxiv_2112_03965.evenProdVec`,
  `Papers.arxiv_2112_03965.evenPlan`, `Papers.arxiv_2112_03965.adversarialSetEven`,
  `Papers.arxiv_2112_03965.card_adversarialSetEven`,
  `Papers.arxiv_2112_03965.evenPlan_mem_milpFeasibleSet`: adversarial MILP-feasible family of
  size `2 ^ (n / 2 - 1)` for even `n ≥ 2`.
- `Papers.arxiv_2112_03965.midpointEvenProd`, `Papers.arxiv_2112_03965.midpointEvenPlan`,
  `Papers.arxiv_2112_03965.midpointEvenPlan_mem_lpRelaxSet`,
  `Papers.arxiv_2112_03965.milpObj_midpointEvenPlan_lt_optVal`: midpoint LP relaxation witness
  for distinct `b₁ ≠ b₂`, achieving objective strictly below `optVal n`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2112.03965`):
- Even-horizon adversarial family $\mathcal{S}$ (lines 196–200): `evenSetupVec`, `evenProdVec`,
  `evenPlan`, `adversarialSetEven`, `card_adversarialSetEven`, `evenPlan_mem_milpFeasibleSet`,
  `midpointEvenProd`, `midpointEvenPlan`, `midpointEvenPlan_mem_lpRelaxSet`,
  `milpObj_midpointEvenPlan_lt_optVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03965

open Optimization PaperLib.Optimization.LotSizing

private lemma sum_range_two_mul_even (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * k), f i =
      ∑ r : Fin k, (f (2 * (r : ℕ)) + f (2 * (r : ℕ) + 1)) := by
  induction k with
  | zero => simp
  | succ m ihm =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ihm, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring

private lemma fin_sum_eq_sum_range_dite_even {N : ℕ} (g : Fin N → ℝ) :
    ∑ i : Fin N, g i = ∑ i ∈ Finset.range N, (if hi : i < N then g ⟨i, hi⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma finset_Iic_zero_singleton_even {n : ℕ} (hm : 0 < n) :
    Finset.Iic (⟨0, hm⟩ : Fin n) = {⟨0, hm⟩} := by
  ext k
  simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val]
  omega

private lemma sum_Iic_fin_succ_even {n : ℕ} (f : Fin n → ℝ) (m : ℕ) (hm : m < n) (hm_pos : 0 < m) :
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

/-- Setup vector `y ∈ {0, 1}^n` for even `n ≥ 2`: `y_0 = 1`, `y_i = 1` on odd 0-based indices
(even 1-based periods), and `y_{2r+2} = b r` on positive even 0-based indices (`r < n / 2 - 1`). -/
def evenSetupVec (n : ℕ) (b : Fin (n / 2 - 1) → Bool) (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then 1
  else if (i : ℕ) % 2 = 1 then 1
  else if hlt : (i : ℕ) / 2 - 1 < n / 2 - 1 then
    if b ⟨(i : ℕ) / 2 - 1, hlt⟩ then 1 else 0
  else 1

/-- Production vector `x ∈ ℝ_+^n` paired with `evenSetupVec n b` for even `n ≥ 2`. -/
def evenProdVec (n : ℕ) (b : Fin (n / 2 - 1) → Bool) (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then 1
  else if (i : ℕ) % 2 = 1 then
    if hlt : (i : ℕ) / 2 < n / 2 - 1 then
      if b ⟨(i : ℕ) / 2, hlt⟩ then 1 else 2
    else 1
  else if hlt : (i : ℕ) / 2 - 1 < n / 2 - 1 then
    if b ⟨(i : ℕ) / 2 - 1, hlt⟩ then 1 else 0
  else 0

/-- Combined MILP-feasible plan `(evenProdVec n b, evenSetupVec n b)` for even `n ≥ 2`. -/
def evenPlan (n : ℕ) (b : Fin (n / 2 - 1) → Bool) : (Fin n ⊕ Fin n) → ℝ :=
  joinVars (evenProdVec n b) (evenSetupVec n b)

private lemma evenPlan_injective {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    Function.Injective (evenPlan n) := by
  intro b₁ b₂ h
  ext r
  have hr : 2 * (r : ℕ) + 2 < n := by
    obtain ⟨k, rfl⟩ := hn
    have : (r : ℕ) < k - 1 := by simpa [show (k + k) / 2 = k by omega] using r.2
    omega
  have hne0 : ¬ (2 * (r : ℕ) + 2 = 0) := by omega
  have hnotodd : ¬ ((2 * (r : ℕ) + 2) % 2 = 1) := by omega
  have hdiv : (2 * (r : ℕ) + 2) / 2 - 1 = (r : ℕ) := by omega
  have hcoord := congrFun h (Sum.inr ⟨2 * (r : ℕ) + 2, hr⟩)
  simp only [evenPlan, joinVars_def, Sum.elim_inr, evenSetupVec, hne0, hnotodd, ↓reduceIte,
    hdiv, r.2, ↓reduceDIte] at hcoord
  cases hb₁ : b₁ r <;> cases hb₂ : b₂ r <;> simp_all

/-- Adversarial set `𝒮` of `2 ^ (n / 2 - 1)` MILP-feasible solutions for even `n ≥ 2`. -/
noncomputable def adversarialSetEven (n : ℕ) : Finset ((Fin n ⊕ Fin n) → ℝ) :=
  Finset.univ.image (evenPlan n)

/-- Membership characterization for `adversarialSetEven n`. -/
@[simp]
lemma mem_adversarialSetEven_iff {n : ℕ} {w : (Fin n ⊕ Fin n) → ℝ} :
    w ∈ adversarialSetEven n ↔ ∃ b : Fin (n / 2 - 1) → Bool, evenPlan n b = w := by
  simp [adversarialSetEven]

/-- Cardinality of `adversarialSetEven n` equals `2 ^ (n / 2 - 1)` when `Even n` and `2 ≤ n`. -/
theorem card_adversarialSetEven {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    (adversarialSetEven n).card = 2 ^ (n / 2 - 1) := by
  rw [adversarialSetEven, Finset.card_image_of_injective _ (evenPlan_injective hn hn2),
    Finset.card_univ]
  simp

private lemma sum_Iic_evenProd {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (b : Fin (n / 2 - 1) → Bool) (m : ℕ) (hm : m < n) :
    ∑ k ∈ Finset.Iic (⟨m, hm⟩ : Fin n), evenProdVec n b k =
      if m = 0 then 1
      else if m % 2 = 1 then
        if hlt : m / 2 < n / 2 - 1 then
          (m : ℝ) + (if b ⟨m / 2, hlt⟩ then 1 else 2)
        else (m : ℝ) + 1
      else (m : ℝ) + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [finset_Iic_zero_singleton_even hm, Finset.sum_singleton]
        simp [evenProdVec]
      · rw [sum_Iic_fin_succ_even (evenProdVec n b) m hm hm_pos, ih (m - 1) (by omega) (by omega)]
        have hm_ne0 : ¬ (m = 0) := by omega
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          have : m - 1 + 1 = m := by omega
          exact_mod_cast this
        by_cases hm_odd : m % 2 = 1
        · simp only [hm_ne0, ↓reduceIte, hm_odd]
          by_cases hm1 : m = 1
          · have hm1_sub : m - 1 = 0 := by omega
            have hdiv0 : m / 2 = 0 := by omega
            simp only [hm1_sub, ↓reduceIte, evenProdVec, hm_ne0, hm_odd, hdiv0]
            by_cases hlt : 0 < n / 2 - 1
            · simp only [hlt, ↓reduceDIte]
              cases hb : b ⟨0, hlt⟩ <;>
                simp only [↓reduceIte, Bool.false_eq_true, hm1, Nat.cast_one]; norm_num
            · simp only [dite_eq_right hlt, hm1, Nat.cast_one]
          · have hm1_ne0 : ¬ (m - 1 = 0) := by omega
            have hm1_notodd : ¬ ((m - 1) % 2 = 1) := by omega
            simp only [hm1_ne0, hm1_notodd, ↓reduceIte, evenProdVec, hm_ne0, hm_odd]
            by_cases hlt : m / 2 < n / 2 - 1
            · simp only [hlt, ↓reduceDIte]
              cases hb : b ⟨m / 2, hlt⟩ <;>
                simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
            · simp only [dite_eq_right hlt]
              linarith
        · have hm1_ne0 : ¬ (m - 1 = 0) := by omega
          have hm1_odd : (m - 1) % 2 = 1 := by omega
          have hdiv_eq : (m - 1) / 2 = m / 2 - 1 := by omega
          have hlt_prev : (m - 1) / 2 < n / 2 - 1 := by
            obtain ⟨k, rfl⟩ := hn
            have : (k + k) / 2 - 1 = k - 1 := by omega
            omega
          simp only [hm_ne0, hm_odd, ↓reduceIte, hm1_ne0, hm1_odd,
            evenProdVec, hdiv_eq]
          have hlt_m : m / 2 - 1 < n / 2 - 1 := by omega
          simp only [hlt_m, ↓reduceDIte]
          have hb_eq : b ⟨m / 2 - 1, hlt_m⟩ = b ⟨(m - 1) / 2, hlt_prev⟩ := by
            congr 1
            ext
            exact hdiv_eq.symm
          rw [hb_eq]
          cases hb : b ⟨(m - 1) / 2, hlt_prev⟩ <;>
            simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

/-- Every element of `adversarialSetEven n` is MILP-feasible when `Even n` and `2 ≤ n`. -/
theorem evenPlan_mem_milpFeasibleSet {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (b : Fin (n / 2 - 1) → Bool) :
    evenPlan n b ∈ milpFeasibleSet (demand n) := by
  rw [mem_milpFeasibleSet_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i _
    rw [cumDemand_demand_zero]
    simp only [evenPlan, prodVar_joinVars]
    rw [sum_Iic_evenProd hn hn2 b i.1 i.2]
    split_ifs <;> simp_all
  · obtain ⟨k, rfl⟩ := hn
    have hIic : Finset.Iic (⟨k + k - 1, by omega⟩ : Fin (k + k)) = Finset.univ := by
      ext i; simp [Fin.le_iff_val_le_val]; omega
    simp only [evenPlan, prodVar_joinVars, demand_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← hIic, sum_Iic_evenProd ⟨k, rfl⟩ hn2 b (k + k - 1) (by omega)]
    have hne0 : ¬ (k + k - 1 = 0) := by omega
    have hodd : (k + k - 1) % 2 = 1 := by omega
    have hge : ¬ ((k + k - 1) / 2 < (k + k) / 2 - 1) := by omega
    simp only [hne0, ↓reduceIte, hodd, dite_eq_right hge]
    have : ((k + k - 1 : ℕ) : ℝ) + 1 = ((k + k : ℕ) : ℝ) := by
      have : k + k - 1 + 1 = k + k := by omega
      exact_mod_cast this
    linarith
  · intro i
    rw [cumDemand_demand_last]
    simp only [evenPlan, prodVar_joinVars, setupVar_joinVars, evenProdVec, evenSetupVec]
    by_cases h0 : (i : ℕ) = 0
    · have h1n : 1 ≤ n := by omega
      have h1n' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
      simp only [h0, ↓reduceIte, mul_one, Nat.sub_zero]
      exact h1n'
    · simp only [h0, ↓reduceIte]
      by_cases hodd : (i : ℕ) % 2 = 1
      · simp only [hodd, ↓reduceIte, mul_one]
        by_cases hlt : (i : ℕ) / 2 < n / 2 - 1
        · simp only [dite_eq_left hlt]
          have hle : (i : ℕ) ≤ n - 3 := by
            obtain ⟨k, rfl⟩ := hn
            have : (k + k) / 2 - 1 = k - 1 := by omega
            omega
          have : 2 ≤ n - (i : ℕ) := by omega
          have : (2 : ℝ) ≤ ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
          cases b ⟨(i : ℕ) / 2, hlt⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
        · simp only [dite_eq_right hlt]
          have : 1 ≤ n - (i : ℕ) := by omega
          exact_mod_cast this
      · simp only [hodd, ↓reduceIte]
        by_cases hlt : (i : ℕ) / 2 - 1 < n / 2 - 1
        · simp only [dite_eq_left hlt]
          have : 1 ≤ n - (i : ℕ) := by omega
          have : (1 : ℝ) ≤ ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
          cases b ⟨(i : ℕ) / 2 - 1, hlt⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, mul_one,
            mul_zero] <;> linarith
        · simp [dite_eq_right hlt]
  · intro i
    simp only [evenPlan, prodVar_joinVars, evenProdVec]
    split_ifs <;> norm_num
  · intro i
    simp only [evenPlan, setupVar_joinVars, evenSetupVec]
    split_ifs <;> constructor <;> norm_num
  · intro i
    simp only [evenPlan, setupVar_joinVars, evenSetupVec]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Midpoint production vector `x̂` for two plans `evenPlan n b₁` and `evenPlan n b₂`. -/
def midpointEvenProd (n : ℕ) (b₁ b₂ : Fin (n / 2 - 1) → Bool) (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then 1
  else if (i : ℕ) % 2 = 1 then
    if hlt : (i : ℕ) / 2 < n / 2 - 1 then
      if b₁ ⟨(i : ℕ) / 2, hlt⟩ || b₂ ⟨(i : ℕ) / 2, hlt⟩ then 1 else 2
    else 1
  else if hlt : (i : ℕ) / 2 - 1 < n / 2 - 1 then
    if b₁ ⟨(i : ℕ) / 2 - 1, hlt⟩ || b₂ ⟨(i : ℕ) / 2 - 1, hlt⟩ then 1 else 0
  else 0

/-- Combined midpoint LP solution `(x̂, ŷ)` for `evenPlan n b₁` and `evenPlan n b₂`. -/
noncomputable def midpointEvenPlan (n : ℕ) (b₁ b₂ : Fin (n / 2 - 1) → Bool) :
    (Fin n ⊕ Fin n) → ℝ :=
  joinVars (midpointEvenProd n b₁ b₂) (setupVar (midpoint ℝ (evenPlan n b₁) (evenPlan n b₂)))

/-- On setup coordinates `Sum.inr i`, `midpointEvenPlan n b₁ b₂` agrees with
`midpoint ℝ (evenPlan n b₁) (evenPlan n b₂)`. -/
@[simp]
lemma midpointEvenPlan_inr (n : ℕ) (b₁ b₂ : Fin (n / 2 - 1) → Bool) (i : Fin n) :
    midpointEvenPlan n b₁ b₂ (Sum.inr i) =
      midpoint ℝ (evenPlan n b₁) (evenPlan n b₂) (Sum.inr i) := by
  rfl

private lemma setupVar_midpointEvenPlan (n : ℕ) (b₁ b₂ : Fin (n / 2 - 1) → Bool) (i : Fin n) :
    setupVar (midpointEvenPlan n b₁ b₂) i =
      if (i : ℕ) = 0 then 1
      else if (i : ℕ) % 2 = 1 then 1
      else if hlt : (i : ℕ) / 2 - 1 < n / 2 - 1 then
        ((if b₁ ⟨(i : ℕ) / 2 - 1, hlt⟩ then (1 : ℝ) else 0) +
          (if b₂ ⟨(i : ℕ) / 2 - 1, hlt⟩ then 1 else 0)) / 2
      else 1 := by
  simp only [midpointEvenPlan, setupVar_def, midpoint_eq_smul_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, invOf_eq_inv, evenPlan, joinVars_def, Sum.elim_inr, evenSetupVec]
  split_ifs <;> ring

private lemma sum_Iic_midpointEvenProd {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (b₁ b₂ : Fin (n / 2 - 1) → Bool) (m : ℕ) (hm : m < n) :
    ∑ k ∈ Finset.Iic (⟨m, hm⟩ : Fin n), midpointEvenProd n b₁ b₂ k =
      if m = 0 then 1
      else if m % 2 = 1 then
        if hlt : m / 2 < n / 2 - 1 then
          (m : ℝ) + (if b₁ ⟨m / 2, hlt⟩ || b₂ ⟨m / 2, hlt⟩ then 1 else 2)
        else (m : ℝ) + 1
      else (m : ℝ) + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [finset_Iic_zero_singleton_even hm, Finset.sum_singleton]
        simp [midpointEvenProd]
      · rw [sum_Iic_fin_succ_even (midpointEvenProd n b₁ b₂) m hm hm_pos,
          ih (m - 1) (by omega) (by omega)]
        have hm_ne0 : ¬ (m = 0) := by omega
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          have : m - 1 + 1 = m := by omega
          exact_mod_cast this
        by_cases hm_odd : m % 2 = 1
        · simp only [hm_ne0, ↓reduceIte, hm_odd]
          by_cases hm1 : m = 1
          · have hm1_sub : m - 1 = 0 := by omega
            have hdiv0 : m / 2 = 0 := by omega
            simp only [hm1_sub, ↓reduceIte, midpointEvenProd, hm_ne0, hm_odd, hdiv0]
            by_cases hlt : 0 < n / 2 - 1
            · simp only [hlt, ↓reduceDIte]
              cases hb1 : b₁ ⟨0, hlt⟩ <;> cases hb2 : b₂ ⟨0, hlt⟩ <;>
                simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true, hm1,
                  Nat.cast_one]; norm_num
            · simp only [dite_eq_right hlt, hm1, Nat.cast_one]
          · have hm1_ne0 : ¬ (m - 1 = 0) := by omega
            have hm1_notodd : ¬ ((m - 1) % 2 = 1) := by omega
            simp only [hm1_ne0, hm1_notodd, ↓reduceIte, midpointEvenProd, hm_ne0, hm_odd]
            by_cases hlt : m / 2 < n / 2 - 1
            · simp only [hlt, ↓reduceDIte]
              cases hb1 : b₁ ⟨m / 2, hlt⟩ <;> cases hb2 : b₂ ⟨m / 2, hlt⟩ <;>
                simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;>
                linarith
            · simp only [dite_eq_right hlt]
              linarith
        · have hm1_ne0 : ¬ (m - 1 = 0) := by omega
          have hm1_odd : (m - 1) % 2 = 1 := by omega
          have hdiv_eq : (m - 1) / 2 = m / 2 - 1 := by omega
          have hlt_prev : (m - 1) / 2 < n / 2 - 1 := by
            obtain ⟨k, rfl⟩ := hn
            have : (k + k) / 2 - 1 = k - 1 := by omega
            omega
          simp only [hm_ne0, hm_odd, ↓reduceIte, hm1_ne0, hm1_odd,
            midpointEvenProd, hdiv_eq]
          have hlt_m : m / 2 - 1 < n / 2 - 1 := by omega
          simp only [hlt_m, ↓reduceDIte]
          have hb_eq :
              (b₁ ⟨m / 2 - 1, hlt_m⟩ || b₂ ⟨m / 2 - 1, hlt_m⟩) =
                (b₁ ⟨(m - 1) / 2, hlt_prev⟩ || b₂ ⟨(m - 1) / 2, hlt_prev⟩) := by
            congr 2 <;> exact Fin.ext hdiv_eq.symm
          rw [hb_eq]
          cases hb1 : b₁ ⟨(m - 1) / 2, hlt_prev⟩ <;> cases hb2 : b₂ ⟨(m - 1) / 2, hlt_prev⟩ <;>
            simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;> linarith

/-- `midpointEvenPlan n b₁ b₂` belongs to `lpRelaxSet (demand n)` when `Even n` and `2 ≤ n`. -/
theorem midpointEvenPlan_mem_lpRelaxSet {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (b₁ b₂ : Fin (n / 2 - 1) → Bool) :
    midpointEvenPlan n b₁ b₂ ∈ lpRelaxSet (demand n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    rw [cumDemand_demand_zero]
    simp only [midpointEvenPlan, prodVar_joinVars]
    rw [sum_Iic_midpointEvenProd hn hn2 b₁ b₂ i.1 i.2]
    split_ifs <;> simp_all
  · obtain ⟨k, rfl⟩ := hn
    have hIic : Finset.Iic (⟨k + k - 1, by omega⟩ : Fin (k + k)) = Finset.univ := by
      ext i; simp [Fin.le_iff_val_le_val]; omega
    simp only [midpointEvenPlan, prodVar_joinVars, demand_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← hIic, sum_Iic_midpointEvenProd ⟨k, rfl⟩ hn2 b₁ b₂ (k + k - 1) (by omega)]
    have hne0 : ¬ (k + k - 1 = 0) := by omega
    have hodd : (k + k - 1) % 2 = 1 := by omega
    have hge : ¬ ((k + k - 1) / 2 < (k + k) / 2 - 1) := by omega
    simp only [hne0, ↓reduceIte, hodd, dite_eq_right hge]
    have : ((k + k - 1 : ℕ) : ℝ) + 1 = ((k + k : ℕ) : ℝ) := by
      have : k + k - 1 + 1 = k + k := by omega
      exact_mod_cast this
    linarith
  · intro i
    rw [cumDemand_demand_last, setupVar_midpointEvenPlan]
    simp only [midpointEvenPlan, prodVar_joinVars, midpointEvenProd]
    by_cases h0 : (i : ℕ) = 0
    · have h1n : 1 ≤ n := by omega
      have h1n' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
      simp only [h0, ↓reduceIte, mul_one, Nat.sub_zero]
      exact h1n'
    · simp only [h0, ↓reduceIte]
      by_cases hodd : (i : ℕ) % 2 = 1
      · simp only [hodd, ↓reduceIte, mul_one]
        by_cases hlt : (i : ℕ) / 2 < n / 2 - 1
        · simp only [dite_eq_left hlt]
          have hle : (i : ℕ) ≤ n - 3 := by
            obtain ⟨k, rfl⟩ := hn
            have : (k + k) / 2 - 1 = k - 1 := by omega
            omega
          have : 2 ≤ n - (i : ℕ) := by omega
          have : (2 : ℝ) ≤ ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
          cases b₁ ⟨(i : ℕ) / 2, hlt⟩ <;> cases b₂ ⟨(i : ℕ) / 2, hlt⟩ <;>
            simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;> linarith
        · simp only [dite_eq_right hlt]
          have : 1 ≤ n - (i : ℕ) := by omega
          exact_mod_cast this
      · simp only [hodd, ↓reduceIte]
        by_cases hlt : (i : ℕ) / 2 - 1 < n / 2 - 1
        · simp only [dite_eq_left hlt]
          have hle : (i : ℕ) ≤ n - 2 := by
            obtain ⟨k, rfl⟩ := hn
            have : (k + k) / 2 - 1 = k - 1 := by omega
            omega
          have : 2 ≤ n - (i : ℕ) := by omega
          have : (2 : ℝ) ≤ ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by omega : (i : ℕ) ≤ n)] at this
          cases b₁ ⟨(i : ℕ) / 2 - 1, hlt⟩ <;> cases b₂ ⟨(i : ℕ) / 2 - 1, hlt⟩ <;>
            simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;> norm_num <;>
            linarith
        · simp [dite_eq_right hlt]
  · intro i
    simp only [midpointEvenPlan, prodVar_joinVars, midpointEvenProd]
    split_ifs <;> norm_num
  · intro i
    rw [setupVar_midpointEvenPlan]
    split_ifs <;> constructor <;> norm_num

/-- For `Even n`, `2 ≤ n`, and `b₁ ≠ b₂`, the midpoint LP plan achieves objective strictly below
`optVal n`. -/
theorem milpObj_midpointEvenPlan_lt_optVal {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    {b₁ b₂ : Fin (n / 2 - 1) → Bool} (hne : b₁ ≠ b₂) :
    milpObj (unitCost n) (fixedCost n) (midpointEvenPlan n b₁ b₂) < optVal n := by
  obtain ⟨k, rfl⟩ := hn
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hdim : m + 1 + (m + 1) = 2 * m + 2 := by omega
  have hsub_eq : (2 * m + 2) / 2 - 1 = m := by omega
  rw [← milpObj_allOnesPlan (m + 1 + (m + 1))]
  simp only [milpObj_def, allOnesPlan_def, prodVar_joinVars, setupVar_joinVars, Pi.one_apply,
    mul_one, one_mul, fixedCost_apply, ← Finset.sum_add_distrib]
  have hsplit_mid :
      (∑ i : Fin (m + 1 + (m + 1)),
          (unitCost (m + 1 + (m + 1)) i *
              prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) i +
            setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) i)) =
        (unitCost (m + 1 + (m + 1)) ⟨0, by omega⟩ *
            prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) ⟨0, by omega⟩ +
          setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) ⟨0, by omega⟩) +
        (∑ r : Fin m,
          ((unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ *
              prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
                ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ +
            setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
              ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩) +
           (unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩ *
              prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
                ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩ +
            setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
              ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩))) +
        (unitCost (m + 1 + (m + 1)) ⟨2 * m + 1, by omega⟩ *
            prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) ⟨2 * m + 1, by omega⟩ +
          setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) ⟨2 * m + 1, by omega⟩) := by
    rw [fin_sum_eq_sum_range_dite_even]
    rw (occs := [1]) [show m + 1 + (m + 1) = (2 * m + 1) + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', sum_range_two_mul_even]
    have h0 : 0 < m + 1 + (m + 1) := by omega
    have hlast_lt : 2 * m + 1 < m + 1 + (m + 1) := by omega
    simp only [h0, hlast_lt, ↓reduceDIte]
    have hinner :
        (∑ r : Fin m,
          ((if hi : 2 * (r : ℕ) + 1 < m + 1 + (m + 1) then
              unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 1, hi⟩ *
                prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) ⟨2 * (r : ℕ) + 1, hi⟩ +
              setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) ⟨2 * (r : ℕ) + 1, hi⟩
            else 0) +
           if hi : 2 * (r : ℕ) + 1 + 1 < m + 1 + (m + 1) then
              unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 1 + 1, hi⟩ *
                prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
                  ⟨2 * (r : ℕ) + 1 + 1, hi⟩ +
              setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
                ⟨2 * (r : ℕ) + 1 + 1, hi⟩
            else 0)) =
        ∑ r : Fin m,
          ((unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ *
              prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
                ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ +
            setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
              ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩) +
           (unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩ *
              prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
                ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩ +
            setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
              ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr1 : 2 * (r : ℕ) + 1 < m + 1 + (m + 1) := by have := r.2; omega
      have hr2 : 2 * (r : ℕ) + 1 + 1 < m + 1 + (m + 1) := by have := r.2; omega
      simp only [hr1, hr2, ↓reduceDIte]
    rw [hinner]
    ac_rfl
  have hsplit_opt :
      (∑ i : Fin (m + 1 + (m + 1)), (unitCost (m + 1 + (m + 1)) i + 1)) =
        (unitCost (m + 1 + (m + 1)) ⟨0, by omega⟩ + 1) +
        (∑ r : Fin m,
          ((unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ + 1) +
           (unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩ + 1))) +
        (unitCost (m + 1 + (m + 1)) ⟨2 * m + 1, by omega⟩ + 1) := by
    rw [fin_sum_eq_sum_range_dite_even]
    rw (occs := [1]) [show m + 1 + (m + 1) = (2 * m + 1) + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', sum_range_two_mul_even]
    have h0 : 0 < m + 1 + (m + 1) := by omega
    have hlast_lt : 2 * m + 1 < m + 1 + (m + 1) := by omega
    simp only [h0, hlast_lt, ↓reduceDIte]
    have hinner :
        (∑ r : Fin m,
          ((if hi : 2 * (r : ℕ) + 1 < m + 1 + (m + 1) then
              unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 1, hi⟩ + 1
            else 0) +
           if hi : 2 * (r : ℕ) + 1 + 1 < m + 1 + (m + 1) then
              unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 1 + 1, hi⟩ + 1
            else 0)) =
        ∑ r : Fin m,
          ((unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ + 1) +
           (unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩ + 1)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr1 : 2 * (r : ℕ) + 1 < m + 1 + (m + 1) := by have := r.2; omega
      have hr2 : 2 * (r : ℕ) + 1 + 1 < m + 1 + (m + 1) := by have := r.2; omega
      simp only [hr1, hr2, ↓reduceDIte]
    rw [hinner]
    ac_rfl
  rw [hsplit_mid, hsplit_opt]
  have hfirst :
      unitCost (m + 1 + (m + 1)) ⟨0, by omega⟩ *
          prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) ⟨0, by omega⟩ +
        setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) ⟨0, by omega⟩ =
      unitCost (m + 1 + (m + 1)) ⟨0, by omega⟩ + 1 := by
    rw [setupVar_midpointEvenPlan]
    simp [midpointEvenPlan, midpointEvenProd]
  have hlast :
      unitCost (m + 1 + (m + 1)) ⟨2 * m + 1, by omega⟩ *
          prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) ⟨2 * m + 1, by omega⟩ +
        setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂) ⟨2 * m + 1, by omega⟩ =
      unitCost (m + 1 + (m + 1)) ⟨2 * m + 1, by omega⟩ + 1 := by
    rw [setupVar_midpointEvenPlan]
    have hodd : (2 * m + 1) % 2 = 1 := by omega
    have hge : ¬ ((2 * m + 1) / 2 < (m + 1 + (m + 1)) / 2 - 1) := by omega
    simp [midpointEvenPlan, midpointEvenProd, hodd, dite_eq_right hge]
  have hpair_le : ∀ r : Fin m,
      (unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ *
          prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
            ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ +
        setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
          ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩) +
      (unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩ *
          prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
            ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩ +
        setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
          ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩) ≤
      (unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 1, by have := r.2; omega⟩ + 1) +
        (unitCost (m + 1 + (m + 1)) ⟨2 * (r : ℕ) + 2, by have := r.2; omega⟩ + 1) := by
    intro r
    have hrm : (r : ℕ) < m := r.2
    have hne1 : ¬ (2 * (r : ℕ) + 1 = 0) := by omega
    have hne2 : ¬ (2 * (r : ℕ) + 2 = 0) := by omega
    have hodd1 : (2 * (r : ℕ) + 1) % 2 = 1 := by omega
    have hnotodd2 : ¬ ((2 * (r : ℕ) + 2) % 2 = 1) := by omega
    have hd1 : (2 * (r : ℕ) + 1) / 2 = (r : ℕ) := by omega
    have hd2 : (2 * (r : ℕ) + 2) / 2 - 1 = (r : ℕ) := by omega
    have hlt_r : (r : ℕ) < (m + 1 + (m + 1)) / 2 - 1 := by omega
    rw [setupVar_midpointEvenPlan, setupVar_midpointEvenPlan]
    simp only [midpointEvenPlan, prodVar_joinVars, midpointEvenProd, hne1, hne2, hodd1, hnotodd2,
      ↓reduceIte, hd1, hd2, hlt_r, ↓reduceDIte, unitCost_apply]
    have hu_rel :
        ((m + 1 + (m + 1) - (2 * (r : ℕ) + 1) : ℕ) : ℝ) =
          ((m + 1 + (m + 1) - (2 * (r : ℕ) + 2) : ℕ) : ℝ) + 1 := by
      have : m + 1 + (m + 1) - (2 * (r : ℕ) + 1) = m + 1 + (m + 1) - (2 * (r : ℕ) + 2) + 1 := by
        omega
      exact_mod_cast this
    cases hb1 : b₁ ⟨(r : ℕ), hlt_r⟩ <;> cases hb2 : b₂ ⟨(r : ℕ), hlt_r⟩ <;>
      simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;>
      linarith
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hne
  have hr₀_lt : (r₀ : ℕ) < m := by have := r₀.2; omega
  let r₀' : Fin m := ⟨(r₀ : ℕ), hr₀_lt⟩
  have hpair_lt :
      (unitCost (m + 1 + (m + 1)) ⟨2 * (r₀' : ℕ) + 1, by have := r₀'.2; omega⟩ *
          prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
            ⟨2 * (r₀' : ℕ) + 1, by have := r₀'.2; omega⟩ +
        setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
          ⟨2 * (r₀' : ℕ) + 1, by have := r₀'.2; omega⟩) +
      (unitCost (m + 1 + (m + 1)) ⟨2 * (r₀' : ℕ) + 2, by have := r₀'.2; omega⟩ *
          prodVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
            ⟨2 * (r₀' : ℕ) + 2, by have := r₀'.2; omega⟩ +
        setupVar (midpointEvenPlan (m + 1 + (m + 1)) b₁ b₂)
          ⟨2 * (r₀' : ℕ) + 2, by have := r₀'.2; omega⟩) <
      (unitCost (m + 1 + (m + 1)) ⟨2 * (r₀' : ℕ) + 1, by have := r₀'.2; omega⟩ + 1) +
        (unitCost (m + 1 + (m + 1)) ⟨2 * (r₀' : ℕ) + 2, by have := r₀'.2; omega⟩ + 1) := by
    have hne1 : ¬ (2 * (r₀' : ℕ) + 1 = 0) := by omega
    have hne2 : ¬ (2 * (r₀' : ℕ) + 2 = 0) := by omega
    have hodd1 : (2 * (r₀' : ℕ) + 1) % 2 = 1 := by omega
    have hnotodd2 : ¬ ((2 * (r₀' : ℕ) + 2) % 2 = 1) := by omega
    have hd1 : (2 * (r₀' : ℕ) + 1) / 2 = (r₀' : ℕ) := by omega
    have hd2 : (2 * (r₀' : ℕ) + 2) / 2 - 1 = (r₀' : ℕ) := by omega
    have hlt_r : (r₀' : ℕ) < (m + 1 + (m + 1)) / 2 - 1 := by omega
    rw [setupVar_midpointEvenPlan, setupVar_midpointEvenPlan]
    simp only [midpointEvenPlan, prodVar_joinVars, midpointEvenProd, hne1, hne2, hodd1, hnotodd2,
      ↓reduceIte, hd1, hd2, hlt_r, ↓reduceDIte, unitCost_apply]
    have hb1_eq : b₁ ⟨(r₀' : ℕ), hlt_r⟩ = b₁ r₀ := by congr 1
    have hb2_eq : b₂ ⟨(r₀' : ℕ), hlt_r⟩ = b₂ r₀ := by congr 1
    rw [hb1_eq, hb2_eq]
    cases hb₁ : b₁ r₀ <;> cases hb₂ : b₂ r₀ <;> simp_all <;> norm_num
  have hsum_lt := Finset.sum_lt_sum (fun r _ ↦ hpair_le r) ⟨r₀', Finset.mem_univ _, hpair_lt⟩
  linarith

end Papers.arxiv_2112_03965
