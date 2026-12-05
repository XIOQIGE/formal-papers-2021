module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emerson León, Julián Pulido, "Combinatorial
   Relationship Between Finite Fields and Fixed Points of Functions Going Up and Down",
   arXiv:2111.13745, https://arxiv.org/abs/2111.13745. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13745.SawtoothMap

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Increasing-Branch Index Sets and Iterates of Sawtooth Maps

This module formalizes, under standard Lean axioms, the increasing-branch index sets
$I_{p^n} \subseteq \{0, \dots, p^n - 1\}$ for iterates $g_{p,I}^n$ (`arXiv:2111.13745v3`,
`ff2023.tex`, §1 and §6), their affine formulas on open subintervals $(k / p^n, (k + 1) / p^n)$,
their values at rational grid points $k / p^n$, the recursive characterization (Proposition 6.7),
the iterate identity $g_p^n = g_{p^n}$, and the concrete index-set computations in Example 6.11.

## Main declarations

* `Papers.«arxiv-2111.13745».increasingIndices`: the index set $I_{p^n}$ where $g_{p,I}^n$ is
  strictly increasing on $(k / p^n, (k + 1) / p^n)$, with `increasingIndices_one`,
  `sawtoothGen_iterate_apply_Ioo`, `sawtoothGen_iterate_zero`, `sawtoothGen_iterate_one`, and
  `sawtoothGen_iterate_div_pow_eq_zero_or_one`.
* `Papers.«arxiv-2111.13745».propI_mem`, `Papers.«arxiv-2111.13745».propI_notMem`: recursive
  characterization of $I_{p^n}$ (Proposition 6.7).
* `Papers.«arxiv-2111.13745».increasingIndices_evenRange`,
  `Papers.«arxiv-2111.13745».sawtooth_iterate_eq_sawtooth_pow`: specialization to $g_p$ and the
  iterate identity $g_p^n = g_{p^n}$.

## Source correspondence

* `ff2023.tex`, §1 ($g_p^n = g_{p^n}$): `sawtooth_iterate_eq_sawtooth_pow`.
* `ff2023.tex`, §6, Definition 6.2 ($I_{p^n}$ and $I = I_{p^1}$): `increasingIndices`,
  `increasingIndices_one`.
* `ff2023.tex`, §6, Proposition 6.7: `propI_mem`, `propI_notMem`.
* `ff2023.tex`, §6, Example 6.11 (sets $I_{3^2}, I_{3^3}$ for $I = \{2\}$):
  `increasingIndices_three_two_singleton_two`, `increasingIndices_three_three_singleton_two`.
-/

public section

namespace Papers.arxiv_2111_13745

/-- The subset $I_{p^n} \subseteq \{0, \dots, p^n - 1\}$ of subinterval indices on which
`(sawtoothGen p I)^[n]` is strictly increasing on `(k / p^n, (k + 1) / p^n)`. -/
noncomputable def increasingIndices (p : ℕ) (I : Finset ℕ) (n : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun k : ℕ ↦ StrictMonoOn (fun x : unitInterval ↦ ((sawtoothGen p I)^[n] x : ℝ))
      {x : unitInterval | (k : ℝ) / (p : ℝ) ^ n < x.1 ∧ x.1 < ((k : ℝ) + 1) / (p : ℝ) ^ n})
    (Classical.decPred _) (Finset.range (p ^ n))

theorem increasingIndices_def (p : ℕ) (I : Finset ℕ) (n : ℕ) :
    increasingIndices p I n =
      @Finset.filter ℕ
        (fun k : ℕ ↦ StrictMonoOn (fun x : unitInterval ↦ ((sawtoothGen p I)^[n] x : ℝ))
          {x : unitInterval | (k : ℝ) / (p : ℝ) ^ n < x.1 ∧ x.1 < ((k : ℝ) + 1) / (p : ℝ) ^ n})
        (Classical.decPred _) (Finset.range (p ^ n)) := by
  rfl

@[simp]
theorem mem_increasingIndices_iff {p : ℕ} {I : Finset ℕ} {n k : ℕ} :
    k ∈ increasingIndices p I n ↔ k < p ^ n ∧
      StrictMonoOn (fun x : unitInterval ↦ ((sawtoothGen p I)^[n] x : ℝ))
        {x : unitInterval | (k : ℝ) / (p : ℝ) ^ n < x.1 ∧ x.1 < ((k : ℝ) + 1) / (p : ℝ) ^ n} := by
  rw [increasingIndices_def]
  simp

private def isUpBranch (p : ℕ) (I : Finset ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k =>
    let a := k / p ^ n
    let r := k % p ^ n
    if a ∈ I then isUpBranch p I n r else !isUpBranch p I n (p ^ n - 1 - r)

private lemma div_pow_decomp {p n k : ℕ} (hp : 1 ≤ p) (hk : k < p ^ (n + 1)) :
    let a := k / p ^ n
    let r := k % p ^ n
    a * p ^ n + r = k ∧ r < p ^ n ∧ a < p ∧ a * p ^ n ≤ k ∧ k + 1 ≤ (a + 1) * p ^ n := by
  have hpn_pos : 0 < p ^ n := pow_pos hp n
  set a := k / p ^ n
  set r := k % p ^ n
  have hk_eq : a * p ^ n + r = k := by rw [mul_comm]; exact Nat.div_add_mod k (p ^ n)
  have hr_lt : r < p ^ n := Nat.mod_lt k hpn_pos
  have ha_lt : a < p := by
    rw [Nat.div_lt_iff_lt_mul hpn_pos]
    simpa [pow_succ'] using hk
  refine ⟨hk_eq, hr_lt, ha_lt, ?_, ?_⟩
  · rw [← hk_eq]; exact Nat.le_add_right _ _
  · calc
      k + 1 = a * p ^ n + (r + 1) := by rw [← hk_eq, add_assoc]
      _ ≤ a * p ^ n + p ^ n := Nat.add_le_add_left hr_lt _
      _ = (a + 1) * p ^ n := by ring

private lemma sawtoothGen_iterate_apply_Ioo_aux {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (n : ℕ) :
    ∀ {k : ℕ}, k < p ^ n → ∀ {x : unitInterval},
      (k : ℝ) / (p : ℝ) ^ n < x.1 → x.1 < ((k : ℝ) + 1) / (p : ℝ) ^ n →
      ((sawtoothGen p I)^[n] x : ℝ) =
        if isUpBranch p I n k then (p : ℝ) ^ n * x.1 - k
        else (k : ℝ) + 1 - (p : ℝ) ^ n * x.1 := by
  induction n with
  | zero =>
    intro k hk x _ _
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp [isUpBranch]
  | succ n ih =>
    intro k hk x hxL hxR
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have hpn_pos_nat : 0 < p ^ n := pow_pos hp n
    have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by exact_mod_cast hpn_pos_nat
    have hp1_pos : (0 : ℝ) < (p : ℝ) ^ (n + 1) := by positivity
    set a := k / p ^ n
    set r := k % p ^ n
    obtain ⟨hk_eq, hr_lt, ha_lt, hk_ge, hk1_le⟩ :
        a * p ^ n + r = k ∧ r < p ^ n ∧ a < p ∧ a * p ^ n ≤ k ∧ k + 1 ≤ (a + 1) * p ^ n :=
      div_pow_decomp hp hk
    have hx_Ico_aL : (a : ℝ) / p ≤ x.1 := by
      have hle : (a : ℝ) / p ≤ (k : ℝ) / (p : ℝ) ^ (n + 1) := by
        rw [div_le_div_iff₀ hp_pos hp1_pos, pow_succ', ← mul_assoc]
        have : (a : ℝ) * (p : ℝ) ^ n ≤ k := by exact_mod_cast hk_ge
        nlinarith
      exact hle.trans hxL.le
    have hx_Ico_aR : x.1 < ((a : ℝ) + 1) / p := by
      have hle : ((k : ℝ) + 1) / (p : ℝ) ^ (n + 1) ≤ ((a : ℝ) + 1) / p := by
        rw [div_le_div_iff₀ hp1_pos hp_pos, pow_succ', ← mul_assoc]
        have : (k : ℝ) + 1 ≤ ((a : ℝ) + 1) * (p : ℝ) ^ n := by exact_mod_cast hk1_le
        nlinarith
      exact hxR.trans_le hle
    have hg := sawtoothGen_apply_of_Ico hp I ha_lt hx_Ico_aL hx_Ico_aR
    rw [Function.iterate_succ_apply]
    have hk_real : (k : ℝ) = (a : ℝ) * (p : ℝ) ^ n + r := by exact_mod_cast hk_eq.symm
    have hlo : (k : ℝ) < (p : ℝ) ^ (n + 1) * x.1 := by
      rw [div_lt_iff₀ hp1_pos] at hxL
      linarith
    have hhi : (p : ℝ) ^ (n + 1) * x.1 < (k : ℝ) + 1 := by
      rw [lt_div_iff₀ hp1_pos] at hxR
      linarith
    have hpow_succ : (p : ℝ) ^ (n + 1) = (p : ℝ) ^ n * (p : ℝ) := pow_succ (p : ℝ) n
    by_cases haI : a ∈ I
    · have hgx : (sawtoothGen p I x : ℝ) = (p : ℝ) * x.1 - a := by simpa [haI] using hg
      have hgxL : (r : ℝ) / (p : ℝ) ^ n < (sawtoothGen p I x : ℝ) := by
        rw [hgx, div_lt_iff₀ hpn_pos]
        nlinarith [hlo, hk_real, hpow_succ]
      have hgxR : (sawtoothGen p I x : ℝ) < ((r : ℝ) + 1) / (p : ℝ) ^ n := by
        rw [hgx, lt_div_iff₀ hpn_pos]
        nlinarith [hhi, hk_real, hpow_succ]
      have hih := ih hr_lt hgxL hgxR
      rw [hih]
      simp only [isUpBranch, a, r, haI, ↓reduceIte]
      rw [hgx]
      split_ifs <;> nlinarith [hk_real, hpow_succ]
    · have hgx : (sawtoothGen p I x : ℝ) = (a : ℝ) + 1 - (p : ℝ) * x.1 := by
        simpa [haI] using hg
      set r' := p ^ n - 1 - r
      have hle : r ≤ p ^ n - 1 := Nat.le_pred_of_lt hr_lt
      have hr'_lt : r' < p ^ n :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpn_pos_nat zero_lt_one)
      have hr'_real : (r' : ℝ) = (p : ℝ) ^ n - 1 - r := by
        rw [show r' = (p ^ n - 1) - r from rfl, Nat.cast_sub hle, Nat.cast_sub hpn_pos_nat]
        push_cast
        ring
      have hgxL : (r' : ℝ) / (p : ℝ) ^ n < (sawtoothGen p I x : ℝ) := by
        rw [hgx, div_lt_iff₀ hpn_pos]
        nlinarith [hhi, hk_real, hpow_succ, hr'_real]
      have hgxR : (sawtoothGen p I x : ℝ) < ((r' : ℝ) + 1) / (p : ℝ) ^ n := by
        rw [hgx, lt_div_iff₀ hpn_pos]
        nlinarith [hlo, hk_real, hpow_succ, hr'_real]
      have hih := ih hr'_lt hgxL hgxR
      rw [hih]
      simp only [isUpBranch, a, haI, ↓reduceIte]
      change (if isUpBranch p I n r' = true then (p : ℝ) ^ n * (sawtoothGen p I x : ℝ) - r'
          else (r' : ℝ) + 1 - (p : ℝ) ^ n * (sawtoothGen p I x : ℝ)) =
        if (!isUpBranch p I n r') = true then (p : ℝ) ^ (n + 1) * x.1 - k
        else (k : ℝ) + 1 - (p : ℝ) ^ (n + 1) * x.1
      rw [hgx]
      by_cases hbr : isUpBranch p I n r' = true
      · simp only [hbr, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        rw [hr'_real, hk_real, hpow_succ]
        ring
      · have hbr' : isUpBranch p I n r' = false := Bool.eq_false_iff.mpr hbr
        simp only [hbr', Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        rw [hr'_real, hk_real, hpow_succ]
        ring

private lemma mem_increasingIndices_iff_isUpBranch {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ)
    {n k : ℕ} (hk : k < p ^ n) :
    k ∈ increasingIndices p I n ↔ isUpBranch p I n k = true := by
  rw [mem_increasingIndices_iff]
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  constructor
  · rintro ⟨_, hmono⟩
    by_contra hfalse
    have hbr : isUpBranch p I n k = false := Bool.eq_false_iff.mpr hfalse
    have hmem1 : ((k : ℝ) + 1 / 3) / (p : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hpn_pos]
        have : (k : ℝ) + 1 ≤ (p : ℝ) ^ n := by exact_mod_cast hk
        linarith
    have hmem2 : ((k : ℝ) + 2 / 3) / (p : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hpn_pos]
        have : (k : ℝ) + 1 ≤ (p : ℝ) ^ n := by exact_mod_cast hk
        linarith
    let x₁ : unitInterval := ⟨((k : ℝ) + 1 / 3) / (p : ℝ) ^ n, hmem1⟩
    let x₂ : unitInterval := ⟨((k : ℝ) + 2 / 3) / (p : ℝ) ^ n, hmem2⟩
    have hx₁_mem : (k : ℝ) / (p : ℝ) ^ n < x₁.1 ∧ x₁.1 < ((k : ℝ) + 1) / (p : ℝ) ^ n := by
      constructor <;> rw [div_lt_div_iff_of_pos_right hpn_pos] <;> linarith
    have hx₂_mem : (k : ℝ) / (p : ℝ) ^ n < x₂.1 ∧ x₂.1 < ((k : ℝ) + 1) / (p : ℝ) ^ n := by
      constructor <;> rw [div_lt_div_iff_of_pos_right hpn_pos] <;> linarith
    have hx12 : x₁ < x₂ := by
      change x₁.1 < x₂.1
      rw [div_lt_div_iff_of_pos_right hpn_pos]
      linarith
    have hlt := hmono hx₁_mem hx₂_mem hx12
    have hv1 := sawtoothGen_iterate_apply_Ioo_aux hp I n hk hx₁_mem.1 hx₁_mem.2
    have hv2 := sawtoothGen_iterate_apply_Ioo_aux hp I n hk hx₂_mem.1 hx₂_mem.2
    rw [hbr] at hv1 hv2
    simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2
    have hval1 : ((sawtoothGen p I)^[n] x₁ : ℝ) = 2 / 3 := by
      rw [hv1]
      change (k : ℝ) + 1 - (p : ℝ) ^ n * (((k : ℝ) + 1 / 3) / (p : ℝ) ^ n) = 2 / 3
      field_simp
      ring
    have hval2 : ((sawtoothGen p I)^[n] x₂ : ℝ) = 1 / 3 := by
      rw [hv2]
      change (k : ℝ) + 1 - (p : ℝ) ^ n * (((k : ℝ) + 2 / 3) / (p : ℝ) ^ n) = 1 / 3
      field_simp
      ring
    linarith
  · intro htrue
    refine ⟨hk, fun x hx y hy hxy ↦ ?_⟩
    have hvx := sawtoothGen_iterate_apply_Ioo_aux hp I n hk hx.1 hx.2
    have hvy := sawtoothGen_iterate_apply_Ioo_aux hp I n hk hy.1 hy.2
    rw [htrue] at hvx hvy
    simp only [↓reduceIte] at hvx hvy
    dsimp only
    rw [hvx, hvy]
    have hlt : x.1 < y.1 := hxy
    nlinarith

/-- On each open subinterval `(k / p^n, (k + 1) / p^n)`, `(sawtoothGen p I)^[n]` is affine with
slope `+p^n` if `k ∈ increasingIndices p I n` and `-p^n` otherwise. -/
theorem sawtoothGen_iterate_apply_Ioo {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (n : ℕ) {k : ℕ}
    (hk : k < p ^ n) {x : unitInterval} (hxL : (k : ℝ) / (p : ℝ) ^ n < x.1)
    (hxR : x.1 < ((k : ℝ) + 1) / (p : ℝ) ^ n) :
    ((sawtoothGen p I)^[n] x : ℝ) =
      if k ∈ increasingIndices p I n then (p : ℝ) ^ n * x.1 - k
      else (k : ℝ) + 1 - (p : ℝ) ^ n * x.1 := by
  have h := sawtoothGen_iterate_apply_Ioo_aux hp I n hk hxL hxR
  have hiff := mem_increasingIndices_iff_isUpBranch hp I hk
  by_cases hmem : k ∈ increasingIndices p I n
  · have hbr := hiff.mp hmem
    simpa [hmem, hbr] using h
  · have hbr : isUpBranch p I n k = false := Bool.eq_false_iff.mpr (mt hiff.mpr hmem)
    simpa [hmem, hbr] using h

private lemma sawtoothGen_iterate_zero_one_aux {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (m : ℕ) :
    ((sawtoothGen p I)^[m] 0 : ℝ) = (if isUpBranch p I m 0 then 0 else 1) ∧
      ((sawtoothGen p I)^[m] 1 : ℝ) = (if isUpBranch p I m (p ^ m - 1) then 1 else 0) := by
  induction m with
  | zero => simp [isUpBranch]
  | succ m ihm =>
    have hm_pos : 0 < p ^ m := pow_pos hp m
    constructor
    · rw [Function.iterate_succ_apply]
      have h0 : sawtoothGen p I 0 = if 0 ∈ I then 0 else 1 := by
        ext; rw [sawtoothGen_zero hp]; split_ifs <;> simp
      simp only [isUpBranch, Nat.zero_div, Nat.zero_mod, Nat.sub_zero]
      rw [h0]
      by_cases h0I : 0 ∈ I
      · simp only [h0I, ↓reduceIte, ihm.1]
      · simp only [h0I, ↓reduceIte, ihm.2]
        cases hbr : isUpBranch p I m (p ^ m - 1) <;> simp
    · rw [Function.iterate_succ_apply]
      have h1 : sawtoothGen p I 1 = if p - 1 ∈ I then 1 else 0 := by
        ext; rw [sawtoothGen_one hp]; split_ifs <;> simp
      have hpm1 : p ^ (m + 1) - 1 = (p - 1) * p ^ m + (p ^ m - 1) := by
        calc
          p ^ (m + 1) - 1 = p * p ^ m - 1 := by rw [pow_succ']
          _ = (p - 1 + 1) * p ^ m - 1 := by rw [Nat.sub_add_cancel hp]
          _ = (p - 1) * p ^ m + p ^ m - 1 := by rw [add_mul, one_mul]
          _ = (p - 1) * p ^ m + (p ^ m - 1) := Nat.add_sub_assoc hm_pos _
      have ha : (p ^ (m + 1) - 1) / p ^ m = p - 1 := by
        rw [hpm1, mul_comm (p - 1), Nat.mul_add_div hm_pos,
          Nat.div_eq_of_lt (Nat.sub_lt hm_pos zero_lt_one), add_zero]
      have hr : (p ^ (m + 1) - 1) % p ^ m = p ^ m - 1 := by
        rw [hpm1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.sub_lt hm_pos zero_lt_one)]
      simp only [isUpBranch, ha, hr]
      rw [h1]
      by_cases hpI : p - 1 ∈ I
      · simp only [hpI, ↓reduceIte, ihm.2]
      · simp only [hpI, ↓reduceIte, Nat.sub_self, ihm.1]
        cases hbr : isUpBranch p I m 0 <;> simp

/-- Value of `(sawtoothGen p I)^[n]` at `0`. -/
theorem sawtoothGen_iterate_zero {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (n : ℕ) :
    ((sawtoothGen p I)^[n] 0 : ℝ) = if 0 ∈ increasingIndices p I n then 0 else 1 := by
  have h0_lt : 0 < p ^ n := pow_pos hp n
  rw [(sawtoothGen_iterate_zero_one_aux hp I n).1]
  by_cases hmem : 0 ∈ increasingIndices p I n
  · have hbr := (mem_increasingIndices_iff_isUpBranch hp I h0_lt).mp hmem
    simp [hmem, hbr]
  · have hbr : isUpBranch p I n 0 = false :=
      Bool.eq_false_iff.mpr (mt (mem_increasingIndices_iff_isUpBranch hp I h0_lt).mpr hmem)
    simp [hmem, hbr]

/-- Value of `(sawtoothGen p I)^[n]` at `1`. -/
theorem sawtoothGen_iterate_one {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (n : ℕ) :
    ((sawtoothGen p I)^[n] 1 : ℝ) = if p ^ n - 1 ∈ increasingIndices p I n then 1 else 0 := by
  have h_lt : p ^ n - 1 < p ^ n := Nat.sub_lt (pow_pos hp n) zero_lt_one
  rw [(sawtoothGen_iterate_zero_one_aux hp I n).2]
  by_cases hmem : p ^ n - 1 ∈ increasingIndices p I n
  · have hbr := (mem_increasingIndices_iff_isUpBranch hp I h_lt).mp hmem
    simp [hmem, hbr]
  · have hbr : isUpBranch p I n (p ^ n - 1) = false :=
      Bool.eq_false_iff.mpr (mt (mem_increasingIndices_iff_isUpBranch hp I h_lt).mpr hmem)
    simp [hmem, hbr]

/-- At every rational grid point `k / p^n` (`k ≤ p^n`), `(sawtoothGen p I)^[n]` evaluates to `0`
or `1`. -/
theorem sawtoothGen_iterate_div_pow_eq_zero_or_one {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (n : ℕ) :
    ∀ {k : ℕ}, k ≤ p ^ n → ∀ (x : unitInterval), x.1 = (k : ℝ) / (p : ℝ) ^ n →
      ((sawtoothGen p I)^[n] x : ℝ) = 0 ∨ ((sawtoothGen p I)^[n] x : ℝ) = 1 := by
  induction n with
  | zero =>
    intro k hk x hx
    simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at hx ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
    · left; simpa using hx
    · right; simpa using hx
  | succ n ih =>
    intro k hk x hx
    rw [Function.iterate_succ_apply]
    have hpn_pos_nat : 0 < p ^ n := pow_pos hp n
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by exact_mod_cast hpn_pos_nat
    have hp1_pos : (0 : ℝ) < (p : ℝ) ^ (n + 1) := by positivity
    rcases eq_or_lt_of_le hk with rfl | hk_lt
    · have hx1 : x = 1 := Subtype.ext (by rw [hx, Nat.cast_pow, div_self hp1_pos.ne']; simp)
      subst hx1
      have hs1 := sawtoothGen_one hp I
      by_cases hpI : p - 1 ∈ I
      · have hs : sawtoothGen p I 1 = 1 := Subtype.ext (by simp [hs1, hpI])
        rw [hs]
        exact ih (le_refl (p ^ n)) 1 (by simp [div_self hpn_pos.ne'])
      · have hs : sawtoothGen p I 1 = 0 := Subtype.ext (by simp [hs1, hpI])
        rw [hs]
        exact ih (Nat.zero_le _) 0 (by simp)
    · set a := k / p ^ n
      set r := k % p ^ n
      obtain ⟨hk_eq, hr_lt, ha_lt, hk_ge, hk1_le⟩ :
          a * p ^ n + r = k ∧ r < p ^ n ∧ a < p ∧ a * p ^ n ≤ k ∧ k + 1 ≤ (a + 1) * p ^ n :=
        div_pow_decomp hp hk_lt
      have hx_aL : (a : ℝ) / p ≤ x.1 := by
        rw [hx, div_le_div_iff₀ hp_pos hp1_pos, pow_succ', ← mul_assoc]
        have : (a : ℝ) * (p : ℝ) ^ n ≤ k := by exact_mod_cast hk_ge
        nlinarith
      have hx_aR : x.1 < ((a : ℝ) + 1) / p := by
        rw [hx, div_lt_div_iff₀ hp1_pos hp_pos, pow_succ', ← mul_assoc]
        have : (k : ℝ) < ((a + 1 : ℕ) : ℝ) * (p : ℝ) ^ n := by exact_mod_cast hk1_le
        push_cast at this
        nlinarith
      have hg := sawtoothGen_apply_of_Ico hp I ha_lt hx_aL hx_aR
      have hk_real : (k : ℝ) = (a : ℝ) * (p : ℝ) ^ n + r := by exact_mod_cast hk_eq.symm
      have hpow_succ : (p : ℝ) ^ (n + 1) = (p : ℝ) ^ n * (p : ℝ) := pow_succ (p : ℝ) n
      by_cases haI : a ∈ I
      · have hs_eq : (sawtoothGen p I x : ℝ) = (r : ℝ) / (p : ℝ) ^ n := by
          rw [hg]
          simp only [haI, ↓reduceIte, hx]
          field_simp
          rw [hk_real, hpow_succ]
          ring
        exact ih hr_lt.le (sawtoothGen p I x) hs_eq
      · have hr_le : r ≤ p ^ n := hr_lt.le
        have hs_eq : (sawtoothGen p I x : ℝ) = ((p ^ n - r : ℕ) : ℝ) / (p : ℝ) ^ n := by
          rw [hg]
          simp only [haI, ↓reduceIte, hx, Nat.cast_sub hr_le]
          push_cast
          field_simp
          rw [hk_real, hpow_succ]
          ring
        exact ih (Nat.sub_le _ _) (sawtoothGen p I x) hs_eq

/-- At level `n = 0`, `increasingIndices p I 0 = {0}`. -/
@[simp]
theorem increasingIndices_zero (p : ℕ) (I : Finset ℕ) :
    increasingIndices p I 0 = {0} := by
  ext k
  rw [mem_increasingIndices_iff, pow_zero]
  constructor
  · rintro ⟨hk, _⟩
    exact Finset.mem_singleton.mpr (Nat.lt_one_iff.mp hk)
  · intro hk
    rw [Finset.mem_singleton.mp hk]
    exact ⟨Nat.zero_lt_one, fun _ _ _ _ hxy ↦ hxy⟩

/-- At level `n = 1`, `increasingIndices p I 1 = I` whenever `I ⊆ Finset.range p`. -/
theorem increasingIndices_one {p : ℕ} (hp : 1 ≤ p) {I : Finset ℕ} (hI : I ⊆ Finset.range p) :
    increasingIndices p I 1 = I := by
  ext k
  constructor
  · intro hk
    have hk_lt : k < p := by simpa using (mem_increasingIndices_iff.mp hk).1
    rw [mem_increasingIndices_iff_isUpBranch hp I (by simpa using hk_lt)] at hk
    simpa [isUpBranch] using hk
  · intro hkI
    have hk_lt : k < p := Finset.mem_range.mp (hI hkI)
    rw [mem_increasingIndices_iff_isUpBranch hp I (by simpa using hk_lt)]
    simpa [isUpBranch] using hkI

/-- **Proposition `propI` (Increasing Branch Case)**: if `a₁ ∈ I` (with `a₁ < p`, `r < p^n`), then
`a₁ * p^n + r ∈ increasingIndices p I (n + 1)` iff `r ∈ increasingIndices p I n`. -/
theorem propI_mem {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (n : ℕ) {a₁ r : ℕ} (ha₁ : a₁ < p)
    (hr : r < p ^ n) (haI : a₁ ∈ I) :
    a₁ * p ^ n + r ∈ increasingIndices p I (n + 1) ↔ r ∈ increasingIndices p I n := by
  have hk_lt : a₁ * p ^ n + r < p ^ (n + 1) := by
    rw [pow_succ']
    calc
      a₁ * p ^ n + r < a₁ * p ^ n + p ^ n := Nat.add_lt_add_left hr _
      _ = (a₁ + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ ha₁
  rw [mem_increasingIndices_iff_isUpBranch hp I hk_lt, mem_increasingIndices_iff_isUpBranch hp I hr]
  have hpn_pos : 0 < p ^ n := pow_pos hp n
  have ha_div : (a₁ * p ^ n + r) / p ^ n = a₁ := by
    rw [mul_comm a₁ (p ^ n), add_comm, Nat.add_mul_div_left _ _ hpn_pos,
      Nat.div_eq_of_lt hr, zero_add]
  have hr_mod : (a₁ * p ^ n + r) % p ^ n = r := by
    rw [mul_comm a₁ (p ^ n), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp [isUpBranch, ha_div, hr_mod, haI]

/-- **Proposition `propI` (Decreasing Branch Case)**: if `a₁ ∉ I` (with `a₁ < p`, `r < p^n`), then
`a₁ * p^n + r ∈ increasingIndices p I (n + 1)` iff `p^n - 1 - r ∉ increasingIndices p I n`. -/
theorem propI_notMem {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (n : ℕ) {a₁ r : ℕ} (ha₁ : a₁ < p)
    (hr : r < p ^ n) (haI : a₁ ∉ I) :
    a₁ * p ^ n + r ∈ increasingIndices p I (n + 1) ↔
      p ^ n - 1 - r ∉ increasingIndices p I n := by
  have hk_lt : a₁ * p ^ n + r < p ^ (n + 1) := by
    rw [pow_succ']
    calc
      a₁ * p ^ n + r < a₁ * p ^ n + p ^ n := Nat.add_lt_add_left hr _
      _ = (a₁ + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ ha₁
  have hr'_lt : p ^ n - 1 - r < p ^ n := by omega
  rw [mem_increasingIndices_iff_isUpBranch hp I hk_lt,
    mem_increasingIndices_iff_isUpBranch hp I hr'_lt]
  have hpn_pos : 0 < p ^ n := pow_pos hp n
  have ha_div : (a₁ * p ^ n + r) / p ^ n = a₁ := by
    rw [mul_comm a₁ (p ^ n), add_comm, Nat.add_mul_div_left _ _ hpn_pos,
      Nat.div_eq_of_lt hr, zero_add]
  have hr_mod : (a₁ * p ^ n + r) % p ^ n = r := by
    rw [mul_comm a₁ (p ^ n), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp [isUpBranch, ha_div, hr_mod, haI]

private lemma isUpBranch_evenRange_iff {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ∀ {k : ℕ}, k < p ^ n → (isUpBranch p (evenRange p) n k = true ↔ Even k) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa using hk)
    subst hk0
    simp [isUpBranch, Even.zero]
  | succ n ih =>
    intro k hk
    have hpn_pos : 0 < p ^ n := pow_pos hp n
    set a := k / p ^ n
    set r := k % p ^ n
    have hk_eq : a * p ^ n + r = k := by rw [mul_comm]; exact Nat.div_add_mod k (p ^ n)
    have hr_lt : r < p ^ n := Nat.mod_lt k hpn_pos
    have ha_lt : a < p := by
      rw [Nat.div_lt_iff_lt_mul hpn_pos]
      simpa [pow_succ'] using hk
    change (if a ∈ evenRange p then isUpBranch p (evenRange p) n r
        else !isUpBranch p (evenRange p) n (p ^ n - 1 - r)) = true ↔ Even k
    by_cases ha_ev : Even a
    · have haI : a ∈ evenRange p := mem_evenRange.mpr ⟨ha_lt, ha_ev⟩
      simp only [haI, ↓reduceIte]
      rw [ih hr_lt, ← hk_eq]
      exact ⟨fun hr ↦ (ha_ev.mul_right _).add hr,
        fun hk_ev ↦ (Nat.even_add.mp hk_ev).mp (ha_ev.mul_right _)⟩
    · have haI : a ∉ evenRange p := by simp [ha_ev]
      simp only [haI, ↓reduceIte]
      set r' := p ^ n - 1 - r
      have hr_le : r ≤ p ^ n - 1 := Nat.le_pred_of_lt hr_lt
      have hr'_lt : r' < p ^ n :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpn_pos zero_lt_one)
      have hkr' : k + r' = (a + 1) * p ^ n - 1 := by
        have hsub : r + r' = p ^ n - 1 := add_tsub_cancel_of_le hr_le
        calc
          k + r' = a * p ^ n + (r + r') := by rw [← hk_eq, add_assoc]
          _ = a * p ^ n + (p ^ n - 1) := by rw [hsub]
          _ = a * p ^ n + p ^ n - 1 := (Nat.add_sub_assoc hpn_pos _).symm
          _ = (a + 1) * p ^ n - 1 := by rw [add_mul, one_mul]
      have ha1_ev : Even (a + 1) := Nat.even_add_one.mpr ha_ev
      have hmul_pos : 0 < (a + 1) * p ^ n := mul_pos (Nat.succ_pos a) hpn_pos
      have hnot_ev_sum : ¬ Even (k + r') := by
        intro h
        have h1 : Even (k + r' + 1) := by
          rw [hkr', Nat.sub_add_cancel hmul_pos]
          exact ha1_ev.mul_right _
        exact (Nat.even_add_one.mp h1) h
      rw [Nat.even_add] at hnot_ev_sum
      have hbr_iff : (!isUpBranch p (evenRange p) n r') = true ↔ ¬ Even r' := by
        rw [← ih hr'_lt]
        cases isUpBranch p (evenRange p) n r' <;> simp
      rw [hbr_iff]
      exact ⟨fun hnr' ↦ by_contra fun hnk ↦ hnot_ev_sum (iff_of_false hnk hnr'),
        fun hk_ev hr'_ev ↦ hnot_ev_sum (iff_of_true hk_ev hr'_ev)⟩

/-- For `sawtooth p` (`I = evenRange p`), `increasingIndices p (evenRange p) n = evenRange (p ^ n)`.
-/
theorem increasingIndices_evenRange {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    increasingIndices p (evenRange p) n = evenRange (p ^ n) := by
  ext k
  rw [mem_evenRange]
  constructor
  · intro hk
    have hk_lt : k < p ^ n := (mem_increasingIndices_iff.mp hk).1
    refine ⟨hk_lt, ?_⟩
    exact (isUpBranch_evenRange_iff hp n hk_lt).mp
      ((mem_increasingIndices_iff_isUpBranch hp (evenRange p) hk_lt).mp hk)
  · rintro ⟨hk_lt, hk_ev⟩
    exact (mem_increasingIndices_iff_isUpBranch hp (evenRange p) hk_lt).mpr
      ((isUpBranch_evenRange_iff hp n hk_lt).mpr hk_ev)

private lemma sawtooth_iterate_div_pow {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ∀ {k : ℕ}, k ≤ p ^ n → ∀ (x : unitInterval), x.1 = (k : ℝ) / (p : ℝ) ^ n →
      ((sawtooth p)^[n] x : ℝ) = if Even k then 0 else 1 := by
  induction n with
  | zero =>
    intro k hk x hx
    simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at hx ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
    · simp [hx, Even.zero]
    · simp [hx]
  | succ n ih =>
    intro k hk x hx
    rw [Function.iterate_succ_apply]
    have hpn_pos_nat : 0 < p ^ n := pow_pos hp n
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by exact_mod_cast hpn_pos_nat
    have hp1_pos : (0 : ℝ) < (p : ℝ) ^ (n + 1) := by positivity
    rcases eq_or_lt_of_le hk with rfl | hk_lt
    · have hx1 : x = 1 := Subtype.ext (by
        rw [hx, Nat.cast_pow, div_self hp1_pos.ne']
        simp)
      subst hx1
      have hs1 := sawtooth_one hp
      have hnot_ev_pred : ¬ Even (p - 1) ↔ Even p := by
        have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp
        conv_rhs => rw [← hp_sub, Nat.even_add_one]
      by_cases hp_ev : Even p
      · have hnot : ¬ Even (p - 1) := hnot_ev_pred.mpr hp_ev
        have hs0 : sawtooth p 1 = 0 := Subtype.ext (by simp [hs1, hnot])
        rw [hs0, ih (Nat.zero_le _) 0 (by simp)]
        have hpn1 : Even (p ^ (n + 1)) := hp_ev.pow_of_ne_zero (Nat.succ_ne_zero n)
        simp [hpn1, Even.zero]
      · have hev : Even (p - 1) := by_contra (mt hnot_ev_pred.mp hp_ev)
        have hs1' : sawtooth p 1 = 1 := Subtype.ext (by simp [hs1, hev])
        rw [hs1', ih (le_refl (p ^ n)) 1 (by simp [div_self hpn_pos.ne'])]
        have hnot1 : ¬ Even (p ^ n) := fun h ↦ hp_ev (Nat.even_pow.mp h).1
        have hnot2 : ¬ Even (p ^ (n + 1)) := fun h ↦ hp_ev (Nat.even_pow.mp h).1
        simp [hnot1, hnot2]
    · set a := k / p ^ n
      set r := k % p ^ n
      obtain ⟨hk_eq, hr_lt, ha_lt, hk_ge, hk1_le⟩ :
          a * p ^ n + r = k ∧ r < p ^ n ∧ a < p ∧ a * p ^ n ≤ k ∧ k + 1 ≤ (a + 1) * p ^ n :=
        div_pow_decomp hp hk_lt
      have hx_aL : (a : ℝ) / p ≤ x.1 := by
        rw [hx, div_le_div_iff₀ hp_pos hp1_pos, pow_succ', ← mul_assoc]
        have : (a : ℝ) * (p : ℝ) ^ n ≤ k := by exact_mod_cast hk_ge
        nlinarith
      have hx_aR : x.1 ≤ ((a : ℝ) + 1) / p := by
        rw [hx, div_le_div_iff₀ hp1_pos hp_pos, pow_succ', ← mul_assoc]
        have : (k : ℝ) ≤ (a : ℝ) * (p : ℝ) ^ n + (p : ℝ) ^ n := by
          have hle_k : k ≤ (a + 1) * p ^ n := Nat.le_of_succ_le hk1_le
          have hreal : (k : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * (p : ℝ) ^ n := by exact_mod_cast hle_k
          push_cast at hreal
          linarith
        nlinarith
      have hk_real : (k : ℝ) = (a : ℝ) * (p : ℝ) ^ n + r := by exact_mod_cast hk_eq.symm
      have hpow_succ : (p : ℝ) ^ (n + 1) = (p : ℝ) ^ n * (p : ℝ) := pow_succ (p : ℝ) n
      by_cases ha_ev : Even a
      · have hs := sawtooth_apply_of_even hp ha_lt ha_ev hx_aL hx_aR
        have hs_eq : (sawtooth p x : ℝ) = (r : ℝ) / (p : ℝ) ^ n := by
          rw [hs, hx]
          field_simp
          rw [hk_real, hpow_succ]
          ring
        rw [ih hr_lt.le (sawtooth p x) hs_eq]
        have hev_iff : Even r ↔ Even k := by
          rw [← hk_eq]
          exact ⟨fun hr ↦ (ha_ev.mul_right _).add hr,
            fun h ↦ (Nat.even_add.mp h).mp (ha_ev.mul_right _)⟩
        simp [hev_iff]
      · have hs := sawtooth_apply_of_odd hp ha_lt (Nat.not_even_iff_odd.mp ha_ev) hx_aL hx_aR
        have hr_le : r ≤ p ^ n := hr_lt.le
        have hs_eq : (sawtooth p x : ℝ) = ((p ^ n - r : ℕ) : ℝ) / (p : ℝ) ^ n := by
          rw [hs, hx, Nat.cast_sub hr_le]
          push_cast
          field_simp
          rw [hk_real, hpow_succ]
          ring
        rw [ih (Nat.sub_le _ _) (sawtooth p x) hs_eq]
        have hsum : k + (p ^ n - r) = (a + 1) * p ^ n := by
          rw [← hk_eq, add_assoc, add_tsub_cancel_of_le hr_le]
          ring
        have hsum_ev : Even (k + (p ^ n - r)) := by
          rw [hsum]
          exact (Nat.even_add_one.mpr ha_ev).mul_right _
        have hev_iff : Even (p ^ n - r) ↔ Even k := by
          rw [Nat.even_add] at hsum_ev
          exact hsum_ev.symm
        simp [hev_iff]

/-- The `n`-th iterate of `sawtooth p` equals `sawtooth (p ^ n)` ($g_p^n = g_{p^n}$). -/
theorem sawtooth_iterate_eq_sawtooth_pow {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (sawtooth p)^[n] = sawtooth (p ^ n) := by
  ext x
  have hfn : sawtooth p = sawtoothGen p (evenRange p) := funext (sawtooth_def p)
  have hpn_pos_nat : 1 ≤ p ^ n := Nat.one_le_pow n p hp
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by exact_mod_cast hpn_pos_nat
  by_cases hx1 : x = 1
  · subst hx1
    rw [hfn, sawtoothGen_iterate_one hp, increasingIndices_evenRange hp, sawtooth_one hpn_pos_nat]
    have hlt : p ^ n - 1 < p ^ n := Nat.sub_lt hpn_pos_nat zero_lt_one
    simp [hlt]
  · have hx_lt : x.1 < 1 := lt_of_le_of_ne x.2.2 (fun h ↦ hx1 (Subtype.ext (by simp [h])))
    set k := ⌊(p : ℝ) ^ n * x.1⌋₊
    have hk_lt : k < p ^ n := by
      rw [Nat.floor_lt (mul_nonneg hpn_pos.le x.2.1), Nat.cast_pow]
      exact mul_lt_of_lt_one_right hpn_pos hx_lt
    have hkL : (k : ℝ) / (p : ℝ) ^ n ≤ x.1 := by
      rw [div_le_iff₀ hpn_pos, mul_comm]
      exact Nat.floor_le (mul_nonneg hpn_pos.le x.2.1)
    have hkR : x.1 < ((k : ℝ) + 1) / (p : ℝ) ^ n := by
      rw [lt_div_iff₀ hpn_pos, mul_comm]
      exact Nat.lt_floor_add_one ((p : ℝ) ^ n * x.1)
    have hkL' : (k : ℝ) / ((p ^ n : ℕ) : ℝ) ≤ x.1 := by simpa using hkL
    have hkR' : x.1 ≤ ((k : ℝ) + 1) / ((p ^ n : ℕ) : ℝ) := by simpa using hkR.le
    rcases lt_or_eq_of_le hkL with hlt | heq
    · have lhs := sawtoothGen_iterate_apply_Ioo hp (evenRange p) n hk_lt hlt hkR
      rw [increasingIndices_evenRange hp] at lhs
      rw [hfn, lhs]
      by_cases hk_ev : Even k
      · have rhs := sawtooth_apply_of_even hpn_pos_nat hk_lt hk_ev hkL' hkR'
        simpa [hk_lt, hk_ev] using rhs.symm
      · have rhs :=
          sawtooth_apply_of_odd hpn_pos_nat hk_lt (Nat.not_even_iff_odd.mp hk_ev) hkL' hkR'
        simpa [hk_lt, hk_ev] using rhs.symm
    · have lhs := sawtooth_iterate_div_pow hp n hk_lt.le x heq.symm
      rw [lhs]
      by_cases hk_ev : Even k
      · have rhs := sawtooth_apply_of_even hpn_pos_nat hk_lt hk_ev hkL' hkR'
        rw [rhs, ← heq]
        simp only [hk_ev, ↓reduceIte]
        push_cast
        field_simp
        ring
      · have rhs :=
          sawtooth_apply_of_odd hpn_pos_nat hk_lt (Nat.not_even_iff_odd.mp hk_ev) hkL' hkR'
        rw [rhs, ← heq]
        simp only [hk_ev, ↓reduceIte]
        push_cast
        field_simp
        ring

private lemma increasingIndices_eq_filter_isUpBranch {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (n : ℕ) :
    increasingIndices p I n =
      (Finset.range (p ^ n)).filter (fun k ↦ isUpBranch p I n k = true) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hk
    have hk_lt : k < p ^ n := (mem_increasingIndices_iff.mp hk).1
    exact ⟨hk_lt, (mem_increasingIndices_iff_isUpBranch hp I hk_lt).mp hk⟩
  · rintro ⟨hk_lt, hbr⟩
    exact (mem_increasingIndices_iff_isUpBranch hp I hk_lt).mpr hbr

/-- **Example 6.11 ($I_{3^2}$ for $I = \{2\}$)**: $I_{3^2} = \{1, 2, 4, 5, 8\}$. -/
theorem increasingIndices_three_two_singleton_two :
    increasingIndices 3 {2} 2 = {1, 2, 4, 5, 8} := by
  rw [increasingIndices_eq_filter_isUpBranch (by decide) {2} 2]
  decide

/-- **Example 6.11 ($I_{3^3}$ for $I = \{2\}$)**:
$I_{3^3} = \{1, 2, 5, 8, 10, 11, 14, 17, 19, 20, 22, 23, 26\}$. -/
theorem increasingIndices_three_three_singleton_two :
    increasingIndices 3 {2} 3 = {1, 2, 5, 8, 10, 11, 14, 17, 19, 20, 22, 23, 26} := by
  rw [increasingIndices_eq_filter_isUpBranch (by decide) {2} 3]
  decide

end Papers.arxiv_2111_13745
