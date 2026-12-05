module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Ayers, Dmitry Dmitrishin, Ami
   Radunskaya, Alexander Stokolos, Constantine Stokolos, "Search for Invariant Sets of the
   Generalized Tent Map", arXiv:2111.08904, https://arxiv.org/abs/2111.08904. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2111_08904.TentControl

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card

/-!
# Periodic Orbit Counting and Stabilization of Subcycles

This module formalizes periodic orbit enumeration and subcycle local asymptotic stability for the
generalized tent map `Papers.arxiv_2111_08904.genTentMap` (`arXiv:2111.08904`, Section 5):

1. **Counting periodic points and primitive cycles**: for $H \ge 2$ and $T \ge 1$, every
   $T$-periodic point lies in $[0, 1]$, and symbolic itinerary coding via the two inverse branches
   yields an explicit bijection $(\mathrm{Fin}\,T \to \mathrm{Fin}\,2) \simeq
   \{x \in \mathbb{R} \mid f^T(x) = x\}$, giving $2^T$ periodic points, Möbius inversion and
   prime-factor inclusion-exclusion formulas for primitive period-$T$ point counts, Gauss's
   divisibility theorem $T \mid N_T$, and the prime-period formula $(2^p - 2) / p$.
2. **Stabilization and instability of subcycles**: for $\tau \mid T$ and $H \ge 2$, a $\tau$-cycle
   of `genTentMap H` with multiplier $\mu_\tau$ is locally asymptotically stable under
   `tentControlMap H T ϑ` in the positive-parameter window when $\mu_\tau > 0$ or $T / \tau$ is
   even (and unstable when $\mu_\tau < 0$ and $T / \tau$ is odd), and locally asymptotically stable
   in the negative-parameter window when $\mu_\tau < 0$ and $T / \tau$ is odd (and unstable when
   $\mu_\tau > 0$ or $T / \tau$ is even), together with an explicit counterexample at
   $(H, T, \vartheta) = (3, 2, 9/10)$ and $\eta = (0)$.

## Main declarations

* `Papers.arxiv_2111_08904.isPeriodicPt_genTentMap_mem_Icc`,
  `Papers.arxiv_2111_08904.finite_periodicPts_genTentMap`,
  `Papers.arxiv_2111_08904.ncard_periodicPts_genTentMap`,
  `Papers.arxiv_2111_08904.ncard_periodicPts_genTentMap_Icc`,
  `Papers.arxiv_2111_08904.primitivePeriodicPtsCount`,
  `Papers.arxiv_2111_08904.primitivePeriodicPtsCount_def`,
  `Papers.arxiv_2111_08904.sum_divisors_primitivePeriodicPtsCount`,
  `Papers.arxiv_2111_08904.primitivePeriodicPtsCount_eq_moebius_sum`,
  `Papers.arxiv_2111_08904.dvd_primitivePeriodicPtsCount`,
  `Papers.arxiv_2111_08904.primitiveCycleCount_prime`,
  `Papers.arxiv_2111_08904.moebius_div_sum_eq_primeFactors_powerset`.
* `Papers.arxiv_2111_08904.subcycle_locallyAsymptoticallyStable_of_posParam`,
  `Papers.arxiv_2111_08904.not_subcycle_locallyAsymptoticallyStable_of_posParam`,
  `Papers.arxiv_2111_08904.subcycle_locallyAsymptoticallyStable_of_negParam`,
  `Papers.arxiv_2111_08904.not_subcycle_locallyAsymptoticallyStable_of_negParam`,
  `Papers.arxiv_2111_08904.subcycle_thm_typo_counterexample`.

## Source correspondence

Corresponds to `Tent.tex` (`arXiv:2111.08904`),
Section `\label{sec:Subcycles}`:
* Periodic point counts, Möbius inversion, Gauss's divisibility, and prime cycle counts:
  `Papers.arxiv_2111_08904.isPeriodicPt_genTentMap_mem_Icc`,
  `Papers.arxiv_2111_08904.ncard_periodicPts_genTentMap`,
  `Papers.arxiv_2111_08904.ncard_periodicPts_genTentMap_Icc`,
  `Papers.arxiv_2111_08904.primitivePeriodicPtsCount`,
  `Papers.arxiv_2111_08904.sum_divisors_primitivePeriodicPtsCount`,
  `Papers.arxiv_2111_08904.primitivePeriodicPtsCount_eq_moebius_sum`,
  `Papers.arxiv_2111_08904.dvd_primitivePeriodicPtsCount`,
  `Papers.arxiv_2111_08904.primitiveCycleCount_prime`,
  `Papers.arxiv_2111_08904.moebius_div_sum_eq_primeFactors_powerset`.
* Theorem `\label{t4}` (repaired subcycle stabilization and instability):
  `Papers.arxiv_2111_08904.subcycle_locallyAsymptoticallyStable_of_posParam`,
  `Papers.arxiv_2111_08904.not_subcycle_locallyAsymptoticallyStable_of_posParam`,
  `Papers.arxiv_2111_08904.subcycle_locallyAsymptoticallyStable_of_negParam`,
  `Papers.arxiv_2111_08904.not_subcycle_locallyAsymptoticallyStable_of_negParam`,
  `Papers.arxiv_2111_08904.subcycle_thm_typo_counterexample`.

## Formalization Notes

* In Section `\label{sec:Subcycles}`, the first sentence of Theorem `\label{t4}` cites condition
  `(\ref{inn})` (the negative-multiplier interval) instead of `(\ref{inp})` (the
  positive-multiplier interval), whereas the proof (`Cases b, c, d`) uses `(\ref{inp})`.
  At $H = 3$, $T = 2$, $\vartheta = 9/10 \in (\mathrm{negParamLower}\ 3\ 2,
  \mathrm{negParamUpper}\ 3\ 2)$, the $1$-cycle $\eta = (0)$ has positive multiplier $\mu_1 = 3$
  yet is unstable under `tentControlMap 3 2 (9 / 10)`
  (`Papers.arxiv_2111_08904.subcycle_thm_typo_counterexample`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2111_08904

/-! ### Section 1: Counting periodic points and primitive cycles -/

section PeriodicPointCounting

private lemma two_le_pow_pos {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) : 2 ≤ H ^ T :=
  calc (2 : ℝ) ≤ H := hH
    _ = H ^ 1 := (pow_one H).symm
    _ ≤ H ^ T := pow_le_pow_right₀ (by linarith) hT

private lemma not_isPeriodicPt_half {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    ¬ Function.IsPeriodicPt (genTentMap H) T (1 / 2) := by
  intro hper; rw [Function.IsPeriodicPt, Function.IsFixedPt] at hper
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hT) with hT1 | hT2
  · rw [← hT1, Function.iterate_one, genTentMap_half] at hper; linarith
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, T = m + 2 := ⟨T - 2, by omega⟩
    rw [Function.iterate_succ_apply, genTentMap_half,
      iterate_genTentMap_of_ge_one (by linarith) (by linarith) (by omega)] at hper
    linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith : 0 ≤ H) (m + 1))
      (by linarith : 1 - H / 2 ≤ 0)]

/-- Every $T$-periodic point ($T \ge 1$) of `genTentMap H` for $H \ge 2$ lies in $[0, 1]$. -/
theorem isPeriodicPt_genTentMap_mem_Icc {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) {x : ℝ}
    (hx : Function.IsPeriodicPt (genTentMap H) T x) :
    x ∈ Set.Icc 0 1 := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt] at hx
  have hHT : 2 ≤ H ^ T := two_le_pow_pos hH hT
  refine ⟨?_, ?_⟩
  · by_contra hx0; have hxlt : x < 0 := lt_of_not_ge hx0
    rw [iterate_genTentMap_of_nonpos (by linarith) hxlt.le T] at hx
    exact hxlt.ne ((mul_eq_zero.mp (by linarith : (H ^ T - 1) * x = 0)).resolve_left (by linarith))
  · by_contra hx1; have hxgt : 1 < x := lt_of_not_ge hx1
    rw [iterate_genTentMap_of_ge_one (by linarith) hxgt.le hT] at hx
    linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith : 0 ≤ H) T)
      (by linarith : 1 - x ≤ 0)]

private noncomputable def tentBranchInv (H : ℝ) (b : Fin 2) (y : ℝ) : ℝ :=
  if b = 0 then y / H else 1 - y / H

private lemma tentBranchInv_zero (H y : ℝ) : tentBranchInv H 0 y = y / H := rfl

private lemma tentBranchInv_one (H y : ℝ) : tentBranchInv H 1 y = 1 - y / H := rfl

private lemma tentBranchInv_mem_Icc {H : ℝ} (hH : 2 ≤ H) (b : Fin 2) {y : ℝ}
    (hy : y ∈ Set.Icc 0 1) :
    tentBranchInv H b y ∈ Set.Icc 0 1 := by
  have hyH1 : y / H ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by nlinarith [hy.2])
  rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb | hb
  · obtain rfl : b = 0 := Fin.ext hb
    rw [tentBranchInv_zero]; exact ⟨div_nonneg hy.1 (by linarith), hyH1.trans (by norm_num)⟩
  · obtain rfl : b = 1 := Fin.ext hb
    rw [tentBranchInv_one]; exact ⟨by linarith, by linarith [div_nonneg hy.1 (by linarith : 0 ≤ H)]⟩

private lemma genTentMap_tentBranchInv {H : ℝ} (hH : 2 ≤ H) (b : Fin 2) {y : ℝ}
    (hy : y ∈ Set.Icc 0 1) :
    genTentMap H (tentBranchInv H b y) = y := by
  have hyH1 : y / H ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by nlinarith [hy.2])
  rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb | hb
  · obtain rfl : b = 0 := Fin.ext hb
    rw [tentBranchInv_zero, genTentMap_of_le_half hyH1]; field_simp [show H ≠ 0 by linarith]
  · obtain rfl : b = 1 := Fin.ext hb
    rw [tentBranchInv_one, genTentMap_of_half_le (by linarith)]
    field_simp [show H ≠ 0 by linarith]; ring

private lemma tentBranchInv_genTentMap {H : ℝ} (hH : 2 ≤ H) (x : ℝ) :
    tentBranchInv H (if x < 1 / 2 then 0 else 1) (genTentMap H x) = x := by
  split_ifs with h
  · rw [tentBranchInv_zero, genTentMap_of_le_half h.le]; field_simp [show H ≠ 0 by linarith]
  · rw [tentBranchInv_one, genTentMap_of_half_le (le_of_not_gt h)]
    field_simp [show H ≠ 0 by linarith]; ring

private noncomputable def tentBranchWord (H : ℝ) {T : ℕ} (hT : 0 < T) (w : Fin T → Fin 2) :
    ℕ → ℝ → ℝ
  | 0, y => y
  | k + 1, y => tentBranchInv H (w ⟨k % T, Nat.mod_lt k hT⟩) (tentBranchWord H hT w k y)

private lemma tentBranchWord_mem_Icc {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    (w : Fin T → Fin 2) (k : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    tentBranchWord H hT w k y ∈ Set.Icc 0 1 := by
  induction k with
  | zero => exact hy
  | succ k ih => exact tentBranchInv_mem_Icc hH _ ih

private lemma iterate_genTentMap_tentBranchWord {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    (w : Fin T → Fin 2) {m n : ℕ} (hmn : m ≤ n) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    (genTentMap H)^[m] (tentBranchWord H hT w n y) = tentBranchWord H hT w (n - m) y := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, tentBranchWord,
      genTentMap_tentBranchInv hH _ (tentBranchWord_mem_Icc hH hT w k hy)]
    simpa only [Nat.succ_sub_succ_eq_sub] using ih (Nat.le_of_succ_le_succ hmn)

private lemma tentBranchWord_affine {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    (w : Fin T → Fin 2) (k : ℕ) :
    ∃ s : ℝ, |s| = (1 / H) ^ k ∧
      ∀ y : ℝ, tentBranchWord H hT w k y = tentBranchWord H hT w k 0 + s * y := by
  induction k with
  | zero => exact ⟨1, by simp, fun y ↦ by simp [tentBranchWord]⟩
  | succ k ih =>
    obtain ⟨s, hs_abs, hs_eq⟩ := ih
    let b := w ⟨k % T, Nat.mod_lt k hT⟩
    rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb | hb
    · have hb0 : b = 0 := Fin.ext hb
      refine ⟨s / H, by rw [abs_div, abs_of_pos (by linarith : 0 < H), hs_abs, pow_succ]; ring,
        fun y ↦ by change tentBranchInv H b _ = tentBranchInv H b _ + _; rw [hb0,
          tentBranchInv_zero, tentBranchInv_zero, hs_eq y, hs_eq 0]; ring⟩
    · have hb1 : b = 1 := Fin.ext hb
      refine ⟨-s / H,
        by rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < H), hs_abs, pow_succ]; ring,
        fun y ↦ by change tentBranchInv H b _ = tentBranchInv H b _ + _; rw [hb1,
          tentBranchInv_one, tentBranchInv_one, hs_eq y, hs_eq 0]; ring⟩

private lemma existsUnique_fixedPt_tentBranchWord {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    (w : Fin T → Fin 2) :
    ∃! x : ℝ, tentBranchWord H hT w T x = x := by
  obtain ⟨s, hs_abs, hs_eq⟩ := tentBranchWord_affine hH hT w T
  have hs_le : |s| ≤ 1 / 2 := by
    rw [hs_abs]
    have h1 := pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hH) T
    have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hT
    linarith [pow_one (1 / 2 : ℝ)]
  have hlt : s < 1 := (le_abs_self s).trans_lt (hs_le.trans_lt (by norm_num))
  have h1s : 1 - s ≠ 0 := by linarith
  let c := tentBranchWord H hT w T 0
  refine ⟨c / (1 - s), ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [hs_eq (c / (1 - s))]; field_simp [h1s]; ring
  · dsimp only at hy; rw [hs_eq y] at hy; exact eq_div_of_mul_eq h1s (by linarith)

private lemma fixedPt_tentBranchWord_mem_Icc {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    (w : Fin T → Fin 2) {x : ℝ} (hx : tentBranchWord H hT w T x = x) :
    x ∈ Set.Icc 0 1 := by
  obtain ⟨s, hs_abs, hs_eq⟩ := tentBranchWord_affine hH hT w T
  have hs_lt : |s| < 1 := by
    rw [hs_abs]
    have hpow := (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by norm_num) hH) T).trans
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hT)
    linarith [pow_one (1 / 2 : ℝ)]
  have h0_mem := tentBranchWord_mem_Icc hH hT w T (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
  have h1_mem := tentBranchWord_mem_Icc hH hT w T (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
  have hdiff : ∀ u v : ℝ,
      |tentBranchWord H hT w T u - tentBranchWord H hT w T v| = |s| * |u - v| := fun u v ↦ by
    rw [hs_eq u, hs_eq v, show tentBranchWord H hT w T 0 + s * u -
      (tentBranchWord H hT w T 0 + s * v) = s * (u - v) by ring, abs_mul]
  refine ⟨?_, ?_⟩
  · by_contra hx0; have hxlt : x < 0 := lt_of_not_ge hx0
    have hd := hdiff x 0
    rw [hx, sub_zero, abs_of_neg hxlt, abs_of_nonpos (by linarith [h0_mem.1])] at hd
    linarith [mul_lt_mul_of_pos_right hs_lt (by linarith : 0 < -x), h0_mem.1]
  · by_contra hx1; have hxgt : 1 < x := lt_of_not_ge hx1
    have hd := hdiff x 1
    rw [hx, abs_of_pos (by linarith [h1_mem.2]), abs_of_pos (by linarith : 0 < x - 1)] at hd
    linarith [mul_lt_mul_of_pos_right hs_lt (by linarith : 0 < x - 1), h1_mem.2]

private noncomputable def periodicPtsTentEquiv {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    (Fin T → Fin 2) ≃ {x : ℝ | Function.IsPeriodicPt (genTentMap H) T x} where
  toFun w :=
    let x := Classical.choose (existsUnique_fixedPt_tentBranchWord hH hT w)
    have hx := (Classical.choose_spec (existsUnique_fixedPt_tentBranchWord hH hT w)).1
    ⟨x, by
      change (genTentMap H)^[T] x = x
      have hiter := iterate_genTentMap_tentBranchWord hH hT w (le_refl T)
        (fixedPt_tentBranchWord_mem_Icc hH hT w hx)
      rwa [hx, Nat.sub_self, tentBranchWord] at hiter⟩
  invFun x := fun k ↦ if (genTentMap H)^[T - 1 - k.1] x.1 < 1 / 2 then 0 else 1
  left_inv w := by
    ext k; dsimp only
    set x := Classical.choose (existsUnique_fixedPt_tentBranchWord hH hT w)
    have hx := (Classical.choose_spec (existsUnique_fixedPt_tentBranchWord hH hT w)).1
    have hx_mem := fixedPt_tentBranchWord_mem_Icc hH hT w hx
    have hx_per : (genTentMap H)^[T] x = x := by
      have hiter := iterate_genTentMap_tentBranchWord hH hT w (le_refl T) hx_mem
      rwa [hx, Nat.sub_self, tentBranchWord] at hiter
    have hstep : (genTentMap H)^[T - 1 - k.1] x = tentBranchWord H hT w (k.1 + 1) x := by
      have hiter := iterate_genTentMap_tentBranchWord hH hT w (by omega : T - 1 - k.1 ≤ T) hx_mem
      rwa [hx, show T - (T - 1 - k.1) = k.1 + 1 by omega] at hiter
    have hne_half : (genTentMap H)^[T - 1 - k.1] x ≠ 1 / 2 := fun heq ↦
      not_isPeriodicPt_half hH hT (by
        change (genTentMap H)^[T] (1 / 2) = 1 / 2
        rw [← heq, ← Function.iterate_add_apply, add_comm T, Function.iterate_add_apply, hx_per])
    have hwk_mem := tentBranchWord_mem_Icc hH hT w k.1 hx_mem
    have hval : (genTentMap H)^[T - 1 - k.1] x =
        tentBranchInv H (w k) (tentBranchWord H hT w k.1 x) := by
      rw [hstep, tentBranchWord, show (⟨k.1 % T, Nat.mod_lt k.1 hT⟩ : Fin T) = k from
        Fin.ext (Nat.mod_eq_of_lt k.isLt)]
    have hdiv : tentBranchWord H hT w k.1 x / H ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith [hwk_mem.2])
    rcases (by omega : (w k).1 = 0 ∨ (w k).1 = 1) with hk0 | hk1
    · have hwk : w k = 0 := Fin.ext hk0
      have hlt : (genTentMap H)^[T - 1 - k.1] x < 1 / 2 :=
        lt_of_le_of_ne (by rwa [hval, hwk, tentBranchInv_zero]) hne_half
      rw [hwk]; split_ifs with hlt' <;> [rfl; exact absurd hlt hlt']
    · have hwk : w k = 1 := Fin.ext hk1
      have hge : 1 / 2 ≤ (genTentMap H)^[T - 1 - k.1] x := by
        rw [hval, hwk, tentBranchInv_one]; linarith
      rw [hwk]; split_ifs with hlt' <;> [exact absurd hlt' (not_lt_of_ge hge); rfl]
  right_inv x := by
    ext; dsimp only; have hx_per : (genTentMap H)^[T] x.1 = x.1 := x.2
    let w : Fin T → Fin 2 := fun k ↦ if (genTentMap H)^[T - 1 - k.1] x.1 < 1 / 2 then 0 else 1
    have hword : ∀ m : ℕ, m ≤ T → tentBranchWord H hT w m x.1 = (genTentMap H)^[T - m] x.1 := by
      intro m hm; induction m with
      | zero => simp only [tentBranchWord, Nat.sub_zero, hx_per]
      | succ m ih =>
        have hmod : (⟨m % T, Nat.mod_lt m hT⟩ : Fin T) = ⟨m, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
        rw [tentBranchWord, ih (Nat.le_of_lt hm), hmod,
          show T - m = (T - 1 - m) + 1 by omega, Function.iterate_succ_apply']
        have hif : (if (genTentMap H)^[T - 1 - m] x.1 < 1 / 2 then (0 : Fin 2) else 1) =
            w ⟨m, hm⟩ := rfl
        rw [← hif, ← Nat.sub_sub, Nat.sub_right_comm T 1 m]
        exact tentBranchInv_genTentMap hH ((genTentMap H)^[T - m - 1] x.1)
    have hfix : tentBranchWord H hT w T x.1 = x.1 := by
      simpa only [Nat.sub_self, Function.iterate_zero, id_eq] using hword T (le_refl T)
    exact ((Classical.choose_spec (existsUnique_fixedPt_tentBranchWord hH hT w)).2 x.1 hfix).symm

/-- For $H \ge 2$ and $T \ge 1$, the set of $T$-periodic points of `genTentMap H` is finite. -/
theorem finite_periodicPts_genTentMap {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    {x : ℝ | Function.IsPeriodicPt (genTentMap H) T x}.Finite := by
  have : Finite {x : ℝ | Function.IsPeriodicPt (genTentMap H) T x} :=
    Finite.of_equiv (Fin T → Fin 2) (periodicPtsTentEquiv hH hT)
  exact Set.toFinite _

/-- For $H \ge 2$ and $T \ge 1$, the set of $T$-periodic points of `genTentMap H` has cardinality
$2^T$. -/
theorem ncard_periodicPts_genTentMap {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    {x : ℝ | Function.IsPeriodicPt (genTentMap H) T x}.ncard = 2 ^ T := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (periodicPtsTentEquiv hH hT).symm, Nat.card_fun,
    Nat.card_fin, Nat.card_fin]

/-- For $H \ge 2$ and $T \ge 1$, the set of $T$-periodic points of `genTentMap H` in $[0, 1]$ has
cardinality $2^T$. -/
theorem ncard_periodicPts_genTentMap_Icc {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    {x ∈ Set.Icc (0 : ℝ) 1 | Function.IsPeriodicPt (genTentMap H) T x}.ncard = 2 ^ T := by
  have hset :
      {x ∈ Set.Icc (0 : ℝ) 1 | Function.IsPeriodicPt (genTentMap H) T x} =
        {x : ℝ | Function.IsPeriodicPt (genTentMap H) T x} :=
    Set.ext fun x ↦ ⟨fun hx ↦ hx.2, fun hx ↦ ⟨isPeriodicPt_genTentMap_mem_Icc hH hT hx, hx⟩⟩
  rw [hset, ncard_periodicPts_genTentMap hH hT]

/-- Number of points in $\mathbb{R}$ having minimal period $T$ under `genTentMap H`. -/
noncomputable def primitivePeriodicPtsCount (H : ℝ) (T : ℕ) : ℕ :=
  {x : ℝ | Function.minimalPeriod (genTentMap H) x = T}.ncard

/-- Definitional equality for `primitivePeriodicPtsCount`. -/
theorem primitivePeriodicPtsCount_def (H : ℝ) (T : ℕ) :
    primitivePeriodicPtsCount H T =
      {x : ℝ | Function.minimalPeriod (genTentMap H) x = T}.ncard := rfl

private lemma finite_minimalPeriod_eq {H : ℝ} (hH : 2 ≤ H) {T d : ℕ} (hT : 0 < T)
    (hd : d ∈ Nat.divisors T) :
    {x : ℝ | Function.minimalPeriod (genTentMap H) x = d}.Finite := by
  refine (finite_periodicPts_genTentMap hH hT).subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, Function.isPeriodicPt_iff_minimalPeriod_dvd]
  rw [Set.mem_ofPred_eq] at hx
  exact hx ▸ Nat.dvd_of_mem_divisors hd

/-- Divisor sum identity for primitive periodic point counts of `genTentMap H` ($H \ge 2$,
$T \ge 1$): $\sum_{d \mid T} N_d = 2^T$. -/
theorem sum_divisors_primitivePeriodicPtsCount {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    ∑ d ∈ Nat.divisors T, primitivePeriodicPtsCount H d = 2 ^ T := by
  classical
  have hfin := finite_periodicPts_genTentMap hH hT
  let P : ℕ → Finset ℝ := fun d ↦
    hfin.toFinset.filter fun x ↦ Function.minimalPeriod (genTentMap H) x = d
  have hbi : hfin.toFinset = T.divisors.biUnion P := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_filter,
      Nat.mem_divisors, P, Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact ⟨fun hdvd ↦ ⟨_, ⟨hdvd, hT.ne'⟩, ⟨hdvd, rfl⟩⟩,
      fun ⟨d, ⟨hdvd, _⟩, ⟨_, heq⟩⟩ ↦ heq ▸ hdvd⟩
  have hdisj : Set.PairwiseDisjoint (T.divisors : Set ℕ) P := fun d₁ _ d₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hcard : ∀ d ∈ T.divisors, primitivePeriodicPtsCount H d = (P d).card := by
    intro d hd
    have hset : (P d : Set ℝ) = {x : ℝ | Function.minimalPeriod (genTentMap H) x = d} := by
      ext x; simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, P,
        Function.isPeriodicPt_iff_minimalPeriod_dvd, and_iff_right_iff_imp]
      exact fun heq ↦ heq ▸ Nat.dvd_of_mem_divisors hd
    rw [primitivePeriodicPtsCount_def, ← hset, Set.ncard_coe_finset]
  rw [← ncard_periodicPts_genTentMap hH hT, ← hfin.coe_toFinset, Set.ncard_coe_finset, hbi,
    Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl hcard

/-- Möbius inversion formula for the number of points of minimal period $T$ under `genTentMap H`
($H \ge 2$, $T \ge 1$):
$N_T = \sum_{d \mid T} \mu(T / d) 2^d$. -/
theorem primitivePeriodicPtsCount_eq_moebius_sum {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    (primitivePeriodicPtsCount H T : ℤ) =
      ∑ d ∈ Nat.divisors T, (ArithmeticFunction.moebius (T / d) : ℤ) * (2 ^ d : ℤ) := by
  let f : ℕ → ℤ := fun n ↦ (primitivePeriodicPtsCount H n : ℤ)
  let g : ℕ → ℤ := fun n ↦ (2 ^ n : ℤ)
  have hsum : ∀ n > 0, ∑ d ∈ n.divisors, f d = g n := fun n hn ↦ by
    have h : (∑ d ∈ n.divisors, primitivePeriodicPtsCount H d : ℤ) = (2 ^ n : ℤ) := by
      exact_mod_cast sum_divisors_primitivePeriodicPtsCount hH hn
    simpa only [f, g, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using h
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) T hT
  have hanti :
      ∑ x ∈ T.divisorsAntidiagonal, (ArithmeticFunction.moebius x.fst : ℤ) * g x.snd =
        ∑ d ∈ T.divisors, (ArithmeticFunction.moebius (T / d) : ℤ) * g d :=
    Nat.sum_divisorsAntidiagonal' (fun a b ↦ (ArithmeticFunction.moebius a : ℤ) * g b)
  simpa only [f, g] using hinv.symm.trans hanti

/-- **Gauss's divisibility theorem** for periodic orbits of `genTentMap H` ($H \ge 2$, $T \ge 1$):
the number of points of minimal period $T$ is divisible by $T$. -/
theorem dvd_primitivePeriodicPtsCount {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    T ∣ primitivePeriodicPtsCount H T := by
  classical
  let f := genTentMap H
  let S : Set ℝ := {x : ℝ | Function.minimalPeriod f x = T}
  have hS_fin : S.Finite := finite_minimalPeriod_eq hH hT (Nat.mem_divisors.mpr ⟨dvd_rfl, hT.ne'⟩)
  let Orb : ℝ → Finset ℝ := fun x ↦ (Finset.range T).image fun k ↦ f^[k] x
  have hOrb_mem : ∀ x ∈ S, ∀ k : ℕ, f^[k] x ∈ Orb x := fun x hx k ↦
    Finset.mem_image.mpr ⟨k % T, Finset.mem_range.mpr (Nat.mod_lt k hT), by
      have h := Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := k); rwa [hx] at h⟩
  have hOrb_sub : ∀ x ∈ S, Orb x ⊆ hS_fin.toFinset := by
    intro x hx y hy; rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Function.minimalPeriod_apply_iterate]
    · exact hx
    · rw [← Function.minimalPeriod_pos_iff_mem_periodicPts, hx]; exact hT
  have hOrb_eq : ∀ x ∈ S, ∀ y ∈ Orb x, Orb y = Orb x := by
    intro x hx y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    have hperT : f^[T] x = x := by
      have hp := Function.isPeriodicPt_minimalPeriod f x
      change f^[Function.minimalPeriod f x] x = x at hp; rwa [hx] at hp
    have hyS : f^[k] x ∈ S := (Set.Finite.mem_toFinset _).mp (hOrb_sub x hx (hOrb_mem x hx k))
    have hxy : x ∈ Orb (f^[k] x) := Finset.mem_image.mpr
      ⟨(T - k) % T, Finset.mem_range.mpr (Nat.mod_lt (T - k) hT), by
        have hmod : f^[(T - k) % T] (f^[k] x) = f^[T - k] (f^[k] x) := by
          have h := Function.iterate_mod_minimalPeriod_eq (f := f) (x := f^[k] x) (n := T - k)
          rwa [hyS] at h
        rw [hmod, ← Function.iterate_add_apply, Nat.sub_add_cancel (Finset.mem_range.mp hk).le,
          hperT]⟩
    ext z; constructor
    · intro hz; rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
      rw [← Function.iterate_add_apply]; exact hOrb_mem x hx (m + k)
    · intro hz; rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
      rcases Finset.mem_image.mp hxy with ⟨r, _, hr⟩
      rw [show f^[m] x = f^[m + r] (f^[k] x) by rw [Function.iterate_add_apply, hr]]
      exact hOrb_mem (f^[k] x) hyS (m + r)
  have hOrb_card : ∀ x ∈ S, (Orb x).card = T := fun x hx ↦
    (Finset.card_image_of_injOn fun a ha b hb hab ↦ Function.iterate_injOn_Iio_minimalPeriod
      (by rw [hx]; exact Finset.mem_range.mp ha) (by rw [hx]; exact Finset.mem_range.mp hb)
      hab).trans (Finset.card_range T)
  let ℱ : Finset (Finset ℝ) := hS_fin.toFinset.image Orb
  have hbi : hS_fin.toFinset = ℱ.biUnion id := by
    ext y; constructor
    · intro hy; exact Finset.mem_biUnion.mpr
        ⟨Orb y, Finset.mem_image_of_mem Orb hy, hOrb_mem y (hS_fin.mem_toFinset.mp hy) 0⟩
    · intro hy; rcases Finset.mem_biUnion.mp hy with ⟨A, hA, hyA⟩
      rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
      exact hOrb_sub x (hS_fin.mem_toFinset.mp hx) hyA
  have hdisj : (ℱ : Set (Finset ℝ)).PairwiseDisjoint id := by
    intro A hA B hB hne; dsimp only [Function.onFun]
    rcases Finset.mem_image.mp hA with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨x₂, hx₂, rfl⟩
    rw [Finset.disjoint_left]; intro z hz₁ hz₂
    exact hne ((hOrb_eq x₁ (hS_fin.mem_toFinset.mp hx₁) z hz₁).symm.trans
      (hOrb_eq x₂ (hS_fin.mem_toFinset.mp hx₂) z hz₂))
  have hsum : hS_fin.toFinset.card = ∑ _A ∈ ℱ, T := by
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
    exact hOrb_card x (hS_fin.mem_toFinset.mp hx)
  rw [primitivePeriodicPtsCount_def]; change T ∣ S.ncard
  rw [← hS_fin.coe_toFinset, Set.ncard_coe_finset, hsum, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left T _

/-- For $H \ge 2$ and prime $p$, the number of primitive $p$-cycles of `genTentMap H` is
$(2^p - 2) / p$, with $p \mid 2^p - 2$. -/
theorem primitiveCycleCount_prime {H : ℝ} (hH : 2 ≤ H) {p : ℕ} (hp : Nat.Prime p) :
    primitivePeriodicPtsCount H p / p = (2 ^ p - 2) / p ∧ p ∣ 2 ^ p - 2 := by
  have h1 : primitivePeriodicPtsCount H 1 = 2 := by
    have hset : {x : ℝ | Function.minimalPeriod (genTentMap H) x = 1} = {0, H / (H + 1)} := by
      ext x; rw [Set.mem_ofPred_eq, Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt,
        isFixedPt_genTentMap_iff hH x]; rfl
    rw [primitivePeriodicPtsCount_def, hset,
      Set.ncard_pair (div_pos (by linarith) (by linarith)).ne]
  have hsum := sum_divisors_primitivePeriodicPtsCount hH hp.pos
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, h1] at hsum
  have hcount : primitivePeriodicPtsCount H p = 2 ^ p - 2 := by omega
  have hdvd := dvd_primitivePeriodicPtsCount hH hp.pos
  rw [hcount] at hdvd ⊢; exact ⟨rfl, hdvd⟩

private lemma moebius_prod_primeFactors_subset {T : ℕ} {S : Finset ℕ} (hS : S ⊆ T.primeFactors) :
    ArithmeticFunction.moebius (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p S))
    have hS' : S ⊆ T.primeFactors := fun r hr ↦ hS (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ S, r) := Nat.coprime_prod_right_iff.mpr fun r hr ↦
      (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors (hS' hr))).mpr fun h ↦ hpS (h ▸ hr)
    rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS, pow_succ',
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp, ih hS']

private lemma mem_of_prime_dvd_prod {p : ℕ} (hp : Nat.Prime p) {S : Finset ℕ}
    (hS : ∀ r ∈ S, Nat.Prime r) (hdvd : p ∣ ∏ r ∈ S, r) : p ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Nat.dvd_one] at hdvd; exact absurd hdvd hp.ne_one
  | @insert r S hrS ih =>
    rw [Finset.prod_insert hrS] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpr | hpS
    · rw [(Nat.prime_dvd_prime_iff_eq hp (hS r (Finset.mem_insert_self r S))).mp hpr]
      exact Finset.mem_insert_self r S
    · exact Finset.mem_insert_of_mem (ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)) hpS)

/-- Inclusion-exclusion over distinct prime factors of $T > 0$ for the Möbius divisor sum:
$\sum_{d \mid T} \mu(T / d) g(d) = \sum_{S \subseteq \omega(T)} (-1)^{|S|}
g(T / \prod_{p \in S} p)$. -/
theorem moebius_div_sum_eq_primeFactors_powerset {T : ℕ} (hT : 0 < T) (g : ℕ → ℤ) :
    ∑ d ∈ Nat.divisors T, (ArithmeticFunction.moebius (T / d) : ℤ) * g d =
      ∑ S ∈ T.primeFactors.powerset, (-1 : ℤ) ^ S.card * g (T / ∏ p ∈ S, p) := by
  classical
  let D₀ : Finset ℕ := T.divisors.filter fun d ↦ ArithmeticFunction.moebius (T / d) ≠ 0
  have hfilter :
      ∑ d ∈ Nat.divisors T, (ArithmeticFunction.moebius (T / d) : ℤ) * g d =
        ∑ d ∈ D₀, (ArithmeticFunction.moebius (T / d) : ℤ) * g d := by
    rw [← Finset.sum_filter_add_sum_filter_not T.divisors
      (fun d ↦ ArithmeticFunction.moebius (T / d) ≠ 0)]
    have hzero :
        ∑ d ∈ T.divisors.filter (fun d ↦ ¬ ArithmeticFunction.moebius (T / d) ≠ 0),
          (ArithmeticFunction.moebius (T / d) : ℤ) * g d = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by simp [not_not.mp (Finset.mem_filter.mp hd).2]
    rw [hzero, add_zero]
  rw [hfilter]
  refine Finset.sum_bij' (fun d _ ↦ (T / d).primeFactors) (fun S _ ↦ T / ∏ p ∈ S, p)
    ?_ ?_ ?_ ?_ ?_
  · intro d hd; exact Finset.mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors
        (Finset.mem_filter.mp hd).1)) hT.ne')
  · intro S hS
    have hqP : (∏ p ∈ S, p) ∣ ∏ p ∈ T.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hS)
    have hqT := hqP.trans (Nat.prod_primeFactors_dvd T)
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.div_div_self hqT hT.ne']
    exact ⟨⟨Nat.div_dvd_of_dvd hqT, hT.ne'⟩, ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr
      ((Nat.squarefree_prod_primeFactors T).squarefree_of_dvd hqP)⟩
  · intro d hd
    have hd_div := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    rw [Nat.prod_primeFactors_of_squarefree
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (Finset.mem_filter.mp hd).2)]
    exact Nat.div_div_self hd_div hT.ne'
  · intro S hS; have hS_sub := Finset.mem_powerset.mp hS
    have hqT := (Finset.prod_dvd_prod_of_subset _ _ _ hS_sub).trans (Nat.prod_primeFactors_dvd T)
    rw [Nat.div_div_self hqT hT.ne']; ext p; rw [Nat.mem_primeFactors]
    exact ⟨fun ⟨hp, hp_dvd, _⟩ ↦
        mem_of_prime_dvd_prod hp (fun r hr ↦ Nat.prime_of_mem_primeFactors (hS_sub hr)) hp_dvd,
      fun hpS ↦ ⟨Nat.prime_of_mem_primeFactors (hS_sub hpS), Finset.dvd_prod_of_mem _ hpS,
        (Nat.pos_of_dvd_of_pos hqT hT).ne'⟩⟩
  · intro d hd
    have hd_div := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hprod : ∏ p ∈ (T / d).primeFactors, p = T / d := Nat.prod_primeFactors_of_squarefree
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (Finset.mem_filter.mp hd).2)
    rw [hprod, Nat.div_div_self hd_div hT.ne',
      ← moebius_prod_primeFactors_subset (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd_div) hT.ne'),
      hprod]

end PeriodicPointCounting

/-! ### Section 2: Stabilization and instability of subcycles -/

section SubcycleStabilization

private lemma isDiscreteLAS_of_hasDerivAt_real {g : ℝ → ℝ} {x₀ lam : ℝ}
    (hfix : g x₀ = x₀) (hderiv : HasDerivAt g lam x₀) (hlam : |lam| < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable g x₀ := by
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_dist]
  let c : ℝ := (|lam| + 1) / 2
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by dsimp only [c]; linarith
  have hη : 0 < (1 - |lam|) / 2 := by linarith
  obtain ⟨δ₀, hδ₀, hbound⟩ := Metric.eventually_nhds_iff.mp (hderiv.isLittleO.bound hη)
  have hstep : ∀ x : ℝ, dist x x₀ < δ₀ → dist (g x) x₀ ≤ c * dist x x₀ := fun x hx ↦ by
    have hb := hbound hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hfix, smul_eq_mul] at hb
    rw [Real.dist_eq, Real.dist_eq]
    have htri : |g x - x₀| ≤ |g x - x₀ - (x - x₀) * lam| + |x - x₀| * |lam| := by
      simpa only [sub_add_cancel, abs_mul] using
        abs_add_le (g x - x₀ - (x - x₀) * lam) ((x - x₀) * lam)
    have hmul : (1 - |lam|) / 2 * |x - x₀| + |x - x₀| * |lam| = c * |x - x₀| := by
      dsimp only [c]; ring
    linarith
  have hiter : ∀ x : ℝ, dist x x₀ < δ₀ → ∀ n : ℕ, dist (g^[n] x) x₀ ≤ c ^ n * dist x x₀ := by
    intro x hx n; induction n with
    | zero => simp
    | succ n ih =>
      have hn_lt : dist (g^[n] x) x₀ < δ₀ := by
        calc dist (g^[n] x) x₀ ≤ c ^ n * dist x x₀ := ih
          _ ≤ 1 * dist x x₀ := mul_le_mul_of_nonneg_right (pow_le_one₀ hc0 hc1.le) dist_nonneg
          _ < δ₀ := by linarith
      rw [Function.iterate_succ_apply', pow_succ']
      calc dist (g (g^[n] x)) x₀ ≤ c * dist (g^[n] x) x₀ := hstep _ hn_lt
        _ ≤ c * (c ^ n * dist x x₀) := mul_le_mul_of_nonneg_left ih hc0
        _ = c * c ^ n * dist x x₀ := by ring
  refine ⟨fun ε hε ↦ ⟨min ε δ₀, lt_min hε hδ₀, fun x hx n ↦ ?_⟩,
    ⟨δ₀, hδ₀, fun x hx ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (dist x x₀))
      (fun _ ↦ dist_nonneg) (hiter x hx)⟩⟩
  calc dist (g^[n] x) x₀ ≤ c ^ n * dist x x₀ := hiter x (lt_of_lt_of_le hx (min_le_right _ _)) n
    _ ≤ 1 * dist x x₀ := mul_le_mul_of_nonneg_right (pow_le_one₀ hc0 hc1.le) dist_nonneg
    _ < ε := by linarith [lt_of_lt_of_le hx (min_le_left ε δ₀)]

private lemma hasDerivAt_iterate_pow_of_fixed {g : ℝ → ℝ} {x lam : ℝ}
    (hfix : g x = x) (hderiv : HasDerivAt g lam x) (p : ℕ) :
    HasDerivAt (g^[p]) (lam ^ p) x := by
  induction p with
  | zero => simpa using hasDerivAt_id x
  | succ p ih =>
    rw [show g^[p + 1] = g^[p] ∘ g from funext fun y ↦ Function.iterate_succ_apply g p y,
      pow_succ]
    rw [← hfix] at ih; exact ih.comp x hderiv

private lemma hasDerivAt_iterate_cycle_range {F : ℝ → ℝ} {τ : ℕ} {η : Fin τ → ℝ}
    (hcyc : IsCycle F τ η) {F' : Fin τ → ℝ}
    (hstep : ∀ j : Fin τ, HasDerivAt F (F' j) (η j)) (n : ℕ) (k : Fin τ) :
    HasDerivAt (F^[n])
      (∏ j ∈ Finset.range n, F' ⟨(k.1 + j) % τ, Nat.mod_lt _ hcyc.pos⟩) (η k) := by
  induction n generalizing k with
  | zero => simp [hasDerivAt_id]
  | succ n ih =>
    rw [show F^[n + 1] = F^[n] ∘ F from funext fun x ↦ Function.iterate_succ_apply F n x,
      Finset.prod_range_succ']
    have ih' := ih ⟨(k.1 + 1) % τ, Nat.mod_lt _ hcyc.pos⟩
    rw [← hcyc.map_eq k] at ih'
    have hprod := ih'.comp (η k) (hstep k)
    have hcongr :
        (∏ x ∈ Finset.range n, F' ⟨((k.1 + 1) % τ + x) % τ, Nat.mod_lt _ hcyc.pos⟩) =
          ∏ x ∈ Finset.range n, F' ⟨(k.1 + (x + 1)) % τ, Nat.mod_lt _ hcyc.pos⟩ :=
      Finset.prod_congr rfl fun x _ ↦ by
        congr 2; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 x]
    have hk0 : (⟨(k.1 + 0) % τ, Nat.mod_lt _ hcyc.pos⟩ : Fin τ) = k :=
      Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
    rw [hcongr] at hprod
    rw [hk0]
    exact hprod

private lemma prod_cycle_shift {τ : ℕ} (hτ : 0 < τ) (g : Fin τ → ℝ) (k : Fin τ) :
    (∏ j ∈ Finset.range τ, g ⟨(k.1 + j) % τ, Nat.mod_lt _ hτ⟩) = ∏ j : Fin τ, g j := by
  have : NeZero τ := ⟨hτ.ne'⟩
  rw [← Fin.prod_univ_eq_prod_range (fun j ↦ g ⟨(k.1 + j) % τ, Nat.mod_lt _ hτ⟩) τ,
    show (fun j : Fin τ ↦ g ⟨(k.1 + j.1) % τ, Nat.mod_lt _ hτ⟩) = fun j : Fin τ ↦ g (k + j) from
      funext fun j ↦ congrArg g (Fin.ext (Fin.val_add k j).symm)]
  exact Equiv.prod_comp (Equiv.addLeft k) g

private lemma isCycle_tentControlMap_of_dvd {H : ℝ} {T τ : ℕ} (hdvd : τ ∣ T)
    {ητ : Fin τ → ℝ} (hcycτ : IsCycle (genTentMap H) τ ητ) (ϑ : ℝ) :
    IsCycle (tentControlMap H T ϑ) τ ητ := by
  obtain ⟨p, hp⟩ := hdvd
  refine ⟨hcycτ.pos, hcycτ.injective, fun k ↦ ?_⟩
  have hperT : (genTentMap H)^[T] (ητ k) = ητ k := by
    rw [hp, Function.iterate_mul]; exact Function.IsFixedPt.iterate (hcycτ.isPeriodicPt k) p
  have harg : tentControlArg H T ϑ (ητ k) = ητ k := by rw [tentControlArg_apply, hperT]; ring
  rw [tentControlMap_apply, harg, hcycτ.map_eq k]

private lemma hasDerivAt_iterate_tentControlMap_of_dvd {H : ℝ} (hH : 2 ≤ H) {T τ : ℕ}
    (hdvd : τ ∣ T) {ητ : Fin τ → ℝ} (hcycτ : IsCycle (genTentMap H) τ ητ) (ϑ : ℝ) (k : Fin τ) :
    HasDerivAt ((tentControlMap H T ϑ)^[τ])
      (tentCycleMultiplier H ητ *
        (ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ (T / τ)) ^ τ) (ητ k) := by
  let p := T / τ
  have hp : τ * p = T := Nat.mul_div_cancel' hdvd
  have hcycF := isCycle_tentControlMap_of_dvd hdvd hcycτ ϑ
  have hstep : ∀ j : Fin τ, HasDerivAt (tentControlMap H T ϑ)
      (tentBranchSlope H (ητ j) * (ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ p)) (ητ j) := by
    intro j
    have hiterT : (genTentMap H)^[T] = ((genTentMap H)^[τ])^[p] :=
      funext fun x ↦ by rw [← hp, Function.iterate_mul]
    have hderivT : HasDerivAt ((genTentMap H)^[T]) (tentCycleMultiplier H ητ ^ p) (ητ j) := by
      rw [hiterT]; exact hasDerivAt_iterate_pow_of_fixed (hcycτ.isPeriodicPt j)
        (hasDerivAt_iterate_genTentMap_of_isCycle hH hcycτ j) p
    have h1 : HasDerivAt (fun y : ℝ ↦ ϑ * y) ϑ (ητ j) := by
      simpa only [mul_one] using (hasDerivAt_id' (ητ j)).const_mul ϑ
    have harg_deriv : HasDerivAt (tentControlArg H T ϑ)
        (ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ p) (ητ j) :=
      h1.add (hderivT.const_mul (1 - ϑ))
    have hperT : (genTentMap H)^[T] (ητ j) = ητ j := by
      rw [hiterT]; exact Function.IsFixedPt.iterate (hcycτ.isPeriodicPt j) p
    have harg_val : tentControlArg H T ϑ (ητ j) = ητ j := by
      rw [tentControlArg_apply, hperT]; ring
    have hf_deriv : HasDerivAt (genTentMap H) (tentBranchSlope H (ητ j))
        (tentControlArg H T ϑ (ητ j)) := by
      rw [harg_val]; exact hasDerivAt_genTentMap_of_ne_half (isCycle_genTentMap_ne_half hH hcycτ j)
    exact hf_deriv.comp (ητ j) harg_deriv
  have hprod := hasDerivAt_iterate_cycle_range hcycF hstep τ k
  rw [prod_cycle_shift hcycτ.pos
    (fun j : Fin τ ↦ tentBranchSlope H (ητ j) * (ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ p))
    k] at hprod
  have hmul :
      (∏ j : Fin τ, tentBranchSlope H (ητ j) *
        (ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ p)) =
        tentCycleMultiplier H ητ * (ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ p) ^ τ := by
    rw [Finset.prod_mul_distrib, ← tentCycleMultiplier_apply, Finset.prod_const, Finset.card_fin]
  rwa [hmul] at hprod

private lemma tentCycleMultiplier_pow_pos_case {H : ℝ} (hH : 2 ≤ H) {T τ : ℕ} (hdvd : τ ∣ T)
    {ητ : Fin τ → ℝ} (hsign : 0 < tentCycleMultiplier H ητ ∨ Even (T / τ)) :
    tentCycleMultiplier H ητ ^ (T / τ) = H ^ T := by
  have hp : τ * (T / τ) = T := Nat.mul_div_cancel' hdvd
  have habs := abs_tentCycleMultiplier (by linarith : 0 ≤ H) ητ
  rcases hsign with hpos | ⟨m, hm⟩
  · have hμ : tentCycleMultiplier H ητ = H ^ τ := by rwa [abs_of_pos hpos] at habs
    rw [hμ, ← pow_mul, hp]
  · rcases abs_eq (pow_nonneg (by linarith : 0 ≤ H) τ) |>.mp habs with hμ | hμ
    · rw [hμ, ← pow_mul, hp]
    · rw [hμ, hm, ← two_mul, pow_mul, neg_sq, ← pow_mul, two_mul, ← hm, ← pow_mul, hp]

private lemma tentCycleMultiplier_pow_neg_odd_case {H : ℝ} (hH : 2 ≤ H) {T τ : ℕ} (hdvd : τ ∣ T)
    {ητ : Fin τ → ℝ} (hneg : tentCycleMultiplier H ητ < 0) (hodd : Odd (T / τ)) :
    tentCycleMultiplier H ητ ^ (T / τ) = -(H ^ T) := by
  have hp : τ * (T / τ) = T := Nat.mul_div_cancel' hdvd
  have habs := abs_tentCycleMultiplier (by linarith : 0 ≤ H) ητ
  have hμ : tentCycleMultiplier H ητ = -(H ^ τ) := by rw [abs_of_neg hneg] at habs; linarith
  obtain ⟨m, hm⟩ := hodd
  rw [hμ, hm, Odd.neg_pow ⟨m, rfl⟩, ← pow_mul, ← hm, hp]

private lemma subcycle_las_of_abs_arg_lt {H : ℝ} (hH : 2 ≤ H) {T τ : ℕ} (hdvd : τ ∣ T)
    {ητ : Fin τ → ℝ} (hcycτ : IsCycle (genTentMap H) τ ητ) (ϑ : ℝ)
    (hA : |ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ (T / τ)| < 1 / H) :
    IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) τ ητ := by
  have hcycF := isCycle_tentControlMap_of_dvd hdvd hcycτ ϑ
  have habs_lam :
      |tentCycleMultiplier H ητ *
        (ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ (T / τ)) ^ τ| < 1 := by
    rw [abs_mul, abs_pow, abs_tentCycleMultiplier (by linarith : 0 ≤ H) ητ, ← mul_pow]
    have hHa : H * |ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ (T / τ)| < 1 := by
      calc H * |ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ (T / τ)|
          < H * (1 / H) := mul_lt_mul_of_pos_left hA (by linarith)
        _ = 1 := mul_one_div_cancel (by linarith)
    exact pow_lt_one₀ (mul_nonneg (by linarith) (abs_nonneg _)) hHa hcycτ.pos.ne'
  refine isLocallyAsymptoticallyStableCycle_of_forall_continuousAt_iterate hcycF
    (fun _ ↦ (continuous_tentControlMap H T ϑ).continuousAt) fun k ↦
      isDiscreteLAS_of_hasDerivAt_real (hcycF.isPeriodicPt k)
        (hasDerivAt_iterate_tentControlMap_of_dvd hH hdvd hcycτ ϑ k) habs_lam

private lemma not_subcycle_las_of_one_lt_abs_arg {H : ℝ} (hH : 2 ≤ H) {T τ : ℕ} (hdvd : τ ∣ T)
    {ητ : Fin τ → ℝ} (hcycτ : IsCycle (genTentMap H) τ ητ) (ϑ : ℝ)
    (hA : 1 / H < |ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ (T / τ)|) :
    ¬ IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) τ ητ := by
  have hcycF := isCycle_tentControlMap_of_dvd hdvd hcycτ ϑ
  have habs_lam :
      1 < |tentCycleMultiplier H ητ *
        (ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ (T / τ)) ^ τ| := by
    rw [abs_mul, abs_pow, abs_tentCycleMultiplier (by linarith : 0 ≤ H) ητ, ← mul_pow]
    have hHa : 1 < H * |ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ (T / τ)| := by
      calc (1 : ℝ) = H * (1 / H) := (mul_one_div_cancel (by linarith)).symm
        _ < H * |ϑ + (1 - ϑ) * tentCycleMultiplier H ητ ^ (T / τ)| :=
          mul_lt_mul_of_pos_left hA (by linarith)
    exact one_lt_pow₀ hHa hcycτ.pos.ne'
  exact not_isLocallyAsymptoticallyStableCycle_of_one_lt_abs_deriv hcycF
    (hasDerivAt_iterate_tentControlMap_of_dvd hH hdvd hcycτ ϑ ⟨0, hcycτ.pos⟩) habs_lam

private lemma lt_inv_of_pow_mul_pow_lt_one {H a : ℝ} (hH : 0 < H) {T : ℕ}
    (h : H ^ T * a ^ T < 1) : a < 1 / H := by
  by_contra hge
  have hpow : 1 ≤ (H * a) ^ T := one_le_pow₀
    (by calc (1 : ℝ) = H * (1 / H) := (mul_one_div_cancel hH.ne').symm
      _ ≤ H * a := mul_le_mul_of_nonneg_left (not_lt.mp hge) hH.le)
  rw [mul_pow] at hpow; linarith

/-- **Subcycle stabilization for positive-multiplier control window**: for $H \ge 2$, $\tau \mid T$,
and $\vartheta \in (\mathrm{posParamLower}\ H\ T, \mathrm{posParamUpper}\ H\ T)$, every
$\tau$-cycle $\eta_\tau$ of `genTentMap H` with positive multiplier $\mu_\tau > 0$ or even
quotient $T / \tau$ is locally asymptotically stable for `tentControlMap H T ϑ`. -/
theorem subcycle_locallyAsymptoticallyStable_of_posParam
    {H : ℝ} (hH : 2 ≤ H) {T τ : ℕ} (hdvd : τ ∣ T)
    {ηT : Fin T → ℝ} (hcycT : IsCycle (genTentMap H) T ηT)
    {ητ : Fin τ → ℝ} (hcycτ : IsCycle (genTentMap H) τ ητ)
    {ϑ : ℝ} (hlo : posParamLower H T < ϑ) (hhi : ϑ < posParamUpper H T)
    (hsign : 0 < tentCycleMultiplier H ητ ∨ Even (T / τ)) :
    IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) τ ητ := by
  refine subcycle_las_of_abs_arg_lt hH hdvd hcycτ ϑ ?_
  rw [tentCycleMultiplier_pow_pos_case hH hdvd hsign]
  have hHT : 2 ≤ H ^ T := two_le_pow_pos hH hcycT.pos
  have hsub : 0 < H ^ T - 1 := by linarith
  rw [show ϑ + (1 - ϑ) * H ^ T = H ^ T - ϑ * (H ^ T - 1) by ring, abs_lt]
  rw [posParamLower_apply, div_lt_iff₀ hsub] at hlo
  rw [posParamUpper_apply, lt_div_iff₀ hsub] at hhi
  exact ⟨by linarith, by linarith⟩

/-- **Subcycle instability in the positive-multiplier control window**: for $H \ge 2$,
$\tau \mid T$, and $\vartheta \in (\mathrm{posParamLower}\ H\ T, \mathrm{posParamUpper}\ H\ T)$,
every $\tau$-cycle $\eta_\tau$ of `genTentMap H` with negative multiplier $\mu_\tau < 0$ and odd
quotient $T / \tau$ is not locally asymptotically stable for `tentControlMap H T ϑ`. -/
theorem not_subcycle_locallyAsymptoticallyStable_of_posParam
    {H : ℝ} (hH : 2 ≤ H) {T τ : ℕ} (hdvd : τ ∣ T)
    {ηT : Fin T → ℝ} (hcycT : IsCycle (genTentMap H) T ηT)
    {ητ : Fin τ → ℝ} (hcycτ : IsCycle (genTentMap H) τ ητ)
    {ϑ : ℝ} (hlo : posParamLower H T < ϑ) (hhi : ϑ < posParamUpper H T)
    (hneg : tentCycleMultiplier H ητ < 0) (hodd : Odd (T / τ)) :
    ¬ IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) τ ητ := by
  refine not_subcycle_las_of_one_lt_abs_arg hH hdvd hcycτ ϑ ?_
  rw [tentCycleMultiplier_pow_neg_odd_case hH hdvd hneg hodd]
  have h_tc := (abs_pos_multiplier_lt_one_iff hH hcycT.pos ϑ).mpr ⟨hlo, hhi⟩
  have hHT : 2 ≤ H ^ T := two_le_pow_pos hH hcycT.pos
  have h1H : 1 / H < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have habs_lt : |H ^ T - ϑ * (H ^ T - 1)| < 1 / H := by
    refine lt_inv_of_pow_mul_pow_lt_one (T := T) (by linarith) ?_
    rw [show H ^ T * (ϑ + (1 - ϑ) * H ^ T) ^ T = H ^ T * (H ^ T - ϑ * (H ^ T - 1)) ^ T by ring,
      abs_mul, abs_pow, abs_pow, abs_of_pos (by linarith : 0 < H)] at h_tc
    exact h_tc
  have hlow : H ^ T - ϑ * (H ^ T - 1) < 1 / H := (abs_lt.mp habs_lt).2
  have h1ϑ : 1 < ϑ := by nlinarith
  have hgt1 : 1 < ϑ + (ϑ - 1) * H ^ T := by nlinarith
  rw [show ϑ + (1 - ϑ) * (-(H ^ T)) = ϑ + (ϑ - 1) * H ^ T by ring]
  exact lt_of_lt_of_le (h1H.trans hgt1) (le_abs_self _)

/-- **Subcycle stabilization for negative-multiplier control window**: for $H \ge 2$, $\tau \mid T$,
and $\vartheta \in (\mathrm{negParamLower}\ H\ T, \mathrm{negParamUpper}\ H\ T)$, every
$\tau$-cycle $\eta_\tau$ of `genTentMap H` with negative multiplier $\mu_\tau < 0$ and odd
quotient $T / \tau$ is locally asymptotically stable for `tentControlMap H T ϑ`. -/
theorem subcycle_locallyAsymptoticallyStable_of_negParam
    {H : ℝ} (hH : 2 ≤ H) {T τ : ℕ} (hdvd : τ ∣ T)
    {ηT : Fin T → ℝ} (hcycT : IsCycle (genTentMap H) T ηT)
    {ητ : Fin τ → ℝ} (hcycτ : IsCycle (genTentMap H) τ ητ)
    {ϑ : ℝ} (hlo : negParamLower H T < ϑ) (hhi : ϑ < negParamUpper H T)
    (hneg : tentCycleMultiplier H ητ < 0) (hodd : Odd (T / τ)) :
    IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) τ ητ := by
  refine subcycle_las_of_abs_arg_lt hH hdvd hcycτ ϑ ?_
  rw [tentCycleMultiplier_pow_neg_odd_case hH hdvd hneg hodd]
  have hHT : 2 ≤ H ^ T := two_le_pow_pos hH hcycT.pos
  have hadd : 0 < H ^ T + 1 := by linarith
  rw [show ϑ + (1 - ϑ) * (-H ^ T) = ϑ * (H ^ T + 1) - H ^ T by ring, abs_lt]
  rw [negParamLower_apply, div_lt_iff₀ hadd] at hlo
  rw [negParamUpper_apply, lt_div_iff₀ hadd] at hhi
  exact ⟨by linarith, by linarith⟩

/-- **Subcycle instability in the negative-multiplier control window**: for $H \ge 2$,
$\tau \mid T$, and $\vartheta \in (\mathrm{negParamLower}\ H\ T, \mathrm{negParamUpper}\ H\ T)$,
every $\tau$-cycle $\eta_\tau$ of `genTentMap H` with positive multiplier $\mu_\tau > 0$ or even
quotient $T / \tau$ is not locally asymptotically stable for `tentControlMap H T ϑ`. -/
theorem not_subcycle_locallyAsymptoticallyStable_of_negParam
    {H : ℝ} (hH : 2 ≤ H) {T τ : ℕ} (hdvd : τ ∣ T)
    {ηT : Fin T → ℝ} (hcycT : IsCycle (genTentMap H) T ηT)
    {ητ : Fin τ → ℝ} (hcycτ : IsCycle (genTentMap H) τ ητ)
    {ϑ : ℝ} (hlo : negParamLower H T < ϑ) (hhi : ϑ < negParamUpper H T)
    (hsign : 0 < tentCycleMultiplier H ητ ∨ Even (T / τ)) :
    ¬ IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) τ ητ := by
  refine not_subcycle_las_of_one_lt_abs_arg hH hdvd hcycτ ϑ ?_
  rw [tentCycleMultiplier_pow_pos_case hH hdvd hsign]
  have h_tc := (abs_neg_multiplier_lt_one_iff hH hcycT.pos ϑ).mpr ⟨hlo, hhi⟩
  have hHT : 2 ≤ H ^ T := two_le_pow_pos hH hcycT.pos
  have h1H : 1 / H < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have habs_lt : |ϑ * (H ^ T + 1) - H ^ T| < 1 / H := by
    refine lt_inv_of_pow_mul_pow_lt_one (T := T) (by linarith) ?_
    rw [show (-H ^ T) * (ϑ + (1 - ϑ) * (-H ^ T)) ^ T =
      (-1) * H ^ T * (ϑ * (H ^ T + 1) - H ^ T) ^ T by ring,
      abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_pow, abs_pow,
      abs_of_pos (by linarith : 0 < H)] at h_tc
    exact h_tc
  have hupp : ϑ * (H ^ T + 1) - H ^ T < 1 / H := (abs_lt.mp habs_lt).2
  have hϑ1 : ϑ < 1 := by nlinarith
  have hgt1 : 1 < 1 + (1 - ϑ) * (H ^ T - 1) := by nlinarith
  rw [show ϑ + (1 - ϑ) * H ^ T = 1 + (1 - ϑ) * (H ^ T - 1) by ring]
  exact lt_of_lt_of_le (h1H.trans hgt1) (le_abs_self _)

/-- Counterexample showing that subcycle stabilization in the negative-multiplier control window
requires a negative multiplier: at $H = 3$, $T = 2$, and $\vartheta = 9 / 10 \in
(\mathrm{negParamLower}\ 3\ 2, \mathrm{negParamUpper}\ 3\ 2)$, the $1$-cycle $\eta = (0)$ of
`genTentMap 3` has positive multiplier $\mu_1 = 3 > 0$ yet fails to be locally asymptotically
stable under `tentControlMap 3 2 (9 / 10)`. -/
theorem subcycle_thm_typo_counterexample :
    let H : ℝ := 3
    let T : ℕ := 2
    let ϑ : ℝ := 9 / 10
    let η : Fin 1 → ℝ := fun _ ↦ 0
    negParamLower H T < ϑ ∧ ϑ < negParamUpper H T ∧
      IsCycle (genTentMap H) 1 η ∧ 0 < tentCycleMultiplier H η ∧
      ¬ IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) 1 η := by
  intro H T ϑ η
  have hlo : negParamLower H T < ϑ := by rw [negParamLower_apply]; norm_num [H, T, ϑ]
  have hhi : ϑ < negParamUpper H T := by rw [negParamUpper_apply]; norm_num [H, T, ϑ]
  have hcyc1 : IsCycle (genTentMap H) 1 η :=
    ⟨Nat.one_pos, fun a b _ ↦ Subsingleton.elim a b, Fin.forall_fin_one.mpr (by simp [H, η])⟩
  have hmult : 0 < tentCycleMultiplier H η := by
    rw [tentCycleMultiplier_apply, Fin.prod_univ_one,
      tentBranchSlope_of_lt_half (by norm_num [η])]
    norm_num [H]
  let η2 : Fin 2 → ℝ := ![3 / 10, 9 / 10]
  have hcyc2 : IsCycle (genTentMap H) 2 η2 :=
    ⟨by omega, fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [η2],
      fun k ↦ by fin_cases k <;> (simp [H, η2]; norm_num)⟩
  exact ⟨hlo, hhi, hcyc1, hmult, not_subcycle_locallyAsymptoticallyStable_of_negParam
    (by norm_num : (2 : ℝ) ≤ H) (by decide : 1 ∣ T) hcyc2 hcyc1 hlo hhi (Or.inl hmult)⟩

end SubcycleStabilization

end Papers.arxiv_2111_08904
