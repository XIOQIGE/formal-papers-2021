module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05341.MultiChangeSetup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Variance Bounds for Multiple Change-Point Aggregation

This module formalizes deterministic lower and upper bounds on `withinGroupVariance` for
Theorem 2 (Section 3.4) of Wang and Hsieh (2021),
*An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05341.withinGroupVariance_ge_of_separated`: lower bound on within-group
  variance when the candidate cut tuple `τ` has normalized error at least `ε > 0`.
- `Papers.arxiv_2105_05341.withinGroupVariance_tauStar_le`: upper bound on within-group
  variance evaluated at the true change-point cut vector `τStar`.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`), Section 3.4:
- Variance upper bound at `\tau^*` and separation lower bound away from `\gamma^*` for Theorem 2
  (lines 341–367): `withinGroupVariance_tauStar_le`, `withinGroupVariance_ge_of_separated`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function Set
open scoped BigOperators

namespace Papers.arxiv_2105_05341

private lemma sq_add_sq_ge_half_sq_sub (x y μ : ℝ) :
    (1 / 2 : ℝ) * (x - y) ^ 2 ≤ (x - μ) ^ 2 + (y - μ) ^ 2 := by
  nlinarith [sq_nonneg (x + y - 2 * μ)]

/-- **Deterministic lower bound on `withinGroupVariance`**: if `r` approximates the true
piecewise-constant segment means `p` within `δ` outside `M`-neighborhoods of `τStar`, and `τ`
has normalized error at least `ε > 0`, then `withinGroupVariance r N (List.ofFn τ)` is bounded
below by a positive constant depending only on `ε`, `minGap γStar`, and `minJumpSq p C`. -/
theorem withinGroupVariance_ge_of_separated {k V N : ℕ} (hk : 1 ≤ k)
    {γStar : Fin (k + 2) → ℝ} (hγ_zero : γStar 0 = 0)
    (hγ_one : γStar (Fin.last (k + 1)) = 1) (hγ_mono : StrictMono γStar)
    {ε : ℝ} (hε_pos : 0 < ε)
    (τStar : Fin (k + 2) → ℕ)
    (hτStar_approx : ∀ i : Fin (k + 2),
      |(τStar i : ℝ) / (N : ℝ) - γStar i| ≤ min ε (minGap γStar / 3) / 4)
    (hN_large : (4 : ℝ) ≤ min ε (minGap γStar / 3) * (N : ℝ))
    (M : ℕ) (hM : (M : ℝ) ≤ (min ε (minGap γStar / 3) / 8) * (N : ℝ))
    (p : Fin V → Fin (k + 1) → ℝ) (C : Fin k → Finset (Fin V))
    (hC_ne : ∀ i : Fin k, (C i).Nonempty)
    (δ : ℝ) (hδ : 16 * δ ^ 2 ≤ minJumpSq p C hk hC_ne)
    (r : ℕ → EuclideanSpace ℝ (Fin V))
    (hr : ∀ (m : Fin (k + 1)) (j : Fin V) (t : ℕ),
      τStar m.castSucc + M < t → t ≤ τStar m.succ - M → |r t j - p j m| ≤ δ)
    {τ : Fin k → ℕ} (hτ : IsOrderedCuts N k τ)
    (hε : ε ≤ maxChangePointError hk τ N γStar) :
    (min ε (minGap γStar / 3) / 32) * minJumpSq p C hk hC_ne ≤
      withinGroupVariance r N (List.ofFn τ) := by
  set ε' : ℝ := min ε (minGap γStar / 3)
  have hgap_pos : 0 < minGap γStar := minGap_pos hγ_mono
  have hε'_pos : 0 < ε' := lt_min hε_pos (by positivity)
  have hε'_le : ε' ≤ minGap γStar / 3 := min_le_right _ _
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := by nlinarith
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
  obtain ⟨iStar, hiStar⟩ := exists_separated_true_change_point hk hγ_mono hτ hε
  obtain ⟨j, _, hj_jump⟩ := exists_mem_minJumpSq_le p C hk hC_ne iStar
  set τMid : ℕ := τStar iStar.succ.castSucc
  have h0_lt : (0 : Fin (k + 2)) < iStar.succ.castSucc := Fin.lt_def.mpr (by simp)
  have h_lt_last : iStar.succ.castSucc < Fin.last (k + 1) := by
    rw [Fin.lt_def, Fin.val_last]
    have := iStar.isLt
    simp
  have hγ_lo : minGap γStar ≤ γStar iStar.succ.castSucc := by
    have := minGap_le_sub_of_lt hγ_mono.monotone h0_lt
    rwa [hγ_zero, sub_zero] at this
  have hγ_hi : minGap γStar ≤ 1 - γStar iStar.succ.castSucc := by
    have := minGap_le_sub_of_lt hγ_mono.monotone h_lt_last
    rwa [hγ_one] at this
  have hτMid_approx := abs_le.mp (hτStar_approx iStar.succ.castSucc)
  have hτMid_pos : 0 < τMid := by
    have h1 : (0 : ℝ) < (τMid : ℝ) / (N : ℝ) := by linarith
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right hN_pos_real).mp h1)
  have hτMid_le_N : τMid ≤ N := by
    have h1 : (τMid : ℝ) / (N : ℝ) ≤ 1 := by linarith
    exact Nat.cast_le.mp ((div_le_one hN_pos_real).mp h1)
  obtain ⟨ab, hab_mem, hτMid_mem⟩ := exists_mem_segmentIntervals_of_mem_Ioc (List.ofFn τ)
    (Finset.mem_Ioc.mpr ⟨hτMid_pos, hτMid_le_N⟩)
  rcases ab with ⟨a, b⟩
  rw [Finset.mem_Ioc] at hτMid_mem
  have hend := segmentIntervals_endpoints hab_mem
  have ha_sep : ε' ≤ |(a : ℝ) / (N : ℝ) - γStar iStar.succ.castSucc| := by
    rcases hend.1 with rfl | hca
    · have h0le : 0 ≤ γStar iStar.succ.castSucc := by linarith
      rw [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg h0le]
      linarith
    · rw [mem_canonicalCuts] at hca
      obtain ⟨i₀, rfl⟩ := List.mem_ofFn.mp hca.1
      exact hiStar i₀
  have hb_sep : ε' ≤ |(b : ℝ) / (N : ℝ) - γStar iStar.succ.castSucc| := by
    rcases hend.2 with rfl | hcb
    · have hle1 : γStar iStar.succ.castSucc ≤ 1 := by linarith
      rw [div_self hN_pos_real.ne', abs_of_nonneg (sub_nonneg.mpr hle1)]
      linarith
    · rw [mem_canonicalCuts] at hcb
      obtain ⟨i₀, rfl⟩ := List.mem_ofFn.mp hcb.1
      exact hiStar i₀
  have ha_sub : (3 / 4 : ℝ) * ε' * (N : ℝ) ≤ ((τMid - a : ℕ) : ℝ) := by
    have ha_lt_real : (a : ℝ) / (N : ℝ) < (τMid : ℝ) / (N : ℝ) :=
      (div_lt_div_iff_of_pos_right hN_pos_real).mpr (Nat.cast_lt.mpr hτMid_mem.1)
    have hle : (a : ℝ) / (N : ℝ) ≤ γStar iStar.succ.castSucc - ε' := by
      rcases abs_cases ((a : ℝ) / (N : ℝ) - γStar iStar.succ.castSucc) with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    rw [Nat.cast_sub hτMid_mem.1.le]
    have hdiv : (3 / 4 : ℝ) * ε' ≤ ((τMid : ℝ) - (a : ℝ)) / (N : ℝ) := by
      rw [sub_div]; linarith
    exact (le_div_iff₀ hN_pos_real).mp hdiv
  have hb_sub : (3 / 4 : ℝ) * ε' * (N : ℝ) ≤ ((b - τMid : ℕ) : ℝ) := by
    have hb_le_real : (τMid : ℝ) / (N : ℝ) ≤ (b : ℝ) / (N : ℝ) :=
      (div_le_div_iff_of_pos_right hN_pos_real).mpr (Nat.cast_le.mpr hτMid_mem.2)
    have hge : γStar iStar.succ.castSucc + ε' ≤ (b : ℝ) / (N : ℝ) := by
      rcases abs_cases ((b : ℝ) / (N : ℝ) - γStar iStar.succ.castSucc) with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    rw [Nat.cast_sub hτMid_mem.2]
    have hdiv : (3 / 4 : ℝ) * ε' ≤ ((b : ℝ) - (τMid : ℝ)) / (N : ℝ) := by
      rw [sub_div]; linarith
    exact (le_div_iff₀ hN_pos_real).mp hdiv
  set τLeft : ℕ := τStar iStar.castSucc.castSucc
  set τRight : ℕ := τStar iStar.succ.succ
  have hτLeft_approx := abs_le.mp (hτStar_approx iStar.castSucc.castSucc)
  have hτRight_approx := abs_le.mp (hτStar_approx iStar.succ.succ)
  have hgap_L : minGap γStar ≤ γStar iStar.succ.castSucc - γStar iStar.castSucc.castSucc :=
    minGap_le γStar iStar.castSucc
  have hgap_R : minGap γStar ≤ γStar iStar.succ.succ - γStar iStar.succ.castSucc :=
    minGap_le γStar iStar.succ
  have hτLeft_le : τLeft ≤ τMid := by
    have : (τLeft : ℝ) / (N : ℝ) ≤ (τMid : ℝ) / (N : ℝ) := by linarith
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hN_pos_real).mp this)
  have hτMid_le_R : τMid ≤ τRight := by
    have : (τMid : ℝ) / (N : ℝ) ≤ (τRight : ℝ) / (N : ℝ) := by linarith
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hN_pos_real).mp this)
  have hL_sub : (5 / 2 : ℝ) * ε' * (N : ℝ) ≤ ((τMid - τLeft : ℕ) : ℝ) := by
    rw [Nat.cast_sub hτLeft_le]
    exact (le_div_iff₀ hN_pos_real).mp (by rw [sub_div]; linarith)
  have hR_sub : (5 / 2 : ℝ) * ε' * (N : ℝ) ≤ ((τRight - τMid : ℕ) : ℝ) := by
    rw [Nat.cast_sub hτMid_le_R]
    exact (le_div_iff₀ hN_pos_real).mp (by rw [sub_div]; linarith)
  set m : ℕ := Nat.floor ((ε' / 2) * (N : ℝ))
  have hm_ge : (ε' / 4) * (N : ℝ) ≤ (m : ℝ) := by
    have hlt1 := Nat.lt_floor_add_one ((ε' / 2) * (N : ℝ))
    linarith
  have hm_le : (m : ℝ) ≤ (ε' / 2) * (N : ℝ) := Nat.floor_le (by positivity)
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact Nat.cast_pos.mp this
  have hMm_a : M + m < τMid - a := by
    have : ((M + m : ℕ) : ℝ) < ((τMid - a : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp this
  have hMm_b : M + m < b - τMid := by
    have : ((M + m : ℕ) : ℝ) < ((b - τMid : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp this
  have h2Mm_L : 2 * M + m < τMid - τLeft := by
    have : ((2 * M + m : ℕ) : ℝ) < ((τMid - τLeft : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp this
  have h2Mm_R : 2 * M + m < τRight - τMid := by
    have : ((2 * M + m : ℕ) : ℝ) < ((τRight - τMid : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp this
  let IL : Finset ℕ := Finset.Ioc (τMid - M - m) (τMid - M)
  let IR : Finset ℕ := Finset.Ioc (τMid + M) (τMid + M + m)
  have hIL_sub : IL ⊆ Finset.Ioc a b := fun t ht ↦ by
    rw [Finset.mem_Ioc] at ht ⊢; omega
  have hIR_sub : IR ⊆ Finset.Ioc a b := fun t ht ↦ by
    rw [Finset.mem_Ioc] at ht ⊢; omega
  have hdisj : Disjoint IL IR := by
    rw [Finset.disjoint_left]
    intro t htL htR
    rw [Finset.mem_Ioc] at htL htR
    omega
  have hIR_eq : IR = IL.image (fun t ↦ t + (2 * M + m)) := by
    ext s
    simp only [IR, IL, Finset.mem_image, Finset.mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨s - (2 * M + m), ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨by omega, by omega⟩
  have hpair_ge : ∀ t ∈ IL,
      (1 / 8 : ℝ) * minJumpSq p C hk hC_ne ≤
        (r t j - segmentMeanVec r a b j) ^ 2 +
          (r (t + (2 * M + m)) j - segmentMeanVec r a b j) ^ 2 := by
    intro t ht
    rw [Finset.mem_Ioc] at ht
    have h_eq1 : τStar iStar.castSucc.succ = τMid := congrArg τStar (Fin.castSucc_succ iStar)
    have htL : |r t j - p j iStar.castSucc| ≤ δ :=
      hr iStar.castSucc j t (by omega) (by rw [h_eq1]; omega)
    have htR : |r (t + (2 * M + m)) j - p j iStar.succ| ≤ δ :=
      hr iStar.succ j (t + (2 * M + m)) (by dsimp only [τMid] at *; omega)
        (by dsimp only [τRight] at *; omega)
    have h4δ : 4 * |δ| ≤ |p j iStar.castSucc - p j iStar.succ| := by
      have hsq : (4 * |δ|) ^ 2 ≤ |p j iStar.castSucc - p j iStar.succ| ^ 2 := by
        rw [sq_abs]
        calc (4 * |δ|) ^ 2 = 16 * δ ^ 2 := by rw [mul_pow, sq_abs]; ring
          _ ≤ minJumpSq p C hk hC_ne := hδ
          _ ≤ (p j iStar.castSucc - p j iStar.succ) ^ 2 := hj_jump
      exact (abs_le_of_sq_le_sq' hsq (abs_nonneg _)).2
    have hdiff_ge : (1 / 2 : ℝ) * |p j iStar.castSucc - p j iStar.succ| ≤
        |r t j - r (t + (2 * M + m)) j| := by
      have hsplit : p j iStar.castSucc - p j iStar.succ =
          (p j iStar.castSucc - r t j) +
            ((r t j - r (t + (2 * M + m)) j) + (r (t + (2 * M + m)) j - p j iStar.succ)) := by
        ring
      have htri2 : |p j iStar.castSucc - p j iStar.succ| ≤
          |p j iStar.castSucc - r t j| +
            (|r t j - r (t + (2 * M + m)) j| + |r (t + (2 * M + m)) j - p j iStar.succ|) := by
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      rw [abs_sub_comm (p j iStar.castSucc) (r t j)] at htri2
      have hδ_abs : δ ≤ |δ| := le_abs_self δ
      linarith
    have hsq_ge : (1 / 4 : ℝ) * minJumpSq p C hk hC_ne ≤
        (r t j - r (t + (2 * M + m)) j) ^ 2 := by
      calc (1 / 4 : ℝ) * minJumpSq p C hk hC_ne
          ≤ (1 / 4 : ℝ) * (p j iStar.castSucc - p j iStar.succ) ^ 2 := by gcongr
        _ = ((1 / 2 : ℝ) * |p j iStar.castSucc - p j iStar.succ|) ^ 2 := by
            rw [mul_pow, sq_abs]; norm_num
        _ ≤ |r t j - r (t + (2 * M + m)) j| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiff_ge 2
        _ = (r t j - r (t + (2 * M + m)) j) ^ 2 := sq_abs _
    linarith [sq_add_sq_ge_half_sq_sub (r t j) (r (t + (2 * M + m)) j) (segmentMeanVec r a b j)]
  have hsum_ab : (m : ℝ) * ((1 / 8 : ℝ) * minJumpSq p C hk hC_ne) ≤
      ∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2 := by
    have hcoord : ∀ t, (r t j - segmentMeanVec r a b j) ^ 2 ≤ ‖r t - segmentMeanVec r a b‖ ^ 2 := by
      intro t
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun j' ↦ (r t j' - segmentMeanVec r a b j') ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have h1 : ∑ t ∈ IL ∪ IR, (r t j - segmentMeanVec r a b j) ^ 2 ≤
        ∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hIL_sub hIR_sub)
        (fun _ _ _ ↦ sq_nonneg _) |>.trans (Finset.sum_le_sum fun t _ ↦ hcoord t)
    rw [Finset.sum_union hdisj, hIR_eq,
      Finset.sum_image (fun x _ y _ hxy ↦ Nat.add_right_cancel hxy), ← Finset.sum_add_distrib] at h1
    have hIL_card : IL.card = m := by
      dsimp only [IL]
      rw [Nat.card_Ioc]
      omega
    have h2 : (m : ℝ) * ((1 / 8 : ℝ) * minJumpSq p C hk hC_ne) ≤
        ∑ t ∈ IL, ((r t j - segmentMeanVec r a b j) ^ 2 +
          (r (t + (2 * M + m)) j - segmentMeanVec r a b j) ^ 2) := by
      calc (m : ℝ) * ((1 / 8 : ℝ) * minJumpSq p C hk hC_ne)
          = ∑ _t ∈ IL, ((1 / 8 : ℝ) * minJumpSq p C hk hC_ne) := by
              rw [Finset.sum_const, hIL_card, nsmul_eq_mul]
        _ ≤ ∑ t ∈ IL, ((r t j - segmentMeanVec r a b j) ^ 2 +
              (r (t + (2 * M + m)) j - segmentMeanVec r a b j) ^ 2) :=
            Finset.sum_le_sum hpair_ge
    exact h2.trans h1
  have hab_lt : a < b := segmentIntervals_lt hab_mem
  have hb_le_N : b ≤ N := by
    rcases hend.2 with rfl | hcb
    · exact le_rfl
    · exact le_of_lt (mem_canonicalCuts.mp hcb).2.2
  have hab_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_le_N : ((b - a : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
  have hminJump_nonneg : 0 ≤ minJumpSq p C hk hC_ne := minJumpSq_nonneg p C hk hC_ne
  have hterm_ge : (ε' / 32) * minJumpSq p C hk hC_ne ≤
      (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / ((b - a : ℕ) : ℝ) := by
    calc (ε' / 32) * minJumpSq p C hk hC_ne
        = ((ε' / 4) * (N : ℝ)) * ((1 / 8 : ℝ) * minJumpSq p C hk hC_ne) / (N : ℝ) := by
            field_simp [hN_pos_real.ne']; ring
      _ ≤ (m : ℝ) * ((1 / 8 : ℝ) * minJumpSq p C hk hC_ne) / (N : ℝ) := by
            gcongr
      _ ≤ (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / (N : ℝ) :=
            div_le_div_of_nonneg_right hsum_ab hN_pos_real.le
      _ ≤ (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / ((b - a : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hab_pos hab_le_N
  have hsum_le : (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / ((b - a : ℕ) : ℝ) ≤
      withinGroupVariance r N (List.ofFn τ) := by
    rw [withinGroupVariance_def]
    have hmem : (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / ((b - a : ℕ) : ℝ) ∈
        (segmentIntervals N (List.ofFn τ)).map (fun p : ℕ × ℕ ↦
          (∑ t ∈ Finset.Ioc p.1 p.2, ‖r t - segmentMeanVec r p.1 p.2‖ ^ 2) /
            ((p.2 - p.1 : ℕ) : ℝ)) :=
      List.mem_map.mpr ⟨(a, b), hab_mem, rfl⟩
    exact List.single_le_sum (fun x hx ↦ by
      rw [List.mem_map] at hx
      rcases hx with ⟨p, _, rfl⟩
      positivity) _ hmem
  exact hterm_ge.trans hsum_le

private lemma sum_sq_sub_mean_le (s : Finset ℕ) (f : ℕ → ℝ) (p : ℝ) :
    let μ := ((s.card : ℕ) : ℝ)⁻¹ * ∑ t ∈ s, f t
    ∑ t ∈ s, (f t - μ) ^ 2 ≤ ∑ t ∈ s, (f t - p) ^ 2 := by
  intro μ
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]; simp
  · have hcard : ((s.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    have hsum : ∑ t ∈ s, (f t - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel_left₀ hcard, sub_self]
    have hid : ∑ t ∈ s, (f t - p) ^ 2 =
        ∑ t ∈ s, (f t - μ) ^ 2 + ((s.card : ℕ) : ℝ) * (μ - p) ^ 2 := by
      have h1 : ∀ t ∈ s, (f t - p) ^ 2 =
          (f t - μ) ^ 2 + 2 * (μ - p) * (f t - μ) + (μ - p) ^ 2 := fun t _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    linarith [mul_nonneg (Nat.cast_nonneg s.card) (sq_nonneg (μ - p))]

/-- **Deterministic upper bound at `\tau^*`**: when `r` takes values in `[0, 1]^V` and lies
within `δ` of `p j m` on `(τStar m.castSucc + M, τStar m.succ - M]`, the within-group variance at
the true cut configuration `fun i ↦ τStar i.succ.castSucc` is bounded above by
`(k + 1) * V * (δ ^ 2 + 2 * M / L_min)`. -/
theorem withinGroupVariance_tauStar_le {k V N : ℕ} (hk : 1 ≤ k)
    (τStar : Fin (k + 2) → ℕ) (hτStar_zero : τStar 0 = 0)
    (hτStar_last : τStar (Fin.last (k + 1)) = N) (hτStar_mono : StrictMono τStar)
    (M : ℕ) (L_min : ℝ) (hL_pos : 0 < L_min)
    (hL_le : ∀ m : Fin (k + 1), L_min ≤ ((τStar m.succ - τStar m.castSucc : ℕ) : ℝ))
    (p : Fin V → Fin (k + 1) → ℝ) (hp : ∀ j m, p j m ∈ Set.Icc (0 : ℝ) 1)
    (δ : ℝ) (r : ℕ → EuclideanSpace ℝ (Fin V))
    (hr_Icc : ∀ t j, r t j ∈ Set.Icc (0 : ℝ) 1)
    (hr_approx : ∀ (m : Fin (k + 1)) (j : Fin V) (t : ℕ),
      τStar m.castSucc + M < t → t ≤ τStar m.succ - M → |r t j - p j m| ≤ δ) :
    withinGroupVariance r N (List.ofFn fun i : Fin k ↦ τStar i.succ.castSucc) ≤
      ((k + 1 : ℕ) : ℝ) * (V : ℝ) * (δ ^ 2 + (2 * (M : ℝ)) / L_min) := by
  let τCuts : Fin k → ℕ := fun i ↦ τStar i.succ.castSucc
  have hτCuts_ord : IsOrderedCuts N k τCuts := by
    refine ⟨fun i j hij ↦ hτStar_mono (Fin.lt_def.mpr (by simpa using hij)), fun i ↦ ⟨?_, ?_⟩⟩
    · rw [← hτStar_zero]; exact hτStar_mono (Fin.lt_def.mpr (by simp))
    · rw [← hτStar_last]; exact hτStar_mono (Fin.lt_def.mpr (by have := i.isLt; simp))
  have hN_pos : 0 < N := isOrderedCuts_pos hk hτCuts_ord
  have hext : extendedCut N k τCuts = τStar := by
    ext i
    rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
    · have hi0 : i = 0 := Fin.ext h0
      rw [hi0, extendedCut_zero, hτStar_zero]
    · by_cases hik : i.1 = k + 1
      · have hilast : i = Fin.last (k + 1) := Fin.ext hik
        rw [hilast, extendedCut_last, hτStar_last]
      · let i' : Fin k := ⟨i.1 - 1, by have := i.isLt; omega⟩
        have hii' : i = i'.succ.castSucc := Fin.ext (by simp [i']; omega)
        rw [hii', extendedCut_succ_castSucc]
  rw [withinGroupVariance_def, segmentIntervals_ofFn_of_isOrderedCuts hN_pos hτCuts_ord, hext,
    List.map_ofFn, List.sum_ofFn]
  have hseg_le : ∀ m : Fin (k + 1),
      (∑ t ∈ Finset.Ioc (τStar m.castSucc) (τStar m.succ),
        ‖r t - segmentMeanVec r (τStar m.castSucc) (τStar m.succ)‖ ^ 2) /
          ((τStar m.succ - τStar m.castSucc : ℕ) : ℝ) ≤
        (V : ℝ) * (δ ^ 2 + (2 * (M : ℝ)) / L_min) := by
    intro m
    set a : ℕ := τStar m.castSucc
    set b : ℕ := τStar m.succ
    have hab_lt : a < b := hτStar_mono Fin.castSucc_lt_succ
    have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoord_sum : ∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2 ≤
        ∑ j : Fin V, ∑ t ∈ Finset.Ioc a b, (r t j - p j m) ^ 2 := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hμ : ((Finset.Ioc a b).card : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc a b, r t j =
          segmentMeanVec r a b j := by
        rw [segmentMeanVec_apply, Nat.card_Ioc]
      change ∑ x ∈ Finset.Ioc a b, (r x j - segmentMeanVec r a b j) ^ 2 ≤
        ∑ x ∈ Finset.Ioc a b, (r x j - p j m) ^ 2
      rw [← hμ]
      exact sum_sq_sub_mean_le (Finset.Ioc a b) (fun t ↦ r t j) (p j m)
    have hcoord_each : ∀ j : Fin V, ∑ t ∈ Finset.Ioc a b, (r t j - p j m) ^ 2 ≤
        ((b - a : ℕ) : ℝ) * δ ^ 2 + 2 * (M : ℝ) := by
      intro j
      set sIn : Finset ℕ := (Finset.Ioc a b).filter (· ∈ Finset.Ioc (a + M) (b - M))
      set sOut : Finset ℕ := (Finset.Ioc a b).filter (fun t ↦ ¬ t ∈ Finset.Ioc (a + M) (b - M))
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc a b) (· ∈ Finset.Ioc (a + M) (b - M))
        (fun t ↦ (r t j - p j m) ^ 2)]
      have hsIn_le : ∑ t ∈ sIn, (r t j - p j m) ^ 2 ≤ ((b - a : ℕ) : ℝ) * δ ^ 2 := by
        calc ∑ t ∈ sIn, (r t j - p j m) ^ 2
            ≤ ∑ _t ∈ sIn, δ ^ 2 := by
                refine Finset.sum_le_sum fun t ht ↦ ?_
                rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc] at ht
                rw [← sq_abs (r t j - p j m)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hr_approx m j t ht.2.1 ht.2.2) 2
          _ = (sIn.card : ℝ) * δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((b - a : ℕ) : ℝ) * δ ^ 2 := by
                gcongr
                rw [← Nat.card_Ioc a b]
                exact Finset.card_filter_le _ _
      have hsOut_sub : sOut ⊆ Finset.Ioc a (a + M) ∪ Finset.Ioc (b - M) b := by
        intro t ht
        rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc] at ht
        rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]
        omega
      have hsOut_card : sOut.card ≤ 2 * M := by
        calc sOut.card
            ≤ (Finset.Ioc a (a + M) ∪ Finset.Ioc (b - M) b).card := Finset.card_le_card hsOut_sub
          _ ≤ (Finset.Ioc a (a + M)).card + (Finset.Ioc (b - M) b).card := Finset.card_union_le _ _
          _ = (a + M - a) + (b - (b - M)) := by rw [Nat.card_Ioc, Nat.card_Ioc]
          _ ≤ 2 * M := by omega
      have hsOut_le : ∑ t ∈ sOut, (r t j - p j m) ^ 2 ≤ 2 * (M : ℝ) := by
        calc ∑ t ∈ sOut, (r t j - p j m) ^ 2
            ≤ ∑ _t ∈ sOut, (1 : ℝ) := by
                refine Finset.sum_le_sum fun t _ ↦ ?_
                have ht1 := hr_Icc t j
                have hp1 := hp j m
                have habs : |r t j - p j m| ≤ 1 := abs_le.mpr ⟨by linarith [ht1.1, hp1.2],
                  by linarith [ht1.2, hp1.1]⟩
                rw [← sq_abs (r t j - p j m)]
                exact pow_le_one₀ (abs_nonneg _) habs
          _ = (sOut.card : ℝ) := by simp
          _ ≤ 2 * (M : ℝ) := by exact_mod_cast hsOut_card
      linarith
    have htotal : ∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2 ≤
        (V : ℝ) * (((b - a : ℕ) : ℝ) * δ ^ 2 + 2 * (M : ℝ)) := by
      calc ∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2
          ≤ ∑ _j : Fin V, (((b - a : ℕ) : ℝ) * δ ^ 2 + 2 * (M : ℝ)) :=
              hcoord_sum.trans (Finset.sum_le_sum fun j _ ↦ hcoord_each j)
        _ = (V : ℝ) * (((b - a : ℕ) : ℝ) * δ ^ 2 + 2 * (M : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (∑ t ∈ Finset.Ioc a b, ‖r t - segmentMeanVec r a b‖ ^ 2) / ((b - a : ℕ) : ℝ)
        ≤ (V : ℝ) * (((b - a : ℕ) : ℝ) * δ ^ 2 + 2 * (M : ℝ)) / ((b - a : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right htotal hba_pos.le
      _ = (V : ℝ) * (δ ^ 2 + (2 * (M : ℝ)) / ((b - a : ℕ) : ℝ)) := by
            field_simp [hba_pos.ne']
      _ ≤ (V : ℝ) * (δ ^ 2 + (2 * (M : ℝ)) / L_min) := by
            gcongr
            exact hL_le m
  calc ∑ m : Fin (k + 1),
        (∑ t ∈ Finset.Ioc (τStar m.castSucc) (τStar m.succ),
          ‖r t - segmentMeanVec r (τStar m.castSucc) (τStar m.succ)‖ ^ 2) /
            ((τStar m.succ - τStar m.castSucc : ℕ) : ℝ)
      ≤ ∑ _m : Fin (k + 1), (V : ℝ) * (δ ^ 2 + (2 * (M : ℝ)) / L_min) :=
          Finset.sum_le_sum fun m _ ↦ hseg_le m
    _ = ((k + 1 : ℕ) : ℝ) * (V : ℝ) * (δ ^ 2 + (2 * (M : ℝ)) / L_min) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end Papers.arxiv_2105_05341

end
