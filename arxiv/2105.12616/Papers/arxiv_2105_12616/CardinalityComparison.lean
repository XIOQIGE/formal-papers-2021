module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Computations regarding
   certain graphs associated to finite polar spaces", arXiv:2105.12616,
   https://arxiv.org/abs/2105.12616. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12616.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cardinality Comparison for Singular Subspaces in Finite Polar Spaces

This module formalizes Sections 2.1 and 2.2 of Antonio Pasini, *"Computations regarding certain
graphs associated to finite polar spaces"*, `arXiv:2105.12616v1`:

- Direct comparison $\delta_{n,s,t}(0) < \delta_{n,s,t}(n - 2)$ for $n \ge 3$.
- Unimodality and maximizer characterization for $\delta_{n,s,t}$ around $i_{\mathrm{max}}$
  (Proposition `maximum`), the affirmative families for Question `quest` when $s = t$ and
  $3 \mid 2n - 1$, and the floor/ceiling remark.
- Necessary bounds on $(i, j)$ when $|\Delta_i| \ge |\Delta_j|$, $|\Delta_i| \le |\Delta_j|$,
  or $|\Delta_i| = |\Delta_j|$ (Propositions `lemma com 1`, `lemma com 2`, `lemma com 3`,
  repaired `lemma com 4`, and their corollaries), together with polar-space formulations on
  `Nat.card (RankSubspace P L i)`.
-/

public section

namespace Papers.arxiv_2105_12616

open PolarSpace

section DirectComparison

/-- For `3 ≤ n`, `2 ≤ s`, and `1 ≤ t`, `delta n s t 0 < delta n s t (n - 2)`. -/
theorem delta_zero_lt_delta_sub_two {n s t : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s) (ht : 1 ≤ t) :
    delta n s t 0 < delta n s t (n - 2) := by
  have hprod_eq :
      ∏ u ∈ Finset.Icc 1 (n - 2), (s ^ (n - u) - 1) =
        ∏ u ∈ Finset.Icc 1 (n - 2), (s ^ (u + 1) - 1) :=
    Finset.prod_bij (fun u _ ↦ n - 1 - u)
      (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega)
      (fun u₁ hu₁ u₂ hu₂ _ ↦ by simp only [Finset.mem_Icc] at hu₁ hu₂; omega)
      (fun v hv ↦ by simp only [Finset.mem_Icc] at hv; exact ⟨n - 1 - v, by simp; omega, by omega⟩)
      (fun u hu ↦ by simp only [Finset.mem_Icc] at hu; congr 2; omega)
  have hA_gt : 1 < ∏ u ∈ Finset.Icc 1 (n - 2), (s ^ (n - u - 1) * t + 1) := by
    have hle : s ^ (n - 1 - 1) * t + 1 ≤
        ∏ u ∈ Finset.Icc 1 (n - 2), (s ^ (n - u - 1) * t + 1) :=
      Finset.single_le_prod (f := fun u ↦ s ^ (n - u - 1) * t + 1)
        (fun _ _ ↦ Nat.succ_le_succ (Nat.zero_le _))
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hp : 1 ≤ s ^ (n - 1 - 1) := Nat.one_le_pow _ s (by omega)
    exact lt_of_lt_of_le (by nlinarith) hle
  have hB_pos : 0 < ∏ u ∈ Finset.Icc 1 (n - 2), (s ^ (u + 1) - 1) :=
    Finset.prod_pos fun u _ ↦ Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))
  have hmul := lt_mul_of_one_lt_left hB_pos hA_gt
  rw [← hprod_eq, ← Finset.prod_mul_distrib] at hmul
  rw [← not_le]
  intro hle
  rw [delta_ge_iff_prod_le hs (by omega : 0 ≤ n - 2) (by omega : n - 2 < n)] at hle
  simp only [Nat.zero_add] at hle; omega

/-- Polar-space version of `delta_zero_lt_delta_sub_two` for `Nat.card (RankSubspace P L _)`. -/
theorem natCard_rankSubspace_zero_lt_sub_two {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] (hn : 3 ≤ n) :
    Nat.card (RankSubspace P L 0) < Nat.card (RankSubspace P L (n - 2)) := by
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega),
    delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega)]
  exact delta_zero_lt_delta_sub_two hn
    (IsFinitePolarSpace.two_le_s (P := P) (L := L))
    (IsFinitePolarSpace.one_le_t (P := P) (L := L))

end DirectComparison

section StepComparisonAndMax

private lemma factor_sub_one_eq_int (a s t : ℕ) (hs : 1 ≤ s) :
    (((s ^ a * t + 1) * (s ^ (a + 1) - 1) : ℕ) : ℤ) + 1 =
      (s : ℤ) ^ (2 * a + 1) * t + (s : ℤ) ^ a * ((s : ℤ) - t) := by
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
    Nat.cast_sub (Nat.one_le_pow _ s hs), Nat.cast_pow, Nat.cast_one]
  have hpow : (s : ℤ) ^ a * (s : ℤ) ^ (a + 1) = (s : ℤ) ^ (2 * a + 1) := by
    rw [← pow_add]; congr 1; omega
  calc
    ((s : ℤ) ^ a * t + 1) * ((s : ℤ) ^ (a + 1) - 1) + 1
        = (s : ℤ) ^ a * (s : ℤ) ^ (a + 1) * t + (s : ℤ) ^ (a + 1) - (s : ℤ) ^ a * t := by ring
    _ = (s : ℤ) ^ (2 * a + 1) * t + (s : ℤ) ^ a * ((s : ℤ) - t) := by
          rw [hpow, pow_succ]; ring

private lemma factor_bounds {a s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    (logHalfIndex s t ≤ 1 →
      s ^ (2 * a + 1) - 1 < (s ^ a * t + 1) * (s ^ (a + 1) - 1) ∧
        (s ^ a * t + 1) * (s ^ (a + 1) - 1) < s ^ (2 * a + 2) - 1) ∧
    (logHalfIndex s t = 2 →
      (s ^ a * t + 1) * (s ^ (a + 1) - 1) = s ^ (2 * a + 2) - 1) ∧
    (3 ≤ logHalfIndex s t →
      s ^ (2 * a + 2) - 1 < (s ^ a * t + 1) * (s ^ (a + 1) - 1) ∧
        (s ^ a * t + 1) * (s ^ (a + 1) - 1) < s ^ (2 * a + 3) - 1) := by
  have ht1 : 1 ≤ t := one_le_of_hasClassicalOrderRatio hs h
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  have ha_pos : (0 : ℤ) < (s : ℤ) ^ a := pow_pos (by omega) a
  have h2a_gt : (s : ℤ) ^ a < (s : ℤ) ^ (2 * a + 1) := by
    have : (s : ℤ) ^ a * 1 < (s : ℤ) ^ a * (s : ℤ) ^ (a + 1) :=
      mul_lt_mul_of_pos_left (one_lt_pow₀ (by omega) (by omega)) ha_pos
    rwa [mul_one, ← pow_add, show a + (a + 1) = 2 * a + 1 by omega] at this
  have hadd := factor_sub_one_eq_int a s t (by omega)
  have hpow2 : (s : ℤ) ^ (2 * a + 2) = (s : ℤ) ^ (2 * a + 1) * s := by
    rw [show 2 * a + 2 = (2 * a + 1) + 1 by omega, pow_succ]
  have hdiff_lo (h1 : t < s) :
      s ^ (2 * a + 1) - 1 < (s ^ a * t + 1) * (s ^ (a + 1) - 1) ∧
        (s ^ a * t + 1) * (s ^ (a + 1) - 1) < s ^ (2 * a + 2) - 1 := by
    have h1_z : (t : ℤ) < s := by exact_mod_cast h1
    have ht_z : (1 : ℤ) ≤ t := by exact_mod_cast ht1
    have hterm1 := le_mul_of_one_le_right (pow_nonneg (by omega : (0 : ℤ) ≤ s) (2 * a + 1)) ht_z
    have hterm2 := mul_pos ha_pos (by omega : (0 : ℤ) < s - t)
    have hdiff := mul_pos (by linarith [h2a_gt] : (0 : ℤ) < (s : ℤ) ^ (2 * a + 1) - (s : ℤ) ^ a)
      (by omega : (0 : ℤ) < s - t)
    have hlo' : s ^ (2 * a + 1) < (s ^ a * t + 1) * (s ^ (a + 1) - 1) + 1 := by
      exact_mod_cast (by linarith [hadd] :
        (s : ℤ) ^ (2 * a + 1) < (((s ^ a * t + 1) * (s ^ (a + 1) - 1) : ℕ) : ℤ) + 1)
    have hhi' : (s ^ a * t + 1) * (s ^ (a + 1) - 1) + 1 < s ^ (2 * a + 2) := by
      exact_mod_cast (by nlinarith [hadd, hpow2] :
        (((s ^ a * t + 1) * (s ^ (a + 1) - 1) : ℕ) : ℤ) + 1 < (s : ℤ) ^ (2 * a + 2))
    have hp1 : 1 ≤ s ^ (2 * a + 1) := Nat.one_le_pow _ s (by omega)
    omega
  have hdiff_hi (h1 : s < t) (h2 : t ≤ s ^ 2) :
      s ^ (2 * a + 2) - 1 < (s ^ a * t + 1) * (s ^ (a + 1) - 1) ∧
        (s ^ a * t + 1) * (s ^ (a + 1) - 1) < s ^ (2 * a + 3) - 1 := by
    have h1_z : (s : ℤ) < t := by exact_mod_cast h1
    have h2_z : (t : ℤ) ≤ (s : ℤ) ^ 2 := by exact_mod_cast h2
    have hpow3 : (s : ℤ) ^ (2 * a + 3) = (s : ℤ) ^ (2 * a + 1) * (s : ℤ) ^ 2 := by
      rw [show 2 * a + 3 = (2 * a + 1) + 2 by omega, pow_add]
    have hdiff := mul_pos (by linarith [h2a_gt] : (0 : ℤ) < (s : ℤ) ^ (2 * a + 1) - (s : ℤ) ^ a)
      (by omega : (0 : ℤ) < t - s)
    have ht1' := mul_nonneg (pow_nonneg (by omega : (0 : ℤ) ≤ s) (2 * a + 1))
      (by omega : (0 : ℤ) ≤ (s : ℤ) ^ 2 - t)
    have ht2' := mul_pos ha_pos (by omega : (0 : ℤ) < t - s)
    have hlo' : s ^ (2 * a + 2) < (s ^ a * t + 1) * (s ^ (a + 1) - 1) + 1 := by
      exact_mod_cast (by nlinarith [hadd, hpow2] :
        (s : ℤ) ^ (2 * a + 2) < (((s ^ a * t + 1) * (s ^ (a + 1) - 1) : ℕ) : ℤ) + 1)
    have hhi' : (s ^ a * t + 1) * (s ^ (a + 1) - 1) + 1 < s ^ (2 * a + 3) := by
      exact_mod_cast (by linarith [hadd, hpow3] :
        (((s ^ a * t + 1) * (s ^ (a + 1) - 1) : ℕ) : ℤ) + 1 < (s : ℤ) ^ (2 * a + 3))
    have hp2 : 1 ≤ s ^ (2 * a + 2) := Nat.one_le_pow _ s (by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hle1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have ht0 := (logHalfIndex_eq_zero_iff hs h).mp h0; exact hdiff_lo (by rw [ht0]; omega)
    · have htsq := (logHalfIndex_eq_one_iff hs h).mp h1
      have hs4 := four_le_s_of_sq_eq hs htsq
      have ht2 : 2 ≤ t := by
        by_contra hlt; have ht_eq : t = 1 := by omega
        simp [ht_eq] at htsq; omega
      exact hdiff_lo (by
        nlinarith [show t < t ^ 2 from lt_self_pow₀ (by omega : 1 < t) (by omega : 1 < 2)])
  · intro h2
    rw [(logHalfIndex_eq_two_iff hs h).mp h2]
    have hp : 1 ≤ s ^ (a + 1) := Nat.one_le_pow _ s (by omega)
    have hp2 : 1 ≤ (s ^ (a + 1)) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [show s ^ a * s = s ^ (a + 1) by rw [pow_succ],
      show (s ^ (a + 1) + 1) * (s ^ (a + 1) - 1) = (s ^ (a + 1)) ^ 2 - 1 by
        zify [hp, hp2]; ring,
      ← pow_mul, show (a + 1) * 2 = 2 * a + 2 by omega]
  · intro hge3
    exact hdiff_hi ((s_lt_t_iff_logHalfIndex hs h).mpr (by omega))
      (le_sq_of_hasClassicalOrderRatio hs h)

private lemma pow_sub_one_lt_iff {s a b : ℕ} (hs : 2 ≤ s) : s ^ a - 1 < s ^ b - 1 ↔ a < b := by
  have ha : 1 ≤ s ^ a := Nat.one_le_pow _ s (by omega)
  have hb : 1 ≤ s ^ b := Nat.one_le_pow _ s (by omega)
  exact ⟨fun _ ↦ (Nat.pow_lt_pow_iff_right (by omega : 1 < s)).mp (by omega),
    fun h ↦ by have := Nat.pow_lt_pow_right (by omega : 1 < s) h; omega⟩

private lemma pow_sub_one_le {s a b : ℕ} (hs : 2 ≤ s) (hab : a ≤ b) : s ^ a - 1 ≤ s ^ b - 1 := by
  have := Nat.pow_le_pow_right (by omega : 1 ≤ s) hab; omega

private lemma factor_lt_sub_one_iff {a b s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    (s ^ a * t + 1) * (s ^ (a + 1) - 1) < s ^ b - 1 ↔
      (if logHalfIndex s t ≤ 1 then 2 * a + 1 else 2 * a + 2) < b := by
  have ⟨hb01, hb2, hb34⟩ := factor_bounds (a := a) hs h
  rcases Nat.lt_or_ge (logHalfIndex s t) 2 with hle1 | hge2
  · obtain ⟨_, _⟩ := hb01 (by omega)
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by omega) hn]
    exact ⟨fun _ ↦ by by_contra; have := pow_sub_one_le hs (by omega : b ≤ 2 * a + 1); omega,
      fun _ ↦ by have := pow_sub_one_le hs (by omega : 2 * a + 2 ≤ b); omega⟩
  · rw [ite_eq_right_iff.mpr fun hl ↦ absurd hl (by omega)]
    rcases eq_or_lt_of_le hge2 with h2 | hge3
    · rw [hb2 h2.symm, pow_sub_one_lt_iff hs]
    · obtain ⟨_, _⟩ := hb34 (by omega)
      exact ⟨fun _ ↦ by by_contra; have := pow_sub_one_le hs (by omega : b ≤ 2 * a + 2); omega,
        fun _ ↦ by have := pow_sub_one_le hs (by omega : 2 * a + 3 ≤ b); omega⟩

private lemma sub_one_lt_factor_iff {a b s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    s ^ b - 1 < (s ^ a * t + 1) * (s ^ (a + 1) - 1) ↔
      b < (if logHalfIndex s t ≤ 2 then 2 * a + 2 else 2 * a + 3) := by
  have ⟨hb01, hb2, hb34⟩ := factor_bounds (a := a) hs h
  rcases Nat.lt_or_ge (logHalfIndex s t) 2 with hle1 | hge2
  · obtain ⟨_, _⟩ := hb01 (by omega)
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by omega) hn]
    exact ⟨fun _ ↦ by by_contra; have := pow_sub_one_le hs (by omega : 2 * a + 2 ≤ b); omega,
      fun _ ↦ by have := pow_sub_one_le hs (by omega : b ≤ 2 * a + 1); omega⟩
  · rcases eq_or_lt_of_le hge2 with h2 | hge3
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by omega) hn, hb2 h2.symm, pow_sub_one_lt_iff hs]
    · obtain ⟨_, _⟩ := hb34 (by omega)
      rw [ite_eq_right_iff.mpr fun hl ↦ absurd hl (by omega)]
      exact ⟨fun _ ↦ by by_contra; have := pow_sub_one_le hs (by omega : 2 * a + 3 ≤ b); omega,
        fun _ ↦ by have := pow_sub_one_le hs (by omega : b ≤ 2 * a + 2); omega⟩

private lemma delta_lt_succ_iff_aux {n s t i : ℕ} (hs : 2 ≤ s) (hi : i + 1 < n) :
    delta n s t i < delta n s t (i + 1) ↔
      s ^ (i + 2) - 1 < (s ^ (n - 2 - i) * t + 1) * (s ^ (n - 1 - i) - 1) := by
  have hstep := delta_step_mul_sub_one (t := t) hs hi
  have hden : 0 < s ^ (i + 2) - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))
  exact ⟨fun hlt ↦ Nat.lt_of_mul_lt_mul_left
      (by rw [← hstep]; exact Nat.mul_lt_mul_of_pos_right hlt hden),
    fun hlt ↦ Nat.lt_of_mul_lt_mul_right
      (by rw [hstep]; exact Nat.mul_lt_mul_of_pos_left hlt (delta_pos hs (by omega)))⟩

private lemma delta_succ_lt_iff_aux {n s t i : ℕ} (hs : 2 ≤ s) (hi : i + 1 < n) :
    delta n s t (i + 1) < delta n s t i ↔
      (s ^ (n - 2 - i) * t + 1) * (s ^ (n - 1 - i) - 1) < s ^ (i + 2) - 1 := by
  have hstep := delta_step_mul_sub_one (t := t) hs hi
  have hden : 0 < s ^ (i + 2) - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))
  exact ⟨fun hlt ↦ Nat.lt_of_mul_lt_mul_left
      (by rw [← hstep]; exact Nat.mul_lt_mul_of_pos_right hlt hden),
    fun hlt ↦ Nat.lt_of_mul_lt_mul_right
      (by rw [hstep]; exact Nat.mul_lt_mul_of_pos_left hlt (delta_pos hs (by omega)))⟩

/-- When `s ≠ t ∨ (2 * n) % 3 ≠ 1`, `delta n s t i < delta n s t (i + 1) ↔ i < iMax n s t`. -/
theorem delta_lt_succ_iff {n s t i : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hi : i + 1 < n) (hne : s ≠ t ∨ (2 * n) % 3 ≠ 1) :
    delta n s t i < delta n s t (i + 1) ↔ i < iMax n s t := by
  rw [delta_lt_succ_iff_aux hs hi, show n - 1 - i = n - 2 - i + 1 by omega,
    sub_one_lt_factor_iff hs h, iMax_eq_div (by omega) hs h]
  have he4 := logHalfIndex_le_four s t
  by_cases h2 : logHalfIndex s t = 2
  · have hmod : (2 * n) % 3 ≠ 1 :=
      hne.resolve_left (not_not.mpr ((logHalfIndex_eq_two_iff hs h).mp h2).symm)
    rw [h2]; simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, ite_true, ite_false]; omega
  · split_ifs <;> omega

/-- Unconditionally for classical orders and `i + 1 < n`,
`delta n s t (i + 1) < delta n s t i ↔ iMax n s t ≤ i`. -/
theorem delta_succ_lt_iff {n s t i : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hi : i + 1 < n) :
    delta n s t (i + 1) < delta n s t i ↔ iMax n s t ≤ i := by
  rw [delta_succ_lt_iff_aux hs hi, show n - 1 - i = n - 2 - i + 1 by omega,
    factor_lt_sub_one_iff hs h, iMax_eq_div (by omega) hs h]
  split_ifs <;> omega

/-- When `1 ≤ n` and `(2 * n) % 3 = 1`, `1 ≤ iMax n s s` and `iMax n s s < n`. -/
theorem one_le_iMax_of_mod_three {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (hmod : (2 * n) % 3 = 1) :
    1 ≤ iMax n s s ∧ iMax n s s < n := by
  have he : logHalfIndex s s = 2 :=
    (logHalfIndex_eq_two_iff hs (hasClassicalOrderRatio_self s)).mpr rfl
  rw [iMax_eq_div hn hs (hasClassicalOrderRatio_self s), he]
  simp only [Nat.reduceEqDiff, ite_false]; omega

/-- Twin maximizers when `t = s` and `(2 * n) % 3 = 1`:
`delta n s s (iMax n s s - 1) = delta n s s (iMax n s s)`. -/
theorem delta_iMax_sub_one_eq_iMax {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (hmod : (2 * n) % 3 = 1) :
    delta n s s (iMax n s s - 1) = delta n s s (iMax n s s) := by
  obtain ⟨h1, hlt⟩ := one_le_iMax_of_mod_three hn hs hmod
  set k := iMax n s s - 1
  have hk_succ : k + 1 = iMax n s s := by omega
  have hstep := delta_step_mul_sub_one (t := s) hs (by omega : k + 1 < n)
  have he : logHalfIndex s s = 2 :=
    (logHalfIndex_eq_two_iff hs (hasClassicalOrderRatio_self s)).mpr rfl
  have himax : iMax n s s = (2 * n - 1) / 3 := by
    rw [iMax_eq_div hn hs (hasClassicalOrderRatio_self s), he]
    simp only [Nat.reduceEqDiff, ite_false]
  have ⟨_, hb2, _⟩ := factor_bounds (a := n - 2 - k) hs (hasClassicalOrderRatio_self s)
  have hfac := hb2 he
  rw [show n - 2 - k + 1 = n - 1 - k by omega, show 2 * (n - 2 - k) + 2 = k + 2 by omega] at hfac
  rw [hfac] at hstep
  have hden : 0 < s ^ (k + 2) - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))
  rw [← hk_succ]
  exact (Nat.mul_right_cancel hden hstep).symm

/-- When `t = s`, `(2 * n) % 3 = 1`, and `i + 1 < n`,
`delta n s s i < delta n s s (i + 1) ↔ i + 1 < iMax n s s`. -/
theorem delta_lt_succ_iff_twin {n s i : ℕ} (hs : 2 ≤ s) (hmod : (2 * n) % 3 = 1)
    (hi : i + 1 < n) :
    delta n s s i < delta n s s (i + 1) ↔ i + 1 < iMax n s s := by
  have he : logHalfIndex s s = 2 :=
    (logHalfIndex_eq_two_iff hs (hasClassicalOrderRatio_self s)).mpr rfl
  rw [delta_lt_succ_iff_aux hs hi, show n - 1 - i = n - 2 - i + 1 by omega,
    sub_one_lt_factor_iff hs (hasClassicalOrderRatio_self s),
    iMax_eq_div (by omega) hs (hasClassicalOrderRatio_self s), he]
  simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, ite_true, ite_false]; omega

private lemma iMax_lt_n {n s t : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t) :
    iMax n s t < n := by
  rw [iMax_eq_div hn hs h]; split_ifs <;> omega

private lemma nat_chain_lt {f : ℕ → ℕ} {i j : ℕ} (hij : i < j)
    (hstep : ∀ k, i ≤ k → k < j → f k < f (k + 1)) : f i < f j := by
  induction j, hij using Nat.le_induction with
  | base => exact hstep i le_rfl (by omega)
  | succ k _ ih =>
    exact lt_trans (ih fun m hm1 hm2 ↦ hstep m hm1 (by omega)) (hstep k (by omega) (by omega))

private lemma nat_chain_anti_lt {f : ℕ → ℕ} {i j : ℕ} (hij : i < j)
    (hstep : ∀ k, i ≤ k → k < j → f (k + 1) < f k) : f j < f i := by
  induction j, hij using Nat.le_induction with
  | base => exact hstep i le_rfl (by omega)
  | succ k _ ih =>
    exact lt_trans (hstep k (by omega) (by omega)) (ih fun m hm1 hm2 ↦ hstep m hm1 (by omega))

/-- Proposition `maximum` (part 1a): if `s ≠ t ∨ (2 * n) % 3 ≠ 1`, `delta n s t` is strictly
increasing on `0, ..., iMax n s t`. -/
theorem delta_strictMono_le_iMax {n s t : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) (hne : s ≠ t ∨ (2 * n) % 3 ≠ 1) {i j : ℕ}
    (hij : i < j) (hj : j ≤ iMax n s t) :
    delta n s t i < delta n s t j :=
  nat_chain_lt hij fun k _ hkj ↦
    (delta_lt_succ_iff hs h
      (lt_of_le_of_lt (by omega : k + 1 ≤ j) (lt_of_le_of_lt hj (iMax_lt_n hn hs h))) hne).mpr
      (by omega)

/-- Proposition `maximum` (part 1b): `delta n s t` is strictly decreasing on
`iMax n s t, ..., n - 1`. -/
theorem delta_strictAnti_ge_iMax {n s t : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    {i j : ℕ} (hi : iMax n s t ≤ i) (hij : i < j) (hj : j < n) :
    delta n s t j < delta n s t i :=
  nat_chain_anti_lt hij fun k hik hkj ↦ (delta_succ_lt_iff hs h (by omega)).mpr (by omega)

/-- Proposition `maximum` (global maximality): `delta n s t i ≤ delta n s t (iMax n s t)`
for all `i < n`. -/
theorem delta_le_iMax {n s t : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    {i : ℕ} (hi : i < n) :
    delta n s t i ≤ delta n s t (iMax n s t) := by
  rcases lt_trichotomy i (iMax n s t) with hlt | rfl | hgt
  · by_cases htwin : t = s ∧ (2 * n) % 3 = 1
    · rw [htwin.1] at hlt ⊢
      have hmod := htwin.2
      by_cases heq : i = iMax n s s - 1
      · rw [heq, delta_iMax_sub_one_eq_iMax hn hs hmod]
      · have hlt_sub : delta n s s i < delta n s s (iMax n s s - 1) :=
          nat_chain_lt (by omega) fun k _ hkm ↦ (delta_lt_succ_iff_twin hs hmod (by
            have := iMax_lt_n hn hs (hasClassicalOrderRatio_self s); omega)).mpr (by omega)
        rw [delta_iMax_sub_one_eq_iMax hn hs hmod] at hlt_sub; exact hlt_sub.le
    · have hne : s ≠ t ∨ (2 * n) % 3 ≠ 1 := by
        by_contra hc; push Not at hc; exact htwin ⟨hc.1.symm, hc.2⟩
      exact (delta_strictMono_le_iMax hn hs h hne hlt le_rfl).le
  · exact le_rfl
  · exact (delta_strictAnti_ge_iMax hs h le_rfl hgt hi).le

/-- Proposition `maximum` (part 2a): when `t = s` and `(2 * n) % 3 = 1`, `delta n s s` is
strictly increasing on `0, ..., iMax n s s - 1`. -/
theorem delta_strictMono_le_iMax_sub_one {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (hmod : (2 * n) % 3 = 1) {i j : ℕ} (hij : i < j) (hj : j ≤ iMax n s s - 1) :
    delta n s s i < delta n s s j :=
  nat_chain_lt hij fun k _ hkj ↦
    (delta_lt_succ_iff_twin hs hmod (by
      have := iMax_lt_n hn hs (hasClassicalOrderRatio_self s); omega)).mpr (by omega)

/-- Proposition `maximum` (part 2b): when `t = s` and `(2 * n) % 3 = 1`, `delta n s s` is
strictly decreasing on `iMax n s s, ..., n - 1`. -/
theorem delta_strictAnti_ge_iMax_twin {n s : ℕ} (hs : 2 ≤ s) (hmod : (2 * n) % 3 = 1)
    {i j : ℕ} (hi : iMax n s s ≤ i) (hij : i < j) (hj : j < n) :
    delta n s s j < delta n s s i := by
  have he : logHalfIndex s s = 2 :=
    (logHalfIndex_eq_two_iff hs (hasClassicalOrderRatio_self s)).mpr rfl
  have himax : iMax n s s = (2 * n - 1) / 3 := by
    rw [iMax_eq_div (by omega) hs (hasClassicalOrderRatio_self s), he]
    simp only [Nat.reduceEqDiff, ite_false]
  refine nat_chain_anti_lt hij fun k hik hkj ↦ ?_
  rw [delta_succ_lt_iff_aux hs (by omega), show n - 1 - k = n - 2 - k + 1 by omega,
    factor_lt_sub_one_iff hs (hasClassicalOrderRatio_self s), he]
  simp only [Nat.reduceLeDiff, ite_false]; omega

/-- Polar-space version of `delta_strictMono_le_iMax`. -/
theorem natCard_rankSubspace_strictMono_le_iMax {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] (hn : 1 ≤ n) (h : HasClassicalOrderRatio s t)
    (hne : s ≠ t ∨ (2 * n) % 3 ≠ 1) {i j : ℕ} (hij : i < j) (hj : j ≤ iMax n s t) :
    Nat.card (RankSubspace P L i) < Nat.card (RankSubspace P L j) := by
  have hs := IsFinitePolarSpace.two_le_s (P := P) (L := L)
  have hlt := iMax_lt_n hn hs h
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega),
    delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega)]
  exact delta_strictMono_le_iMax hn hs h hne hij hj

/-- Polar-space version of `delta_strictAnti_ge_iMax`. -/
theorem natCard_rankSubspace_strictAnti_ge_iMax {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] (h : HasClassicalOrderRatio s t) {i j : ℕ}
    (hi : iMax n s t ≤ i) (hij : i < j) (hj : j < n) :
    Nat.card (RankSubspace P L j) < Nat.card (RankSubspace P L i) := by
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) hj,
    delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega)]
  exact delta_strictAnti_ge_iMax (IsFinitePolarSpace.two_le_s (P := P) (L := L)) h hi hij hj

/-- Polar-space version of `delta_le_iMax`. -/
theorem natCard_rankSubspace_le_iMax {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] (hn : 1 ≤ n) (h : HasClassicalOrderRatio s t)
    {i : ℕ} (hi : i < n) :
    Nat.card (RankSubspace P L i) ≤ Nat.card (RankSubspace P L (iMax n s t)) := by
  have hs := IsFinitePolarSpace.two_le_s (P := P) (L := L)
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) hi,
    delta_eq_natCard_rankSubspace (P := P) (L := L) (iMax_lt_n hn hs h)]
  exact delta_le_iMax hn hs h hi

/-- Polar-space version of `delta_iMax_sub_one_eq_iMax`. -/
theorem natCard_rankSubspace_iMax_sub_one_eq_iMax {P L : Type*} [Membership P L] {n s : ℕ}
    [IsFinitePolarSpace P L n s s] (hn : 1 ≤ n) (hmod : (2 * n) % 3 = 1) :
    Nat.card (RankSubspace P L (iMax n s s - 1)) =
      Nat.card (RankSubspace P L (iMax n s s)) := by
  have hs := IsFinitePolarSpace.two_le_s (P := P) (L := L)
  have hlt := iMax_lt_n hn hs (hasClassicalOrderRatio_self s)
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega),
    delta_eq_natCard_rankSubspace (P := P) (L := L) hlt]
  exact delta_iMax_sub_one_eq_iMax hn hs hmod

/-- Polar-space version of `delta_strictMono_le_iMax_sub_one`. -/
theorem natCard_rankSubspace_strictMono_le_iMax_sub_one {P L : Type*} [Membership P L] {n s : ℕ}
    [IsFinitePolarSpace P L n s s] (hn : 1 ≤ n) (hmod : (2 * n) % 3 = 1) {i j : ℕ}
    (hij : i < j) (hj : j ≤ iMax n s s - 1) :
    Nat.card (RankSubspace P L i) < Nat.card (RankSubspace P L j) := by
  have hs := IsFinitePolarSpace.two_le_s (P := P) (L := L)
  have hlt := iMax_lt_n hn hs (hasClassicalOrderRatio_self s)
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega),
    delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega)]
  exact delta_strictMono_le_iMax_sub_one hn hs hmod hij hj

/-- Polar-space version of `delta_strictAnti_ge_iMax_twin`. -/
theorem natCard_rankSubspace_strictAnti_ge_iMax_twin {P L : Type*} [Membership P L] {n s : ℕ}
    [IsFinitePolarSpace P L n s s] (hmod : (2 * n) % 3 = 1) {i j : ℕ}
    (hi : iMax n s s ≤ i) (hij : i < j) (hj : j < n) :
    Nat.card (RankSubspace P L j) < Nat.card (RankSubspace P L i) := by
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) hj,
    delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega)]
  exact delta_strictAnti_ge_iMax_twin (IsFinitePolarSpace.two_le_s (P := P) (L := L)) hmod hi hij hj

/-- Affirmative answer to Question `quest` when `t = s` and `3 ∣ 2 * n - 1`:
`delta n s s ((2 * n - 4) / 3) = delta n s s ((2 * n - 1) / 3)`. -/
theorem quest_affirmative_of_two_mul_mod_three {n s : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s)
    (hdiv : 3 ∣ 2 * n - 1) :
    (2 * n - 4) / 3 < (2 * n - 1) / 3 ∧ (2 * n - 1) / 3 < n ∧
      delta n s s ((2 * n - 4) / 3) = delta n s s ((2 * n - 1) / 3) := by
  have hmod : (2 * n) % 3 = 1 := by omega
  have he : logHalfIndex s s = 2 :=
    (logHalfIndex_eq_two_iff hs (hasClassicalOrderRatio_self s)).mpr rfl
  have himax : iMax n s s = (2 * n - 1) / 3 := by
    rw [iMax_eq_div (by omega) hs (hasClassicalOrderRatio_self s), he]
    simp only [Nat.reduceEqDiff, ite_false]
  have hisub : iMax n s s - 1 = (2 * n - 4) / 3 := by rw [himax]; omega
  refine ⟨by omega, by omega, ?_⟩
  rw [← himax, ← hisub]
  exact delta_iMax_sub_one_eq_iMax (by omega) hs hmod

/-- Minimal affirmative witness for Question `quest`: `n = 5`, `i = 2`, `j = 3`, `t = s`. -/
theorem quest_affirmative_five {s : ℕ} (hs : 2 ≤ s) : delta 5 s s 2 = delta 5 s s 3 :=
  (quest_affirmative_of_two_mul_mod_three (n := 5) (s := s) (by omega) hs ⟨3, by norm_num⟩).2.2

/-- Polar-space witness for Question `quest` on the symplectic polar space `W(2n - 1, F)`. -/
theorem natCard_rankSubspace_symplectic_quest {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : 3 ≤ n) (hdiv : 3 ∣ 2 * n - 1) :
    (2 * n - 4) / 3 < (2 * n - 1) / 3 ∧ (2 * n - 1) / 3 < n ∧
      Nat.card (RankSubspace (SymplecticPolarPoint F n) (SymplecticPolarLine F n)
        ((2 * n - 4) / 3)) =
        Nat.card (RankSubspace (SymplecticPolarPoint F n) (SymplecticPolarLine F n)
          ((2 * n - 1) / 3)) := by
  have hfp := symplecticPolar_isFinitePolarSpace (F := F) (by omega : 2 ≤ n)
  obtain ⟨h1, h2, h3⟩ := quest_affirmative_of_two_mul_mod_three hn hfp.two_le_s hdiv
  refine ⟨h1, h2, ?_⟩
  rw [delta_eq_natCard_rankSubspace (P := SymplecticPolarPoint F n)
      (L := SymplecticPolarLine F n) (by omega),
    delta_eq_natCard_rankSubspace (P := SymplecticPolarPoint F n)
      (L := SymplecticPolarLine F n) h2]
  exact h3

/-- Remark (Section 2.1): when `(2n - 2 + log_s t) / 3` is not an integer, the floor and
ceiling-minus-one formulas coincide. -/
theorem iMax_floor_eq_ceil_sub_one_of_not_int {n s t : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hnot : ¬ ∃ m : ℤ, (2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3 = m) :
    Nat.floor ((2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3) =
      (Int.ceil ((2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3) - 1).toNat := by
  set x : ℝ := (2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3
  have hlog : 0 ≤ Real.logb (s : ℝ) (t : ℝ) :=
    Real.logb_nonneg (by exact_mod_cast (by omega : 1 < s)) (by exact_mod_cast ht)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hfl_lt : (Nat.floor x : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx0)
    fun heq ↦ hnot ⟨(Nat.floor x : ℤ), by exact_mod_cast heq.symm⟩
  have hceil : Int.ceil x = ((Nat.floor x + 1 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff]
    exact ⟨by push_cast; linarith, by push_cast; linarith [Nat.lt_floor_add_one x]⟩
  rw [hceil]; omega

/-- Remark (Section 2.1): when `(2n - 2 + log_s t) / 3` is a positive integer (`2 ≤ n`),
`⌈x⌉ - 1 < ⌊x⌋`. -/
theorem iMax_floor_gt_ceil_sub_one_of_int {n s t : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) {m : ℤ}
    (hm : (2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3 = m) :
    (Int.ceil ((2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3) - 1).toNat <
      Nat.floor ((2 * (n : ℝ) - 2 + Real.logb (s : ℝ) (t : ℝ)) / 3) := by
  have ht : 1 ≤ t := one_le_of_hasClassicalOrderRatio hs h
  have hlog : 0 ≤ Real.logb (s : ℝ) (t : ℝ) :=
    Real.logb_nonneg (by exact_mod_cast (by omega : 1 < s)) (by exact_mod_cast ht)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1 : 1 ≤ m := Int.le_of_sub_one_lt (by exact_mod_cast hm_pos)
  have hm_nat : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [hm, Int.ceil_intCast, hm_nat, Int.cast_natCast, Nat.floor_natCast]; omega

end StepComparisonAndMax

section GeneralComparison

private lemma sum_Icc_two_mul_add (c : ℕ) {i j : ℕ} (hij : i ≤ j) :
    ∑ u ∈ Finset.Icc (i + 1) j, 2 * (u + c) = (j - i) * (i + j + 1 + 2 * c) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Icc (i + 1) (k + 1) = insert (k + 1) (Finset.Icc (i + 1) k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]; zify [hk, show i ≤ k + 1 by omega]; ring

private lemma sum_Icc_sub_add {n i j c e : ℕ} (hjn : j + c ≤ n) :
    ∑ u ∈ Finset.Icc (i + 1) j, (4 * (n - u - c) + e) +
        ∑ u ∈ Finset.Icc (i + 1) j, 4 * (u + c) = (j - i) * (4 * n + e) := by
  rw [← Finset.sum_add_distrib]
  have hcon : ∑ u ∈ Finset.Icc (i + 1) j, (4 * (n - u - c) + e + 4 * (u + c)) =
      ∑ _u ∈ Finset.Icc (i + 1) j, (4 * n + e) :=
    Finset.sum_congr rfl fun u hu ↦ by rw [Finset.mem_Icc] at hu; omega
  rw [hcon, Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1; omega

private lemma prod_Icc_sq_pow_sum {S : Finset ℕ} {s t : ℕ} (hs : 2 ≤ s)
    (h : HasClassicalOrderRatio s t) (a : ℕ → ℕ) :
    (∏ u ∈ S, (s ^ (2 * a u) * t)) ^ 2 = s ^ ∑ u ∈ S, (4 * a u + logHalfIndex s t) := by
  rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun u _ ↦ by
    rw [mul_pow, ← pow_mul, pow_logHalfIndex_eq hs h, ← pow_add,
      show 2 * a u * 2 = 4 * a u by omega]

private lemma prod_lt_prod_nat {S : Finset ℕ} (hne : S.Nonempty) {f g : ℕ → ℕ}
    (hf : ∀ u ∈ S, 0 < f u) (hfg : ∀ u ∈ S, f u < g u) : ∏ u ∈ S, f u < ∏ u ∈ S, g u := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt := hfg a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa using ha_lt
    · exact Nat.mul_lt_mul'' ha_lt (ih hs_ne
        (fun u hu ↦ hf u (Finset.mem_insert_of_mem hu))
        (fun u hu ↦ hfg u (Finset.mem_insert_of_mem hu)))

private lemma prod_Icc_range_fwd (f : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    ∏ u ∈ Finset.Icc (i + 1) j, f u = ∏ r ∈ Finset.range (j - i), f (i + 1 + r) :=
  Finset.prod_bij (fun u _ ↦ u - (i + 1))
    (fun u hu ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hu ⊢; omega)
    (fun u₁ hu₁ u₂ hu₂ _ ↦ by simp only [Finset.mem_Icc] at hu₁ hu₂; omega)
    (fun r hr ↦ by simp only [Finset.mem_range] at hr
                   exact ⟨i + 1 + r, by simp only [Finset.mem_Icc]; omega, by omega⟩)
    (fun u hu ↦ by simp only [Finset.mem_Icc] at hu; congr 1; omega)

private lemma prod_Icc_range_bwd (f : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    ∏ u ∈ Finset.Icc (i + 1) j, f u = ∏ r ∈ Finset.range (j - i), f (j - r) :=
  Finset.prod_bij (fun u _ ↦ j - u)
    (fun u hu ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hu ⊢; omega)
    (fun u₁ hu₁ u₂ hu₂ _ ↦ by simp only [Finset.mem_Icc] at hu₁ hu₂; omega)
    (fun r hr ↦ by simp only [Finset.mem_range] at hr
                   exact ⟨j - r, by simp only [Finset.mem_Icc]; omega, by omega⟩)
    (fun u hu ↦ by simp only [Finset.mem_Icc] at hu; congr 1; omega)

/-- Cleared integer form of Proposition `lemma com 1`: if `delta n s t j ≤ delta n s t i`
with `i < j < n`, then `4 * n + logHalfIndex s t < 3 * (i + j + 3)`. -/
theorem lemma_com_1_int {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (hle : delta n s t j ≤ delta n s t i) :
    4 * n + logHalfIndex s t < 3 * (i + j + 3) := by
  have ht : 1 ≤ t := one_le_of_hasClassicalOrderRatio hs h
  have hprod_le := (delta_ge_iff_prod_le hs hij.le hj).mp hle
  have hne : (Finset.Icc (i + 1) j).Nonempty := ⟨i + 1, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
  have hL : ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (2 * (n - u - 1)) * t) <
      ∏ u ∈ Finset.Icc (i + 1) j, ((s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1)) := by
    refine prod_lt_prod_nat hne (fun u _ ↦ mul_pos (pow_pos (by omega) _) (by omega)) fun u hu ↦ ?_
    rw [Finset.mem_Icc] at hu
    have hp1 : 1 ≤ s ^ (n - u - 1) := Nat.one_le_pow _ s (by omega)
    have hpow : s ^ (n - u) = s ^ (n - u - 1) * s := by
      rw [← pow_succ, show n - u - 1 + 1 = n - u by omega]
    have hsub : s ^ (n - u - 1) ≤ s ^ (n - u) - 1 := by
      have : 2 * s ^ (n - u - 1) ≤ s ^ (n - u) := by rw [hpow]; nlinarith
      omega
    have h1 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (s ^ (n - u - 1) * t))
      (pow_pos (by omega : 0 < s) (n - u - 1))
    have h2 := Nat.mul_le_mul_left (s ^ (n - u - 1) * t + 1) hsub
    rw [show s ^ (2 * (n - u - 1)) * t = (s ^ (n - u - 1) * t) * s ^ (n - u - 1) by
      rw [show 2 * (n - u - 1) = (n - u - 1) + (n - u - 1) by omega, pow_add]; ring]
    exact lt_of_lt_of_le h1 h2
  have hR : ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) <
      ∏ u ∈ Finset.Icc (i + 1) j, s ^ (u + 1) :=
    prod_lt_prod_nat hne (fun u _ ↦ Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega)))
      fun u _ ↦ Nat.sub_lt (pow_pos (by omega) _) Nat.one_pos
  have hsq := Nat.pow_lt_pow_left (lt_of_lt_of_le hL (le_trans hprod_le hR.le)) (by omega : 2 ≠ 0)
  rw [prod_Icc_sq_pow_sum hs h (fun u ↦ n - u - 1), ← Finset.prod_pow,
    show ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1)) ^ 2 =
      s ^ ∑ u ∈ Finset.Icc (i + 1) j, 2 * (u + 1) by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun u _ ↦ by rw [← pow_mul, mul_comm (u + 1) 2],
    Nat.pow_lt_pow_iff_right (by omega : 1 < s)] at hsq
  have hadd := Nat.add_lt_add_right hsq (∑ u ∈ Finset.Icc (i + 1) j, 4 * (u + 1))
  rw [sum_Icc_sub_add (by omega : j + 1 ≤ n)] at hadd
  have hsumR : ∑ u ∈ Finset.Icc (i + 1) j, 2 * (u + 1) + ∑ u ∈ Finset.Icc (i + 1) j, 4 * (u + 1) =
      (j - i) * (3 * (i + j + 3)) := by
    rw [← Finset.sum_add_distrib, show ∑ u ∈ Finset.Icc (i + 1) j, (2 * (u + 1) + 4 * (u + 1)) =
      3 * ∑ u ∈ Finset.Icc (i + 1) j, 2 * (u + 1) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by omega,
      sum_Icc_two_mul_add 1 hij.le]
    ring
  rw [hsumR] at hadd
  exact Nat.lt_of_mul_lt_mul_left hadd

/-- Proposition `lemma com 1`: if `delta n s t j ≤ delta n s t i` (`i < j < n`), then
`2 * n + log_s t < 3 * (i + j + 3) / 2`. -/
theorem lemma_com_1 {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (hle : delta n s t j ≤ delta n s t i) :
    2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) < 3 * ((i : ℝ) + j + 3) / 2 := by
  have hint : ((4 * n + logHalfIndex s t : ℕ) : ℝ) < ((3 * (i + j + 3) : ℕ) : ℝ) := by
    exact_mod_cast lemma_com_1_int hs h hij hj hle
  rw [logb_eq_logHalfIndex_div_two hs h]; push_cast at hint; linarith

/-- Polar-space version of `lemma_com_1`. -/
theorem natCard_rankSubspace_lemma_com_1 {P L : Type*} [Membership P L] {n s t i j : ℕ}
    [IsFinitePolarSpace P L n s t] (h : HasClassicalOrderRatio s t) (hij : i < j)
    (hj : j < n) (hle : Nat.card (RankSubspace P L j) ≤ Nat.card (RankSubspace P L i)) :
    2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) < 3 * ((i : ℝ) + j + 3) / 2 := by
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) hj,
    delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega)] at hle
  exact lemma_com_1 (IsFinitePolarSpace.two_le_s (P := P) (L := L)) h hij hj hle

/-- Cleared integer form of Proposition `lemma com 2`: if `delta n s t i ≤ delta n s t j`
with `i < j < n`, then `3 * (i + j + 1) < 4 * n + logHalfIndex s t`. -/
theorem lemma_com_2_int {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (hle : delta n s t i ≤ delta n s t j) :
    3 * (i + j + 1) < 4 * n + logHalfIndex s t := by
  have ht : 1 ≤ t := one_le_of_hasClassicalOrderRatio hs h
  have hprod_ge := (delta_le_iff_prod_ge hs hij.le hj).mp hle
  have hne : (Finset.Icc (i + 1) j).Nonempty := ⟨i + 1, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
  have hL : ∏ u ∈ Finset.Icc (i + 1) j, s ^ u ≤ ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (u + 1) - 1) := by
    refine Finset.prod_le_prod fun u _ ↦ ?_
    have hp : 1 ≤ s ^ u := Nat.one_le_pow u s (by omega)
    have h2 : 2 * s ^ u ≤ s ^ (u + 1) := by rw [pow_succ]; nlinarith
    omega
  have hR : ∏ u ∈ Finset.Icc (i + 1) j, ((s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1)) <
      ∏ u ∈ Finset.Icc (i + 1) j, (s ^ (2 * (n - u)) * t) := by
    refine prod_lt_prod_nat hne
      (fun u hu ↦ mul_pos (Nat.succ_pos _)
        (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by rw [Finset.mem_Icc] at hu; omega))))
      fun u hu ↦ ?_
    rw [Finset.mem_Icc] at hu
    have hpos1 : 0 < s ^ (n - u - 1) * t := mul_pos (pow_pos (by omega) _) (by omega)
    have hpow : s ^ (n - u) = s ^ (n - u - 1) * s := by
      rw [← pow_succ, show n - u - 1 + 1 = n - u by omega]
    have hle1 : s ^ (n - u - 1) * t + 1 ≤ s ^ (n - u) * t := by
      have h2 : 2 * (s ^ (n - u - 1) * t) ≤ s ^ (n - u) * t := by
        rw [hpow, mul_right_comm, mul_comm 2]; exact Nat.mul_le_mul_left _ hs
      omega
    have hlt2 := Nat.sub_lt (pow_pos (by omega : 0 < s) (n - u)) Nat.one_pos
    have h1 := Nat.mul_le_mul_right (s ^ (n - u) - 1) hle1
    have h2 := Nat.mul_lt_mul_of_pos_left hlt2
      (mul_pos (pow_pos (by omega : 0 < s) (n - u)) (by omega : 0 < t))
    rw [show (s ^ (n - u) * t) * s ^ (n - u) = s ^ (2 * (n - u)) * t by
      rw [show 2 * (n - u) = (n - u) + (n - u) by omega, pow_add]; ring] at h2
    exact lt_of_le_of_lt h1 h2
  have hsq := Nat.pow_lt_pow_left (lt_of_le_of_lt (le_trans hL hprod_ge) hR) (by omega : 2 ≠ 0)
  rw [← Finset.prod_pow, prod_Icc_sq_pow_sum hs h (fun u ↦ n - u),
    show ∏ u ∈ Finset.Icc (i + 1) j, (s ^ u) ^ 2 = s ^ ∑ u ∈ Finset.Icc (i + 1) j, 2 * u by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun u _ ↦ by rw [← pow_mul, mul_comm u 2],
    Nat.pow_lt_pow_iff_right (by omega : 1 < s)] at hsq
  have hadd := Nat.add_lt_add_right hsq (∑ u ∈ Finset.Icc (i + 1) j, 4 * u)
  have hsumL : ∑ u ∈ Finset.Icc (i + 1) j, 2 * u + ∑ u ∈ Finset.Icc (i + 1) j, 4 * u =
      (j - i) * (3 * (i + j + 1)) := by
    rw [← Finset.sum_add_distrib, show ∑ u ∈ Finset.Icc (i + 1) j, (2 * u + 4 * u) =
      3 * ∑ u ∈ Finset.Icc (i + 1) j, 2 * (u + 0) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by omega,
      sum_Icc_two_mul_add 0 hij.le]
    ring
  have hsumR := sum_Icc_sub_add (n := n) (i := i) (j := j) (c := 0)
    (e := logHalfIndex s t) (by omega)
  simp only [Nat.sub_zero, Nat.add_zero] at hsumR
  rw [hsumL, hsumR] at hadd
  exact Nat.lt_of_mul_lt_mul_left hadd

/-- Proposition `lemma com 2`: if `delta n s t i ≤ delta n s t j` (`i < j < n`), then
`3 * (i + j + 1) / 2 < 2 * n + log_s t`. -/
theorem lemma_com_2 {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (hle : delta n s t i ≤ delta n s t j) :
    3 * ((i : ℝ) + j + 1) / 2 < 2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) := by
  have hint : ((3 * (i + j + 1) : ℕ) : ℝ) < ((4 * n + logHalfIndex s t : ℕ) : ℝ) := by
    exact_mod_cast lemma_com_2_int hs h hij hj hle
  rw [logb_eq_logHalfIndex_div_two hs h]; push_cast at hint; linarith

/-- Polar-space version of `lemma_com_2`. -/
theorem natCard_rankSubspace_lemma_com_2 {P L : Type*} [Membership P L] {n s t i j : ℕ}
    [IsFinitePolarSpace P L n s t] (h : HasClassicalOrderRatio s t) (hij : i < j)
    (hj : j < n) (hle : Nat.card (RankSubspace P L i) ≤ Nat.card (RankSubspace P L j)) :
    3 * ((i : ℝ) + j + 1) / 2 < 2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) := by
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega),
    delta_eq_natCard_rankSubspace (P := P) (L := L) hj] at hle
  exact lemma_com_2 (IsFinitePolarSpace.two_le_s (P := P) (L := L)) h hij hj hle

/-- Cleared integer form of Corollary `res com 1`: if `delta n s t i = delta n s t j`
(`i < j < n`), then `3 * (i + j) + 4 ≤ 4 * n + logHalfIndex s t ≤ 3 * (i + j) + 8`. -/
theorem res_com_1_int {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (heq : delta n s t i = delta n s t j) :
    3 * (i + j) + 4 ≤ 4 * n + logHalfIndex s t ∧
      4 * n + logHalfIndex s t ≤ 3 * (i + j) + 8 := by
  have h1 := lemma_com_1_int hs h hij hj heq.ge
  have h2 := lemma_com_2_int hs h hij hj heq.le
  omega

/-- Corollary `res com 1`: if `delta n s t i = delta n s t j` (`i < j < n`), then
`2 * n + log_s t - 2 ≥ 3 / 2 * (i + j) ≥ 2 * n + log_s t - 4`. -/
theorem res_com_1 {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (heq : delta n s t i = delta n s t j) :
    2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) - 2 ≥ 3 / 2 * ((i : ℝ) + j) ∧
      3 / 2 * ((i : ℝ) + j) ≥ 2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) - 4 := by
  obtain ⟨hlo, hhi⟩ := res_com_1_int hs h hij hj heq
  have hlo' : ((3 * (i + j) + 4 : ℕ) : ℝ) ≤ ((4 * n + logHalfIndex s t : ℕ) : ℝ) := by
    exact_mod_cast hlo
  have hhi' : ((4 * n + logHalfIndex s t : ℕ) : ℝ) ≤ ((3 * (i + j) + 8 : ℕ) : ℝ) := by
    exact_mod_cast hhi
  rw [logb_eq_logHalfIndex_div_two hs h]; push_cast at hlo' hhi'
  exact ⟨by linarith, by linarith⟩

/-- Polar-space version of Corollary `res com 1`. -/
theorem natCard_rankSubspace_res_com_1 {P L : Type*} [Membership P L] {n s t i j : ℕ}
    [IsFinitePolarSpace P L n s t] (h : HasClassicalOrderRatio s t) (hij : i < j)
    (hj : j < n) (heq : Nat.card (RankSubspace P L i) = Nat.card (RankSubspace P L j)) :
    2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) - 2 ≥ 3 / 2 * ((i : ℝ) + j) ∧
      3 / 2 * ((i : ℝ) + j) ≥ 2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) - 4 := by
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega),
    delta_eq_natCard_rankSubspace (P := P) (L := L) hj] at heq
  exact res_com_1 (IsFinitePolarSpace.two_le_s (P := P) (L := L)) h hij hj heq

/-- Cleared integer form of Proposition `lemma com 3`: if `delta n s t i ≤ delta n s t j`
with `i < j < n`, then `4 * i + 2 * j ≤ 4 * n - 8 + logHalfIndex s t`. -/
theorem lemma_com_3_int {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (hle : delta n s t i ≤ delta n s t j) :
    4 * i + 2 * j ≤ 4 * n - 8 + logHalfIndex s t := by
  have hprod_ge := (delta_le_iff_prod_ge hs hij.le hj).mp hle
  by_contra hlt
  have hbad : 4 * n + logHalfIndex s t ≤ 4 * i + 2 * j + 7 := by omega
  rw [prod_Icc_range_fwd (fun u ↦ (s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1)) hij.le,
    prod_Icc_range_bwd (fun u ↦ s ^ (u + 1) - 1) hij.le] at hprod_ge
  have hstrict :
      ∏ r ∈ Finset.range (j - i),
          ((s ^ (n - (i + 1 + r) - 1) * t + 1) * (s ^ (n - (i + 1 + r)) - 1)) <
        ∏ r ∈ Finset.range (j - i), (s ^ (j - r + 1) - 1) := by
    refine prod_lt_prod_nat ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun r hr ↦ by rw [Finset.mem_range] at hr
                     exact mul_pos (Nat.succ_pos _)
                       (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))))
      fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have heq : (s ^ (n - (i + 1 + r) - 1) * t + 1) * (s ^ (n - (i + 1 + r)) - 1) =
        (s ^ (n - (i + 1 + r) - 1) * t + 1) * (s ^ ((n - (i + 1 + r) - 1) + 1) - 1) := by
      rw [show n - (i + 1 + r) - 1 + 1 = n - (i + 1 + r) by omega]
    rw [heq, factor_lt_sub_one_iff hs h]
    have := logHalfIndex_le_four s t; split_ifs <;> omega
  omega

/-- Proposition `lemma com 3`: if `delta n s t i ≤ delta n s t j` (`i < j < n`), then
`2 * i + j ≤ 2 * n - 4 + log_s t`. -/
theorem lemma_com_3 {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (hle : delta n s t i ≤ delta n s t j) :
    2 * (i : ℝ) + j ≤ 2 * (n : ℝ) - 4 + Real.logb (s : ℝ) (t : ℝ) := by
  have hint := lemma_com_3_int hs h hij hj hle
  have hreal : ((4 * i + 2 * j : ℕ) : ℝ) ≤ ((4 * n - 8 + logHalfIndex s t : ℕ) : ℝ) := by
    exact_mod_cast hint
  rw [Nat.cast_add (4 * n - 8), Nat.cast_sub (by omega : 8 ≤ 4 * n)] at hreal
  rw [logb_eq_logHalfIndex_div_two hs h]; push_cast at hreal; linarith

/-- Polar-space version of Proposition `lemma com 3`. -/
theorem natCard_rankSubspace_lemma_com_3 {P L : Type*} [Membership P L] {n s t i j : ℕ}
    [IsFinitePolarSpace P L n s t] (h : HasClassicalOrderRatio s t) (hij : i < j)
    (hj : j < n) (hle : Nat.card (RankSubspace P L i) ≤ Nat.card (RankSubspace P L j)) :
    2 * (i : ℝ) + j ≤ 2 * (n : ℝ) - 4 + Real.logb (s : ℝ) (t : ℝ) := by
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega),
    delta_eq_natCard_rankSubspace (P := P) (L := L) hj] at hle
  exact lemma_com_3 (IsFinitePolarSpace.two_le_s (P := P) (L := L)) h hij hj hle

/-- Cleared integer form of repaired Proposition `lemma com 4`: if `delta n s t j ≤ delta n s t i`
with `i < j < n`, then `4 * n - 6 + logHalfIndex s t ≤ 2 * i + 4 * j`. -/
theorem lemma_com_4_repaired_int {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (hle : delta n s t j ≤ delta n s t i) :
    4 * n - 6 + logHalfIndex s t ≤ 2 * i + 4 * j := by
  have hprod_le := (delta_ge_iff_prod_le hs hij.le hj).mp hle
  by_contra hlt
  have hbad : 2 * i + 4 * j + 7 ≤ 4 * n + logHalfIndex s t := by omega
  rw [prod_Icc_range_bwd (fun u ↦ (s ^ (n - u - 1) * t + 1) * (s ^ (n - u) - 1)) hij.le,
    prod_Icc_range_fwd (fun u ↦ s ^ (u + 1) - 1) hij.le] at hprod_le
  have hstrict : ∏ r ∈ Finset.range (j - i), (s ^ (i + 1 + r + 1) - 1) <
      ∏ r ∈ Finset.range (j - i), ((s ^ (n - (j - r) - 1) * t + 1) * (s ^ (n - (j - r)) - 1)) := by
    refine prod_lt_prod_nat ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun r _ ↦ Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))) fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have heq : (s ^ (n - (j - r) - 1) * t + 1) * (s ^ (n - (j - r)) - 1) =
        (s ^ (n - (j - r) - 1) * t + 1) * (s ^ ((n - (j - r) - 1) + 1) - 1) := by
      rw [show n - (j - r) - 1 + 1 = n - (j - r) by omega]
    rw [heq, sub_one_lt_factor_iff hs h]
    have := logHalfIndex_le_four s t; split_ifs <;> omega
  omega

/-- Repaired Proposition `lemma com 4`: if `delta n s t j ≤ delta n s t i` (`i < j < n`),
then `2 * n - 3 + log_s t ≤ i + 2 * j`. -/
theorem lemma_com_4_repaired {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (hle : delta n s t j ≤ delta n s t i) :
    2 * (n : ℝ) - 3 + Real.logb (s : ℝ) (t : ℝ) ≤ (i : ℝ) + 2 * j := by
  have hint := lemma_com_4_repaired_int hs h hij hj hle
  have hreal : ((4 * n - 6 + logHalfIndex s t : ℕ) : ℝ) ≤ ((2 * i + 4 * j : ℕ) : ℝ) := by
    exact_mod_cast hint
  rw [Nat.cast_add (4 * n - 6), Nat.cast_sub (by omega : 6 ≤ 4 * n)] at hreal
  rw [logb_eq_logHalfIndex_div_two hs h]; push_cast at hreal; linarith

/-- Polar-space version of repaired Proposition `lemma com 4`. -/
theorem natCard_rankSubspace_lemma_com_4_repaired {P L : Type*} [Membership P L] {n s t i j : ℕ}
    [IsFinitePolarSpace P L n s t] (h : HasClassicalOrderRatio s t) (hij : i < j)
    (hj : j < n) (hle : Nat.card (RankSubspace P L j) ≤ Nat.card (RankSubspace P L i)) :
    2 * (n : ℝ) - 3 + Real.logb (s : ℝ) (t : ℝ) ≤ (i : ℝ) + 2 * j := by
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) hj,
    delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega)] at hle
  exact lemma_com_4_repaired (IsFinitePolarSpace.two_le_s (P := P) (L := L)) h hij hj hle

/-- Cleared integer form of Corollary L229: if `delta n s t i = delta n s t j` (`i < j < n`),
then `4 * i + 2 * j + 8 ≤ 4 * n + logHalfIndex s t ≤ 2 * i + 4 * j + 6`. -/
theorem cor_delta_eq_bounds_int {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (heq : delta n s t i = delta n s t j) :
    4 * i + 2 * j + 8 ≤ 4 * n + logHalfIndex s t ∧
      4 * n + logHalfIndex s t ≤ 2 * i + 4 * j + 6 := by
  have h3 := lemma_com_3_int hs h hij hj heq.le
  have h4 := lemma_com_4_repaired_int hs h hij hj heq.ge
  omega

/-- Corollary L229: if `delta n s t i = delta n s t j` (`i < j < n`), then
`2 * i + j + 4 ≤ 2 * n + log_s t ≤ i + 2 * j + 3`. -/
theorem cor_delta_eq_bounds {n s t i j : ℕ} (hs : 2 ≤ s) (h : HasClassicalOrderRatio s t)
    (hij : i < j) (hj : j < n) (heq : delta n s t i = delta n s t j) :
    2 * (i : ℝ) + j + 4 ≤ 2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) ∧
      2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) ≤ (i : ℝ) + 2 * j + 3 :=
  ⟨by linarith [lemma_com_3 hs h hij hj heq.le],
   by linarith [lemma_com_4_repaired hs h hij hj heq.ge]⟩

/-- Polar-space version of Corollary L229. -/
theorem natCard_rankSubspace_cor_delta_eq_bounds {P L : Type*} [Membership P L] {n s t i j : ℕ}
    [IsFinitePolarSpace P L n s t] (h : HasClassicalOrderRatio s t) (hij : i < j)
    (hj : j < n) (heq : Nat.card (RankSubspace P L i) = Nat.card (RankSubspace P L j)) :
    2 * (i : ℝ) + j + 4 ≤ 2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) ∧
      2 * (n : ℝ) + Real.logb (s : ℝ) (t : ℝ) ≤ (i : ℝ) + 2 * j + 3 := by
  rw [delta_eq_natCard_rankSubspace (P := P) (L := L) (by omega),
    delta_eq_natCard_rankSubspace (P := P) (L := L) hj] at heq
  exact cor_delta_eq_bounds (IsFinitePolarSpace.two_le_s (P := P) (L := L)) h hij hj heq

end GeneralComparison

end Papers.arxiv_2105_12616
