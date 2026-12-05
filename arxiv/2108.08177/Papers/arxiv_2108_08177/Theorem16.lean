module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08177.BaseDim5
public import Papers.arxiv_2108_08177.Claim15

/-!
# Big-Type Quadratic Lower Bound and Unified Half-Cube Boundary Inequality

This module formalizes Guu's big-type quadratic edge-boundary lower bound and combines it with
the small-dimension (`n = 3, 4`) and middle-type bounds
(`Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic_small_dim` and
`Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic_mid`) to obtain the unified
quadratic and half-cube lower bounds on $\theta(n, k, t)$ for all $n \ge 3$ under standard Lean
axioms, from Qinghui Liu and Zhiyi Tang, *"A note on circular wirelength for hypercubes"*
(`arXiv:2108.08177v1`).

## Main declarations

* `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic_big`: for $n \ge 5$,
  $0 < 2t \le k \le 2^{n-1}$, and $2^{-n} t > \frac{1}{24} + \frac{7}{64}$,
  $2^n f(2^{-n} k) \le \theta(n, k, t)$.
* `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic`: unified lower bound
  $2^n f(2^{-n} k) \le \theta(n, k, t)$ for all $n \ge 3$, $0 < 2t \le k \le 2^{n-1}$, and
  $2^{-n} t \ge \frac{1}{24}$.
* `Papers.arxiv_2108_08177.minHypercubeThetaOfType_half_ge_three_fourths`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_half_ge_three_mul_two_pow`: specialization
  at $k = 2^{n-1}$ giving $\frac{3}{4} \cdot 2^n \le \theta(n, 2^{n-1}, t)$ (and its
  natural-number form $3 \cdot 2^{n-2} \le \theta(n, 2^{n-1}, t)$).

## Source correspondence

Read against `cwl-2021.tex` (`arXiv:2108.08177v1`):
* Section 1, Theorem 1.3 (`\label{thm16}`, lines 216--223) and Section 4,
  Proof of Theorem 16 (lines 1017--1139):
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic_big`.
* Section 1 (`\eqref{kerineq}`, lines 178--182), Section 2.4 (`\eqref{n-3}`, lines 533--535), and
  Section 4 (Proof of Theorem 1.1, lines 1185--1186):
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_half_ge_three_fourths`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_half_ge_three_mul_two_pow`.

## Formalization Notes

None. The paper itself (lines 227--233 and 1059--1062) already corrects the disjointness gap in
Guu's thesis by passing to the coordinate-slice preimages $S_0 = g_{n, i, 0}^{-1}(S)$ and
$S_1 = g_{n, i, 1}^{-1}(S)$, formalized via
`Papers.arxiv_2108_08177.coordSlicePreimage`.
-/

public section

namespace Papers.arxiv_2108_08177

open Finset

private lemma card_sdiff_le_card_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A \ B).card ≤ (symmDiff A B).card :=
  Finset.card_le_card fun _ hx ↦ mem_symmDiff.mpr (Or.inl (mem_sdiff.mp hx))

private lemma card_sub_le_card_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card - B.card ≤ (symmDiff A B).card := by
  have hA := Finset.card_sdiff_add_card_inter A B
  have hinter : (A ∩ B).card ≤ B.card := Finset.card_le_card inter_subset_right
  exact le_trans (by omega : A.card - B.card ≤ (A \ B).card) (card_sdiff_le_card_symmDiff A B)

private lemma card_add_sdiff_comm {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card + (B \ A).card = B.card + (A \ B).card := by
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  omega

private lemma hypercubeType_le_two_mul_add_sdiff_left_of_succ {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin (m + 1) → Bool)) (i : Fin (m + 1)) :
    hypercubeType S ≤
      2 * hypercubeType (coordSlicePreimage i false S) +
        (coordSlicePreimage i true S \ coordSlicePreimage i false S).card := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact hypercubeType_le_two_mul_add_sdiff_left S i

private lemma hypercubeType_le_two_mul_add_sdiff_right_of_succ {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin (m + 1) → Bool)) (i : Fin (m + 1)) :
    hypercubeType S ≤
      2 * hypercubeType (coordSlicePreimage i true S) +
        (coordSlicePreimage i false S \ coordSlicePreimage i true S).card := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact hypercubeType_le_two_mul_add_sdiff_right S i

private lemma one_div_twentyFour_lt_type_of_sdiff {m t tc sd : ℕ}
    (hsd_le : (sd : ℝ) ≤ (7 : ℝ) / 64 * (2 : ℝ) ^ (m + 1))
    (ht_big : (1 : ℝ) / 24 + 7 / 64 < (2 : ℝ) ^ (-(m + 1 : ℤ)) * (t : ℝ))
    (ht_le : t ≤ 2 * tc + sd) :
    (1 : ℝ) / 24 < (2 : ℝ) ^ (-(m : ℤ)) * (tc : ℝ) := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have ht_r : ((1 : ℝ) / 24 + 7 / 64) * (2 : ℝ) ^ (m + 1) < (t : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right ht_big h2m1
    have hid : (2 : ℝ) ^ (-(m + 1 : ℤ)) * (t : ℝ) * (2 : ℝ) ^ (m + 1) = (t : ℝ) := by
      rw [mul_right_comm, show (-(m + 1 : ℤ) : ℤ) = -((m + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, inv_mul_cancel₀ h2m1.ne', one_mul]
    linarith
  have htc_r : (t : ℝ) ≤ 2 * (tc : ℝ) + (sd : ℝ) := by exact_mod_cast ht_le
  have hpow1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
  have hlower : (1 : ℝ) / 24 * (2 : ℝ) ^ m < (tc : ℝ) := by
    rw [hpow1] at ht_r hsd_le
    linarith
  have hmul := mul_lt_mul_of_pos_left hlower (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)))
  have hid : (2 : ℝ) ^ (-(m : ℤ)) * ((1 : ℝ) / 24 * (2 : ℝ) ^ m) = 1 / 24 := by
    rw [mul_left_comm, zpow_neg, zpow_natCast, inv_mul_cancel₀ h2m.ne', mul_one]
  linarith

private lemma hypercubeTheta_ge_guuQuadratic_of_le_half {m : ℕ} (hm : 5 ≤ m)
    (hIH : ∀ {k' t' : ℕ}, 0 < t' → 2 * t' ≤ k' → k' ≤ 2 ^ (m - 1) →
      (1 : ℝ) / 24 + 7 / 64 < (2 : ℝ) ^ (-(m : ℤ)) * (t' : ℝ) →
      (2 : ℝ) ^ m * guuQuadratic ((2 : ℝ) ^ (-(m : ℤ)) * (k' : ℝ)) ≤
        (minHypercubeThetaOfType m k' t' : ℝ))
    (C : Finset (Fin m → Bool)) (hC_le : C.card ≤ 2 ^ (m - 1))
    (hC_type : (1 : ℝ) / 24 ≤ (2 : ℝ) ^ (-(m : ℤ)) * (hypercubeType C : ℝ)) :
    (2 : ℝ) ^ m * guuQuadratic ((2 : ℝ) ^ (-(m : ℤ)) * (C.card : ℝ)) ≤
      (hypercubeTheta m C : ℝ) := by
  have htc_pos_r : (0 : ℝ) < (hypercubeType C : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    nlinarith
  have htc_pos : 0 < hypercubeType C := by exact_mod_cast htc_pos_r
  have h2t : 2 * hypercubeType C ≤ C.card := two_mul_hypercubeType_le_card (by omega) C
  have hmin_le : (minHypercubeThetaOfType m C.card (hypercubeType C) : ℝ) ≤
      (hypercubeTheta m C : ℝ) := by
    exact_mod_cast minHypercubeThetaOfType_le (S := C) rfl rfl
  refine le_trans ?_ hmin_le
  rcases le_or_gt ((2 : ℝ) ^ (-(m : ℤ)) * (hypercubeType C : ℝ)) (1 / 24 + 7 / 64) with
      hmid | hbig
  · exact minHypercubeThetaOfType_ge_guuQuadratic_mid (by omega) htc_pos h2t hC_le hC_type hmid
  · exact hIH htc_pos h2t hC_le hbig

private lemma hypercubeTheta_step_of_le {m k t : ℕ} (hm : 5 ≤ m)
    (hIH : ∀ {k' t' : ℕ}, 0 < t' → 2 * t' ≤ k' → k' ≤ 2 ^ (m - 1) →
      (1 : ℝ) / 24 + 7 / 64 < (2 : ℝ) ^ (-(m : ℤ)) * (t' : ℝ) →
      (2 : ℝ) ^ m * guuQuadratic ((2 : ℝ) ^ (-(m : ℤ)) * (k' : ℝ)) ≤
        (minHypercubeThetaOfType m k' t' : ℝ))
    (A B : Finset (Fin m → Bool)) (hsum : A.card + B.card = k) (hk : k ≤ 2 ^ m)
    (hBA : B.card ≤ A.card)
    (hsd_le : ((symmDiff A B).card : ℝ) ≤ (7 : ℝ) / 64 * (2 : ℝ) ^ (m + 1))
    (ht_big : (1 : ℝ) / 24 + 7 / 64 < (2 : ℝ) ^ (-(m + 1 : ℤ)) * (t : ℝ))
    (htA : t ≤ 2 * hypercubeType A + (B \ A).card)
    (htB : t ≤ 2 * hypercubeType B + (A \ B).card) :
    (2 : ℝ) ^ (m + 1) * guuQuadratic ((2 : ℝ) ^ (-(m + 1 : ℤ)) * (k : ℝ)) ≤
      (hypercubeTheta m A + hypercubeTheta m B + (symmDiff A B).card : ℝ) := by
  set x : ℝ := (2 : ℝ) ^ (-(m + 1 : ℤ)) * (k : ℝ)
  set x₀ : ℝ := (2 : ℝ) ^ (-(m : ℤ)) * (A.card : ℝ)
  set x₁ : ℝ := (2 : ℝ) ^ (-(m : ℤ)) * (B.card : ℝ)
  set h : ℝ := (x₀ - x₁) / 2
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have hzpow_succ : (2 : ℝ) ^ (-(m + 1 : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [show (-(m + 1 : ℤ) : ℤ) = -(m : ℤ) + (-1 : ℤ) by omega, zpow_add₀ (by norm_num)]
    norm_num; ring
  have hx_mid : x = (x₀ + x₁) / 2 := by
    dsimp only [x, x₀, x₁]
    have hsum_r : (k : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hsum.symm
    rw [hsum_r, hzpow_succ]; ring
  have hx_sub : x - h = x₁ := by dsimp only [h]; linarith
  have hx_add : x + h = x₀ := by dsimp only [h]; linarith
  have hh0 : 0 ≤ h := by
    have hle : x₁ ≤ x₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast hBA) (by positivity)
    dsimp only [h]; linarith
  have hh_scaled : (2 : ℝ) ^ (m + 1) * h = (A.card : ℝ) - (B.card : ℝ) := by
    dsimp only [h, x₀, x₁]
    rw [show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by rw [pow_succ']]
    have hid : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ h2m.ne']
    calc 2 * (2 : ℝ) ^ m * (((2 : ℝ) ^ (-(m : ℤ)) * (A.card : ℝ) -
          (2 : ℝ) ^ (-(m : ℤ)) * (B.card : ℝ)) / 2)
        = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) * ((A.card : ℝ) - (B.card : ℝ)) := by ring
      _ = (A.card : ℝ) - (B.card : ℝ) := by rw [hid, one_mul]
  have hcard_diff : (A.card : ℝ) - (B.card : ℝ) ≤ ((symmDiff A B).card : ℝ) := by
    have hnat := card_sub_le_card_symmDiff A B
    have hle : A.card ≤ B.card + (symmDiff A B).card := by omega
    have hle_r : (A.card : ℝ) ≤ (B.card : ℝ) + ((symmDiff A B).card : ℝ) := by exact_mod_cast hle
    linarith
  have hh_le : h ≤ 7 / 64 := by
    have hmul : (2 : ℝ) ^ (m + 1) * h ≤ (2 : ℝ) ^ (m + 1) * (7 / 64) := by linarith
    exact (mul_le_mul_iff_right₀ h2m1).mp hmul
  have hf := guuQuadratic_sub_add_add_ge x hh0 hh_le
  rw [hx_sub, hx_add] at hf
  have hpow_nat : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hAB_sd : (A \ B).card ≤ (symmDiff A B).card := card_sdiff_le_card_symmDiff A B
  have hB_le : B.card ≤ 2 ^ (m - 1) := by omega
  have hB_type := one_div_twentyFour_lt_type_of_sdiff
    (le_trans (by exact_mod_cast hAB_sd) hsd_le) ht_big htB
  have hB_bound : (2 : ℝ) ^ m * guuQuadratic x₁ ≤ (hypercubeTheta m B : ℝ) :=
    hypercubeTheta_ge_guuQuadratic_of_le_half hm hIH B hB_le hB_type.le
  have hB_tc_pos : 0 < hypercubeType B := by
    have htc_r : (0 : ℝ) < (hypercubeType B : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
      nlinarith
    exact_mod_cast htc_r
  have hB_pos : 0 < B.card := by
    have h2t := two_mul_hypercubeType_le_card (by omega) B
    omega
  have hA_bound : (2 : ℝ) ^ m * guuQuadratic x₀ ≤ (hypercubeTheta m A : ℝ) := by
    by_cases hA_le : A.card ≤ 2 ^ (m - 1)
    · have hBA_sd : (B \ A).card ≤ (symmDiff A B).card := by
        rw [symmDiff_comm]; exact card_sdiff_le_card_symmDiff B A
      have hA_type := one_div_twentyFour_lt_type_of_sdiff
        (le_trans (by exact_mod_cast hBA_sd) hsd_le) ht_big htA
      exact hypercubeTheta_ge_guuQuadratic_of_le_half hm hIH A hA_le hA_type.le
    · have hcard_Ac : (Aᶜ).card + A.card = 2 ^ m := by
        have h := card_compl_add_card A
        have huniv : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
        omega
      have hAc_le : (Aᶜ).card ≤ 2 ^ (m - 1) := by omega
      have hcompl_t := hypercubeType_compl_add_card (by omega : 1 ≤ m) A
      have hbal := card_add_sdiff_comm A B
      have htAc : t ≤ 2 * hypercubeType Aᶜ + (A \ B).card := by omega
      have hAc_type := one_div_twentyFour_lt_type_of_sdiff
        (le_trans (by exact_mod_cast hAB_sd) hsd_le) ht_big htAc
      have hAc_bound := hypercubeTheta_ge_guuQuadratic_of_le_half hm hIH Aᶜ hAc_le hAc_type.le
      have hAc_cast : ((Aᶜ).card : ℝ) = (2 : ℝ) ^ m - (A.card : ℝ) := by
        have hsub : (Aᶜ).card = 2 ^ m - A.card := by omega
        rw [hsub, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
      have hx_compl : (2 : ℝ) ^ (-(m : ℤ)) * ((Aᶜ).card : ℝ) = 1 - x₀ := by
        dsimp only [x₀]
        rw [hAc_cast, mul_sub, zpow_neg, zpow_natCast, inv_mul_cancel₀ h2m.ne']
      rw [hx_compl, guuQuadratic_one_sub, hypercubeTheta_compl] at hAc_bound
      exact hAc_bound
  have hmul_hf := mul_le_mul_of_nonneg_left hf h2m.le
  rw [show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by rw [pow_succ']] at hh_scaled ⊢
  nlinarith

/-- Guu's big-type quadratic lower bound (Theorem 1.3 / Theorem 16): for integers `n, k, t` with
`5 ≤ n`, `0 < t`, `2 * t ≤ k ≤ 2 ^ (n - 1)`, and `1 / 24 + 7 / 64 < 2 ^ (-n) * t`, we have
`2 ^ n * guuQuadratic (2 ^ (-n) * k) ≤ minHypercubeThetaOfType n k t`. -/
theorem minHypercubeThetaOfType_ge_guuQuadratic_big {n k t : ℕ} (hn : 5 ≤ n) (ht0 : 0 < t)
    (htk : 2 * t ≤ k) (hk : k ≤ 2 ^ (n - 1))
    (ht_big : (1 : ℝ) / 24 + 7 / 64 < (2 : ℝ) ^ (-(n : ℤ)) * (t : ℝ)) :
    (2 : ℝ) ^ n * guuQuadratic ((2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ)) ≤
      (minHypercubeThetaOfType n k t : ℝ) := by
  induction n, hn using Nat.le_induction generalizing k t with
  | base =>
    exact minHypercubeThetaOfType_five_ge_guuQuadratic ht0 htk (by omega) ht_big
  | succ m hm ih =>
    rw [Nat.add_sub_cancel] at hk
    obtain ⟨S, hScard, hStype, hStheta⟩ :=
      exists_minHypercubeThetaOfType_eq (n := m + 1) (by omega) htk (by simpa using hk)
    rw [← hStheta]
    by_cases hall : ∀ i : Fin (m + 1),
        (7 : ℝ) / 64 * (2 : ℝ) ^ (m + 1) <
          ((symmDiff (coordSlicePreimage i false S) (coordSlicePreimage i true S)).card : ℝ)
    · have hquad := guuQuadratic_le_three_fourths ((2 : ℝ) ^ (-(m + 1 : ℤ)) * (k : ℝ))
      have h2m1 : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
      refine le_trans (mul_le_mul_of_nonneg_left hquad h2m1) ?_
      rw [hypercubeTheta_eq_sum_card_symmDiff]
      rcases eq_or_lt_of_le hm with rfl | hm6
      · have hcard8 : ∀ i : Fin 6,
            8 ≤ (symmDiff (coordSlicePreimage i false S)
              (coordSlicePreimage i true S)).card := fun i ↦ by
            have hi := hall i
            norm_num at hi
            have hi_nat : 7 < (symmDiff (coordSlicePreimage i false S)
                (coordSlicePreimage i true S)).card := by exact_mod_cast hi
            omega
        have hsum48 : 48 ≤ ∑ i : Fin 6,
            (symmDiff (coordSlicePreimage i false S) (coordSlicePreimage i true S)).card :=
          le_trans (by decide : 48 ≤ ∑ _i : Fin 6, 8) (Finset.sum_le_sum fun i _ ↦ hcard8 i)
        have hsum48_r : (48 : ℝ) ≤ ((∑ i : Fin 6,
            (symmDiff (coordSlicePreimage i false S)
              (coordSlicePreimage i true S)).card : ℕ) : ℝ) := by exact_mod_cast hsum48
        push_cast at hsum48_r
        norm_num
        exact hsum48_r
      · have hsum_le : ∑ _i : Fin (m + 1), ((7 : ℝ) / 64 * (2 : ℝ) ^ (m + 1)) ≤
            ∑ i : Fin (m + 1), ((symmDiff (coordSlicePreimage i false S)
              (coordSlicePreimage i true S)).card : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hall i).le
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
        have hm_r : (7 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ m + 1)
        have hpos_scale : (0 : ℝ) ≤ (7 : ℝ) / 64 * (2 : ℝ) ^ (m + 1) := by positivity
        have h49 : (3 : ℝ) / 4 * (2 : ℝ) ^ (m + 1) ≤
            ((m + 1 : ℕ) : ℝ) * ((7 : ℝ) / 64 * (2 : ℝ) ^ (m + 1)) := by
          nlinarith
        push_cast
        linarith
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      set S₀ := coordSlicePreimage i false S
      set S₁ := coordSlicePreimage i true S
      have hsum : S₀.card + S₁.card = k :=
        (card_coordSlicePreimage_false_add_true i S).trans hScard
      have ht0' : t ≤ 2 * hypercubeType S₀ + (S₁ \ S₀).card :=
        hStype ▸ hypercubeType_le_two_mul_add_sdiff_left_of_succ (by omega) S i
      have ht1' : t ≤ 2 * hypercubeType S₁ + (S₀ \ S₁).card :=
        hStype ▸ hypercubeType_le_two_mul_add_sdiff_right_of_succ (by omega) S i
      rw [hypercubeTheta_eq_add_card_symmDiff S i]
      rcases le_total S₁.card S₀.card with h10 | h01
      · have hstep := hypercubeTheta_step_of_le hm
          ih S₀ S₁ hsum hk h10 hi ht_big ht0' ht1'
        push_cast at hstep ⊢; exact hstep
      · have hi' : ((symmDiff S₁ S₀).card : ℝ) ≤ (7 : ℝ) / 64 * (2 : ℝ) ^ (m + 1) := by
          rwa [symmDiff_comm]
        have hstep := hypercubeTheta_step_of_le hm ih
          S₁ S₀ (add_comm S₀.card S₁.card ▸ hsum) hk h01 hi' ht_big ht1' ht0'
        rw [symmDiff_comm S₁ S₀] at hstep
        push_cast at hstep ⊢
        change (2 : ℝ) ^ (m + 1) * guuQuadratic ((2 : ℝ) ^ (-(m + 1 : ℤ)) * (k : ℝ)) ≤
          (hypercubeTheta m S₀ : ℝ) + (hypercubeTheta m S₁ : ℝ) + ((symmDiff S₀ S₁).card : ℝ)
        linarith

/-- Unified quadratic lower bound on `minHypercubeThetaOfType n k t` for all `3 ≤ n`, `0 < t`,
`2 * t ≤ k ≤ 2 ^ (n - 1)`, and `1 / 24 ≤ 2 ^ (-n) * t`:
`2 ^ n * guuQuadratic (2 ^ (-n) * k) ≤ minHypercubeThetaOfType n k t`. -/
theorem minHypercubeThetaOfType_ge_guuQuadratic {n k t : ℕ} (hn : 3 ≤ n) (ht0 : 0 < t)
    (htk : 2 * t ≤ k) (hk : k ≤ 2 ^ (n - 1))
    (ht_lo : (1 : ℝ) / 24 ≤ (2 : ℝ) ^ (-(n : ℤ)) * (t : ℝ)) :
    (2 : ℝ) ^ n * guuQuadratic ((2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ)) ≤
      (minHypercubeThetaOfType n k t : ℝ) := by
  rcases le_or_gt ((2 : ℝ) ^ (-(n : ℤ)) * (t : ℝ)) (1 / 24 + 7 / 64) with hmid | hbig
  · exact minHypercubeThetaOfType_ge_guuQuadratic_mid hn ht0 htk hk ht_lo hmid
  · rcases (by omega : (n = 3 ∨ n = 4) ∨ 5 ≤ n) with h34 | h5
    · exact minHypercubeThetaOfType_ge_guuQuadratic_small_dim h34 ht0 htk hk hbig
    · exact minHypercubeThetaOfType_ge_guuQuadratic_big h5 ht0 htk hk hbig

/-- Half-cube specialization of `minHypercubeThetaOfType_ge_guuQuadratic` at `k = 2 ^ (n - 1)`:
for `3 ≤ n`, `0 < t`, `2 * t ≤ 2 ^ (n - 1)`, and `1 / 24 ≤ 2 ^ (-n) * t`, we have
`(3 / 4) * 2 ^ n ≤ minHypercubeThetaOfType n (2 ^ (n - 1)) t`. -/
theorem minHypercubeThetaOfType_half_ge_three_fourths {n t : ℕ} (hn : 3 ≤ n) (ht0 : 0 < t)
    (htk : 2 * t ≤ 2 ^ (n - 1))
    (ht_lo : (1 : ℝ) / 24 ≤ (2 : ℝ) ^ (-(n : ℤ)) * (t : ℝ)) :
    (3 : ℝ) / 4 * (2 : ℝ) ^ n ≤ (minHypercubeThetaOfType n (2 ^ (n - 1)) t : ℝ) := by
  have hbound := minHypercubeThetaOfType_ge_guuQuadratic hn ht0 htk le_rfl ht_lo
  have hhalf : (2 : ℝ) ^ (-(n : ℤ)) * ((2 ^ (n - 1) : ℕ) : ℝ) = 1 / 2 := by
    have h2n1 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast,
      show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']]
    field_simp [h2n1]
  have hquad : guuQuadratic ((2 : ℝ) ^ (-(n : ℤ)) * ((2 ^ (n - 1) : ℕ) : ℝ)) = 3 / 4 := by
    rw [hhalf, guuQuadratic_def]; norm_num
  rw [hquad] at hbound
  linarith

/-- Natural-number half-cube specialization of `minHypercubeThetaOfType_ge_guuQuadratic`:
for `3 ≤ n`, `2 * t ≤ 2 ^ (n - 1)`, and `2 ^ n ≤ 24 * t`, we have
`3 * 2 ^ (n - 2) ≤ minHypercubeThetaOfType n (2 ^ (n - 1)) t`. -/
theorem minHypercubeThetaOfType_half_ge_three_mul_two_pow {n t : ℕ} (hn : 3 ≤ n)
    (htk : 2 * t ≤ 2 ^ (n - 1)) (ht_lo : 2 ^ n ≤ 24 * t) :
    3 * 2 ^ (n - 2) ≤ minHypercubeThetaOfType n (2 ^ (n - 1)) t := by
  have ht0 : 0 < t := by
    have hpos : 0 < 2 ^ n := by positivity
    omega
  have ht_lo_r : (1 : ℝ) / 24 ≤ (2 : ℝ) ^ (-(n : ℤ)) * (t : ℝ) := by
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle : (2 : ℝ) ^ n ≤ 24 * (t : ℝ) := by exact_mod_cast ht_lo
    rw [zpow_neg, zpow_natCast]
    calc (1 : ℝ) / 24 = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n / 24) := by field_simp [h2n.ne']
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * (t : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hbound := minHypercubeThetaOfType_half_ge_three_fourths hn ht0 htk ht_lo_r
  have hpow : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    ring
  rw [hpow] at hbound
  exact_mod_cast (by push_cast; linarith :
    ((3 * 2 ^ (n - 2) : ℕ) : ℝ) ≤ (minHypercubeThetaOfType n (2 ^ (n - 1)) t : ℝ))

end Papers.arxiv_2108_08177
