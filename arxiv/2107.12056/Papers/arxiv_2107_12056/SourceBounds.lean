module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12056.BootstrapBounds
public import Papers.arxiv_2107_12056.SonicRecursion

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Source Bounds and Inductive Coefficient Growth for LPH Sonic Series

This module proves the Appendix B source-term estimates (`\label{lem:FGbound}`) and the
Section 2.5 inductive Taylor coefficient growth bound (`\label{L:INDUCTION}`) for the
self-similar polytropic Euler-Poisson sonic series (`arXiv:2107.12056v1`,
Section 2.5 and Appendix B), using the repaired sign $+(\omega^2)_{N - 2}$ in `sonicRecFI`
and `sonicRecGI`, the corrected Faà di Bruno threshold from `BootstrapBounds`, and the
$(l \ne N \land j \ne N)$-filtered triple sum in `sonicRecGTildeII` from `SonicRecursion`.

## Main declarations

- `exists_sonicRecFG_bound`, `exists_sonicRecFG_bound_uniform`: general and uniform-in-$y_*$
  source-term bounds for $\mathcal{F}_N$ and $\mathcal{G}_N$ (`\label{lem:FGbound}`).
- `exists_lphCoeff_initial_bound`: uniform bound on zeroth- and first-order LPH sonic data.
- `exists_lphCoeff_induction_bound`, `witness_lphCoeff_induction_bound`: strong inductive bound
  $|\rho_N|, |\omega_N| \le C^{N - \alpha} / N^3$ for $N \ge 2$ (`\label{L:INDUCTION}`).
-/

@[expose] public section

noncomputable section

open Real Set

namespace Papers.arxiv_2107_12056

/-! ### 1. Power, Index-Shift, and Convolution Helpers -/

section Helpers

private def fgBracket (C α : ℝ) (N : ℕ) : ℝ :=
  (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 2) *
    (1 / C ^ (α - 1) + 1 / C ^ (2 - α) + 1 / (C * (N : ℝ)))

private lemma fgBracket_nonneg {C α : ℝ} {N : ℕ} (hC : 0 ≤ C) : 0 ≤ fgBracket C α N := by
  dsimp [fgBracket]; positivity

private lemma rpow_add_one_sub_two_alpha_div_sq_le {C α : ℝ} {N : ℕ}
    (hC1 : 1 < C) (hN : 1 ≤ N) :
    C ^ ((N : ℝ) + 1 - 2 * α) / (N : ℝ) ^ 2 ≤ fgBracket C α N := by
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  have heq : (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 2) * (1 / C ^ (α - 1)) =
      C ^ ((N : ℝ) + 1 - 2 * α) / (N : ℝ) ^ 2 := by
    rw [mul_one_div, div_div, mul_comm ((N : ℝ) ^ 2), ← div_div, ← Real.rpow_sub hC_pos]
    congr 2; ring
  rw [← heq, fgBracket]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
    (by positivity)

private lemma rpow_sub_two_div_sq_le {C α : ℝ} {N : ℕ} (hC1 : 1 < C) :
    C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2 ≤ fgBracket C α N := by
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  have heq : (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 2) * (1 / C ^ (2 - α)) =
      C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2 := by
    rw [mul_one_div, div_div, mul_comm ((N : ℝ) ^ 2), ← div_div, ← Real.rpow_sub hC_pos]
    congr 2; ring
  rw [← heq, fgBracket]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
    (by positivity)

private lemma rpow_sub_one_sub_alpha_div_cube_le {C α : ℝ} {N : ℕ}
    (hC1 : 1 < C) (hN : 1 ≤ N) :
    C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3 ≤ fgBracket C α N := by
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have heq : (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 2) * (1 / (C * (N : ℝ))) =
      C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3 := by
    rw [mul_one_div, div_div, show (N : ℝ) ^ 2 * (C * (N : ℝ)) = C * (N : ℝ) ^ 3 by ring,
      ← div_div, ← Real.rpow_sub_one hC_pos.ne']
    congr 2; ring
  rw [← heq, fgBracket]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

private lemma rpow_sub_one_sub_alpha_div_sq_le {C α : ℝ} {N : ℕ}
    (hα2 : α < 2) (hC1 : 1 < C) (hN : 1 ≤ N) :
    C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 2 ≤ fgBracket C α N :=
  (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hC1.le (by linarith))
    (by positivity)).trans (rpow_add_one_sub_two_alpha_div_sq_le hC1 hN)

private lemma rpow_sub_three_div_sq_le {C α : ℝ} {N : ℕ} (hC1 : 1 < C) :
    C ^ ((N : ℝ) - 3) / (N : ℝ) ^ 2 ≤ fgBracket C α N :=
  (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hC1.le (by linarith))
    (by positivity)).trans (rpow_sub_two_div_sq_le hC1)

private lemma inv_pred_cube_le {N : ℕ} (hN : 3 ≤ N) :
    1 / ((N - 1 : ℕ) : ℝ) ^ 3 ≤ 8 / (N : ℝ) ^ 3 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) 3) (pow_pos hN_pos 3)]
  linarith [pow_le_pow_left₀ hN_pos.le
    (show (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : N ≤ 2 * (N - 1))) 3]

private lemma inv_pred_sq_le {N : ℕ} (hN : 3 ≤ N) :
    1 / ((N - 1 : ℕ) : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) 2) (pow_pos hN_pos 2)]
  linarith [pow_le_pow_left₀ hN_pos.le
    (show (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : N ≤ 2 * (N - 1))) 2]

private lemma inv_sub_two_cube_le {N : ℕ} (hN : 3 ≤ N) :
    1 / ((N - 2 : ℕ) : ℝ) ^ 3 ≤ 27 / (N : ℝ) ^ 3 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) 3) (pow_pos hN_pos 3)]
  linarith [pow_le_pow_left₀ hN_pos.le
    (show (N : ℝ) ≤ 3 * ((N - 2 : ℕ) : ℝ) by exact_mod_cast (by omega : N ≤ 3 * (N - 2))) 3]

private lemma nat_cube_le_eight_mul_four_pow {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 3 ≤ 8 * (4 : ℝ) ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ (4 : ℝ) (k - 2)]
    push_cast; nlinarith [sq_nonneg ((k : ℝ) - 2)]

private lemma abs_geom_bounds {y_star y_lo C α : ℝ}
    (hy_lo : 0 < y_lo) (hy : y_lo ≤ y_star) (hα2 : α < 2) (hC : max 2 (4 / y_lo) ≤ C) :
    let u : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / y_star ^ k
    let M_u : ℝ := max 1 (max (1 / y_lo) (8 / y_lo ^ 2))
    |u 0| ≤ M_u ∧ |u 1| ≤ M_u ∧
      (∀ k : ℕ, 2 ≤ k → |u k| ≤ (8 / y_lo ^ 2) * (C ^ ((k : ℝ) - 2) / (k : ℝ) ^ 3)) ∧
      (∀ k : ℕ, 2 ≤ k → |u k| ≤ M_u * (C ^ ((k : ℝ) - α) / (k : ℝ) ^ 3)) := by
  intro u M_u
  have hy_pos : 0 < y_star := lt_of_lt_of_le hy_lo hy
  have hC1 : 1 < C := lt_of_lt_of_le one_lt_two ((le_max_left 2 _).trans hC)
  have hC4 : 4 / y_lo ≤ C := (le_max_right 2 _).trans hC
  have habs_u : ∀ k : ℕ, |u k| ≤ 1 / y_lo ^ k := fun k ↦ by
    simp only [u, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (pow_pos hy_pos k)]
    exact one_div_le_one_div_of_le (pow_pos hy_lo k) (pow_le_pow_left₀ hy_lo.le hy k)
  have htail : ∀ k : ℕ, 2 ≤ k → |u k| ≤ (8 / y_lo ^ 2) * (C ^ ((k : ℝ) - 2) / (k : ℝ) ^ 3) := by
    intro k hk
    have h4_le : 1 / (4 : ℝ) ^ (k - 2) ≤ 8 / (k : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (pow_pos (Nat.cast_pos.mpr (by omega)) 3)]
      linarith [nat_cube_le_eight_mul_four_pow hk]
    have hCk2 : C ^ ((k : ℝ) - 2) = C ^ (k - 2) := by
      rw [← Real.rpow_natCast C (k - 2), Nat.cast_sub hk, Nat.cast_ofNat]
    have h4C : (4 / y_lo) ^ (k - 2) ≤ C ^ (k - 2) := pow_le_pow_left₀ (by positivity) hC4 (k - 2)
    calc
      |u k| ≤ 1 / y_lo ^ k := habs_u k
      _ = (1 / y_lo ^ 2) * ((4 / y_lo) ^ (k - 2) * (1 / (4 : ℝ) ^ (k - 2))) := by
          rw [show y_lo ^ k = y_lo ^ 2 * y_lo ^ (k - 2) by rw [← pow_add, Nat.add_sub_of_le hk],
            div_pow]; field_simp [hy_lo.ne']
      _ ≤ (1 / y_lo ^ 2) * (C ^ (k - 2) * (8 / (k : ℝ) ^ 3)) := by gcongr
      _ = (8 / y_lo ^ 2) * (C ^ ((k : ℝ) - 2) / (k : ℝ) ^ 3) := by rw [hCk2]; ring
  have hu0 : |u 0| = 1 := by simp [u]
  have hu1 : |u 1| ≤ M_u := (habs_u 1).trans (by
    rw [pow_one]; exact (le_max_left (1 / y_lo) _).trans (le_max_right 1 _))
  refine ⟨hu0.trans_le (le_max_left 1 _), hu1, htail, fun k hk ↦ (htail k hk).trans ?_⟩
  have hCexp := Real.rpow_le_rpow_of_exponent_le hC1.le (by linarith : (k : ℝ) - 2 ≤ (k : ℝ) - α)
  have hM_ge : 8 / y_lo ^ 2 ≤ M_u := (le_max_right (1 / y_lo) _).trans (le_max_right 1 _)
  gcongr

private lemma abs_anti_neN_le {a b : ℕ → ℝ} {M α C : ℝ} {N : ℕ}
    (hα1 : 1 < α) (hC1 : 1 < C) (hN : 3 ≤ N) (hM : 0 ≤ M)
    (ha1 : |a 1| ≤ M) (hb1 : |b 1| ≤ M)
    (ha : ∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)
    (hb : ∀ m, 2 ≤ m → m ≤ N - 1 → |b m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) :
    |∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), a jk.1 * b jk.2| ≤
      (16 * M + 32) * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  rw [show (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N) =
      (Finset.antidiagonal N).filter (fun jk ↦ 1 ≤ jk.1 ∧ 1 ≤ jk.2) by
        ext ⟨j, k⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal]; omega,
    sum_antidiagonal_pos_eq_sum_Icc (fun j k ↦ a j * b k) N,
    show Finset.Icc 1 (N - 1) = insert 1 (insert (N - 1) (Finset.Icc 2 (N - 2))) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Nat.sub_sub_self (by omega)]
  have h8 := inv_pred_cube_le hN
  have hsub : ((N - 1 : ℕ) : ℝ) - α = (N : ℝ) - 1 - α := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hend : ∀ {x y : ℝ}, |x| ≤ C ^ (((N - 1 : ℕ) : ℝ) - α) / ((N - 1 : ℕ) : ℝ) ^ 3 →
      |y| ≤ M → |x * y| ≤ 8 * M * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := fun hx hy ↦ by
    rw [abs_mul]
    calc _ ≤ M * C ^ ((N : ℝ) - 1 - α) * (1 / ((N - 1 : ℕ) : ℝ) ^ 3) := by
            rw [← hsub]; exact (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ ≤ M * C ^ ((N : ℝ) - 1 - α) * (8 / (N : ℝ) ^ 3) := by gcongr
      _ = 8 * M * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by ring
  have h1 := hend (ha (N - 1) (by omega) le_rfl) hb1
  have h2 : |a 1 * b (N - 1)| ≤ 8 * M * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
    rw [mul_comm]; exact hend (hb (N - 1) (by omega) le_rfl) ha1
  have hterm : ∀ m ∈ Finset.Icc 2 (N - 2), |a (N - m) * b m| ≤
      C ^ ((N : ℝ) - 1 - α) * (1 / (((N - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 3)) := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm2, hmN⟩
    have hsum : ((N - m : ℕ) : ℝ) + (m : ℝ) = N := by exact_mod_cast (by omega : N - m + m = N)
    have hCexp := Real.rpow_le_rpow_of_exponent_le hC1.le
      (by linarith : (((N - m : ℕ) : ℝ) - α) + ((m : ℝ) - α) ≤ (N : ℝ) - 1 - α)
    rw [abs_mul]
    calc |a (N - m)| * |b m|
        ≤ C ^ ((((N - m : ℕ) : ℝ) - α) + ((m : ℝ) - α)) *
            (1 / (((N - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 3)) :=
          (mul_le_mul (ha (N - m) (by omega) (by omega)) (hb m hm2 (by omega))
            (abs_nonneg _) (by positivity)).trans_eq (by rw [Real.rpow_add hC_pos]; ring)
      _ ≤ C ^ ((N : ℝ) - 1 - α) * (1 / (((N - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 3)) := by gcongr
  have hsub_Icc : Finset.Icc 2 (N - 2) ⊆ Finset.Icc 1 (N - 1) :=
    fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega
  have hsum_inv : (∑ m ∈ Finset.Icc 2 (N - 2), 1 / (((N - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 3)) ≤
      32 / (N : ℝ) ^ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity).trans
      ((sum_antidiagonal_pos_eq_sum_Icc (fun j k ↦ 1 / ((j : ℝ) ^ 3 * (k : ℝ) ^ 3)) N).symm ▸
        sum_antidiagonal_inv_cube_mul_cube_le (by omega))
  have hmid : |∑ m ∈ Finset.Icc 2 (N - 2), a (N - m) * b m| ≤
      32 * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
    calc |∑ m ∈ Finset.Icc 2 (N - 2), a (N - m) * b m|
        ≤ C ^ ((N : ℝ) - 1 - α) *
            ∑ m ∈ Finset.Icc 2 (N - 2), 1 / (((N - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 3) := by
          rw [Finset.mul_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ C ^ ((N : ℝ) - 1 - α) * (32 / (N : ℝ) ^ 3) := by gcongr
      _ = 32 * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by ring
  linarith [abs_add_le (a (N - 1) * b 1)
      (a 1 * b (N - 1) + ∑ m ∈ Finset.Icc 2 (N - 2), a (N - m) * b m),
    abs_add_le (a 1 * b (N - 1)) (∑ m ∈ Finset.Icc 2 (N - 2), a (N - m) * b m)]

private lemma abs_anti_ne0_neN_le {a b : ℕ → ℝ} {M α C : ℝ} {N : ℕ}
    (hα1 : 1 < α) (hC1 : 1 < C) (hN : 3 ≤ N) (hM : 0 ≤ M)
    (ha1 : |a 1| ≤ M) (hb1 : |b 1| ≤ M)
    (ha : ∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)
    (hb : ∀ m, 2 ≤ m → m ≤ N - 1 → |b m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) :
    |∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N), a kj.1 * b kj.2| ≤
      (16 * M + 32) * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
  rw [show (Finset.antidiagonal N).filter (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N) =
      (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N) by
    ext ⟨k, j⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal]; omega]
  exact abs_anti_neN_le hα1 hC1 hN hM ha1 hb1 ha hb

private lemma abs_triple_neN_le {a b c : ℕ → ℝ} {M α C Dq : ℝ} {N : ℕ}
    (hα1 : 1 < α) (hC1 : 1 < C) (hN : 3 ≤ N) (hM : 0 < M) (hDq : 0 < Dq)
    (ha0 : |a 0| ≤ M) (ha1 : |a 1| ≤ M) (hb1 : |b 1| ≤ M) (hc1 : |c 1| ≤ M)
    (ha : ∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)
    (hb : ∀ m, 2 ≤ m → m ≤ N - 1 → |b m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)
    (hc : ∀ m, 2 ≤ m → m ≤ N - 1 → |c m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)
    (hbc : |cauchyProd2 b c 0| ≤ Dq ∧ |cauchyProd2 b c 1| ≤ Dq ∧
      ∀ l, 2 ≤ l → l ≤ N - 1 →
        |cauchyProd2 b c l| ≤ Dq * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) :
    |∑ k ∈ Finset.range (N + 1),
      ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
        a k * b jl.1 * c jl.2| ≤
      (M * (16 * M + 32) + (16 * (M + 1) + 32) * Dq) *
        (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
  let S : ℕ → ℝ := fun k ↦
    ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
      a k * b jl.1 * c jl.2
  have hS0 : |S 0| ≤ M * (16 * M + 32) * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
    have hfilt : (Finset.antidiagonal (N - 0)).filter (fun jl ↦ 0 ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N) =
        (Finset.antidiagonal N).filter (fun jl ↦ jl.1 ≠ N ∧ jl.2 ≠ N) := by
      ext ⟨j, l⟩; simp only [Nat.sub_zero, Finset.mem_filter, Finset.mem_antidiagonal]
      simp [show 0 ≠ N by omega]
    have hrew : S 0 = a 0 * ∑ jl ∈ (Finset.antidiagonal N).filter (fun jl ↦ jl.1 ≠ N ∧ jl.2 ≠ N),
        b jl.1 * c jl.2 := by
      simp only [S, hfilt, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew, abs_mul, mul_assoc]
    exact mul_le_mul ha0 (abs_anti_neN_le hα1 hC1 hN hM.le hb1 hc1 hb hc) (abs_nonneg _) hM.le
  have hS_pos : ∀ k ∈ Finset.Icc 1 (N - 1), S k = a k * cauchyProd2 b c (N - k) := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hfilt : (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N) =
        Finset.antidiagonal (N - k) :=
      Finset.filter_eq_self.mpr fun ⟨j, l⟩ hjl ↦ by have := Finset.mem_antidiagonal.mp hjl; omega
    simp only [S, hfilt, cauchyProd2_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let d : ℕ → ℝ := fun k ↦ cauchyProd2 b c k / Dq
  have hd1 : |d 1| ≤ 1 := by rw [abs_div, abs_of_pos hDq, div_le_one hDq]; exact hbc.2.1
  have hd_tail : ∀ m, 2 ≤ m → m ≤ N - 1 → |d m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3 :=
    fun m hm2 hmN ↦ by
      rw [abs_div, abs_of_pos hDq, div_le_iff₀ hDq]
      exact (hbc.2.2 m hm2 hmN).trans (by rw [mul_comm])
  have hrewrite : (∑ k ∈ Finset.Icc 1 (N - 1), S k) =
      Dq * ∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N),
        a jk.1 * d jk.2 := by
    rw [show (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N) =
        (Finset.antidiagonal N).filter (fun jk ↦ 1 ≤ jk.1 ∧ 1 ≤ jk.2) by
      ext ⟨j, k⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal]; omega,
      sum_antidiagonal_pos_eq_sum_Icc (fun j k ↦ a j * d k) N, Finset.mul_sum]
    refine Finset.sum_nbij (fun k ↦ N - k)
      (fun k hk ↦ by
        rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        rcases Finset.mem_Icc.mp hk₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hk₂ with ⟨_, _⟩
        dsimp at heq; omega)
      (fun m hm ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨_, _⟩
        exact ⟨N - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp; omega⟩)
      (fun k hk ↦ ?_)
    rcases Finset.mem_Icc.mp hk with ⟨_, hkN⟩
    rw [hS_pos k hk, Nat.sub_sub_self (by omega)]; dsimp [d]; field_simp [hDq.ne']
  have hS_tail : |∑ k ∈ Finset.Icc 1 (N - 1), S k| ≤
      (16 * (M + 1) + 32) * Dq * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
    rw [hrewrite, abs_mul, abs_of_pos hDq]
    have hbd := abs_anti_neN_le hα1 hC1 hN (by linarith : 0 ≤ M + 1)
      (ha1.trans (by linarith)) (hd1.trans (by linarith)) ha hd_tail
    exact (mul_le_mul_of_nonneg_left hbd hDq.le).trans_eq (by ring)
  have hrange : (∑ k ∈ Finset.range (N + 1), S k) = S 0 + ∑ k ∈ Finset.Icc 1 (N - 1), S k := by
    rw [Finset.sum_range_succ,
      show S N = 0 from Finset.sum_eq_zero fun _ h ↦ by simp at h, add_zero]
    nth_rw 1 [show N = (N - 1) + 1 by omega]
    rw [Finset.sum_range_succ', show Finset.Icc 1 (N - 1) =
        (Finset.range (N - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ by
      ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩,
      Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]; rw [add_comm (S 0)]
  rw [hrange]
  linarith [abs_add_le (S 0) (∑ k ∈ Finset.Icc 1 (N - 1), S k)]

private lemma abs_shiftCoeff_one_le {f : ℕ → ℝ} {B α C : ℝ} {N : ℕ}
    (hC1 : 1 < C) (hN : 3 ≤ N) (hB : 0 ≤ B)
    (hf : ∀ m, 2 ≤ m → m ≤ N - 1 → |f m| ≤ B * (C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)) :
    |shiftCoeff f 1 N| ≤ 8 * B * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  rw [shiftCoeff_of_le f (by omega)]
  have hC_sub : ((N - 1 : ℕ) : ℝ) - α = (N : ℝ) - 1 - α := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h8 := inv_pred_cube_le hN
  calc
    |f (N - 1)| ≤ B * C ^ ((N : ℝ) - 1 - α) * (1 / ((N - 1 : ℕ) : ℝ) ^ 3) := by
        rw [← hC_sub]; exact (hf (N - 1) (by omega) le_rfl).trans_eq (by ring)
    _ ≤ B * C ^ ((N : ℝ) - 1 - α) * (8 / (N : ℝ) ^ 3) := by gcongr
    _ = 8 * B * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by ring

private lemma abs_shiftCoeff_two_le {f : ℕ → ℝ} {B α C : ℝ} {N : ℕ}
    (hα2 : α < 2) (hC1 : 1 < C) (hN : 3 ≤ N) (hB : 0 ≤ B)
    (hf1 : |f 1| ≤ B)
    (hf : ∀ m, 2 ≤ m → m ≤ N - 1 → |f m| ≤ B * (C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)) :
    |shiftCoeff f 2 N| ≤ 27 * B * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
  rw [shiftCoeff_of_le f (by omega)]
  rcases eq_or_lt_of_le hN with rfl | hN4
  · have hC_ge1 : 1 ≤ C ^ ((3 : ℕ) - 1 - α : ℝ) :=
      Real.one_le_rpow hC1.le (by norm_num; linarith)
    calc
      |f 1| ≤ 27 * B * (1 / ((3 : ℕ) : ℝ) ^ 3) := hf1.trans_eq (by push_cast; ring)
      _ ≤ 27 * B * (C ^ ((3 : ℕ) - 1 - α : ℝ) / ((3 : ℕ) : ℝ) ^ 3) := by gcongr
  · have hC_pos : 0 < C := zero_lt_one.trans hC1
    have hC_exp : C ^ (((N - 2 : ℕ) : ℝ) - α) ≤ C ^ ((N : ℝ) - 1 - α) :=
      Real.rpow_le_rpow_of_exponent_le hC1.le
        (by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; linarith)
    have h27 := inv_sub_two_cube_le hN
    calc
      |f (N - 2)| ≤ B * (C ^ (((N - 2 : ℕ) : ℝ) - α) / ((N - 2 : ℕ) : ℝ) ^ 3) :=
          hf (N - 2) (by omega) (by omega)
      _ ≤ B * C ^ ((N : ℝ) - 1 - α) * (1 / ((N - 2 : ℕ) : ℝ) ^ 3) :=
          (by gcongr : _ ≤ B * (C ^ ((N : ℝ) - 1 - α) / ((N - 2 : ℕ) : ℝ) ^ 3)).trans_eq (by ring)
      _ ≤ B * C ^ ((N : ℝ) - 1 - α) * (27 / (N : ℝ) ^ 3) := by gcongr
      _ = 27 * B * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by ring

private lemma exists_faaDiBrunoPTail_bound_M {γ M : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hM : 0 < M) :
    ∃ Dtail ≥ 0, ∀ {α C : ℝ} {ρ : ℕ → ℝ} {N : ℕ},
      1 < α → 1 < C → 3 ≤ N →
      0 < ρ 0 → (ρ 0)⁻¹ ≤ M → |ρ 1| ≤ M →
      combThreshold (3 / 2) * max 1 M * M / halfBinomLowerConst ≤ C →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      |faaDiBrunoPTail γ ρ N| ≤ Dtail * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by
  refine ⟨(γ - 1) * M ^ (3 - γ) * (max 1 M) ^ 2 *
      max 2 ((12 : ℝ) ^ (3 / 2 : ℝ) / halfBinomLowerConst ^ 2),
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_pos_of_pos hM _).le)
      (sq_nonneg _)) (zero_le_two.trans (le_max_left 2 _)),
    fun {α C ρ N} hα1 hC1 hN hρ0 hρ0_inv hρ1 hC_large hρ ↦ ?_⟩
  let ρ' : ℕ → ℝ := fun k ↦ if k < N then ρ k else 0
  have hρ0' : ρ' 0 = ρ 0 := ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hρ1' : ρ' 1 = ρ 1 := ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hρ' : ∀ m, 2 ≤ m → m ≤ (N + 1) - 1 → |ρ' m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3 := by
    intro m hm2 hmN
    by_cases hm_lt : m < N
    · simpa [ρ', hm_lt] using hρ m hm2 (by omega)
    · obtain rfl : m = N := by omega
      simp only [ρ', lt_irrefl, ↓reduceIte, abs_zero]
      exact div_nonneg (Real.rpow_nonneg (zero_lt_one.trans hC1).le _) (by positivity)
  have hmax_le : max 1 |ρ 1| ≤ max 1 M := max_le (le_max_left 1 M) (hρ1.trans (le_max_right 1 M))
  have hC_rho1 : combThreshold (3 / 2) * max 1 |ρ' 1| / (halfBinomLowerConst * ρ' 0) ≤ C := by
    rw [hρ0', hρ1']
    refine le_trans ?_ hC_large
    have hcomb_pos : 0 < combThreshold (3 / 2) :=
      zero_lt_one.trans (one_lt_combThreshold (by norm_num))
    have hhb_pos : 0 < halfBinomLowerConst := halfBinomLowerConst_pos
    calc combThreshold (3 / 2) * max 1 |ρ 1| / (halfBinomLowerConst * ρ 0)
        = (combThreshold (3 / 2) * max 1 |ρ 1|) * (ρ 0)⁻¹ / halfBinomLowerConst := by
          rw [div_eq_mul_inv, mul_inv, mul_comm (halfBinomLowerConst⁻¹)]; ring
      _ ≤ combThreshold (3 / 2) * max 1 M * M / halfBinomLowerConst :=
          (by gcongr : _ ≤ (combThreshold (3 / 2) * max 1 M) * M / _).trans_eq (by ring)
  rw [faaDiBrunoPTail_congr γ (by omega) fun k hk ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm]
  refine (abs_faaDiBrunoPTail_le_repaired hγ1 hγ2 hα1 (hρ0'.symm ▸ hρ0) hC1
    (by omega : 2 ≤ N) (by omega : N ≤ (N + 1) - 1) hρ' hC_rho1).trans ?_
  rw [hρ0', hρ1']
  have hr0_pow3 : (ρ 0) ^ (γ - 3) ≤ M ^ (3 - γ) := by
    rw [show (ρ 0) ^ (γ - 3) = ((ρ 0)⁻¹) ^ (3 - γ) by
      rw [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le]; congr 1; ring]
    exact Real.rpow_le_rpow (by positivity) hρ0_inv (by linarith)
  have hpre_nn : 0 ≤ (γ - 1) * M ^ (3 - γ) :=
    mul_nonneg (by linarith) (Real.rpow_pos_of_pos hM _).le
  gcongr

private lemma exists_sonicGCoeff_bounds {γ y_hi M Dq Dfdb : ℝ}
    (hγ1 : 1 < γ) (hy_hi : 0 < y_hi) (hM : 0 < M) (hDq : 0 < Dq) (hDfdb : 0 ≤ Dfdb) :
    ∃ G0 ≥ 0, ∃ G1 ≥ 0, ∃ DG ≥ 0,
      ∀ {y_star α C : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ},
        0 < y_star → y_star ≤ y_hi → α < 2 → 1 < C → 3 ≤ N →
        0 < ρ 0 → ρ 0 ≤ M → |ω 0| ≤ M →
        |cauchyProd2 ω ω 0| ≤ Dq → |cauchyProd2 ω ω 1| ≤ Dq →
        (∀ l, 2 ≤ l → l ≤ N - 1 →
          |cauchyProd2 ω ω l| ≤ Dq * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) →
        |faaDiBrunoP γ ρ 1| ≤ Dfdb →
        (∀ l, 2 ≤ l → l ≤ N - 1 →
          |faaDiBrunoP γ ρ l| ≤
            Dfdb * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3 + C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2)) →
        |sonicGCoeff γ y_star ρ ω 0| ≤ G0 ∧
        |sonicGCoeff γ y_star ρ ω 1| ≤ G1 ∧
        ∀ j, 2 ≤ j → j ≤ N - 1 →
          |sonicGCoeff γ y_star ρ ω j| ≤
            DG * (C ^ ((j : ℝ) - α) / (j : ℝ) ^ 3 + C ^ ((j : ℝ) - 2) / (j : ℝ) ^ 2) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  refine ⟨γ * M ^ (γ - 1) + y_hi ^ 2 * M ^ 2,
    add_nonneg (mul_nonneg hγ_pos.le (Real.rpow_pos_of_pos hM _).le) (by positivity),
    γ * Dfdb + (y_hi ^ 2 + 2 * y_hi) * Dq, by positivity,
    γ * Dfdb + (y_hi ^ 2 + 16 * y_hi + 27) * Dq, by positivity,
    fun {y_star α C ρ ω N} hy_pos hy_le hα2 hC1 hN hρ0 hρ0_le hω0
      hc2_0 hc2_1 hc2_tail hfdb_1 hfdb_tail ↦ ⟨?_, ?_, fun j hj2 hjN ↦ ?_⟩⟩
  · rw [sonicGCoeff_zero, epG_def]
    have h1 : |γ * (ρ 0) ^ (γ - 1)| ≤ γ * M ^ (γ - 1) := by
      rw [abs_of_pos (mul_pos hγ_pos (Real.rpow_pos_of_pos hρ0 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ0.le hρ0_le (by linarith)) hγ_pos.le
    have h2 : |y_star ^ 2 * (ω 0) ^ 2| ≤ y_hi ^ 2 * M ^ 2 := by
      rw [abs_mul, abs_sq y_star, abs_pow (ω 0)]
      exact mul_le_mul (pow_le_pow_left₀ hy_pos.le hy_le 2)
        (pow_le_pow_left₀ (abs_nonneg _) hω0 2) (sq_nonneg _) (sq_nonneg _)
    linarith [abs_sub (γ * (ρ 0) ^ (γ - 1)) (y_star ^ 2 * (ω 0) ^ 2)]
  · rw [sonicGCoeff_def, shiftCoeff_of_le _ le_rfl, Nat.sub_self,
      shiftCoeff_of_lt _ (by omega : 1 < 2), sub_zero]
    have h1 : |γ * faaDiBrunoP γ ρ 1| ≤ γ * Dfdb := by
      rw [abs_mul, abs_of_pos hγ_pos]; exact mul_le_mul_of_nonneg_left hfdb_1 hγ_pos.le
    have h2 : |y_star ^ 2 * cauchyProd2 ω ω 1| ≤ y_hi ^ 2 * Dq := by
      rw [abs_mul, abs_sq y_star]
      exact mul_le_mul (pow_le_pow_left₀ hy_pos.le hy_le 2) hc2_1 (abs_nonneg _) (sq_nonneg _)
    have h3 : |2 * y_star * cauchyProd2 ω ω 0| ≤ 2 * y_hi * Dq := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hy_pos]
      exact mul_le_mul (by linarith) hc2_0 (abs_nonneg _) (by positivity)
    linarith [abs_sub (γ * faaDiBrunoP γ ρ 1 - y_star ^ 2 * cauchyProd2 ω ω 1)
        (2 * y_star * cauchyProd2 ω ω 0),
      abs_sub (γ * faaDiBrunoP γ ρ 1) (y_star ^ 2 * cauchyProd2 ω ω 1)]
  · rw [sonicGCoeff_def]
    have hC_pos : 0 < C := zero_lt_one.trans hC1
    set E := C ^ ((j : ℝ) - α) / (j : ℝ) ^ 3 + C ^ ((j : ℝ) - 2) / (j : ℝ) ^ 2
    have hj3_le_E : C ^ ((j : ℝ) - α) / (j : ℝ) ^ 3 ≤ E :=
      le_add_of_nonneg_right (by positivity)
    have hterm1 : |γ * faaDiBrunoP γ ρ j| ≤ (γ * Dfdb) * E := by
      rw [abs_mul, abs_of_pos hγ_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hfdb_tail j hj2 hjN) hγ_pos.le
    have hterm2 : |y_star ^ 2 * cauchyProd2 ω ω j| ≤ (y_hi ^ 2 * Dq) * E := by
      rw [abs_mul, abs_sq y_star]
      exact (mul_le_mul (pow_le_pow_left₀ hy_pos.le hy_le 2) (hc2_tail j hj2 hjN)
        (abs_nonneg _) (sq_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hj3_le_E (by positivity))
    have hsh1 : |shiftCoeff (cauchyProd2 ω ω) 1 j| ≤ 8 * Dq * E := by
      rcases eq_or_lt_of_le hj2 with rfl | hj3
      · rw [shiftCoeff_of_le _ (by omega : 1 ≤ 2), show 2 - 1 = 1 by rfl, mul_add]
        refine (?_ : |cauchyProd2 ω ω 1| ≤
            8 * Dq * (C ^ (((2 : ℕ) : ℝ) - 2) / ((2 : ℕ) : ℝ) ^ 2)).trans
          (le_add_of_nonneg_left (by positivity))
        rw [Nat.cast_ofNat, sub_self, Real.rpow_zero]; linarith
      · exact (abs_shiftCoeff_one_le hC1 hj3 hDq.le
          (fun m hm2 hm_le ↦ hc2_tail m hm2 (hm_le.trans (by omega)))).trans
          (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hC1.le (by linarith)) (by positivity)).trans
            hj3_le_E) (by positivity))
    have hsh2 : |shiftCoeff (cauchyProd2 ω ω) 2 j| ≤ 27 * Dq * E := by
      rcases eq_or_lt_of_le hj2 with rfl | hj3
      · rw [shiftCoeff_of_le _ (le_refl 2), Nat.sub_self, mul_add]
        refine (?_ : |cauchyProd2 ω ω 0| ≤
            27 * Dq * (C ^ (((2 : ℕ) : ℝ) - 2) / ((2 : ℕ) : ℝ) ^ 2)).trans
          (le_add_of_nonneg_left (by positivity))
        rw [Nat.cast_ofNat, sub_self, Real.rpow_zero]; linarith
      · exact (abs_shiftCoeff_two_le hα2 hC1 hj3 hDq.le hc2_1
          (fun m hm2 hm_le ↦ hc2_tail m hm2 (hm_le.trans (by omega)))).trans
          (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hC1.le (by linarith)) (by positivity)).trans
            hj3_le_E) (by positivity))
    have hterm3 : |2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 j| ≤ (16 * y_hi * Dq) * E := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hy_pos]
      exact (mul_le_mul (by linarith : 2 * y_star ≤ 2 * y_hi) hsh1
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    linarith [abs_sub (γ * faaDiBrunoP γ ρ j - y_star ^ 2 * cauchyProd2 ω ω j -
        2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 j) (shiftCoeff (cauchyProd2 ω ω) 2 j),
      abs_sub (γ * faaDiBrunoP γ ρ j - y_star ^ 2 * cauchyProd2 ω ω j)
        (2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 j),
      abs_sub (γ * faaDiBrunoP γ ρ j) (y_star ^ 2 * cauchyProd2 ω ω j)]

private lemma abs_sum_deriv_mul_sonicGCoeff_le {a g : ℕ → ℝ} {α C DG : ℝ} {N : ℕ}
    (hα2 : α < 2) (hC1 : 1 < C) (hN : 3 ≤ N) (hDG : 0 ≤ DG)
    (ha : ∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)
    (hg : ∀ j, 2 ≤ j → j ≤ N - 1 →
      |g j| ≤ DG * (C ^ ((j : ℝ) - α) / (j : ℝ) ^ 3 + C ^ ((j : ℝ) - 2) / (j : ℝ) ^ 2)) :
    |∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
      ((kj.1 : ℝ) + 1) * a (kj.1 + 1) * g kj.2| ≤
      32 * DG * fgBracket C α N := by
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hinv_sum :
      (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
        1 / (((kj.1 : ℝ) + 1) ^ 2 * (kj.2 : ℝ) ^ 2)) ≤ 16 / (N : ℝ) ^ 2 := by
    let S := (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N)
    let f : ℕ × ℕ → ℕ × ℕ := fun kj ↦ (kj.1 + 1, kj.2)
    have h16 : 16 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 16 / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hN_pos 2) (by push_cast; nlinarith)
    have himg : (∑ kj ∈ S, 1 / (((kj.1 : ℝ) + 1) ^ 2 * (kj.2 : ℝ) ^ 2)) =
        ∑ lm ∈ S.image f, 1 / ((lm.1 : ℝ) ^ 2 * (lm.2 : ℝ) ^ 2) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun kj _ ↦ ?_; dsimp [f]; push_cast; rfl
      · intro a _ b _ h; dsimp [f] at h; rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (by omega) h2
    have hsub : S.image f ⊆
        (Finset.antidiagonal (N + 1)).filter (fun lm ↦ 1 ≤ lm.1 ∧ 1 ≤ lm.2) := by
      intro lm hlm
      rcases Finset.mem_image.mp hlm with ⟨kj, hkj, rfl⟩
      rcases Finset.mem_filter.mp hkj with ⟨hanti, hj0, _, _⟩
      have := Finset.mem_antidiagonal.mp hanti
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp [f]; omega),
        by dsimp [f]; omega⟩
    exact (himg.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ by positivity)).trans
      ((sum_antidiagonal_inv_sq_mul_sq_le (N := N + 1) (by omega)).trans h16)
  have hterm : ∀ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
      |((kj.1 : ℝ) + 1) * a (kj.1 + 1) * g kj.2| ≤
        DG * (C ^ ((N : ℝ) + 1 - 2 * α) + C ^ ((N : ℝ) - 1 - α)) *
          (1 / (((kj.1 : ℝ) + 1) ^ 2 * (kj.2 : ℝ) ^ 2)) := fun kj hkj ↦ by
    rcases Finset.mem_filter.mp hkj with ⟨hanti, hj0, hj1, hjN⟩
    have hsum := Finset.mem_antidiagonal.mp hanti
    have hk1_pos : (0 : ℝ) < (kj.1 : ℝ) + 1 := by positivity
    have hj_ge1 : (1 : ℝ) ≤ kj.2 := by exact_mod_cast (by omega : 1 ≤ kj.2)
    have hsum_r : ((kj.1 + 1 : ℕ) : ℝ) + (kj.2 : ℝ) = (N : ℝ) + 1 := by
      exact_mod_cast (by omega : (kj.1 + 1) + kj.2 = N + 1)
    have hinv_le : 1 / (((kj.1 : ℝ) + 1) ^ 2 * (kj.2 : ℝ) ^ 3) ≤
        1 / (((kj.1 : ℝ) + 1) ^ 2 * (kj.2 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))
    have hC1_eq : C ^ (((kj.1 + 1 : ℕ) : ℝ) - α) * C ^ ((kj.2 : ℝ) - α) =
        C ^ ((N : ℝ) + 1 - 2 * α) := by rw [← Real.rpow_add hC_pos]; congr 1; linarith
    have hC2_eq : C ^ (((kj.1 + 1 : ℕ) : ℝ) - α) * C ^ ((kj.2 : ℝ) - 2) =
        C ^ ((N : ℝ) - 1 - α) := by rw [← Real.rpow_add hC_pos]; congr 1; linarith
    have hka : |((kj.1 : ℝ) + 1) * a (kj.1 + 1)| ≤
        C ^ (((kj.1 + 1 : ℕ) : ℝ) - α) / ((kj.1 : ℝ) + 1) ^ 2 := by
      rw [abs_mul, abs_of_pos hk1_pos]
      exact (mul_le_mul_of_nonneg_left (ha (kj.1 + 1) (by omega) (by omega)) hk1_pos.le).trans_eq
        (by rw [Nat.cast_add, Nat.cast_one]; field_simp [hk1_pos.ne'])
    rw [abs_mul]
    calc |((kj.1 : ℝ) + 1) * a (kj.1 + 1)| * |g kj.2|
        ≤ DG * ((C ^ (((kj.1 + 1 : ℕ) : ℝ) - α) * C ^ ((kj.2 : ℝ) - α)) *
            (1 / (((kj.1 : ℝ) + 1) ^ 2 * (kj.2 : ℝ) ^ 3)) +
            (C ^ (((kj.1 + 1 : ℕ) : ℝ) - α) * C ^ ((kj.2 : ℝ) - 2)) *
              (1 / (((kj.1 : ℝ) + 1) ^ 2 * (kj.2 : ℝ) ^ 2))) :=
          (mul_le_mul hka (hg kj.2 (by omega) (by omega)) (abs_nonneg _) (by positivity)).trans_eq
            (by simp only [div_eq_mul_inv, mul_inv]; ring)
      _ ≤ DG * (C ^ ((N : ℝ) + 1 - 2 * α) * (1 / (((kj.1 : ℝ) + 1) ^ 2 * (kj.2 : ℝ) ^ 2)) +
            C ^ ((N : ℝ) - 1 - α) * (1 / (((kj.1 : ℝ) + 1) ^ 2 * (kj.2 : ℝ) ^ 2))) := by
          rw [hC1_eq, hC2_eq]; gcongr
      _ = DG * (C ^ ((N : ℝ) + 1 - 2 * α) + C ^ ((N : ℝ) - 1 - α)) *
            (1 / (((kj.1 : ℝ) + 1) ^ 2 * (kj.2 : ℝ) ^ 2)) := by ring
  have h1 := rpow_add_one_sub_two_alpha_div_sq_le (α := α) (N := N) hC1 (by omega)
  have h2 := rpow_sub_one_sub_alpha_div_sq_le (α := α) (N := N) hα2 hC1 (by omega)
  calc |∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
        ((kj.1 : ℝ) + 1) * a (kj.1 + 1) * g kj.2|
      ≤ DG * (C ^ ((N : ℝ) + 1 - 2 * α) + C ^ ((N : ℝ) - 1 - α)) * (16 / (N : ℝ) ^ 2) := by
        refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans ?_
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hinv_sum (by positivity)
    _ = 16 * DG * (C ^ ((N : ℝ) + 1 - 2 * α) / (N : ℝ) ^ 2 +
          C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 2) := by ring
    _ ≤ 16 * DG * (fgBracket C α N + fgBracket C α N) := by gcongr
    _ = 32 * DG * fgBracket C α N := by ring

private lemma abs_sum_seq_mul_sonicGCoeff_le {v g : ℕ → ℝ} {α C Mv G0 G1 DG : ℝ} {N : ℕ}
    (hα1 : 1 < α) (hC1 : 1 < C) (hN : 3 ≤ N)
    (hMv : 0 ≤ Mv) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hDG : 0 ≤ DG) (hv1 : |v 1| ≤ Mv)
    (hv_tail : ∀ m, 2 ≤ m → m ≤ N - 1 → |v m| ≤ Mv * (C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3))
    (hvN : |v N| ≤
      Mv * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2 + C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3))
    (hg0 : |g 0| ≤ G0) (hg1 : |g 1| ≤ G1)
    (hg_tail : ∀ j, 2 ≤ j → j ≤ N - 1 →
      |g j| ≤ DG * (C ^ ((j : ℝ) - α) / (j : ℝ) ^ 3 + C ^ ((j : ℝ) - 2) / (j : ℝ) ^ 2)) :
    |∑ j ∈ Finset.range N, v (N - j) * g j| ≤
      Mv * (2 * G0 + 8 * G1 + 60 * DG) * fgBracket C α N := by
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  rw [show Finset.range N = insert 0 (insert 1 (insert (N - 1) (Finset.Icc 2 (N - 2)))) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Nat.sub_zero]
  have hfb1 := rpow_sub_two_div_sq_le (C := C) (α := α) (N := N) hC1
  have hfb2 := rpow_sub_one_sub_alpha_div_cube_le (C := C) (α := α) (N := N) hC1 (by omega)
  have hfb3 := rpow_sub_three_div_sq_le (C := C) (α := α) (N := N) hC1
  have hsub : ((N - 1 : ℕ) : ℝ) - α = (N : ℝ) - 1 - α := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h8 := inv_pred_cube_le hN
  have h4 := inv_pred_sq_le hN
  have hterm0 : |v N * g 0| ≤ 2 * Mv * G0 * fgBracket C α N := by
    rw [abs_mul]
    calc |v N| * |g 0|
        ≤ Mv * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2 + C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) * G0 :=
          mul_le_mul hvN hg0 (abs_nonneg _) (by positivity)
      _ ≤ Mv * (fgBracket C α N + fgBracket C α N) * G0 := by gcongr
      _ = 2 * Mv * G0 * fgBracket C α N := by ring
  have hterm1 : |v (N - 1) * g 1| ≤ 8 * Mv * G1 * fgBracket C α N := by
    rw [abs_mul]
    calc |v (N - 1)| * |g 1|
        ≤ Mv * G1 * C ^ ((N : ℝ) - 1 - α) * (1 / ((N - 1 : ℕ) : ℝ) ^ 3) := by
          rw [← hsub]
          exact (mul_le_mul (hv_tail (N - 1) (by omega) le_rfl) hg1
            (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ ≤ Mv * G1 * C ^ ((N : ℝ) - 1 - α) * (8 / (N : ℝ) ^ 3) := by gcongr
      _ = 8 * Mv * G1 * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by ring
      _ ≤ 8 * Mv * G1 * fgBracket C α N := by gcongr
  have hterm_top : |v (N - (N - 1)) * g (N - 1)| ≤ 12 * Mv * DG * fgBracket C α N := by
    rw [Nat.sub_sub_self (by omega), abs_mul]
    have hsub2 : ((N - 1 : ℕ) : ℝ) - 2 = (N : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    calc |v 1| * |g (N - 1)|
        ≤ Mv * DG * (C ^ ((N : ℝ) - 1 - α) * (1 / ((N - 1 : ℕ) : ℝ) ^ 3) +
            C ^ ((N : ℝ) - 3) * (1 / ((N - 1 : ℕ) : ℝ) ^ 2)) := by
          rw [← hsub, ← hsub2]
          exact (mul_le_mul hv1 (hg_tail (N - 1) (by omega) le_rfl)
            (abs_nonneg _) hMv).trans_eq (by ring)
      _ ≤ Mv * DG * (C ^ ((N : ℝ) - 1 - α) * (8 / (N : ℝ) ^ 3) +
            C ^ ((N : ℝ) - 3) * (4 / (N : ℝ) ^ 2)) := by gcongr
      _ = Mv * DG * (8 * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) +
            4 * (C ^ ((N : ℝ) - 3) / (N : ℝ) ^ 2)) := by ring
      _ ≤ Mv * DG * (8 * fgBracket C α N + 4 * fgBracket C α N) := by gcongr
      _ = 12 * Mv * DG * fgBracket C α N := by ring
  have hterm_j : ∀ j ∈ Finset.Icc 2 (N - 2), |v (N - j) * g j| ≤
      Mv * DG * (C ^ ((N : ℝ) - 1 - α) * (1 / (((N - j : ℕ) : ℝ) ^ 3 * (j : ℝ) ^ 3)) +
        C ^ ((N : ℝ) - 2) * (1 / (((N - j : ℕ) : ℝ) ^ 3 * (j : ℝ) ^ 2))) := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjN⟩
    have hsum_r : ((N - j : ℕ) : ℝ) + (j : ℝ) = N := by exact_mod_cast (by omega : N - j + j = N)
    have hC_1 : C ^ (((N - j : ℕ) : ℝ) - α) * C ^ ((j : ℝ) - α) ≤ C ^ ((N : ℝ) - 1 - α) := by
      rw [← Real.rpow_add hC_pos]; exact Real.rpow_le_rpow_of_exponent_le hC1.le (by linarith)
    have hC_2 : C ^ (((N - j : ℕ) : ℝ) - α) * C ^ ((j : ℝ) - 2) ≤ C ^ ((N : ℝ) - 2) := by
      rw [← Real.rpow_add hC_pos]; exact Real.rpow_le_rpow_of_exponent_le hC1.le (by linarith)
    rw [abs_mul]
    calc |v (N - j)| * |g j|
        ≤ Mv * DG * ((C ^ (((N - j : ℕ) : ℝ) - α) * C ^ ((j : ℝ) - α)) *
            (1 / (((N - j : ℕ) : ℝ) ^ 3 * (j : ℝ) ^ 3)) +
            (C ^ (((N - j : ℕ) : ℝ) - α) * C ^ ((j : ℝ) - 2)) *
              (1 / (((N - j : ℕ) : ℝ) ^ 3 * (j : ℝ) ^ 2))) :=
          (mul_le_mul (hv_tail (N - j) (by omega) (by omega)) (hg_tail j hj2 (by omega))
            (abs_nonneg _) (by positivity)).trans_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)
      _ ≤ Mv * DG * (C ^ ((N : ℝ) - 1 - α) * (1 / (((N - j : ℕ) : ℝ) ^ 3 * (j : ℝ) ^ 3)) +
            C ^ ((N : ℝ) - 2) * (1 / (((N - j : ℕ) : ℝ) ^ 3 * (j : ℝ) ^ 2))) := by gcongr
  have hsub_Icc : Finset.Icc 2 (N - 2) ⊆ Finset.Icc 1 (N - 1) :=
    fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega
  have hsum1 : (∑ j ∈ Finset.Icc 2 (N - 2), 1 / (((N - j : ℕ) : ℝ) ^ 3 * (j : ℝ) ^ 3)) ≤
      32 / (N : ℝ) ^ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity).trans
      ((sum_antidiagonal_pos_eq_sum_Icc (fun m k ↦ 1 / ((m : ℝ) ^ 3 * (k : ℝ) ^ 3)) N).symm ▸
        sum_antidiagonal_inv_cube_mul_cube_le (by omega))
  have hsum2 : (∑ j ∈ Finset.Icc 2 (N - 2), 1 / (((N - j : ℕ) : ℝ) ^ 3 * (j : ℝ) ^ 2)) ≤
      16 / (N : ℝ) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity).trans
      ((sum_antidiagonal_pos_eq_sum_Icc (fun m k ↦ 1 / ((m : ℝ) ^ 3 * (k : ℝ) ^ 2)) N).symm ▸
        sum_antidiagonal_inv_cube_mul_sq_le (by omega))
  have hmid : |∑ j ∈ Finset.Icc 2 (N - 2), v (N - j) * g j| ≤
      48 * Mv * DG * fgBracket C α N := by
    calc |∑ j ∈ Finset.Icc 2 (N - 2), v (N - j) * g j|
        ≤ Mv * DG * (C ^ ((N : ℝ) - 1 - α) *
              (∑ j ∈ Finset.Icc 2 (N - 2), 1 / (((N - j : ℕ) : ℝ) ^ 3 * (j : ℝ) ^ 3)) +
            C ^ ((N : ℝ) - 2) *
              (∑ j ∈ Finset.Icc 2 (N - 2), 1 / (((N - j : ℕ) : ℝ) ^ 3 * (j : ℝ) ^ 2))) := by
          refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_j)).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Mv * DG * (C ^ ((N : ℝ) - 1 - α) * (32 / (N : ℝ) ^ 3) +
            C ^ ((N : ℝ) - 2) * (16 / (N : ℝ) ^ 2)) := by gcongr
      _ = Mv * DG * (32 * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) +
            16 * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2)) := by ring
      _ ≤ Mv * DG * (32 * fgBracket C α N + 16 * fgBracket C α N) := by gcongr
      _ = 48 * Mv * DG * fgBracket C α N := by ring
  linarith [abs_add_le (v N * g 0)
      (v (N - 1) * g 1 + (v (N - (N - 1)) * g (N - 1) +
        ∑ j ∈ Finset.Icc 2 (N - 2), v (N - j) * g j)),
    abs_add_le (v (N - 1) * g 1)
      (v (N - (N - 1)) * g (N - 1) + ∑ j ∈ Finset.Icc 2 (N - 2), v (N - j) * g j),
    abs_add_le (v (N - (N - 1)) * g (N - 1)) (∑ j ∈ Finset.Icc 2 (N - 2), v (N - j) * g j)]

private lemma double_u_sonicGCoeff_eq_sum_range (u g : ℕ → ℝ) (N : ℕ) :
    (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ N), u kj.1 * g kj.2) =
      ∑ j ∈ Finset.range N, u (N - j) * g j := by
  refine Finset.sum_nbij (fun kj ↦ kj.2)
    (fun kj hkj ↦ by
      rcases Finset.mem_filter.mp hkj with ⟨hanti, _⟩
      have := Finset.mem_antidiagonal.mp hanti; exact Finset.mem_range.mpr (by omega))
    (fun a ha b hb heq ↦ by
      have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
      have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1
      dsimp at heq; ext <;> omega)
    (fun j hj ↦ by
      have := Finset.mem_range.mp hj
      exact ⟨(N - j, j), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩), rfl⟩)
    (fun kj hkj ↦ by
      have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hkj).1
      rw [show kj.1 = N - kj.2 by omega])

private lemma triple_u_sonicGCoeff_eq_sum_range (ω u g : ℕ → ℝ) (N : ℕ) :
    (∑ l ∈ Finset.range (N + 1),
      ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
        ω l * u kj.1 * g kj.2) =
      ∑ j ∈ Finset.range N,
        (∑ lk ∈ (Finset.antidiagonal (N - j)).filter (fun lk ↦ lk.1 ≠ N), ω lk.1 * u lk.2) *
          g j := by
  rw [Finset.sum_sigma' _ _ _, show (∑ j ∈ Finset.range N,
      (∑ lk ∈ (Finset.antidiagonal (N - j)).filter (fun lk ↦ lk.1 ≠ N), ω lk.1 * u lk.2) *
        g j) = ∑ t ∈ (Finset.range N).sigma
      (fun j ↦ (Finset.antidiagonal (N - j)).filter (fun lk ↦ lk.1 ≠ N)),
      ω t.2.1 * u t.2.2 * g t.1 by simp_rw [Finset.sum_mul]; exact Finset.sum_sigma' _ _ _]
  refine Finset.sum_nbij (fun s ↦ ⟨s.2.2, (s.1, s.2.1)⟩)
    (fun s hs ↦ by
      rcases Finset.mem_sigma.mp hs with ⟨hl, hkj⟩
      rcases Finset.mem_filter.mp hkj with ⟨hanti, hlN, _⟩
      have := Finset.mem_antidiagonal.mp hanti
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp; omega), hlN⟩⟩))
    (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ heq ↦ by
      dsimp at heq; injection heq with h1 h2; injection h2 with h21 h22; subst h1 h21 h22; rfl)
    (fun t ht ↦ by
      rcases Finset.mem_sigma.mp ht with ⟨hj, hlk⟩
      rcases Finset.mem_filter.mp hlk with ⟨hanti, hlN⟩
      have := Finset.mem_antidiagonal.mp hanti
      have := Finset.mem_range.mp hj
      exact ⟨⟨t.2.1, (t.2.2, t.1)⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr (by dsimp; omega), hlN, by dsimp; omega⟩⟩), rfl⟩)
    (fun _ _ ↦ rfl)

end Helpers

/-! ### 2. Source-Term Estimates and Inductive Coefficient Growth -/

section SourceAndInductionBounds

private lemma abs_add_fg_le {x y A B X : ℝ} (hx : |x| ≤ A * X) (hy : |y| ≤ B * X) :
    |x + y| ≤ (A + B) * X :=
  (abs_add_le x y).trans (by linarith)

private lemma abs_sub_fg_le {x y A B X : ℝ} (hx : |x| ≤ A * X) (hy : |y| ≤ B * X) :
    |x - y| ≤ (A + B) * X :=
  (abs_sub x y).trans (by linarith)

private lemma abs_mul_fg_le {c x C0 A X : ℝ} (hc : |c| ≤ C0) (hx : |x| ≤ A * X)
    (hC0 : 0 ≤ C0) : |c * x| ≤ (C0 * A) * X := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul hc hx (abs_nonneg _) hC0

private def sonicRecIIQuadCubic (γ y_star : ℝ) (a ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  (γ - 1) * (2 - γ) * shiftCoeff a 1 N +
    (γ - 1) * (y_star *
        (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N),
          a kj.1 * ω kj.2) +
      shiftCoeff (cauchyProd2 a ω) 1 N) -
    4 * π / (4 - 3 * γ) * (y_star *
        (∑ k ∈ Finset.range (N + 1),
          ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
            ρ k * a jl.1 * ω jl.2) +
      shiftCoeff (cauchyProd3 ρ a ω) 1 N) +
    2 * (y_star *
        (∑ k ∈ Finset.range (N + 1),
          ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
            a k * ω jl.1 * ω jl.2) +
      shiftCoeff (cauchyProd3 a ω ω) 1 N)

private lemma sonicRecGII_decomp (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    sonicRecGII γ y_star ρ ω N =
      ((4 - 3 * γ - 3 * ω 0) / y_star) *
        ((-2 * y_star) * shiftCoeff (cauchyProd2 ω ω) 1 N - shiftCoeff (cauchyProd2 ω ω) 2 N -
          y_star ^ 2 *
            (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N),
              ω jk.1 * ω jk.2) +
          γ * faaDiBrunoPTail γ ρ N) +
      ((4 - 3 * γ) / y_star) *
        (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ N),
          ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ ω kj.2) -
      (3 / y_star) *
        (∑ l ∈ Finset.range (N + 1),
          ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
            ω l * ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ ω kj.2) -
      sonicRecIIQuadCubic γ y_star ω ρ ω N := by
  rw [sonicRecGII_def, sonicRecGTildeII_def, sonicRecIIQuadCubic]
  ring

private lemma exists_sonicRecI_common_bound {γ y_hi M Dq DG Dtail : ℝ}
    (hγ1 : 1 < γ) (hy_hi : 0 < y_hi) (hM : 0 < M) (hDq : 0 < Dq)
    (hDG : 0 ≤ DG) (hDtail : 0 ≤ Dtail) :
    ∃ BI ≥ 0, ∀ {y_star α C : ℝ} {a ω g : ℕ → ℝ} {N : ℕ} (tailVal : ℝ),
      0 < y_star → y_star ≤ y_hi → 1 < α → α < 2 → 1 < C → 3 ≤ N →
      |a 1| ≤ M → |ω 1| ≤ M →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ω m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      |cauchyProd2 ω ω 1| ≤ Dq →
      (∀ l, 2 ≤ l → l ≤ N - 1 →
        |cauchyProd2 ω ω l| ≤ Dq * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) →
      (∀ j, 2 ≤ j → j ≤ N - 1 →
        |g j| ≤ DG * (C ^ ((j : ℝ) - α) / (j : ℝ) ^ 3 + C ^ ((j : ℝ) - 2) / (j : ℝ) ^ 2)) →
      |tailVal| ≤ Dtail * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) →
      |-a 1 * y_star ^ 2 *
          (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N),
            ω jk.1 * ω jk.2) -
        a 1 * (2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N +
          shiftCoeff (cauchyProd2 ω ω) 2 N) +
        (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
          ((kj.1 : ℝ) + 1) * a (kj.1 + 1) * g kj.2) +
        γ * a 1 * tailVal| ≤ BI * fgBracket C α N := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  refine ⟨M * y_hi ^ 2 * (16 * M + 32) + M * (16 * y_hi + 27) * Dq + 32 * DG + γ * M * Dtail,
    by positivity,
    fun {y_star α C a ω g N} tailVal hy_pos hy_le hα1 hα2 hC1 hN ha1 hω1
      ha hω hω2_1 hω2 hg htail ↦ ?_⟩
  have hfb_cube := rpow_sub_one_sub_alpha_div_cube_le (C := C) (α := α) (N := N) hC1 (by omega)
  have hfb_sq := rpow_sub_two_div_sq_le (C := C) (α := α) (N := N) hC1
  have hay : |-a 1 * y_star ^ 2| ≤ M * y_hi ^ 2 := by
    rw [abs_mul, abs_neg, abs_sq y_star]
    exact mul_le_mul ha1 (pow_le_pow_left₀ hy_pos.le hy_le 2) (sq_nonneg _) hM.le
  have ht1 := abs_mul_fg_le hay
    ((abs_anti_neN_le hα1 hC1 hN hM.le hω1 hω1 hω hω).trans
      (mul_le_mul_of_nonneg_left hfb_cube (by positivity))) (by positivity)
  have h2y : |2 * y_star| ≤ 2 * y_hi := by
    rw [abs_mul, abs_of_pos two_pos, abs_of_pos hy_pos]; linarith
  have hsh1 := (abs_shiftCoeff_one_le (f := cauchyProd2 ω ω) hC1 hN hDq.le hω2).trans
    (mul_le_mul_of_nonneg_left hfb_cube (by positivity))
  have hsh2 := (abs_shiftCoeff_two_le (f := cauchyProd2 ω ω) hα2 hC1 hN hDq.le hω2_1 hω2).trans
    (mul_le_mul_of_nonneg_left hfb_cube (by positivity))
  have ht2 := abs_mul_fg_le ha1
    (abs_add_fg_le (abs_mul_fg_le h2y hsh1 (by positivity)) hsh2) hM.le
  have ht3 := abs_sum_deriv_mul_sonicGCoeff_le hα2 hC1 hN hDG ha hg
  have hga : |γ * a 1| ≤ γ * M := by
    rw [abs_mul, abs_of_pos hγ_pos]; exact mul_le_mul_of_nonneg_left ha1 hγ_pos.le
  have ht4 := abs_mul_fg_le hga (htail.trans (mul_le_mul_of_nonneg_left hfb_sq hDtail))
    (by positivity)
  exact (abs_add_fg_le (abs_add_fg_le (abs_sub_fg_le ht1 ht2) ht3) ht4).trans_eq (by ring)

private lemma exists_sonicRecIIQuadCubic_bound {γ y_hi M Dq Dc : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy_hi : 0 < y_hi)
    (hM : 0 < M) (hDq : 0 < Dq) (hDc : 0 < Dc) :
    ∃ BII ≥ 0, ∀ {y_star α C : ℝ} {a ρ ω : ℕ → ℝ} {N : ℕ},
      0 < y_star → y_star ≤ y_hi → 1 < α → 1 < C → 3 ≤ N →
      |a 1| ≤ M → |ρ 0| ≤ M → |ρ 1| ≤ M → |a 0| ≤ M → |ω 1| ≤ M →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ω m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (|cauchyProd2 a ω 0| ≤ Dq ∧ |cauchyProd2 a ω 1| ≤ Dq ∧
        ∀ l, 2 ≤ l → l ≤ N - 1 →
          |cauchyProd2 a ω l| ≤ Dq * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) →
      (|cauchyProd2 ω ω 0| ≤ Dq ∧ |cauchyProd2 ω ω 1| ≤ Dq ∧
        ∀ l, 2 ≤ l → l ≤ N - 1 →
          |cauchyProd2 ω ω l| ≤ Dq * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) →
      (∀ l, 2 ≤ l → l ≤ N - 1 →
        |cauchyProd3 ρ a ω l| ≤ Dc * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) →
      (∀ l, 2 ≤ l → l ≤ N - 1 →
        |cauchyProd3 a ω ω l| ≤ Dc * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) →
      |sonicRecIIQuadCubic γ y_star a ρ ω N| ≤ BII * fgBracket C α N := by
  have h4pi_pos : 0 < 4 * π / (4 - 3 * γ) :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)
  refine ⟨8 * (γ - 1) * (2 - γ) + (γ - 1) * (y_hi * (16 * M + 32) + 8 * Dq) +
      (4 * π / (4 - 3 * γ) + 2) *
        (y_hi * (M * (16 * M + 32) + (16 * (M + 1) + 32) * Dq) + 8 * Dc),
    add_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by positivity))) (by positivity),
    fun {y_star α C a ρ ω N} hy_pos hy_le hα1 hC1 hN
      ha1 hρ0 hρ1 ha0 hω1 ha hρ hω haω hωω hρaω haωω ↦ ?_⟩
  have hy_abs : |y_star| ≤ y_hi := (abs_of_pos hy_pos).trans_le hy_le
  have hfb := rpow_sub_one_sub_alpha_div_cube_le (C := C) (α := α) (N := N) hC1 (by omega)
  have hsh_a : |shiftCoeff a 1 N| ≤ 8 * fgBracket C α N := by
    have h := abs_shiftCoeff_one_le (f := a) (B := 1) hC1 hN zero_le_one fun m hm2 hmN ↦ by
      simpa using ha m hm2 hmN
    rw [mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hfb (by norm_num))
  have ht1 := abs_mul_fg_le
    (abs_of_pos (mul_pos (by linarith : 0 < γ - 1) (by linarith : 0 < 2 - γ))).le
    hsh_a (mul_nonneg (by linarith) (by linarith))
  have ht2 := abs_mul_fg_le (abs_of_pos (by linarith : 0 < γ - 1)).le
    (abs_add_fg_le (abs_mul_fg_le hy_abs
      ((abs_anti_ne0_neN_le hα1 hC1 hN hM.le ha1 hω1 ha hω).trans
        (mul_le_mul_of_nonneg_left hfb (by positivity))) hy_hi.le)
      ((abs_shiftCoeff_one_le (f := cauchyProd2 a ω) hC1 hN hDq.le haω.2.2).trans
        (mul_le_mul_of_nonneg_left hfb (by positivity)))) (by linarith)
  have ht3 := abs_mul_fg_le (abs_of_pos h4pi_pos).le
    (abs_add_fg_le (abs_mul_fg_le hy_abs
      ((abs_triple_neN_le hα1 hC1 hN hM hDq hρ0 hρ1 ha1 hω1 hρ ha hω haω).trans
        (mul_le_mul_of_nonneg_left hfb (by positivity))) hy_hi.le)
      ((abs_shiftCoeff_one_le (f := cauchyProd3 ρ a ω) hC1 hN hDc.le hρaω).trans
        (mul_le_mul_of_nonneg_left hfb (by positivity)))) h4pi_pos.le
  have ht4 := abs_mul_fg_le (abs_of_pos two_pos).le
    (abs_add_fg_le (abs_mul_fg_le hy_abs
      ((abs_triple_neN_le hα1 hC1 hN hM hDq ha0 ha1 hω1 hω1 ha hω hω hωω).trans
        (mul_le_mul_of_nonneg_left hfb (by positivity))) hy_hi.le)
      ((abs_shiftCoeff_one_le (f := cauchyProd3 a ω ω) hC1 hN hDc.le haωω).trans
        (mul_le_mul_of_nonneg_left hfb (by positivity)))) zero_le_two
  rw [sonicRecIIQuadCubic]
  exact (abs_add_fg_le (abs_sub_fg_le (abs_add_fg_le ht1 ht2) ht3) ht4).trans_eq (by ring)

private lemma exists_sonicRecGII_extra_bound {γ y_lo y_hi M Dq Dtail G0 G1 DG : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy_lo : 0 < y_lo) (hy_lh : y_lo ≤ y_hi)
    (hM : 0 < M) (hDq : 0 < Dq) (hDtail : 0 ≤ Dtail)
    (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hDG : 0 ≤ DG) :
    ∃ BG_extra ≥ 0, ∀ {y_star α C : ℝ} {ω g : ℕ → ℝ} {N : ℕ} (tailVal : ℝ),
      y_star ∈ Set.Icc y_lo y_hi → 1 < α → α < 2 → max 2 (4 / y_lo) ≤ C → 3 ≤ N →
      |ω 0| ≤ M → |ω 1| ≤ M →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ω m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      |cauchyProd2 ω ω 1| ≤ Dq →
      (∀ l, 2 ≤ l → l ≤ N - 1 →
        |cauchyProd2 ω ω l| ≤ Dq * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) →
      |tailVal| ≤ Dtail * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) →
      |g 0| ≤ G0 → |g 1| ≤ G1 →
      (∀ j, 2 ≤ j → j ≤ N - 1 → |g j| ≤
        DG * (C ^ ((j : ℝ) - α) / (j : ℝ) ^ 3 + C ^ ((j : ℝ) - 2) / (j : ℝ) ^ 2)) →
      |((4 - 3 * γ - 3 * ω 0) / y_star) *
          ((-2 * y_star) * shiftCoeff (cauchyProd2 ω ω) 1 N - shiftCoeff (cauchyProd2 ω ω) 2 N -
            y_star ^ 2 *
              (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N),
                ω jk.1 * ω jk.2) +
            γ * tailVal) +
        ((4 - 3 * γ) / y_star) *
          (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ N),
            ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * g kj.2) -
        (3 / y_star) *
          (∑ l ∈ Finset.range (N + 1),
            ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
              ω l * ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * g kj.2)| ≤
        BG_extra * fgBracket C α N := by
  have hy_hi : 0 < y_hi := lt_of_lt_of_le hy_lo hy_lh
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  obtain ⟨M_u, hM_u_pos, h1_le_Mu, h8_le, hM_u_eq⟩ :
      ∃ M_u > 0, 1 ≤ M_u ∧ 8 / y_lo ^ 2 ≤ M_u ∧ M_u = max 1 (max (1 / y_lo) (8 / y_lo ^ 2)) :=
    ⟨_, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), le_max_left 1 _,
      (le_max_right (1 / y_lo) _).trans (le_max_right 1 _), rfl⟩
  obtain ⟨M_ωu, hM_ωu_pos, hM_le_ωu, hMu_le_ωu⟩ : ∃ M_ωu > 0, M ≤ M_ωu ∧ M_u ≤ M_ωu :=
    ⟨max M M_u, lt_max_of_lt_left hM, le_max_left M M_u, le_max_right M M_u⟩
  obtain ⟨D_ωu, hD_ωu, hquad_ωu⟩ := exists_quadratic_bootstrap_bound M_ωu hM_ωu_pos
  obtain ⟨Mv_ωu, hMv_nn, hMv_1, hMv_2, hMv_3⟩ : ∃ Mv_ωu ≥ 0,
      M_u * D_ωu ≤ Mv_ωu ∧ M_u * M ≤ Mv_ωu ∧ M_u * (16 * M_ωu + 32) ≤ Mv_ωu :=
    ⟨M_u * (D_ωu + M + (16 * M_ωu + 32)), by positivity, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨pre_ω0, hpre_nn, hpre_eq⟩ : ∃ pre_ω0 ≥ 0, pre_ω0 = ((4 - 3 * γ) + 3 * M) / y_lo :=
    ⟨_, div_nonneg (by linarith) hy_lo.le, rfl⟩
  refine ⟨pre_ω0 * (2 * y_hi * (8 * Dq) + 27 * Dq + y_hi ^ 2 * (16 * M + 32) + γ * Dtail) +
      ((4 - 3 * γ) / y_lo) * (M_u * (2 * G0 + 8 * G1 + 60 * DG)) +
      (3 / y_lo) * (Mv_ωu * (2 * G0 + 8 * G1 + 60 * DG)),
    add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (div_nonneg (by linarith) hy_lo.le) (by positivity))) (by positivity),
    fun {y_star α C ω g N} tailVal hy hα1 hα2 hC_geom hN hω0 hω1 hω hωω_1 hωω_tail hPtail
      hG0_bd hG1_bd hDG_bd ↦ ?_⟩
  have hy_pos : 0 < y_star := lt_of_lt_of_le hy_lo hy.1
  have hC1 : 1 < C := lt_of_lt_of_le one_lt_two ((le_max_left 2 _).trans hC_geom)
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  set u : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / y_star ^ k
  have hu_bd : |u 0| ≤ M_u ∧ |u 1| ≤ M_u ∧
      (∀ k : ℕ, 2 ≤ k → |u k| ≤ (8 / y_lo ^ 2) * (C ^ ((k : ℝ) - 2) / (k : ℝ) ^ 3)) ∧
      (∀ k : ℕ, 2 ≤ k → |u k| ≤ M_u * (C ^ ((k : ℝ) - α) / (k : ℝ) ^ 3)) := by
    rw [hM_u_eq]; exact abs_geom_bounds hy_lo hy.1 hα2 hC_geom
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hinv_N : C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 3 ≤ C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg (N : ℝ)])
  have huN : |u N| ≤
      M_u * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2 + C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) :=
    ((hu_bd.2.2.1 N (by omega)).trans
      (mul_le_mul h8_le hinv_N (by positivity) hM_u_pos.le)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hM_u_pos.le)
  have hsum_uG : |∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ N),
      ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * g kj.2| ≤
      (M_u * (2 * G0 + 8 * G1 + 60 * DG)) * fgBracket C α N := by
    change |∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ N), u kj.1 * g kj.2| ≤ _
    rw [double_u_sonicGCoeff_eq_sum_range u g N]
    exact abs_sum_seq_mul_sonicGCoeff_le hα1 hC1 hN hM_u_pos.le hG0 hG1 hDG
      hu_bd.2.1 (fun m hm2 _ ↦ hu_bd.2.2.2 m hm2) huN hG0_bd hG1_bd hDG_bd
  let u' : ℕ → ℝ := fun k ↦ u k / M_u
  have hu'0 : |u' 0| ≤ M_ωu :=
    (by rw [abs_div, abs_of_pos hM_u_pos, div_le_one hM_u_pos]; exact hu_bd.1 : |u' 0| ≤ 1).trans
      (h1_le_Mu.trans hMu_le_ωu)
  have hu'1 : |u' 1| ≤ M_ωu :=
    (by rw [abs_div, abs_of_pos hM_u_pos, div_le_one hM_u_pos]; exact hu_bd.2.1 : |u' 1| ≤ 1).trans
      (h1_le_Mu.trans hMu_le_ωu)
  have hu'_tail : ∀ m, 2 ≤ m → m ≤ N - 1 → |u' m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3 :=
    fun m hm2 _ ↦ by
      rw [abs_div, abs_of_pos hM_u_pos, div_le_iff₀ hM_u_pos]
      exact (hu_bd.2.2.2 m hm2).trans (by rw [mul_comm])
  have hωu' := hquad_ωu ω u' α C N hα1 hα2 hC1.le hN
    (hω0.trans hM_le_ωu) (hω1.trans hM_le_ωu) hu'0 hu'1 hω hu'_tail
  set w : ℕ → ℝ := fun m ↦
    ∑ lk ∈ (Finset.antidiagonal m).filter (fun lk ↦ lk.1 ≠ N), ω lk.1 * u lk.2
  have hw_eq : ∀ m, m ≤ N - 1 → w m = M_u * cauchyProd2 ω u' m := fun m hm ↦ by
    have hfilt : (Finset.antidiagonal m).filter (fun lk ↦ lk.1 ≠ N) = Finset.antidiagonal m :=
      Finset.filter_eq_self.mpr fun lk hlk ↦ by have := Finset.mem_antidiagonal.mp hlk; omega
    simp only [w, hfilt, cauchyProd2_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [u']; field_simp [hM_u_pos.ne']
  have hw1 : |w 1| ≤ Mv_ωu := by
    rw [hw_eq 1 (by omega), abs_mul, abs_of_pos hM_u_pos]
    exact (mul_le_mul_of_nonneg_left hωu'.2.1 hM_u_pos.le).trans hMv_1
  have hw_tail : ∀ m, 2 ≤ m → m ≤ N - 1 →
      |w m| ≤ Mv_ωu * (C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) := fun m hm2 hmN ↦ by
    rw [hw_eq m hmN, abs_mul, abs_of_pos hM_u_pos]
    have hstep := mul_le_mul_of_nonneg_left (hωu'.2.2 m hm2 hmN) hM_u_pos.le
    rw [← mul_assoc] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right hMv_1 (by positivity))
  have hwN : |w N| ≤
      Mv_ωu * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2 + C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
    have hsplit : (Finset.antidiagonal N).filter (fun lk ↦ lk.1 ≠ N) =
        insert (0, N) ((Finset.antidiagonal N).filter (fun lk ↦ lk.1 ≠ 0 ∧ lk.1 ≠ N)) := by
      ext ⟨l, k⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert, Prod.mk.injEq]
      omega
    have hwN_eq : w N = ω 0 * u N + M_u *
        ∑ lk ∈ (Finset.antidiagonal N).filter (fun lk ↦ lk.1 ≠ 0 ∧ lk.1 ≠ N),
          ω lk.1 * u' lk.2 := by
      dsimp only [w]; rw [hsplit, Finset.sum_insert (by simp), Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [u']; field_simp [hM_u_pos.ne']
    rw [hwN_eq, mul_add]
    have hp1 : |ω 0 * u N| ≤ Mv_ωu * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by
      rw [abs_mul]
      refine ((mul_le_mul hω0 (hu_bd.2.2.1 N (by omega)) (abs_nonneg _) hM.le).trans ?_).trans
        (mul_le_mul_of_nonneg_right hMv_2 (by positivity))
      rw [show M * ((8 / y_lo ^ 2) * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 3)) =
        ((8 / y_lo ^ 2) * M) * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 3) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h8_le hM.le) hinv_N
        (by positivity) (by positivity)
    have hp2 : |M_u * ∑ lk ∈ (Finset.antidiagonal N).filter (fun lk ↦ lk.1 ≠ 0 ∧ lk.1 ≠ N),
        ω lk.1 * u' lk.2| ≤ Mv_ωu * (C ^ ((N : ℝ) - 1 - α) / (N : ℝ) ^ 3) := by
      rw [abs_mul, abs_of_pos hM_u_pos]
      have hstep := mul_le_mul_of_nonneg_left (abs_anti_ne0_neN_le hα1 hC1 hN hM_ωu_pos.le
        (hω1.trans hM_le_ωu) hu'1 hω hu'_tail) hM_u_pos.le
      rw [← mul_assoc] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_right hMv_3 (by positivity))
    exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
  have hsum_ωuG : |∑ l ∈ Finset.range (N + 1),
      ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
        ω l * ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * g kj.2| ≤
      (Mv_ωu * (2 * G0 + 8 * G1 + 60 * DG)) * fgBracket C α N := by
    change |∑ l ∈ Finset.range (N + 1),
      ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
        ω l * u kj.1 * g kj.2| ≤ _
    rw [triple_u_sonicGCoeff_eq_sum_range ω u g N]
    exact abs_sum_seq_mul_sonicGCoeff_le (v := w) (g := g) hα1 hC1 hN hMv_nn hG0 hG1 hDG
      hw1 hw_tail hwN hG0_bd hG1_bd hDG_bd
  have hpre_le : |(4 - 3 * γ - 3 * ω 0) / y_star| ≤ pre_ω0 := by
    rw [hpre_eq, abs_div, abs_of_pos hy_pos]
    have htri := abs_sub (4 - 3 * γ) (3 * ω 0)
    rw [abs_of_pos (by linarith : 0 < 4 - 3 * γ), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      at htri
    exact div_le_div₀ (by linarith) (by linarith) hy_lo hy.1
  have hfb_cube := rpow_sub_one_sub_alpha_div_cube_le (C := C) (α := α) (N := N) hC1 (by omega)
  have hfb_sq := rpow_sub_two_div_sq_le (C := C) (α := α) (N := N) hC1
  have hsh1 := (abs_shiftCoeff_one_le (f := cauchyProd2 ω ω) hC1 hN hDq.le hωω_tail).trans
    (mul_le_mul_of_nonneg_left hfb_cube (by positivity))
  have hsh2 := (abs_shiftCoeff_two_le (f := cauchyProd2 ω ω) hα2 hC1 hN hDq.le hωω_1
    hωω_tail).trans (mul_le_mul_of_nonneg_left hfb_cube (by positivity))
  have hanti_ωω := (abs_anti_neN_le hα1 hC1 hN hM.le hω1 hω1 hω hω).trans
    (mul_le_mul_of_nonneg_left hfb_cube (by positivity))
  have hm2y : |-2 * y_star| ≤ 2 * y_hi := by
    rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hy_pos]; linarith [hy.2]
  have hysq : |y_star ^ 2| ≤ y_hi ^ 2 :=
    (abs_sq y_star).trans_le (pow_le_pow_left₀ hy_pos.le hy.2 2)
  have htl := hPtail.trans (mul_le_mul_of_nonneg_left hfb_sq hDtail)
  have hp1 := abs_mul_fg_le hpre_le (abs_add_fg_le (abs_sub_fg_le (abs_sub_fg_le
    (abs_mul_fg_le hm2y hsh1 (by positivity)) hsh2) (abs_mul_fg_le hysq hanti_ωω (sq_nonneg _)))
    (abs_mul_fg_le (abs_of_pos hγ_pos).le htl hγ_pos.le)) hpre_nn
  have hp2 := abs_mul_fg_le ((abs_of_pos (div_pos (show 0 < 4 - 3 * γ by linarith) hy_pos)).trans_le
    (div_le_div_of_nonneg_left (by linarith) hy_lo hy.1)) hsum_uG
    (div_nonneg (by linarith) hy_lo.le)
  have hp3 := abs_mul_fg_le ((abs_of_pos (div_pos (show (0 : ℝ) < 3 by norm_num) hy_pos)).trans_le
    (div_le_div_of_nonneg_left (by norm_num) hy_lo hy.1)) hsum_ωuG (by positivity)
  exact (abs_sub_fg_le (abs_add_fg_le hp1 hp2) hp3).trans_eq (by ring)

private lemma exists_sonicRecFG_bound_box {γ y_lo y_hi M : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy_lo : 0 < y_lo) (hy_lh : y_lo ≤ y_hi) (hM : 0 < M) :
    ∃ C_star > 1, ∃ β > 0, ∀ {y_star α C : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ},
      y_star ∈ Set.Icc y_lo y_hi → 1 < α → α < 2 → C_star ≤ C → 3 ≤ N →
      0 < ρ 0 → (ρ 0)⁻¹ ≤ M → ρ 0 ≤ M → |ω 0| ≤ M → |ρ 1| ≤ M → |ω 1| ≤ M →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ω m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      |sonicRecF γ y_star ρ ω N| ≤ β * fgBracket C α N ∧
      |sonicRecG γ y_star ρ ω N| ≤ β * fgBracket C α N := by
  have hy_hi : 0 < y_hi := lt_of_lt_of_le hy_lo hy_lh
  obtain ⟨Dq, hDq, hquad⟩ := exists_quadratic_bootstrap_bound M hM
  obtain ⟨Dc, hDc, hcubic⟩ := exists_cubic_bootstrap_bound M hM
  obtain ⟨Dfdb, hDfdb, hfdb⟩ := exists_faaDiBrunoP_bound_repaired M γ hM hγ1 hγ2
  obtain ⟨Dtail, hDtail_nn, htail_bd⟩ := exists_faaDiBrunoPTail_bound_M hγ1 hγ2 hM
  obtain ⟨G0, hG0_nn, G1, hG1_nn, DG, hDG_nn, hG_bds⟩ :=
    exists_sonicGCoeff_bounds hγ1 hy_hi hM hDq hDfdb.le
  obtain ⟨BI, hBI_nn, hI_bd⟩ := exists_sonicRecI_common_bound hγ1 hy_hi hM hDq hDG_nn hDtail_nn
  obtain ⟨BII, hBII_nn, hII_bd⟩ := exists_sonicRecIIQuadCubic_bound hγ1 hγ2 hy_hi hM hDq hDc
  obtain ⟨BG_extra, hBG_nn, hGextra_bd⟩ :=
    exists_sonicRecGII_extra_bound hγ1 hγ2 hy_lo hy_lh hM hDq hDtail_nn hG0_nn hG1_nn hDG_nn
  obtain ⟨C_star, hC_star1, hC_geom0, hC_tail0⟩ : ∃ C_star > 1, max 2 (4 / y_lo) ≤ C_star ∧
      combThreshold (3 / 2) * max 1 M * M / halfBinomLowerConst ≤ C_star :=
    ⟨max (max 2 (4 / y_lo)) (combThreshold (3 / 2) * max 1 M * M / halfBinomLowerConst),
      lt_of_lt_of_le one_lt_two ((le_max_left 2 _).trans (le_max_left _ _)),
      le_max_left _ _, le_max_right _ _⟩
  refine ⟨C_star, hC_star1, BI + BII + BG_extra + 1, by linarith,
    fun {y_star α C ρ ω N} hy hα1 hα2 hC hN hρ0 hρ0_inv hρ0_le hω0 hρ1 hω1 hρ hω ↦ ?_⟩
  have hy_pos : 0 < y_star := lt_of_lt_of_le hy_lo hy.1
  have hC1 : 1 < C := lt_of_lt_of_le hC_star1 hC
  have hρ0_abs : |ρ 0| ≤ M := (abs_of_pos hρ0).symm ▸ hρ0_le
  have hC_tail : combThreshold (3 / 2) * max 1 M * M / halfBinomLowerConst ≤ C := hC_tail0.trans hC
  have hC_fdb : combThreshold (3 / 2) * max 1 M / (halfBinomLowerConst * ρ 0) ≤ C := by
    refine le_trans ?_ hC_tail
    have hcomb_pos : 0 < combThreshold (3 / 2) :=
      zero_lt_one.trans (one_lt_combThreshold (by norm_num))
    have hhb_pos := halfBinomLowerConst_pos
    calc combThreshold (3 / 2) * max 1 M / (halfBinomLowerConst * ρ 0)
        = (combThreshold (3 / 2) * max 1 M) * (ρ 0)⁻¹ / halfBinomLowerConst := by
          rw [div_eq_mul_inv, mul_inv, mul_comm (halfBinomLowerConst⁻¹)]; ring
      _ ≤ combThreshold (3 / 2) * max 1 M * M / halfBinomLowerConst :=
          (by gcongr : _ ≤ (combThreshold (3 / 2) * max 1 M) * M / _).trans_eq (by ring)
  have hωω := hquad ω ω α C N hα1 hα2 hC1.le hN hω0 hω1 hω0 hω1 hω hω
  have hρω := hquad ρ ω α C N hα1 hα2 hC1.le hN hρ0_abs hρ1 hω0 hω1 hρ hω
  have hρρω := hcubic ρ ρ ω α C N hα1 hα2 hC1.le hN hρ0_abs hρ1 hρ0_abs hρ1 hω0 hω1 hρ hρ hω
  have hρωω := hcubic ρ ω ω α C N hα1 hα2 hC1.le hN hρ0_abs hρ1 hω0 hω1 hω0 hω1 hρ hω hω
  have hωωω := hcubic ω ω ω α C N hα1 hα2 hC1.le hN hω0 hω1 hω0 hω1 hω0 hω1 hω hω hω
  have hP := hfdb ρ α C N hα1 hα2 hC1 hN hρ0 hρ0_inv hρ0_le hρ1 hC_fdb hρ
  have hPtail := htail_bd hα1 hC1 hN hρ0 hρ0_inv hρ1 hC_tail hρ
  have hGbd := hG_bds hy_pos hy.2 hα2 hC1 hN hρ0 hρ0_le hω0 hωω.1 hωω.2.1 hωω.2.2 hP.1 hP.2
  have hFI : |sonicRecFI γ y_star ρ ω N| ≤ BI * fgBracket C α N := by
    rw [sonicRecFI_def]
    exact hI_bd _ hy_pos hy.2 hα1 hα2 hC1 hN hρ1 hω1 hρ hω hωω.2.1 hωω.2.2 hGbd.2.2 hPtail
  have hFII : |sonicRecFII γ y_star ρ ω N| ≤ BII * fgBracket C α N :=
    hII_bd hy_pos hy.2 hα1 hC1 hN hρ1 hρ0_abs hρ1 hρ0_abs hω1 hρ hρ hω hρω hωω hρρω.2.2 hρωω.2.2
  have hGI : |sonicRecGI γ y_star ρ ω N| ≤ BI * fgBracket C α N := by
    rw [show sonicRecGI γ y_star ρ ω N =
        -ω 1 * y_star ^ 2 *
          (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N),
            ω jk.1 * ω jk.2) -
        ω 1 * (2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N +
          shiftCoeff (cauchyProd2 ω ω) 2 N) +
        (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
          ((kj.1 : ℝ) + 1) * ω (kj.1 + 1) * sonicGCoeff γ y_star ρ ω kj.2) +
        γ * ω 1 * faaDiBrunoPTail γ ρ N by rw [sonicRecGI_def]; ring]
    exact hI_bd _ hy_pos hy.2 hα1 hα2 hC1 hN hω1 hω1 hω hω hωω.2.1 hωω.2.2 hGbd.2.2 hPtail
  have hGII : |sonicRecGII γ y_star ρ ω N| ≤ (BG_extra + BII) * fgBracket C α N := by
    rw [sonicRecGII_decomp]
    exact abs_sub_fg_le
      (hGextra_bd _ hy hα1 hα2 (hC_geom0.trans hC) hN hω0 hω1 hω
        hωω.2.1 hωω.2.2 hPtail hGbd.1 hGbd.2.1 hGbd.2.2)
      (hII_bd hy_pos hy.2 hα1 hC1 hN hω1 hρ0_abs hρ1 hω0 hω1 hω hρ hω hωω hωω hρωω.2.2 hωωω.2.2)
  have hfb_nn := fgBracket_nonneg (α := α) (N := N) (zero_lt_one.trans hC1).le
  exact ⟨sonicRecF_def γ y_star ρ ω N ▸ (abs_sub_fg_le hFII hFI).trans
      (mul_le_mul_of_nonneg_right (by linarith) hfb_nn),
    sonicRecG_def γ y_star ρ ω N ▸ (abs_sub_fg_le hGII hGI).trans
      (mul_le_mul_of_nonneg_right (by linarith) hfb_nn)⟩

/-- Source-term bootstrap estimate for $\mathcal{F}_N$ and $\mathcal{G}_N$:
for $\gamma \in (1, \frac{4}{3})$, $y_* > 0$, and initial bound $M > 0$, there exist $C_* > 1$ and
$\beta > 0$ such that for every $\alpha \in (1, 2)$, $C \ge C_*$, $N \ge 3$, and sequences
$(\rho, \omega)$ with $\rho_0 > 0$, $\rho_0^{-1}, \rho_0, |\omega_0|, |\rho_1|, |\omega_1| \le M$,
and $|\rho_m|, |\omega_m| \le C^{m - \alpha} / m^3$ for $2 \le m \le N - 1$, both $|\mathcal{F}_N|$
and $|\mathcal{G}_N|$ are bounded by
$\beta \frac{C^{N - \alpha}}{N^2} (C^{1 - \alpha} + C^{\alpha - 2} + (CN)^{-1})$. -/
theorem exists_sonicRecFG_bound {γ y_star M : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy : 0 < y_star) (hM : 0 < M) :
    ∃ C_star > 1, ∃ β > 0, ∀ {α C : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ},
      1 < α → α < 2 → C_star ≤ C → 3 ≤ N →
      0 < ρ 0 → (ρ 0)⁻¹ ≤ M → ρ 0 ≤ M → |ω 0| ≤ M → |ρ 1| ≤ M → |ω 1| ≤ M →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ω m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      |sonicRecF γ y_star ρ ω N| ≤ β * (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 2) *
          (1 / C ^ (α - 1) + 1 / C ^ (2 - α) + 1 / (C * (N : ℝ))) ∧
      |sonicRecG γ y_star ρ ω N| ≤ β * (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 2) *
          (1 / C ^ (α - 1) + 1 / C ^ (2 - α) + 1 / (C * (N : ℝ))) := by
  obtain ⟨C_star, hC_star, β, hβ, hbox⟩ := exists_sonicRecFG_bound_box hγ1 hγ2 hy (le_refl _) hM
  refine ⟨C_star, hC_star, β, hβ, fun hα1 hα2 hC hN hρ0 hρ0_inv hρ0_le hω0 hρ1 hω1 hρ hω ↦ ?_⟩
  rcases hbox ⟨le_rfl, le_rfl⟩ hα1 hα2 hC hN hρ0 hρ0_inv hρ0_le hω0 hρ1 hω1 hρ hω with ⟨hF, hG⟩
  simpa only [fgBracket, mul_assoc] using And.intro hF hG

/-- Uniform bound $M(\gamma) > 0$ on $\rho_0^{-1}, \rho_0, |\omega_0|, |\rho_1|, |\omega_1|$ across
$y_* \in [y_f(\gamma), y_F(\gamma)]$ for the LPH branch. -/
theorem exists_lphCoeff_initial_bound {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ M > 0, ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      0 < sonicRho0 γ y_star ∧ (sonicRho0 γ y_star)⁻¹ ≤ M ∧ sonicRho0 γ y_star ≤ M ∧
      |sonicOmega0 γ y_star| ≤ M ∧ |lphRho1 γ y_star| ≤ M ∧ |lphOmega1 γ y_star| ≤ M := by
  set K := Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)
  set env : ℝ → ℝ := fun y ↦ (sonicRho0 γ y)⁻¹ + sonicRho0 γ y + |sonicOmega0 γ y| +
    |lphRho1 γ y| + |lphOmega1 γ y|
  have hρc := sonicRho0_continuousOn hγ1 hγ2
  have hcont : ContinuousOn env K :=
    ((((hρc.inv₀ fun y hy ↦ (sonicRho0_pos hγ1 hγ2 hy).ne').add hρc).add
      (sonicOmega0_continuousOn hγ1 hγ2).abs).add (lphRho1_continuousOn hγ1 hγ2).abs).add
      (lphOmega1_continuousOn hγ1 hγ2).abs
  obtain ⟨y_max, hy_max, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le) hcont
  have hpos0 := sonicRho0_pos hγ1 hγ2 hy_max
  refine ⟨env y_max + 1, by have : 0 ≤ env y_max := by simp only [env]; positivity
                            linarith, fun y_star hy ↦ ?_⟩
  have hpos := sonicRho0_pos hγ1 hγ2 hy
  have hinv_pos : 0 < (sonicRho0 γ y_star)⁻¹ := inv_pos.mpr hpos
  have henv_le : env y_star ≤ env y_max + 1 := by linarith [isMaxOn_iff.mp hmax y_star hy]
  simp only [env] at henv_le
  exact ⟨hpos,
    by linarith [abs_nonneg (sonicOmega0 γ y_star), abs_nonneg (lphRho1 γ y_star),
      abs_nonneg (lphOmega1 γ y_star)],
    by linarith [abs_nonneg (sonicOmega0 γ y_star), abs_nonneg (lphRho1 γ y_star),
      abs_nonneg (lphOmega1 γ y_star)],
    by linarith [abs_nonneg (lphRho1 γ y_star), abs_nonneg (lphOmega1 γ y_star)],
    by linarith [abs_nonneg (sonicOmega0 γ y_star), abs_nonneg (lphOmega1 γ y_star)],
    by linarith [abs_nonneg (sonicOmega0 γ y_star), abs_nonneg (lphRho1 γ y_star)]⟩

/-- Uniform-in-$y_* \in [y_f(\gamma), y_F(\gamma)]$ source-term bootstrap bound for sequences
sharing the LPH zeroth- and first-order sonic data, with $C_* > 1$ and $\beta > 0$ depending only
on $\gamma$. -/
theorem exists_sonicRecFG_bound_uniform {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ C_star > 1, ∃ β > 0,
      ∀ {y_star α C : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ},
        y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) →
        1 < α → α < 2 → C_star ≤ C → 3 ≤ N →
        ρ 0 = sonicRho0 γ y_star → ω 0 = sonicOmega0 γ y_star →
        ρ 1 = lphRho1 γ y_star → ω 1 = lphOmega1 γ y_star →
        (∀ m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
        (∀ m, 2 ≤ m → m ≤ N - 1 → |ω m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
        |sonicRecF γ y_star ρ ω N| ≤
          β * (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 2) *
            (1 / C ^ (α - 1) + 1 / C ^ (2 - α) + 1 / (C * (N : ℝ))) ∧
        |sonicRecG γ y_star ρ ω N| ≤
          β * (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 2) *
            (1 / C ^ (α - 1) + 1 / C ^ (2 - α) + 1 / (C * (N : ℝ))) := by
  obtain ⟨M, hM, hinit⟩ := exists_lphCoeff_initial_bound hγ1 hγ2
  obtain ⟨C_star, hC_star, β, hβ, hbox⟩ := exists_sonicRecFG_bound_box hγ1 hγ2
    (farFieldSonicPoint_pos hγ1 hγ2) (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le hM
  refine ⟨C_star, hC_star, β, hβ,
    fun hy hα1 hα2 hC hN hρ0_eq hω0_eq hρ1_eq hω1_eq hρ hω ↦ ?_⟩
  rcases hinit _ hy with ⟨h0, h1, h2, h3, h4, h5⟩
  rcases hbox hy hα1 hα2 hC hN (hρ0_eq ▸ h0) (hρ0_eq ▸ h1) (hρ0_eq ▸ h2)
    (hω0_eq ▸ h3) (hρ1_eq ▸ h4) (hω1_eq ▸ h5) hρ hω with ⟨hF, hG⟩
  simpa only [fgBracket, mul_assoc] using And.intro hF hG

/-- Inductive coefficient growth bound for the LPH formal Taylor series:
for $\gamma \in (1, \frac{4}{3})$ and $\alpha \in (1, 2)$, there exists $C > 1$ (depending only on
$\gamma$ and $\alpha$) such that for every $y_* \in [y_f(\gamma), y_F(\gamma)]$ and every $N \ge 2$,
$|\rho_N(\gamma, y_*)| \le C^{N - \alpha} / N^3$ and
$|\omega_N(\gamma, y_*)| \le C^{N - \alpha} / N^3$. -/
theorem exists_lphCoeff_induction_bound {γ α : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C > 1, ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ), ∀ N : ℕ, 2 ≤ N →
      |lphRhoCoeff γ y_star N| ≤ C ^ ((N : ℝ) - α) / (N : ℝ) ^ 3 ∧
      |lphOmegaCoeff γ y_star N| ≤ C ^ ((N : ℝ) - α) / (N : ℝ) ^ 3 := by
  obtain ⟨C_star, hC_star, β, hβ, hFG⟩ := exists_sonicRecFG_bound_uniform hγ1 hγ2
  obtain ⟨β₀, hβ₀, hinv⟩ := exists_sonicMatrixA_inv_bounds hγ1 hγ2
  set K := Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)
  set env2 : ℝ → ℝ := fun y ↦ |lphRhoCoeff γ y 2| + |lphOmegaCoeff γ y 2|
  obtain ⟨y_max, _, hmax2⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le)
    ((continuousOn_lphRhoCoeff hγ1 hγ2 2).abs.add (continuousOn_lphOmegaCoeff hγ1 hγ2 2).abs)
  obtain ⟨M₂, hM₂_pos, hM₂_ge⟩ : ∃ M₂ > 0, env2 y_max ≤ M₂ :=
    ⟨max 1 (env2 y_max), lt_of_lt_of_le zero_lt_one (le_max_left 1 _), le_max_right 1 _⟩
  obtain ⟨K_prod, hK_pos, hK_ge6⟩ : ∃ K_prod > 0, 6 * β₀ * β ≤ K_prod :=
    ⟨max 1 (6 * β₀ * β), lt_of_lt_of_le zero_lt_one (le_max_left 1 _), le_max_right 1 _⟩
  obtain ⟨C, hC_star_le, hC_base, hC_K, hC_K1, hC_K2⟩ :
      ∃ C : ℝ, C_star ≤ C ∧ (8 * M₂) ^ (1 / (2 - α)) ≤ C ∧ K_prod ≤ C ∧
        K_prod ^ (1 / (α - 1)) ≤ C ∧ K_prod ^ (1 / (2 - α)) ≤ C :=
    ⟨max (max C_star ((8 * M₂) ^ (1 / (2 - α))))
        (max K_prod (max (K_prod ^ (1 / (α - 1))) (K_prod ^ (1 / (2 - α))))),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hC1 : 1 < C := lt_of_lt_of_le hC_star hC_star_le
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  refine ⟨C, hC1, fun y_star hy N hN ↦ Nat.strong_induction_on N (fun n ih hn2 ↦ ?_) hN⟩
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have henv_le : env2 y_star ≤ M₂ := (isMaxOn_iff.mp hmax2 y_star hy).trans hM₂_ge
    have h8M_le : 8 * M₂ ≤ C ^ ((2 : ℝ) - α) := by
      rw [show 8 * M₂ = ((8 * M₂) ^ (1 / (2 - α))) ^ (2 - α) by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]]
      exact Real.rpow_le_rpow (by positivity) hC_base (by linarith)
    have htarget : M₂ ≤ C ^ (((2 : ℕ) : ℝ) - α) / ((2 : ℕ) : ℝ) ^ 3 := by
      rw [Nat.cast_ofNat]; linarith
    simp only [env2] at henv_le
    exact ⟨(by linarith [abs_nonneg (lphOmegaCoeff γ y_star 2)] :
        |lphRhoCoeff γ y_star 2| ≤ M₂).trans htarget,
      (by linarith [abs_nonneg (lphRhoCoeff γ y_star 2)] :
        |lphOmegaCoeff γ y_star 2| ≤ M₂).trans htarget⟩
  · rcases hFG hy hα1 hα2 hC_star_le hn3 (lphRhoCoeff_zero γ y_star)
        (lphOmegaCoeff_zero γ y_star) (lphRhoCoeff_one γ y_star) (lphOmegaCoeff_one γ y_star)
        (fun m hm2 _ ↦ (ih m (by omega) hm2).1) (fun m hm2 _ ↦ (ih m (by omega) hm2).2)
      with ⟨hF_bd, hG_bd⟩
    rcases hinv y_star hy n (by omega) _ _ _ _
        (sonicMatrixA_mulVec_lphCoeff hγ1 hγ2 hy (by omega : 2 ≤ n)) with ⟨hρ_inv, hω_inv⟩
    set S : ℝ := 1 / C ^ (α - 1) + 1 / C ^ (2 - α) + 1 / (C * (n : ℝ))
    have h1_le : 1 / C ^ (α - 1) ≤ 1 / K_prod :=
      one_div_le_one_div_of_le hK_pos
        ((show K_prod = (K_prod ^ (1 / (α - 1))) ^ (α - 1) by
          rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]) ▸
          Real.rpow_le_rpow (by positivity) hC_K1 (by linarith))
    have h2_le : 1 / C ^ (2 - α) ≤ 1 / K_prod :=
      one_div_le_one_div_of_le hK_pos
        ((show K_prod = (K_prod ^ (1 / (2 - α))) ^ (2 - α) by
          rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]) ▸
          Real.rpow_le_rpow (by positivity) hC_K2 (by linarith))
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < n := by linarith
    have h3_le : 1 / (C * (n : ℝ)) ≤ 1 / K_prod := one_div_le_one_div_of_le hK_pos (by nlinarith)
    have hsmall : 2 * β₀ * β * S ≤ 1 := by
      have hS3 : S ≤ 3 / (6 * β₀ * β) :=
        ((add_le_add (add_le_add h1_le h2_le) h3_le).trans_eq (by ring)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hK_ge6)
      exact (mul_le_mul_of_nonneg_left hS3 (by positivity)).trans_eq
        (by field_simp [hβ₀.ne', hβ.ne']; ring)
    set B : ℝ := β * (C ^ ((n : ℝ) - α) / (n : ℝ) ^ 2) * S
    have hdiv_le_B : ∀ x : ℝ, x ≤ B → x / (n : ℝ) ≤ B := fun x hx ↦
      (div_le_iff₀ hn_pos).mpr (hx.trans (by have : 0 ≤ B := by dsimp [B, S]; positivity
                                             nlinarith))
    have hcomb : (β₀ / (n : ℝ)) * (B + B) ≤ C ^ ((n : ℝ) - α) / (n : ℝ) ^ 3 := by
      rw [show (β₀ / (n : ℝ)) * (B + B) =
          (2 * β₀ * β * S) * (C ^ ((n : ℝ) - α) / (n : ℝ) ^ 3) by
        dsimp [B]; field_simp [hn_pos.ne']; ring]
      exact (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans_eq (one_mul _)
    exact ⟨(hρ_inv.trans (mul_le_mul_of_nonneg_left
        (add_le_add hF_bd (hdiv_le_B _ hG_bd)) (by positivity))).trans hcomb,
      (hω_inv.trans (mul_le_mul_of_nonneg_left
        (add_le_add hG_bd (hdiv_le_B _ hF_bd)) (by positivity))).trans hcomb⟩

/-- Concrete non-vacuity witness for `exists_lphCoeff_induction_bound` at $\gamma = 7/6$ and
$\alpha = 3/2$. -/
theorem witness_lphCoeff_induction_bound :
    ∃ C > 1,
      ∀ y_star ∈ Set.Icc (farFieldSonicPoint (7 / 6)) (friedmanSonicPoint (7 / 6)),
        ∀ N : ℕ, 2 ≤ N →
          |lphRhoCoeff (7 / 6) y_star N| ≤ C ^ ((N : ℝ) - (3 / 2 : ℝ)) / (N : ℝ) ^ 3 ∧
          |lphOmegaCoeff (7 / 6) y_star N| ≤ C ^ ((N : ℝ) - (3 / 2 : ℝ)) / (N : ℝ) ^ 3 :=
  exists_lphCoeff_induction_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end SourceAndInductionBounds

end Papers.arxiv_2107_12056

end
