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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_12056.CombinatorialLemmas
public import Papers.arxiv_2107_12056.CombinatorialBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Binomial

/-!
# Quadratic/Cubic Bootstrap Convolution Bounds and Faà di Bruno Tail Bounds

This module completes the Appendix B bootstrap estimates of
`arXiv:2107.12056v1`:
- Quadratic and cubic Cauchy-product bootstrap bounds (`\label{eq:quadratic}`, `\label{eq:cubic}`):
  under $|a_0|, |a_1|, |b_0|, |b_1|, |c_0|, |c_1| \le M$ and
  $|a_m|, |b_m|, |c_m| \le C^{m-\alpha}/m^3$ for $2 \le m \le N - 1$ ($\alpha \in (1, 2)$,
  $C \ge 1$), both $|(a b)_l|$ and $|(a b c)_l|$ are bounded by $D$ for $l \in \{0, 1\}$ and by
  $D C^{l - \alpha} / l^3$ for $2 \le l \le N - 1$, with $D > 0$ depending only on $M$.
- Faà di Bruno tail bound (`\label{largeC}`, `\label{faaRl}`, `\label{eq:Pell2}`):
  sharp repaired theorems under $C \ge L_0(3/2)\max(1, |\rho_1|)/(c_1 \rho_0)$ and
  $C \ge L_0(3/2) \max(1, M)/(c_1 \rho_0)$, the valid $|\rho_1| \le 1$ specialization under
  $C \ge L_0(3/2)/(c_1 \rho_0)$, and the compiling counterexample
  `faaDiBrunoPTail_counterexample_rho1_gt_one` refuting the unadjusted claim for general
  $|\rho_1| \le M$.

## Main declarations

- `exists_quadratic_bootstrap_bound`, `quadratic_sum_bootstrap_bound`:
  quadratic Cauchy-product bootstrap estimates (`\label{eq:quadratic}`).
- `exists_cubic_bootstrap_bound`, `cubic_sum_bootstrap_bound`:
  cubic Cauchy-product bootstrap estimates (`\label{eq:cubic}`).
- `abs_faaDiBrunoPTail_le_repaired`,
  `abs_faaDiBrunoPTail_le_of_rho1_le_one`,
  `exists_faaDiBrunoP_bound_repaired`: repaired Faà di Bruno tail and full $P_l$
  bootstrap bounds (`\label{largeC}`, `\label{faaRl}`, `\label{eq:Pell2}`).
- `faaDiBrunoPTail_counterexample_rho1_gt_one`: compiling counterexample when
  $|\rho_1| > 1$ under the unadjusted threshold $C > L_0(3/2) / (c_1 \rho_0)$.

## Source correspondence

Corresponds to `arXiv:2107.12056v1` Appendix B (Lemma B.4 and Lemma B.5).

## Formalization notes

In Appendix B (Lemma B.5), the proof bounds $|\rho_1|^{\lambda_1}$ by $(1 / 1^3)^{\lambda_1} = 1$
even though the standing hypothesis assumes $|\rho_1| \le M$ rather than $|\rho_1| \le 1$. When
$M > C > L_0(3/2)/(c_1 \rho_0)$ with $\rho_0 = 1$, $\rho_1 = M$, and $\rho_k = 0$ for $k \ge 2$,
$|P_{N,2}| = |\binom{\gamma-1}{N}| M^N$ grows exponentially faster than $D C^{N-2}/N^2$ as
$N \to \infty$. We prove both the repaired bounds and the explicit counterexample.
-/

@[expose] public section

noncomputable section

open Real

namespace Papers.arxiv_2107_12056

/-! ### 1. Quadratic and Cubic Bootstrap Convolution Bounds (`\label{eq:quadratic}`,
`\label{eq:cubic}`) -/

section BootstrapConvolutions

private lemma abs_cauchyProd2_le_of_bootstrap {a b : ℕ → ℝ} {α M C : ℝ} {N : ℕ}
    (hα1 : 1 < α) (hα2 : α < 2) (hM : 0 < M) (hC : 1 ≤ C)
    (ha0 : |a 0| ≤ M) (ha1 : |a 1| ≤ M) (hb0 : |b 0| ≤ M) (hb1 : |b 1| ≤ M)
    (ha : ∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)
    (hb : ∀ m, 2 ≤ m → m ≤ N - 1 → |b m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) :
    (|cauchyProd2 a b 0| ≤ M ^ 2) ∧
    (|cauchyProd2 a b 1| ≤ 2 * M ^ 2) ∧
    (∀ l, 2 ≤ l → l ≤ N - 1 →
      |cauchyProd2 a b l| ≤
        (18 * M + 16 * M ^ 2 + 32) * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cauchyProd2_zero, abs_mul, sq]
    exact mul_le_mul ha0 hb0 (abs_nonneg _) hM.le
  · rw [cauchyProd2_one]
    calc
      |a 0 * b 1 + a 1 * b 0| ≤ |a 0 * b 1| + |a 1 * b 0| := abs_add_le _ _
      _ = |a 0| * |b 1| + |a 1| * |b 0| := by rw [abs_mul, abs_mul]
      _ ≤ M * M + M * M := add_le_add (mul_le_mul ha0 hb1 (abs_nonneg _) hM.le)
          (mul_le_mul ha1 hb0 (abs_nonneg _) hM.le)
      _ = 2 * M ^ 2 := by ring
  · intro l hl hlN
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
    have hCl_ge1 : 1 ≤ C ^ ((l : ℝ) - α) := by
      apply Real.one_le_rpow hC
      have hl_real : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    rcases eq_or_lt_of_le hl with rfl | hl3
    · rw [cauchyProd2_two]
      have ha2 : |a 2| ≤ C ^ ((2 : ℝ) - α) / (2 : ℝ) ^ 3 := ha 2 le_rfl hlN
      have hb2 : |b 2| ≤ C ^ ((2 : ℝ) - α) / (2 : ℝ) ^ 3 := hb 2 le_rfl hlN
      have hterm1 : |a 0 * b 2| ≤ M * (C ^ ((2 : ℝ) - α) / (2 : ℝ) ^ 3) := by
        rw [abs_mul]; exact mul_le_mul ha0 hb2 (abs_nonneg _) hM.le
      have hterm2 : |a 1 * b 1| ≤ M ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul ha1 hb1 (abs_nonneg _) hM.le
      have hterm3 : |a 2 * b 0| ≤ M * (C ^ ((2 : ℝ) - α) / (2 : ℝ) ^ 3) := by
        rw [abs_mul, mul_comm M]; exact mul_le_mul ha2 hb0 (abs_nonneg _) (by positivity)
      have hmid : M ^ 2 ≤ (8 * M ^ 2) * (C ^ ((2 : ℝ) - α) / (2 : ℝ) ^ 3) := by
        calc
          M ^ 2 = M ^ 2 * 1 := (mul_one _).symm
          _ ≤ M ^ 2 * C ^ ((2 : ℝ) - α) := mul_le_mul_of_nonneg_left hCl_ge1 (sq_nonneg _)
          _ = (8 * M ^ 2) * (C ^ ((2 : ℝ) - α) / (2 : ℝ) ^ 3) := by ring
      calc
        |a 0 * b 2 + a 1 * b 1 + a 2 * b 0|
          ≤ |a 0 * b 2 + a 1 * b 1| + |a 2 * b 0| := abs_add_le _ _
        _ ≤ |a 0 * b 2| + |a 1 * b 1| + |a 2 * b 0| := by
            gcongr; exact abs_add_le _ _
        _ ≤ (2 * M + 8 * M ^ 2) * (C ^ ((2 : ℝ) - α) / (2 : ℝ) ^ 3) := by
            linarith
        _ ≤ (18 * M + 16 * M ^ 2 + 32) * (C ^ ((2 : ℝ) - α) / (2 : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [sq_nonneg M, hM.le]
    · have hl_ge3 : 3 ≤ l := hl3
      rw [cauchyProd2_eq_sum_range]
      have hsplit1 :
          (∑ k ∈ Finset.range (l + 1), a k * b (l - k)) =
            (∑ k ∈ Finset.range l, a k * b (l - k)) + a l * b 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self]
      have hsplit2 :
          (∑ k ∈ Finset.range l, a k * b (l - k)) =
            (∑ k ∈ Finset.range (l - 1), a k * b (l - k)) + a (l - 1) * b 1 := by
        have hl_eq : l = (l - 1) + 1 := by omega
        nth_rw 1 [hl_eq]
        rw [Finset.sum_range_succ, show l - (l - 1) = 1 by omega]
      have hsplit3 :
          (∑ k ∈ Finset.range (l - 1), a k * b (l - k)) =
            a 0 * b l + a 1 * b (l - 1) +
              ∑ k ∈ Finset.Icc 2 (l - 2), a k * b (l - k) := by
        have hrange_eq : Finset.range (l - 1) =
            insert 0 (insert 1 (Finset.Icc 2 (l - 2))) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hrange_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [tsub_zero]
        ring
      have htri : |∑ k ∈ Finset.range (l + 1), a k * b (l - k)| ≤
          |a 0| * |b l| + |a l| * |b 0| + |a 1| * |b (l - 1)| + |a (l - 1)| * |b 1| +
            ∑ k ∈ Finset.Icc 2 (l - 2), |a k| * |b (l - k)| := by
        rw [hsplit1, hsplit2, hsplit3]
        have h1 := abs_add_le (a 0 * b l + a 1 * b (l - 1) +
            ∑ k ∈ Finset.Icc 2 (l - 2), a k * b (l - k) + a (l - 1) * b 1) (a l * b 0)
        have h2 := abs_add_le (a 0 * b l + a 1 * b (l - 1) +
            ∑ k ∈ Finset.Icc 2 (l - 2), a k * b (l - k)) (a (l - 1) * b 1)
        have h3 := abs_add_le (a 0 * b l + a 1 * b (l - 1))
            (∑ k ∈ Finset.Icc 2 (l - 2), a k * b (l - k))
        have h4 := abs_add_le (a 0 * b l) (a 1 * b (l - 1))
        have hsum : |∑ k ∈ Finset.Icc 2 (l - 2), a k * b (l - k)| ≤
            ∑ k ∈ Finset.Icc 2 (l - 2), |a k| * |b (l - k)| := by
          simpa [abs_mul] using
            (Finset.abs_sum_le_sum_abs (fun k ↦ a k * b (l - k)) (Finset.Icc 2 (l - 2)))
        rw [abs_mul] at h1 h2
        rw [abs_mul, abs_mul] at h4
        linarith
      have hbl := hb l (by omega) hlN
      have hal := ha l (by omega) hlN
      have hb_sub1 := hb (l - 1) (by omega) (by omega)
      have ha_sub1 := ha (l - 1) (by omega) (by omega)
      have hC_sub1 : C ^ (((l - 1 : ℕ) : ℝ) - α) ≤ C ^ ((l : ℝ) - α) := by
        apply Real.rpow_le_rpow_of_exponent_le hC
        have : ((l - 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.sub_le l 1
        linarith
      have hl_ratio : (l : ℝ) ^ 3 ≤ 8 * ((l - 1 : ℕ) : ℝ) ^ 3 := by
        have hl3_real : (3 : ℝ) ≤ l := by exact_mod_cast hl_ge3
        have hsub1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ l)
        rw [hsub1]
        nlinarith [sq_nonneg ((l : ℝ) - 3)]
      have hinv_sub1 : 1 / ((l - 1 : ℕ) : ℝ) ^ 3 ≤ 8 / (l : ℝ) ^ 3 := by
        have hsub_pos : (0 : ℝ) < (l - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ (pow_pos hsub_pos 3) (pow_pos hl_pos 3)]
        linarith
      have h0l : |a 0| * |b l| ≤ M * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) :=
        mul_le_mul ha0 hbl (abs_nonneg _) hM.le
      have hl0 : |a l| * |b 0| ≤ M * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by
        rw [mul_comm M]; exact mul_le_mul hal hb0 (abs_nonneg _) (by positivity)
      have h1l : |a 1| * |b (l - 1)| ≤ 8 * M * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by
        calc
          |a 1| * |b (l - 1)|
            ≤ M * (C ^ (((l - 1 : ℕ) : ℝ) - α) / ((l - 1 : ℕ) : ℝ) ^ 3) :=
              mul_le_mul ha1 hb_sub1 (abs_nonneg _) hM.le
          _ ≤ M * (C ^ ((l : ℝ) - α) / ((l - 1 : ℕ) : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hC_sub1 (by positivity)) hM.le
          _ = M * C ^ ((l : ℝ) - α) * (1 / ((l - 1 : ℕ) : ℝ) ^ 3) := by ring
          _ ≤ M * C ^ ((l : ℝ) - α) * (8 / (l : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hinv_sub1 (by positivity)
          _ = 8 * M * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by ring
      have hl1 : |a (l - 1)| * |b 1| ≤ 8 * M * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by
        calc
          |a (l - 1)| * |b 1|
            ≤ (C ^ (((l - 1 : ℕ) : ℝ) - α) / ((l - 1 : ℕ) : ℝ) ^ 3) * M :=
              mul_le_mul ha_sub1 hb1 (abs_nonneg _) (by positivity)
          _ ≤ (C ^ ((l : ℝ) - α) / ((l - 1 : ℕ) : ℝ) ^ 3) * M :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hC_sub1 (by positivity)) hM.le
          _ = M * C ^ ((l : ℝ) - α) * (1 / ((l - 1 : ℕ) : ℝ) ^ 3) := by ring
          _ ≤ M * C ^ ((l : ℝ) - α) * (8 / (l : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hinv_sub1 (by positivity)
          _ = 8 * M * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by ring
      have hmid_sum : (∑ k ∈ Finset.Icc 2 (l - 2), |a k| * |b (l - k)|) ≤
          32 * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by
        have hterm : ∀ k ∈ Finset.Icc 2 (l - 2),
            |a k| * |b (l - k)| ≤
              C ^ ((l : ℝ) - α) * (1 / ((k : ℝ) ^ 3 * ((l - k : ℕ) : ℝ) ^ 3)) := by
          intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk2, hk_le⟩
          have hak := ha k hk2 (by omega)
          have hbk := hb (l - k) (by omega) (by omega)
          have hC2α : C ^ (((k : ℝ) - α) + (((l - k : ℕ) : ℝ) - α)) ≤ C ^ ((l : ℝ) - α) := by
            apply Real.rpow_le_rpow_of_exponent_le hC
            have hkl : (k : ℝ) + ((l - k : ℕ) : ℝ) = (l : ℝ) := by
              exact_mod_cast (by omega : k + (l - k) = l)
            linarith
          calc
            |a k| * |b (l - k)|
              ≤ (C ^ ((k : ℝ) - α) / (k : ℝ) ^ 3) *
                  (C ^ (((l - k : ℕ) : ℝ) - α) / ((l - k : ℕ) : ℝ) ^ 3) :=
                mul_le_mul hak hbk (abs_nonneg _) (by positivity)
            _ = (C ^ ((k : ℝ) - α) * C ^ (((l - k : ℕ) : ℝ) - α)) *
                  (1 / ((k : ℝ) ^ 3 * ((l - k : ℕ) : ℝ) ^ 3)) := by ring
            _ = C ^ (((k : ℝ) - α) + (((l - k : ℕ) : ℝ) - α)) *
                  (1 / ((k : ℝ) ^ 3 * ((l - k : ℕ) : ℝ) ^ 3)) := by
                rw [← Real.rpow_add hC_pos]
            _ ≤ C ^ ((l : ℝ) - α) * (1 / ((k : ℝ) ^ 3 * ((l - k : ℕ) : ℝ) ^ 3)) :=
                mul_le_mul_of_nonneg_right hC2α (by positivity)
        have hsub_sum :
            (∑ k ∈ Finset.Icc 2 (l - 2), 1 / ((k : ℝ) ^ 3 * ((l - k : ℕ) : ℝ) ^ 3)) ≤
              32 / (l : ℝ) ^ 3 := by
          have hsub_set : Finset.Icc 2 (l - 2) ⊆ Finset.Icc 1 (l - 1) := by
            intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          have hle1 :
              (∑ k ∈ Finset.Icc 2 (l - 2), 1 / ((k : ℝ) ^ 3 * ((l - k : ℕ) : ℝ) ^ 3)) ≤
                ∑ k ∈ Finset.Icc 1 (l - 1), 1 / ((k : ℝ) ^ 3 * ((l - k : ℕ) : ℝ) ^ 3) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun _ _ _ ↦ by positivity
          have hcomm :
              (∑ k ∈ Finset.Icc 1 (l - 1), 1 / ((k : ℝ) ^ 3 * ((l - k : ℕ) : ℝ) ^ 3)) =
                ∑ k ∈ Finset.Icc 1 (l - 1), 1 / (((l - k : ℕ) : ℝ) ^ 3 * (k : ℝ) ^ 3) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hcomm, ← sum_antidiagonal_pos_eq_sum_Icc
            (fun m n ↦ 1 / ((m : ℝ) ^ 3 * (n : ℝ) ^ 3)) l] at hle1
          exact hle1.trans (sum_antidiagonal_inv_cube_mul_cube_le (by omega))
        calc
          ∑ k ∈ Finset.Icc 2 (l - 2), |a k| * |b (l - k)|
            ≤ ∑ k ∈ Finset.Icc 2 (l - 2),
                C ^ ((l : ℝ) - α) * (1 / ((k : ℝ) ^ 3 * ((l - k : ℕ) : ℝ) ^ 3)) :=
              Finset.sum_le_sum hterm
          _ = C ^ ((l : ℝ) - α) *
                ∑ k ∈ Finset.Icc 2 (l - 2), 1 / ((k : ℝ) ^ 3 * ((l - k : ℕ) : ℝ) ^ 3) := by
              rw [← Finset.mul_sum]
          _ ≤ C ^ ((l : ℝ) - α) * (32 / (l : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hsub_sum (by positivity)
          _ = 32 * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by ring
      calc
        |∑ k ∈ Finset.range (l + 1), a k * b (l - k)|
          ≤ |a 0| * |b l| + |a l| * |b 0| + |a 1| * |b (l - 1)| + |a (l - 1)| * |b 1| +
              ∑ k ∈ Finset.Icc 2 (l - 2), |a k| * |b (l - k)| := htri
        _ ≤ (18 * M + 32) * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by
            have h01 : |a 0| * |b l| + |a l| * |b 0| + |a 1| * |b (l - 1)| + |a (l - 1)| * |b 1| ≤
                18 * M * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by linarith
            linarith
        _ ≤ (18 * M + 16 * M ^ 2 + 32) * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [sq_nonneg M]

/-- Quadratic Cauchy-product bootstrap bound (`\label{eq:quadratic}`): under $|a_0|, |a_1|,
|b_0|, |b_1| \le M$ and $|a_m|, |b_m| \le C^{m-\alpha}/m^3$ for $2 \le m \le N-1$, there exists
$D > 0$ depending only on $M$ such that $|(a b)_l| \le D$ for $l \in \{0, 1\}$ and
$|(a b)_l| \le D C^{l-\alpha}/l^3$ for $2 \le l \le N-1$. -/
theorem exists_quadratic_bootstrap_bound (M : ℝ) (hM : 0 < M) :
    ∃ D > 0, ∀ (a b : ℕ → ℝ) (α C : ℝ) (N : ℕ),
      1 < α → α < 2 → 1 ≤ C → 3 ≤ N →
      |a 0| ≤ M → |a 1| ≤ M → |b 0| ≤ M → |b 1| ≤ M →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |b m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      |cauchyProd2 a b 0| ≤ D ∧ |cauchyProd2 a b 1| ≤ D ∧
        ∀ l, 2 ≤ l → l ≤ N - 1 →
          |cauchyProd2 a b l| ≤ D * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by
  let D : ℝ := 18 * M + 16 * M ^ 2 + 32
  refine ⟨D, by positivity, fun a b α C N hα1 hα2 hC _ ha0 ha1 hb0 hb1 ha hb ↦ ?_⟩
  rcases abs_cauchyProd2_le_of_bootstrap hα1 hα2 hM hC ha0 ha1 hb0 hb1 ha hb with ⟨h0, h1, hl⟩
  refine ⟨h0.trans (by dsimp [D]; nlinarith [sq_nonneg M]),
    h1.trans (by dsimp [D]; nlinarith [sq_nonneg M]), fun l hl2 hlN ↦ ?_⟩
  refine (hl l hl2 hlN).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  dsimp [D]; linarith

/-- Paper-shaped quadratic bootstrap bound for $|(\omega^2)_l| + |(\rho\omega)_l| + |(\rho^2)_l|$
(`\label{eq:quadratic}`). -/
theorem quadratic_sum_bootstrap_bound (M : ℝ) (hM : 0 < M) :
    ∃ D > 0, ∀ (ρ ω : ℕ → ℝ) (α C : ℝ) (N : ℕ),
      1 < α → α < 2 → 1 ≤ C → 3 ≤ N →
      |ρ 0| ≤ M → |ρ 1| ≤ M → |ω 0| ≤ M → |ω 1| ≤ M →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ω m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (|cauchyProd2 ω ω 0| + |cauchyProd2 ρ ω 0| + |cauchyProd2 ρ ρ 0| ≤ D) ∧
      (|cauchyProd2 ω ω 1| + |cauchyProd2 ρ ω 1| + |cauchyProd2 ρ ρ 1| ≤ D) ∧
      (∀ l, 2 ≤ l → l ≤ N - 1 →
        |cauchyProd2 ω ω l| + |cauchyProd2 ρ ω l| + |cauchyProd2 ρ ρ l| ≤
          D * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) := by
  rcases exists_quadratic_bootstrap_bound M hM with ⟨D₀, hD₀, hbound⟩
  refine ⟨3 * D₀, by positivity, fun ρ ω α C N hα1 hα2 hC hN hρ0 hρ1 hω0 hω1 hρ hω ↦ ?_⟩
  have h1 := hbound ω ω α C N hα1 hα2 hC hN hω0 hω1 hω0 hω1 hω hω
  have h2 := hbound ρ ω α C N hα1 hα2 hC hN hρ0 hρ1 hω0 hω1 hρ hω
  have h3 := hbound ρ ρ α C N hα1 hα2 hC hN hρ0 hρ1 hρ0 hρ1 hρ hρ
  refine ⟨by linarith [h1.1, h2.1, h3.1], by linarith [h1.2.1, h2.2.1, h3.2.1],
    fun l hl2 hlN ↦ by linarith [h1.2.2 l hl2 hlN, h2.2.2 l hl2 hlN, h3.2.2 l hl2 hlN]⟩

/-- Cubic Cauchy-product bootstrap bound (`\label{eq:cubic}`): under $|a_0|, |a_1|, |b_0|, |b_1|,
|c_0|, |c_1| \le M$ and $|a_m|, |b_m|, |c_m| \le C^{m-\alpha}/m^3$ for $2 \le m \le N-1$, there
exists $D > 0$ depending only on $M$ such that $|(a b c)_l| \le D$ for $l \in \{0, 1\}$ and
$|(a b c)_l| \le D C^{l-\alpha}/l^3$ for $2 \le l \le N-1$. -/
theorem exists_cubic_bootstrap_bound (M : ℝ) (hM : 0 < M) :
    ∃ D > 0, ∀ (a b c : ℕ → ℝ) (α C : ℝ) (N : ℕ),
      1 < α → α < 2 → 1 ≤ C → 3 ≤ N →
      |a 0| ≤ M → |a 1| ≤ M → |b 0| ≤ M → |b 1| ≤ M → |c 0| ≤ M → |c 1| ≤ M →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |b m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |c m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      |cauchyProd3 a b c 0| ≤ D ∧ |cauchyProd3 a b c 1| ≤ D ∧
        ∀ l, 2 ≤ l → l ≤ N - 1 →
          |cauchyProd3 a b c l| ≤ D * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by
  rcases exists_quadratic_bootstrap_bound M hM with ⟨D₂, hD₂, hquad⟩
  let M' : ℝ := max 1 (max M D₂)
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rcases exists_quadratic_bootstrap_bound M' hM' with ⟨D₃, hD₃, hquad'⟩
  let D : ℝ := max D₃ (D₂ * D₃)
  refine ⟨D, lt_max_of_lt_left hD₃,
    fun a b c α C N hα1 hα2 hC hN ha0 ha1 hb0 hb1 hc0 hc1 ha hb hc ↦ ?_⟩
  have hbc := hquad b c α C N hα1 hα2 hC hN hb0 hb1 hc0 hc1 hb hc
  let d : ℕ → ℝ := fun k ↦ cauchyProd2 b c k / D₂
  have hd0 : |d 0| ≤ M' := by
    rw [abs_div, abs_of_pos hD₂, div_le_iff₀ hD₂]
    calc
      |cauchyProd2 b c 0| ≤ D₂ := hbc.1
      _ = 1 * D₂ := (one_mul _).symm
      _ ≤ M' * D₂ := mul_le_mul_of_nonneg_right (le_max_left 1 _) hD₂.le
  have hd1 : |d 1| ≤ M' := by
    rw [abs_div, abs_of_pos hD₂, div_le_iff₀ hD₂]
    calc
      |cauchyProd2 b c 1| ≤ D₂ := hbc.2.1
      _ = 1 * D₂ := (one_mul _).symm
      _ ≤ M' * D₂ := mul_le_mul_of_nonneg_right (le_max_left 1 _) hD₂.le
  have hd_tail : ∀ m, 2 ≤ m → m ≤ N - 1 → |d m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3 := by
    intro m hm2 hmN
    rw [abs_div, abs_of_pos hD₂, div_le_iff₀ hD₂]
    exact (hbc.2.2 m hm2 hmN).trans (by rw [mul_comm])
  have ha0' : |a 0| ≤ M' := ha0.trans ((le_max_left M D₂).trans (le_max_right 1 _))
  have ha1' : |a 1| ≤ M' := ha1.trans ((le_max_left M D₂).trans (le_max_right 1 _))
  have had := hquad' a d α C N hα1 hα2 hC hN ha0' ha1' hd0 hd1 ha hd_tail
  have hscale : ∀ k, cauchyProd3 a b c k = D₂ * cauchyProd2 a d k := by
    intro k
    rw [cauchyProd3_eq_cauchyProd2_right, cauchyProd2_def, cauchyProd2_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    dsimp [d]
    field_simp [hD₂.ne']
  refine ⟨?_, ?_, fun l hl2 hlN ↦ ?_⟩
  · rw [hscale 0, abs_mul, abs_of_pos hD₂]
    exact (mul_le_mul_of_nonneg_left had.1 hD₂.le).trans (le_max_right _ _)
  · rw [hscale 1, abs_mul, abs_of_pos hD₂]
    exact (mul_le_mul_of_nonneg_left had.2.1 hD₂.le).trans (le_max_right _ _)
  · rw [hscale l, abs_mul, abs_of_pos hD₂]
    calc
      D₂ * |cauchyProd2 a d l|
        ≤ D₂ * (D₃ * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (had.2.2 l hl2 hlN) hD₂.le
      _ = (D₂ * D₃) * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by ring
      _ ≤ D * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Paper-shaped cubic bootstrap bound for
$|(\omega^3)_l| + |(\rho\omega^2)_l| + |(\rho^2\omega)_l|$ (`\label{eq:cubic}`). -/
theorem cubic_sum_bootstrap_bound (M : ℝ) (hM : 0 < M) :
    ∃ D > 0, ∀ (ρ ω : ℕ → ℝ) (α C : ℝ) (N : ℕ),
      1 < α → α < 2 → 1 ≤ C → 3 ≤ N →
      |ρ 0| ≤ M → |ρ 1| ≤ M → |ω 0| ≤ M → |ω 1| ≤ M →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ω m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      (|cauchyProd3 ω ω ω 0| + |cauchyProd3 ρ ω ω 0| + |cauchyProd3 ρ ρ ω 0| ≤ D) ∧
      (|cauchyProd3 ω ω ω 1| + |cauchyProd3 ρ ω ω 1| + |cauchyProd3 ρ ρ ω 1| ≤ D) ∧
      (∀ l, 2 ≤ l → l ≤ N - 1 →
        |cauchyProd3 ω ω ω l| + |cauchyProd3 ρ ω ω l| + |cauchyProd3 ρ ρ ω l| ≤
          D * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3)) := by
  rcases exists_cubic_bootstrap_bound M hM with ⟨D₀, hD₀, hbound⟩
  refine ⟨3 * D₀, by positivity, fun ρ ω α C N hα1 hα2 hC hN hρ0 hρ1 hω0 hω1 hρ hω ↦ ?_⟩
  have h1 := hbound ω ω ω α C N hα1 hα2 hC hN hω0 hω1 hω0 hω1 hω0 hω1 hω hω hω
  have h2 := hbound ρ ω ω α C N hα1 hα2 hC hN hρ0 hρ1 hω0 hω1 hω0 hω1 hρ hω hω
  have h3 := hbound ρ ρ ω α C N hα1 hα2 hC hN hρ0 hρ1 hρ0 hρ1 hω0 hω1 hρ hρ hω
  refine ⟨by linarith [h1.1, h2.1, h3.1], by linarith [h1.2.1, h2.2.1, h3.2.1],
    fun l hl2 hlN ↦ by linarith [h1.2.2 l hl2 hlN, h2.2.2 l hl2 hlN, h3.2.2 l hl2 hlN]⟩

end BootstrapConvolutions

/-! ### 2. Faà di Bruno Tail Bounds and Erratum Counterexample (`\label{largeC}`, `\label{faaRl}`,
`\label{eq:Pell2}`) -/

section FaaDiBrunoBounds

private lemma nat_factorial_eq_prod_range_add_one (n : ℕ) :
    (n.factorial : ℝ) = ∏ k ∈ Finset.range n, ((k : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    push_cast; ring

private lemma abs_fallingProd_le_factorial_pred (γ : ℝ) (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3)
    {m : ℕ} (hm : 1 ≤ m) :
    |∏ k ∈ Finset.range m, (γ - 1 - (k : ℝ))| ≤ (γ - 1) * ((m - 1).factorial : ℝ) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  nth_rw 1 [hm_eq]
  rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, abs_mul, mul_comm _ |γ - 1|,
    abs_of_pos (by linarith : 0 < γ - 1), Finset.abs_prod, nat_factorial_eq_prod_range_add_one]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  gcongr with k _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hneg : γ - 1 - ((k + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
  rw [abs_of_nonpos hneg]
  push_cast
  linarith

private lemma partition_half_binom_sign_eq {l m : ℕ} (lam : Fin l → ℕ)
    (hlam : lam ∈ partitionSet l m) :
    ((-1 : ℝ) ^ l) * (((-1 : ℝ) ^ m * (m.factorial : ℝ) /
      ∏ j : Fin l, ((lam j).factorial : ℝ)) *
      ∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j)) =
      ((m.factorial : ℝ) / ∏ j : Fin l, ((lam j).factorial : ℝ)) *
        ∏ j : Fin l, |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j) := by
  rcases mem_partitionSet_iff.mp hlam with ⟨hmsum, hlsum⟩
  have hchoose_sign : ∀ j : Fin l,
      Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) =
        (-1 : ℝ) ^ (j : ℕ) * |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| := by
    intro j
    have hb := (half_binom_abs_bounds (n := (j : ℕ) + 1) (Nat.succ_pos _)).1
    have hj1_pos : (0 : ℝ) < ((j : ℕ) + 1 : ℕ) := by positivity
    have hpos : 0 < (-1 : ℝ) ^ (j : ℕ) * Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) := by
      have hlow : 0 < halfBinomLowerConst / (((j : ℕ) + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
        div_pos halfBinomLowerConst_pos (Real.rpow_pos_of_pos hj1_pos _)
      have hb' : halfBinomLowerConst / (((j : ℕ) + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
          (-1 : ℝ) ^ (j : ℕ) * Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) := by
        simpa [Nat.add_sub_cancel] using hb
      exact lt_of_lt_of_le hlow hb'
    have hsq : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have h1 : Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) =
        (-1 : ℝ) ^ (j : ℕ) *
          ((-1 : ℝ) ^ (j : ℕ) * Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)) := by
      rw [← mul_assoc, ← sq, hsq, one_mul]
    have habs_val : (-1 : ℝ) ^ (j : ℕ) * Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) =
        |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| := by
      rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact h1.trans (congrArg ((-1 : ℝ) ^ (j : ℕ) * ·) habs_val)
  have hprod_sign :
      (∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j)) =
        ((-1 : ℝ) ^ (∑ j : Fin l, (j : ℕ) * lam j)) *
          ∏ j : Fin l, |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j) := by
    have h1 : ∀ j : Fin l,
        Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j) =
          (-1 : ℝ) ^ ((j : ℕ) * lam j) *
            |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j) := fun j ↦ by
      nth_rw 1 [hchoose_sign j]
      rw [mul_pow, pow_mul]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow_parity :
      (-1 : ℝ) ^ l * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (∑ j : Fin l, (j : ℕ) * lam j)) = 1 := by
    rw [← pow_add, ← pow_add]
    have hsplit : ∑ j : Fin l, ((j : ℕ) + 1) * lam j =
        (∑ j : Fin l, (j : ℕ) * lam j) + ∑ j : Fin l, lam j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hmsum] at hlsum
    rw [show l + (m + ∑ j : Fin l, (j : ℕ) * lam j) = 2 * l by omega, pow_mul]
    norm_num
  rw [hprod_sign]
  calc
    (-1 : ℝ) ^ l *
        (((-1 : ℝ) ^ m * (m.factorial : ℝ) / ∏ j : Fin l, ((lam j).factorial : ℝ)) *
          ((-1 : ℝ) ^ (∑ j : Fin l, (j : ℕ) * lam j) *
            ∏ j : Fin l, |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j)))
      = ((-1 : ℝ) ^ l * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (∑ j : Fin l, (j : ℕ) * lam j))) *
          (((m.factorial : ℝ) / ∏ j : Fin l, ((lam j).factorial : ℝ)) *
            ∏ j : Fin l, |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j)) := by ring
    _ = ((m.factorial : ℝ) / ∏ j : Fin l, ((lam j).factorial : ℝ)) *
          ∏ j : Fin l, |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j) := by
        rw [hpow_parity, one_mul]

private lemma partition_half_binom_term_nonneg {l m : ℕ} (lam : Fin l → ℕ)
    (hlam : lam ∈ partitionSet l m) :
    0 ≤ ((-1 : ℝ) ^ l) * (((-1 : ℝ) ^ m * (m.factorial : ℝ) /
      ∏ j : Fin l, ((lam j).factorial : ℝ)) *
      ∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j)) := by
  rw [partition_half_binom_sign_eq lam hlam]
  positivity

/-- Sharp repaired Faà di Bruno tail bound (`\label{eq:Pell2}`):
for $1 < \gamma < 4/3$, $\alpha \in (1, 2)$, $\rho_0 > 0$, $C > 1$, $2 \le l \le N - 1$, assuming
$|\rho_m| \le C^{m - \alpha} / m^3$ for $2 \le m \le N - 1$ and the corrected threshold
$C \ge \frac{L_0(3/2) \max(1, |\rho_1|)}{c_1 \rho_0}$, we have
$|P_{l, 2}| \le D_{\mathrm{tail}} \frac{C^{l - 2}}{l^2}$ with
$D_{\mathrm{tail}} = (\gamma - 1) \rho_0^{\gamma - 3} (\max(1, |\rho_1|))^2
\max\left(2, \frac{12^{3/2}}{c_1^2}\right)$. -/
theorem abs_faaDiBrunoPTail_le_repaired {γ α C : ℝ} {ρ : ℕ → ℝ} {l N : ℕ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3) (hα1 : 1 < α)
    (hρ0 : 0 < ρ 0) (hC1 : 1 < C) (hl2 : 2 ≤ l) (hlN : l ≤ N - 1)
    (hρ : ∀ m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)
    (hC_large : combThreshold (3 / 2) * max 1 |ρ 1| / (halfBinomLowerConst * ρ 0) ≤ C) :
    |faaDiBrunoPTail γ ρ l| ≤
      ((γ - 1) * (ρ 0) ^ (γ - 3) * (max 1 |ρ 1|) ^ 2 *
        max 2 ((12 : ℝ) ^ (3 / 2 : ℝ) / halfBinomLowerConst ^ 2)) *
        (C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2) := by
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  have hc1_pos : 0 < halfBinomLowerConst := halfBinomLowerConst_pos
  have hmax1 : (1 : ℝ) ≤ max 1 |ρ 1| := le_max_left 1 |ρ 1|
  have hmax_rho1 : |ρ 1| ≤ max 1 |ρ 1| := le_max_right 1 |ρ 1|
  rcases eq_or_lt_of_le hl2 with rfl | hl3
  · rw [faaDiBrunoPTail_two γ hρ0]
    have habs : |(γ - 1) * (γ - 2) / 2 * (ρ 0) ^ (γ - 3) * (ρ 1) ^ 2| =
        (γ - 1) * (2 - γ) / 2 * (ρ 0) ^ (γ - 3) * (ρ 1) ^ 2 := by
      have hpos : 0 ≤ (γ - 1) * (2 - γ) / 2 * (ρ 0) ^ (γ - 3) * (ρ 1) ^ 2 := by
        have hr0 : 0 ≤ (ρ 0) ^ (γ - 3) := (Real.rpow_pos_of_pos hρ0 _).le
        have hr1 : 0 ≤ (ρ 1) ^ 2 := sq_nonneg _
        have hcoeff : 0 ≤ (γ - 1) * (2 - γ) / 2 := by nlinarith
        exact mul_nonneg (mul_nonneg hcoeff hr0) hr1
      rw [show (γ - 1) * (γ - 2) / 2 * (ρ 0) ^ (γ - 3) * (ρ 1) ^ 2 =
          -((γ - 1) * (2 - γ) / 2 * (ρ 0) ^ (γ - 3) * (ρ 1) ^ 2) by ring, abs_neg,
        abs_of_nonneg hpos]
    rw [habs]
    have hpow0 : C ^ ((2 : ℝ) - 2) = 1 := by simp
    push_cast
    rw [hpow0]
    have hr1_sq : (ρ 1) ^ 2 ≤ (max 1 |ρ 1|) ^ 2 := by
      rw [← sq_abs (ρ 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmax_rho1 2
    have hmax2 : (2 : ℝ) ≤ max 2 ((12 : ℝ) ^ (3 / 2 : ℝ) / halfBinomLowerConst ^ 2) :=
      le_max_left _ _
    have hr0_pos : 0 < (ρ 0) ^ (γ - 3) := Real.rpow_pos_of_pos hρ0 _
    calc
      (γ - 1) * (2 - γ) / 2 * (ρ 0) ^ (γ - 3) * (ρ 1) ^ 2
        ≤ (γ - 1) * 1 / 2 * (ρ 0) ^ (γ - 3) * (max 1 |ρ 1|) ^ 2 := by
          gcongr
          linarith
      _ = (γ - 1) * (ρ 0) ^ (γ - 3) * (max 1 |ρ 1|) ^ 2 * 2 * (1 / (2 : ℝ) ^ 2) := by ring
      _ ≤ ((γ - 1) * (ρ 0) ^ (γ - 3) * (max 1 |ρ 1|) ^ 2 *
            max 2 ((12 : ℝ) ^ (3 / 2 : ℝ) / halfBinomLowerConst ^ 2)) * (1 / (2 : ℝ) ^ 2) := by
          gcongr
  · let L : ℝ := halfBinomLowerConst * C * ρ 0 / max 1 |ρ 1|
    have hL : combThreshold (3 / 2 : ℝ) ≤ L := by
      dsimp [L]
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hC_large
      nlinarith
    have hsplit_abs :
        |faaDiBrunoPTail γ ρ l| ≤
          (ρ 0) ^ (γ - 1) * ∑ m ∈ Finset.Icc 2 l, (1 / (ρ 0) ^ m) *
            ∑ lam ∈ partitionSet l m,
              (|∏ k ∈ Finset.range m, (γ - 1 - (k : ℝ))| /
                ∏ j : Fin l, ((lam j).factorial : ℝ)) *
                ∏ j : Fin l, |ρ ((j : ℕ) + 1)| ^ (lam j) := by
      rw [faaDiBrunoPTail_eq_fallingFactorial, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hρ0 _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hρ0 _).le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      have hm_inv : 0 ≤ 1 / (ρ 0) ^ m := one_div_nonneg.mpr (pow_nonneg hρ0.le m)
      rw [abs_mul, abs_of_nonneg hm_inv]
      refine mul_le_mul_of_nonneg_left ?_ hm_inv
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun lam _ ↦ ?_)
      have hfact_nonneg : 0 ≤ ∏ j : Fin l, ((lam j).factorial : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have habs_rho : |∏ j : Fin l, (ρ ((j : ℕ) + 1)) ^ (lam j)| =
          ∏ j : Fin l, |ρ ((j : ℕ) + 1)| ^ (lam j) := by
        rw [Finset.abs_prod]
        exact Finset.prod_congr rfl fun j _ ↦ abs_pow _ _
      rw [abs_mul, abs_div, abs_of_nonneg hfact_nonneg, habs_rho]
    have hterm_lam : ∀ m ∈ Finset.Icc 2 l, ∀ lam ∈ partitionSet l m,
        (1 / (ρ 0) ^ m) *
          ((|∏ k ∈ Finset.range m, (γ - 1 - (k : ℝ))| /
            ∏ j : Fin l, ((lam j).factorial : ℝ)) *
            ∏ j : Fin l, |ρ ((j : ℕ) + 1)| ^ (lam j)) ≤
        ((γ - 1) * (max 1 |ρ 1|) ^ 2 * C ^ ((l : ℝ) - 2) /
          (2 * halfBinomLowerConst ^ 2 * (ρ 0) ^ 2)) *
          ((12 : ℝ) ^ (3 / 2 : ℝ) / (l : ℝ) ^ (3 / 2 : ℝ)) *
          (((-1 : ℝ) ^ l) * (((-1 : ℝ) ^ m * (m.factorial : ℝ) /
            ∏ j : Fin l, ((lam j).factorial : ℝ)) *
            ∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j))) := by
      intro m hm lam hlam
      rcases Finset.mem_Icc.mp hm with ⟨hm2, _⟩
      rcases mem_partitionSet_iff.mp hlam with ⟨hmsum, hlsum⟩
      have hbinom_sign := partition_half_binom_sign_eq lam hlam
      have hrho_prod :
          (∏ j : Fin l, |ρ ((j : ℕ) + 1)| ^ (lam j)) ≤
            (C ^ ((l : ℝ) - m) * (max 1 |ρ 1|) ^ (lam ⟨0, by omega⟩)) *
              (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ (3 / 2 : ℝ)) *
              ∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) ^ (lam j) := by
        have hfactor : ∀ j : Fin l,
            |ρ ((j : ℕ) + 1)| ^ (lam j) ≤
              (if (j : ℕ) = 0 then (max 1 |ρ 1|) ^ (lam j) else C ^ (((j : ℕ) : ℝ) * (lam j))) *
                (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ (3 / 2 : ℝ) *
                (1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) ^ (lam j) := by
          intro j
          by_cases hj0 : (j : ℕ) = 0
          · have hj_eq : j = ⟨0, by omega⟩ := by ext; exact hj0
            simp only [↓reduceIte, hj_eq]
            have h11 : (1 / ((((⟨0, by omega⟩ : Fin l) : ℕ) + 1 : ℝ) ^ lam ⟨0, by omega⟩)) ^
                (3 / 2 : ℝ) = 1 := by simp
            have h12 : (1 / ((((⟨0, by omega⟩ : Fin l) : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) ^
                lam ⟨0, by omega⟩ = 1 := by simp
            rw [h11, h12, mul_one, mul_one]
            exact pow_le_pow_left₀ (abs_nonneg _) hmax_rho1 (lam ⟨0, by omega⟩)
          · simp only [hj0, ↓reduceIte]
            have hj2 : 2 ≤ (j : ℕ) + 1 := by omega
            have hlast_zero : (j : ℕ) + 1 = l → lam j = 0 := fun hjl ↦ by
              have hj_eq : j = ⟨l - 1, by omega⟩ := by ext; simp; omega
              rw [hj_eq]
              exact partitionSet_last_eq_zero (by omega) hm2 hlam
            by_cases hlamj0 : lam j = 0
            · simp [hlamj0]
            · have hjl : (j : ℕ) + 1 < l := by
                by_contra hge
                have heq : (j : ℕ) + 1 = l := by omega
                exact hlamj0 (hlast_zero heq)
              have hbound := hρ ((j : ℕ) + 1) hj2 (by omega)
              have hC_exp : C ^ ((((j : ℕ) + 1 : ℕ) : ℝ) - α) ≤ C ^ ((j : ℕ) : ℝ) := by
                apply Real.rpow_le_rpow_of_exponent_le hC1.le
                push_cast; linarith
              have hj1_pos : (0 : ℝ) < (j : ℕ) + 1 := by positivity
              have hbound' : |ρ ((j : ℕ) + 1)| ≤
                  C ^ ((((j : ℕ) + 1 : ℕ) : ℝ) - α) / ((j : ℕ) + 1 : ℝ) ^ 3 := by
                simpa using hbound
              have hsplit_pow : (1 / (((j : ℕ) + 1 : ℝ) ^ (3 : ℕ))) =
                  (1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) *
                    (1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) := by
                rw [one_div_mul_one_div, ← Real.rpow_add hj1_pos,
                  show (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              have hrpow_swap : (1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) ^ (lam j) =
                  (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ (3 / 2 : ℝ) := by
                rw [one_div, one_div, inv_pow, Real.inv_rpow (by positivity)]
                congr 1
                rw [← Real.rpow_natCast (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ)) (lam j),
                  ← Real.rpow_mul hj1_pos.le,
                  ← Real.rpow_natCast ((j : ℕ) + 1 : ℝ) (lam j),
                  ← Real.rpow_mul hj1_pos.le, mul_comm (3 / 2 : ℝ)]
              calc
                |ρ ((j : ℕ) + 1)| ^ (lam j)
                  ≤ (C ^ ((((j : ℕ) + 1 : ℕ) : ℝ) - α) / ((j : ℕ) + 1 : ℝ) ^ 3) ^ (lam j) :=
                    pow_le_pow_left₀ (abs_nonneg _) hbound' (lam j)
                _ ≤ (C ^ ((j : ℕ) : ℝ) / ((j : ℕ) + 1 : ℝ) ^ 3) ^ (lam j) :=
                    pow_le_pow_left₀ (by positivity)
                      (div_le_div_of_nonneg_right hC_exp (by positivity)) (lam j)
                _ = (C ^ ((j : ℕ) : ℝ)) ^ (lam j) *
                      ((1 / (((j : ℕ) + 1 : ℝ) ^ (3 : ℕ))) ^ (lam j)) := by
                    rw [div_eq_mul_one_div, mul_pow]
                _ = C ^ (((j : ℕ) : ℝ) * (lam j)) *
                      (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ (3 / 2 : ℝ) *
                      (1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) ^ (lam j) := by
                    rw [hsplit_pow, mul_pow, hrpow_swap,
                      ← Real.rpow_natCast (C ^ ((j : ℕ) : ℝ)) (lam j),
                      ← Real.rpow_mul hC_pos.le]
                    ring
        have hC_prod :
            (∏ j : Fin l, if (j : ℕ) = 0 then (max 1 |ρ 1|) ^ (lam j)
              else C ^ (((j : ℕ) : ℝ) * (lam j))) =
              (max 1 |ρ 1|) ^ (lam ⟨0, by omega⟩) * C ^ ((l : ℝ) - m) := by
          have hj0_mem : (⟨0, by omega⟩ : Fin l) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.mul_prod_erase Finset.univ _ hj0_mem]
          simp only [↓reduceIte]
          congr 1
          have hne0 : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin l),
              (if (j : ℕ) = 0 then (max 1 |ρ 1|) ^ (lam j) else C ^ (((j : ℕ) : ℝ) * (lam j))) =
                C ^ (((j : ℕ) : ℝ) * (lam j)) := fun j hj ↦ by
            have hne : j ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hj
            have hv : (j : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
            simp [hv]
          rw [Finset.prod_congr rfl hne0]
          have hzero_term :
              C ^ ((((⟨0, by omega⟩ : Fin l) : ℕ) : ℝ) * (lam ⟨0, by omega⟩)) = 1 := by
            simp
          rw [← mul_one (∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin l), _),
            ← hzero_term, mul_comm _ (C ^ _),
            Finset.mul_prod_erase Finset.univ (fun j : Fin l ↦ C ^ (((j : ℕ) : ℝ) * (lam j)))
              hj0_mem]
          have hprod_sum :
              (∏ j : Fin l, C ^ (((j : ℕ) : ℝ) * (lam j))) =
                C ^ (∑ j : Fin l, ((j : ℕ) : ℝ) * (lam j)) := by
            have hgen : ∀ s : Finset (Fin l),
                (∏ j ∈ s, C ^ (((j : ℕ) : ℝ) * (lam j))) =
                  C ^ (∑ j ∈ s, ((j : ℕ) : ℝ) * (lam j)) := by
              intro s
              induction s using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih =>
                rw [Finset.prod_cons, Finset.sum_cons, ih, ← Real.rpow_add hC_pos]
            exact hgen Finset.univ
          rw [hprod_sum]
          congr 1
          have hlsum_r : (∑ j : Fin l, (((j : ℕ) : ℝ) + 1) * (lam j : ℝ)) = (l : ℝ) := by
            exact_mod_cast hlsum
          have hmsum_r : (∑ j : Fin l, (lam j : ℝ)) = (m : ℝ) := by
            exact_mod_cast hmsum
          have hsplit : (∑ j : Fin l, (((j : ℕ) : ℝ) + 1) * (lam j : ℝ)) =
              (∑ j : Fin l, ((j : ℕ) : ℝ) * (lam j : ℝ)) + ∑ j : Fin l, (lam j : ℝ) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        have hmain : (∏ j : Fin l, |ρ ((j : ℕ) + 1)| ^ (lam j)) ≤
            ∏ j : Fin l,
              (if (j : ℕ) = 0 then (max 1 |ρ 1|) ^ (lam j) else C ^ (((j : ℕ) : ℝ) * (lam j))) *
                (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ (3 / 2 : ℝ) *
                (1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) ^ (lam j) := by
          gcongr with j
          exact hfactor j
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hC_prod] at hmain
        linarith
      have hlam0_le : lam ⟨0, by omega⟩ ≤ m := by
        rw [← hmsum]
        exact Finset.single_le_sum (f := lam) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin l))
      have hmax_pow : (max 1 |ρ 1|) ^ (lam ⟨0, by omega⟩) ≤ (max 1 |ρ 1|) ^ m :=
        pow_le_pow_right₀ hmax1 hlam0_le
      have hbinom_prod :
          (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) ^ (lam j)) ≤
            (1 / halfBinomLowerConst ^ m) *
              ∏ j : Fin l, |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j) := by
        have h1 : ∀ j : Fin l,
            (1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) ^ (lam j) ≤
              ((1 / halfBinomLowerConst) ^ (lam j)) *
                |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j) := fun j ↦ by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have hb := (abs_ringChoose_half_bounds (n := (j : ℕ) + 1) (Nat.succ_pos _)).1
          have heq : 1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ)) =
              (1 / halfBinomLowerConst) *
                (halfBinomLowerConst / (((j : ℕ) + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
            push_cast; field_simp [hc1_pos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_left hb (by positivity)
        have h2 : (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) ^ (lam j)) ≤
            ∏ j : Fin l, ((1 / halfBinomLowerConst) ^ (lam j)) *
              |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j) := by
          gcongr with j
          exact h1 j
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hmsum, one_div, inv_pow,
          ← one_div] at h2
        exact h2
      have hfall := abs_fallingProd_le_factorial_pred γ hγ1 hγ43 (by omega : 1 ≤ m)
      have hm_fact : ((m - 1).factorial : ℝ) = (m.factorial : ℝ) / (m : ℝ) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨t, rfl⟩
        rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
        have hm_pos : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm_pos]
      have hm_ge2 : (1 / (m : ℝ)) ≤ 1 / 2 := by
        have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        exact one_div_le_one_div_of_le (by norm_num) hm2_r
      have hcomb := partitionSet_inv_pow_sub_two_prod_le (p := 3 / 2) (L := L)
        (by norm_num) hL (l := l) (m := m) (by omega) hm2 hlam
      have hL_split :
          (1 / (ρ 0) ^ m) *
            (C ^ ((l : ℝ) - m) * (max 1 |ρ 1|) ^ m * (1 / halfBinomLowerConst ^ m)) =
            ((max 1 |ρ 1|) ^ 2 * C ^ ((l : ℝ) - 2) /
              (halfBinomLowerConst ^ 2 * (ρ 0) ^ 2)) * (1 / L ^ (m - 2)) := by
        have hm_eq : m = (m - 2) + 2 := by omega
        have hpow_Cm : C ^ ((l : ℝ) - m) = C ^ ((l : ℝ) - 2) / C ^ (m - 2) := by
          rw [Real.rpow_sub hC_pos, Real.rpow_sub hC_pos, Real.rpow_natCast, Real.rpow_natCast,
            div_div]
          have hCm : C ^ m = C ^ (m - 2) * C ^ (2 : ℕ) := by
            nth_rw 1 [hm_eq]; rw [pow_add]
          rw [hCm, mul_comm (C ^ (m - 2))]
          have hC2_r : C ^ (2 : ℝ) = C ^ (2 : ℕ) := Real.rpow_natCast C 2
          rw [hC2_r]
        have hL_pow : L ^ (m - 2) =
            halfBinomLowerConst ^ (m - 2) * C ^ (m - 2) * (ρ 0) ^ (m - 2) /
              (max 1 |ρ 1|) ^ (m - 2) := by
          dsimp [L]; rw [div_pow, mul_pow, mul_pow]
        have hmax_pow_m : (max 1 |ρ 1|) ^ m =
            (max 1 |ρ 1|) ^ (m - 2) * (max 1 |ρ 1|) ^ 2 := by
          nth_rw 1 [hm_eq]; rw [pow_add]
        have hrho_pow_m : (ρ 0) ^ m = (ρ 0) ^ (m - 2) * (ρ 0) ^ 2 := by
          nth_rw 1 [hm_eq]; rw [pow_add]
        have hc1_pow_m : halfBinomLowerConst ^ m =
            halfBinomLowerConst ^ (m - 2) * halfBinomLowerConst ^ 2 := by
          nth_rw 1 [hm_eq]; rw [pow_add]
        rw [hpow_Cm, hL_pow, hmax_pow_m, hrho_pow_m, hc1_pow_m]
        have hne_c1 : halfBinomLowerConst ≠ 0 := hc1_pos.ne'
        have hne_r0 : ρ 0 ≠ 0 := hρ0.ne'
        have hne_max : max 1 |ρ 1| ≠ 0 := by positivity
        field_simp [hC_pos.ne', hne_c1, hne_r0, hne_max]
      have hL_pos : 0 < L :=
        zero_lt_one.trans (lt_of_lt_of_le (one_lt_combThreshold (by norm_num)) hL)
      have hLne : L ^ (m - 2) ≠ 0 := pow_ne_zero _ hL_pos.ne'
      calc
        (1 / (ρ 0) ^ m) *
          ((|∏ k ∈ Finset.range m, (γ - 1 - (k : ℝ))| /
            ∏ j : Fin l, ((lam j).factorial : ℝ)) *
            ∏ j : Fin l, |ρ ((j : ℕ) + 1)| ^ (lam j))
          ≤ (1 / (ρ 0) ^ m) *
              ((((γ - 1) * ((m.factorial : ℝ) / 2)) /
                ∏ j : Fin l, ((lam j).factorial : ℝ)) *
                ((C ^ ((l : ℝ) - m) * (max 1 |ρ 1|) ^ m) *
                  (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ (3 / 2 : ℝ)) *
                  ((1 / halfBinomLowerConst ^ m) *
                    ∏ j : Fin l, |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j)))) := by
              gcongr
              · refine hfall.trans ?_
                rw [hm_fact, div_eq_mul_one_div (m.factorial : ℝ),
                  div_eq_mul_one_div (m.factorial : ℝ)]
                refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                exact mul_le_mul_of_nonneg_left hm_ge2 (Nat.cast_nonneg _)
              · exact hrho_prod.trans (by gcongr)
        _ = ((γ - 1) / 2) *
              ((1 / (ρ 0) ^ m) *
                (C ^ ((l : ℝ) - m) * (max 1 |ρ 1|) ^ m * (1 / halfBinomLowerConst ^ m))) *
              ((1 / L ^ (m - 2)) * 1 * L ^ (m - 2) *
                ∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ (3 / 2 : ℝ)) *
              (((m.factorial : ℝ) / ∏ j : Fin l, ((lam j).factorial : ℝ)) *
                ∏ j : Fin l, |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j)) := by
              field_simp [hLne]
        _ = ((γ - 1) * (max 1 |ρ 1|) ^ 2 * C ^ ((l : ℝ) - 2) /
              (2 * halfBinomLowerConst ^ 2 * (ρ 0) ^ 2)) *
              ((1 / L ^ (m - 2)) *
                ∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ (3 / 2 : ℝ)) *
              (((m.factorial : ℝ) / ∏ j : Fin l, ((lam j).factorial : ℝ)) *
                ∏ j : Fin l, |Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1)| ^ (lam j)) := by
              rw [hL_split]
              field_simp [hLne]
        _ ≤ ((γ - 1) * (max 1 |ρ 1|) ^ 2 * C ^ ((l : ℝ) - 2) /
              (2 * halfBinomLowerConst ^ 2 * (ρ 0) ^ 2)) *
              ((12 : ℝ) ^ (3 / 2 : ℝ) / (l : ℝ) ^ (3 / 2 : ℝ)) *
              (((-1 : ℝ) ^ l) * (((-1 : ℝ) ^ m * (m.factorial : ℝ) /
                ∏ j : Fin l, ((lam j).factorial : ℝ)) *
                ∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j))) := by
              rw [← hbinom_sign]
              gcongr
              exact partition_half_binom_term_nonneg lam hlam
    have hsum_tail :
        (∑ m ∈ Finset.Icc 2 l, (1 / (ρ 0) ^ m) *
          ∑ lam ∈ partitionSet l m,
            (|∏ k ∈ Finset.range m, (γ - 1 - (k : ℝ))| /
              ∏ j : Fin l, ((lam j).factorial : ℝ)) *
              ∏ j : Fin l, |ρ ((j : ℕ) + 1)| ^ (lam j)) ≤
        ((γ - 1) * (max 1 |ρ 1|) ^ 2 * C ^ ((l : ℝ) - 2) /
          (2 * halfBinomLowerConst ^ 2 * (ρ 0) ^ 2)) *
          ((12 : ℝ) ^ (3 / 2 : ℝ) / (l : ℝ) ^ (3 / 2 : ℝ)) *
          (2 * ((l : ℝ) + 1) * |Ring.choose (1 / 2 : ℝ) (l + 1)|) := by
      have hstep1 :
          (∑ m ∈ Finset.Icc 2 l, (1 / (ρ 0) ^ m) *
            ∑ lam ∈ partitionSet l m,
              (|∏ k ∈ Finset.range m, (γ - 1 - (k : ℝ))| /
                ∏ j : Fin l, ((lam j).factorial : ℝ)) *
                ∏ j : Fin l, |ρ ((j : ℕ) + 1)| ^ (lam j)) ≤
          ((γ - 1) * (max 1 |ρ 1|) ^ 2 * C ^ ((l : ℝ) - 2) /
            (2 * halfBinomLowerConst ^ 2 * (ρ 0) ^ 2)) *
            ((12 : ℝ) ^ (3 / 2 : ℝ) / (l : ℝ) ^ (3 / 2 : ℝ)) *
            ∑ m ∈ Finset.Icc 2 l, ∑ lam ∈ partitionSet l m,
              (((-1 : ℝ) ^ l) * (((-1 : ℝ) ^ m * (m.factorial : ℝ) /
                ∏ j : Fin l, ((lam j).factorial : ℝ)) *
                ∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun lam hlam ↦ ?_
        exact hterm_lam m hm lam hlam
      have hIcc_sub : Finset.Icc 2 l ⊆ Finset.Icc 1 l := by
        intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      have hstep2 :
          (∑ m ∈ Finset.Icc 2 l, ∑ lam ∈ partitionSet l m,
            (((-1 : ℝ) ^ l) * (((-1 : ℝ) ^ m * (m.factorial : ℝ) /
              ∏ j : Fin l, ((lam j).factorial : ℝ)) *
              ∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j)))) ≤
          ∑ m ∈ Finset.Icc 1 l, ∑ lam ∈ partitionSet l m,
            (((-1 : ℝ) ^ l) * (((-1 : ℝ) ^ m * (m.factorial : ℝ) /
              ∏ j : Fin l, ((lam j).factorial : ℝ)) *
              ∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun m _ _ ↦
          Finset.sum_nonneg fun lam hlam ↦ partition_half_binom_term_nonneg lam hlam
      have hformula :
          (∑ m ∈ Finset.Icc 1 l, ∑ lam ∈ partitionSet l m,
            (((-1 : ℝ) ^ l) * (((-1 : ℝ) ^ m * (m.factorial : ℝ) /
              ∏ j : Fin l, ((lam j).factorial : ℝ)) *
              ∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j)))) =
            2 * ((l : ℝ) + 1) * |Ring.choose (1 / 2 : ℝ) (l + 1)| := by
        have hfact_out :
            (∑ m ∈ Finset.Icc 1 l, ∑ lam ∈ partitionSet l m,
              (((-1 : ℝ) ^ l) * (((-1 : ℝ) ^ m * (m.factorial : ℝ) /
                ∏ j : Fin l, ((lam j).factorial : ℝ)) *
                ∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j)))) =
              (-1 : ℝ) ^ l * ∑ m ∈ Finset.Icc 1 l, ∑ lam ∈ partitionSet l m,
                (((-1 : ℝ) ^ m * (m.factorial : ℝ) /
                  ∏ j : Fin l, ((lam j).factorial : ℝ)) *
                  ∏ j : Fin l, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
        rw [hfact_out, sum_partitionSet_alternating_half_binom (by omega)]
        have hb := (half_binom_abs_bounds (n := l + 1) (Nat.succ_pos l)).1
        have hl1_pos : (0 : ℝ) < (l + 1 : ℕ) := by positivity
        have hpos : 0 < (-1 : ℝ) ^ l * Ring.choose (1 / 2 : ℝ) (l + 1) := by
          have hlow : 0 < halfBinomLowerConst / ((l + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
            div_pos halfBinomLowerConst_pos (Real.rpow_pos_of_pos hl1_pos _)
          have hb' : halfBinomLowerConst / ((l + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
              (-1 : ℝ) ^ l * Ring.choose (1 / 2 : ℝ) (l + 1) := by
            simpa [Nat.add_sub_cancel] using hb
          exact lt_of_lt_of_le hlow hb'
        rw [show (-1 : ℝ) ^ l * (2 * ((l : ℝ) + 1) * Ring.choose (1 / 2 : ℝ) (l + 1)) =
            2 * ((l : ℝ) + 1) * ((-1 : ℝ) ^ l * Ring.choose (1 / 2 : ℝ) (l + 1)) by ring]
        congr 1
        rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hformula.le) (by positivity))
    have hb_l1 := (abs_ringChoose_half_bounds (n := l + 1) (Nat.succ_pos l)).2
    rw [halfBinomUpperConst_def] at hb_l1
    have hl_pos : (0 : ℝ) < l := by positivity
    have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    have hl_sq : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ (3 / 2 : ℝ) * ((l : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      have h1 : (l : ℝ) ^ (1 / 2 : ℝ) ≤ ((l : ℝ) + 1) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hl_pos.le (by linarith) (by norm_num)
      have h2 : (l : ℝ) ^ 2 = (l : ℝ) ^ (3 / 2 : ℝ) * (l : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (l : ℝ) 2, ← Real.rpow_add hl_pos]
        norm_num
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hl_pos.le _)
    have hrpow_l1 : ((l : ℝ) + 1) * (1 / (((l + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) =
        1 / ((l : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      push_cast
      have h1 : ((l : ℝ) + 1) ^ (3 / 2 : ℝ) = ((l : ℝ) + 1) * ((l : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        nth_rw 2 [← Real.rpow_one ((l : ℝ) + 1)]
        rw [← Real.rpow_add hl1_pos]
        norm_num
      rw [h1]
      field_simp [hl1_pos.ne']
    have hfinal_den : 1 / ((l : ℝ) ^ (3 / 2 : ℝ) * ((l : ℝ) + 1) ^ (1 / 2 : ℝ)) ≤ 1 / (l : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hl_pos 2) hl_sq
    have hr0_pow : (ρ 0) ^ (γ - 1) / (ρ 0) ^ 2 = (ρ 0) ^ (γ - 3) := by
      rw [← Real.rpow_natCast (ρ 0) 2, ← Real.rpow_sub hρ0]
      congr 1; ring
    have hchoose_prod_le :
        2 * ((l : ℝ) + 1) * |Ring.choose (1 / 2 : ℝ) (l + 1)| ≤
          2 * (1 / ((l : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
      calc
        2 * ((l : ℝ) + 1) * |Ring.choose (1 / 2 : ℝ) (l + 1)|
          ≤ 2 * ((l : ℝ) + 1) * (1 / (((l + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by gcongr
        _ = 2 * (1 / ((l : ℝ) + 1) ^ (1 / 2 : ℝ)) := by rw [mul_assoc, hrpow_l1]
    calc
      |faaDiBrunoPTail γ ρ l|
        ≤ (ρ 0) ^ (γ - 1) *
            (((γ - 1) * (max 1 |ρ 1|) ^ 2 * C ^ ((l : ℝ) - 2) /
              (2 * halfBinomLowerConst ^ 2 * (ρ 0) ^ 2)) *
              ((12 : ℝ) ^ (3 / 2 : ℝ) / (l : ℝ) ^ (3 / 2 : ℝ)) *
              (2 * ((l : ℝ) + 1) * |Ring.choose (1 / 2 : ℝ) (l + 1)|)) :=
            hsplit_abs.trans (mul_le_mul_of_nonneg_left hsum_tail (Real.rpow_pos_of_pos hρ0 _).le)
      _ ≤ (ρ 0) ^ (γ - 1) *
            (((γ - 1) * (max 1 |ρ 1|) ^ 2 * C ^ ((l : ℝ) - 2) /
              (2 * halfBinomLowerConst ^ 2 * (ρ 0) ^ 2)) *
              ((12 : ℝ) ^ (3 / 2 : ℝ) / (l : ℝ) ^ (3 / 2 : ℝ)) *
              (2 * (1 / ((l : ℝ) + 1) ^ (1 / 2 : ℝ)))) := by gcongr
      _ = ((γ - 1) * ((ρ 0) ^ (γ - 1) / (ρ 0) ^ 2) * (max 1 |ρ 1|) ^ 2 *
            ((12 : ℝ) ^ (3 / 2 : ℝ) / halfBinomLowerConst ^ 2)) *
            C ^ ((l : ℝ) - 2) * (1 / ((l : ℝ) ^ (3 / 2 : ℝ) * ((l : ℝ) + 1) ^ (1 / 2 : ℝ))) := by
            ring
      _ ≤ ((γ - 1) * (ρ 0) ^ (γ - 3) * (max 1 |ρ 1|) ^ 2 *
            ((12 : ℝ) ^ (3 / 2 : ℝ) / halfBinomLowerConst ^ 2)) *
            C ^ ((l : ℝ) - 2) * (1 / (l : ℝ) ^ 2) := by
            rw [hr0_pow]
            gcongr
      _ ≤ ((γ - 1) * (ρ 0) ^ (γ - 3) * (max 1 |ρ 1|) ^ 2 *
            max 2 ((12 : ℝ) ^ (3 / 2 : ℝ) / halfBinomLowerConst ^ 2)) *
            (C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2) := by
            rw [mul_assoc, ← div_eq_mul_one_div]
            gcongr
            exact le_max_right _ _

/-- Valid $|\rho_1| \le 1$ specialization of `\label{eq:Pell2}` under the paper's unadjusted
threshold $C \ge L_0(3/2) / (c_1 \rho_0)$ (`\label{largeC}`). -/
theorem abs_faaDiBrunoPTail_le_of_rho1_le_one {γ α C : ℝ} {ρ : ℕ → ℝ} {l N : ℕ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3) (hα1 : 1 < α)
    (hρ0 : 0 < ρ 0) (hρ1 : |ρ 1| ≤ 1) (hC1 : 1 < C) (hl2 : 2 ≤ l) (hlN : l ≤ N - 1)
    (hρ : ∀ m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3)
    (hC_large : combThreshold (3 / 2) / (halfBinomLowerConst * ρ 0) ≤ C) :
    |faaDiBrunoPTail γ ρ l| ≤
      ((γ - 1) * (ρ 0) ^ (γ - 3) *
        max 2 ((12 : ℝ) ^ (3 / 2 : ℝ) / halfBinomLowerConst ^ 2)) *
        (C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2) := by
  have hmax : max 1 |ρ 1| = 1 := max_eq_left hρ1
  have h := abs_faaDiBrunoPTail_le_repaired hγ1 hγ43 hα1 hρ0 hC1 hl2 hlN hρ
    (by simpa [hmax] using hC_large)
  simpa [hmax] using h

/-- Repaired full Faà di Bruno bound (`\label{faaRl}`):
for $1 < \gamma < 4/3$, $M > 0$, there exists $D = D(M, \gamma) > 0$ such that whenever
$\rho_0 > 0$, $\rho_0^{-1}, \rho_0, |\rho_1| \le M$, $\alpha \in (1, 2)$,
$C \ge L_0(3/2) \max(1, M) / (c_1 \rho_0)$, and $|\rho_m| \le C^{m-\alpha}/m^3$ for
$2 \le m \le N-1$, we have $|P_1| \le D$ and
$|P_l| \le D (C^{l-\alpha}/l^3 + C^{l-2}/l^2)$ for $2 \le l \le N-1$. -/
theorem exists_faaDiBrunoP_bound_repaired (M γ : ℝ) (hM : 0 < M) (hγ1 : 1 < γ)
    (hγ43 : γ < 4 / 3) :
    ∃ D > 0, ∀ (ρ : ℕ → ℝ) (α C : ℝ) (N : ℕ),
      1 < α → α < 2 → 1 < C → 3 ≤ N →
      0 < ρ 0 → (ρ 0)⁻¹ ≤ M → ρ 0 ≤ M → |ρ 1| ≤ M →
      combThreshold (3 / 2) * max 1 M / (halfBinomLowerConst * ρ 0) ≤ C →
      (∀ m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) →
      |faaDiBrunoP γ ρ 1| ≤ D ∧
        ∀ l, 2 ≤ l → l ≤ N - 1 →
          |faaDiBrunoP γ ρ l| ≤
            D * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3 + C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2) := by
  let D₁ : ℝ := (γ - 1) * M ^ (3 - γ)
  let D₂ : ℝ := (γ - 1) * M ^ (3 - γ) * (max 1 M) ^ 2 *
    max 2 ((12 : ℝ) ^ (3 / 2 : ℝ) / halfBinomLowerConst ^ 2)
  let D : ℝ := max D₁ D₂
  have hD₁ : 0 < D₁ := mul_pos (by linarith) (Real.rpow_pos_of_pos hM _)
  refine ⟨D, lt_max_of_lt_left hD₁,
    fun ρ α C N hα1 _ hC1 _ hρ0 hρ0_inv hρ0_le hρ1 hC_large hρ ↦ ?_⟩
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have hmul : 1 ≤ M * M := by
      have : 1 = (ρ 0)⁻¹ * ρ 0 := (inv_mul_cancel₀ hρ0.ne').symm
      rw [this]
      exact mul_le_mul hρ0_inv hρ0_le hρ0.le hM.le
    nlinarith
  have hr0_pow2 : (ρ 0) ^ (γ - 2) ≤ M ^ (2 - γ) := by
    have hr : (ρ 0) ^ (γ - 2) = ((ρ 0)⁻¹) ^ (2 - γ) := by
      rw [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le]
      congr 1; ring
    rw [hr]
    exact Real.rpow_le_rpow (by positivity) hρ0_inv (by linarith)
  have hr0_pow3 : (ρ 0) ^ (γ - 3) ≤ M ^ (3 - γ) := by
    have hr : (ρ 0) ^ (γ - 3) = ((ρ 0)⁻¹) ^ (3 - γ) := by
      rw [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le]
      congr 1; ring
    rw [hr]
    exact Real.rpow_le_rpow (by positivity) hρ0_inv (by linarith)
  have hM_pow23 : M ^ (2 - γ) ≤ M ^ (3 - γ) :=
    Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
  have hC_rho1 : combThreshold (3 / 2) * max 1 |ρ 1| / (halfBinomLowerConst * ρ 0) ≤ C := by
    refine le_trans ?_ hC_large
    refine div_le_div_of_nonneg_right ?_ (mul_pos halfBinomLowerConst_pos hρ0).le
    refine mul_le_mul_of_nonneg_left (max_le (le_max_left 1 M) (hρ1.trans (le_max_right 1 M)))
      (zero_lt_one.trans (one_lt_combThreshold (p := 3 / 2) (by norm_num))).le
  refine ⟨?_, fun l hl2 hlN ↦ ?_⟩
  · rw [faaDiBrunoP_one γ hρ0, abs_mul, abs_mul, abs_of_pos (by linarith),
      abs_of_pos (Real.rpow_pos_of_pos hρ0 _)]
    calc
      (γ - 1) * (ρ 0) ^ (γ - 2) * |ρ 1|
        ≤ (γ - 1) * M ^ (2 - γ) * M := by gcongr
      _ = (γ - 1) * (M ^ (2 - γ) * M ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = D₁ := by
          dsimp [D₁]; rw [← Real.rpow_add hM]; congr 2; ring
      _ ≤ D := le_max_left _ _
  · rw [faaDiBrunoP_eq_top_add_tail γ hl2 hρ0]
    have htop : |(γ - 1) * (ρ 0) ^ (γ - 2) * ρ l| ≤ D₁ * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos (Real.rpow_pos_of_pos hρ0 _)]
      calc
        (γ - 1) * (ρ 0) ^ (γ - 2) * |ρ l|
          ≤ (γ - 1) * M ^ (3 - γ) * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := by
            gcongr
            · exact hr0_pow2.trans hM_pow23
            · exact hρ l hl2 hlN
        _ = D₁ * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) := rfl
    have htail : |faaDiBrunoPTail γ ρ l| ≤ D₂ * (C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2) := by
      refine (abs_faaDiBrunoPTail_le_repaired hγ1 hγ43 hα1 hρ0 hC1 hl2 hlN hρ hC_rho1).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp [D₂]
      gcongr
    have htri := abs_add_le ((γ - 1) * (ρ 0) ^ (γ - 2) * ρ l) (faaDiBrunoPTail γ ρ l)
    calc
      |(γ - 1) * (ρ 0) ^ (γ - 2) * ρ l + faaDiBrunoPTail γ ρ l|
        ≤ D₁ * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) + D₂ * (C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2) :=
          htri.trans (add_le_add htop htail)
      _ ≤ D * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3) + D * (C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = D * (C ^ ((l : ℝ) - α) / (l : ℝ) ^ 3 + C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2) := by ring

/-- Compiling counterexample refuting the unadjusted Appendix B claim (`\label{largeC}`,
`\label{faaRl}`, `\label{eq:Pell2}`, lines 2903, 2951, 2990) when $|\rho_1| > 1$ is allowed under
`|\rho_1| \le M`:
setting $\rho_0 = 1$, $\rho_1 = M$, $\rho_k = 0$ ($k \ge 2$) for any $M > C > L_0(3/2)/c_1$,
$\gamma \in (1, 4/3)$, and $\alpha \in \mathbb{R}$ satisfies every hypothesis of `\label{E:MBOUND}`,
`\label{assumptionR}`, and `\label{largeC}`, yet for every $D > 0$ there exists $N \ge 3$ with
$|P_{N, 2}| > D C^{N - 2} / N^2$ (and $|P_N| > D (C^{N - \alpha} / N^3 + C^{N - 2} / N^2)$). -/
theorem faaDiBrunoPTail_counterexample_rho1_gt_one {γ α M C : ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3)
    (hC_large : combThreshold (3 / 2) / halfBinomLowerConst < C) (hCM : C < M) :
    let ρ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then M else 0
    (0 < ρ 0 ∧ (ρ 0)⁻¹ ≤ M ∧ ρ 0 ≤ M ∧ |ρ 1| ≤ M) ∧
    (∀ N m, 2 ≤ m → m ≤ N - 1 → |ρ m| ≤ C ^ ((m : ℝ) - α) / (m : ℝ) ^ 3) ∧
    (combThreshold (3 / 2) / (halfBinomLowerConst * ρ 0) < C) ∧
    (∀ D : ℝ, 0 < D → ∃ N : ℕ, 3 ≤ N ∧
      D * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) < |faaDiBrunoPTail γ ρ N| ∧
      D * (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 3 + C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) <
        |faaDiBrunoP γ ρ N|) := by
  intro ρ
  have h1_lt_thresh : 1 < combThreshold (3 / 2) / halfBinomLowerConst := by
    have hL := one_lt_combThreshold (p := 3 / 2) (by norm_num)
    rw [halfBinomLowerConst_def]
    linarith
  have hC1 : 1 < C := h1_lt_thresh.trans hC_large
  have hC_pos : 0 < C := zero_lt_one.trans hC1
  have hM1 : 1 < M := hC1.trans hCM
  have hρ0 : ρ 0 = 1 := rfl
  have hρ1 : ρ 1 = M := rfl
  have hρ_tail : ∀ k, 2 ≤ k → ρ k = 0 := fun k hk ↦ by
    dsimp [ρ]
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [h0, h1]
  refine ⟨⟨by simp [hρ0], by simp [hρ0]; linarith, by simp [hρ0]; linarith,
      by simp [hρ1, abs_of_pos (zero_lt_one.trans hM1)]⟩,
    fun N m hm2 _ ↦ ?_,
    by simpa [hρ0] using hC_large,
    fun D hD ↦ ?_⟩
  · rw [hρ_tail m hm2, abs_zero]
    positivity
  · have hPN2_eq : ∀ N : ℕ, 3 ≤ N → faaDiBrunoPTail γ ρ N = Ring.choose (γ - 1) N * M ^ N := by
      intro N hN3
      let j₀ : Fin N := ⟨0, by omega⟩
      rw [faaDiBrunoPTail_def, hρ0, Real.one_rpow, one_mul]
      have hother_m : ∀ m ∈ Finset.Icc 2 N, m ≠ N →
          (1 / (1 : ℝ) ^ m) * ∑ lam ∈ partitionSet N m,
            ((m.factorial : ℝ) * Ring.choose (γ - 1) m /
              ∏ j : Fin N, ((lam j).factorial : ℝ)) *
              ∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (lam j) = 0 := by
        intro m hm hmN
        rcases Finset.mem_Icc.mp hm with ⟨hm2, hmN_le⟩
        have hm_lt : m < N := by omega
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun lam hlam ↦ ?_)
        rcases mem_partitionSet_iff.mp hlam with ⟨hmsum, hnsum⟩
        have hex : ∃ j₁ : Fin N, 1 ≤ (j₁ : ℕ) ∧ 1 ≤ lam j₁ := by
          by_contra hall
          push Not at hall
          have h0 : ∀ j : Fin N, j ≠ j₀ → lam j = 0 := fun j hj ↦ by
            have hj1 : 1 ≤ (j : ℕ) := by
              by_contra hlt
              exact hj (Fin.ext (by simp [j₀]; omega))
            have := hall j hj1
            omega
          have hsum_m : ∑ j : Fin N, lam j = lam j₀ :=
            Finset.sum_eq_single j₀ (fun j _ hj ↦ h0 j hj) (by simp)
          have hsum_n : ∑ j : Fin N, ((j : ℕ) + 1) * lam j = lam j₀ := by
            rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [h0 j hj]) (by simp)]
            simp [j₀]
          rw [hsum_m] at hmsum
          rw [hsum_n] at hnsum
          omega
        rcases hex with ⟨j₁, hj₁1, hj₁lam⟩
        have hprod0 : ∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (lam j) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
          rw [hρ_tail ((j₁ : ℕ) + 1) (by omega), zero_pow (by omega)]
        rw [hprod0, mul_zero]
      rw [Finset.sum_eq_single N (fun m hm hmN ↦ hother_m m hm hmN)
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h)]
      let u : Fin N → ℕ := Pi.single j₀ N
      have hlam_eq : ∀ lam ∈ partitionSet N N, lam = u := by
        intro lam hlam
        rcases mem_partitionSet_iff.mp hlam with ⟨hmsum, hnsum⟩
        have hdiff0 : ∑ j : Fin N, (j : ℕ) * lam j = 0 := by
          have hsplit : ∑ j : Fin N, ((j : ℕ) + 1) * lam j =
              (∑ j : Fin N, (j : ℕ) * lam j) + ∑ j : Fin N, lam j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsplit, hmsum] at hnsum
          omega
        have hall0 : ∀ j : Fin N, j ≠ j₀ → lam j = 0 := fun j hj ↦ by
          have hterm0 := (Finset.sum_eq_zero_iff.mp hdiff0) j (Finset.mem_univ j)
          rcases Nat.mul_eq_zero.mp hterm0 with h1 | h2
          · exact absurd (Fin.ext (by simp [j₀, h1])) hj
          · exact h2
        have h0val : lam j₀ = N :=
          (Finset.sum_eq_single j₀ (fun j _ hj ↦ hall0 j hj) (by simp)).symm.trans hmsum
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [u, h0val]
        · simp [u, hall0 j hj, hj]
      have hpart_NN : partitionSet N N = {u} := by
        ext lam
        rw [Finset.mem_singleton]
        refine ⟨hlam_eq lam, ?_⟩
        rintro rfl
        rw [mem_partitionSet_iff]
        refine ⟨?_, ?_⟩
        · rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [u, hj]) (by simp)]
          simp [u]
        · rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [u, hj]) (by simp)]
          simp [u, j₀]
      rw [hpart_NN, Finset.sum_singleton]
      have hfact_prod :
          (∏ j : Fin N, ((u j).factorial : ℝ)) = (N.factorial : ℝ) := by
        rw [Finset.prod_eq_single j₀ (fun j _ hj ↦ by simp [u, hj]) (by simp)]
        simp [u]
      have hrho_prod : (∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (u j)) = M ^ N := by
        rw [Finset.prod_eq_single j₀ (fun j _ hj ↦ by simp [u, hj]) (by simp)]
        simp [u, j₀, hρ1]
      rw [hfact_prod, hrho_prod, one_pow, div_one, one_mul, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]
    have hchoose_lb : ∀ N : ℕ, 3 ≤ N →
        (γ - 1) * (2 - γ) / (N : ℝ) ^ 2 ≤ |Ring.choose (γ - 1) N| := by
      intro N hN3
      have hfact_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hfall_eq : |Ring.choose (γ - 1) N| =
          (γ - 1) / (N : ℝ) * ∏ k ∈ Finset.range (N - 1), (|(γ - 1 - ((k + 1 : ℕ) : ℝ))| /
            ((k + 1 : ℕ) : ℝ)) := by
        have h1 : |Ring.choose (γ - 1) N| =
            |∏ k ∈ Finset.range N, (γ - 1 - (k : ℝ))| / (N.factorial : ℝ) := by
          have hfn : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
          rw [← abs_of_pos hfn, ← abs_div]
          congr 1
          rw [← factorial_mul_ringChoose_eq_fallingProd, mul_div_cancel_left₀ _ hfact_ne]
        have hfact : (N.factorial : ℝ) =
            (N : ℝ) * ∏ k ∈ Finset.range (N - 1), ((k + 1 : ℕ) : ℝ) := by
          have hnat : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨t, rfl⟩
            simp [Nat.factorial_succ]
          rw [hnat, nat_factorial_eq_prod_range_add_one (N - 1)]
          push_cast; rfl
        have hnum : |∏ k ∈ Finset.range N, (γ - 1 - (k : ℝ))| =
            (γ - 1) * ∏ k ∈ Finset.range (N - 1), |γ - 1 - ((k + 1 : ℕ) : ℝ)| := by
          have hN_eq : N = (N - 1) + 1 := by omega
          nth_rw 1 [hN_eq]
          rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, abs_mul, mul_comm _ |γ - 1|,
            abs_of_pos (by linarith : 0 < γ - 1), Finset.abs_prod]
        rw [h1, hnum, hfact, Finset.prod_div_distrib]
        ring
      have hprod_lb : (2 - γ) / (N : ℝ) ≤
          ∏ k ∈ Finset.range (N - 1), (|γ - 1 - ((k + 1 : ℕ) : ℝ)| / ((k + 1 : ℕ) : ℝ)) := by
        have hN_eq : N - 1 = (N - 2) + 1 := by omega
        rw [hN_eq, Finset.prod_range_succ']
        have hk0 : |γ - 1 - ((0 + 1 : ℕ) : ℝ)| / ((0 + 1 : ℕ) : ℝ) = 2 - γ := by
          push_cast
          rw [show γ - 1 - 1 = -(2 - γ) by ring, abs_neg, abs_of_pos (by linarith), div_one]
        rw [hk0, mul_comm]
        have htail_prod : (1 : ℝ) / ((N - 1 : ℕ) : ℝ) ≤
            ∏ k ∈ Finset.range (N - 2),
              (|γ - 1 - ((k + 1 + 1 : ℕ) : ℝ)| / ((k + 1 + 1 : ℕ) : ℝ)) := by
          have htele : (∏ k ∈ Finset.range (N - 2),
              (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) = 1 / ((N - 1 : ℕ) : ℝ) := by
            have hgen : ∀ K : ℕ, (∏ k ∈ Finset.range K,
                (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) = 1 / ((K + 1 : ℕ) : ℝ) := by
              intro K
              induction K with
              | zero => simp
              | succ K ih =>
                rw [Finset.prod_range_succ, ih]
                push_cast
                have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hK1]
                ring
            simpa [show N - 2 + 1 = N - 1 by omega] using hgen (N - 2)
          rw [← htele]
          gcongr with k _
          have hneg : γ - 1 - ((k + 1 + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
          rw [abs_of_nonpos hneg]
          push_cast; linarith
        calc
          (2 - γ) / (N : ℝ)
            ≤ (2 - γ) * (1 / ((N - 1 : ℕ) : ℝ)) := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_left (by linarith) (Nat.cast_pos.mpr (by omega))
                (by exact_mod_cast (by omega : N - 1 ≤ N))
          _ ≤ (2 - γ) * ∏ k ∈ Finset.range (N - 2),
                (|γ - 1 - ((k + 1 + 1 : ℕ) : ℝ)| / ((k + 1 + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left htail_prod (by linarith)
      rw [hfall_eq]
      calc
        (γ - 1) * (2 - γ) / (N : ℝ) ^ 2
          = ((γ - 1) / (N : ℝ)) * ((2 - γ) / (N : ℝ)) := by ring
        _ ≤ ((γ - 1) / (N : ℝ)) * ∏ k ∈ Finset.range (N - 1),
              (|γ - 1 - ((k + 1 : ℕ) : ℝ)| / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_lb (by positivity)
    let r : ℝ := M / C
    have hr1 : 1 < r := (one_lt_div hC_pos).mpr hCM
    let B : ℝ := D * (C ^ (2 - α) + 1) / (C ^ 2 * (γ - 1) * (2 - γ)) + 1
    rcases (Filter.atTop_basis.tendsto_iff Filter.atTop_basis).mp
        (tendsto_pow_atTop_atTop_of_one_lt hr1) B trivial with ⟨N₀, _, hN₀⟩
    refine ⟨max 3 N₀, le_max_left 3 N₀, ?_⟩
    set N : ℕ := max 3 N₀
    have hN3 : 3 ≤ N := le_max_left 3 N₀
    have hrN : B ≤ r ^ N := hN₀ N (le_max_right 3 N₀)
    have hrN_gt : D * (C ^ (2 - α) + 1) / (C ^ 2 * (γ - 1) * (2 - γ)) < r ^ N := by linarith
    have hC2_gt : 0 < C ^ 2 := pow_pos hC_pos 2
    have hden_pos : 0 < C ^ 2 * (γ - 1) * (2 - γ) := by
      have : 0 < (γ - 1) * (2 - γ) := mul_pos (by linarith) (by linarith)
      nlinarith
    have hpow_mul : D * (C ^ (2 - α) + 1) * C ^ ((N : ℝ) - 2) <
        ((γ - 1) * (2 - γ)) * M ^ N := by
      have h1 : D * (C ^ (2 - α) + 1) < (M / C) ^ N * (C ^ 2 * (γ - 1) * (2 - γ)) :=
        (div_lt_iff₀ hden_pos).mp hrN_gt
      have h2 : (M / C) ^ N * (C ^ 2 * (γ - 1) * (2 - γ)) =
          ((γ - 1) * (2 - γ)) * (M ^ N / C ^ ((N : ℝ) - 2)) := by
        have hC2_r : C ^ (2 : ℝ) = C ^ (2 : ℕ) := Real.rpow_natCast C 2
        rw [div_pow, Real.rpow_sub hC_pos, Real.rpow_natCast, hC2_r]
        field_simp [hC_pos.ne']
      rw [h2] at h1
      have hCN2 : 0 < C ^ ((N : ℝ) - 2) := Real.rpow_pos_of_pos hC_pos _
      rw [← lt_div_iff₀ hCN2]
      calc
        D * (C ^ (2 - α) + 1)
          < (γ - 1) * (2 - γ) * (M ^ N / C ^ ((N : ℝ) - 2)) := h1
        _ = (γ - 1) * (2 - γ) * M ^ N / C ^ ((N : ℝ) - 2) := by ring
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hM_nonneg : 0 ≤ M := (zero_lt_one.trans hM1).le
    have hlb : (γ - 1) * (2 - γ) * M ^ N / (N : ℝ) ^ 2 ≤ |faaDiBrunoPTail γ ρ N| := by
      rw [hPN2_eq N hN3, abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans hM1) N)]
      calc
        (γ - 1) * (2 - γ) * M ^ N / (N : ℝ) ^ 2
          = ((γ - 1) * (2 - γ) / (N : ℝ) ^ 2) * M ^ N := by ring
        _ ≤ |Ring.choose (γ - 1) N| * M ^ N :=
            mul_le_mul_of_nonneg_right (hchoose_lb N hN3) (pow_nonneg hM_nonneg N)
    have hPN_eq : faaDiBrunoP γ ρ N = faaDiBrunoPTail γ ρ N := by
      rw [faaDiBrunoP_eq_top_add_tail γ (by omega) (by rw [hρ0]; norm_num),
        hρ_tail N (by omega), mul_zero, zero_add]
    have hCα_le : C ^ ((N : ℝ) - α) / (N : ℝ) ^ 3 ≤
        C ^ (2 - α) * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by
      have hCsplit : C ^ ((N : ℝ) - α) = C ^ (2 - α) * C ^ ((N : ℝ) - 2) := by
        rw [← Real.rpow_add hC_pos]; congr 1; ring
      rw [hCsplit, mul_div_assoc']
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith [sq_nonneg (N : ℝ)]
    have hstrict1 : D * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) <
        ((γ - 1) * (2 - γ) * M ^ N / (N : ℝ) ^ 2) := by
      have h1_lt : 1 < C ^ (2 - α) + 1 := by linarith [Real.rpow_pos_of_pos hC_pos (2 - α)]
      have hmul1 : D * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) <
          D * (C ^ (2 - α) + 1) * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by
        have : 0 < D * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by positivity
        nlinarith
      have hdiv : D * (C ^ (2 - α) + 1) * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) <
          (γ - 1) * (2 - γ) * M ^ N / (N : ℝ) ^ 2 := by
        rw [mul_div_assoc']
        exact div_lt_div_of_pos_right hpow_mul hN_pos
      exact hmul1.trans hdiv
    have hstrict2 :
        D * (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 3 + C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) <
          ((γ - 1) * (2 - γ) * M ^ N / (N : ℝ) ^ 2) := by
      calc
        D * (C ^ ((N : ℝ) - α) / (N : ℝ) ^ 3 + C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2)
          ≤ D * (C ^ (2 - α) * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) +
              C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by gcongr
        _ = D * (C ^ (2 - α) + 1) * C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2 := by ring
        _ < (γ - 1) * (2 - γ) * M ^ N / (N : ℝ) ^ 2 :=
            div_lt_div_of_pos_right hpow_mul hN_pos
    refine ⟨hstrict1.trans_le hlb, ?_⟩
    rw [hPN_eq]
    exact hstrict2.trans_le hlb

end FaaDiBrunoBounds

end Papers.arxiv_2107_12056
