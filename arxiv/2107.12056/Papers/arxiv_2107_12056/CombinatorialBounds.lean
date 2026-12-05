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

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2107_12056.CombinatorialLemmas

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Central

/-!
# Discrete Convolutions, Half-Integer Binomial Bounds, and Partition Decay Estimates

This module proves the Appendix B combinatorial and convolution estimates for the
self-similar Euler-Poisson sonic-point analyticity argument:
- discrete quadratic and cubic convolution sums (`\label{2.50}`–`\label{2.54}`),
- the alternating partition identity and decay bounds for $\binom{1/2}{n}$ (`\label{formula1}`,
  `\label{12n}`),
- partition product decay estimates (`\label{lem:comb}`, `\label{E:comb1}`–`\label{E:comb3}`).

## Main declarations

- `posAntidiag3`, `sum_antidiagonal_inv_sq_mul_sq_le`,
  `sum_antidiagonal_inv_cube_mul_cube_le`,
  `sum_antidiagonal_inv_cube_mul_sq_le`,
  `sum_posAntidiag3_inv_cube_le`,
  `sum_posAntidiag3_inv_cube_sq_cube_le`,
  `exists_discrete_convolution_bound`: positive triple antidiagonal and discrete
  convolution bounds (`\label{2.50}`–`\label{2.54}`).
- `sum_partitionSet_alternating_half_binom`, `halfBinomLowerConst`,
  `halfBinomUpperConst`, `half_binom_abs_bounds`,
  `abs_ringChoose_half_bounds`: alternating partition-sum identity and two-sided
  algebraic decay bounds for $\binom{1/2}{n}$ (`\label{formula1}`, `\label{12n}`).
- `combThreshold`, `partitionSet_prod_inv_rpow_le_of_le_sqrt`,
  `partitionSet_inv_pow_sub_one_prod_le`,
  `partitionSet_inv_pow_sub_two_prod_le`: partition product decay estimates
  (`\label{lem:comb}`, `\label{E:comb1}`–`\label{E:comb3}`).

## Source correspondence

Corresponds to `arXiv:2107.12056v1` Appendix B.
-/

@[expose] public section

noncomputable section

open Real Polynomial

namespace Papers.arxiv_2107_12056

/-! ### 1. Discrete Convolution Estimates (`\label{2.51}`–`\label{2.53}`) -/

section DiscreteConvolutions

private lemma sum_Icc_one_div_sq_le_two_sub_inv :
    ∀ {K : ℕ}, 1 ≤ K → ∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ) ^ 2) ≤ 2 - 1 / (K : ℝ) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) := by
      rw [div_add_div _ _ hk1_pos.ne' (pow_ne_zero 2 hk1_pos.ne'),
        div_le_div_iff₀ (mul_pos hk1_pos (pow_pos hk1_pos 2)) hk_pos]
      nlinarith
    push_cast
    linarith

private lemma sum_Icc_one_div_sq_le_two (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hk_pos : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith [sum_Icc_one_div_sq_le_two_sub_inv hK]

private lemma sum_Icc_one_div_cube_le_two (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ) ^ 3) ≤ 2 := by
  refine (Finset.sum_le_sum fun m hm ↦ ?_).trans (sum_Icc_one_div_sq_le_two K)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Equivalence between summing over positive antidiagonal pairs of $N$ and over
$m \in [1, N - 1]$. -/
theorem sum_antidiagonal_pos_eq_sum_Icc (f : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ lm ∈ (Finset.antidiagonal N).filter (fun lm ↦ 1 ≤ lm.1 ∧ 1 ≤ lm.2), f lm.1 lm.2) =
      ∑ m ∈ Finset.Icc 1 (N - 1), f (N - m) m := by
  refine Finset.sum_nbij (fun lm ↦ lm.2) ?_ ?_ ?_ (fun lm hlm ↦ ?_)
  · intro lm hlm
    rcases Finset.mem_filter.mp hlm with ⟨hanti, _, hm⟩
    have hsum := Finset.mem_antidiagonal.mp hanti
    exact Finset.mem_Icc.mpr ⟨hm, by omega⟩
  · intro a ha b hb heq
    have ha' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1
    dsimp at heq
    ext <;> omega
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    exact ⟨(N - m, m), Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr (by omega), by omega, hm1⟩), rfl⟩
  · have hsum := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hlm).1
    have hl : lm.1 = N - lm.2 := by omega
    rw [hl]

private lemma sum_Icc_sub_eq_self (g : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 (N - 1), g (N - m)) = ∑ m ∈ Finset.Icc 1 (N - 1), g m := by
  refine Finset.sum_nbij (fun m ↦ N - m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb heq
    rcases Finset.mem_Icc.mp ha with ⟨_, ha2⟩
    rcases Finset.mem_Icc.mp hb with ⟨_, hb2⟩
    dsimp at heq; omega
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
    exact ⟨N - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩

/-- Quadratic convolution bound $\sum_{l+m=N,\,l,m\ge 1} \frac{1}{l^2 m^2} \le \frac{16}{N^2}$ for
$N \ge 1$ (`\label{2.50}`). -/
theorem sum_antidiagonal_inv_sq_mul_sq_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ lm ∈ (Finset.antidiagonal N).filter (fun lm ↦ 1 ≤ lm.1 ∧ 1 ≤ lm.2),
      1 / ((lm.1 : ℝ) ^ 2 * (lm.2 : ℝ) ^ 2)) ≤ 16 / (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [sum_antidiagonal_pos_eq_sum_Icc (fun l m ↦ 1 / ((l : ℝ) ^ 2 * (m : ℝ) ^ 2)) N]
  have hterm : ∀ m ∈ Finset.Icc 1 (N - 1),
      1 / (((N - m : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 2) ≤
        (4 / (N : ℝ) ^ 2) * (1 / ((N - m : ℕ) : ℝ) ^ 2 + 1 / (m : ℝ) ^ 2) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    set l : ℕ := N - m
    have hl1 : 1 ≤ l := by omega
    have hsum : (l : ℝ) + (m : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : l + m = N)
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    rcases le_total ((N : ℝ) / 2) (m : ℝ) with hhalf | hhalf
    · have hm_sq : 1 / (m : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hm_pos 2) (pow_pos hN_pos 2)]
        nlinarith
      have h1 : 1 / ((l : ℝ) ^ 2 * (m : ℝ) ^ 2) ≤ (4 / (N : ℝ) ^ 2) * (1 / (l : ℝ) ^ 2) := by
        rw [← one_div_mul_one_div, mul_comm (1 / (l : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_right hm_sq (by positivity)
      have hnonneg : 0 ≤ (4 / (N : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) := by positivity
      linarith
    · have hl_half : (N : ℝ) / 2 ≤ (l : ℝ) := by linarith
      have hl_sq : 1 / (l : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hl_pos 2) (pow_pos hN_pos 2)]
        nlinarith
      have h1 : 1 / ((l : ℝ) ^ 2 * (m : ℝ) ^ 2) ≤ (4 / (N : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) := by
        rw [← one_div_mul_one_div]
        exact mul_le_mul_of_nonneg_right hl_sq (by positivity)
      have hnonneg : 0 ≤ (4 / (N : ℝ) ^ 2) * (1 / (l : ℝ) ^ 2) := by positivity
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    sum_Icc_sub_eq_self (fun k ↦ 1 / (k : ℝ) ^ 2) N]
  have h2 := sum_Icc_one_div_sq_le_two (N - 1)
  have h4pos : 0 ≤ 4 / (N : ℝ) ^ 2 := by positivity
  calc
    (4 / (N : ℝ) ^ 2) * (∑ m ∈ Finset.Icc 1 (N - 1), 1 / (m : ℝ) ^ 2 +
        ∑ m ∈ Finset.Icc 1 (N - 1), 1 / (m : ℝ) ^ 2)
      ≤ (4 / (N : ℝ) ^ 2) * (2 + 2) := mul_le_mul_of_nonneg_left (by linarith) h4pos
    _ = 16 / (N : ℝ) ^ 2 := by ring

/-- Cubic convolution bound $\sum_{l+m=N,\,l,m\ge 1} \frac{1}{l^3 m^3} \le \frac{32}{N^3}$ for
$N \ge 1$ (`\label{2.51}`). -/
theorem sum_antidiagonal_inv_cube_mul_cube_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ lm ∈ (Finset.antidiagonal N).filter (fun lm ↦ 1 ≤ lm.1 ∧ 1 ≤ lm.2),
      1 / ((lm.1 : ℝ) ^ 3 * (lm.2 : ℝ) ^ 3)) ≤ 32 / (N : ℝ) ^ 3 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [sum_antidiagonal_pos_eq_sum_Icc (fun l m ↦ 1 / ((l : ℝ) ^ 3 * (m : ℝ) ^ 3)) N]
  have hterm : ∀ m ∈ Finset.Icc 1 (N - 1),
      1 / (((N - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 3) ≤
        (8 / (N : ℝ) ^ 3) * (1 / ((N - m : ℕ) : ℝ) ^ 3 + 1 / (m : ℝ) ^ 3) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    set l : ℕ := N - m
    have hl1 : 1 ≤ l := by omega
    have hsum : (l : ℝ) + (m : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : l + m = N)
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    rcases le_total ((N : ℝ) / 2) (m : ℝ) with hhalf | hhalf
    · have hm_cu : 1 / (m : ℝ) ^ 3 ≤ 8 / (N : ℝ) ^ 3 := by
        rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hN_pos 3)]
        have h2m : (N : ℝ) ≤ 2 * (m : ℝ) := by linarith
        nlinarith [sq_nonneg ((N : ℝ) - 2 * (m : ℝ)), sq_nonneg (N : ℝ), sq_nonneg (m : ℝ)]
      have h1 : 1 / ((l : ℝ) ^ 3 * (m : ℝ) ^ 3) ≤ (8 / (N : ℝ) ^ 3) * (1 / (l : ℝ) ^ 3) := by
        rw [← one_div_mul_one_div, mul_comm (1 / (l : ℝ) ^ 3)]
        exact mul_le_mul_of_nonneg_right hm_cu (by positivity)
      have hnonneg : 0 ≤ (8 / (N : ℝ) ^ 3) * (1 / (m : ℝ) ^ 3) := by positivity
      linarith
    · have hl_half : (N : ℝ) / 2 ≤ (l : ℝ) := by linarith
      have hl_cu : 1 / (l : ℝ) ^ 3 ≤ 8 / (N : ℝ) ^ 3 := by
        rw [div_le_div_iff₀ (pow_pos hl_pos 3) (pow_pos hN_pos 3)]
        have h2l : (N : ℝ) ≤ 2 * (l : ℝ) := by linarith
        nlinarith [sq_nonneg ((N : ℝ) - 2 * (l : ℝ)), sq_nonneg (N : ℝ), sq_nonneg (l : ℝ)]
      have h1 : 1 / ((l : ℝ) ^ 3 * (m : ℝ) ^ 3) ≤ (8 / (N : ℝ) ^ 3) * (1 / (m : ℝ) ^ 3) := by
        rw [← one_div_mul_one_div]
        exact mul_le_mul_of_nonneg_right hl_cu (by positivity)
      have hnonneg : 0 ≤ (8 / (N : ℝ) ^ 3) * (1 / (l : ℝ) ^ 3) := by positivity
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    sum_Icc_sub_eq_self (fun k ↦ 1 / (k : ℝ) ^ 3) N]
  have h2 := sum_Icc_one_div_cube_le_two (N - 1)
  have h8pos : 0 ≤ 8 / (N : ℝ) ^ 3 := by positivity
  calc
    (8 / (N : ℝ) ^ 3) * (∑ m ∈ Finset.Icc 1 (N - 1), 1 / (m : ℝ) ^ 3 +
        ∑ m ∈ Finset.Icc 1 (N - 1), 1 / (m : ℝ) ^ 3)
      ≤ (8 / (N : ℝ) ^ 3) * (2 + 2) := mul_le_mul_of_nonneg_left (by linarith) h8pos
    _ = 32 / (N : ℝ) ^ 3 := by ring

/-- Mixed convolution bound $\sum_{l+m=N,\,l,m\ge 1} \frac{1}{l^3 m^2} \le \frac{16}{N^2}$ for
$N \ge 1$ (`\label{2.54}`). -/
theorem sum_antidiagonal_inv_cube_mul_sq_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ lm ∈ (Finset.antidiagonal N).filter (fun lm ↦ 1 ≤ lm.1 ∧ 1 ≤ lm.2),
      1 / ((lm.1 : ℝ) ^ 3 * (lm.2 : ℝ) ^ 2)) ≤ 16 / (N : ℝ) ^ 2 := by
  refine (Finset.sum_le_sum fun lm hlm ↦ ?_).trans (sum_antidiagonal_inv_sq_mul_sq_le hN)
  rcases Finset.mem_filter.mp hlm with ⟨_, hl1, hm1⟩
  have hl : (1 : ℝ) ≤ lm.1 := by exact_mod_cast hl1
  have hm_pos : (0 : ℝ) < (lm.2 : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hm1) 2
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by nlinarith) hm_pos.le)

/-- Positive triple antidiagonal
$\{(l, m, n) \in \mathbb{N}^3 \mid l, m, n \ge 1,\ l + m + n = N\}$. -/
def posAntidiag3 (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun t ↦
    t.1 + t.2.1 + t.2.2 = N

theorem posAntidiag3_def (N : ℕ) :
    posAntidiag3 N =
      (Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun t ↦
        t.1 + t.2.1 + t.2.2 = N := rfl

@[simp, grind =]
theorem mem_posAntidiag3_iff {N : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ posAntidiag3 N ↔ 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = N := by
  simp only [posAntidiag3_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma sum_posAntidiag3_eq_nested (g : ℕ → ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ t ∈ posAntidiag3 N, g t.1 t.2.1 t.2.2) =
      ∑ l ∈ Finset.Icc 1 (N - 1),
        ∑ mn ∈ (Finset.antidiagonal (N - l)).filter (fun mn : ℕ × ℕ ↦ 1 ≤ mn.1 ∧ 1 ≤ mn.2),
          g l mn.1 mn.2 := by
  let S := (Finset.Icc 1 (N - 1)).sigma
    (fun l ↦ (Finset.antidiagonal (N - l)).filter (fun mn : ℕ × ℕ ↦ 1 ≤ mn.1 ∧ 1 ≤ mn.2))
  have hsig :
      (∑ l ∈ Finset.Icc 1 (N - 1),
        ∑ mn ∈ (Finset.antidiagonal (N - l)).filter (fun mn : ℕ × ℕ ↦ 1 ≤ mn.1 ∧ 1 ≤ mn.2),
          g l mn.1 mn.2) =
        ∑ s ∈ S, g s.1 s.2.1 s.2.2 :=
    Finset.sum_sigma' (Finset.Icc 1 (N - 1))
      (fun l ↦ (Finset.antidiagonal (N - l)).filter (fun mn : ℕ × ℕ ↦ 1 ≤ mn.1 ∧ 1 ≤ mn.2))
      (fun l mn ↦ g l mn.1 mn.2)
  rw [hsig]
  symm
  refine Finset.sum_nbij (fun s ↦ (s.1, s.2.1, s.2.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs
    rcases Finset.mem_sigma.mp hs with ⟨hl, hmn⟩
    have hl1 : 1 ≤ s.1 := (Finset.mem_Icc.mp hl).1
    have hlN : s.1 ≤ N - 1 := (Finset.mem_Icc.mp hl).2
    rcases Finset.mem_filter.mp hmn with ⟨hanti, hm1, hn1⟩
    have hsum : s.2.1 + s.2.2 = N - s.1 := Finset.mem_antidiagonal.mp hanti
    exact Finset.mem_coe.mpr (mem_posAntidiag3_iff.mpr ⟨hl1, hm1, hn1, by dsimp; omega⟩)
  · intro a _ b _ h
    dsimp at h
    rcases a with ⟨la, ma, na⟩
    rcases b with ⟨lb, mb, nb⟩
    injection h with h1 h2
    injection h2 with h21 h22
    subst h1 h21 h22
    rfl
  · intro t ht
    rcases mem_posAntidiag3_iff.mp ht with ⟨hl1, hm1, hn1, hsum⟩
    refine ⟨⟨t.1, (t.2.1, t.2.2)⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ?_), rfl⟩
    refine ⟨Finset.mem_Icc.mpr ⟨hl1, by dsimp; omega⟩, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr (by dsimp; omega), hm1, hn1⟩

/-- Triple cubic convolution bound
$\sum_{l+m+n=N,\,l,m,n\ge 1} \frac{1}{l^3 m^3 n^3} \le \frac{1024}{N^3}$ for $N \ge 1$
(`\label{2.52}`). -/
theorem sum_posAntidiag3_inv_cube_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ t ∈ posAntidiag3 N, 1 / ((t.1 : ℝ) ^ 3 * (t.2.1 : ℝ) ^ 3 * (t.2.2 : ℝ) ^ 3)) ≤
      1024 / (N : ℝ) ^ 3 := by
  rw [sum_posAntidiag3_eq_nested (fun l m n ↦ 1 / ((l : ℝ) ^ 3 * (m : ℝ) ^ 3 * (n : ℝ) ^ 3)) N]
  have hinner : ∀ l ∈ Finset.Icc 1 (N - 1),
      (∑ mn ∈ (Finset.antidiagonal (N - l)).filter (fun mn ↦ 1 ≤ mn.1 ∧ 1 ≤ mn.2),
        1 / ((l : ℝ) ^ 3 * (mn.1 : ℝ) ^ 3 * (mn.2 : ℝ) ^ 3)) ≤
        32 * (1 / ((l : ℝ) ^ 3 * ((N - l : ℕ) : ℝ) ^ 3)) := by
    intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨_, hlN⟩
    have heq : ∀ mn : ℕ × ℕ, 1 / ((l : ℝ) ^ 3 * (mn.1 : ℝ) ^ 3 * (mn.2 : ℝ) ^ 3) =
        (1 / (l : ℝ) ^ 3) * (1 / ((mn.1 : ℝ) ^ 3 * (mn.2 : ℝ) ^ 3)) := fun _ ↦ by ring
    simp_rw [heq, ← Finset.mul_sum]
    have hb := sum_antidiagonal_inv_cube_mul_cube_le (N := N - l) (by omega)
    calc
      (1 / (l : ℝ) ^ 3) *
          ∑ mn ∈ (Finset.antidiagonal (N - l)).filter (fun mn ↦ 1 ≤ mn.1 ∧ 1 ≤ mn.2),
            1 / ((mn.1 : ℝ) ^ 3 * (mn.2 : ℝ) ^ 3)
        ≤ (1 / (l : ℝ) ^ 3) * (32 / ((N - l : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 32 * (1 / ((l : ℝ) ^ 3 * ((N - l : ℕ) : ℝ) ^ 3)) := by ring
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]
  have hout := sum_antidiagonal_inv_cube_mul_cube_le hN
  rw [sum_antidiagonal_pos_eq_sum_Icc (fun l m ↦ 1 / ((l : ℝ) ^ 3 * (m : ℝ) ^ 3)) N] at hout
  have hcomm : (∑ l ∈ Finset.Icc 1 (N - 1), 1 / ((l : ℝ) ^ 3 * ((N - l : ℕ) : ℝ) ^ 3)) =
      ∑ m ∈ Finset.Icc 1 (N - 1), 1 / (((N - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 3) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm]
  calc
    32 * ∑ m ∈ Finset.Icc 1 (N - 1), 1 / (((N - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 3)
      ≤ 32 * (32 / (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hout (by norm_num)
    _ = 1024 / (N : ℝ) ^ 3 := by ring

/-- Triple mixed convolution bound
$\sum_{l+m+n=N,\,l,m,n\ge 1} \frac{1}{l^3 m^2 n^3} \le \frac{256}{N^2}$ for $N \ge 1$
(`\label{2.53}`). -/
theorem sum_posAntidiag3_inv_cube_sq_cube_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ t ∈ posAntidiag3 N, 1 / ((t.1 : ℝ) ^ 3 * (t.2.1 : ℝ) ^ 2 * (t.2.2 : ℝ) ^ 3)) ≤
      256 / (N : ℝ) ^ 2 := by
  rw [sum_posAntidiag3_eq_nested (fun l m n ↦ 1 / ((l : ℝ) ^ 3 * (m : ℝ) ^ 2 * (n : ℝ) ^ 3)) N]
  have hinner : ∀ l ∈ Finset.Icc 1 (N - 1),
      (∑ mn ∈ (Finset.antidiagonal (N - l)).filter (fun mn ↦ 1 ≤ mn.1 ∧ 1 ≤ mn.2),
        1 / ((l : ℝ) ^ 3 * (mn.1 : ℝ) ^ 2 * (mn.2 : ℝ) ^ 3)) ≤
        16 * (1 / ((l : ℝ) ^ 3 * ((N - l : ℕ) : ℝ) ^ 2)) := by
    intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨_, hlN⟩
    have heq : ∀ mn : ℕ × ℕ, 1 / ((l : ℝ) ^ 3 * (mn.1 : ℝ) ^ 2 * (mn.2 : ℝ) ^ 3) =
        (1 / (l : ℝ) ^ 3) * (1 / ((mn.1 : ℝ) ^ 2 * (mn.2 : ℝ) ^ 3)) := fun _ ↦ by ring
    simp_rw [heq, ← Finset.mul_sum]
    have hswap : (∑ mn ∈ (Finset.antidiagonal (N - l)).filter (fun mn ↦ 1 ≤ mn.1 ∧ 1 ≤ mn.2),
        1 / ((mn.1 : ℝ) ^ 2 * (mn.2 : ℝ) ^ 3)) ≤ 16 / ((N - l : ℕ) : ℝ) ^ 2 := by
      rw [sum_antidiagonal_pos_eq_sum_Icc (fun m n ↦ 1 / ((m : ℝ) ^ 2 * (n : ℝ) ^ 3)) (N - l)]
      have hflip := sum_Icc_sub_eq_self
        (fun m ↦ 1 / (((N - l - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 2)) (N - l)
      have hrew : (∑ m ∈ Finset.Icc 1 (N - l - 1),
          1 / (((N - l - m : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 3)) =
          ∑ m ∈ Finset.Icc 1 (N - l - 1),
            1 / (((N - l - (N - l - m) : ℕ) : ℝ) ^ 3 * ((N - l - m : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := (Finset.mem_Icc.mp hm).2
        have hsub : N - l - (N - l - m) = m := by omega
        rw [hsub]
        ring
      have hrew2 : (∑ m ∈ Finset.Icc 1 (N - l - 1),
          1 / (((N - l - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 2)) =
          ∑ mn ∈ (Finset.antidiagonal (N - l)).filter (fun mn ↦ 1 ≤ mn.1 ∧ 1 ≤ mn.2),
            1 / ((mn.1 : ℝ) ^ 3 * (mn.2 : ℝ) ^ 2) :=
        (sum_antidiagonal_pos_eq_sum_Icc
          (fun m n ↦ 1 / ((m : ℝ) ^ 3 * (n : ℝ) ^ 2)) (N - l)).symm
      rw [hrew]
      rw [show (∑ m ∈ Finset.Icc 1 (N - l - 1),
          1 / (((N - l - (N - l - m) : ℕ) : ℝ) ^ 3 * ((N - l - m : ℕ) : ℝ) ^ 2)) =
          ∑ m ∈ Finset.Icc 1 (N - l - 1),
            (fun k ↦ 1 / (((N - l - k : ℕ) : ℝ) ^ 3 * (k : ℝ) ^ 2)) (N - l - m) from rfl,
        hflip, hrew2]
      exact sum_antidiagonal_inv_cube_mul_sq_le (N := N - l) (by omega)
    calc
      (1 / (l : ℝ) ^ 3) *
          ∑ mn ∈ (Finset.antidiagonal (N - l)).filter (fun mn ↦ 1 ≤ mn.1 ∧ 1 ≤ mn.2),
            1 / ((mn.1 : ℝ) ^ 2 * (mn.2 : ℝ) ^ 3)
        ≤ (1 / (l : ℝ) ^ 3) * (16 / ((N - l : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hswap (by positivity)
      _ = 16 * (1 / ((l : ℝ) ^ 3 * ((N - l : ℕ) : ℝ) ^ 2)) := by ring
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]
  have hout : (∑ l ∈ Finset.Icc 1 (N - 1), 1 / ((l : ℝ) ^ 3 * ((N - l : ℕ) : ℝ) ^ 2)) ≤
      16 / (N : ℝ) ^ 2 := by
    rw [← sum_Icc_sub_eq_self (fun l ↦ 1 / ((l : ℝ) ^ 3 * ((N - l : ℕ) : ℝ) ^ 2)) N]
    have hsub : (∑ m ∈ Finset.Icc 1 (N - 1),
        1 / (((N - m : ℕ) : ℝ) ^ 3 * ((N - (N - m) : ℕ) : ℝ) ^ 2)) =
        ∑ m ∈ Finset.Icc 1 (N - 1), 1 / (((N - m : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN := (Finset.mem_Icc.mp hm).2
      have hsub_eq : N - (N - m) = m := by omega
      rw [hsub_eq]
    rw [hsub, ← sum_antidiagonal_pos_eq_sum_Icc (fun l m ↦ 1 / ((l : ℝ) ^ 3 * (m : ℝ) ^ 2)) N]
    exact sum_antidiagonal_inv_cube_mul_sq_le hN
  calc
    16 * ∑ l ∈ Finset.Icc 1 (N - 1), 1 / ((l : ℝ) ^ 3 * ((N - l : ℕ) : ℝ) ^ 2)
      ≤ 16 * (16 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hout (by norm_num)
    _ = 256 / (N : ℝ) ^ 2 := by ring

/-- Unified universal constant $c > 0$ bounding all five discrete convolution sums
(`\label{2.51}`–`\label{2.53}`) for every $N \ge 1$. -/
theorem exists_discrete_convolution_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ lm ∈ (Finset.antidiagonal N).filter (fun lm ↦ 1 ≤ lm.1 ∧ 1 ≤ lm.2),
        1 / ((lm.1 : ℝ) ^ 3 * (lm.2 : ℝ) ^ 3)) ≤ c / (N : ℝ) ^ 3 ∧
      (∑ lm ∈ (Finset.antidiagonal N).filter (fun lm ↦ 1 ≤ lm.1 ∧ 1 ≤ lm.2),
        1 / ((lm.1 : ℝ) ^ 2 * (lm.2 : ℝ) ^ 2)) ≤ c / (N : ℝ) ^ 2 ∧
      (∑ lm ∈ (Finset.antidiagonal N).filter (fun lm ↦ 1 ≤ lm.1 ∧ 1 ≤ lm.2),
        1 / ((lm.1 : ℝ) ^ 3 * (lm.2 : ℝ) ^ 2)) ≤ c / (N : ℝ) ^ 2 ∧
      (∑ t ∈ posAntidiag3 N,
        1 / ((t.1 : ℝ) ^ 3 * (t.2.1 : ℝ) ^ 3 * (t.2.2 : ℝ) ^ 3)) ≤ c / (N : ℝ) ^ 3 ∧
      (∑ t ∈ posAntidiag3 N,
        1 / ((t.1 : ℝ) ^ 3 * (t.2.1 : ℝ) ^ 2 * (t.2.2 : ℝ) ^ 3)) ≤ c / (N : ℝ) ^ 2 := by
  refine ⟨1024, by norm_num, fun N hN ↦ ?_⟩
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hN) 2
  have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hN) 3
  refine ⟨(sum_antidiagonal_inv_cube_mul_cube_le hN).trans
      (div_le_div_of_nonneg_right (by norm_num) hN3.le),
    (sum_antidiagonal_inv_sq_mul_sq_le hN).trans
      (div_le_div_of_nonneg_right (by norm_num) hN2.le),
    (sum_antidiagonal_inv_cube_mul_sq_le hN).trans
      (div_le_div_of_nonneg_right (by norm_num) hN2.le),
    sum_posAntidiag3_inv_cube_le hN,
    (sum_posAntidiag3_inv_cube_sq_cube_le hN).trans
      (div_le_div_of_nonneg_right (by norm_num) hN2.le)⟩

end DiscreteConvolutions

/-! ### 2. Binomial Identities and Half-Integer Binomial Bounds (`\label{formula1}`, `\label{12n}`)
-/

section BinomialIdentities

private lemma two_mul_succ_ringChoose_half (n : ℕ) :
    2 * ((n : ℝ) + 1) * Ring.choose (1 / 2 : ℝ) (n + 1) = Ring.choose (-1 / 2 : ℝ) n := by
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfact_ne
  have hlhs : (n.factorial : ℝ) * (2 * ((n : ℝ) + 1) * Ring.choose (1 / 2 : ℝ) (n + 1)) =
      2 * (((n + 1).factorial : ℝ) * Ring.choose (1 / 2 : ℝ) (n + 1)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
  rw [hlhs, factorial_mul_ringChoose_eq_fallingProd, factorial_mul_ringChoose_eq_fallingProd,
    Finset.prod_range_succ']
  have hprod : (∏ k ∈ Finset.range n, ((1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ))) =
      ∏ k ∈ Finset.range n, ((-1 / 2 : ℝ) - (k : ℝ)) :=
    Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
  rw [Nat.cast_zero, sub_zero, hprod]
  ring

/-- Alternating partition-sum identity for $\binom{1/2}{j}$ (`\label{formula1}`, part (1)):
for every $n \ge 1$,
$\sum_{m=1}^n \sum_{\lambda \in \pi(n,m)} \frac{(-1)^m m!}{\lambda_1!\cdots\lambda_n!}
\prod_{j=1}^n \binom{1/2}{j}^{\lambda_j} = 2(n+1)\binom{1/2}{n+1}$. -/
theorem sum_partitionSet_alternating_half_binom {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Icc 1 n, ∑ lam ∈ partitionSet n m,
      ((-1 : ℝ) ^ m * (m.factorial : ℝ) / ∏ j : Fin n, ((lam j).factorial : ℝ)) *
        ∏ j : Fin n, Ring.choose (1 / 2 : ℝ) ((j : ℕ) + 1) ^ (lam j)) =
      2 * ((n : ℝ) + 1) * Ring.choose (1 / 2 : ℝ) (n + 1) := by
  let g : ℝ[X] := ∑ j ∈ Finset.Icc 1 n, C (Ring.choose (1 / 2 : ℝ) j) * X ^ j
  let h : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (Ring.choose (-1 / 2 : ℝ) k) * X ^ k
  let q : ℝ[X] := ∑ m ∈ Finset.range (n + 1), (-g) ^ m
  have hg_coeff {i : ℕ} (hi : i ≤ n) : (1 + g).coeff i = Ring.choose (1 / 2 : ℝ) i := by
    rw [coeff_add, coeff_one]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [g, coeff_X_pow]
    · have hne : i ≠ 0 := hipos.ne'
      simp only [hne, ↓reduceIte, zero_add]
      exact coeff_sum_Icc_monomial (Ring.choose (1 / 2 : ℝ) ·) hipos hi
  have hh_coeff {j : ℕ} (hj : j ≤ n) : h.coeff j = Ring.choose (-1 / 2 : ℝ) j := by
    simp only [h, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    have hlt : j < n + 1 := by omega
    simp [hlt]
  have h1g_h {k : ℕ} (hk : k ≤ n) : ((1 + g) * h).coeff k = (1 : ℝ[X]).coeff k := by
    rw [coeff_mul]
    have hcongr : (∑ ij ∈ Finset.antidiagonal k, (1 + g).coeff ij.1 * h.coeff ij.2) =
        ∑ ij ∈ Finset.antidiagonal k,
          Ring.choose (1 / 2 : ℝ) ij.1 * Ring.choose (-1 / 2 : ℝ) ij.2 := by
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hij
      rw [hg_coeff (by omega), hh_coeff (by omega)]
    rw [hcongr, ← Ring.add_choose_eq k (Commute.all _ _)]
    have hzero : (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 := by norm_num
    rw [hzero, Ring.choose_zero_ite ℝ k, coeff_one]
  have hgeom : ∀ M : ℕ, (1 + g) * (∑ m ∈ Finset.range (M + 1), (-g) ^ m) =
      1 - (-g) ^ (M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ (-g) (M + 1)]
      ring
  have hg_dvd : X ∣ (-g) := by
    rw [dvd_neg]
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨t, rfl⟩
    exact ⟨C (Ring.choose (1 / 2 : ℝ) (t + 1)) * X ^ t, by rw [pow_succ']; ring⟩
  have hpow_coeff_zero {k : ℕ} (hk : k ≤ n) : ((-g) ^ (n + 1)).coeff k = 0 := by
    rcases pow_dvd_pow_of_dvd hg_dvd (n + 1) with ⟨r, hr⟩
    rw [hr, mul_comm, coeff_mul_X_pow']
    have hle : ¬ n + 1 ≤ k := by omega
    simp [hle]
  have h1g_q {k : ℕ} (hk : k ≤ n) : ((1 + g) * q).coeff k = (1 : ℝ[X]).coeff k := by
    dsimp [q]
    rw [hgeom n, coeff_sub, hpow_coeff_zero hk, sub_zero]
  have hdiff_zero : ∀ k ≤ n, (h - q).coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hprod0 : ((1 + g) * (h - q)).coeff k = 0 := by
        rw [mul_sub, coeff_sub, h1g_h hk, h1g_q hk, sub_self]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (1 + g).coeff i * (h - q).coeff j) k, Finset.sum_range_succ'] at hprod0
      have htail0 : ∑ i ∈ Finset.range k,
          (1 + g).coeff (i + 1) * (h - q).coeff (k - (i + 1)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hlt : k - (i + 1) < k := by
          have := Finset.mem_range.mp hi; omega
        rw [ih _ hlt (by omega), mul_zero]
      rw [htail0, zero_add, tsub_zero, hg_coeff (Nat.zero_le n),
        Ring.choose_zero_right, one_mul] at hprod0
      exact hprod0
  have hqn : q.coeff n = h.coeff n := by
    have := hdiff_zero n le_rfl
    rw [coeff_sub] at this
    linarith
  have hq_expand : q.coeff n = ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (g ^ m).coeff n := by
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    simp only [q, hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 n), pow_zero,
      coeff_add, coeff_one, show n ≠ 0 by omega, ↓reduceIte, zero_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [neg_eq_neg_one_mul g, mul_pow, ← C_1, ← C_neg, ← C_pow, coeff_C_mul]
  rw [two_mul_succ_ringChoose_half n, ← hh_coeff le_rfl, ← hqn, hq_expand]
  symm
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_pow_sum_Icc_eq_sum_partitionSet n m (Ring.choose (1 / 2 : ℝ) ·), Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  ring

/-- Universal positive lower constant $c_1 = 1 / 4$ in `\label{12n}`. -/
def halfBinomLowerConst : ℝ := 1 / 4

theorem halfBinomLowerConst_def : halfBinomLowerConst = 1 / 4 := rfl

/-- Positivity of `halfBinomLowerConst`. -/
theorem halfBinomLowerConst_pos : 0 < halfBinomLowerConst := by
  rw [halfBinomLowerConst_def]; norm_num

/-- Universal positive upper constant $c_2 = 1$ in `\label{12n}`. -/
def halfBinomUpperConst : ℝ := 1

theorem halfBinomUpperConst_def : halfBinomUpperConst = 1 := rfl

/-- Positivity of `halfBinomUpperConst`. -/
theorem halfBinomUpperConst_pos : 0 < halfBinomUpperConst := by
  rw [halfBinomUpperConst_def]; norm_num

private lemma half_binom_eq_centralBinom :
    ∀ {n : ℕ}, 1 ≤ n →
      (-1 : ℝ) ^ (n - 1) * Ring.choose (1 / 2 : ℝ) n =
        (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) - 1) * (4 : ℝ) ^ n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Nat.centralBinom_eq_two_mul_choose]
    norm_num
  | succ k hk ih =>
    have hrec_lhs : (-1 : ℝ) ^ k * Ring.choose (1 / 2 : ℝ) (k + 1) =
        ((-1 : ℝ) ^ (k - 1) * Ring.choose (1 / 2 : ℝ) k) *
          ((2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) := by
      have hfact_ne : ((k + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      apply mul_left_cancel₀ hfact_ne
      have h1 : ((k + 1).factorial : ℝ) * ((-1 : ℝ) ^ k * Ring.choose (1 / 2 : ℝ) (k + 1)) =
          (-1 : ℝ) ^ k * (((k + 1).factorial : ℝ) * Ring.choose (1 / 2 : ℝ) (k + 1)) := by ring
      rw [h1, factorial_mul_ringChoose_eq_fallingProd, Finset.prod_range_succ,
        ← factorial_mul_ringChoose_eq_fallingProd, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨t, rfl⟩
      have hpow_neg : (-1 : ℝ) ^ (t + 1) = -((-1 : ℝ) ^ (t + 1 - 1)) := by
        simp only [Nat.add_sub_cancel, pow_succ (-1 : ℝ)]
        ring
      have hk1_ne : ((t + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1_ne]
      rw [hpow_neg]
      push_cast
      ring
    have hcb : (Nat.centralBinom (k + 1) : ℝ) =
        (Nat.centralBinom k : ℝ) * (2 * (2 * (k : ℝ) + 1)) / ((k : ℝ) + 1) := by
      have hnat : ((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ) =
          ((2 * (2 * k + 1) * Nat.centralBinom k : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk1_ne
      push_cast at hnat
      calc
        ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ)
          = (Nat.centralBinom k : ℝ) * (2 * (2 * (k : ℝ) + 1)) := by linarith
        _ = ((k : ℝ) + 1) * ((Nat.centralBinom k : ℝ) * (2 * (2 * (k : ℝ) + 1)) /
              ((k : ℝ) + 1)) := by field_simp [hk1_ne]
    simp only [Nat.add_sub_cancel]
    rw [hrec_lhs, ih, hcb]
    have hk_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hden1 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
    have hden2 : (k : ℝ) + 1 ≠ 0 := by linarith
    have hden3 : 2 * ((k : ℝ) + 1) - 1 ≠ 0 := by linarith
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    push_cast
    rw [pow_succ (4 : ℝ) k]
    field_simp [hden1, hden2, hden3, h4]
    ring

private lemma centralBinom_div_four_pow_sq_bounds :
    ∀ {n : ℕ}, 1 ≤ n →
      1 / (4 * (n : ℝ)) ≤ ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n) ^ 2 ∧
        ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n) ^ 2 ≤ 1 / (3 * (n : ℝ) + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Nat.centralBinom_eq_two_mul_choose]
    norm_num
  | succ k hk ih =>
    have hstep : (Nat.centralBinom (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) =
        ((Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k) *
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
      have hnat : ((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ) =
          ((2 * (2 * k + 1) * Nat.centralBinom k : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      push_cast at hnat
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2k2_ne : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      have h4_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
      rw [pow_succ (4 : ℝ) k]
      field_simp [hk1_ne, h2k2_ne, h4_ne]
      nlinarith
    rw [hstep, mul_pow]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    push_cast
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.1 (sq_nonneg _))
      rw [div_pow, div_mul_div_comm, one_mul,
        div_le_div_iff₀ (by positivity) (mul_pos (by positivity) (pow_pos (by positivity) 2))]
      nlinarith
    · refine (mul_le_mul_of_nonneg_right ih.2 (sq_nonneg _)).trans ?_
      rw [div_pow, div_mul_div_comm, one_mul,
        div_le_div_iff₀ (mul_pos (by positivity) (pow_pos (by positivity) 2)) (by positivity)]
      nlinarith

/-- Two-sided algebraic decay of $(-1)^{n-1}\binom{1/2}{n}$ (`\label{12n}`): for every $n \ge 1$,
$\frac{c_1}{n^{3/2}} \le (-1)^{n-1}\binom{1/2}{n} \le \frac{c_2}{n^{3/2}}$. -/
theorem half_binom_abs_bounds {n : ℕ} (hn : 1 ≤ n) :
    halfBinomLowerConst / (n : ℝ) ^ (3 / 2 : ℝ) ≤
      (-1 : ℝ) ^ (n - 1) * Ring.choose (1 / 2 : ℝ) n ∧
    (-1 : ℝ) ^ (n - 1) * Ring.choose (1 / 2 : ℝ) n ≤
      halfBinomUpperConst / (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [halfBinomLowerConst_def, halfBinomUpperConst_def, half_binom_eq_centralBinom hn]
  set u : ℝ := (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n
  have hu_nonneg : 0 ≤ u := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases centralBinom_div_four_pow_sq_bounds hn with ⟨hlow_sq, hhigh_sq⟩
  have hsqrt_n : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hu_low : 1 / (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ u := by
    have hsq : (1 / (2 * (n : ℝ) ^ (1 / 2 : ℝ))) ^ 2 ≤ u ^ 2 := by
      rw [div_pow, one_pow, mul_pow, hsqrt_n, show (2 : ℝ) ^ 2 * (n : ℝ) = 4 * (n : ℝ) by ring]
      exact hlow_sq
    nlinarith [sq_nonneg (u - 1 / (2 * (n : ℝ) ^ (1 / 2 : ℝ))),
      show (0 : ℝ) ≤ 1 / (2 * (n : ℝ) ^ (1 / 2 : ℝ)) by positivity]
  have hu_high : u ≤ 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq_rhs : (1 / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      rw [div_pow, one_pow, hsqrt_n]
    have hsq : u ^ 2 ≤ (1 / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [hsq_rhs]
      have h3 : (n : ℝ) ≤ 3 * (n : ℝ) + 1 := by linarith
      exact hhigh_sq.trans (one_div_le_one_div_of_le hn_pos h3)
    nlinarith [sq_nonneg (1 / (n : ℝ) ^ (1 / 2 : ℝ) - u),
      show (0 : ℝ) ≤ 1 / (n : ℝ) ^ (1 / 2 : ℝ) by positivity]
  have hrpow32 : (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hrew : (Nat.centralBinom n : ℝ) / ((2 * (n : ℝ) - 1) * (4 : ℝ) ^ n) =
      u / (2 * (n : ℝ) - 1) := by
    dsimp [u]; rw [div_div, mul_comm (4 ^ n : ℝ)]
  rw [hrew]
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  constructor
  · calc
      (1 / 4 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
        = (1 / (2 * (n : ℝ) ^ (1 / 2 : ℝ))) / (2 * (n : ℝ)) := by
          rw [← hrpow32]; field_simp [hn_pos.ne']; ring
      _ ≤ u / (2 * (n : ℝ)) := div_le_div_of_nonneg_right hu_low (by positivity)
      _ ≤ u / (2 * (n : ℝ) - 1) :=
          div_le_div_of_nonneg_left hu_nonneg h2n1_pos (by linarith)
  · calc
      u / (2 * (n : ℝ) - 1)
        ≤ u / (n : ℝ) := div_le_div_of_nonneg_left hu_nonneg hn_pos (by linarith)
      _ ≤ (1 / (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hu_high hn_pos.le
      _ = 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by rw [div_div, mul_comm, hrpow32]

/-- Direct absolute-value version of `half_binom_abs_bounds` (`\label{12n}`): for every $n \ge 1$,
$\frac{c_1}{n^{3/2}} \le \left|\binom{1/2}{n}\right| \le \frac{c_2}{n^{3/2}}$. -/
theorem abs_ringChoose_half_bounds {n : ℕ} (hn : 1 ≤ n) :
    halfBinomLowerConst / (n : ℝ) ^ (3 / 2 : ℝ) ≤ |Ring.choose (1 / 2 : ℝ) n| ∧
      |Ring.choose (1 / 2 : ℝ) n| ≤ halfBinomUpperConst / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hb := half_binom_abs_bounds hn
  have hlow_pos : 0 < halfBinomLowerConst / (n : ℝ) ^ (3 / 2 : ℝ) :=
    div_pos halfBinomLowerConst_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have habs : |(-1 : ℝ) ^ (n - 1) * Ring.choose (1 / 2 : ℝ) n| = |Ring.choose (1 / 2 : ℝ) n| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_pos (hlow_pos.trans_le hb.1)]
  exact hb

end BinomialIdentities

/-! ### 3. Partition Product Decay Estimates (`\label{lem:comb}`) -/

section CombPartitionBounds

/-- Threshold function $L_0(p) = e^{2p}$ in `\label{lem:comb}`. -/
def combThreshold (p : ℝ) : ℝ := Real.exp (2 * p)

theorem combThreshold_def (p : ℝ) : combThreshold p = Real.exp (2 * p) := rfl

/-- For $p > 0$, `1 < combThreshold p`. -/
theorem one_lt_combThreshold {p : ℝ} (hp : 0 < p) : 1 < combThreshold p := by
  rw [combThreshold_def, Real.one_lt_exp_iff]
  linarith

private lemma partitionSet_prod_ge_div_three {l m : ℕ} (hl : 2 ≤ l)
    (hm_top : m ≤ Nat.floor (Real.sqrt (l : ℝ) / Real.sqrt 3))
    {lam : Fin l → ℕ} (hlam : lam ∈ partitionSet l m) :
    (l : ℝ) / 3 ≤ ∏ j : Fin l, (((j : ℕ) + 1 : ℝ) ^ (lam j)) := by
  rcases mem_partitionSet_iff.mp hlam with ⟨hmsum, hlsum⟩
  let mbar : ℕ := Nat.floor (Real.sqrt (l : ℝ) / Real.sqrt 3)
  have hmbar_le : (mbar : ℝ) ≤ Real.sqrt (l : ℝ) / Real.sqrt 3 :=
    Nat.floor_le (by positivity)
  have hmbar_lt : Real.sqrt (l : ℝ) / Real.sqrt 3 < (mbar : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmbar_sq : (mbar : ℝ) ^ 2 ≤ (l : ℝ) / 3 := by
    have h1 := mul_self_le_mul_self (by positivity) hmbar_le
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg l),
      Real.mul_self_sqrt (by norm_num)] at h1
    nlinarith
  have hmbar1_sq : (l : ℝ) / 3 < ((mbar : ℝ) + 1) ^ 2 := by
    have h1 := mul_self_lt_mul_self (by positivity) hmbar_lt
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg l),
      Real.mul_self_sqrt (by norm_num)] at h1
    nlinarith
  let Big : Finset (Fin l) :=
    Finset.univ.filter fun j : Fin l ↦ mbar + 1 ≤ (j : ℕ) + 1 ∧ 1 ≤ lam j
  have hsmall_bound : ∑ j ∈ Finset.univ \ Big, ((j : ℕ) + 1) * lam j ≤ mbar ^ 2 := by
    have hterm : ∀ j ∈ Finset.univ \ Big, ((j : ℕ) + 1) * lam j ≤ mbar * lam j := by
      intro j hj
      have hnot : ¬ (mbar + 1 ≤ (j : ℕ) + 1 ∧ 1 ≤ lam j) := by
        simpa [Big] using (Finset.mem_sdiff.mp hj).2
      by_cases h0 : lam j = 0
      · simp [h0]
      · have hjle : (j : ℕ) + 1 ≤ mbar := by omega
        exact Nat.mul_le_mul_right _ hjle
    calc
      ∑ j ∈ Finset.univ \ Big, ((j : ℕ) + 1) * lam j
        ≤ ∑ j ∈ Finset.univ \ Big, mbar * lam j := Finset.sum_le_sum hterm
      _ ≤ ∑ j : Fin l, mbar * lam j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
      _ = mbar * m := by rw [← Finset.mul_sum, hmsum]
      _ ≤ mbar * mbar := Nat.mul_le_mul_left mbar hm_top
      _ = mbar ^ 2 := (sq mbar).symm
  have hBig_nonempty : Big.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : Finset.univ \ Big = Finset.univ := by simp [hemp]
    rw [hall, hlsum] at hsmall_bound
    have hreal : (l : ℝ) ≤ (mbar : ℝ) ^ 2 := by exact_mod_cast hsmall_bound
    have hl_real : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hone_le_factor : ∀ j : Fin l, (1 : ℝ) ≤ (((j : ℕ) + 1 : ℝ) ^ (lam j)) := fun j ↦
    one_le_pow₀ (by have hnat : 1 ≤ (j : ℕ) + 1 := Nat.succ_pos _; exact_mod_cast hnat)
  have hnonneg_factor : ∀ j : Fin l, (0 : ℝ) ≤ (((j : ℕ) + 1 : ℝ) ^ (lam j)) := fun j ↦
    pow_nonneg (by positivity) _
  by_cases hcard1 : Big.card = 1
  · rcases Finset.card_eq_one.mp hcard1 with ⟨j₀, hj₀Big⟩
    have hj₀_mem : j₀ ∈ Big := hj₀Big ▸ Finset.mem_singleton_self j₀
    rcases (Finset.mem_filter.mp hj₀_mem).2 with ⟨hj₀_ge, hj₀_lam⟩
    have hsingle : (((j₀ : ℕ) + 1 : ℝ) ^ (lam j₀)) ≤
        ∏ j : Fin l, (((j : ℕ) + 1 : ℝ) ^ (lam j)) := by
      have hsub : ({j₀} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_singleton (fun j : Fin l ↦ (((j : ℕ) + 1 : ℝ) ^ (lam j))) j₀]
      exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun j _ ↦ hnonneg_factor j) (fun j _ _ ↦ hone_le_factor j)
    by_cases hlam1 : lam j₀ = 1
    · have hsplit : ∑ j : Fin l, ((j : ℕ) + 1) * lam j =
          ∑ j ∈ Finset.univ \ Big, ((j : ℕ) + 1) * lam j + ((j₀ : ℕ) + 1) * lam j₀ := by
        rw [hj₀Big]
        have hsdiff : Finset.univ \ ({j₀} : Finset (Fin l)) = Finset.univ.erase j₀ := by
          ext x; simp [and_comm]
        rw [hsdiff, add_comm]
        exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)).symm
      rw [hlsum, hlam1, mul_one] at hsplit
      have hl_le : l ≤ mbar ^ 2 + ((j₀ : ℕ) + 1) := by omega
      have hl_real : (l : ℝ) ≤ (mbar : ℝ) ^ 2 + ((j₀ : ℕ) + 1 : ℝ) := by exact_mod_cast hl_le
      have hj₀_bound : (l : ℝ) / 3 ≤ (((j₀ : ℕ) + 1 : ℝ) ^ (lam j₀)) := by
        rw [hlam1, pow_one]; linarith
      exact hj₀_bound.trans hsingle
    · have hlam2 : 2 ≤ lam j₀ := by omega
      have hj₀_base : (mbar : ℝ) + 1 ≤ ((j₀ : ℕ) + 1 : ℝ) := by exact_mod_cast hj₀_ge
      have hj₀_one : (1 : ℝ) ≤ ((j₀ : ℕ) + 1 : ℝ) := by
        have hnat : 1 ≤ (j₀ : ℕ) + 1 := Nat.succ_pos _
        exact_mod_cast hnat
      have hpow2 : (((j₀ : ℕ) + 1 : ℝ) ^ 2) ≤ (((j₀ : ℕ) + 1 : ℝ) ^ (lam j₀)) :=
        pow_le_pow_right₀ hj₀_one hlam2
      have hsq_le : ((mbar : ℝ) + 1) ^ 2 ≤ (((j₀ : ℕ) + 1 : ℝ) ^ 2) :=
        pow_le_pow_left₀ (by positivity) hj₀_base 2
      linarith
  · have hcard2 : 1 < Big.card := by
      have hpos_card : 0 < Big.card := Finset.card_pos.mpr hBig_nonempty
      omega
    rcases Finset.one_lt_card.mp hcard2 with ⟨j₁, hj₁, j₂, hj₂, hne⟩
    rcases (Finset.mem_filter.mp hj₁).2 with ⟨hj₁_ge, hj₁_lam⟩
    rcases (Finset.mem_filter.mp hj₂).2 with ⟨hj₂_ge, hj₂_lam⟩
    have hpair_le : (((j₁ : ℕ) + 1 : ℝ) ^ (lam j₁)) * (((j₂ : ℕ) + 1 : ℝ) ^ (lam j₂)) ≤
        ∏ j : Fin l, (((j : ℕ) + 1 : ℝ) ^ (lam j)) := by
      rw [← Finset.prod_pair hne (f := fun j : Fin l ↦ (((j : ℕ) + 1 : ℝ) ^ (lam j)))]
      exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun j _ ↦ hnonneg_factor j) (fun j _ _ ↦ hone_le_factor j)
    have hj₁_1 : (1 : ℝ) ≤ ((j₁ : ℕ) + 1 : ℝ) := by
      have : (1 : ℕ) ≤ (j₁ : ℕ) + 1 := Nat.succ_pos _
      exact_mod_cast this
    have hj₂_1 : (1 : ℝ) ≤ ((j₂ : ℕ) + 1 : ℝ) := by
      have : (1 : ℕ) ≤ (j₂ : ℕ) + 1 := Nat.succ_pos _
      exact_mod_cast this
    have hb1 : (mbar : ℝ) + 1 ≤ (((j₁ : ℕ) + 1 : ℝ) ^ (lam j₁)) := by
      calc
        (mbar : ℝ) + 1 ≤ ((j₁ : ℕ) + 1 : ℝ) := by exact_mod_cast hj₁_ge
        _ = ((j₁ : ℕ) + 1 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (((j₁ : ℕ) + 1 : ℝ) ^ (lam j₁)) := pow_le_pow_right₀ hj₁_1 hj₁_lam
    have hb2 : (mbar : ℝ) + 1 ≤ (((j₂ : ℕ) + 1 : ℝ) ^ (lam j₂)) := by
      calc
        (mbar : ℝ) + 1 ≤ ((j₂ : ℕ) + 1 : ℝ) := by exact_mod_cast hj₂_ge
        _ = ((j₂ : ℕ) + 1 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (((j₂ : ℕ) + 1 : ℝ) ^ (lam j₂)) := pow_le_pow_right₀ hj₂_1 hj₂_lam
    have hmul_ge : ((mbar : ℝ) + 1) ^ 2 ≤
        (((j₁ : ℕ) + 1 : ℝ) ^ (lam j₁)) * (((j₂ : ℕ) + 1 : ℝ) ^ (lam j₂)) := by
      rw [sq]
      exact mul_le_mul hb1 hb2 (by positivity) (by positivity)
    linarith

private lemma prod_inv_rpow_le_one {l : ℕ} {p : ℝ} (hp : 0 < p) (lam : Fin l → ℕ) :
    ∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p ≤ 1 := by
  refine Finset.prod_le_one₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
  have hge1 : (1 : ℝ) ≤ (((j : ℕ) + 1 : ℝ) ^ (lam j)) :=
    one_le_pow₀ (by have hnat : 1 ≤ (j : ℕ) + 1 := Nat.succ_pos _; exact_mod_cast hnat)
  have hdiv_le : 1 / (((j : ℕ) + 1 : ℝ) ^ (lam j)) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
  exact (Real.rpow_le_rpow (by positivity) hdiv_le hp.le).trans (by rw [Real.one_rpow])

private lemma prod_inv_rpow_eq_one_div_prod_rpow (l : ℕ) (p : ℝ) (lam : Fin l → ℕ) :
    (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p) =
      (1 / ∏ j : Fin l, (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p := by
  have h1 : ∀ j : Fin l,
      (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p =
        ((((j : ℕ) + 1 : ℝ) ^ (lam j)) ^ p)⁻¹ := fun j ↦ by
    rw [one_div, Real.inv_rpow (by positivity)]
  have h2 : (∏ j : Fin l, ((((j : ℕ) + 1 : ℝ) ^ (lam j)) ^ p)⁻¹) =
      (∏ j : Fin l, (((j : ℕ) + 1 : ℝ) ^ (lam j)) ^ p)⁻¹ := by
    simp [Finset.prod_inv_distrib]
  have hprod_rpow : (∏ j : Fin l, (((j : ℕ) + 1 : ℝ) ^ (lam j)) ^ p) =
      (∏ j : Fin l, (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p := by
    have hgen : ∀ s : Finset (Fin l),
        (∏ j ∈ s, (((j : ℕ) + 1 : ℝ) ^ (lam j)) ^ p) =
          (∏ j ∈ s, (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih,
          Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)]
    exact hgen Finset.univ
  rw [Finset.prod_congr rfl fun j _ ↦ h1 j, h2, hprod_rpow, one_div,
    Real.inv_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity)]

/-- Partition product decay for $p > 0$, $l \ge 2$, $m \le \lfloor\sqrt{l}/\sqrt{3}\rfloor$, and
$\lambda \in \pi(l, m)$ (`\label{E:comb1}`):
$\prod_{n=1}^l (1 / n^{\lambda_n})^p \le 3^p / l^p$. -/
theorem partitionSet_prod_inv_rpow_le_of_le_sqrt {p : ℝ} (hp : 0 < p) {l m : ℕ} (hl : 2 ≤ l)
    (hm_top : m ≤ Nat.floor (Real.sqrt (l : ℝ) / Real.sqrt 3))
    {lam : Fin l → ℕ} (hlam : lam ∈ partitionSet l m) :
    (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p) ≤ (3 : ℝ) ^ p / (l : ℝ) ^ p := by
  have hl_pos : (0 : ℝ) < l := by positivity
  have hprod_pos : 0 < ∏ j : Fin l, (((j : ℕ) + 1 : ℝ) ^ (lam j)) :=
    Finset.prod_pos fun j _ ↦ by positivity
  rw [prod_inv_rpow_eq_one_div_prod_rpow, ← Real.div_rpow (by norm_num) hl_pos.le]
  refine Real.rpow_le_rpow (by positivity) ?_ hp.le
  rw [div_le_div_iff₀ hprod_pos hl_pos]
  linarith [partitionSet_prod_ge_div_three hl hm_top hlam]

/-- Partition product decay weighted by $L^{-(m-1)}$ (`\label{E:comb2}`): for $p > 0$,
$L \ge L_0(p)$, $l \ge 2$, and $\lambda \in \pi(l, m)$,
$\frac{1}{L^{m-1}} \prod_{n=1}^l (1/n^{\lambda_n})^p \le 3^p / l^p$. -/
theorem partitionSet_inv_pow_sub_one_prod_le {p L : ℝ} (hp : 0 < p) (hL : combThreshold p ≤ L)
    {l m : ℕ} (hl : 2 ≤ l) {lam : Fin l → ℕ} (hlam : lam ∈ partitionSet l m) :
    (1 / L ^ (m - 1)) * (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p) ≤
      (3 : ℝ) ^ p / (l : ℝ) ^ p := by
  have hL1 : 1 < L := (one_lt_combThreshold hp).trans_le hL
  let mbar : ℕ := Nat.floor (Real.sqrt (l : ℝ) / Real.sqrt 3)
  by_cases hm_le : m ≤ mbar
  · have hinv : 1 / L ^ (m - 1) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ hL1.le) (by positivity)
    calc
      (1 / L ^ (m - 1)) * (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p)
        ≤ 1 * (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p) :=
          mul_le_mul_of_nonneg_right hinv (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ ≤ (3 : ℝ) ^ p / (l : ℝ) ^ p := by
          rw [one_mul]
          exact partitionSet_prod_inv_rpow_le_of_le_sqrt hp hl hm_le hlam
  · have hm_gt : mbar + 1 ≤ m := by omega
    let k : ℕ := m - 1
    have hk1 : (mbar : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : mbar + 1 ≤ k + 1 := by omega
      exact_mod_cast this
    have hlt_mbar : Real.sqrt (l : ℝ) / Real.sqrt 3 < (k : ℝ) + 1 :=
      (Nat.lt_floor_add_one _).trans_le hk1
    have hl_le_exp : (l : ℝ) ≤ 3 * (Real.exp (k : ℝ)) ^ 2 := by
      have hsq := mul_self_lt_mul_self (by positivity) hlt_mbar
      rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg l),
        Real.mul_self_sqrt (by norm_num)] at hsq
      have hexp : (k : ℝ) + 1 ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
      have hexp_sq : ((k : ℝ) + 1) ^ 2 ≤ (Real.exp (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp 2
      nlinarith
    have hrpow : (l : ℝ) ^ p ≤ (3 : ℝ) ^ p * L ^ k := by
      calc
        (l : ℝ) ^ p ≤ (3 * (Real.exp (k : ℝ)) ^ 2) ^ p :=
          Real.rpow_le_rpow (Nat.cast_nonneg l) hl_le_exp hp.le
        _ = (3 : ℝ) ^ p * ((Real.exp (k : ℝ)) ^ 2) ^ p :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ = (3 : ℝ) ^ p * (combThreshold p) ^ k := by
          congr 1
          rw [combThreshold_def, ← Real.rpow_natCast (Real.exp (k : ℝ)) 2,
            ← Real.rpow_mul (Real.exp_pos _).le, ← Real.exp_mul,
            ← Real.rpow_natCast (Real.exp (2 * p)) k, ← Real.exp_mul]
          congr 1; ring
        _ ≤ (3 : ℝ) ^ p * L ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by rw [combThreshold_def]; positivity) hL k) (by positivity)
    have hdiv : 1 / L ^ k ≤ (3 : ℝ) ^ p / (l : ℝ) ^ p := by
      have hl_pos : (0 : ℝ) < (l : ℝ) ^ p :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) p
      rw [div_le_div_iff₀ (by positivity) hl_pos]
      linarith
    calc
      (1 / L ^ k) * (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p)
        ≤ (1 / L ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (prod_inv_rpow_le_one hp lam) (by positivity)
      _ ≤ (3 : ℝ) ^ p / (l : ℝ) ^ p := by rw [mul_one]; exact hdiv

/-- Partition product decay weighted by $L^{-(m-2)}$ (`\label{E:comb3}`): for $p > 0$,
$L \ge L_0(p)$, $l \ge 3$, $m \ge 2$, and $\lambda \in \pi(l, m)$,
$\frac{1}{L^{m-2}} \prod_{n=1}^l (1/n^{\lambda_n})^p \le 12^p / l^p$. -/
theorem partitionSet_inv_pow_sub_two_prod_le {p L : ℝ} (hp : 0 < p) (hL : combThreshold p ≤ L)
    {l m : ℕ} (hl : 3 ≤ l) (hm2 : 2 ≤ m)
    {lam : Fin l → ℕ} (hlam : lam ∈ partitionSet l m) :
    (1 / L ^ (m - 2)) * (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p) ≤
      (12 : ℝ) ^ p / (l : ℝ) ^ p := by
  have hL1 : 1 < L := (one_lt_combThreshold hp).trans_le hL
  let mbar : ℕ := Nat.floor (Real.sqrt (l : ℝ) / Real.sqrt 3)
  have hl_pos : (0 : ℝ) < (l : ℝ) ^ p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) p
  by_cases hm_le : m ≤ mbar
  · have hinv : 1 / L ^ (m - 2) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ hL1.le) (by positivity)
    have h3_12 : (3 : ℝ) ^ p / (l : ℝ) ^ p ≤ (12 : ℝ) ^ p / (l : ℝ) ^ p :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (by norm_num) (by norm_num) hp.le) hl_pos.le
    calc
      (1 / L ^ (m - 2)) * (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p)
        ≤ 1 * (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p) :=
          mul_le_mul_of_nonneg_right hinv (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ ≤ (3 : ℝ) ^ p / (l : ℝ) ^ p := by
          rw [one_mul]
          exact partitionSet_prod_inv_rpow_le_of_le_sqrt hp (by omega) hm_le hlam
      _ ≤ (12 : ℝ) ^ p / (l : ℝ) ^ p := h3_12
  · have hm_gt : mbar + 1 ≤ m := by omega
    let k : ℕ := m - 2
    have h2k : (mbar : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by
      have : mbar + 1 ≤ 2 * (k + 1) := by omega
      exact_mod_cast this
    have hlt_mbar : Real.sqrt (l : ℝ) / Real.sqrt 3 < 2 * ((k : ℝ) + 1) :=
      (Nat.lt_floor_add_one _).trans_le h2k
    have hl_le_exp : (l : ℝ) ≤ 12 * (Real.exp (k : ℝ)) ^ 2 := by
      have hsq := mul_self_lt_mul_self (by positivity) hlt_mbar
      rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg l),
        Real.mul_self_sqrt (by norm_num)] at hsq
      have hexp : (k : ℝ) + 1 ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
      have hexp_sq : ((k : ℝ) + 1) ^ 2 ≤ (Real.exp (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp 2
      nlinarith
    have hrpow : (l : ℝ) ^ p ≤ (12 : ℝ) ^ p * L ^ k := by
      calc
        (l : ℝ) ^ p ≤ (12 * (Real.exp (k : ℝ)) ^ 2) ^ p :=
          Real.rpow_le_rpow (Nat.cast_nonneg l) hl_le_exp hp.le
        _ = (12 : ℝ) ^ p * ((Real.exp (k : ℝ)) ^ 2) ^ p :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ = (12 : ℝ) ^ p * (combThreshold p) ^ k := by
          congr 1
          rw [combThreshold_def, ← Real.rpow_natCast (Real.exp (k : ℝ)) 2,
            ← Real.rpow_mul (Real.exp_pos _).le, ← Real.exp_mul,
            ← Real.rpow_natCast (Real.exp (2 * p)) k, ← Real.exp_mul]
          congr 1; ring
        _ ≤ (12 : ℝ) ^ p * L ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by rw [combThreshold_def]; positivity) hL k) (by positivity)
    have hdiv : 1 / L ^ k ≤ (12 : ℝ) ^ p / (l : ℝ) ^ p := by
      rw [div_le_div_iff₀ (by positivity) hl_pos]
      linarith
    calc
      (1 / L ^ k) * (∏ j : Fin l, (1 / (((j : ℕ) + 1 : ℝ) ^ (lam j))) ^ p)
        ≤ (1 / L ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (prod_inv_rpow_le_one hp lam) (by positivity)
      _ ≤ (12 : ℝ) ^ p / (l : ℝ) ^ p := by rw [mul_one]; exact hdiv

end CombPartitionBounds

end Papers.arxiv_2107_12056
