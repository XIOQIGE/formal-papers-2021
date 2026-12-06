module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import Papers.arxiv_2110_10796.ArithmeticBounds

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Off-Diagonal, Dyadic Tail, and Logarithmic-Proximity Bounds for $r_2$

Establishes the derived tail, off-diagonal, and logarithmic-proximity bounds for `sumTwoSquares`
($r_2$) used in the Voronoi expansion (``, ``, ``),
the Hilbert-inequality mean-square reductions (``, ``,
``, ``, ``), and the moment series estimates
(``, ``) of `arXiv:2110.10796v1`.

## Main declarations

* `Papers.arxiv_2110_10796.clippedInvLog`: totalized-safe form of $\min(T, |\log x|^{-1})$.
* `Papers.arxiv_2110_10796.exists_sum_offDiag_sumTwoSquares_div_abs_sq_sub_sq_le`:
  off-diagonal Hilbert-type sum (``).
* `Papers.arxiv_2110_10796.exists_tsum_tail_sumTwoSquares_sq_div_three_halves`,
  `Papers.arxiv_2110_10796.exists_tsum_tail_sumTwoSquares_sq_div_sq`:
  dyadic tail bounds for $\sum_{m > M} r_2(m)^2 m^{-3/2}$ and $\sum_{m > M} r_2(m)^2 m^{-2}$
  (``, ``, ``, ``).
* `Papers.arxiv_2110_10796.summable_sumTwoSquares_mul_sq_div_sq`,
  `Papers.arxiv_2110_10796.exists_tsum_tail_sumTwoSquares_mul_sq_div_sq`,
  `Papers.arxiv_2110_10796.exists_tsum_sumTwoSquares_mul_sq_div_sq`:
  tail and full series bounds for $\sum_k r_2(mk^2)/k^2$ (``, ``).
* `Papers.arxiv_2110_10796.exists_tsum_sumTwoSquares_minInvLog_le`,
  `Papers.arxiv_2110_10796.exists_tsum_tail_sumTwoSquares_minInvLog_le`,
  `Papers.arxiv_2110_10796.exists_sum_sumTwoSquares_minInvLog_le`:
  logarithmic-proximity sums (``, ``, ``).

## Source correspondence

Formalizes the arithmetic sum estimates in Section 2 (``, ``,
``), Section 3 (``, ``, ``), Section 4
(``), and Section 5 (``, ``, ``) of
`main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

open Filter

namespace Papers.arxiv_2110_10796

/-! ### 1. Totalized Clipped Inverse Logarithm `clippedInvLog` and Harmonic Helpers -/

/-- Totalized-safe version of $\min(T, |\log x|^{-1})$, taking the value $T$ when $\log x = 0$
(in particular at $x = 1$). -/
noncomputable def clippedInvLog (T x : ℝ) : ℝ :=
  if Real.log x = 0 then T else min T |Real.log x|⁻¹

/-- Definitional unfolding of `clippedInvLog`. -/
theorem clippedInvLog_def (T x : ℝ) :
    clippedInvLog T x = if Real.log x = 0 then T else min T |Real.log x|⁻¹ := by rfl

/-- Value of `clippedInvLog` at $x = 1$. -/
@[simp]
theorem clippedInvLog_one (T : ℝ) : clippedInvLog T 1 = T := by
  simp [clippedInvLog_def]

/-- Nonnegativity of `clippedInvLog T x` for $T \ge 0$. -/
theorem clippedInvLog_nonneg {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : 0 ≤ clippedInvLog T x := by
  rw [clippedInvLog_def]; split_ifs <;> [exact hT; exact le_min hT (inv_nonneg.mpr (abs_nonneg _))]

/-- Upper bound `clippedInvLog T x ≤ T`. -/
theorem clippedInvLog_le_left (T x : ℝ) : clippedInvLog T x ≤ T := by
  rw [clippedInvLog_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

/-- Logarithmic upper bound `clippedInvLog T x ≤ |log x|⁻¹` when $\log x \neq 0$. -/
theorem clippedInvLog_le_inv_abs_log {T x : ℝ} (hx : Real.log x ≠ 0) :
    clippedInvLog T x ≤ |Real.log x|⁻¹ := by
  rw [clippedInvLog_def]; simp [hx]

/-- Inversion symmetry `clippedInvLog T x⁻¹ = clippedInvLog T x`. -/
theorem clippedInvLog_inv (T x : ℝ) : clippedInvLog T x⁻¹ = clippedInvLog T x := by
  simp [clippedInvLog_def, Real.log_inv]

/-- Quotient symmetry `clippedInvLog T (a / b) = clippedInvLog T (b / a)`. -/
theorem clippedInvLog_div_symm (T a b : ℝ) :
    clippedInvLog T (a / b) = clippedInvLog T (b / a) := by
  rw [← clippedInvLog_inv T (a / b), inv_div]

/-- Lower comparison $T / (1 + T |\log x|) \le \mathrm{clippedInvLog}(T, x)$ for $T \ge 0$. -/
theorem div_one_add_mul_abs_log_le_clippedInvLog {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    T / (1 + T * |Real.log x|) ≤ clippedInvLog T x := by
  rw [clippedInvLog_def]
  split_ifs with hx
  · simp [hx]
  · refine le_min (div_le_self hT (by linarith [mul_nonneg hT (abs_nonneg (Real.log x))])) ?_
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (abs_pos.mpr hx)]; linarith

/-- Upper comparison $\mathrm{clippedInvLog}(T, x) \le 2 T / (1 + T |\log x|)$ for $T \ge 0$. -/
theorem clippedInvLog_le_two_mul_div_one_add {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    clippedInvLog T x ≤ 2 * (T / (1 + T * |Real.log x|)) := by
  have hden_pos : 0 < 1 + T * |Real.log x| := by positivity
  rw [clippedInvLog_def]
  split_ifs with hx
  · simp [hx]; linarith
  · by_cases hle : T * |Real.log x| ≤ 1
    · have hT2 : T ≤ 2 * (T / (1 + T * |Real.log x|)) := by
        rw [← mul_div_assoc, le_div_iff₀ hden_pos]; nlinarith
      exact (min_le_left _ _).trans hT2
    · push Not at hle
      have hinv : |Real.log x|⁻¹ ≤ 2 * (T / (1 + T * |Real.log x|)) := by
        rw [← mul_div_assoc, le_div_iff₀ hden_pos, inv_mul_eq_div, div_le_iff₀ (abs_pos.mpr hx)]
        linarith
      exact (min_le_right _ _).trans hinv

private lemma harmonic_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
      have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hk1_pos.ne']; ring
      linarith
    linarith

private lemma sub_div_le_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log (b / a) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  rw [Real.log_div hb.ne' ha.ne']
  have heq : a / b - 1 = -((b - a) / b) := by field_simp [hb.ne']; ring
  linarith

private lemma clippedInvLog_div_le_inv_log2 {T a b : ℝ} (ha : 0 < a)
    (hb : 2 * a ≤ b) : clippedInvLog T (a / b) ≤ (Real.log 2)⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : (2 : ℝ) ≤ b / a := (le_div_iff₀ ha).mpr hb
  have hlog : Real.log 2 ≤ Real.log (b / a) := Real.log_le_log (by norm_num) h2
  rw [clippedInvLog_div_symm]
  have hne : Real.log (b / a) ≠ 0 := by linarith
  refine (clippedInvLog_le_inv_abs_log hne).trans ?_
  rw [abs_of_pos (by linarith)]
  exact inv_anti₀ hlog2 hlog

/-! ### 2. Off-Diagonal Hilbert Sum (``) -/

private lemma sum_sumTwoSquares_sq_div_le_sq_log :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ≤
        C * (1 + Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C₂, hC₂, hsq⟩ := exists_sum_sumTwoSquares_sq_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * C₂ / Real.log 2, by positivity, fun N hN ↦ ?_⟩
  let K : ℕ := Nat.log 2 N
  have hpow_le : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hsub : Finset.Icc 1 N ⊆ Finset.Ico 1 (2 ^ (K + 1)) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; exact ⟨hm.1, hm.2.trans_lt hlt_pow⟩
  have hdyad : ∑ m ∈ Finset.Ico 1 (2 ^ (K + 1)), (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) =
      ∑ j ∈ Finset.range (K + 1),
        ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) := by
    induction (K + 1) with
    | zero => simp
    | succ r ih =>
      have hdisj : Disjoint (Finset.Ico 1 (2 ^ r)) (Finset.Ico (2 ^ r) (2 ^ (r + 1))) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          rw [Finset.mem_Ico] at h1 h2; omega
      have hunion : Finset.Ico 1 (2 ^ r) ∪ Finset.Ico (2 ^ r) (2 ^ (r + 1)) =
          Finset.Ico 1 (2 ^ (r + 1)) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Ico]
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
        have h2 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
        omega
      rw [Finset.sum_range_succ, ← ih, ← Finset.sum_union hdisj, hunion]
  have hK_log : (K : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ K : ℕ))
      (by exact_mod_cast hpow_le : ((2 ^ K : ℕ) : ℝ) ≤ (N : ℝ))
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hK1_le : (K : ℝ) + 1 ≤ (1 + Real.log (N : ℝ)) / Real.log 2 := by
    have h1 : 1 ≤ 1 / Real.log 2 := (one_le_div hlog2_pos).mpr (by linarith [Real.log_two_lt_d9])
    calc (K : ℝ) + 1 ≤ Real.log (N : ℝ) / Real.log 2 + 1 / Real.log 2 := add_le_add hK_log h1
      _ = (1 + Real.log (N : ℝ)) / Real.log 2 := by ring
  have hblock : ∀ j ∈ Finset.range (K + 1),
      ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ≤
        4 * C₂ * (1 + Real.log (N : ℝ)) := fun j hj ↦ by
    have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2j_pos : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
    have h2j1_ge1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow (j + 1) 2 (by norm_num)
    have hlog_bd : 1 + Real.log ((2 ^ (j + 1) : ℕ) : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
      have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
      have hjR : (j : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        calc (j : ℝ) * Real.log 2 ≤ (K : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le) hlog2_pos.le
          _ ≤ Real.log (N : ℝ) := (le_div_iff₀ hlog2_pos).mp hK_log
      have h2le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    calc ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ)
        ≤ ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            (sumTwoSquares m : ℝ) ^ 2 / ((2 ^ j : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          exact div_le_div_of_nonneg_left (sq_nonneg _) h2j_pos
            (Nat.cast_le.mpr (Finset.mem_Ico.mp hm).1)
      _ = (∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares m : ℝ) ^ 2) /
            ((2 ^ j : ℕ) : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ m ∈ Finset.Icc 1 (2 ^ (j + 1)), (sumTwoSquares m : ℝ) ^ 2) /
            ((2 ^ j : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ h2j_pos.le
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
          rw [Finset.mem_Ico] at hm
          exact Finset.mem_Icc.mpr ⟨(Nat.one_le_pow j 2 (by norm_num)).trans hm.1, hm.2.le⟩
      _ ≤ (C₂ * ((2 ^ (j + 1) : ℕ) : ℝ) * (1 + Real.log ((2 ^ (j + 1) : ℕ) : ℝ))) /
            ((2 ^ j : ℕ) : ℝ) := by
          gcongr; exact hsq (2 ^ (j + 1)) h2j1_ge1
      _ = 2 * C₂ * (1 + Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          field_simp [h2j_pos.ne']
      _ ≤ 2 * C₂ * (2 * (1 + Real.log (N : ℝ))) := by gcongr
      _ = 4 * C₂ * (1 + Real.log (N : ℝ)) := by ring
  calc ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ)
      ≤ ∑ m ∈ Finset.Ico 1 (2 ^ (K + 1)), (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ∑ j ∈ Finset.range (K + 1),
          ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) := hdyad
    _ ≤ ∑ _j ∈ Finset.range (K + 1), 4 * C₂ * (1 + Real.log (N : ℝ)) :=
        Finset.sum_le_sum hblock
    _ = 4 * C₂ * (1 + Real.log (N : ℝ)) * ((K : ℝ) + 1) := by
        simp [Nat.cast_add, Nat.cast_one, mul_comm]
    _ ≤ 4 * C₂ * (1 + Real.log (N : ℝ)) * ((1 + Real.log (N : ℝ)) / Real.log 2) := by
        refine mul_le_mul_of_nonneg_left hK1_le ?_
        have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
        positivity
    _ = (4 * C₂ / Real.log 2) * (1 + Real.log (N : ℝ)) ^ 2 := by ring

private lemma sum_inv_abs_sq_sub_sq_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {T : Finset ℕ} {g : ℕ → ℕ} (hg_inj : Set.InjOn g T)
    (hg_mem : ∀ n ∈ T, g n ∈ Finset.Icc 1 N)
    (hg_le : ∀ n ∈ T, ((g n : ℝ) * (m : ℝ)) ≤ |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|) :
    ∑ n ∈ T, (1 : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| ≤ (1 + Real.log (N : ℝ)) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc ∑ n ∈ T, (1 : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|
      ≤ ∑ n ∈ T, (1 : ℝ) / ((g n : ℝ) * (m : ℝ)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hg1 : 1 ≤ g n := (Finset.mem_Icc.mp (hg_mem n hn)).1
        exact one_div_le_one_div_of_le (by positivity) (hg_le n hn)
    _ = (1 : ℝ) / (m : ℝ) * ∑ n ∈ T, (1 : ℝ) / (g n : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (1 : ℝ) / (m : ℝ) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.sum_image (f := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) hg_inj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hg_mem)
          (fun _ _ _ ↦ by positivity)
    _ ≤ (1 : ℝ) / (m : ℝ) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le hN) (by positivity)
    _ = (1 + Real.log (N : ℝ)) / (m : ℝ) := by ring

/-- Off-diagonal Hilbert-inequality bound (``):
$\sum_{0 \le m \neq n \le N} r_2(m) r_2(n) / |m^2 - n^2| \le C (1 + \log N)^3$ for $N \ge 1$. -/
theorem exists_sum_offDiag_sumTwoSquares_div_abs_sq_sub_sq_le :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
        (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| ≤
          C * (1 + Real.log (N : ℝ)) ^ 3 := by
  obtain ⟨C₁, hC₁, hsqdiv⟩ := sum_sumTwoSquares_sq_div_le_sq_log
  refine ⟨2 * C₁ + 2, by positivity, fun N hN ↦ ?_⟩
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hsymm :
      ∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
        (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| ≤
      ∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
        (sumTwoSquares m : ℝ) ^ 2 / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| := by
    have hhalf :
        ∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
          (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| ≤
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
          ((sumTwoSquares m : ℝ) ^ 2 / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| +
            (sumTwoSquares n : ℝ) ^ 2 / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hab : (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) ≤
          (1 / 2 : ℝ) * ((sumTwoSquares m : ℝ) ^ 2 + (sumTwoSquares n : ℝ) ^ 2) := by
        nlinarith [sq_nonneg ((sumTwoSquares m : ℝ) - (sumTwoSquares n : ℝ))]
      calc (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|
          ≤ ((1 / 2 : ℝ) * ((sumTwoSquares m : ℝ) ^ 2 + (sumTwoSquares n : ℝ) ^ 2)) /
              |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| :=
            div_le_div_of_nonneg_right hab (abs_nonneg _)
        _ = (1 / 2 : ℝ) * ((sumTwoSquares m : ℝ) ^ 2 / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| +
              (sumTwoSquares n : ℝ) ^ 2 / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|) := by ring
    have hswap :
        ∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
          (sumTwoSquares n : ℝ) ^ 2 / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| =
        ∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
          (sumTwoSquares m : ℝ) ^ 2 / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| := by
      rw [← Finset.sum_sigma (f := fun p : Σ _m : ℕ, ℕ ↦
            (sumTwoSquares p.2 : ℝ) ^ 2 / |(p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2|)]
      conv_rhs =>
        rw [← Finset.sum_sigma (f := fun p : Σ _m : ℕ, ℕ ↦
              (sumTwoSquares p.1 : ℝ) ^ 2 / |(p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2|)]
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun p _ ↦ by rw [abs_sub_comm]) <;>
      · rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_erase.mp hp2 with ⟨hne, hmem⟩
        exact Finset.mem_sigma.mpr ⟨hmem, Finset.mem_erase.mpr ⟨hne.symm, hp1⟩⟩
    refine hhalf.trans_eq ?_
    simp_rw [Finset.sum_add_distrib]
    rw [hswap]
    ring
  have hinner0 : ∑ n ∈ (Finset.Icc 0 N).erase 0,
      (1 : ℝ) / |((0 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2| ≤ 2 := by
    have hsub : (Finset.Icc 0 N).erase 0 = Finset.Icc 1 N := by
      ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hIoc1 : Finset.Ioc 1 N = Finset.Icc 2 N := by ext n; simp; omega
    have htele (k : ℕ) (hk : 1 ≤ k) :
        ∑ n ∈ Finset.Icc 2 k, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
          1 - 1 / (k : ℝ) := by
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ r hr ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
    rw [hsub, ← Finset.add_sum_Ioc_eq_sum_Icc hN, hIoc1]
    simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_sub, abs_neg, abs_sq,
      Nat.cast_one, one_pow, abs_one, div_one]
    have hle : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * (n : ℝ) := by rw [hcast]; nlinarith
      have h1 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ (1 : ℝ) / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
        refine one_div_le_one_div_of_le hpos ?_; rw [sq, hcast]; nlinarith
      have h2 : (1 : ℝ) / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) =
          (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
        rw [hcast]; field_simp [hnm1, hn0]; ring
      linarith
    linarith [htele N hN, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  have hinner_pos : ∀ m ∈ Finset.Icc 1 N,
      ∑ n ∈ (Finset.Icc 0 N).erase m, (1 : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| ≤
        2 * (1 + Real.log (N : ℝ)) / (m : ℝ) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
    let S_lo := ((Finset.Icc 0 N).erase m).filter (fun n : ℕ ↦ n < m)
    let S_hi := ((Finset.Icc 0 N).erase m).filter (fun n : ℕ ↦ m < n)
    have hdisj : Disjoint S_lo S_hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : S_lo ∪ S_hi = (Finset.Icc 0 N).erase m := by
      ext n; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun h ↦ (lt_or_gt_of_ne h.1).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
    have hlo : ∑ n ∈ S_lo, (1 : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| ≤
        (1 + Real.log (N : ℝ)) / (m : ℝ) :=
      sum_inv_abs_sq_sub_sq_le hN hm1 (g := fun n ↦ m - n)
        (fun a ha b hb h ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at h; omega)
        (fun n hn ↦ by
          simp only [S_lo, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hn
          rw [Finset.mem_Icc]; omega)
        (fun n hn ↦ by
          have hlt : n < m := (Finset.mem_filter.mp hn).2
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hltR : (n : ℝ) < m := Nat.cast_lt.mpr hlt
          rw [Nat.cast_sub hlt.le, abs_of_pos (by nlinarith)]
          nlinarith)
    have hhi : ∑ n ∈ S_hi, (1 : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| ≤
        (1 + Real.log (N : ℝ)) / (m : ℝ) :=
      sum_inv_abs_sq_sub_sq_le hN hm1 (g := fun n ↦ n - m)
        (fun a ha b hb h ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at h; omega)
        (fun n hn ↦ by
          simp only [S_hi, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hn
          rw [Finset.mem_Icc]; omega)
        (fun n hn ↦ by
          have hlt : m < n := (Finset.mem_filter.mp hn).2
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hltR : (m : ℝ) < n := Nat.cast_lt.mpr hlt
          rw [abs_sub_comm, Nat.cast_sub hlt.le, abs_of_pos (by nlinarith)]
          nlinarith)
    rw [← hunion, Finset.sum_union hdisj,
      show 2 * (1 + Real.log (N : ℝ)) / (m : ℝ) =
        (1 + Real.log (N : ℝ)) / (m : ℝ) + (1 + Real.log (N : ℝ)) / (m : ℝ) by ring]
    exact add_le_add hlo hhi
  have h1le : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
  have hIoc0 : Finset.Ioc 0 N = Finset.Icc 1 N := by ext n; simp; omega
  calc ∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
        (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|
      ≤ ∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
          (sumTwoSquares m : ℝ) ^ 2 / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| := hsymm
    _ = ∑ n ∈ (Finset.Icc 0 N).erase 0, (1 : ℝ) / |((0 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2| +
          ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) ^ 2 *
            ∑ n ∈ (Finset.Icc 0 N).erase m, (1 : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| := by
        rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), hIoc0]
        simp only [sumTwoSquares_zero, Nat.cast_one, one_pow, one_div]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 + ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) ^ 2 *
          (2 * (1 + Real.log (N : ℝ)) / (m : ℝ)) := by
        refine add_le_add hinner0 (Finset.sum_le_sum fun m hm ↦ ?_)
        exact mul_le_mul_of_nonneg_left (hinner_pos m hm) (sq_nonneg _)
    _ = 2 + 2 * (1 + Real.log (N : ℝ)) *
          ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) := by
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 + 2 * (1 + Real.log (N : ℝ)) * (C₁ * (1 + Real.log (N : ℝ)) ^ 2) := by
        gcongr; exact hsqdiv N hN
    _ ≤ (2 * C₁ + 2) * (1 + Real.log (N : ℝ)) ^ 3 := by nlinarith

/-! ### 3. Dyadic Tail Bounds (``, ``, ``) -/

private lemma summable_succ_pow_mul_rpow {p : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun j : ℕ ↦ (j + 1 : ℝ) ^ p * r ^ j := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hp : Summable fun j : ℕ ↦ (j : ℝ) ^ p * r ^ j :=
    summable_pow_mul_geometric_of_norm_lt_one p hnorm
  have h0 : Summable fun j : ℕ ↦ r ^ j := summable_geometric_of_lt_one hr0 hr1
  refine ((hp.add h0).mul_left ((2 : ℝ) ^ p)).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  have hle : (j + 1 : ℝ) ^ p ≤ (2 : ℝ) ^ p * ((j : ℝ) ^ p + 1) := by
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [Nat.cast_zero, zero_add, one_pow]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith [pow_nonneg (le_refl (0 : ℝ)) p])
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj
      calc (j + 1 : ℝ) ^ p ≤ (2 * (j : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ = (2 : ℝ) ^ p * (j : ℝ) ^ p := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ p * ((j : ℝ) ^ p + 1) := by gcongr; linarith
  calc (j + 1 : ℝ) ^ p * r ^ j ≤ (2 : ℝ) ^ p * ((j : ℝ) ^ p + 1) * r ^ j :=
        mul_le_mul_of_nonneg_right hle (pow_nonneg hr0 j)
    _ = (2 : ℝ) ^ p * ((j : ℝ) ^ p * r ^ j + r ^ j) := by ring

private lemma sum_Ioc_two_pow_mul_eq_dyadic (f : ℕ → ℝ) (M N : ℕ) :
    ∑ k ∈ Finset.Ioc M (2 ^ N * M), f k =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M), f k := by
  induction N with
  | zero => simp
  | succ r ih =>
    have hdisj : Disjoint (Finset.Ioc M (2 ^ r * M))
        (Finset.Ioc (2 ^ r * M) (2 ^ (r + 1) * M)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Ioc] at h1 h2; omega
    have hunion : Finset.Ioc M (2 ^ r * M) ∪ Finset.Ioc (2 ^ r * M) (2 ^ (r + 1) * M) =
        Finset.Ioc M (2 ^ (r + 1) * M) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Ioc]
      have h1 : M ≤ 2 ^ r * M := Nat.le_mul_of_pos_left M (by positivity)
      have h2 : 2 ^ r * M ≤ 2 ^ (r + 1) * M :=
        Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
      omega
    rw [Finset.sum_range_succ, ← ih, ← Finset.sum_union hdisj, hunion]

private lemma sum_range_tail_le_sum_Ioc {M N : ℕ} (hM : 1 ≤ M) {f : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) :
    ∑ m ∈ Finset.range N, (if M < m + 1 then f (m + 1) else 0) ≤
      ∑ k ∈ Finset.Ioc M (2 ^ N * M), f k := by
  rw [← Finset.sum_filter,
    ← Finset.sum_image (f := f) (g := fun m ↦ m + 1) (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ hf _)
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
  rw [Finset.mem_filter, Finset.mem_range] at hm
  rw [Finset.mem_Ioc]
  have h1 : m + 1 ≤ N := hm.1
  have h2 : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have h3 : 2 ^ N ≤ 2 ^ N * M := Nat.le_mul_of_pos_right _ hM
  omega

private lemma summable_add_single_of_tail_summable {f : ℕ → ℝ}
    (htail : Summable fun m : ℕ ↦ if 1 < m + 1 then f (m + 1) else 0) :
    Summable fun m : ℕ ↦ f (m + 1) := by
  have hsingle : Summable fun m : ℕ ↦ if m = 0 then f 1 else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp only [Finset.mem_singleton] at hm; simp [hm]
  refine (htail.add hsingle).congr fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]

private lemma exists_dyadic_tail_of_sum_le
    {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    {α : ℝ} (hα : 1 < α) {p : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hsum : ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ Finset.Icc 1 N, g k ≤ B * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ p) :
    ∃ K > 0, (Summable fun m : ℕ ↦ g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α) ∧
      ∀ M : ℕ, 1 ≤ M →
        ∑' m : ℕ, (if M < m + 1 then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0) ≤
          K * B * (M : ℝ) ^ (1 - α) * (1 + Real.log (2 * (M : ℝ))) ^ p := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (1 - α) := by positivity
  have hr1 : (2 : ℝ) ^ (1 - α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum_j := summable_succ_pow_mul_rpow (p := p) hr0 hr1
  let S_j : ℝ := ∑' j : ℕ, (j + 1 : ℝ) ^ p * ((2 : ℝ) ^ (1 - α)) ^ j
  have hS_pos : 0 < S_j := by
    have h0 : 0 < ((0 : ℕ) + 1 : ℝ) ^ p * ((2 : ℝ) ^ (1 - α)) ^ 0 := by norm_num
    exact h0.trans_le (hsum_j.le_tsum 0 fun _ _ ↦ by positivity)
  have hrange : ∀ M N : ℕ, 1 ≤ M →
      ∑ m ∈ Finset.range N, (if M < m + 1 then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0) ≤
        (2 * S_j) * B * (M : ℝ) ^ (1 - α) * (1 + Real.log (2 * (M : ℝ))) ^ p := by
    intro M N hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have hblock : ∀ j : ℕ,
        ∑ k ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M), g k / (k : ℝ) ^ α ≤
          2 * B * (M : ℝ) ^ (1 - α) * (1 + Real.log (2 * (M : ℝ))) ^ p *
            ((j + 1 : ℝ) ^ p * ((2 : ℝ) ^ (1 - α)) ^ j) := fun j ↦ by
      have h2jM_pos : (0 : ℝ) < (2 ^ j * M : ℕ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by positivity) hM)
      have h2j1M_ge1 : 1 ≤ 2 ^ (j + 1) * M := Nat.mul_pos (by positivity) hM
      have hlog_bd : 1 + Real.log ((2 ^ (j + 1) * M : ℕ) : ℝ) ≤
          (j + 1 : ℝ) * (1 + Real.log (2 * (M : ℝ))) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_mul (by positivity) hM_pos.ne', Real.log_pow, Nat.cast_add, Nat.cast_one,
          Real.log_mul (by norm_num) hM_pos.ne']
        have hjn : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * (1 + Real.log 2 + Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        linarith
      have hlog_pow : (1 + Real.log ((2 ^ (j + 1) * M : ℕ) : ℝ)) ^ p ≤
          (j + 1 : ℝ) ^ p * (1 + Real.log (2 * (M : ℝ))) ^ p := by
        have h1nn : 0 ≤ 1 + Real.log ((2 ^ (j + 1) * M : ℕ) : ℝ) := by
          have : 0 ≤ Real.log ((2 ^ (j + 1) * M : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast h2j1M_ge1)
          linarith
        exact (pow_le_pow_left₀ h1nn hlog_bd p).trans_eq (mul_pow _ _ _)
      have hpow_eq : ((2 ^ (j + 1) * M : ℕ) : ℝ) / ((2 ^ j * M : ℕ) : ℝ) ^ α =
          2 * (M : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (1 - α)) ^ j := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ,
          Real.mul_rpow (by positivity) hM_pos.le,
          show (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) from (Real.rpow_natCast 2 j).symm,
          ← Real.rpow_mul zero_le_two,
          show ((2 : ℝ) ^ (1 - α)) ^ j = (2 : ℝ) ^ ((1 - α) * (j : ℝ)) by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - α)) j, ← Real.rpow_mul zero_le_two],
          show (M : ℝ) ^ (1 - α) = (M : ℝ) * (M : ℝ) ^ (-α) by
            rw [sub_eq_add_neg, Real.rpow_add hM_pos, Real.rpow_one],
          show (2 : ℝ) ^ ((1 - α) * (j : ℝ)) =
            (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-((j : ℝ) * α)) by
            rw [← Real.rpow_add zero_lt_two]; congr 1; ring]
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hM_pos.le]
        ring
      calc ∑ k ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M), g k / (k : ℝ) ^ α
          ≤ ∑ k ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M),
              g k / ((2 ^ j * M : ℕ) : ℝ) ^ α := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact div_le_div_of_nonneg_left (hg k) (Real.rpow_pos_of_pos h2jM_pos α)
              (Real.rpow_le_rpow h2jM_pos.le (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).1.le)
                (by linarith))
        _ = (∑ k ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M), g k) /
              ((2 ^ j * M : ℕ) : ℝ) ^ α := (Finset.sum_div _ _ _).symm
        _ ≤ (∑ k ∈ Finset.Icc 1 (2 ^ (j + 1) * M), g k) / ((2 ^ j * M : ℕ) : ℝ) ^ α := by
            refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg h2jM_pos.le α)
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ hg _)
            rw [Finset.mem_Ioc] at hk
            exact Finset.mem_Icc.mpr ⟨(Nat.mul_pos (by positivity) hM).trans hk.1, hk.2⟩
        _ ≤ (B * ((2 ^ (j + 1) * M : ℕ) : ℝ) *
              (1 + Real.log ((2 ^ (j + 1) * M : ℕ) : ℝ)) ^ p) / ((2 ^ j * M : ℕ) : ℝ) ^ α := by
            gcongr; exact hsum (2 ^ (j + 1) * M) h2j1M_ge1
        _ = B * (((2 ^ (j + 1) * M : ℕ) : ℝ) / ((2 ^ j * M : ℕ) : ℝ) ^ α) *
              (1 + Real.log ((2 ^ (j + 1) * M : ℕ) : ℝ)) ^ p := by ring
        _ ≤ B * (2 * (M : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (1 - α)) ^ j) *
              ((j + 1 : ℝ) ^ p * (1 + Real.log (2 * (M : ℝ))) ^ p) := by
            rw [hpow_eq]; gcongr
        _ = 2 * B * (M : ℝ) ^ (1 - α) * (1 + Real.log (2 * (M : ℝ))) ^ p *
              ((j + 1 : ℝ) ^ p * ((2 : ℝ) ^ (1 - α)) ^ j) := by ring
    have hlog2M_nn : 0 ≤ 1 + Real.log (2 * (M : ℝ)) := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
      linarith
    calc ∑ m ∈ Finset.range N, (if M < m + 1 then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0)
        ≤ ∑ k ∈ Finset.Ioc M (2 ^ N * M), g k / (k : ℝ) ^ α :=
          sum_range_tail_le_sum_Ioc (f := fun k ↦ g k / (k : ℝ) ^ α) hM
            fun k ↦ div_nonneg (hg k) (Real.rpow_nonneg (Nat.cast_nonneg k) α)
      _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M),
            g k / (k : ℝ) ^ α := sum_Ioc_two_pow_mul_eq_dyadic _ M N
      _ ≤ ∑ j ∈ Finset.range N, 2 * B * (M : ℝ) ^ (1 - α) * (1 + Real.log (2 * (M : ℝ))) ^ p *
            ((j + 1 : ℝ) ^ p * ((2 : ℝ) ^ (1 - α)) ^ j) :=
          Finset.sum_le_sum fun j _ ↦ hblock j
      _ = 2 * B * (M : ℝ) ^ (1 - α) * (1 + Real.log (2 * (M : ℝ))) ^ p *
            ∑ j ∈ Finset.range N, (j + 1 : ℝ) ^ p * ((2 : ℝ) ^ (1 - α)) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * B * (M : ℝ) ^ (1 - α) * (1 + Real.log (2 * (M : ℝ))) ^ p * S_j := by
          gcongr; exact hsum_j.sum_le_tsum _ fun _ _ ↦ by positivity
      _ = (2 * S_j) * B * (M : ℝ) ^ (1 - α) * (1 + Real.log (2 * (M : ℝ))) ^ p := by ring
  have hnn_term : ∀ (K : ℕ) (m : ℕ),
      0 ≤ if K < m + 1 then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0 := fun K m ↦ by
    split_ifs
    · exact div_nonneg (hg _) (Real.rpow_nonneg (Nat.cast_nonneg _) α)
    · exact le_rfl
  refine ⟨2 * S_j, by positivity, ?_, fun M hM ↦ ?_⟩
  · have htail1 : Summable fun m : ℕ ↦
        if 1 < m + 1 then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0 :=
      summable_of_sum_range_le (hnn_term 1) fun N ↦ hrange 1 N le_rfl
    exact summable_add_single_of_tail_summable (f := fun k ↦ g k / (k : ℝ) ^ α) htail1
  · exact Real.tsum_le_of_sum_range_le (hnn_term M) fun N ↦ hrange M N hM

private lemma exists_dyadic_tail_real_of_sum_le
    {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    {α : ℝ} (hα : 1 < α) {p : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hsum : ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ Finset.Icc 1 N, g k ≤ B * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ p) :
    ∃ K > 0, (Summable fun m : ℕ ↦ g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α) ∧
      ∀ M : ℝ, 1 ≤ M →
        ∑' m : ℕ, (if M < ((m + 1 : ℕ) : ℝ) then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0) ≤
          K * B * M ^ (1 - α) * (1 + Real.log (2 * M)) ^ p := by
  obtain ⟨K, hK, hsumm, hbd⟩ := exists_dyadic_tail_of_sum_le hg hα hB hsum
  refine ⟨(2 : ℝ) ^ (α - 1) * K, by positivity, hsumm, fun M hM ↦ ?_⟩
  let M₀ : ℕ := ⌊M⌋₊
  have hM₀ : 1 ≤ M₀ := Nat.le_floor (by simpa using hM)
  have hM₀_le : (M₀ : ℝ) ≤ M := Nat.floor_le (by linarith)
  have hM_le_2M₀ : M ≤ 2 * (M₀ : ℝ) := by
    have : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
    linarith [Nat.lt_floor_add_one M]
  have hpow_le : (M₀ : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (α - 1) * M ^ (1 - α) := by
    have h1 : (M₀ : ℝ) ^ (1 - α) ≤ (M / 2) ^ (1 - α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have h2 : (M / 2) ^ (1 - α) = (2 : ℝ) ^ (α - 1) * M ^ (1 - α) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by norm_num),
        ← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two, mul_comm (M ^ (1 - α)),
        show (-1 : ℝ) * (1 - α) = α - 1 by ring]
    exact h1.trans_eq h2
  have htail_M : Summable fun m : ℕ ↦
      if M < ((m + 1 : ℕ) : ℝ) then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0 :=
    hsumm.of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> [exact div_nonneg (hg _) (by positivity); exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact div_nonneg (hg _) (by positivity)])
  have htail_M₀ : Summable fun m : ℕ ↦
      if M₀ < m + 1 then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0 :=
    hsumm.of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> [exact div_nonneg (hg _) (by positivity); exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact div_nonneg (hg _) (by positivity)])
  have hpt : ∀ m : ℕ,
      (if M < ((m + 1 : ℕ) : ℝ) then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0) ≤
      (if M₀ < m + 1 then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0) := fun m ↦ by
    split_ifs with hmM hmM₀
    · exact le_rfl
    · exact absurd (Nat.cast_lt.mp (hM₀_le.trans_lt hmM)) hmM₀
    · exact div_nonneg (hg _) (by positivity)
    · exact le_rfl
  have hlog_nn : 0 ≤ 1 + Real.log (2 * (M₀ : ℝ)) := by
    have h1M₀ : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
    have : 0 ≤ Real.log (2 * (M₀ : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hlog_le : (1 + Real.log (2 * (M₀ : ℝ))) ^ p ≤ (1 + Real.log (2 * M)) ^ p := by gcongr
  calc ∑' m : ℕ, (if M < ((m + 1 : ℕ) : ℝ) then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0)
      ≤ ∑' m : ℕ, (if M₀ < m + 1 then g (m + 1) / ((m + 1 : ℕ) : ℝ) ^ α else 0) :=
        htail_M.tsum_le_tsum hpt htail_M₀
    _ ≤ K * B * (M₀ : ℝ) ^ (1 - α) * (1 + Real.log (2 * (M₀ : ℝ))) ^ p := hbd M₀ hM₀
    _ ≤ K * B * ((2 : ℝ) ^ (α - 1) * M ^ (1 - α)) * (1 + Real.log (2 * M)) ^ p := by gcongr
    _ = ((2 : ℝ) ^ (α - 1) * K) * B * M ^ (1 - α) * (1 + Real.log (2 * M)) ^ p := by ring

/-- Tail bound for the $3/2$-exponent second-moment series (``, ``):
$\sum_{m > M} r_2(m)^2 m^{-3/2} \le C\, M^{-1/2} (1 + \log(2M))$ for $M \ge 1$. -/
theorem exists_tsum_tail_sumTwoSquares_sq_div_three_halves :
    ∃ C > 0, (Summable fun m : ℕ ↦
        (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ∧
      ∀ M : ℕ, 1 ≤ M →
        ∑' m : ℕ, (if M < m + 1 then
          (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) else 0) ≤
          C * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log (2 * (M : ℝ))) := by
  obtain ⟨C₂, hC₂, hsq⟩ := exists_sum_sumTwoSquares_sq_le
  obtain ⟨K, hK, hsum, hbd⟩ := exists_dyadic_tail_of_sum_le
    (g := fun k ↦ (sumTwoSquares k : ℝ) ^ 2) (fun _ ↦ sq_nonneg _) (α := 3 / 2) (by norm_num)
    (p := 1) hC₂.le fun N hN ↦ by simpa [pow_one] using hsq N hN
  refine ⟨K * C₂, by positivity, hsum, fun M hM ↦ ?_⟩
  simpa [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num, pow_one, mul_assoc] using hbd M hM

/-- Tail bound for the $2$-exponent second-moment series (``, ``):
$\sum_{m > M} r_2(m)^2 m^{-2} \le C\, M^{-1} (1 + \log(2M))$ for $M \ge 1$. -/
theorem exists_tsum_tail_sumTwoSquares_sq_div_sq :
    ∃ C > 0, (Summable fun m : ℕ ↦
        (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) ∧
      ∀ M : ℕ, 1 ≤ M →
        ∑' m : ℕ, (if M < m + 1 then
          (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
          C * (M : ℝ)⁻¹ * (1 + Real.log (2 * (M : ℝ))) := by
  obtain ⟨C₂, hC₂, hsq⟩ := exists_sum_sumTwoSquares_sq_le
  obtain ⟨K, hK, hsum, hbd⟩ := exists_dyadic_tail_of_sum_le
    (g := fun k ↦ (sumTwoSquares k : ℝ) ^ 2) (fun _ ↦ sq_nonneg _) (α := 2) (by norm_num)
    (p := 1) hC₂.le fun N hN ↦ by simpa [pow_one] using hsq N hN
  refine ⟨K * C₂, by positivity, by simpa [Real.rpow_ofNat] using hsum, fun M hM ↦ ?_⟩
  simpa [Real.rpow_ofNat, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, pow_one,
    mul_assoc] using hbd M hM

private lemma card_divisors_sq_le_sq {k : ℕ} (hk : 1 ≤ k) :
    (k ^ 2).divisors.card ≤ k.divisors.card ^ 2 := by
  rw [Nat.card_divisors (by positivity), Nat.card_divisors (by omega),
    ← Finset.prod_pow, Nat.primeFactors_pow k (by norm_num)]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun p _ ↦ ?_
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma sumTwoSquares_mul_sq_le_mul_divCount_sq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    sumTwoSquares (m * k ^ 2) ≤ sumTwoSquares m * (RiemannZeta.divCount k) ^ 2 := by
  have h1 := four_mul_sumTwoSquares_mul_sq_le hm hk
  have h2 := sumTwoSquares_le_four_mul_divisors (Nat.one_le_pow 2 k hk)
  have h3 : (k ^ 2).divisors.card ≤ (RiemannZeta.divCount k) ^ 2 := card_divisors_sq_le_sq hk
  have h4 : 4 * sumTwoSquares (m * k ^ 2) ≤
      4 * (sumTwoSquares m * (RiemannZeta.divCount k) ^ 2) := by
    calc 4 * sumTwoSquares (m * k ^ 2)
        ≤ sumTwoSquares m * sumTwoSquares (k ^ 2) := h1
      _ ≤ sumTwoSquares m * (4 * (k ^ 2).divisors.card) := Nat.mul_le_mul_left _ h2
      _ ≤ sumTwoSquares m * (4 * (RiemannZeta.divCount k) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 h3)
      _ = 4 * (sumTwoSquares m * (RiemannZeta.divCount k) ^ 2) := by ring
  omega

private lemma sum_divCount_sq_le_two_mul {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (RiemannZeta.divCount k : ℝ) ^ 2 ≤
      2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
  calc ∑ k ∈ Finset.Icc 1 N, (RiemannZeta.divCount k : ℝ) ^ 2
      = ∑ k ∈ Finset.Icc 1 N, Real.sqrt (k : ℝ) *
          ((RiemannZeta.divCount k : ℝ) ^ 2 / Real.sqrt (k : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hsq : Real.sqrt (k : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ ∑ k ∈ Finset.Icc 1 N, Real.sqrt (N : ℝ) *
          ((RiemannZeta.divCount k : ℝ) ^ 2 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2)) (by positivity)
    _ = Real.sqrt (N : ℝ) *
          ∑ k ∈ Finset.Icc 1 N, (RiemannZeta.divCount k : ℝ) ^ 2 / Real.sqrt (k : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left (RiemannZeta.sum_divCount_sq_div_sqrt_le N hN)
          (Real.sqrt_nonneg _)
    _ = 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
        rw [show Real.sqrt (N : ℝ) * (2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) =
          2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 3 by ring,
          Real.mul_self_sqrt (Nat.cast_nonneg N)]

private lemma exists_tsum_tail_divCount_sq_div_sq :
    ∃ C > 0, (Summable fun k : ℕ ↦
        (RiemannZeta.divCount (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) ∧
      ∀ y : ℝ, 1 ≤ y →
        ∑' k : ℕ, (if y < ((k + 1 : ℕ) : ℝ) then
          (RiemannZeta.divCount (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
          C * y⁻¹ * (Real.log (2 * y)) ^ 3 := by
  obtain ⟨K, hK, hsum, hbd⟩ := exists_dyadic_tail_real_of_sum_le
    (g := fun k ↦ (RiemannZeta.divCount k : ℝ) ^ 2) (fun _ ↦ sq_nonneg _) (α := 2) (by norm_num)
    (p := 3) (by norm_num : (0 : ℝ) ≤ 2) fun _ hN ↦ sum_divCount_sq_le_two_mul hN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := 1 + (Real.log 2)⁻¹
  refine ⟨2 * K * A ^ 3, by positivity, by simpa [Real.rpow_ofNat] using hsum, fun y hy ↦ ?_⟩
  have hlog_le : 1 + Real.log (2 * y) ≤ A * Real.log (2 * y) := by
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * y) := by
      rw [← div_eq_inv_mul, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) (by linarith)
    linarith [show A * Real.log (2 * y) =
      (Real.log 2)⁻¹ * Real.log (2 * y) + Real.log (2 * y) by ring]
  have hbd' : ∑' k : ℕ, (if y < ((k + 1 : ℕ) : ℝ) then
      (RiemannZeta.divCount (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
      2 * K * y⁻¹ * (1 + Real.log (2 * y)) ^ 3 := by
    simpa [Real.rpow_ofNat, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one,
      mul_comm, mul_assoc] using hbd y hy
  have hcub : (1 + Real.log (2 * y)) ^ 3 ≤ (A * Real.log (2 * y)) ^ 3 := by
    have : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
    exact pow_le_pow_left₀ (by linarith) hlog_le 3
  calc _ ≤ 2 * K * y⁻¹ * (1 + Real.log (2 * y)) ^ 3 := hbd'
    _ ≤ 2 * K * y⁻¹ * (A * Real.log (2 * y)) ^ 3 := by gcongr
    _ = (2 * K * A ^ 3) * y⁻¹ * (Real.log (2 * y)) ^ 3 := by ring

/-- Summability of $\sum_{k=1}^\infty r_2(mk^2) / k^2$ for every $m \ge 1$. -/
theorem summable_sumTwoSquares_mul_sq_div_sq {m : ℕ} (hm : 1 ≤ m) :
    Summable fun k : ℕ ↦ (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨_, _, hsum_d, _⟩ := exists_tsum_tail_divCount_sq_div_sq
  refine (hsum_d.mul_left (sumTwoSquares m : ℝ)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hle : (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) ≤
      (sumTwoSquares m : ℝ) * (RiemannZeta.divCount (k + 1) : ℝ) ^ 2 := by
    exact_mod_cast sumTwoSquares_mul_sq_le_mul_divCount_sq hm (Nat.succ_pos k)
  calc (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2
      ≤ ((sumTwoSquares m : ℝ) * (RiemannZeta.divCount (k + 1) : ℝ) ^ 2) /
          ((k + 1 : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hle (by positivity)
    _ = (sumTwoSquares m : ℝ) *
          ((RiemannZeta.divCount (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring

/-- Tail bound for the square-multiplier series (``):
$\sum_{k > y} r_2(mk^2) / k^2 \le C\, r_2(m)\, y^{-1} (\log(2y))^3$ for $m \ge 1$, $y \ge 1$. -/
theorem exists_tsum_tail_sumTwoSquares_mul_sq_div_sq :
    ∃ C > 0, ∀ (m : ℕ) (y : ℝ), 1 ≤ m → 1 ≤ y →
      (Summable fun k : ℕ ↦
        (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ∧
      ∑' k : ℕ, (if y < ((k + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
        C * (sumTwoSquares m : ℝ) * y⁻¹ * (Real.log (2 * y)) ^ 3 := by
  obtain ⟨C, hC, hsum_d, hbd_d⟩ := exists_tsum_tail_divCount_sq_div_sq
  refine ⟨C, hC, fun m y hm hy ↦ ⟨summable_sumTwoSquares_mul_sq_div_sq hm, ?_⟩⟩
  have hsum_tail_d : Summable fun k : ℕ ↦ if y < ((k + 1 : ℕ) : ℝ) then
      (RiemannZeta.divCount (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 else 0 :=
    hsum_d.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun k ↦ by
      split_ifs <;> [exact le_rfl; positivity]
  have hsum_tail_r : Summable fun k : ℕ ↦ if y < ((k + 1 : ℕ) : ℝ) then
      (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0 :=
    (summable_sumTwoSquares_mul_sq_div_sq hm).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) fun k ↦ by split_ifs <;> [exact le_rfl; positivity]
  have hpt : ∀ k : ℕ,
      (if y < ((k + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
      (sumTwoSquares m : ℝ) * (if y < ((k + 1 : ℕ) : ℝ) then
        (RiemannZeta.divCount (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) := fun k ↦ by
    split_ifs
    · have hle : (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) ≤
          (sumTwoSquares m : ℝ) * (RiemannZeta.divCount (k + 1) : ℝ) ^ 2 := by
        exact_mod_cast sumTwoSquares_mul_sq_le_mul_divCount_sq hm (Nat.succ_pos k)
      calc (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2
          ≤ ((sumTwoSquares m : ℝ) * (RiemannZeta.divCount (k + 1) : ℝ) ^ 2) /
              ((k + 1 : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hle (by positivity)
        _ = (sumTwoSquares m : ℝ) *
              ((RiemannZeta.divCount (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
    · simp
  calc ∑' k : ℕ, (if y < ((k + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0)
      ≤ ∑' k : ℕ, (sumTwoSquares m : ℝ) * (if y < ((k + 1 : ℕ) : ℝ) then
          (RiemannZeta.divCount (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) :=
        hsum_tail_r.tsum_le_tsum hpt (hsum_tail_d.mul_left _)
    _ = (sumTwoSquares m : ℝ) * ∑' k : ℕ, (if y < ((k + 1 : ℕ) : ℝ) then
          (RiemannZeta.divCount (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) := tsum_mul_left
    _ ≤ (sumTwoSquares m : ℝ) * (C * y⁻¹ * (Real.log (2 * y)) ^ 3) :=
        mul_le_mul_of_nonneg_left (hbd_d y hy) (Nat.cast_nonneg _)
    _ = C * (sumTwoSquares m : ℝ) * y⁻¹ * (Real.log (2 * y)) ^ 3 := by ring

/-- Full-series bound (``):
$\sum_{k=1}^\infty r_2(mk^2) / k^2 \le C\, r_2(m)$ for all $m \ge 1$. -/
theorem exists_tsum_sumTwoSquares_mul_sq_div_sq :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∑' k : ℕ, (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        C * (sumTwoSquares m : ℝ) := by
  obtain ⟨C₁, hC₁, htail⟩ := exists_tsum_tail_sumTwoSquares_mul_sq_div_sq
  refine ⟨1 + C₁ * (Real.log 2) ^ 3, by positivity, fun m hm ↦ ?_⟩
  have hsum := summable_sumTwoSquares_mul_sq_div_sq hm
  have hsplit : (∑' k : ℕ, (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) =
      (sumTwoSquares m : ℝ) + ∑' k : ℕ, (if (1 : ℝ) < ((k + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) := by
    rw [hsum.tsum_eq_zero_add]
    congr 1
    · simp
    · have htail_s : Summable fun k : ℕ ↦ if (1 : ℝ) < ((k + 1 : ℕ) : ℝ) then
          (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0 :=
        hsum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun k ↦ by
          split_ifs <;> [exact le_rfl; positivity]
      rw [htail_s.tsum_eq_zero_add]
      have h0 : (if (1 : ℝ) < ((0 + 1 : ℕ) : ℝ) then
          (sumTwoSquares (m * (0 + 1) ^ 2) : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ 2 else 0) = 0 := by simp
      rw [h0, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hk : (1 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by norm_cast; omega
      simp only [hk, ↓reduceIte]
  have hbd := (htail m 1 hm le_rfl).2
  rw [hsplit]
  have hbd' : ∑' k : ℕ, (if (1 : ℝ) < ((k + 1 : ℕ) : ℝ) then
      (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
      C₁ * (sumTwoSquares m : ℝ) * (Real.log 2) ^ 3 := by
    simpa using hbd
  linarith

/-! ### 4. Logarithmic-Proximity Sums (``, ``, ``) -/

private lemma clippedInvLog_div_le_div_of_sub_div {T a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hsub : c / b ≤ (b - a) / b) : clippedInvLog T (a / b) ≤ b / c := by
  have hlog : c / b ≤ Real.log (b / a) := hsub.trans (sub_div_le_log_div ha hb)
  have hlog_pos : 0 < Real.log (b / a) := lt_of_lt_of_le (div_pos hc hb) hlog
  rw [clippedInvLog_div_symm]
  refine (clippedInvLog_le_inv_abs_log hlog_pos.ne').trans ?_
  rw [abs_of_pos hlog_pos, inv_le_iff_one_le_mul₀' hlog_pos, ← mul_div_assoc, one_le_div hc]
  exact (div_le_iff₀ hb).mp hlog

private lemma sum_nearLeft_inv_mul_clippedInvLog_le {M T : ℝ} (hM : 1 ≤ M) (hT : 1 ≤ T) :
    ∑ k ∈ (Finset.Icc 1 ⌊M⌋₊).filter (fun k : ℕ ↦ M / 2 < (k : ℝ)),
      (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M) ≤
      4 * (T / M) + 2 * (1 + Real.log M) := by
  let S := (Finset.Icc 1 ⌊M⌋₊).filter (fun k : ℕ ↦ M / 2 < (k : ℝ))
  let S_box := S.filter (fun k : ℕ ↦ M - 1 ≤ (k : ℝ))
  let S_band := S.filter (fun k : ℕ ↦ (k : ℝ) < M - 1)
  have hdisj : Disjoint S_box S_band := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hunion : S_box ∪ S_band = S := by
    ext k; simp only [S_box, S_band, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_or_gt (M - 1) (k : ℝ)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have hbox_card : S_box.card ≤ 2 := by
    have hsub : S_box ⊆ Finset.Icc ⌊M - 1⌋₊ ⌊M⌋₊ := fun k hk ↦ by
      simp only [S_box, S, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      exact ⟨Nat.cast_le.mp ((Nat.floor_le (by linarith)).trans hk.2), hk.1.1.2⟩
    have hfl_lt : (⌊M⌋₊ : ℝ) < (⌊M - 1⌋₊ : ℝ) + 2 := by
      linarith [Nat.floor_le (by linarith : 0 ≤ M), Nat.lt_floor_add_one (M - 1)]
    have hnat_lt : ⌊M⌋₊ < ⌊M - 1⌋₊ + 2 := by exact_mod_cast hfl_lt
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hbox_sum : ∑ k ∈ S_box, (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M) ≤ 4 * (T / M) := by
    calc ∑ k ∈ S_box, (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)
        ≤ ∑ _k ∈ S_box, (2 / M) * T := Finset.sum_le_sum fun k hk ↦ by
          have hkM2 : M / 2 < (k : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          have hinv : 1 / (k : ℝ) ≤ 2 / M := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
          exact mul_le_mul hinv (clippedInvLog_le_left T _)
            (clippedInvLog_nonneg (by linarith) _) (by positivity)
      _ = (S_box.card : ℝ) * (2 / M * T) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (2 / M * T) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbox_card) (by positivity)
      _ = 4 * (T / M) := by ring
  have hband_sum : ∑ k ∈ S_band, (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M) ≤
      2 * (1 + Real.log M) := by
    have hM1 : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by simpa using hM)
    have hk_lt : ∀ k ∈ S_band, k < ⌊M⌋₊ := fun k hk ↦ by
      have hkM : (k : ℝ) < M - 1 := (Finset.mem_filter.mp hk).2
      exact Nat.cast_lt.mp (hkM.trans (by linarith [Nat.lt_floor_add_one M]))
    calc ∑ k ∈ S_band, (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)
        ≤ ∑ k ∈ S_band, 2 / ((⌊M⌋₊ - k : ℕ) : ℝ) := Finset.sum_le_sum fun k hk ↦ by
          have hkM2 : M / 2 < (k : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          have hk_pos : (0 : ℝ) < k := by linarith
          have hk_lt_fl : k < ⌊M⌋₊ := hk_lt k hk
          have hsub : ((⌊M⌋₊ - k : ℕ) : ℝ) ≤ M - (k : ℝ) := by
            rw [Nat.cast_sub hk_lt_fl.le]; linarith [Nat.floor_le (by linarith : 0 ≤ M)]
          have hn_pos : (0 : ℝ) < (⌊M⌋₊ - k : ℕ) := Nat.cast_pos.mpr (by omega)
          have hclip : clippedInvLog T ((k : ℝ) / M) ≤ M / ((⌊M⌋₊ - k : ℕ) : ℝ) :=
            clippedInvLog_div_le_div_of_sub_div hk_pos (by linarith) hn_pos
              (div_le_div_of_nonneg_right hsub (by linarith))
          have hinv : 1 / (k : ℝ) ≤ 2 / M := by
            rw [div_le_div_iff₀ hk_pos (by linarith)]; linarith
          calc (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)
              ≤ (2 / M) * (M / ((⌊M⌋₊ - k : ℕ) : ℝ)) :=
                mul_le_mul hinv hclip (clippedInvLog_nonneg (by linarith) _) (by positivity)
            _ = 2 / ((⌊M⌋₊ - k : ℕ) : ℝ) := by field_simp
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊M⌋₊, 2 / (d : ℝ) := by
          rw [← Finset.sum_image (f := fun d : ℕ ↦ 2 / (d : ℝ)) (g := fun k : ℕ ↦ ⌊M⌋₊ - k)
            (fun a ha b hb h ↦ by
              rw [Finset.mem_coe] at ha hb
              have ha' := hk_lt a ha; have hb' := hk_lt b hb; dsimp only at h; omega)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun _ _ _ ↦ by positivity)
          rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
          have hk' := hk_lt k hk; rw [Finset.mem_Icc]; omega
      _ = 2 * ∑ d ∈ Finset.Icc 1 ⌊M⌋₊, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * (1 + Real.log (⌊M⌋₊ : ℝ)) := by gcongr; exact harmonic_sum_le hM1
      _ ≤ 2 * (1 + Real.log M) := by gcongr; exact Nat.floor_le (by linarith)
  change ∑ k ∈ S, _ ≤ _
  rw [← hunion, Finset.sum_union hdisj]; linarith

private lemma sum_nearRight_inv_mul_clippedInvLog_le {M T : ℝ} (hM : 1 ≤ M) (hT : 1 ≤ T) :
    ∑ k ∈ (Finset.Icc 1 ⌊2 * M⌋₊).filter (fun k : ℕ ↦ M < (k : ℝ)),
      (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M) ≤
      T / M + 2 * (1 + Real.log (2 * M)) := by
  let S := (Finset.Icc 1 ⌊2 * M⌋₊).filter (fun k : ℕ ↦ M < (k : ℝ))
  let S_box := S.filter (fun k : ℕ ↦ (k : ℝ) ≤ M + 1)
  let S_band := S.filter (fun k : ℕ ↦ M + 1 < (k : ℝ))
  have hdisj : Disjoint S_box S_band := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hunion : S_box ∪ S_band = S := by
    ext k; simp only [S_box, S_band, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_or_gt (k : ℝ) (M + 1)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have hbox_card : S_box.card ≤ 1 := by
    have hsub : S_box ⊆ {⌊M⌋₊ + 1} := fun k hk ↦ by
      simp only [S_box, S, Finset.mem_filter, Finset.mem_singleton] at hk ⊢
      have hk_gt : ⌊M⌋₊ < k := by
        by_contra hle; push Not at hle
        linarith [(Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith : 0 ≤ M)), hk.1.2]
      have hk_lt : k < ⌊M⌋₊ + 2 :=
        by exact_mod_cast (by linarith [hk.2, Nat.lt_floor_add_one M] : (k : ℝ) < (⌊M⌋₊ : ℝ) + 2)
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hbox_sum : ∑ k ∈ S_box, (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M) ≤ T / M := by
    calc ∑ k ∈ S_box, (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)
        ≤ ∑ _k ∈ S_box, (1 / M) * T := Finset.sum_le_sum fun k hk ↦ by
          have hkM : M < (k : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          exact mul_le_mul (one_div_le_one_div_of_le (by linarith) hkM.le)
            (clippedInvLog_le_left T _) (clippedInvLog_nonneg (by linarith) _) (by positivity)
      _ = (S_box.card : ℝ) * (1 / M * T) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / M * T) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbox_card) (by positivity)
      _ = T / M := by ring
  have hband_sum : ∑ k ∈ S_band, (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M) ≤
      2 * (1 + Real.log (2 * M)) := by
    have h2M1 : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hfl_le : ((⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ M + 1 := by
      push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ M)]
    have hk_gt : ∀ k ∈ S_band, ⌊M⌋₊ + 1 < k := fun k hk ↦
      Nat.cast_lt.mp (hfl_le.trans_lt (Finset.mem_filter.mp hk).2)
    calc ∑ k ∈ S_band, (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)
        ≤ ∑ k ∈ S_band, 1 / ((k - (⌊M⌋₊ + 1) : ℕ) : ℝ) := Finset.sum_le_sum fun k hk ↦ by
          have hkM : M < (k : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          have hk_pos : (0 : ℝ) < k := by linarith
          have hk_gt_fl := hk_gt k hk
          have hsub : ((k - (⌊M⌋₊ + 1) : ℕ) : ℝ) ≤ (k : ℝ) - M := by
            rw [Nat.cast_sub hk_gt_fl.le, Nat.cast_add, Nat.cast_one]
            linarith [Nat.lt_floor_add_one M]
          have hn_pos : (0 : ℝ) < (k - (⌊M⌋₊ + 1) : ℕ) := Nat.cast_pos.mpr (by omega)
          have hclip : clippedInvLog T ((k : ℝ) / M) ≤
              (k : ℝ) / ((k - (⌊M⌋₊ + 1) : ℕ) : ℝ) := by
            rw [clippedInvLog_div_symm]
            exact clippedInvLog_div_le_div_of_sub_div (by linarith) hk_pos hn_pos
              (div_le_div_of_nonneg_right hsub hk_pos.le)
          calc (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)
              ≤ (1 / (k : ℝ)) * ((k : ℝ) / ((k - (⌊M⌋₊ + 1) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hclip (by positivity)
            _ = 1 / ((k - (⌊M⌋₊ + 1) : ℕ) : ℝ) := by field_simp [hk_pos.ne']
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊2 * M⌋₊, (1 : ℝ) / (d : ℝ) := by
          rw [← Finset.sum_image (f := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ))
            (g := fun k : ℕ ↦ k - (⌊M⌋₊ + 1))
            (fun a ha b hb h ↦ by
              rw [Finset.mem_coe] at ha hb
              have ha' := hk_gt a ha; have hb' := hk_gt b hb; dsimp only at h; omega)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun _ _ _ ↦ by positivity)
          rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
          have hk_gt' := hk_gt k hk
          have hk_le' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).2
          rw [Finset.mem_Icc]; omega
      _ ≤ 1 + Real.log (⌊2 * M⌋₊ : ℝ) := harmonic_sum_le h2M1
      _ ≤ 1 + Real.log (2 * M) := by gcongr; exact Nat.floor_le (by linarith)
      _ ≤ 2 * (1 + Real.log (2 * M)) := by
          linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * M)]
  change ∑ k ∈ S, _ ≤ _
  rw [← hunion, Finset.sum_union hdisj]; linarith

private lemma sum_range_mul_one_add_le_of_filter {N : ℕ} {f c : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hc : ∀ k, 0 ≤ c k) {S : Finset ℕ} {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hfar : ∀ k, 1 ≤ k → f k ≠ 0 → k ∉ S → 1 + c k ≤ A₀) :
    ∑ m ∈ Finset.range N, f (m + 1) * (1 + c (m + 1)) ≤
      A₀ * ∑ m ∈ Finset.range N, f (m + 1) + ∑ k ∈ S, f k * c k := by
  have hterm :
      ∑ m ∈ Finset.range N, f (m + 1) * (1 + c (m + 1)) ≤
        A₀ * ∑ m ∈ Finset.range N, f (m + 1) +
          ∑ m ∈ Finset.range N, (if m + 1 ∈ S then f (m + 1) * c (m + 1) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hmS : m + 1 ∈ S
    · simp only [hmS, ↓reduceIte]; nlinarith [hf (m + 1), hc (m + 1)]
    · simp only [hmS, ↓reduceIte, add_zero]
      rcases eq_or_ne (f (m + 1)) 0 with hf0 | hfne
      · simp [hf0]
      · exact (mul_le_mul_of_nonneg_left
          (hfar (m + 1) (Nat.succ_pos m) hfne hmS) (hf (m + 1))).trans_eq (mul_comm _ _)
  have hsub :
      ∑ m ∈ Finset.range N, (if m + 1 ∈ S then f (m + 1) * c (m + 1) else 0) ≤
        ∑ k ∈ S, f k * c k := by
    rw [← Finset.sum_filter,
      ← Finset.sum_image (f := fun k ↦ f k * c k) (g := fun m ↦ m + 1)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
      (fun _ _ _ ↦ mul_nonneg (hf _) (hc _))
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    exact (Finset.mem_filter.mp hm).2
  linarith

private lemma exists_tsum_tail_sumTwoSquares_div_five_fourths :
    ∃ C > 0, (Summable fun m : ℕ ↦
        (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) ∧
      ∀ M : ℝ, 1 ≤ M →
        ∑' m : ℕ, (if M < ((m + 1 : ℕ) : ℝ) then
          (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) else 0) ≤
          C * M ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨K, hK, hsum, hbd⟩ := exists_dyadic_tail_real_of_sum_le
    (g := fun k ↦ (sumTwoSquares k : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (α := 5 / 4) (by norm_num)
    (p := 0) (by norm_num : (0 : ℝ) ≤ 9) fun N hN ↦ by
      have hsub : Finset.Icc 1 N ⊆ Finset.Icc 0 ⌊(N : ℝ)⌋₊ := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk ⊢; rw [Nat.floor_natCast]; exact ⟨Nat.zero_le _, hk.2⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ ↦ (Nat.cast_nonneg (sumTwoSquares k) : (0 : ℝ) ≤ _))
      simpa [pow_zero, mul_one] using hle.trans (sum_sumTwoSquares_le (by exact_mod_cast hN))
  refine ⟨9 * K, by positivity, hsum, fun M hM ↦ ?_⟩
  simpa [show (1 : ℝ) - 5 / 4 = -(1 / 4 : ℝ) by norm_num, pow_zero, mul_one,
    mul_comm, mul_assoc] using hbd M hM

private lemma sum_nearLeft_sumTwoSquares_div_mul_clippedInvLog_le
    {C_ε ε : ℝ} (hC_ε : 0 ≤ C_ε) (hε : 0 < ε)
    (hrpow : ∀ m : ℕ, 1 ≤ m → (sumTwoSquares m : ℝ) ≤ C_ε * (m : ℝ) ^ ε)
    {α M T : ℝ} (hα : 1 ≤ α) (hM : 1 ≤ M) (hT : 1 ≤ T) :
    ∑ k ∈ (Finset.Icc 1 ⌊M⌋₊).filter (fun k : ℕ ↦ M / 2 < (k : ℝ)),
      (sumTwoSquares k : ℝ) / (k : ℝ) ^ α * clippedInvLog T ((k : ℝ) / M) ≤
      C_ε * M ^ ε * (4 * (T / M) + 2 * (1 + Real.log M)) := by
  let S_L := (Finset.Icc 1 ⌊M⌋₊).filter (fun k : ℕ ↦ M / 2 < (k : ℝ))
  have hM_pos : 0 < M := by linarith
  have hterm : ∀ k ∈ S_L,
      (sumTwoSquares k : ℝ) / (k : ℝ) ^ α * clippedInvLog T ((k : ℝ) / M) ≤
      C_ε * M ^ ε * ((1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)) := fun k hk ↦ by
    have hk_mem := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk_leM : (k : ℝ) ≤ M :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk_mem.1).2).trans (Nat.floor_le hM_pos.le)
    have hr2 : (sumTwoSquares k : ℝ) ≤ C_ε * M ^ ε :=
      (hrpow k hk1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hk_pos.le hk_leM hε.le) hC_ε)
    have hpow : (k : ℝ) ≤ (k : ℝ) ^ α := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hk1 : (1 : ℝ) ≤ k) hα
    have hinv : 1 / (k : ℝ) ^ α ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hpow
    calc (sumTwoSquares k : ℝ) / (k : ℝ) ^ α * clippedInvLog T ((k : ℝ) / M)
        = (sumTwoSquares k : ℝ) * (1 / (k : ℝ) ^ α * clippedInvLog T ((k : ℝ) / M)) := by ring
      _ ≤ (C_ε * M ^ ε) * ((1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)) :=
          mul_le_mul hr2 (mul_le_mul_of_nonneg_right hinv (clippedInvLog_nonneg (by linarith) _))
            (mul_nonneg (by positivity) (clippedInvLog_nonneg (by linarith) _)) (by positivity)
      _ = C_ε * M ^ ε * ((1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)) := by ring
  calc ∑ k ∈ S_L, (sumTwoSquares k : ℝ) / (k : ℝ) ^ α * clippedInvLog T ((k : ℝ) / M)
      ≤ ∑ k ∈ S_L, C_ε * M ^ ε * ((1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)) :=
        Finset.sum_le_sum hterm
    _ = C_ε * M ^ ε * ∑ k ∈ S_L, (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C_ε * M ^ ε * (4 * (T / M) + 2 * (1 + Real.log M)) := by
        gcongr; exact sum_nearLeft_inv_mul_clippedInvLog_le hM hT

private lemma sum_nearRight_sumTwoSquares_div_mul_clippedInvLog_le
    {C_ε ε : ℝ} (hC_ε : 0 ≤ C_ε) (hε : 0 < ε)
    (hrpow : ∀ m : ℕ, 1 ≤ m → (sumTwoSquares m : ℝ) ≤ C_ε * (m : ℝ) ^ ε)
    {α M T : ℝ} (hα : 1 ≤ α) (hM : 1 ≤ M) (hT : 1 ≤ T) :
    ∑ k ∈ (Finset.Icc 1 ⌊2 * M⌋₊).filter (fun k : ℕ ↦ M < (k : ℝ)),
      (sumTwoSquares k : ℝ) / (k : ℝ) ^ α * clippedInvLog T ((k : ℝ) / M) ≤
      C_ε * (2 : ℝ) ^ ε * M ^ (ε + 1 - α) * (T / M + 2 * (1 + Real.log (2 * M))) := by
  let S_R := (Finset.Icc 1 ⌊2 * M⌋₊).filter (fun k : ℕ ↦ M < (k : ℝ))
  have hM_pos : 0 < M := by linarith
  have hterm : ∀ k ∈ S_R,
      (sumTwoSquares k : ℝ) / (k : ℝ) ^ α * clippedInvLog T ((k : ℝ) / M) ≤
      C_ε * (2 : ℝ) ^ ε * M ^ (ε + 1 - α) *
        ((1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)) := fun k hk ↦ by
    have hk_mem := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk2M : (k : ℝ) ≤ 2 * M :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk_mem.1).2).trans (Nat.floor_le (by linarith))
    have hr2 : (sumTwoSquares k : ℝ) ≤ C_ε * (2 : ℝ) ^ ε * M ^ ε := by
      calc (sumTwoSquares k : ℝ) ≤ C_ε * (k : ℝ) ^ ε := hrpow k hk1
        _ ≤ C_ε * (2 * M) ^ ε :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk_pos.le hk2M hε.le) hC_ε
        _ = C_ε * (2 : ℝ) ^ ε * M ^ ε := by rw [Real.mul_rpow (by norm_num) hM_pos.le]; ring
    have hpow_ge : (k : ℝ) * M ^ (α - 1) ≤ (k : ℝ) ^ α := by
      calc (k : ℝ) * M ^ (α - 1) ≤ (k : ℝ) * (k : ℝ) ^ (α - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hM_pos.le hk_mem.2.le (by linarith)) hk_pos.le
        _ = (k : ℝ) ^ (1 + (α - 1)) := by rw [Real.rpow_add hk_pos, Real.rpow_one]
        _ = (k : ℝ) ^ α := by ring_nf
    have hinv : 1 / (k : ℝ) ^ α ≤ M ^ (1 - α) * (1 / (k : ℝ)) := by
      rw [show (1 : ℝ) - α = -(α - 1) by ring, Real.rpow_neg hM_pos.le,
        one_div, one_div, ← mul_inv_rev, inv_le_inv₀ (by positivity) (by positivity)]
      exact hpow_ge
    calc (sumTwoSquares k : ℝ) / (k : ℝ) ^ α * clippedInvLog T ((k : ℝ) / M)
        = (sumTwoSquares k : ℝ) * (1 / (k : ℝ) ^ α) * clippedInvLog T ((k : ℝ) / M) := by ring
      _ ≤ (C_ε * (2 : ℝ) ^ ε * M ^ ε) * (M ^ (1 - α) * (1 / (k : ℝ))) *
            clippedInvLog T ((k : ℝ) / M) := by
          gcongr; exact clippedInvLog_nonneg (by linarith) _
      _ = C_ε * (2 : ℝ) ^ ε * M ^ (ε + 1 - α) *
            ((1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)) := by
          rw [show ε + 1 - α = ε + (1 - α) by ring, Real.rpow_add hM_pos]; ring
  calc ∑ k ∈ S_R, (sumTwoSquares k : ℝ) / (k : ℝ) ^ α * clippedInvLog T ((k : ℝ) / M)
      ≤ ∑ k ∈ S_R, C_ε * (2 : ℝ) ^ ε * M ^ (ε + 1 - α) *
          ((1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M)) := Finset.sum_le_sum hterm
    _ = C_ε * (2 : ℝ) ^ ε * M ^ (ε + 1 - α) *
          ∑ k ∈ S_R, (1 / (k : ℝ)) * clippedInvLog T ((k : ℝ) / M) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C_ε * (2 : ℝ) ^ ε * M ^ (ε + 1 - α) * (T / M + 2 * (1 + Real.log (2 * M))) := by
        gcongr; exact sum_nearRight_inv_mul_clippedInvLog_le hM hT

/-- Weighted Mellin-truncation series bound (``): for every $\varepsilon > 0$,
$\sum_{m=1}^\infty \frac{r_2(m)}{m^{1 + \delta}} \bigl(1 + \mathrm{clippedInvLog}(T, Y/m)\bigr)
\le C_\varepsilon (\delta^{-1} + Y^\varepsilon (T / Y + \log Y))$ uniformly for
$0 < \delta \le 1$, $T \ge 1$, $Y \ge 2$. -/
theorem exists_tsum_sumTwoSquares_minInvLog_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {δ T Y : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ T → 2 ≤ Y →
      Summable (fun m : ℕ ↦ (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + δ) *
        (1 + clippedInvLog T (Y / ((m + 1 : ℕ) : ℝ)))) ∧
      ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + δ) *
        (1 + clippedInvLog T (Y / ((m + 1 : ℕ) : ℝ))) ≤
        C * (δ⁻¹ + Y ^ ε * (T / Y + Real.log Y)) := by
  obtain ⟨C_d, hC_d, hdir⟩ := exists_sum_sumTwoSquares_div_rpow_le_inv_sub
  obtain ⟨C_ε, hC_ε, hrpow⟩ := exists_sumTwoSquares_le_rpow hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A₀ : ℝ := 1 + (Real.log 2)⁻¹
  let B₀ : ℝ := 1 + (Real.log 2)⁻¹ + 1
  let K_far : ℝ := A₀ * C_d
  let K_near : ℝ := C_ε * (2 : ℝ) ^ ε * (5 + 4 * B₀)
  refine ⟨max K_far K_near, by positivity, fun {δ T Y} hδ hδ1 hT hY ↦ ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hlogY : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log Y := by
    rw [← div_eq_inv_mul, one_le_div hlog2_pos]; exact hlogY
  have h1_logY : 1 + Real.log Y ≤ A₀ * Real.log Y := by
    linarith [show A₀ * Real.log Y = (Real.log 2)⁻¹ * Real.log Y + Real.log Y by ring]
  have h1_log2Y : 1 + Real.log (2 * Y) ≤ B₀ * Real.log Y := by
    rw [Real.log_mul (by norm_num) hY_pos.ne']
    linarith [show B₀ * Real.log Y = (Real.log 2)⁻¹ * Real.log Y + Real.log Y + Real.log Y by ring]
  let S := (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun k : ℕ ↦ Y / 2 < (k : ℝ))
  have hnear_bd :
      ∑ k ∈ S, (sumTwoSquares k : ℝ) / (k : ℝ) ^ (1 + δ) * clippedInvLog T (Y / (k : ℝ)) ≤
        K_near * Y ^ ε * (T / Y + Real.log Y) := by
    let S_L := (Finset.Icc 1 ⌊Y⌋₊).filter (fun k : ℕ ↦ Y / 2 < (k : ℝ))
    let S_R := (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun k : ℕ ↦ Y < (k : ℝ))
    have hsubL : S.filter (fun k : ℕ ↦ (k : ℝ) ≤ Y) ⊆ S_L := fun k hk ↦ by
      simp only [S, S_L, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨hk.1.1.1, Nat.le_floor hk.2⟩, hk.1.2⟩
    have hsubR : S.filter (fun k : ℕ ↦ ¬ (k : ℝ) ≤ Y) ⊆ S_R := fun k hk ↦ by
      simp only [S, S_R, Finset.mem_filter, Finset.mem_Icc, not_le] at hk ⊢
      exact ⟨hk.1.1, hk.2⟩
    have hL := sum_nearLeft_sumTwoSquares_div_mul_clippedInvLog_le hC_ε.le hε hrpow
      (by linarith : (1 : ℝ) ≤ 1 + δ) (by linarith : 1 ≤ Y) hT
    have hR := sum_nearRight_sumTwoSquares_div_mul_clippedInvLog_le hC_ε.le hε hrpow
      (by linarith : (1 : ℝ) ≤ 1 + δ) (by linarith : 1 ≤ Y) hT
    have h2eps : (1 : ℝ) ≤ (2 : ℝ) ^ ε := Real.one_le_rpow (by norm_num) hε.le
    have hYexp : Y ^ (ε + 1 - (1 + δ)) ≤ Y ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hL2 : C_ε * Y ^ ε * (4 * (T / Y) + 2 * (1 + Real.log Y)) ≤
        C_ε * (2 : ℝ) ^ ε * Y ^ ε * (4 * (T / Y) + 2 * (1 + Real.log Y)) := by
      have hnn : 0 ≤ 4 * (T / Y) + 2 * (1 + Real.log Y) := by
        have : 0 ≤ Real.log Y := by linarith
        positivity
      have hce : C_ε ≤ C_ε * (2 : ℝ) ^ ε := le_mul_of_one_le_right hC_ε.le h2eps
      gcongr
    have hR2 : C_ε * (2 : ℝ) ^ ε * Y ^ (ε + 1 - (1 + δ)) * (T / Y + 2 * (1 + Real.log (2 * Y))) ≤
        C_ε * (2 : ℝ) ^ ε * Y ^ ε * (T / Y + 2 * (1 + Real.log (2 * Y))) := by
      have hnn : 0 ≤ T / Y + 2 * (1 + Real.log (2 * Y)) := by
        have : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
        positivity
      gcongr
    have hlin : 4 * (T / Y) + 2 * (1 + Real.log Y) + (T / Y + 2 * (1 + Real.log (2 * Y))) ≤
        (5 + 4 * B₀) * (T / Y + Real.log Y) := by
      have hAB : 2 * A₀ + 2 * B₀ ≤ 4 * B₀ := by dsimp [A₀, B₀]; linarith
      nlinarith [show 0 ≤ T / Y by positivity, show 0 ≤ Real.log Y by linarith]
    have hsymm_eq :
        ∑ k ∈ S, (sumTwoSquares k : ℝ) / (k : ℝ) ^ (1 + δ) * clippedInvLog T (Y / (k : ℝ)) =
        ∑ k ∈ S, (sumTwoSquares k : ℝ) / (k : ℝ) ^ (1 + δ) * clippedInvLog T ((k : ℝ) / Y) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [clippedInvLog_div_symm]
    calc ∑ k ∈ S, (sumTwoSquares k : ℝ) / (k : ℝ) ^ (1 + δ) * clippedInvLog T (Y / (k : ℝ))
        = ∑ k ∈ S.filter (fun k : ℕ ↦ (k : ℝ) ≤ Y),
              (sumTwoSquares k : ℝ) / (k : ℝ) ^ (1 + δ) * clippedInvLog T ((k : ℝ) / Y) +
            ∑ k ∈ S.filter (fun k : ℕ ↦ ¬ (k : ℝ) ≤ Y),
              (sumTwoSquares k : ℝ) / (k : ℝ) ^ (1 + δ) * clippedInvLog T ((k : ℝ) / Y) := by
          rw [hsymm_eq, ← Finset.sum_filter_add_sum_filter_not S (fun k : ℕ ↦ (k : ℝ) ≤ Y)]
      _ ≤ ∑ k ∈ S_L, (sumTwoSquares k : ℝ) / (k : ℝ) ^ (1 + δ) * clippedInvLog T ((k : ℝ) / Y) +
            ∑ k ∈ S_R, (sumTwoSquares k : ℝ) / (k : ℝ) ^ (1 + δ) * clippedInvLog T ((k : ℝ) / Y) :=
          add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg hsubL
              fun _ _ _ ↦ mul_nonneg (by positivity) (clippedInvLog_nonneg (by linarith) _))
            (Finset.sum_le_sum_of_subset_of_nonneg hsubR
              fun _ _ _ ↦ mul_nonneg (by positivity) (clippedInvLog_nonneg (by linarith) _))
      _ ≤ C_ε * (2 : ℝ) ^ ε * Y ^ ε * (4 * (T / Y) + 2 * (1 + Real.log Y)) +
            C_ε * (2 : ℝ) ^ ε * Y ^ ε * (T / Y + 2 * (1 + Real.log (2 * Y))) :=
          add_le_add (hL.trans hL2) (hR.trans hR2)
      _ = C_ε * (2 : ℝ) ^ ε * Y ^ ε *
            (4 * (T / Y) + 2 * (1 + Real.log Y) + (T / Y + 2 * (1 + Real.log (2 * Y)))) := by ring
      _ ≤ C_ε * (2 : ℝ) ^ ε * Y ^ ε * ((5 + 4 * B₀) * (T / Y + Real.log Y)) := by gcongr
      _ = K_near * Y ^ ε * (T / Y + Real.log Y) := by dsimp [K_near]; ring
  have hrange : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + δ) *
        (1 + clippedInvLog T (Y / ((m + 1 : ℕ) : ℝ))) ≤
        max K_far K_near * (δ⁻¹ + Y ^ ε * (T / Y + Real.log Y)) := fun N ↦ by
    have hA₀ : 1 ≤ A₀ := by dsimp [A₀]; linarith [inv_nonneg.mpr hlog2_pos.le]
    have hsplit_N := sum_range_mul_one_add_le_of_filter (N := N)
      (f := fun k ↦ (sumTwoSquares k : ℝ) / (k : ℝ) ^ (1 + δ))
      (c := fun k ↦ clippedInvLog T (Y / (k : ℝ)))
      (fun _ ↦ by positivity) (fun _ ↦ clippedInvLog_nonneg (by linarith) _) (S := S) hA₀
      fun k hk1 _ hkS ↦ by
        have hkS' : ¬ (1 ≤ k ∧ k ≤ ⌊2 * Y⌋₊ ∧ Y / 2 < (k : ℝ)) := by
          simpa [S, Finset.mem_filter, Finset.mem_Icc] using hkS
        have hfar : clippedInvLog T (Y / (k : ℝ)) ≤ (Real.log 2)⁻¹ := by
          rcases le_or_gt (k : ℝ) (Y / 2) with hle | hgt
          · rw [clippedInvLog_div_symm]
            exact clippedInvLog_div_le_inv_log2 (by positivity) (by linarith)
          · have hnotle : ¬ k ≤ ⌊2 * Y⌋₊ := fun h ↦ hkS' ⟨hk1, h, hgt⟩
            exact clippedInvLog_div_le_inv_log2 hY_pos (Nat.lt_of_floor_lt (by omega)).le
        dsimp [A₀]; linarith
    have hdir_bd := hdir (1 + δ) (by linarith) (by linarith)
    have hsum_part : ∑ m ∈ Finset.range N,
        (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + δ) ≤ C_d * δ⁻¹ := by
      have h1 := hdir_bd.1.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      have h2 := hdir_bd.2
      rw [show (1 + δ) - 1 = δ by ring, div_eq_mul_inv] at h2
      exact h1.trans h2
    have hrhs_nn : 0 ≤ Y ^ ε * (T / Y + Real.log Y) :=
      mul_nonneg (by positivity) (by linarith [show 0 ≤ T / Y by positivity])
    calc ∑ m ∈ Finset.range N, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + δ) *
          (1 + clippedInvLog T (Y / ((m + 1 : ℕ) : ℝ)))
        ≤ A₀ * (C_d * δ⁻¹) + K_near * Y ^ ε * (T / Y + Real.log Y) :=
          hsplit_N.trans (add_le_add (mul_le_mul_of_nonneg_left hsum_part (by linarith)) hnear_bd)
      _ = K_far * δ⁻¹ + K_near * (Y ^ ε * (T / Y + Real.log Y)) := by dsimp [K_far]; ring
      _ ≤ max K_far K_near * δ⁻¹ + max K_far K_near * (Y ^ ε * (T / Y + Real.log Y)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hrhs_nn)
      _ = max K_far K_near * (δ⁻¹ + Y ^ ε * (T / Y + Real.log Y)) := by ring
  have hnn : ∀ m : ℕ, 0 ≤ (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + δ) *
      (1 + clippedInvLog T (Y / ((m + 1 : ℕ) : ℝ))) := fun m ↦
    mul_nonneg (by positivity)
      (by linarith [clippedInvLog_nonneg (by linarith : 0 ≤ T) (Y / ((m + 1 : ℕ) : ℝ))])
  exact ⟨summable_of_sum_range_le hnn hrange, Real.tsum_le_of_sum_range_le hnn hrange⟩

/-- Tail logarithmic-proximity sum (``): for every $\varepsilon > 0$,
$\sum_{m > M} \frac{r_2(m)}{m^{5/4}} \bigl(1 + \mathrm{clippedInvLog}(T, m/M)\bigr)
\le C_\varepsilon M^{\varepsilon - 1/4} (T / M + \log(2M))$ uniformly for $T \ge 1$, $M \ge 1$. -/
theorem exists_tsum_tail_sumTwoSquares_minInvLog_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {T M : ℝ}, 1 ≤ T → 1 ≤ M →
      Summable (fun m : ℕ ↦ if M < ((m + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) *
          (1 + clippedInvLog T (((m + 1 : ℕ) : ℝ) / M)) else 0) ∧
      ∑' m : ℕ, (if M < ((m + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) *
          (1 + clippedInvLog T (((m + 1 : ℕ) : ℝ) / M)) else 0) ≤
        C * M ^ (ε - 1 / 4 : ℝ) * (T / M + Real.log (2 * M)) := by
  obtain ⟨C₅, hC₅, hsum₅, hbd₅⟩ := exists_tsum_tail_sumTwoSquares_div_five_fourths
  obtain ⟨C_ε, hC_ε, hrpow⟩ := exists_sumTwoSquares_le_rpow hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A₀ : ℝ := 1 + (Real.log 2)⁻¹
  let K_far : ℝ := A₀ * C₅ * (Real.log 2)⁻¹
  let K_near : ℝ := C_ε * (2 : ℝ) ^ ε * (1 + 2 * A₀)
  refine ⟨K_far + K_near, by positivity, fun {T M} hT hM ↦ ?_⟩
  have hM_pos : 0 < M := by linarith
  have hlog2M : Real.log 2 ≤ Real.log (2 * M) := Real.log_le_log (by norm_num) (by linarith)
  have h1_log2M : 1 + Real.log (2 * M) ≤ A₀ * Real.log (2 * M) := by
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * M) := by
      rw [← div_eq_inv_mul, one_le_div hlog2_pos]; exact hlog2M
    linarith [show A₀ * Real.log (2 * M) =
      (Real.log 2)⁻¹ * Real.log (2 * M) + Real.log (2 * M) by ring]
  let S := (Finset.Icc 1 ⌊2 * M⌋₊).filter (fun k : ℕ ↦ M < (k : ℝ))
  have hnear_bd :
      ∑ k ∈ S, (sumTwoSquares k : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ) * clippedInvLog T ((k : ℝ) / M) ≤
        K_near * M ^ (ε - 1 / 4 : ℝ) * (T / M + Real.log (2 * M)) := by
    have hR := sum_nearRight_sumTwoSquares_div_mul_clippedInvLog_le hC_ε.le hε hrpow
      (by norm_num : (1 : ℝ) ≤ 5 / 4) hM hT
    have hlin : T / M + 2 * (1 + Real.log (2 * M)) ≤
        (1 + 2 * A₀) * (T / M + Real.log (2 * M)) := by
      nlinarith [show 0 ≤ T / M by positivity, show 0 ≤ Real.log (2 * M) by linarith]
    calc ∑ k ∈ S, (sumTwoSquares k : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ) * clippedInvLog T ((k : ℝ) / M)
        ≤ C_ε * (2 : ℝ) ^ ε * M ^ (ε + 1 - 5 / 4 : ℝ) *
            (T / M + 2 * (1 + Real.log (2 * M))) := hR
      _ ≤ C_ε * (2 : ℝ) ^ ε * M ^ (ε - 1 / 4 : ℝ) *
            ((1 + 2 * A₀) * (T / M + Real.log (2 * M))) := by
          rw [show ε + 1 - (5 / 4 : ℝ) = ε - 1 / 4 by ring]; gcongr
      _ = K_near * M ^ (ε - 1 / 4 : ℝ) * (T / M + Real.log (2 * M)) := by dsimp [K_near]; ring
  have hrange : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, (if M < ((m + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) *
          (1 + clippedInvLog T (((m + 1 : ℕ) : ℝ) / M)) else 0) ≤
        (K_far + K_near) * M ^ (ε - 1 / 4 : ℝ) * (T / M + Real.log (2 * M)) := fun N ↦ by
    let f : ℕ → ℝ := fun k ↦
      if M < (k : ℝ) then (sumTwoSquares k : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ) else 0
    have hA₀ : 1 ≤ A₀ := by dsimp [A₀]; linarith [inv_nonneg.mpr hlog2_pos.le]
    have hsplit_N := sum_range_mul_one_add_le_of_filter (N := N) (f := f)
      (c := fun k ↦ clippedInvLog T ((k : ℝ) / M))
      (fun _ ↦ by dsimp [f]; split_ifs <;> positivity)
      (fun _ ↦ clippedInvLog_nonneg (by linarith) _) (S := S) hA₀ fun k hk1 hfk hkS ↦ by
        have hkM : M < (k : ℝ) := by by_contra hle; apply hfk; simp [f, hle]
        have hkS' : ¬ (1 ≤ k ∧ k ≤ ⌊2 * M⌋₊ ∧ M < (k : ℝ)) := by
          simpa [S, Finset.mem_filter, Finset.mem_Icc] using hkS
        have hnotle : ¬ k ≤ ⌊2 * M⌋₊ := fun h ↦ hkS' ⟨hk1, h, hkM⟩
        have h2M : 2 * M ≤ (k : ℝ) := (Nat.lt_of_floor_lt (by omega)).le
        have hfar : clippedInvLog T ((k : ℝ) / M) ≤ (Real.log 2)⁻¹ := by
          rw [clippedInvLog_div_symm]; exact clippedInvLog_div_le_inv_log2 hM_pos h2M
        dsimp [A₀]; linarith
    have htail_s : Summable fun m : ℕ ↦ f (m + 1) :=
      hsum₅.of_nonneg_of_le (fun _ ↦ by dsimp [f]; split_ifs <;> positivity) fun m ↦ by
        dsimp [f]; split_ifs <;> [exact le_rfl; positivity]
    have hsum_f : ∑ m ∈ Finset.range N, f (m + 1) ≤ C₅ * M ^ (-(1 / 4 : ℝ)) :=
      (htail_s.sum_le_tsum (Finset.range N) fun _ _ ↦ by
        dsimp [f]; split_ifs <;> positivity).trans (hbd₅ M hM)
    have hrpow_M : M ^ (-(1 / 4 : ℝ)) ≤ M ^ (ε - 1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h1_mul : 1 ≤ (Real.log 2)⁻¹ * (T / M + Real.log (2 * M)) := by
      have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * M) := by
        rw [← div_eq_inv_mul, one_le_div hlog2_pos]; exact hlog2M
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ T / M by positivity])
        (inv_nonneg.mpr hlog2_pos.le))
    have hfar_bd : A₀ * ∑ m ∈ Finset.range N, f (m + 1) ≤
        K_far * M ^ (ε - 1 / 4 : ℝ) * (T / M + Real.log (2 * M)) := by
      calc A₀ * ∑ m ∈ Finset.range N, f (m + 1)
          ≤ A₀ * (C₅ * M ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hsum_f (by linarith)
        _ = (A₀ * C₅) * M ^ (-(1 / 4 : ℝ)) * 1 := by ring
        _ ≤ (A₀ * C₅) * M ^ (ε - 1 / 4 : ℝ) *
              ((Real.log 2)⁻¹ * (T / M + Real.log (2 * M))) := by gcongr
        _ = K_far * M ^ (ε - 1 / 4 : ℝ) * (T / M + Real.log (2 * M)) := by dsimp [K_far]; ring
    calc ∑ m ∈ Finset.range N, (if M < ((m + 1 : ℕ) : ℝ) then
          (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) *
            (1 + clippedInvLog T (((m + 1 : ℕ) : ℝ) / M)) else 0)
        = ∑ m ∈ Finset.range N, f (m + 1) * (1 + clippedInvLog T (((m + 1 : ℕ) : ℝ) / M)) :=
          Finset.sum_congr rfl fun m _ ↦ by dsimp [f]; split_ifs <;> ring
      _ ≤ A₀ * ∑ m ∈ Finset.range N, f (m + 1) + ∑ k ∈ S, f k * clippedInvLog T ((k : ℝ) / M) :=
          hsplit_N
      _ = A₀ * ∑ m ∈ Finset.range N, f (m + 1) +
            ∑ k ∈ S, (sumTwoSquares k : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ) *
              clippedInvLog T ((k : ℝ) / M) := by
          congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp [f, (Finset.mem_filter.mp hk).2]
      _ ≤ K_far * M ^ (ε - 1 / 4 : ℝ) * (T / M + Real.log (2 * M)) +
            K_near * M ^ (ε - 1 / 4 : ℝ) * (T / M + Real.log (2 * M)) :=
          add_le_add hfar_bd hnear_bd
      _ = (K_far + K_near) * M ^ (ε - 1 / 4 : ℝ) * (T / M + Real.log (2 * M)) := by ring
  have hnn : ∀ m : ℕ, 0 ≤ if M < ((m + 1 : ℕ) : ℝ) then
      (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) *
        (1 + clippedInvLog T (((m + 1 : ℕ) : ℝ) / M)) else 0 := fun m ↦ by
    split_ifs <;> [exact mul_nonneg (by positivity)
      (by linarith [clippedInvLog_nonneg (by linarith : 0 ≤ T) (((m + 1 : ℕ) : ℝ) / M)]);
      exact le_rfl]
  exact ⟨summable_of_sum_range_le hnn hrange, Real.tsum_le_of_sum_range_le hnn hrange⟩

/-- Finite logarithmic-proximity sum (``): for every $\varepsilon > 0$,
$\sum_{1 \le m \le M} \frac{r_2(m)}{m} \bigl(1 + \mathrm{clippedInvLog}(T, m/M)\bigr)
\le C_\varepsilon M^\varepsilon (T / M + \log(2M))$ uniformly for $T \ge 1$, $M \ge 1$. -/
theorem exists_sum_sumTwoSquares_minInvLog_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {T M : ℝ}, 1 ≤ T → 1 ≤ M →
      ∑ m ∈ Finset.Icc 1 ⌊M⌋₊,
        (sumTwoSquares m : ℝ) / (m : ℝ) * (1 + clippedInvLog T ((m : ℝ) / M)) ≤
        C * M ^ ε * (T / M + Real.log (2 * M)) := by
  obtain ⟨C₁, hC₁, hlog⟩ := exists_sum_sumTwoSquares_div_le_log
  obtain ⟨C_ε, hC_ε, hrpow⟩ := exists_sumTwoSquares_le_rpow hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A₀ : ℝ := 1 + (Real.log 2)⁻¹
  let K_far : ℝ := A₀ ^ 2 * C₁
  let K_near : ℝ := C_ε * (4 + 2 * A₀)
  refine ⟨K_far + K_near, by positivity, fun {T M} hT hM ↦ ?_⟩
  have hM_pos : 0 < M := by linarith
  have hM₀ : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by simpa using hM)
  have hlog2M : Real.log 2 ≤ Real.log (2 * M) := Real.log_le_log (by norm_num) (by linarith)
  have h1_logM : 1 + Real.log M ≤ A₀ * Real.log (2 * M) := by
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * M) := by
      rw [← div_eq_inv_mul, one_le_div hlog2_pos]; exact hlog2M
    have hlogM_le : Real.log M ≤ Real.log (2 * M) := Real.log_le_log hM_pos (by linarith)
    linarith [show A₀ * Real.log (2 * M) =
      (Real.log 2)⁻¹ * Real.log (2 * M) + Real.log (2 * M) by ring]
  let S_L := (Finset.Icc 1 ⌊M⌋₊).filter (fun m : ℕ ↦ M / 2 < (m : ℝ))
  have hpt : ∀ m ∈ Finset.Icc 1 ⌊M⌋₊,
      (sumTwoSquares m : ℝ) / (m : ℝ) * (1 + clippedInvLog T ((m : ℝ) / M)) ≤
      A₀ * ((sumTwoSquares m : ℝ) / (m : ℝ)) +
        if m ∈ S_L then (sumTwoSquares m : ℝ) / (m : ℝ) * clippedInvLog T ((m : ℝ) / M)
        else 0 := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    have hA₀ : 1 ≤ A₀ := by dsimp [A₀]; linarith [inv_nonneg.mpr hlog2_pos.le]
    by_cases hmS : m ∈ S_L
    · simp only [hmS, ↓reduceIte]
      nlinarith [show 0 ≤ (sumTwoSquares m : ℝ) / (m : ℝ) by positivity,
        clippedInvLog_nonneg (by linarith : 0 ≤ T) ((m : ℝ) / M)]
    · simp only [hmS, ↓reduceIte, add_zero]
      have hm_le : (m : ℝ) ≤ M / 2 := by
        by_contra hgt; push Not at hgt; exact hmS (Finset.mem_filter.mpr ⟨hm, hgt⟩)
      have h1c : 1 + clippedInvLog T ((m : ℝ) / M) ≤ A₀ := by
        dsimp [A₀]; linarith [clippedInvLog_div_le_inv_log2 (T := T) (b := M) hm_pos (by linarith)]
      exact (mul_le_mul_of_nonneg_left h1c (by positivity)).trans_eq (mul_comm _ _)
  have hsplit : ∑ m ∈ Finset.Icc 1 ⌊M⌋₊,
      (sumTwoSquares m : ℝ) / (m : ℝ) * (1 + clippedInvLog T ((m : ℝ) / M)) ≤
      A₀ * ∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (sumTwoSquares m : ℝ) / (m : ℝ) +
        ∑ m ∈ S_L, (sumTwoSquares m : ℝ) / (m : ℝ) * clippedInvLog T ((m : ℝ) / M) := by
    refine (Finset.sum_le_sum hpt).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have h1_Meps : (1 : ℝ) ≤ M ^ ε := Real.one_le_rpow hM hε.le
  have hlog_pos : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have hA₀_nn : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hfar_bd : A₀ * ∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (sumTwoSquares m : ℝ) / (m : ℝ) ≤
      K_far * M ^ ε * (T / M + Real.log (2 * M)) := by
    calc A₀ * ∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (sumTwoSquares m : ℝ) / (m : ℝ)
        ≤ A₀ * (C₁ * (1 + Real.log (⌊M⌋₊ : ℝ))) :=
          mul_le_mul_of_nonneg_left (hlog ⌊M⌋₊ hM₀) hA₀_nn
      _ ≤ A₀ * (C₁ * (A₀ * Real.log (2 * M))) := by
          gcongr; exact (add_le_add_right (Real.log_le_log (by exact_mod_cast hM₀)
            (Nat.floor_le hM_pos.le)) 1).trans h1_logM
      _ = K_far * 1 * Real.log (2 * M) := by dsimp [K_far]; ring
      _ ≤ K_far * M ^ ε * (T / M + Real.log (2 * M)) := by
          gcongr; linarith [show 0 ≤ T / M by positivity]
  have hnear_bd : ∑ m ∈ S_L, (sumTwoSquares m : ℝ) / (m : ℝ) * clippedInvLog T ((m : ℝ) / M) ≤
      K_near * M ^ ε * (T / M + Real.log (2 * M)) := by
    have hL : ∑ m ∈ S_L, (sumTwoSquares m : ℝ) / (m : ℝ) * clippedInvLog T ((m : ℝ) / M) ≤
        C_ε * M ^ ε * (4 * (T / M) + 2 * (1 + Real.log M)) := by
      simpa only [Real.rpow_one] using
        sum_nearLeft_sumTwoSquares_div_mul_clippedInvLog_le hC_ε.le hε hrpow le_rfl hM hT
    have hlin : 4 * (T / M) + 2 * (1 + Real.log M) ≤
        (4 + 2 * A₀) * (T / M + Real.log (2 * M)) := by
      have h2 : 2 * (1 + Real.log M) ≤ 2 * (A₀ * Real.log (2 * M)) := by gcongr
      nlinarith [show 0 ≤ T / M by positivity]
    exact hL.trans ((by gcongr : _ ≤ C_ε * M ^ ε * ((4 + 2 * A₀) *
      (T / M + Real.log (2 * M)))).trans_eq (by dsimp [K_near]; ring))
  exact (hsplit.trans (add_le_add hfar_bd hnear_bd)).trans_eq (by ring)

end Papers.arxiv_2110_10796
