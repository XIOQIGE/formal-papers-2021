module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos,
   "Weak Poissonian Correlations", arXiv:2112.11813, https://arxiv.org/abs/2112.11813, DOI:
   https://doi.org/10.1007/s10231-024-01463-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Binary van der Corput Properties and Probabilistic Pair Correlations

Standalone probabilistic and Diophantine helper module for Hauke and Zafeiropoulos,
"Weak Poissonian Correlations" (`arXiv:2112.11813`), establishing the dyadic grid and gap bounds
for the binary van der Corput sequence, reusable subsequence-interpolation criteria via rational
density, and almost-sure Poissonian pair correlation, van der Corput cross-correlation, and
boundary-error convergence for i.i.d. $\mathrm{Uniform}([0, 1])$ random variables.

## Main declarations

* `Papers.arxiv_2112_11813.vdcSeq`, `Papers.arxiv_2112_11813.vdcSeq_mem_dyadic_grid`,
  `Papers.arxiv_2112_11813.vdcSeq_mem_Icc_inv_two_mul`,
  `Papers.arxiv_2112_11813.distInt_vdcSeq_ge`,
  `Papers.arxiv_2112_11813.vdc_count_near_point_le`,
  `Papers.arxiv_2112_11813.vdc_pairCorr_eq_zero_of_lt_half`: the binary van der Corput sequence
  and its dyadic grid, separation, local-count, and small-scale vanishing pair-correlation
  properties.
* `Papers.arxiv_2112_11813.tendsto_of_subseq_sandwich`,
  `Papers.arxiv_2112_11813.tendsto_zero_of_subseq_upper`,
  `Papers.arxiv_2112_11813.tendsto_sq_div_succ_sq`: subsequence-interpolation and
  rational-density limit principles.
* `Papers.arxiv_2112_11813.uniformIccMeasure`, `Papers.arxiv_2112_11813.rawPairCorrOne`,
  `Papers.arxiv_2112_11813.vdcCrossCorr`, `Papers.arxiv_2112_11813.boundaryError`,
  `Papers.arxiv_2112_11813.almost_sure_ppc_vdc_error`,
  `Papers.arxiv_2112_11813.exists_seq_ppc_vdc_error_distinct`: almost-sure convergence of the pair
  correlation, van der Corput cross-correlation, and boundary-error functions for i.i.d. uniform
  random variables in $[0, 1]$, and deterministic extraction via the infinite product measure.

## Source correspondence

* `main.tex` (Section 5):
  - Eq. `(526)`: `Papers.arxiv_2112_11813.vdcSeq`,
    `Papers.arxiv_2112_11813.distInt_vdcSeq_ge`,
    `Papers.arxiv_2112_11813.vdc_pairCorr_eq_zero_of_lt_half`.
  - Lemma 11 and eqs. `(561)`–`(565)`, `(578)`–`(583)`, `(587)`–`(595)`:
    `Papers.arxiv_2112_11813.vdcSeq_mem_dyadic_grid`,
    `Papers.arxiv_2112_11813.vdc_count_near_point_le`,
    `Papers.arxiv_2112_11813.tendsto_of_subseq_sandwich`,
    `Papers.arxiv_2112_11813.tendsto_zero_of_subseq_upper`,
    `Papers.arxiv_2112_11813.almost_sure_ppc_vdc_error`,
    `Papers.arxiv_2112_11813.exists_seq_ppc_vdc_error_distinct`.
  - Eq. `(627)`: `Papers.arxiv_2112_11813.vdcSeq_mem_Icc_inv_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2112_11813

/-! ### 1. Binary van der Corput Sequence and Dyadic Gap Properties -/

/-- The binary van der Corput sequence $z_n = \phi_2(n)$ (`radicalInverse 2 n`). -/
noncomputable def vdcSeq (n : ℕ) : ℝ :=
  NumberTheory.Discrepancy.radicalInverse 2 n

/-- Definitional equality for `Papers.arxiv_2112_11813.vdcSeq`. -/
theorem vdcSeq_def : vdcSeq = fun n ↦ NumberTheory.Discrepancy.radicalInverse 2 n := rfl

/-- Evaluation of `Papers.arxiv_2112_11813.vdcSeq` at $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem vdcSeq_apply (n : ℕ) :
    vdcSeq n = NumberTheory.Discrepancy.radicalInverse 2 n := rfl

/-- Every term of `vdcSeq` lies in $[0, 1)$. -/
theorem vdcSeq_mem_Ico (n : ℕ) : vdcSeq n ∈ Set.Ico (0 : ℝ) 1 :=
  NumberTheory.Discrepancy.radicalInverse_mem_Ico 2 n

/-- Every term of `vdcSeq` lies in $[0, 1]$. -/
theorem vdcSeq_mem_Icc (n : ℕ) : vdcSeq n ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ico_subset_Icc_self (vdcSeq_mem_Ico n)

private lemma vdcSeq_mem_dyadic_grid_lt :
    ∀ k n : ℕ, 1 ≤ n → n < 2 ^ k →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ < 2 ^ k ∧ vdcSeq n = (ℓ : ℝ) / (2 : ℝ) ^ k
  | 0, _, hn1, hnk => by simp at hnk; omega
  | k + 1, n, hn1, hnk => by
    rw [vdcSeq_apply, NumberTheory.Discrepancy.radicalInverse_rec (by omega : 1 < 2) n]
    by_cases hdiv : n / 2 = 0
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      refine ⟨2 ^ k, Nat.one_le_two_pow, by rw [pow_succ]; omega, ?_⟩
      norm_num [NumberTheory.Discrepancy.radicalInverse_zero]; rw [pow_succ]; field_simp
    · have hdiv_lt : n / 2 < 2 ^ k := by rw [pow_succ'] at hnk; omega
      obtain ⟨ℓ', hℓ'1, _, hℓ'eq⟩ := vdcSeq_mem_dyadic_grid_lt k (n / 2) (by omega) hdiv_lt
      refine ⟨(n % 2) * 2 ^ k + ℓ', by omega, ?_, ?_⟩
      · have hmod : n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt n (by omega))
        rw [pow_succ]; nlinarith
      · rw [← vdcSeq_apply, hℓ'eq]; push_cast; rw [pow_succ]; field_simp

/-- Every value `vdcSeq n` for $1 \le n \le N < 2^k$ is a nonzero dyadic rational $\ell / 2^k$
with $1 \le \ell < 2^k$. -/
theorem vdcSeq_mem_dyadic_grid {n N k : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (hNk : N < 2 ^ k) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ < 2 ^ k ∧ vdcSeq n = (ℓ : ℝ) / (2 : ℝ) ^ k :=
  vdcSeq_mem_dyadic_grid_lt k n hn1 (lt_of_le_of_lt hnN hNk)

private lemma vdcSeq_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 0 < vdcSeq n := by
  obtain ⟨ℓ, hℓ1, _, hℓeq⟩ := vdcSeq_mem_dyadic_grid (Nat.pos_of_ne_zero hn) le_rfl
    (Nat.lt_pow_succ_log_self one_lt_two n)
  rw [hℓeq]; have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  positivity

/-- The binary van der Corput sequence is injective on $\mathbb{N}$. -/
theorem vdcSeq_injective : Function.Injective vdcSeq := by
  intro m n hmn
  have h0 : vdcSeq 0 = 0 := by simp
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · by_contra hn0; linarith [vdcSeq_pos_of_ne_zero (Ne.symm hn0)]
    · have hn0 : n ≠ 0 := by rintro rfl; linarith [vdcSeq_pos_of_ne_zero hm0]
      rw [vdcSeq_apply, NumberTheory.Discrepancy.radicalInverse_rec (by omega : 1 < 2) m,
        vdcSeq_apply, NumberTheory.Discrepancy.radicalInverse_rec (by omega : 1 < 2) n] at hmn
      have heq : ((m % 2 : ℕ) : ℝ) + vdcSeq (m / 2) = ((n % 2 : ℕ) : ℝ) + vdcSeq (n / 2) := by
        rw [vdcSeq_apply, vdcSeq_apply]; linarith [congrArg (· * 2) hmn]
      obtain ⟨hm_lo, hm_hi⟩ := vdcSeq_mem_Ico (m / 2)
      obtain ⟨hn_lo, hn_hi⟩ := vdcSeq_mem_Ico (n / 2)
      have hmod : m % 2 = n % 2 := by
        rcases lt_trichotomy (m % 2) (n % 2) with h | h | h
        · have : ((m % 2 : ℕ) : ℝ) + 1 ≤ ((n % 2 : ℕ) : ℝ) := by exact_mod_cast h
          linarith
        · exact h
        · have : ((n % 2 : ℕ) : ℝ) + 1 ≤ ((m % 2 : ℕ) : ℝ) := by exact_mod_cast h
          linarith
      have hdiv : m / 2 = n / 2 := ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega))
        (by rw [hmod] at heq; linarith)
      have h1 := Nat.div_add_mod m 2
      have h2 := Nat.div_add_mod n 2
      rw [hdiv, hmod] at h1; omega

private lemma two_pow_log_succ_le_two_mul {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ (Nat.log 2 N + 1) ≤ 2 * (N : ℝ) := by
  exact_mod_cast (show 2 ^ (Nat.log 2 N + 1) ≤ 2 * N by
    rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))

/-- For $1 \le n \le N$, `vdcSeq n` lies in $[1/(2N), 1 - 1/(2N)]$. -/
theorem vdcSeq_mem_Icc_inv_two_mul {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    1 / (2 * (N : ℝ)) ≤ vdcSeq n ∧ vdcSeq n ≤ 1 - 1 / (2 * (N : ℝ)) := by
  have hN1 : 1 ≤ N := hn1.trans hnN
  set k := Nat.log 2 N + 1
  obtain ⟨ℓ, hℓ1, hℓk, hℓeq⟩ :=
    vdcSeq_mem_dyadic_grid hn1 hnN (Nat.lt_pow_succ_log_self one_lt_two N)
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinv_le : 1 / (2 * (N : ℝ)) ≤ 1 / (2 : ℝ) ^ k :=
    one_div_le_one_div_of_le hk_pos (two_pow_log_succ_le_two_mul hN1)
  have hℓ1_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hℓk_r : (ℓ : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have hle := (Nat.cast_le (α := ℝ)).mpr (Nat.le_pred_of_lt hℓk)
    rw [Nat.pred_eq_sub_one, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at hle
    exact hle
  rw [hℓeq]
  refine ⟨hinv_le.trans (div_le_div_of_nonneg_right hℓ1_r hk_pos.le), ?_⟩
  calc
    (ℓ : ℝ) / (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right hℓk_r hk_pos.le
    _ = 1 - 1 / (2 : ℝ) ^ k := by field_simp [hk_pos.ne']
    _ ≤ 1 - 1 / (2 * (N : ℝ)) := by linarith

/-- Any two distinct terms `vdcSeq m` and `vdcSeq n` with $1 \le m, n \le N$ are separated modulo
$1$ by at least $1 / (2N)$. -/
theorem distInt_vdcSeq_ge {m n N : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hmn : m ≠ n) : 1 / (2 * (N : ℝ)) ≤ Real.distInt (vdcSeq m - vdcSeq n) := by
  have hN1 : 1 ≤ N := hm1.trans hmN
  set k := Nat.log 2 N + 1
  have hk_lt : N < 2 ^ k := Nat.lt_pow_succ_log_self one_lt_two N
  obtain ⟨ℓ₁, hℓ₁1, _, hℓ₁eq⟩ := vdcSeq_mem_dyadic_grid hm1 hmN hk_lt
  obtain ⟨ℓ₂, hℓ₂1, _, hℓ₂eq⟩ := vdcSeq_mem_dyadic_grid hn1 hnN hk_lt
  have hℓ_ne : ℓ₁ ≠ ℓ₂ := fun h ↦ hmn (vdcSeq_injective (by rw [hℓ₁eq, hℓ₂eq, h]))
  obtain ⟨r, hr⟩ := Real.exists_int_distInt_eq (vdcSeq m - vdcSeq n)
  let d : ℤ := (ℓ₁ : ℤ) - (ℓ₂ : ℤ) - r * ((2 ^ k : ℕ) : ℤ)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hmul : (ℓ₁ : ℤ) - (ℓ₂ : ℤ) = r * ((2 ^ k : ℕ) : ℤ) := by omega
    have hr0 : r = 0 := by
      rcases lt_trichotomy r 0 with hrneg | rfl | hrpos
      · have : r * ((2 ^ k : ℕ) : ℤ) ≤ -((2 ^ k : ℕ) : ℤ) := by nlinarith
        omega
      · rfl
      · have : ((2 ^ k : ℕ) : ℤ) ≤ r * ((2 ^ k : ℕ) : ℤ) := by nlinarith
        omega
    rw [hr0, zero_mul] at hmul; omega
  have hd_abs : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd_ne
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdist_eq : Real.distInt (vdcSeq m - vdcSeq n) = |(d : ℝ)| / (2 : ℝ) ^ k := by
    rw [hr, hℓ₁eq, hℓ₂eq]
    have hdiff : (ℓ₁ : ℝ) / (2 : ℝ) ^ k - (ℓ₂ : ℝ) / (2 : ℝ) ^ k - (r : ℝ) =
        (d : ℝ) / (2 : ℝ) ^ k := by
      simp only [d]; push_cast; field_simp [hk_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hk_pos]
  rw [hdist_eq]
  exact (one_div_le_one_div_of_le hk_pos (two_pow_log_succ_le_two_mul hN1)).trans
    (div_le_div_of_nonneg_right hd_abs hk_pos.le)

/-- For any $y \in \mathbb{R}$, $s > 0$, $M \ge 1$, and $N \ge 1$, at most $4s/M + 2$ elements among
`vdcSeq 1, ..., vdcSeq N` lie within nearest-integer distance $s/(MN)$ of $y$. -/
theorem vdc_count_near_point_le (y : ℝ) {s : ℝ} (hs : 0 < s) {M N : ℕ} (hM : 1 ≤ M)
    (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter fun m ↦
        Real.distInt (y - vdcSeq m) ≤ s / ((M : ℝ) * (N : ℝ))).card : ℝ) ≤
      4 * s / (M : ℝ) + 2 := by
  classical
  set k := Nat.log 2 N + 1
  set Q : ℕ := 2 ^ k
  have hk_lt : N < Q := Nat.lt_pow_succ_log_self one_lt_two N
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQ_le : (Q : ℝ) ≤ 2 * (N : ℝ) := by
    simpa [Q, k, Nat.cast_pow, Nat.cast_ofNat] using two_pow_log_succ_le_two_mul hN
  let ℓ : ℕ → ℕ := fun m ↦
    if h : 1 ≤ m ∧ m ≤ N then (vdcSeq_mem_dyadic_grid h.1 h.2 hk_lt).choose else 0
  have hℓ_spec : ∀ m, 1 ≤ m → m ≤ N →
      1 ≤ ℓ m ∧ ℓ m < Q ∧ vdcSeq m = (ℓ m : ℝ) / (Q : ℝ) := fun m hm1 hmN ↦ by
    simpa [ℓ, hm1, hmN, Q] using (vdcSeq_mem_dyadic_grid hm1 hmN hk_lt).choose_spec
  let φ : ℕ → ℤ := fun m ↦ (ℓ m : ℤ) + round (y - vdcSeq m) * (Q : ℤ)
  let r : ℝ := 2 * s / (M : ℝ)
  let L : ℤ := ⌈(Q : ℝ) * y - r⌉
  let U : ℤ := ⌊(Q : ℝ) * y + r⌋
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcard_le : ((Finset.Icc 1 N).filter fun m ↦
      Real.distInt (y - vdcSeq m) ≤ s / ((M : ℝ) * (N : ℝ))).card ≤ (Finset.Icc L U).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro m hm
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hm
      obtain ⟨_, _, hm_eq⟩ := hℓ_spec m hm.1.1 hm.1.2
      have hscaled : |(Q : ℝ) * y - (φ m : ℝ)| ≤ r := by
        have heq : (Q : ℝ) * y - (φ m : ℝ) =
            (Q : ℝ) * (y - vdcSeq m - (round (y - vdcSeq m) : ℝ)) := by
          simp only [φ]; rw [hm_eq]; push_cast; field_simp [hQ_pos.ne']; ring
        rw [heq, abs_mul, abs_of_pos hQ_pos, ← Real.distInt_def]
        calc
          (Q : ℝ) * Real.distInt (y - vdcSeq m) ≤ (Q : ℝ) * (s / ((M : ℝ) * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hm.2 hQ_pos.le
          _ ≤ (2 * (N : ℝ)) * (s / ((M : ℝ) * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hQ_le (by positivity)
          _ = r := by dsimp only [r]; field_simp [hM_pos.ne', hN_pos.ne']
      obtain ⟨hlo, hhi⟩ := abs_le.mp hscaled
      rw [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    · intro m₁ hm₁ m₂ hm₂ hφ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hm₁ hm₂
      obtain ⟨h1_lo, h1_lt, hm₁_eq⟩ := hℓ_spec m₁ hm₁.1.1 hm₁.1.2
      obtain ⟨h2_lo, h2_lt, hm₂_eq⟩ := hℓ_spec m₂ hm₂.1.1 hm₂.1.2
      let t : ℤ := round (y - vdcSeq m₂) - round (y - vdcSeq m₁)
      have hmul : (ℓ m₁ : ℤ) - (ℓ m₂ : ℤ) = t * (Q : ℤ) := by
        dsimp only [φ, t] at hφ ⊢; linarith
      have h1_lt_z : (ℓ m₁ : ℤ) < (Q : ℤ) := by exact_mod_cast h1_lt
      have h2_lt_z : (ℓ m₂ : ℤ) < (Q : ℤ) := by exact_mod_cast h2_lt
      have ht0 : t = 0 := by
        rcases lt_trichotomy t 0 with htneg | ht_eq | htpos
        · have : t * (Q : ℤ) ≤ -(Q : ℤ) := by nlinarith
          linarith
        · exact ht_eq
        · have : (Q : ℤ) ≤ t * (Q : ℤ) := by nlinarith
          linarith
      have hℓ_eq : ℓ m₁ = ℓ m₂ := by
        rw [ht0, zero_mul] at hmul; exact_mod_cast (by linarith : (ℓ m₁ : ℤ) = (ℓ m₂ : ℤ))
      exact vdcSeq_injective (by rw [hm₁_eq, hm₂_eq, hℓ_eq])
  have hIcc_le : ((Finset.Icc L U).card : ℝ) ≤ 4 * s / (M : ℝ) + 2 := by
    by_cases hLU : L ≤ U
    · have hcard_int : ((Finset.Icc L U).card : ℝ) = (U : ℝ) - (L : ℝ) + 1 := by
        rw [Int.card_Icc]; exact_mod_cast (by omega : ((U + 1 - L).toNat : ℤ) = U - L + 1)
      have hU_le : (U : ℝ) ≤ (Q : ℝ) * y + r := Int.floor_le _
      have hL_ge : (Q : ℝ) * y - r ≤ (L : ℝ) := Int.le_ceil _
      have hr_eq : 2 * r = 4 * s / (M : ℝ) := by dsimp only [r]; ring
      linarith
    · have hcard0 : (Finset.Icc L U).card = 0 := by simp [Finset.Icc_eq_empty (by omega)]
      rw [hcard0, Nat.cast_zero]; positivity
  exact ((Nat.cast_le (α := ℝ)).mpr hcard_le).trans hIcc_le

/-- For $s < 1/2$ and $N \ge 1$, no pair of distinct indices $1 \le m, n \le N$ has
$\|\mathrm{vdcSeq}(m) - \mathrm{vdcSeq}(n)\| \le s / N$. -/
theorem vdc_pairCorr_eq_zero_of_lt_half {s : ℝ} (hs : s < 1 / 2) {N : ℕ} (hN : 1 ≤ N) :
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (vdcSeq p.1 - vdcSeq p.2) ≤ s / (N : ℝ)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro p hp ⟨hne, hle⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  have hge := distInt_vdcSeq_ge hp.1.1 hp.1.2 hp.2.1 hp.2.2 hne
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have : 1 / 2 ≤ s := by
    have := mul_le_mul_of_nonneg_right (hge.trans hle) hN_pos.le
    rw [show 1 / (2 * (N : ℝ)) * (N : ℝ) = 1 / 2 by field_simp [hN_pos.ne'],
      div_mul_cancel₀ _ hN_pos.ne'] at this
    exact this
  linarith

/-! ### 2. Subsequence Interpolation and Rational-Density Limit Principles -/

/-- The ratio $(K + 1)^2 / K^2$ tends to $1$ as $K \to \infty$. -/
theorem tendsto_sq_div_succ_sq :
    Filter.Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) ^ 2 : ℝ) / ((K : ℕ) ^ 2 : ℝ))
      Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun K : ℕ ↦ (1 : ℝ) + 1 / (K : ℝ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun K : ℕ ↦ ((1 : ℝ) + 1 / (K : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
    simpa using h1.pow 2
  refine h2.congr' ((Filter.eventually_ge_atTop 1).mono fun K hK ↦ ?_)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  push_cast; field_simp [hK_pos.ne']

private lemma exists_subseq_interval_of_le {B : ℕ → ℕ} (hB_mono : Monotone B)
    (hB_top : Filter.Tendsto B Filter.atTop Filter.atTop) (K₀ : ℕ) {N : ℕ} (hN : B K₀ ≤ N) :
    ∃ K : ℕ, K₀ ≤ K ∧ B K ≤ N ∧ N < B (K + 1) := by
  classical
  have hex : ∃ k : ℕ, N < B k := by
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp hB_top) (N + 1)
    exact ⟨k, Nat.lt_of_succ_le (hk k le_rfl)⟩
  let K₁ : ℕ := Nat.find hex
  have hK₁_gt : N < B K₁ := Nat.find_spec hex
  have hK₀_lt : K₀ < K₁ := by
    by_contra hle; exact absurd (hB_mono (Nat.le_of_not_lt hle)) (by omega)
  refine ⟨K₁ - 1, by omega, ?_, ?_⟩
  · have hnot : ¬ N < B (K₁ - 1) := Nat.find_min hex (by omega)
    omega
  · simpa [Nat.sub_add_cancel (by omega : 1 ≤ K₁)] using hK₁_gt

/-- If $f(s, N)$ is monotone in $s > 0$, satisfies a two-sided sandwich bound between consecutive
terms of a subsequence $B_K \to \infty$ with $B_{K+1}/B_K \to 1$, and $f(r, B_K) \to c r$ for every
positive rational $r \in \mathbb{Q}_{>0}$, then $f(s, N) \to c s$ for every $s > 0$. -/
theorem tendsto_of_subseq_sandwich {B : ℕ → ℕ} {f : ℝ → ℕ → ℝ} {p q c : ℝ}
    (hB_mono : Monotone B) (hB_pos : ∀ K ≥ 1, 1 ≤ B K)
    (hB_top : Filter.Tendsto B Filter.atTop Filter.atTop)
    (hB_ratio : Filter.Tendsto (fun K ↦ (B (K + 1) : ℝ) / (B K : ℝ)) Filter.atTop (nhds 1))
    (hf_mono : ∀ K ≥ 1, ∀ ⦃s₁ s₂ : ℝ⦄, 0 < s₁ → s₁ ≤ s₂ → f s₁ (B K) ≤ f s₂ (B K))
    (hsand : ∀ K ≥ 1, ∀ N, B K ≤ N → N < B (K + 1) → ∀ s > 0,
      ((B K : ℝ) / (B (K + 1) : ℝ)) ^ p *
          f (s * ((B K : ℝ) / (B (K + 1) : ℝ)) ^ q) (B K) ≤ f s N ∧
        f s N ≤ ((B (K + 1) : ℝ) / (B K : ℝ)) ^ p *
          f (s * ((B (K + 1) : ℝ) / (B K : ℝ)) ^ q) (B (K + 1)))
    (hc : 0 ≤ c)
    (hrat : ∀ r : ℚ, 0 < r →
      Filter.Tendsto (fun K ↦ f (r : ℝ) (B K)) Filter.atTop (nhds (c * (r : ℝ)))) :
    ∀ s > 0, Filter.Tendsto (fun N ↦ f s N) Filter.atTop (nhds (c * s)) := by
  intro s hs
  rw [Metric.tendsto_atTop]; intro ε hε
  have hden_pos : (0 : ℝ) < 4 * (c + 1) := by linarith
  obtain ⟨r₁, hr₁_lo, hr₁_hi⟩ := exists_rat_btwn
    (show max (s / 2) (s - ε / (4 * (c + 1))) < s from
      max_lt (by linarith) (by linarith [div_pos hε hden_pos]))
  obtain ⟨r₂, hr₂_lo, hr₂_hi⟩ :=
    exists_rat_btwn (show s < s + ε / (4 * (c + 1)) from by linarith [div_pos hε hden_pos])
  have hr₁_pos_r : (0 : ℝ) < (r₁ : ℝ) :=
    lt_of_le_of_lt (le_trans (by positivity) (le_max_left (s / 2) (s - ε / (4 * (c + 1))))) hr₁_lo
  have hr₁_pos : (0 : ℚ) < r₁ := by exact_mod_cast hr₁_pos_r
  have hr₂_pos : (0 : ℚ) < r₂ := by exact_mod_cast hs.trans hr₂_lo
  have hmul_le : c * (ε / (4 * (c + 1))) ≤ ε / 4 := by
    have : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc
      c * (ε / (4 * (c + 1))) = (ε / 4) * (c / (c + 1)) := by
        field_simp [show c + 1 ≠ 0 by linarith]
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε / 4 := mul_one _
  have hcr₁ : c * s - ε / 4 < c * (r₁ : ℝ) := by
    have h1 : s - ε / (4 * (c + 1)) < (r₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr₁_lo
    nlinarith
  have hcr₂ : c * (r₂ : ℝ) < c * s + ε / 4 := by nlinarith
  let θ : ℕ → ℝ := fun K ↦ (B K : ℝ) / (B (K + 1) : ℝ)
  have hθ_lim : Filter.Tendsto θ Filter.atTop (nhds 1) := by
    have hinv := hB_ratio.inv₀ one_ne_zero; simp only [inv_one] at hinv
    exact hinv.congr fun K ↦ by simp [θ, inv_div]
  have hθp_lim : Filter.Tendsto (fun K ↦ (θ K) ^ p) Filter.atTop (nhds 1) := by
    simpa [Real.one_rpow] using hθ_lim.rpow_const (Or.inl one_ne_zero)
  have hθq_lim : Filter.Tendsto (fun K ↦ s * (θ K) ^ q) Filter.atTop (nhds s) := by
    simpa [Real.one_rpow, mul_one] using tendsto_const_nhds.mul
      (hθ_lim.rpow_const (Or.inl one_ne_zero))
  have hRp_lim : Filter.Tendsto (fun K ↦ ((B (K + 1) : ℝ) / (B K : ℝ)) ^ p)
      Filter.atTop (nhds 1) := by
    simpa [Real.one_rpow] using hB_ratio.rpow_const (Or.inl one_ne_zero)
  have hRq_lim : Filter.Tendsto (fun K ↦ s * ((B (K + 1) : ℝ) / (B K : ℝ)) ^ q)
      Filter.atTop (nhds s) := by
    simpa [Real.one_rpow, mul_one] using tendsto_const_nhds.mul
      (hB_ratio.rpow_const (Or.inl one_ne_zero))
  have hlo_lim : Filter.Tendsto (fun K ↦ (θ K) ^ p * f (r₁ : ℝ) (B K)) Filter.atTop
      (nhds (c * (r₁ : ℝ))) := by simpa using hθp_lim.mul (hrat r₁ hr₁_pos)
  have hhi_lim : Filter.Tendsto
      (fun K ↦ ((B (K + 1) : ℝ) / (B K : ℝ)) ^ p * f (r₂ : ℝ) (B (K + 1))) Filter.atTop
      (nhds (c * (r₂ : ℝ))) := by
    simpa using hRp_lim.mul ((hrat r₂ hr₂_pos).comp (Filter.tendsto_add_atTop_nat 1))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 1).and
    ((hθq_lim.eventually (Ici_mem_nhds hr₁_hi)).and ((hRq_lim.eventually (Iic_mem_nhds hr₂_lo)).and
    ((hlo_lim.eventually (Ioi_mem_nhds (by linarith : c * s - ε < c * (r₁ : ℝ)))).and
    (hhi_lim.eventually (Iio_mem_nhds (by linarith : c * (r₂ : ℝ) < c * s + ε)))))))
  refine ⟨B K₀, fun N hN ↦ ?_⟩
  obtain ⟨K, hKK₀, hBK_le, hN_lt⟩ := exists_subseq_interval_of_le hB_mono hB_top K₀ hN
  obtain ⟨hK1, hr₁_le, hr₂_ge, hlo_lt, hhi_lt⟩ := hK₀ K hKK₀
  have hBK_pos : (0 : ℝ) < (B K : ℝ) := by exact_mod_cast hB_pos K hK1
  have hBK1_pos : (0 : ℝ) < (B (K + 1) : ℝ) := by exact_mod_cast hB_pos (K + 1) (by omega)
  obtain ⟨hsand_lo, hsand_hi⟩ := hsand K hK1 N hBK_le hN_lt s hs
  have hf_lo : (θ K) ^ p * f (r₁ : ℝ) (B K) ≤ f s N :=
    (mul_le_mul_of_nonneg_left (hf_mono K hK1 hr₁_pos_r hr₁_le)
      (Real.rpow_nonneg (div_nonneg hBK_pos.le hBK1_pos.le) p)).trans hsand_lo
  have hf_hi : f s N ≤ ((B (K + 1) : ℝ) / (B K : ℝ)) ^ p * f (r₂ : ℝ) (B (K + 1)) :=
    hsand_hi.trans (mul_le_mul_of_nonneg_left
      (hf_mono (K + 1) (by omega) (mul_pos hs (Real.rpow_pos_of_pos (div_pos hBK1_pos hBK_pos) q))
        hr₂_ge) (Real.rpow_nonneg (div_nonneg hBK1_pos.le hBK_pos.le) p))
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Simplified subsequence-interpolation criterion for limits equal to $0$ when $f(s, N) \ge 0$:
only the upper sandwich bound and convergence to $0$ along positive rationals on $B_K$ are
needed. -/
theorem tendsto_zero_of_subseq_upper {B : ℕ → ℕ} {f : ℝ → ℕ → ℝ} {p q : ℝ}
    (hB_mono : Monotone B) (hB_pos : ∀ K ≥ 1, 1 ≤ B K)
    (hB_top : Filter.Tendsto B Filter.atTop Filter.atTop)
    (hB_ratio : Filter.Tendsto (fun K ↦ (B (K + 1) : ℝ) / (B K : ℝ)) Filter.atTop (nhds 1))
    (hf_nonneg : ∀ N ≥ 1, ∀ s > 0, 0 ≤ f s N)
    (hf_mono : ∀ K ≥ 1, ∀ ⦃s₁ s₂ : ℝ⦄, 0 < s₁ → s₁ ≤ s₂ → f s₁ (B K) ≤ f s₂ (B K))
    (hupper : ∀ K ≥ 1, ∀ N, B K ≤ N → N < B (K + 1) → ∀ s > 0,
      f s N ≤ ((B (K + 1) : ℝ) / (B K : ℝ)) ^ p *
        f (s * ((B (K + 1) : ℝ) / (B K : ℝ)) ^ q) (B (K + 1)))
    (hrat : ∀ r : ℚ, 0 < r → Filter.Tendsto (fun K ↦ f (r : ℝ) (B K)) Filter.atTop (nhds 0)) :
    ∀ s > 0, Filter.Tendsto (fun N ↦ f s N) Filter.atTop (nhds 0) := by
  intro s hs
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r₂, hr₂_lo, _⟩ := exists_rat_btwn (lt_add_one s)
  have hr₂_pos : (0 : ℚ) < r₂ := by exact_mod_cast hs.trans hr₂_lo
  have hRp_lim : Filter.Tendsto (fun K ↦ ((B (K + 1) : ℝ) / (B K : ℝ)) ^ p)
      Filter.atTop (nhds 1) := by
    simpa [Real.one_rpow] using hB_ratio.rpow_const (Or.inl one_ne_zero)
  have hRq_lim : Filter.Tendsto (fun K ↦ s * ((B (K + 1) : ℝ) / (B K : ℝ)) ^ q)
      Filter.atTop (nhds s) := by
    simpa [Real.one_rpow, mul_one] using tendsto_const_nhds.mul
      (hB_ratio.rpow_const (Or.inl one_ne_zero))
  have hhi_lim : Filter.Tendsto
      (fun K ↦ ((B (K + 1) : ℝ) / (B K : ℝ)) ^ p * f (r₂ : ℝ) (B (K + 1))) Filter.atTop
      (nhds 0) := by
    simpa using hRp_lim.mul ((hrat r₂ hr₂_pos).comp (Filter.tendsto_add_atTop_nat 1))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 1).and
    ((hRq_lim.eventually (Iic_mem_nhds hr₂_lo)).and (hhi_lim.eventually (Iio_mem_nhds hε))))
  refine ⟨B K₀, fun N hN ↦ ?_⟩
  obtain ⟨K, hKK₀, hBK_le, hN_lt⟩ := exists_subseq_interval_of_le hB_mono hB_top K₀ hN
  obtain ⟨hK1, hr₂_ge, hhi_lt⟩ := hK₀ K hKK₀
  have hBK_pos : (0 : ℝ) < (B K : ℝ) := by exact_mod_cast hB_pos K hK1
  have hBK1_pos : (0 : ℝ) < (B (K + 1) : ℝ) := by exact_mod_cast hB_pos (K + 1) (by omega)
  have hf_nn : 0 ≤ f s N := hf_nonneg N ((hB_pos K hK1).trans hBK_le) s hs
  have hf_hi : f s N ≤ ((B (K + 1) : ℝ) / (B K : ℝ)) ^ p * f (r₂ : ℝ) (B (K + 1)) :=
    (hupper K hK1 N hBK_le hN_lt s hs).trans (mul_le_mul_of_nonneg_left
      (hf_mono (K + 1) (by omega) (mul_pos hs (Real.rpow_pos_of_pos (div_pos hBK1_pos hBK_pos) q))
        hr₂_ge) (Real.rpow_nonneg (div_nonneg hBK1_pos.le hBK_pos.le) p))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hf_nn]; linarith

/-! ### 3. Almost-Sure Convergence for i.i.d. Uniform([0, 1]) Random Variables -/

/-- Lebesgue measure restricted to the closed unit interval $[0, 1]$. -/
noncomputable def uniformIccMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional equality for `Papers.arxiv_2112_11813.uniformIccMeasure`. -/
theorem uniformIccMeasure_def :
    uniformIccMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- `uniformIccMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniformIccMeasure : IsProbabilityMeasure uniformIccMeasure :=
  ⟨by rw [uniformIccMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]⟩

/-- Raw pair correlation counting function $R_2(s, N)$ at parameter $\beta = 1$ for a real
sequence $y : \mathbb{N} \to \mathbb{R}$, returning $0$ at $N = 0$. -/
noncomputable def rawPairCorrOne (y : ℕ → ℝ) (s : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0
  else ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦
    p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ)

/-- Definitional equality for `Papers.arxiv_2112_11813.rawPairCorrOne`. -/
theorem rawPairCorrOne_def (y : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    rawPairCorrOne y s N = if N = 0 then 0
      else ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ) := rfl

@[simp, grind =]
theorem rawPairCorrOne_zero (y : ℕ → ℝ) (s : ℝ) : rawPairCorrOne y s 0 = 0 := by
  simp [rawPairCorrOne_def]

/-- Evaluation of `rawPairCorrOne` for $N \ge 1$. -/
theorem rawPairCorrOne_of_pos (y : ℕ → ℝ) (s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    rawPairCorrOne y s N =
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ) := by
  simp [rawPairCorrOne_def, show N ≠ 0 by omega]

/-- Nonnegativity of `rawPairCorrOne`. -/
theorem rawPairCorrOne_nonneg (y : ℕ → ℝ) (s : ℝ) (N : ℕ) : 0 ≤ rawPairCorrOne y s N := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  · rw [rawPairCorrOne_of_pos y s (by omega)]; positivity

/-- Monotonicity of `rawPairCorrOne` in the scale parameter $s$. -/
theorem rawPairCorrOne_mono (y : ℕ → ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (N : ℕ) :
    rawPairCorrOne y s₁ N ≤ rawPairCorrOne y s₂ N := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  · rw [rawPairCorrOne_of_pos y s₁ (by omega), rawPairCorrOne_of_pos y s₂ (by omega)]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
      (Nat.cast_nonneg N)
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.trans (div_le_div_of_nonneg_right hs (Nat.cast_nonneg N))⟩

/-- Cross-correlation count between a sequence $y : \mathbb{N} \to \mathbb{R}$ and the binary
van der Corput sequence `vdcSeq` at dilation $M \ge 1$, returning $0$ at $N = 0$. -/
noncomputable def vdcCrossCorr (y : ℕ → ℝ) (M : ℕ) (s : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0
  else ((((Finset.Icc 1 ((M - 1) * N)) ×ˢ (Finset.Icc 1 N)).filter fun p ↦
    Real.distInt (y p.1 - vdcSeq p.2) ≤ s / ((M : ℝ) * (N : ℝ))).card : ℝ) / (N : ℝ)

/-- Definitional equality for `Papers.arxiv_2112_11813.vdcCrossCorr`. -/
theorem vdcCrossCorr_def (y : ℕ → ℝ) (M : ℕ) (s : ℝ) (N : ℕ) :
    vdcCrossCorr y M s N = if N = 0 then 0
      else ((((Finset.Icc 1 ((M - 1) * N)) ×ˢ (Finset.Icc 1 N)).filter fun p ↦
        Real.distInt (y p.1 - vdcSeq p.2) ≤ s / ((M : ℝ) * (N : ℝ))).card : ℝ) / (N : ℝ) := rfl

@[simp, grind =]
theorem vdcCrossCorr_zero (y : ℕ → ℝ) (M : ℕ) (s : ℝ) : vdcCrossCorr y M s 0 = 0 := by
  simp [vdcCrossCorr_def]

/-- Evaluation of `vdcCrossCorr` for $N \ge 1$. -/
theorem vdcCrossCorr_of_pos (y : ℕ → ℝ) (M : ℕ) (s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    vdcCrossCorr y M s N =
      ((((Finset.Icc 1 ((M - 1) * N)) ×ˢ (Finset.Icc 1 N)).filter fun p ↦
        Real.distInt (y p.1 - vdcSeq p.2) ≤ s / ((M : ℝ) * (N : ℝ))).card : ℝ) / (N : ℝ) := by
  simp [vdcCrossCorr_def, show N ≠ 0 by omega]

/-- Nonnegativity of `vdcCrossCorr`. -/
theorem vdcCrossCorr_nonneg (y : ℕ → ℝ) (M : ℕ) (s : ℝ) (N : ℕ) :
    0 ≤ vdcCrossCorr y M s N := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  · rw [vdcCrossCorr_of_pos y M s (by omega)]; positivity

/-- Monotonicity of `vdcCrossCorr` in the scale parameter $s$. -/
theorem vdcCrossCorr_mono (y : ℕ → ℝ) (M : ℕ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (N : ℕ) :
    vdcCrossCorr y M s₁ N ≤ vdcCrossCorr y M s₂ N := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  · rw [vdcCrossCorr_of_pos y M s₁ (by omega), vdcCrossCorr_of_pos y M s₂ (by omega)]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
      (Nat.cast_nonneg N)
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.trans (div_le_div_of_nonneg_right hs (by positivity))⟩

/-- Boundary wraparound error term $E(s, N)$ measuring pairs $(y_m, y_n)$ with $\|y_m - y_n\| \le
s/N$ and $|y_m - y_n| \ge 1 - s/N$, returning $0$ at $N = 0$. -/
noncomputable def boundaryError (y : ℕ → ℝ) (s : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0
  else ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦
    p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ) ∧
      1 - s / (N : ℝ) ≤ |y p.1 - y p.2|).card : ℝ) / (N : ℝ)

/-- Definitional equality for `Papers.arxiv_2112_11813.boundaryError`. -/
theorem boundaryError_def (y : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    boundaryError y s N = if N = 0 then 0
      else ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ) ∧
          1 - s / (N : ℝ) ≤ |y p.1 - y p.2|).card : ℝ) / (N : ℝ) := rfl

@[simp, grind =]
theorem boundaryError_zero (y : ℕ → ℝ) (s : ℝ) : boundaryError y s 0 = 0 := by
  simp [boundaryError_def]

/-- Evaluation of `boundaryError` for $N \ge 1$. -/
theorem boundaryError_of_pos (y : ℕ → ℝ) (s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    boundaryError y s N =
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ) ∧
          1 - s / (N : ℝ) ≤ |y p.1 - y p.2|).card : ℝ) / (N : ℝ) := by
  simp [boundaryError_def, show N ≠ 0 by omega]

/-- Nonnegativity of `boundaryError`. -/
theorem boundaryError_nonneg (y : ℕ → ℝ) (s : ℝ) (N : ℕ) : 0 ≤ boundaryError y s N := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  · rw [boundaryError_of_pos y s (by omega)]; positivity

/-- Monotonicity of `boundaryError` in the scale parameter $s$. -/
theorem boundaryError_mono (y : ℕ → ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (N : ℕ) :
    boundaryError y s₁ N ≤ boundaryError y s₂ N := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  · rw [boundaryError_of_pos y s₁ (by omega), boundaryError_of_pos y s₂ (by omega)]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
      (Nat.cast_nonneg N)
    rw [Finset.mem_filter] at hp ⊢
    have hdiv : s₁ / (N : ℝ) ≤ s₂ / (N : ℝ) :=
      div_le_div_of_nonneg_right hs (Nat.cast_nonneg N)
    exact ⟨hp.1, hp.2.1, hp.2.2.1.trans hdiv, (sub_le_sub_left hdiv 1).trans hp.2.2.2⟩

/-! #### Internal measure-theoretic, variance, and Borel-Cantelli helpers -/

private lemma uniformIccMeasure_Iic_le (δ : ℝ) :
    uniformIccMeasure (Set.Iic δ) ≤ ENNReal.ofReal δ := by
  rw [uniformIccMeasure_def, Measure.restrict_apply measurableSet_Iic]
  calc
    volume (Set.Iic δ ∩ Set.Icc 0 1) ≤ volume (Set.Icc 0 δ) :=
      measure_mono fun _ hx ↦ ⟨hx.2.1, hx.1⟩
    _ = ENNReal.ofReal δ := by rw [Real.volume_Icc, sub_zero]

private lemma uniformIccMeasure_Ici_one_sub_le (δ : ℝ) :
    uniformIccMeasure (Set.Ici (1 - δ)) ≤ ENNReal.ofReal δ := by
  rw [uniformIccMeasure_def, Measure.restrict_apply measurableSet_Ici]
  calc
    volume (Set.Ici (1 - δ) ∩ Set.Icc 0 1) ≤ volume (Set.Icc (1 - δ) 1) :=
      measure_mono fun _ hx ↦ ⟨hx.1, hx.2.2⟩
    _ = ENNReal.ofReal δ := by rw [Real.volume_Icc, sub_sub_cancel]

private lemma uniformIccMeasure_distInt_sub_le (z : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2) :
    uniformIccMeasure {x : ℝ | Real.distInt (x - z) ≤ δ} = ENNReal.ofReal (2 * δ) := by
  let S : Set ℝ := {x : ℝ | Real.distInt (x - z) ≤ δ}
  have hS_meas : MeasurableSet S :=
    (Real.continuous_distInt.comp (continuous_id.sub continuous_const)).measurable measurableSet_Iic
  rw [uniformIccMeasure_def, ← restrict_Ioo_eq_restrict_Icc, Measure.restrict_apply hS_meas]
  rcases eq_or_lt_of_le hδh with rfl | hδ_lt
  · have hS_univ : S = Set.univ := by ext x; simpa [S] using Real.distInt_le_half (x - z)
    rw [hS_univ, Set.univ_inter, Real.volume_Ioo, sub_zero, show 2 * (1 / 2 : ℝ) = 1 by norm_num]
  · let a : ℝ := Int.fract z
    have ha0 : 0 ≤ a := Int.fract_nonneg z
    have ha1 : a < 1 := Int.fract_lt_one z
    have hdist_eq : ∀ x, Real.distInt (x - z) = Real.distInt (x - a) := fun x ↦ by
      rw [show z = a + (⌊z⌋ : ℤ) from (Int.fract_add_floor z).symm,
        show x - (a + (⌊z⌋ : ℤ)) = (x - a) - (⌊z⌋ : ℤ) by ring, Real.distInt_sub_intCast]
    have hk_range : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℤ, |x - a - (k : ℝ)| ≤ δ →
        k = -1 ∨ k = 0 ∨ k = 1 := fun x hx k hd ↦ by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hd
      have hk_gt : (-2 : ℤ) < k := by exact_mod_cast (by linarith [hx.1] : (-2 : ℝ) < (k : ℝ))
      have hk_lt : k < (2 : ℤ) := by exact_mod_cast (by linarith [hx.2] : (k : ℝ) < (2 : ℝ))
      omega
    by_cases ha_lo : a < δ
    · have hinter : S ∩ Set.Ioo 0 1 = Set.Ioc 0 (a + δ) ∪ Set.Ico (a + 1 - δ) 1 := by
        ext x; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union,
          Set.mem_Ioc, Set.mem_Ico, hdist_eq x]
        refine ⟨fun ⟨hd, hx0, hx1⟩ ↦ ?_, ?_⟩
        · obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (x - a); rw [hk] at hd
          obtain ⟨hlo, hhi⟩ := abs_le.mp hd
          rcases hk_range x ⟨hx0, hx1⟩ k hd with rfl | rfl | rfl
          · exfalso; rw [Int.cast_neg, Int.cast_one] at hhi; linarith
          · exact Or.inl ⟨hx0, by simp only [Int.cast_zero, sub_zero] at hhi; linarith⟩
          · exact Or.inr ⟨by simp only [Int.cast_one] at hlo; linarith, hx1⟩
        · rintro (⟨hx0, hxa⟩ | ⟨hax, hx1⟩)
          · exact ⟨(Real.distInt_le_abs _).trans (abs_le.mpr ⟨by linarith, by linarith⟩),
              hx0, by linarith⟩
          · have h1 := Real.distInt_le_abs_sub_int (x - a) 1; rw [Int.cast_one] at h1
            exact ⟨h1.trans (abs_le.mpr ⟨by linarith, by linarith⟩), by linarith, hx1⟩
      have hdisj : Disjoint (Set.Ioc 0 (a + δ)) (Set.Ico (a + 1 - δ) 1) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
      rw [hinter, measure_union hdisj measurableSet_Ico, Real.volume_Ioc, Real.volume_Ico,
        sub_zero, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    · push Not at ha_lo
      by_cases ha_hi : a ≤ 1 - δ
      · have hinter : S ∩ Set.Ioo 0 1 = Set.Icc (a - δ) (a + δ) ∩ Set.Ioo 0 1 := by
          ext x; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Icc,
            hdist_eq x]
          refine ⟨fun ⟨hd, hx0, hx1⟩ ↦ ?_, fun ⟨hcc, hx0, hx1⟩ ↦ ?_⟩
          · obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (x - a); rw [hk] at hd
            obtain ⟨hlo, hhi⟩ := abs_le.mp hd
            rcases hk_range x ⟨hx0, hx1⟩ k hd with rfl | rfl | rfl
            · exfalso; rw [Int.cast_neg, Int.cast_one] at hhi; linarith
            · simp only [Int.cast_zero, sub_zero] at hlo hhi
              exact ⟨⟨by linarith, by linarith⟩, hx0, hx1⟩
            · exfalso; rw [Int.cast_one] at hlo; linarith
          · exact ⟨(Real.distInt_le_abs _).trans
              (abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩), hx0, hx1⟩
        rw [hinter]
        refine le_antisymm ((measure_mono Set.inter_subset_left).trans_eq
            (by rw [Real.volume_Icc]; congr 1; ring)) ?_
        calc
          ENNReal.ofReal (2 * δ) = volume (Set.Ioo (a - δ) (a + δ)) := by
            rw [Real.volume_Ioo]; congr 1; ring
          _ ≤ volume (Set.Icc (a - δ) (a + δ) ∩ Set.Ioo 0 1) :=
            measure_mono fun _ hx ↦ ⟨⟨hx.1.le, hx.2.le⟩, by linarith [hx.1], by linarith [hx.2]⟩
      · push Not at ha_hi
        have hinter : S ∩ Set.Ioo 0 1 = Set.Ioc 0 (a + δ - 1) ∪ Set.Ico (a - δ) 1 := by
          ext x; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union,
            Set.mem_Ioc, Set.mem_Ico, hdist_eq x]
          refine ⟨fun ⟨hd, hx0, hx1⟩ ↦ ?_, ?_⟩
          · obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (x - a); rw [hk] at hd
            obtain ⟨hlo, hhi⟩ := abs_le.mp hd
            rcases hk_range x ⟨hx0, hx1⟩ k hd with rfl | rfl | rfl
            · exact Or.inl ⟨hx0, by simp only [Int.cast_neg, Int.cast_one] at hhi; linarith⟩
            · exact Or.inr ⟨by simp only [Int.cast_zero, sub_zero] at hlo; linarith, hx1⟩
            · exfalso; rw [Int.cast_one] at hlo; linarith
          · rintro (⟨hx0, hxa⟩ | ⟨hax, hx1⟩)
            · have h1 := Real.distInt_le_abs_sub_int (x - a) (-1)
              rw [Int.cast_neg, Int.cast_one] at h1
              exact ⟨h1.trans (abs_le.mpr ⟨by linarith, by linarith⟩), hx0, by linarith⟩
            · exact ⟨(Real.distInt_le_abs _).trans (abs_le.mpr ⟨by linarith, by linarith⟩),
                by linarith, hx1⟩
        have hdisj : Disjoint (Set.Ioc 0 (a + δ - 1)) (Set.Ico (a - δ) 1) :=
          Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
        rw [hinter, measure_union hdisj measurableSet_Ico, Real.volume_Ioc, Real.volume_Ico,
          sub_zero, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

private lemma memLp_indicator_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) :
    MemLp (E.indicator (1 : Ω → ℝ)) 2 μ :=
  MemLp.of_bound (measurable_one.indicator hE).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; by_cases h : ω ∈ E <;> simp [h])

private lemma integral_indicator_comp_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y) (hlaw : Measure.map Y μ = uniformIccMeasure)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ ω, S.indicator (1 : ℝ → ℝ) (Y ω) ∂μ = uniformIccMeasure.real S := by
  rw [← integral_map hY.aemeasurable (measurable_one.indicator hS).aestronglyMeasurable, hlaw,
    integral_indicator_one hS]

private lemma tsum_ite_div_sq_ne_top (K₁ : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (∑' K : ℕ, if K ≥ K₁ then ENNReal.ofReal (C / (K : ℝ) ^ 2) else 1) ≠ ∞ := by
  have hsum_real : Summable (fun K : ℕ ↦ C / (K : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left C
  have hsum_ite : Summable (fun K : ℕ ↦ if K ≥ K₁ then C / (K : ℝ) ^ 2 else 1) := by
    rw [← summable_nat_add_iff K₁]
    exact (hsum_real.comp_injective (add_left_injective K₁)).congr fun K ↦ by
      simp [show K + K₁ ≥ K₁ by omega]
  have hcoe : ∀ K, (if K ≥ K₁ then ENNReal.ofReal (C / (K : ℝ) ^ 2) else 1) =
      ENNReal.ofReal (if K ≥ K₁ then C / (K : ℝ) ^ 2 else 1) := fun K ↦ by split_ifs <;> simp
  simp_rw [hcoe]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun K ↦ by split_ifs <;> positivity) hsum_ite]
  exact ENNReal.ofReal_ne_top

private lemma ae_tendsto_of_variance_le_inv_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} {K₀ : ℕ} {L C : ℝ}
    (hZ_memLp : ∀ K ≥ K₀, MemLp (Z K) 2 μ)
    (hZ_mean : Filter.Tendsto (fun K ↦ ∫ ω, Z K ω ∂μ) Filter.atTop (nhds L))
    (hZ_var : ∀ K ≥ K₀, ProbabilityTheory.variance (Z K) μ ≤ C / (K : ℝ) ^ 2) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun K ↦ Z K ω) Filter.atTop (nhds L) := by
  have heps : ∀ j : ℕ, ∀ᵐ ω ∂μ,
      ∀ᶠ K in Filter.atTop, |Z K ω - ∫ ω', Z K ω' ∂μ| < 1 / ((j : ℝ) + 1) := by
    intro j; let ε : ℝ := 1 / ((j : ℝ) + 1); have hε : 0 < ε := by positivity
    have hle : ∀ K, μ {ω | ε ≤ |Z K ω - ∫ ω', Z K ω' ∂μ|} ≤
        if K ≥ max K₀ 1 then ENNReal.ofReal ((max C 0 / ε ^ 2) / (K : ℝ) ^ 2) else 1 := fun K ↦ by
      by_cases hK : K ≥ max K₀ 1
      · simp only [hK, ↓reduceIte]
        refine (ProbabilityTheory.meas_ge_le_variance_div_sq
          (hZ_memLp K ((le_max_left K₀ 1).trans hK)) hε).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 := div_le_div_of_nonneg_right (hZ_var K ((le_max_left K₀ 1).trans hK)) (sq_nonneg ε)
        have h2 : C / (K : ℝ) ^ 2 / ε ^ 2 ≤ (max C 0 / ε ^ 2) / (K : ℝ) ^ 2 := by
          rw [div_div, div_div, mul_comm ((K : ℝ) ^ 2) (ε ^ 2)]
          exact div_le_div_of_nonneg_right (le_max_left C 0) (by positivity)
        exact h1.trans h2
      · simp only [hK, ↓reduceIte]; exact prob_le_one
    have hae := MeasureTheory.ae_eventually_notMem (μ := μ)
      (s := fun K ↦ {ω | ε ≤ |Z K ω - ∫ ω', Z K ω' ∂μ|})
      (ne_top_of_le_ne_top (tsum_ite_div_sq_ne_top (max K₀ 1) (by positivity))
        (tsum_le_tsum hle))
    exact hae.mono fun ω hω ↦ hω.mono fun K hK ↦ not_le.mp hK
  filter_upwards [ae_all_iff.mpr heps] with ω hω
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by positivity)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hω j)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hZ_mean (δ / 2) (by positivity)
  refine ⟨max K₁ K₂, fun K hK ↦ ?_⟩
  have h1 := hK₁ K ((le_max_left K₁ K₂).trans hK)
  have h2 := hK₂ K ((le_max_right K₁ K₂).trans hK); rw [Real.dist_eq] at h2 ⊢
  linarith [abs_sub_le (Z K ω) (∫ ω', Z K ω' ∂μ) L]

private lemma ae_tendsto_zero_of_integral_le_inv_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} {K₀ : ℕ} {C : ℝ}
    (hZ_nonneg : ∀ K ≥ K₀, ∀ ω, 0 ≤ Z K ω)
    (hZ_int : ∀ K ≥ K₀, Integrable (Z K) μ)
    (hZ_mean : ∀ K ≥ K₀, ∫ ω, Z K ω ∂μ ≤ C / (K : ℝ) ^ 2) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun K ↦ Z K ω) Filter.atTop (nhds 0) := by
  have heps : ∀ j : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ K in Filter.atTop, Z K ω < 1 / ((j : ℝ) + 1) := by
    intro j; let ε : ℝ := 1 / ((j : ℝ) + 1); have hε : 0 < ε := by positivity
    have hle : ∀ K, μ {ω | ε ≤ Z K ω} ≤
        if K ≥ max K₀ 1 then ENNReal.ofReal ((max C 0 / ε) / (K : ℝ) ^ 2) else 1 := fun K ↦ by
      by_cases hK : K ≥ max K₀ 1
      · simp only [hK, ↓reduceIte]; have hK0 : K₀ ≤ K := (le_max_left K₀ 1).trans hK
        have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall (hZ_nonneg K hK0)) (hZ_int K hK0) ε
        have hle_real : μ.real {ω | ε ≤ Z K ω} ≤ (max C 0 / ε) / (K : ℝ) ^ 2 := by
          calc
            μ.real {ω | ε ≤ Z K ω} ≤ (∫ ω, Z K ω ∂μ) / ε := (le_div_iff₀' hε).mpr hmarkov
            _ ≤ (C / (K : ℝ) ^ 2) / ε := div_le_div_of_nonneg_right (hZ_mean K hK0) hε.le
            _ ≤ (max C 0 / ε) / (K : ℝ) ^ 2 := by
              rw [div_div, div_div, mul_comm ((K : ℝ) ^ 2) ε]
              exact div_le_div_of_nonneg_right (le_max_left C 0) (by positivity)
        rw [← MeasureTheory.ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hle_real
      · simp only [hK, ↓reduceIte]; exact prob_le_one
    have hae := MeasureTheory.ae_eventually_notMem (μ := μ) (s := fun K ↦ {ω | ε ≤ Z K ω})
      (ne_top_of_le_ne_top (tsum_ite_div_sq_ne_top (max K₀ 1) (by positivity))
        (tsum_le_tsum hle))
    exact hae.mono fun ω hω ↦ hω.mono fun K hK ↦ not_le.mp hK
  filter_upwards [ae_all_iff.mpr heps] with ω hω
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hω j)
  refine ⟨max K₁ K₀, fun K hK ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hZ_nonneg K ((le_max_right K₁ K₀).trans hK) ω)]
  exact (hK₁ K ((le_max_left K₁ K₀).trans hK)).trans hj

private lemma ae_mem_Icc_and_injective_of_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hlaw : ∀ n, Measure.map (Y n) μ = uniformIccMeasure) :
    (∀ᵐ ω ∂μ, ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂μ, Function.Injective fun n ↦ Y n ω) := by
  have hmem : ∀ n : ℕ, ∀ᵐ ω ∂μ, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    rw [ae_iff, show {ω | Y n ω ∉ Set.Icc (0 : ℝ) 1} = Y n ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply (hmeas n) measurableSet_Icc.compl, hlaw n, uniformIccMeasure_def,
      Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  have hne : ∀ p : ℕ × ℕ, ∀ᵐ ω ∂μ, p.1 ≠ p.2 → Y p.1 ω ≠ Y p.2 ω := by
    rintro ⟨m, n⟩
    by_cases hmn : m = n
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hmn h
    · rw [ae_iff]
      have hset : {ω | ¬ (m ≠ n → Y m ω ≠ Y n ω)} =
          (fun ω ↦ (Y m ω, Y n ω)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2} := by ext ω; simp [hmn]
      have hdiag : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      have hprod : Measure.map (fun ω ↦ (Y m ω, Y n ω)) μ =
          uniformIccMeasure.prod uniformIccMeasure := by
        rw [(hindep.indepFun hmn).map_prod_eq_prod_map_map (hmeas m).aemeasurable
          (hmeas n).aemeasurable, hlaw m, hlaw n]
      rw [hset, ← Measure.map_apply ((hmeas m).prodMk (hmeas n)) hdiag, hprod,
        Measure.prod_apply hdiag]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag)).mpr
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have hslice : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
      dsimp only
      rw [hslice, uniformIccMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  refine ⟨ae_all_iff.mpr hmem, ?_⟩
  filter_upwards [ae_all_iff.mpr hne] with ω hω m n hmn
  by_contra hne_mn; exact hω (m, n) hne_mn hmn

private lemma pair_event_measure_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hlaw : ∀ n, Measure.map (Y n) μ = uniformIccMeasure)
    {i j : ℕ} (hij : i ≠ j) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2) :
    μ {ω | Real.distInt (Y i ω - Y j ω) ≤ δ} = ENNReal.ofReal (2 * δ) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | Real.distInt (q.1 - q.2) ≤ δ}
  have hS : MeasurableSet S :=
    (Real.continuous_distInt.comp (continuous_fst.sub continuous_snd)).measurable measurableSet_Iic
  have hprod : Measure.map (fun ω ↦ (Y i ω, Y j ω)) μ =
      uniformIccMeasure.prod uniformIccMeasure := by
    rw [(hindep.indepFun hij).map_prod_eq_prod_map_map (hmeas i).aemeasurable
      (hmeas j).aemeasurable, hlaw i, hlaw j]
  rw [show {ω | Real.distInt (Y i ω - Y j ω) ≤ δ} = (fun ω ↦ (Y i ω, Y j ω)) ⁻¹' S from rfl,
    ← Measure.map_apply ((hmeas i).prodMk (hmeas j)) hS, hprod, Measure.prod_apply hS]
  have hslice : ∀ x : ℝ, uniformIccMeasure (Prod.mk x ⁻¹' S) = ENNReal.ofReal (2 * δ) := fun x ↦ by
    have heq : Prod.mk x ⁻¹' S = {y : ℝ | Real.distInt (y - x) ≤ δ} := by
      ext y; simp [S, Real.distInt_sub_comm]
    rw [heq, uniformIccMeasure_distInt_sub_le x hδ0 hδh]
  simp_rw [hslice]; simp

private lemma pair_overlap_measure_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hlaw : ∀ n, Measure.map (Y n) μ = uniformIccMeasure)
    {i j l : ℕ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2) :
    μ ({ω | Real.distInt (Y i ω - Y j ω) ≤ δ} ∩ {ω | Real.distInt (Y i ω - Y l ω) ≤ δ}) =
      ENNReal.ofReal (2 * δ) * ENNReal.ofReal (2 * δ) := by
  let T : Set (ℝ × (ℝ × ℝ)) :=
    {q | Real.distInt (q.1 - q.2.1) ≤ δ ∧ Real.distInt (q.1 - q.2.2) ≤ δ}
  have hT : MeasurableSet T :=
    ((Real.continuous_distInt.comp
        (continuous_fst.sub (continuous_fst.comp continuous_snd))).measurable
      measurableSet_Iic).inter
      ((Real.continuous_distInt.comp
        (continuous_fst.sub (continuous_snd.comp continuous_snd))).measurable measurableSet_Iic)
  have hind_jl_i := (hindep.indepFun_prodMk hmeas j l i hij.symm hil.symm).symm
  have hmap_jl : Measure.map (fun ω ↦ (Y j ω, Y l ω)) μ =
      uniformIccMeasure.prod uniformIccMeasure := by
    rw [(hindep.indepFun hjl).map_prod_eq_prod_map_map (hmeas j).aemeasurable
      (hmeas l).aemeasurable, hlaw j, hlaw l]
  have hprod : Measure.map (fun ω ↦ (Y i ω, (Y j ω, Y l ω))) μ =
      uniformIccMeasure.prod (uniformIccMeasure.prod uniformIccMeasure) := by
    rw [hind_jl_i.map_prod_eq_prod_map_map (hmeas i).aemeasurable
      ((hmeas j).prodMk (hmeas l)).aemeasurable, hlaw i, hmap_jl]
  rw [show {ω | Real.distInt (Y i ω - Y j ω) ≤ δ} ∩
        {ω | Real.distInt (Y i ω - Y l ω) ≤ δ} =
      (fun ω ↦ (Y i ω, (Y j ω, Y l ω))) ⁻¹' T from rfl,
    ← Measure.map_apply ((hmeas i).prodMk ((hmeas j).prodMk (hmeas l))) hT, hprod,
    Measure.prod_apply hT]
  have hslice : ∀ x : ℝ, (uniformIccMeasure.prod uniformIccMeasure) (Prod.mk x ⁻¹' T) =
      ENNReal.ofReal (2 * δ) * ENNReal.ofReal (2 * δ) := fun x ↦ by
    let Ax : Set ℝ := {u : ℝ | Real.distInt (u - x) ≤ δ}
    have heq : Prod.mk x ⁻¹' T = Ax ×ˢ Ax := by ext p; simp [T, Ax, Real.distInt_sub_comm]
    rw [heq, Measure.prod_prod, uniformIccMeasure_distInt_sub_le x hδ0 hδh]
  simp_rw [hslice]; simp

private lemma pair_indicator_cov_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hlaw : ∀ n, Measure.map (Y n) μ = uniformIccMeasure)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2)
    {p q : ℕ × ℕ} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hqp1 : q ≠ p) (hqp2 : q ≠ (p.2, p.1)) :
    cov[(fun ω ↦ ({ω' | Real.distInt (Y p.1 ω' - Y p.2 ω') ≤ δ}).indicator (1 : Ω → ℝ) ω),
      (fun ω ↦ ({ω' | Real.distInt (Y q.1 ω' - Y q.2 ω') ≤ δ}).indicator (1 : Ω → ℝ) ω);
      μ] = 0 := by
  let E : ℕ → ℕ → Set Ω := fun a b ↦ {ω | Real.distInt (Y a ω - Y b ω) ≤ δ}
  let X : ℕ → ℕ → Ω → ℝ := fun a b ↦ (E a b).indicator (1 : Ω → ℝ)
  have hE_comm : ∀ a b, E a b = E b a := fun a b ↦ by ext ω; simp [E, Real.distInt_sub_comm]
  have hX_comm : ∀ a b, X a b = X b a := fun a b ↦ by simp [X, hE_comm a b]
  have hE_meas : ∀ a b, MeasurableSet (E a b) := fun a b ↦
    (Real.continuous_distInt.measurable.comp ((hmeas a).sub (hmeas b))) measurableSet_Iic
  have hX_memLp : ∀ a b, MemLp (X a b) 2 μ := fun a b ↦ memLp_indicator_one (hE_meas a b)
  have hcov_overlap : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → cov[X i j, X i l; μ] = 0 := by
    intro i j l hij hil hjl
    rw [ProbabilityTheory.covariance_eq_sub (hX_memLp i j) (hX_memLp i l)]
    have hmul : X i j * X i l = (E i j ∩ E i l).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h1 : ω ∈ E i j <;> by_cases h2 : ω ∈ E i l <;> simp [X, h1, h2]
    rw [hmul, integral_indicator_one ((hE_meas i j).inter (hE_meas i l)),
      show (∫ ω, X i j ω ∂μ) = μ.real (E i j) from integral_indicator_one (hE_meas i j),
      show (∫ ω, X i l ω ∂μ) = μ.real (E i l) from integral_indicator_one (hE_meas i l),
      measureReal_def, measureReal_def, measureReal_def,
      pair_overlap_measure_eq hmeas hindep hlaw hij hil hjl hδ0 hδh,
      pair_event_measure_eq hmeas hindep hlaw hij hδ0 hδh,
      pair_event_measure_eq hmeas hindep hlaw hil hδ0 hδh, ENNReal.toReal_mul, sub_self]
  change cov[X p.1 p.2, X q.1 q.2; μ] = 0
  by_cases hp1q1 : p.1 = q.1
  · have hp2q2 : p.2 ≠ q.2 := fun h ↦ hqp1 (Prod.ext hp1q1.symm h.symm)
    rw [← hp1q1]; exact hcov_overlap p.1 p.2 q.2 hp (by rwa [hp1q1]) hp2q2
  · by_cases hp1q2 : p.1 = q.2
    · have hp2q1 : p.2 ≠ q.1 := fun h ↦ hqp2 (Prod.ext h.symm hp1q2.symm)
      rw [hX_comm q.1 q.2, ← hp1q2]; exact hcov_overlap p.1 p.2 q.1 hp hp1q1 hp2q1
    · by_cases hp2q1 : p.2 = q.1
      · rw [hX_comm p.1 p.2, ← hp2q1]; exact hcov_overlap p.2 p.1 q.2 hp.symm (by rwa [hp2q1]) hp1q2
      · by_cases hp2q2 : p.2 = q.2
        · rw [hX_comm p.1 p.2, hX_comm q.1 q.2, ← hp2q2]
          exact hcov_overlap p.2 p.1 q.1 hp.symm hp2q1 hp1q1
        · let S : Set (ℝ × ℝ) := {u : ℝ × ℝ | Real.distInt (u.1 - u.2) ≤ δ}
          have hS : MeasurableSet S :=
            (Real.continuous_distInt.comp (continuous_fst.sub continuous_snd)).measurable
              measurableSet_Iic
          let φ : ℝ × ℝ → ℝ := S.indicator (1 : ℝ × ℝ → ℝ)
          have hφ : Measurable φ := measurable_one.indicator hS
          exact ((hindep.indepFun_prodMk_prodMk hmeas p.1 p.2 q.1 q.2
            hp1q1 hp1q2 hp2q1 hp2q2).comp hφ hφ).covariance_eq_zero
            (hX_memLp p.1 p.2) (hX_memLp q.1 q.2)

private lemma filter_card_div_le {α : Type*} {S₁ S₂ : Finset α} {P₁ P₂ : α → Prop}
    [DecidablePred P₁] [DecidablePred P₂] (hS : S₁ ⊆ S₂) (hP : ∀ x ∈ S₁, P₁ x → P₂ x)
    {A B C : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C) (hAB : A ≤ B) :
    ((S₁.filter P₁).card : ℝ) / (B : ℝ) ≤
      ((C : ℝ) / (A : ℝ)) * (((S₂.filter P₂).card : ℝ) / (C : ℝ)) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hcard : (S₁.filter P₁).card ≤ (S₂.filter P₂).card := Finset.card_le_card fun x hx ↦
    Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hx).1,
      hP x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩
  rw [show ((C : ℝ) / (A : ℝ)) * (((S₂.filter P₂).card : ℝ) / (C : ℝ)) =
      ((S₂.filter P₂).card : ℝ) / (A : ℝ) by field_simp [hC_pos.ne']]
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) hA_pos (by exact_mod_cast hAB)

private lemma filter_card_div_ge {α : Type*} {S₁ S₂ : Finset α} {P₁ P₂ : α → Prop}
    [DecidablePred P₁] [DecidablePred P₂] (hS : S₁ ⊆ S₂) (hP : ∀ x ∈ S₁, P₁ x → P₂ x)
    {B₁ B₂ N : ℕ} (hB₁ : 1 ≤ B₁) (hN : 1 ≤ N) (hNB₂ : N ≤ B₂) :
    ((B₁ : ℝ) / (B₂ : ℝ)) * (((S₁.filter P₁).card : ℝ) / (B₁ : ℝ)) ≤
      ((S₂.filter P₂).card : ℝ) / (N : ℝ) := by
  have hB₁_pos : (0 : ℝ) < (B₁ : ℝ) := by exact_mod_cast hB₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcard : (S₁.filter P₁).card ≤ (S₂.filter P₂).card := Finset.card_le_card fun x hx ↦
    Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hx).1,
      hP x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩
  rw [show ((B₁ : ℝ) / (B₂ : ℝ)) * (((S₁.filter P₁).card : ℝ) / (B₁ : ℝ)) =
      ((S₁.filter P₁).card : ℝ) / (B₂ : ℝ) by field_simp [hB₁_pos.ne']]
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) hN_pos (by exact_mod_cast hNB₂)

private lemma rawPairCorrOne_mean_and_var {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hlaw : ∀ n, Measure.map (Y n) μ = uniformIccMeasure)
    {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) (hsN : s / (N : ℝ) ≤ 1 / 2) :
    MemLp (fun ω ↦ rawPairCorrOne (fun n ↦ Y n ω) s N) 2 μ ∧
      ∫ ω, rawPairCorrOne (fun n ↦ Y n ω) s N ∂μ = 2 * s * (1 - 1 / (N : ℝ)) ∧
      ProbabilityTheory.variance (fun ω ↦ rawPairCorrOne (fun n ↦ Y n ω) s N) μ ≤
        4 * s / (N : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let δ : ℝ := s / (N : ℝ); have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  let S : Finset (ℕ × ℕ) := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦ p.1 ≠ p.2
  let E : ℕ → ℕ → Set Ω := fun a b ↦ {ω | Real.distInt (Y a ω - Y b ω) ≤ δ}
  let X : ℕ × ℕ → Ω → ℝ := fun p ↦ (E p.1 p.2).indicator (1 : Ω → ℝ)
  have hE_meas : ∀ a b, MeasurableSet (E a b) := fun a b ↦
    (Real.continuous_distInt.measurable.comp ((hmeas a).sub (hmeas b))) measurableSet_Iic
  have hX_memLp : ∀ p, MemLp (X p) 2 μ := fun p ↦ memLp_indicator_one (hE_meas p.1 p.2)
  have hraw_eq : ∀ ω, rawPairCorrOne (fun n ↦ Y n ω) s N = (1 / (N : ℝ)) * ∑ p ∈ S, X p ω :=
    fun ω ↦ by
    rw [rawPairCorrOne_of_pos _ s hN, one_div_mul_eq_div]; congr 1
    have hfilt : ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (Y p.1 ω - Y p.2 ω) ≤ δ) =
        S.filter (fun p ↦ Real.distInt (Y p.1 ω - Y p.2 ω) ≤ δ) := by ext p; simp [S, and_assoc]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [X, E, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]; split_ifs <;> simp
  have hmemLp : MemLp (fun ω ↦ rawPairCorrOne (fun n ↦ Y n ω) s N) 2 μ := by
    have hsum : MemLp (fun ω ↦ ∑ p ∈ S, X p ω) 2 μ := by
      convert memLp_finsetSum' S (fun p _ ↦ hX_memLp p); simp
    simpa only [← hraw_eq] using hsum.const_mul (1 / (N : ℝ))
  have hEX : ∀ p ∈ S, ∫ ω, X p ω ∂μ = 2 * δ := fun p hp ↦ by
    rw [show (∫ ω, X p ω ∂μ) = μ.real (E p.1 p.2) from integral_indicator_one (hE_meas p.1 p.2),
      measureReal_def, pair_event_measure_eq hmeas hindep hlaw (Finset.mem_filter.mp hp).2 hδ0 hsN,
      ENNReal.toReal_ofReal (by positivity)]
  have hS_card : (S.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have hdiag : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦ p.1 = p.2).card = N := by
      have hbij : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦ p.1 = p.2).card =
          (Finset.Icc 1 N).card :=
        Finset.card_bij (fun p _ ↦ p.1)
          (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans
            (h.trans (Finset.mem_filter.mp hp₂).2)))
          (fun i hi ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
      simpa [Nat.card_Icc] using hbij
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)) (p := fun p ↦ p.1 = p.2)
    change _ + S.card = _ at hpart
    rw [Finset.card_product, Nat.card_Icc, hdiag] at hpart
    simp only [Nat.add_sub_cancel] at hpart
    have hle : N ≤ N * N := Nat.le_mul_self N
    rw [show S.card = N * N - N by omega, Nat.cast_sub hle, Nat.cast_mul]; ring
  have hmean : ∫ ω, rawPairCorrOne (fun n ↦ Y n ω) s N ∂μ = 2 * s * (1 - 1 / (N : ℝ)) := by
    simp_rw [hraw_eq]
    rw [integral_const_mul, integral_finsetSum _ (fun p _ ↦ (hX_memLp p).integrable one_le_two),
      Finset.sum_congr rfl hEX, Finset.sum_const, nsmul_eq_mul, hS_card]
    dsimp only [δ]; field_simp [hN_pos.ne']
  have hvar : ProbabilityTheory.variance (fun ω ↦ rawPairCorrOne (fun n ↦ Y n ω) s N) μ ≤
      4 * s / (N : ℝ) := by
    simp_rw [hraw_eq]
    rw [ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_fun_sum' (fun p _ ↦ hX_memLp p)]
    have hrow : ∀ p ∈ S, ∑ q ∈ S, cov[X p, X q; μ] ≤ 4 * δ := by
      intro p hp; have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hps_mem : (p.2, p.1) ∈ S := by
        rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp_ne.symm⟩
      have hps_ne : (p.2, p.1) ≠ p := fun h ↦ hp_ne (congrArg Prod.fst h).symm
      have hsum_two : ∑ q ∈ S, cov[X p, X q; μ] =
          cov[X p, X p; μ] + cov[X p, X (p.2, p.1); μ] := by
        rw [← Finset.add_sum_erase S _ hp,
          ← Finset.add_sum_erase (S.erase p) _ (Finset.mem_erase.mpr ⟨hps_ne, hps_mem⟩),
          Finset.sum_eq_zero, add_zero]
        intro q hq; rw [Finset.mem_erase, Finset.mem_erase] at hq
        exact pair_indicator_cov_eq_zero hmeas hindep hlaw hδ0 hsN hp_ne
          (Finset.mem_filter.mp hq.2.2).2 hq.2.1 hq.1
      have hX_swap : X (p.2, p.1) = X p := by ext ω; simp [X, E, Real.distInt_sub_comm]
      have hcov_self : cov[X p, X p; μ] ≤ 2 * δ := by
        rw [ProbabilityTheory.covariance_self (hX_memLp p).aemeasurable]
        calc
          Var[X p; μ] ≤ μ[X p ^ 2] :=
            ProbabilityTheory.variance_le_expectation_sq (hX_memLp p).aestronglyMeasurable
          _ = ∫ ω, X p ω ∂μ := by
            congr 1; ext ω; simp only [Pi.pow_apply, X, Set.indicator_apply, Pi.one_apply]
            split_ifs <;> norm_num
          _ = 2 * δ := hEX p hp
      rw [hsum_two, hX_swap]; linarith
    have hS_le : (S.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hle : S.card ≤ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).card := Finset.card_filter_le _ _
      rw [Finset.card_product, Nat.card_Icc] at hle
      exact_mod_cast (by simpa [sq] using hle : S.card ≤ N ^ 2)
    have hsum_row : ∑ p ∈ S, ∑ q ∈ S, cov[X p, X q; μ] ≤ (S.card : ℝ) * (4 * δ) :=
      (Finset.sum_le_sum hrow).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    calc
      (1 / (N : ℝ)) ^ 2 * ∑ p ∈ S, ∑ q ∈ S, cov[X p, X q; μ]
          ≤ (1 / (N : ℝ)) ^ 2 * ((S.card : ℝ) * (4 * δ)) :=
        mul_le_mul_of_nonneg_left hsum_row (sq_nonneg _)
      _ ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) ^ 2 * (4 * δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_le (by positivity)) (sq_nonneg _)
      _ = 4 * s / (N : ℝ) := by dsimp only [δ]; field_simp [hN_pos.ne']
  exact ⟨hmemLp, hmean, hvar⟩

private lemma vdcCrossCorr_mean_and_var {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hlaw : ∀ n, Measure.map (Y n) μ = uniformIccMeasure)
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s)
    (hsMN : s / ((M : ℝ) * (N : ℝ)) ≤ 1 / 2) :
    MemLp (fun ω ↦ vdcCrossCorr (fun n ↦ Y n ω) M s N) 2 μ ∧
      ∫ ω, vdcCrossCorr (fun n ↦ Y n ω) M s N ∂μ = 2 * s * ((M : ℝ) - 1) / (M : ℝ) ∧
      ProbabilityTheory.variance (fun ω ↦ vdcCrossCorr (fun n ↦ Y n ω) M s N) μ ≤
        ((M : ℝ) * (2 * s / (M : ℝ) + 1) ^ 2) / (N : ℝ) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let δ : ℝ := s / ((M : ℝ) * (N : ℝ)); have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  let Am : ℕ → Set ℝ := fun m ↦ {u : ℝ | Real.distInt (u - vdcSeq m) ≤ δ}
  have hAm : ∀ m, MeasurableSet (Am m) := fun m ↦
    (Real.continuous_distInt.measurable.comp
      (measurable_id.sub measurable_const)) measurableSet_Iic
  let φ : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.Icc 1 N, (Am m).indicator (1 : ℝ → ℝ) x
  have hφ_meas : Measurable φ := Finset.measurable_sum _ fun m _ ↦ measurable_one.indicator (hAm m)
  let Z : ℕ → Ω → ℝ := fun n ω ↦ φ (Y n ω)
  have hZ_indep : ProbabilityTheory.iIndepFun Z μ := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hZ_bound : ∀ n ω, Z n ω ∈ Set.Icc (0 : ℝ) (4 * s / (M : ℝ) + 2) := fun n ω ↦ by
    have heq : Z n ω = (((Finset.Icc 1 N).filter fun m ↦
        Real.distInt (Y n ω - vdcSeq m) ≤ δ).card : ℝ) := by
      simp only [Z, φ, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Am, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]; split_ifs <;> simp
    rw [heq]; exact ⟨Nat.cast_nonneg _, vdc_count_near_point_le (Y n ω) hs hM hN⟩
  have hZ_memLp : ∀ n, MemLp (Z n) 2 μ := fun n ↦
    memLp_of_bounded (Filter.Eventually.of_forall (hZ_bound n))
      (hφ_meas.comp (hmeas n)).aestronglyMeasurable 2
  have hcross_eq : ∀ ω, vdcCrossCorr (fun n ↦ Y n ω) M s N =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 ((M - 1) * N), Z n ω := fun ω ↦ by
    rw [vdcCrossCorr_of_pos _ M s hN, one_div_mul_eq_div]; congr 1
    rw [Finset.card_filter, Finset.sum_product, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Z, φ, Nat.cast_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Am, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]; split_ifs <;> simp
  have hmemLp : MemLp (fun ω ↦ vdcCrossCorr (fun n ↦ Y n ω) M s N) 2 μ := by
    have hsum : MemLp (fun ω ↦ ∑ n ∈ Finset.Icc 1 ((M - 1) * N), Z n ω) 2 μ := by
      convert memLp_finsetSum' (Finset.Icc 1 ((M - 1) * N)) (fun n _ ↦ hZ_memLp n); simp
    simpa only [← hcross_eq] using hsum.const_mul (1 / (N : ℝ))
  have hterm_int : ∀ n m, Integrable (fun ω ↦ (Am m).indicator (1 : ℝ → ℝ) (Y n ω)) μ :=
    fun n m ↦ (MemLp.of_bound ((measurable_one.indicator (hAm m)).comp
      (hmeas n)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; by_cases h : Y n ω ∈ Am m <;> simp [h])).integrable one_le_two
  have hEZ : ∀ n, ∫ ω, Z n ω ∂μ = 2 * s / (M : ℝ) := fun n ↦ by
    simp only [Z, φ]; rw [integral_finsetSum _ (fun m _ ↦ hterm_int n m)]
    have hterm : ∀ m ∈ Finset.Icc 1 N,
        ∫ ω, (Am m).indicator (1 : ℝ → ℝ) (Y n ω) ∂μ = 2 * δ := fun m _ ↦ by
      rw [integral_indicator_comp_uniform (hmeas n) (hlaw n) (hAm m), measureReal_def,
        uniformIccMeasure_distInt_sub_le (vdcSeq m) hδ0 hsMN, ENNReal.toReal_ofReal (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    dsimp only [δ]; field_simp [hM_pos.ne', hN_pos.ne']
  have hMN_cast : (((M - 1) * N : ℕ) : ℝ) = ((M : ℝ) - 1) * (N : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hM, Nat.cast_one]
  have hmean : ∫ ω, vdcCrossCorr (fun n ↦ Y n ω) M s N ∂μ =
      2 * s * ((M : ℝ) - 1) / (M : ℝ) := by
    simp_rw [hcross_eq]
    rw [integral_const_mul, integral_finsetSum _ (fun n _ ↦ (hZ_memLp n).integrable one_le_two),
      Finset.sum_congr rfl (fun n _ ↦ hEZ n), Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, hMN_cast]
    field_simp [hM_pos.ne', hN_pos.ne']
  have hvar : ProbabilityTheory.variance (fun ω ↦ vdcCrossCorr (fun n ↦ Y n ω) M s N) μ ≤
      ((M : ℝ) * (2 * s / (M : ℝ) + 1) ^ 2) / (N : ℝ) := by
    simp_rw [hcross_eq]
    rw [ProbabilityTheory.variance_const_mul,
      show (fun ω ↦ ∑ n ∈ Finset.Icc 1 ((M - 1) * N), Z n ω) =
        ∑ n ∈ Finset.Icc 1 ((M - 1) * N), Z n by ext ω; simp,
      ProbabilityTheory.IndepFun.variance_sum (fun n _ ↦ hZ_memLp n)
        (fun i _ j _ hij ↦ hZ_indep.indepFun hij)]
    have hZ_var : ∀ n, ProbabilityTheory.variance (Z n) μ ≤ (2 * s / (M : ℝ) + 1) ^ 2 := fun n ↦
      (ProbabilityTheory.variance_le_sq_of_bounded (μ := μ)
        (Filter.Eventually.of_forall (hZ_bound n))
        (hφ_meas.comp (hmeas n)).aemeasurable).trans_eq (by ring)
    have hsum_var : ∑ n ∈ Finset.Icc 1 ((M - 1) * N), Var[Z n; μ] ≤
        (((M - 1) * N : ℕ) : ℝ) * (2 * s / (M : ℝ) + 1) ^ 2 := by
      refine (Finset.sum_le_sum fun n _ ↦ hZ_var n).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hMN_le : (((M - 1) * N : ℕ) : ℝ) ≤ (M : ℝ) * (N : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right N (Nat.sub_le M 1)
    calc
      (1 / (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 ((M - 1) * N), Var[Z n; μ]
          ≤ (1 / (N : ℝ)) ^ 2 * ((((M - 1) * N : ℕ) : ℝ) * (2 * s / (M : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_var (sq_nonneg _)
      _ ≤ (1 / (N : ℝ)) ^ 2 * (((M : ℝ) * (N : ℝ)) * (2 * s / (M : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMN_le (sq_nonneg _)) (sq_nonneg _)
      _ = ((M : ℝ) * (2 * s / (M : ℝ) + 1) ^ 2) / (N : ℝ) := by field_simp [hN_pos.ne']
  exact ⟨hmemLp, hmean, hvar⟩

private noncomputable def boundaryProd (y : ℕ → ℝ) (s : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0
  else ((((Finset.Icc 1 N).filter fun n ↦ y n ≤ s / (N : ℝ)).card : ℝ) *
    (((Finset.Icc 1 N).filter fun n ↦ 1 - s / (N : ℝ) ≤ y n).card : ℝ)) / (N : ℝ)

private lemma boundaryProd_nonneg (y : ℕ → ℝ) (s : ℝ) (N : ℕ) : 0 ≤ boundaryProd y s N := by
  by_cases hN : N = 0
  · simp [boundaryProd, hN]
  · simp only [boundaryProd, hN, ↓reduceIte]; positivity

private lemma boundaryError_le_two_mul_boundaryProd {y : ℕ → ℝ}
    (hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) (N : ℕ) :
    boundaryError y s N ≤ 2 * boundaryProd y s N := by
  by_cases hN : N = 0
  · subst hN; simp [boundaryProd]
  · rw [boundaryError_of_pos y s (by omega)]; simp only [boundaryProd, hN, ↓reduceIte]
    let A : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦ y n ≤ s / (N : ℝ)
    let B : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦ 1 - s / (N : ℝ) ≤ y n
    have hsub : ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ) ∧
          1 - s / (N : ℝ) ≤ |y p.1 - y p.2|) ⊆ (A ×ˢ B) ∪ (B ×ˢ A) := by
      intro p hp; rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨hy1_0, hy1_1⟩ := hy p.1; obtain ⟨hy2_0, hy2_1⟩ := hy p.2
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
      rcases le_total (y p.1) (y p.2) with hle | hle
      · left; rw [abs_of_nonpos (by linarith)] at hp
        exact ⟨Finset.mem_filter.mpr ⟨hp.1.1, by linarith⟩,
          Finset.mem_filter.mpr ⟨hp.1.2, by linarith⟩⟩
      · right; rw [abs_of_nonneg (by linarith)] at hp
        exact ⟨Finset.mem_filter.mpr ⟨hp.1.1, by linarith⟩,
          Finset.mem_filter.mpr ⟨hp.1.2, by linarith⟩⟩
    have hcard : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ) ∧
          1 - s / (N : ℝ) ≤ |y p.1 - y p.2|)).card ≤ 2 * (A.card * B.card) :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq
        (by rw [Finset.card_product, Finset.card_product]; ring))
    have hcard_r : ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦
        p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ) ∧
          1 - s / (N : ℝ) ≤ |y p.1 - y p.2|)).card : ℝ) ≤ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by
      exact_mod_cast hcard
    exact (div_le_div_of_nonneg_right hcard_r (Nat.cast_nonneg N)).trans_eq (by ring)

private lemma boundaryProd_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hlaw : ∀ n, Measure.map (Y n) μ = uniformIccMeasure)
    {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ω ↦ boundaryProd (fun n ↦ Y n ω) s N) μ ∧
      ∫ ω, boundaryProd (fun n ↦ Y n ω) s N ∂μ ≤ (s + s ^ 2) / (N : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let δ : ℝ := s / (N : ℝ); have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  let S₁ : Set ℝ := Set.Iic δ; let S₂ : Set ℝ := Set.Ici (1 - δ)
  let φ₁ : ℝ → ℝ := S₁.indicator (1 : ℝ → ℝ); let φ₂ : ℝ → ℝ := S₂.indicator (1 : ℝ → ℝ)
  have hφ₁ : Measurable φ₁ := measurable_one.indicator measurableSet_Iic
  have hφ₂ : Measurable φ₂ := measurable_one.indicator measurableSet_Ici
  let A : ℕ → Ω → ℝ := fun i ω ↦ φ₁ (Y i ω); let B : ℕ → Ω → ℝ := fun j ω ↦ φ₂ (Y j ω)
  have hA_memLp : ∀ i, MemLp (A i) 2 μ := fun i ↦ memLp_indicator_one (hmeas i measurableSet_Iic)
  have hB_memLp : ∀ j, MemLp (B j) 2 μ := fun j ↦ memLp_indicator_one (hmeas j measurableSet_Ici)
  have hAB_int : ∀ i j, Integrable (fun ω ↦ A i ω * B j ω) μ :=
    fun i j ↦ (hA_memLp i).integrable_mul (hB_memLp j)
  have hprod_eq : ∀ ω, boundaryProd (fun n ↦ Y n ω) s N =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, A i ω * B j ω := fun ω ↦ by
    simp only [boundaryProd, show N ≠ 0 by omega, ↓reduceIte, one_div_mul_eq_div]; congr 1
    simp only [Finset.card_filter, Nat.cast_sum]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [A, B, φ₁, φ₂, S₁, S₂, Set.indicator_apply, Set.mem_Iic, Set.mem_Ici, Pi.one_apply]
    split_ifs <;> norm_num
  have hint_sum :
      Integrable (fun ω ↦ ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, A i ω * B j ω) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hAB_int i j
  have hint : Integrable (fun ω ↦ boundaryProd (fun n ↦ Y n ω) s N) μ := by
    simpa only [← hprod_eq] using hint_sum.const_mul (1 / (N : ℝ))
  have hEA : ∀ i, ∫ ω, A i ω ∂μ ≤ δ := fun i ↦ by
    rw [show (∫ ω, A i ω ∂μ) = uniformIccMeasure.real S₁ from
        integral_indicator_comp_uniform (hmeas i) (hlaw i) measurableSet_Iic, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (uniformIccMeasure_Iic_le δ)).trans_eq
      (ENNReal.toReal_ofReal hδ0)
  have hEB : ∀ j, ∫ ω, B j ω ∂μ ≤ δ := fun j ↦ by
    rw [show (∫ ω, B j ω ∂μ) = uniformIccMeasure.real S₂ from
        integral_indicator_comp_uniform (hmeas j) (hlaw j) measurableSet_Ici, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (uniformIccMeasure_Ici_one_sub_le δ)).trans_eq (ENNReal.toReal_ofReal hδ0)
  have hE_diag : ∀ i, ∫ ω, A i ω * B i ω ∂μ ≤ δ := fun i ↦
    (integral_mono (hAB_int i i) ((hA_memLp i).integrable one_le_two) fun ω ↦ by
      simp only [A, B, φ₁, φ₂, Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num).trans
      (hEA i)
  have hE_off : ∀ i j, i ≠ j → ∫ ω, A i ω * B j ω ∂μ ≤ δ ^ 2 := fun i j hij ↦ by
    rw [show A i = φ₁ ∘ Y i from rfl, show B j = φ₂ ∘ Y j from rfl,
      ((hindep.indepFun hij).comp hφ₁ hφ₂).integral_fun_mul_eq_mul_integral
      (hφ₁.comp (hmeas i)).aestronglyMeasurable (hφ₂.comp (hmeas j)).aestronglyMeasurable, sq]
    have hB_nn : 0 ≤ ∫ ω, φ₂ (Y j ω) ∂μ := integral_nonneg fun ω ↦ by
      simp only [φ₂, Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num
    exact mul_le_mul (hEA i) (hEB j) hB_nn hδ0
  have hmean : ∫ ω, boundaryProd (fun n ↦ Y n ω) s N ∂μ ≤ (s + s ^ 2) / (N : ℝ) := by
    simp_rw [hprod_eq]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hAB_int i j)]
    have hrow : ∀ i ∈ Finset.Icc 1 N,
        ∑ j ∈ Finset.Icc 1 N, ∫ ω, A i ω * B j ω ∂μ ≤ δ + (N : ℝ) * δ ^ 2 := fun i hi ↦ by
      rw [← Finset.add_sum_erase (Finset.Icc 1 N) _ hi]
      have hrest : ∑ j ∈ (Finset.Icc 1 N).erase i, ∫ ω, A i ω * B j ω ∂μ ≤ (N : ℝ) * δ ^ 2 := by
        calc
          _ ≤ (((Finset.Icc 1 N).erase i).card : ℝ) * δ ^ 2 := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun j hj ↦
              hE_off i j (Finset.mem_erase.mp hj).1.symm
          _ ≤ (N : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_right (by
            have hle : ((Finset.Icc 1 N).erase i).card ≤ (Finset.Icc 1 N).card :=
              Finset.card_erase_le
            simpa [Nat.card_Icc] using (Nat.cast_le (α := ℝ)).mpr hle) (sq_nonneg δ)
      exact add_le_add (hE_diag i) hrest
    have hsum_le : ∑ i ∈ Finset.Icc 1 N, ∫ ω, ∑ j ∈ Finset.Icc 1 N, A i ω * B j ω ∂μ ≤
        (N : ℝ) * (δ + (N : ℝ) * δ ^ 2) := by
      calc
        _ = ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∫ ω, A i ω * B j ω ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hAB_int i j
        _ ≤ (N : ℝ) * (δ + (N : ℝ) * δ ^ 2) := by
          refine (Finset.sum_le_sum hrow).trans_eq ?_
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by dsimp only [δ]; field_simp [hN_pos.ne'])
  exact ⟨hint, hmean⟩

/-- Almost-sure Poissonian pair correlation, van der Corput cross-correlation, and vanishing
boundary error for i.i.d. $\mathrm{Uniform}([0, 1])$ random variables $(Y_n)_{n \in \mathbb{N}}$
and an integer $M \ge 1$. -/
theorem almost_sure_ppc_vdc_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hlaw : ∀ n, Measure.map (Y n) μ = volume.restrict (Set.Icc (0 : ℝ) 1))
    {M : ℕ} (hM : 1 ≤ M) :
    ∀ᵐ ω ∂μ,
      (∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1) ∧
      Function.Injective (fun n ↦ Y n ω) ∧
      (∀ s > 0, Filter.Tendsto (fun N ↦ rawPairCorrOne (fun n ↦ Y n ω) s N)
        Filter.atTop (nhds (2 * s))) ∧
      (∀ s > 0, Filter.Tendsto (fun N ↦ vdcCrossCorr (fun n ↦ Y n ω) M s N)
        Filter.atTop (nhds (2 * s * ((M : ℝ) - 1) / (M : ℝ)))) ∧
      (∀ s > 0, Filter.Tendsto (fun N ↦ boundaryError (fun n ↦ Y n ω) s N)
        Filter.atTop (nhds 0)) := by
  have hlaw' : ∀ n, Measure.map (Y n) μ = uniformIccMeasure := hlaw
  obtain ⟨hmem_ae, hinj_ae⟩ := ae_mem_Icc_and_injective_of_uniform hmeas hindep hlaw'
  let B : ℕ → ℕ := fun K ↦ K ^ 2
  have hB_mono : Monotone B := fun _ _ hab ↦ Nat.pow_le_pow_left hab 2
  have hB_pos : ∀ K ≥ 1, 1 ≤ B K := fun K hK ↦ one_le_pow₀ hK
  have hB_top : Filter.Tendsto B Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦
      le_trans (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) a)⟩
  have hB_ratio :
      Filter.Tendsto (fun K ↦ (B (K + 1) : ℝ) / (B K : ℝ)) Filter.atTop (nhds 1) := by
    simpa [B] using tendsto_sq_div_succ_sq
  have hthr_le : ∀ (r : ℝ), 0 < r → ∀ K ≥ ⌈2 * r⌉₊ + 1, r / (B K : ℝ) ≤ 1 / 2 := fun r hr K hK ↦ by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have hK_ge : 2 * r ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * r⌉₊ ≤ K))
    have hK_le_BK : (K : ℝ) ≤ (B K : ℝ) := by exact_mod_cast (show K ≤ K ^ 2 by nlinarith)
    exact (div_le_div_of_nonneg_left hr.le hK_pos hK_le_BK).trans
      ((div_le_iff₀ hK_pos).mpr (by linarith))
  have hppc_rat : ∀ r : {r : ℚ // 0 < r}, ∀ᵐ ω ∂μ,
      Filter.Tendsto (fun K ↦ rawPairCorrOne (fun n ↦ Y n ω) (r.1 : ℝ) (B K))
        Filter.atTop (nhds (2 * (r.1 : ℝ))) := by
    rintro ⟨r, hr⟩; have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hmv := fun K hK ↦ rawPairCorrOne_mean_and_var hmeas hindep hlaw' hr_pos
      (hB_pos K (by omega : 1 ≤ K)) (hthr_le (r : ℝ) hr_pos K hK)
    have hmean_lim : Filter.Tendsto (fun K ↦ ∫ ω, rawPairCorrOne (fun n ↦ Y n ω) (r : ℝ) (B K) ∂μ)
        Filter.atTop (nhds (2 * (r : ℝ))) := by
      have hinv : Filter.Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
        simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      have hlim : Filter.Tendsto (fun K : ℕ ↦ 2 * (r : ℝ) * (1 - 1 / ((K : ℝ) ^ 2)))
          Filter.atTop (nhds (2 * (r : ℝ))) := by
        simpa using (tendsto_const_nhds (x := 2 * (r : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
      exact hlim.congr' ((Filter.eventually_ge_atTop (⌈2 * (r : ℝ)⌉₊ + 1)).mono fun K hK ↦ by
        simpa [B, Nat.cast_pow] using (hmv K hK).2.1.symm)
    exact ae_tendsto_of_variance_le_inv_sq (fun K hK ↦ (hmv K hK).1) hmean_lim
      (fun K hK ↦ by simpa [B, Nat.cast_pow] using (hmv K hK).2.2)
  have hppc_ae : ∀ᵐ ω ∂μ, ∀ s > 0,
      Filter.Tendsto (fun N ↦ rawPairCorrOne (fun n ↦ Y n ω) s N) Filter.atTop (nhds (2 * s)) := by
    filter_upwards [ae_all_iff.mpr hppc_rat] with ω hω
    refine tendsto_of_subseq_sandwich (p := (1 : ℝ)) (q := (1 : ℝ))
      hB_mono hB_pos hB_top hB_ratio (fun K _ s₁ s₂ _ hs₁₂ ↦ rawPairCorrOne_mono _ hs₁₂ (B K))
      ?_ (by norm_num) (fun r hr ↦ hω ⟨r, hr⟩)
    intro K hK N hBN₁ hNB₂ s hs
    have hB₁_pos : (0 : ℝ) < (B K : ℝ) := by exact_mod_cast hB_pos K hK
    have hB₂_pos : (0 : ℝ) < (B (K + 1) : ℝ) := by exact_mod_cast hB_pos (K + 1) (by omega)
    rw [rawPairCorrOne_of_pos _ _ (hB_pos K hK),
      rawPairCorrOne_of_pos _ _ ((hB_pos K hK).trans hBN₁),
      rawPairCorrOne_of_pos _ _ (hB_pos (K + 1) (by omega))]
    simpa [Real.rpow_one] using And.intro
      (filter_card_div_ge (Finset.product_subset_product (Finset.Icc_subset_Icc_right hBN₁)
          (Finset.Icc_subset_Icc_right hBN₁)) (fun p _ hp ↦ ⟨hp.1, hp.2.trans (by
            rw [show s * ((B K : ℝ) / (B (K + 1) : ℝ)) / (B K : ℝ) = s / (B (K + 1) : ℝ) by
              field_simp [hB₁_pos.ne']]
            exact div_le_div_of_nonneg_left hs.le (by exact_mod_cast ((hB_pos K hK).trans hBN₁))
              (by exact_mod_cast hNB₂.le))⟩) (hB_pos K hK) ((hB_pos K hK).trans hBN₁) hNB₂.le)
      (filter_card_div_le (Finset.product_subset_product (Finset.Icc_subset_Icc_right hNB₂.le)
          (Finset.Icc_subset_Icc_right hNB₂.le)) (fun p _ hp ↦ ⟨hp.1, hp.2.trans (by
            rw [show s * ((B (K + 1) : ℝ) / (B K : ℝ)) / (B (K + 1) : ℝ) = s / (B K : ℝ) by
              field_simp [hB₂_pos.ne']]
            exact div_le_div_of_nonneg_left hs.le hB₁_pos (by exact_mod_cast hBN₁))⟩)
        (hB_pos K hK) (hB_pos (K + 1) (by omega)) hBN₁)
  have hcross_rat : ∀ r : {r : ℚ // 0 < r}, ∀ᵐ ω ∂μ,
      Filter.Tendsto (fun K ↦ vdcCrossCorr (fun n ↦ Y n ω) M (r.1 : ℝ) (B K))
        Filter.atTop (nhds ((2 * ((M : ℝ) - 1) / (M : ℝ)) * (r.1 : ℝ))) := by
    rintro ⟨r, hr⟩; have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hmv : ∀ K ≥ ⌈2 * (r : ℝ)⌉₊ + 1, _ := fun K hK ↦ by
      have hsMBK : (r : ℝ) / ((M : ℝ) * (B K : ℝ)) ≤ 1 / 2 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        exact (div_le_div_of_nonneg_left hr_pos.le (by exact_mod_cast hB_pos K (by omega))
          (le_mul_of_one_le_left (Nat.cast_nonneg _) hM1)).trans (hthr_le (r : ℝ) hr_pos K hK)
      exact vdcCrossCorr_mean_and_var hmeas hindep hlaw' hM (hB_pos K (by omega)) hr_pos hsMBK
    have hmean_lim : Filter.Tendsto (fun K ↦ ∫ ω, vdcCrossCorr (fun n ↦ Y n ω) M (r : ℝ) (B K) ∂μ)
        Filter.atTop (nhds ((2 * ((M : ℝ) - 1) / (M : ℝ)) * (r : ℝ))) :=
      tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop (⌈2 * (r : ℝ)⌉₊ + 1)).mono fun K hK ↦
        ((hmv K hK).2.1.trans (by ring)).symm)
    exact ae_tendsto_of_variance_le_inv_sq (fun K hK ↦ (hmv K hK).1) hmean_lim
      (fun K hK ↦ by simpa [B, Nat.cast_pow] using (hmv K hK).2.2)
  have hcross_ae : ∀ᵐ ω ∂μ, ∀ s > 0,
      Filter.Tendsto (fun N ↦ vdcCrossCorr (fun n ↦ Y n ω) M s N)
        Filter.atTop (nhds (2 * s * ((M : ℝ) - 1) / (M : ℝ))) := by
    filter_upwards [ae_all_iff.mpr hcross_rat] with ω hω s hs
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hc_nn : 0 ≤ 2 * ((M : ℝ) - 1) / (M : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      positivity
    rw [show 2 * s * ((M : ℝ) - 1) / (M : ℝ) = (2 * ((M : ℝ) - 1) / (M : ℝ)) * s by ring]
    refine tendsto_of_subseq_sandwich (p := (1 : ℝ)) (q := (1 : ℝ))
      hB_mono hB_pos hB_top hB_ratio (fun K _ s₁ s₂ _ hs₁₂ ↦ vdcCrossCorr_mono _ M hs₁₂ (B K))
      ?_ hc_nn (fun r hr ↦ hω ⟨r, hr⟩) s hs
    intro K hK N hBN₁ hNB₂ t ht
    have hB₁_pos : (0 : ℝ) < (B K : ℝ) := by exact_mod_cast hB_pos K hK
    have hB₂_pos : (0 : ℝ) < (B (K + 1) : ℝ) := by exact_mod_cast hB_pos (K + 1) (by omega)
    rw [vdcCrossCorr_of_pos _ M _ (hB_pos K hK),
      vdcCrossCorr_of_pos _ M _ ((hB_pos K hK).trans hBN₁),
      vdcCrossCorr_of_pos _ M _ (hB_pos (K + 1) (by omega))]
    simpa [Real.rpow_one] using And.intro
      (filter_card_div_ge (Finset.product_subset_product
          (Finset.Icc_subset_Icc_right (Nat.mul_le_mul_left (M - 1) hBN₁))
          (Finset.Icc_subset_Icc_right hBN₁)) (fun p _ hp ↦ hp.trans (by
            rw [show t * ((B K : ℝ) / (B (K + 1) : ℝ)) / ((M : ℝ) * (B K : ℝ)) =
              t / ((M : ℝ) * (B (K + 1) : ℝ)) by field_simp [hM_pos.ne', hB₁_pos.ne']]
            exact div_le_div_of_nonneg_left ht.le
              (mul_pos hM_pos (by exact_mod_cast ((hB_pos K hK).trans hBN₁)))
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hNB₂.le) hM_pos.le)))
        (hB_pos K hK) ((hB_pos K hK).trans hBN₁) hNB₂.le)
      (filter_card_div_le (Finset.product_subset_product
          (Finset.Icc_subset_Icc_right (Nat.mul_le_mul_left (M - 1) hNB₂.le))
          (Finset.Icc_subset_Icc_right hNB₂.le)) (fun p _ hp ↦ hp.trans (by
            rw [show t * ((B (K + 1) : ℝ) / (B K : ℝ)) / ((M : ℝ) * (B (K + 1) : ℝ)) =
              t / ((M : ℝ) * (B K : ℝ)) by field_simp [hM_pos.ne', hB₂_pos.ne']]
            exact div_le_div_of_nonneg_left ht.le (mul_pos hM_pos hB₁_pos)
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hBN₁) hM_pos.le)))
        (hB_pos K hK) (hB_pos (K + 1) (by omega)) hBN₁)
  have hprod_rat : ∀ r : {r : ℚ // 0 < r}, ∀ᵐ ω ∂μ,
      Filter.Tendsto (fun K ↦ boundaryProd (fun n ↦ Y n ω) (r.1 : ℝ) (B K))
        Filter.atTop (nhds 0) := by
    rintro ⟨r, hr⟩; have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    refine ae_tendsto_zero_of_integral_le_inv_sq (K₀ := 1)
      (fun _ _ _ ↦ boundaryProd_nonneg _ _ _)
      (fun K hK ↦ (boundaryProd_mean_le hmeas hindep hlaw' hr_pos (hB_pos K hK)).1)
      fun K hK ↦ by simpa [B, Nat.cast_pow] using
        (boundaryProd_mean_le hmeas hindep hlaw' hr_pos (hB_pos K hK)).2
  have herr_ae : ∀ᵐ ω ∂μ, ∀ s > 0,
      Filter.Tendsto (fun N ↦ boundaryError (fun n ↦ Y n ω) s N) Filter.atTop (nhds 0) := by
    filter_upwards [hmem_ae, ae_all_iff.mpr hprod_rat] with ω hmem hprod
    refine tendsto_zero_of_subseq_upper (p := (1 : ℝ)) (q := (1 : ℝ))
      hB_mono hB_pos hB_top hB_ratio (fun N _ s _ ↦ boundaryError_nonneg _ s N)
      (fun K _ s₁ s₂ _ hs₁₂ ↦ boundaryError_mono _ hs₁₂ (B K)) ?_ fun r hr ↦ ?_
    · intro K hK N hBN₁ hNB₂ s hs
      have hB₁_pos : (0 : ℝ) < (B K : ℝ) := by exact_mod_cast hB_pos K hK
      have hB₂_pos : (0 : ℝ) < (B (K + 1) : ℝ) := by exact_mod_cast hB_pos (K + 1) (by omega)
      have hthr : s / (N : ℝ) ≤ s * ((B (K + 1) : ℝ) / (B K : ℝ)) / (B (K + 1) : ℝ) := by
        rw [show s * ((B (K + 1) : ℝ) / (B K : ℝ)) / (B (K + 1) : ℝ) = s / (B K : ℝ) by
          field_simp [hB₂_pos.ne']]
        exact div_le_div_of_nonneg_left hs.le hB₁_pos (by exact_mod_cast hBN₁)
      rw [boundaryError_of_pos _ _ ((hB_pos K hK).trans hBN₁),
        boundaryError_of_pos _ _ (hB_pos (K + 1) (by omega))]
      simp only [Real.rpow_one]
      exact filter_card_div_le (Finset.product_subset_product
          (Finset.Icc_subset_Icc_right hNB₂.le) (Finset.Icc_subset_Icc_right hNB₂.le))
        (fun p _ hp ↦ ⟨hp.1, hp.2.1.trans hthr, (sub_le_sub_left hthr 1).trans hp.2.2⟩)
        (hB_pos K hK) (hB_pos (K + 1) (by omega)) hBN₁
    · refine squeeze_zero (fun K ↦ boundaryError_nonneg _ _ _)
        (fun K ↦ boundaryError_le_two_mul_boundaryProd hmem (r : ℝ) (B K)) ?_
      simpa using (hprod ⟨r, hr⟩).const_mul 2
  filter_upwards [hmem_ae, hinj_ae, hppc_ae, hcross_ae, herr_ae] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Deterministic extraction via the infinite product measure: for every integer $M \ge 1$, there
exists a sequence $y : \mathbb{N} \to [0, 1]$ of pairwise distinct points having Poissonian pair
correlations (`rawPairCorrOne`), the van der Corput cross-correlation limit (`vdcCrossCorr`), and
vanishing boundary error (`boundaryError`). -/
theorem exists_seq_ppc_vdc_error_distinct {M : ℕ} (hM : 1 ≤ M) :
    ∃ y : ℕ → ℝ,
      (∀ n, y n ∈ Set.Icc (0 : ℝ) 1) ∧
      Function.Injective y ∧
      (∀ s > 0, Filter.Tendsto (fun N ↦ rawPairCorrOne y s N) Filter.atTop (nhds (2 * s))) ∧
      (∀ s > 0, Filter.Tendsto (fun N ↦ vdcCrossCorr y M s N) Filter.atTop
        (nhds (2 * s * ((M : ℝ) - 1) / (M : ℝ)))) ∧
      (∀ s > 0, Filter.Tendsto (fun N ↦ boundaryError y s N) Filter.atTop (nhds 0)) := by
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformIccMeasure
  have hmeas : ∀ n : ℕ, Measurable (fun ω : ℕ → ℝ ↦ ω n) := fun n ↦ measurable_pi_apply n
  have hindep : ProbabilityTheory.iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) μ :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hlaw : ∀ n : ℕ, Measure.map (fun ω : ℕ → ℝ ↦ ω n) μ =
      volume.restrict (Set.Icc (0 : ℝ) 1) :=
    fun n ↦ Measure.infinitePi_map_eval _ n
  exact (almost_sure_ppc_vdc_error hmeas hindep hlaw hM).exists

end Papers.arxiv_2112_11813
