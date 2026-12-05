module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   super-recurrent operators", arXiv:2102.12170v1, https://arxiv.org/abs/2102.12170v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2102_12170.NonSeparableDriftVectors

/-!
# Quantitative Drift Bounds on $K_0$ for the Non-Separable Counterexample

This module constructs the block-structured drift vectors `vVec`, `y01Vec`, `y02Vec : K0Space`
and establishes their two-sided dynamical orbit-sum bounds under `rigidUnitaryOp` (`main.tex`
L671–710; see `NonSeparableCounterexample.lean`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2102_12170

section DriftVectors

private noncomputable def vSeq (m : ℕ) : ℂ :=
  ((scalePow m : ℝ) : ℂ)

private noncomputable def y01Seq (m : ℕ) : ℂ :=
  by classical exact if ∃ k ∈ Finset.range (m + 1), nsN k ≤ m ∧ m < nsB k
    then -((scalePow m : ℝ) : ℂ) else 0

private noncomputable def y02Seq (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    if nsN k ≤ m ∧ m < nsB k then -(denseRatComplexSeq k * ((scalePow m : ℝ) : ℂ)) else 0

private lemma norm_vSeq_sq (m : ℕ) : ‖vSeq m‖ ^ 2 = (scalePow m) ^ 2 := by
  dsimp [vSeq]
  rw [Complex.norm_real, Real.norm_of_nonneg (scalePow_nonneg m)]

private lemma norm_y01Seq_sq_le (m : ℕ) : ‖y01Seq m‖ ^ 2 ≤ (scalePow m) ^ 2 := by
  classical
  dsimp [y01Seq]
  split_ifs
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (scalePow_nonneg m)]
  · rw [norm_zero, zero_pow (by norm_num)]
    exact sq_nonneg _

private lemma summable_scalePow_sq_half :
    Summable fun m : ℕ ↦ (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) :=
  Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (sq_nonneg _) (by positivity))
    scalePow_sq_mul_half_pow_le ((summable_inv_sq.mul_left 2).congr fun m ↦ by ring)

private lemma tsum_scalePow_sq_half_le_four :
    (∑' m : ℕ, (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) ≤ 4 := by
  have hs2 : Summable fun m : ℕ ↦ 2 / ((m : ℝ) + 1) ^ 2 :=
    (summable_inv_sq.mul_left 2).congr fun m ↦ by ring
  calc ∑' m : ℕ, (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)
      ≤ ∑' m : ℕ, 2 / ((m : ℝ) + 1) ^ 2 :=
        summable_scalePow_sq_half.tsum_le_tsum scalePow_sq_mul_half_pow_le hs2
    _ = 2 * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 := by
        have heq : (fun m : ℕ ↦ 2 / ((m : ℝ) + 1) ^ 2) =
            fun m : ℕ ↦ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by
          ext m; ring
        rw [heq, tsum_mul_left]
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left tsum_inv_sq_le_two (by norm_num)
    _ = 4 := by norm_num

private lemma vFun_memLp : MemLp (dyadicStepFun vSeq) 2 k0Measure :=
  memLp_two_of_dyadic_bound (measurable_dyadicStepFun vSeq) (fun m ↦ sq_nonneg (scalePow m))
    (fun m _ hx ↦ by rw [dyadicStepFun_of_mem hx, norm_vSeq_sq]) summable_scalePow_sq_half

private lemma y01Fun_memLp : MemLp (dyadicStepFun y01Seq) 2 k0Measure :=
  memLp_two_of_dyadic_bound (measurable_dyadicStepFun y01Seq) (fun m ↦ sq_nonneg (scalePow m))
    (fun m _ hx ↦ by rw [dyadicStepFun_of_mem hx]; exact norm_y01Seq_sq_le m)
    summable_scalePow_sq_half

private lemma y02Seq_eq_of_mem_block {k m : ℕ} (hblk : nsN k ≤ m ∧ m < nsB k) :
    y02Seq m = -(denseRatComplexSeq k * ((scalePow m : ℝ) : ℂ)) := by
  dsimp [y02Seq]
  have hk_range : k ∈ Finset.range (m + 1) := by
    have := nsN_ge_succ k
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single k
    (fun j _ hne ↦ by
      simp [show ¬ (nsN j ≤ m ∧ m < nsB j) from fun hj ↦ hne (ns_block_disjoint hj hblk)])
    (fun hnot ↦ False.elim (hnot hk_range))]
  simp [hblk]

private lemma y02Seq_eq_zero_of_not_mem {m : ℕ}
    (hout : ∀ k : ℕ, ¬ (nsN k ≤ m ∧ m < nsB k)) :
    y02Seq m = 0 := by
  dsimp [y02Seq]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [hout k]

private noncomputable def y02SqBound (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    if nsN k ≤ m ∧ m < nsB k then ‖denseRatComplexSeq k‖ ^ 2 * (scalePow m) ^ 2 else 0

private lemma y02SqBound_nonneg (m : ℕ) : 0 ≤ y02SqBound m :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma norm_y02Seq_sq_le (m : ℕ) : ‖y02Seq m‖ ^ 2 ≤ y02SqBound m := by
  by_cases hex : ∃ k : ℕ, nsN k ≤ m ∧ m < nsB k
  · obtain ⟨k, hk⟩ := hex
    have hk_range : k ∈ Finset.range (m + 1) := by
      have := nsN_ge_succ k
      exact Finset.mem_range.mpr (by omega)
    rw [y02Seq_eq_of_mem_block hk, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (scalePow_nonneg m), mul_pow]
    dsimp [y02SqBound]
    rw [Finset.sum_eq_single k
      (fun j _ hne ↦ by
        simp [show ¬ (nsN j ≤ m ∧ m < nsB j) from fun hj ↦ hne (ns_block_disjoint hj hk)])
      (fun hnot ↦ False.elim (hnot hk_range))]
    simp [hk]
  · rw [y02Seq_eq_zero_of_not_mem (fun k hk ↦ hex ⟨k, hk⟩), norm_zero, zero_pow (by norm_num)]
    exact y02SqBound_nonneg m

private lemma summable_y02_block_terms (k : ℕ) :
    Summable fun m : ℕ ↦ if nsN k ≤ m ∧ m < nsB k
      then ‖denseRatComplexSeq k‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0 :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun m ↦ by split_ifs <;> [exact le_rfl; positivity])
    ((summable_scalePow_sq_half.mul_left (‖denseRatComplexSeq k‖ ^ 2)).congr fun m ↦ by ring)

private lemma y02_block_sum_le (k : ℕ) :
    (∑' m : ℕ, if nsN k ≤ m ∧ m < nsB k
      then ‖denseRatComplexSeq k‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
      (1 / 2 : ℝ) ^ (3 * k + 11) * (if k = 0 then 1 else (nsExp (k - 1) : ℝ)⁻¹ ^ 2) := by
  have hs_k := summable_y02_block_terms k
  have hle_dom : ∀ m : ℕ,
      (if nsN k ≤ m ∧ m < nsB k
        then ‖denseRatComplexSeq k‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
      2 * ‖denseRatComplexSeq k‖ ^ 2 *
        (if nsN k ≤ m ∧ m < nsB k then 1 / ((m : ℝ) + 1) ^ 2 else 0) := fun m ↦ by
    split_ifs
    · calc ‖denseRatComplexSeq k‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)
          = ‖denseRatComplexSeq k‖ ^ 2 * ((scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) := by ring
        _ ≤ ‖denseRatComplexSeq k‖ ^ 2 * (2 / ((m : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (scalePow_sq_mul_half_pow_le m) (sq_nonneg _)
        _ = 2 * ‖denseRatComplexSeq k‖ ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by ring
    · simp
  have hs_inv : Summable fun m : ℕ ↦
      2 * ‖denseRatComplexSeq k‖ ^ 2 *
        (if nsN k ≤ m ∧ m < nsB k then 1 / ((m : ℝ) + 1) ^ 2 else 0) :=
    (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_inv_sq).mul_left _
  have h1 : (∑' m : ℕ, if nsN k ≤ m ∧ m < nsB k
      then ‖denseRatComplexSeq k‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
      2 * ‖denseRatComplexSeq k‖ ^ 2 * (nsN k : ℝ)⁻¹ := by
    calc (∑' m : ℕ, if nsN k ≤ m ∧ m < nsB k
          then ‖denseRatComplexSeq k‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0)
        ≤ ∑' m : ℕ, 2 * ‖denseRatComplexSeq k‖ ^ 2 *
            (if nsN k ≤ m ∧ m < nsB k then 1 / ((m : ℝ) + 1) ^ 2 else 0) :=
          hs_k.tsum_le_tsum hle_dom hs_inv
      _ = 2 * ‖denseRatComplexSeq k‖ ^ 2 *
            ∑' m : ℕ, (if nsN k ≤ m ∧ m < nsB k then 1 / ((m : ℝ) + 1) ^ 2 else 0) :=
          tsum_mul_left
      _ ≤ 2 * ‖denseRatComplexSeq k‖ ^ 2 * (nsN k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (tsum_inv_sq_Ico_le (by have := nsN_ge_ten k; omega))
            (by positivity)
  have hceil :
      ‖denseRatComplexSeq k‖ ^ 2 ≤ ((Nat.ceil (‖denseRatComplexSeq k‖ ^ 2) + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (‖denseRatComplexSeq k‖ ^ 2)
    push_cast
    linarith
  rcases k with _ | k'
  · simp only [↓reduceIte, mul_one, mul_zero, zero_add]
    have hN0 :
        (2 : ℝ) ^ 12 * ((Nat.ceil (‖denseRatComplexSeq 0‖ ^ 2) + 1 : ℕ) : ℝ) ≤ (nsN 0 : ℝ) := by
      exact_mod_cast nsN_zero_bound
    have hinv : (nsN 0 : ℝ)⁻¹ ≤
        ((2 : ℝ) ^ 12 * ((Nat.ceil (‖denseRatComplexSeq 0‖ ^ 2) + 1 : ℕ) : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hN0
    calc (∑' m : ℕ, if nsN 0 ≤ m ∧ m < nsB 0
          then ‖denseRatComplexSeq 0‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0)
        ≤ 2 * ‖denseRatComplexSeq 0‖ ^ 2 * (nsN 0 : ℝ)⁻¹ := h1
      _ ≤ 2 * ((Nat.ceil (‖denseRatComplexSeq 0‖ ^ 2) + 1 : ℕ) : ℝ) *
            ((2 : ℝ) ^ 12 * ((Nat.ceil (‖denseRatComplexSeq 0‖ ^ 2) + 1 : ℕ) : ℝ))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hceil (by norm_num)) hinv
            (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ 11 := by
          have hc_pos : ((Nat.ceil (‖denseRatComplexSeq 0‖ ^ 2) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [one_div, inv_pow]
          field_simp [hc_pos]
  · have hneq : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
    simp only [hneq, ↓reduceIte, Nat.add_sub_cancel]
    have he_pos : (0 : ℝ) < (nsExp k' : ℝ) := by exact_mod_cast nsExp_pos k'
    have hNk : (2 : ℝ) ^ (3 * (k' + 1) + 12) *
        ((Nat.ceil (‖denseRatComplexSeq (k' + 1)‖ ^ 2) + 1 : ℕ) : ℝ) *
        (nsExp k' : ℝ) ^ 2 ≤ (nsN (k' + 1) : ℝ) := by
      exact_mod_cast nsN_succ_bound k'
    have hinv : (nsN (k' + 1) : ℝ)⁻¹ ≤
        ((2 : ℝ) ^ (3 * (k' + 1) + 12) *
          ((Nat.ceil (‖denseRatComplexSeq (k' + 1)‖ ^ 2) + 1 : ℕ) : ℝ) *
          (nsExp k' : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hNk
    have hc_pos : ((Nat.ceil (‖denseRatComplexSeq (k' + 1)‖ ^ 2) + 1 : ℕ) : ℝ) ≠ 0 := by
      positivity
    have h2pow : (2 : ℝ) ^ (3 * (k' + 1) + 12) = 2 * (2 : ℝ) ^ (3 * (k' + 1) + 11) := by
      rw [show 3 * (k' + 1) + 12 = (3 * (k' + 1) + 11) + 1 by omega, pow_succ']
    calc (∑' m : ℕ, if nsN (k' + 1) ≤ m ∧ m < nsB (k' + 1)
          then ‖denseRatComplexSeq (k' + 1)‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)
          else 0)
        ≤ 2 * ‖denseRatComplexSeq (k' + 1)‖ ^ 2 * (nsN (k' + 1) : ℝ)⁻¹ := h1
      _ ≤ 2 * ((Nat.ceil (‖denseRatComplexSeq (k' + 1)‖ ^ 2) + 1 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (3 * (k' + 1) + 12) *
              ((Nat.ceil (‖denseRatComplexSeq (k' + 1)‖ ^ 2) + 1 : ℕ) : ℝ) *
              (nsExp k' : ℝ) ^ 2)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hceil (by norm_num)) hinv
            (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (3 * (k' + 1) + 11) * (nsExp k' : ℝ)⁻¹ ^ 2 := by
          rw [h2pow, one_div, inv_pow]
          field_simp [hc_pos, he_pos.ne']

private lemma y02SqBound_sum_range_le (L : ℕ) :
    (∑ m ∈ Finset.range L, y02SqBound m * (1 / 2 : ℝ) ^ (m + 1)) ≤ 2 := by
  have heq : (∑ m ∈ Finset.range L, y02SqBound m * (1 / 2 : ℝ) ^ (m + 1)) =
      ∑ k ∈ Finset.range L, ∑ m ∈ Finset.range L,
        if nsN k ≤ m ∧ m < nsB k
        then ‖denseRatComplexSeq k‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0 := by
    calc (∑ m ∈ Finset.range L, y02SqBound m * (1 / 2 : ℝ) ^ (m + 1))
        = ∑ m ∈ Finset.range L, ∑ k ∈ Finset.range L,
            if nsN k ≤ m ∧ m < nsB k
            then ‖denseRatComplexSeq k‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)
            else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmL := Finset.mem_range.mp hm
          dsimp [y02SqBound]
          rw [Finset.sum_mul]
          simp_rw [ite_mul, zero_mul]
          rw [← Finset.sum_filter (s := Finset.range (m + 1)),
            ← Finset.sum_filter (s := Finset.range L)]
          refine Finset.sum_congr ?_ fun k _ ↦ rfl
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hk1, hkblk⟩; exact ⟨by omega, hkblk⟩
          · rintro ⟨_, hkblk⟩; have := nsN_ge_succ k; exact ⟨by omega, hkblk⟩
      _ = _ := Finset.sum_comm
  rw [heq]
  have hsum_k : (∑ k ∈ Finset.range L, ∑ m ∈ Finset.range L,
      if nsN k ≤ m ∧ m < nsB k
      then ‖denseRatComplexSeq k‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
      ∑ k ∈ Finset.range L, (1 / 2 : ℝ) ^ k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hts := (summable_y02_block_terms k).sum_le_tsum (Finset.range L)
      fun _ _ ↦ by split_ifs <;> positivity
    have hblk := y02_block_sum_le k
    have hle1 : (if k = 0 then (1 : ℝ) else (nsExp (k - 1) : ℝ)⁻¹ ^ 2) ≤ 1 := by
      split_ifs
      · exact le_rfl
      · have h1 : (1 : ℝ) ≤ (nsExp (k - 1) : ℝ) := by exact_mod_cast nsExp_pos (k - 1)
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1)
    have hpow : (1 / 2 : ℝ) ^ (3 * k + 11) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hts.trans (hblk.trans ((mul_le_of_le_one_right (by positivity) hle1).trans hpow))
  have hgeom : (∑ k ∈ Finset.range L, (1 / 2 : ℝ) ^ k) ≤ 2 := by
    have hts := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).sum_le_tsum (Finset.range L) fun _ _ ↦ by positivity
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hts
    linarith
  exact hsum_k.trans hgeom

private lemma summable_y02SqBound_half :
    Summable fun m : ℕ ↦ y02SqBound m * (1 / 2 : ℝ) ^ (m + 1) :=
  summable_of_sum_range_le (fun m ↦ mul_nonneg (y02SqBound_nonneg m) (by positivity))
    y02SqBound_sum_range_le

private lemma tsum_y02SqBound_half_le_two :
    (∑' m : ℕ, y02SqBound m * (1 / 2 : ℝ) ^ (m + 1)) ≤ 2 :=
  summable_y02SqBound_half.tsum_le_of_sum_range_le y02SqBound_sum_range_le

private lemma y02Fun_memLp : MemLp (dyadicStepFun y02Seq) 2 k0Measure :=
  memLp_two_of_dyadic_bound (measurable_dyadicStepFun y02Seq) y02SqBound_nonneg
    (fun m _ hx ↦ by rw [dyadicStepFun_of_mem hx]; exact norm_y02Seq_sq_le m)
    summable_y02SqBound_half

/-- Primary $L^2([0, 1))$ drift vector $v$ supported across all dyadic intervals. -/
noncomputable def vVec : K0Space :=
  vFun_memLp.toLp (dyadicStepFun vSeq)

/-- Block-canceling drift vector $y_{0,1} \in L^2([0, 1))$ equal to $-v$ on $\bigcup_k [N_k, B_k)$.
-/
noncomputable def y01Vec : K0Space :=
  y01Fun_memLp.toLp (dyadicStepFun y01Seq)

/-- Block-canceling drift vector $y_{0,2} \in L^2([0, 1))$ equal to $-q_k v$ on $[N_k, B_k)$. -/
noncomputable def y02Vec : K0Space :=
  y02Fun_memLp.toLp (dyadicStepFun y02Seq)

private lemma vVec_ae : (vVec : ℝ → ℂ) =ᵐ[k0Measure] dyadicStepFun vSeq :=
  vFun_memLp.coeFn_toLp

private lemma y01Vec_ae : (y01Vec : ℝ → ℂ) =ᵐ[k0Measure] dyadicStepFun y01Seq :=
  y01Fun_memLp.coeFn_toLp

private lemma y02Vec_ae : (y02Vec : ℝ → ℂ) =ᵐ[k0Measure] dyadicStepFun y02Seq :=
  y02Fun_memLp.coeFn_toLp

lemma norm_vVec_le : ‖vVec‖ ≤ 2 := by
  have hsq : ‖vVec‖ ^ 2 ≤ 4 :=
    (norm_sq_le_of_ae_dyadic_bound vVec_ae (fun m ↦ sq_nonneg (scalePow m))
      (fun m _ hx ↦ by rw [dyadicStepFun_of_mem hx, norm_vSeq_sq])
      summable_scalePow_sq_half).trans tsum_scalePow_sq_half_le_four
  have hsq' : ‖vVec‖ ^ 2 ≤ 2 ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq'

lemma norm_y02Vec_le : ‖y02Vec‖ ≤ 2 := by
  have hsq : ‖y02Vec‖ ^ 2 ≤ 4 :=
    (norm_sq_le_of_ae_dyadic_bound y02Vec_ae y02SqBound_nonneg
      (fun m _ hx ↦ by rw [dyadicStepFun_of_mem hx]; exact norm_y02Seq_sq_le m)
      summable_y02SqBound_half).trans (tsum_y02SqBound_half_le_two.trans (by norm_num))
  have hsq' : ‖y02Vec‖ ^ 2 ≤ 2 ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq'

private lemma sum_rigidUnitaryOp_pow_ae (n : ℕ) (h : K0Space) :
    ((∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) h : K0Space) : ℝ → ℂ) =ᵐ[k0Measure]
      fun x ↦ (∑ j ∈ Finset.range n, cantorPhase x ^ j) * h x := by
  induction n with
  | zero =>
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 k0Measure] with x hx
    simpa [Finset.range_zero, Finset.sum_empty] using hx
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hadd := MeasureTheory.Lp.coeFn_add (∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) h)
      ((rigidUnitaryOp ^ n) h)
    have hpow := rigidUnitaryOp_pow_ae n h
    filter_upwards [hadd, ih, hpow] with x ha h1 h2
    rw [ha, Pi.add_apply, h1, h2, Finset.sum_range_succ]
    ring

private lemma nsM0_add_one_le {n : ℕ} (hn : 1 ≤ n) : nsM0 n + 1 ≤ n := by
  rcases Nat.eq_zero_or_pos (nsM0 n) with hm0 | hmpos
  · omega
  · have hlt := cantorDenom_pred_lt_of_nsM0_pos hmpos
    have hpow_le : 12 * (nsM0 n + 1) ≤ cantorDenom (nsM0 n - 1) := by
      have h1 : nsM0 n + 1 < 2 ^ (nsM0 n + 1) := Nat.lt_two_pow_self
      have h2 : 12 * (nsM0 n + 1) ≤ 2 ^ (12 * nsM0 n) := by
        have h12 : 12 ≤ 2 ^ 4 := by norm_num
        have h4 : nsM0 n + 5 ≤ 12 * nsM0 n := by omega
        calc 12 * (nsM0 n + 1) ≤ 2 ^ 4 * 2 ^ (nsM0 n + 1) := Nat.mul_le_mul h12 h1.le
          _ = 2 ^ (nsM0 n + 5) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (12 * nsM0 n) := Nat.pow_le_pow_right (by norm_num) h4
      have h3 : (2 : ℝ) ^ (12 * nsM0 n) ≤ (cantorDenom (nsM0 n - 1) : ℝ) := by
        have hge := cantorDenom_ge_pow_sq (nsM0 n - 1)
        have hexp : 12 * nsM0 n ≤ (nsM0 n - 1) * (nsM0 n - 1 + 1) / 2 + 12 * (nsM0 n - 1 + 1) := by
          omega
        exact (pow_le_pow_right₀ (by norm_num) hexp).trans hge
      exact h2.trans (by exact_mod_cast h3)
    omega

lemma norm_driftV_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ ‖∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) vVec‖ := by
  let m : ℕ := nsM0 n
  have hm_le_n : m + 1 ≤ n := nsM0_add_one_le hn
  have hae : ∀ᵐ x ∂k0Measure, x ∈ dyadicInterval m →
      ((n : ℝ) / 2) * scalePow m ≤
        ‖((∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) vVec : K0Space) : ℝ → ℂ) x‖ := by
    have hs := sum_rigidUnitaryOp_pow_ae n vVec
    filter_upwards [hs, vVec_ae] with x hxs hxv hx
    rw [hxs, hxv, dyadicStepFun_of_mem hx]
    dsimp [vSeq]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scalePow_nonneg m)]
    exact mul_le_mul_of_nonneg_right
      (phaseSum_re_ge_of_mem_dyadicInterval (twelve_mul_le_cantorDenom_nsM0 n) hx)
      (scalePow_nonneg m)
  have hge := norm_sq_ge_of_ae_dyadicInterval (mul_nonneg (by positivity) (scalePow_nonneg m)) hae
  have h12 : (1 / 2 : ℝ) ^ 2 ≤ ‖∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) vVec‖ ^ 2 := by
    have hmn : ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
    have hrat : (1 / 4 : ℝ) ≤ ((n : ℝ) / 2) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by
      have h2 : (1 / 2 : ℝ) ≤ (n : ℝ) / (2 * ((m : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ ((n : ℝ) / (2 * ((m : ℝ) + 1))) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        _ = ((n : ℝ) / 2) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by field_simp [hm1]
    calc (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      _ ≤ ((n : ℝ) / 2) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := hrat
      _ ≤ ((n : ℝ) / 2) ^ 2 * ((scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (scalePow_sq_mul_half_pow_ge m) (sq_nonneg _)
      _ = (((n : ℝ) / 2) * scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) := by ring
      _ ≤ _ := hge
  exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp h12

lemma norm_driftY01_ge {n : ℕ} (hn : 1 ≤ n)
    (hout : ∀ k : ℕ, ¬ (nsN k ≤ nsM0 n ∧ nsM0 n < nsB k)) :
    (1 / 2 : ℝ) ≤ ‖∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec)‖ := by
  let m : ℕ := nsM0 n
  have hm_le_n : m + 1 ≤ n := nsM0_add_one_le hn
  have hy01_0 : y01Seq m = 0 := by
    classical
    dsimp [y01Seq]
    split_ifs with hex
    · exfalso; obtain ⟨k, _, hk⟩ := hex; exact hout k hk
    · rfl
  have hae : ∀ᵐ x ∂k0Measure, x ∈ dyadicInterval m →
      ((n : ℝ) / 2) * scalePow m ≤
        ‖((∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec) : K0Space) : ℝ → ℂ) x‖ := by
    have hs := sum_rigidUnitaryOp_pow_ae n (vVec + y01Vec)
    have hadd := MeasureTheory.Lp.coeFn_add vVec y01Vec
    filter_upwards [hs, hadd, vVec_ae, y01Vec_ae] with x hxs hxa hxv hxy hx
    rw [hxs, hxa, Pi.add_apply, hxv, hxy, dyadicStepFun_of_mem hx, dyadicStepFun_of_mem hx,
      hy01_0, add_zero]
    dsimp [vSeq]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scalePow_nonneg m)]
    exact mul_le_mul_of_nonneg_right
      (phaseSum_re_ge_of_mem_dyadicInterval (twelve_mul_le_cantorDenom_nsM0 n) hx)
      (scalePow_nonneg m)
  have hge := norm_sq_ge_of_ae_dyadicInterval (mul_nonneg (by positivity) (scalePow_nonneg m)) hae
  have h12 : (1 / 2 : ℝ) ^ 2 ≤
      ‖∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec)‖ ^ 2 := by
    have hmn : ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
    have hrat : (1 / 4 : ℝ) ≤ ((n : ℝ) / 2) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by
      have h2 : (1 / 2 : ℝ) ≤ (n : ℝ) / (2 * ((m : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ ((n : ℝ) / (2 * ((m : ℝ) + 1))) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        _ = ((n : ℝ) / 2) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by field_simp [hm1]
    calc (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      _ ≤ ((n : ℝ) / 2) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := hrat
      _ ≤ ((n : ℝ) / 2) ^ 2 * ((scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (scalePow_sq_mul_half_pow_ge m) (sq_nonneg _)
      _ = (((n : ℝ) / 2) * scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) := by ring
      _ ≤ _ := hge
  exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp h12

lemma norm_driftY02_ge {n k : ℕ} (_hn : 1 ≤ n) (hblk : nsN k ≤ nsM0 n ∧ nsM0 n < nsB k)
    {γ : ℂ} (hγ : (1 / 2 : ℝ) ^ nsN k < ‖γ - denseRatComplexSeq k‖) :
    (1 : ℝ) ≤ ‖∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + γ • vVec)‖ := by
  let m : ℕ := nsM0 n
  have hm_ge10 : 10 ≤ m := le_trans (nsN_ge_ten k) hblk.1
  have hlt := cantorDenom_pred_lt_of_nsM0_pos (by omega : 0 < m)
  have hn_large : 2 ^ nsN k * (2 * (m + 1)) ≤ n := by
    have h1 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ nsN k * 24 * (m + 1) ≤ 2 ^ (nsN k + m + 6) := by
      have h24 : 24 ≤ 2 ^ 5 := by norm_num
      calc 2 ^ nsN k * 24 * (m + 1) ≤ 2 ^ nsN k * 2 ^ 5 * 2 ^ (m + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h24) h1.le
        _ = 2 ^ (nsN k + m + 6) := by rw [← pow_add, ← pow_add]; ring_nf
    have h3 : (2 : ℝ) ^ (nsN k + m + 6) ≤ (cantorDenom (m - 1) : ℝ) := by
      have hge := cantorDenom_ge_pow_sq (m - 1)
      have hexp : nsN k + m + 6 ≤ (m - 1) * (m - 1 + 1) / 2 + 12 * (m - 1 + 1) := by
        have hN_le := hblk.1
        omega
      exact (pow_le_pow_right₀ (by norm_num) hexp).trans hge
    have h3nat : 2 ^ (nsN k + m + 6) ≤ cantorDenom (m - 1) := by exact_mod_cast h3
    have h12 : 12 * (2 ^ nsN k * (2 * (m + 1))) ≤ cantorDenom (m - 1) := calc
      12 * (2 ^ nsN k * (2 * (m + 1))) = 2 ^ nsN k * 24 * (m + 1) := by ring
      _ ≤ 2 ^ (nsN k + m + 6) := h2
      _ ≤ cantorDenom (m - 1) := h3nat
    exact Nat.le_of_mul_le_mul_left (h12.trans hlt.le) (by positivity)
  have hae : ∀ᵐ x ∂k0Measure, x ∈ dyadicInterval m →
      ‖γ - denseRatComplexSeq k‖ * ((n : ℝ) / 2) * scalePow m ≤
        ‖((∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + γ • vVec) : K0Space) :
          ℝ → ℂ) x‖ := by
    have hs := sum_rigidUnitaryOp_pow_ae n (y02Vec + γ • vVec)
    have hadd := MeasureTheory.Lp.coeFn_add y02Vec (γ • vVec)
    have hsmul := MeasureTheory.Lp.coeFn_smul γ vVec
    filter_upwards [hs, hadd, hsmul, vVec_ae, y02Vec_ae] with x hxs hxa hxsm hxv hxy2 hx
    rw [hxs, hxa, Pi.add_apply, hxsm, Pi.smul_apply, smul_eq_mul, hxy2, hxv,
      dyadicStepFun_of_mem hx, dyadicStepFun_of_mem hx, y02Seq_eq_of_mem_block hblk]
    dsimp [vSeq]
    have hsimp : -(denseRatComplexSeq k * ((scalePow m : ℝ) : ℂ)) +
          γ * ((scalePow m : ℝ) : ℂ) =
        (γ - denseRatComplexSeq k) * ((scalePow m : ℝ) : ℂ) := by ring
    rw [hsimp, ← mul_assoc, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (scalePow_nonneg m),
      mul_comm ‖∑ j ∈ Finset.range n, cantorPhase x ^ j‖, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (γ - denseRatComplexSeq k))
    exact mul_le_mul_of_nonneg_right
      (phaseSum_re_ge_of_mem_dyadicInterval (twelve_mul_le_cantorDenom_nsM0 n) hx)
      (scalePow_nonneg m)
  have hge := norm_sq_ge_of_ae_dyadicInterval
    (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (scalePow_nonneg m)) hae
  have h1sq : (1 : ℝ) ^ 2 ≤
      ‖∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + γ • vVec)‖ ^ 2 := by
    have h2 : (2 : ℝ) ^ nsN k ≤ (n : ℝ) / (2 * ((m : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hn_large
    have hprod : (1 : ℝ) ≤ ‖γ - denseRatComplexSeq k‖ * ((n : ℝ) / (2 * ((m : ℝ) + 1))) := by
      calc (1 : ℝ) = (1 / 2 : ℝ) ^ nsN k * (2 : ℝ) ^ nsN k := by
            rw [one_div, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
        _ ≤ ‖γ - denseRatComplexSeq k‖ * ((n : ℝ) / (2 * ((m : ℝ) + 1))) :=
            mul_le_mul hγ.le h2 (by positivity) (norm_nonneg _)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hrew : (‖γ - denseRatComplexSeq k‖ * ((n : ℝ) / (2 * ((m : ℝ) + 1)))) ^ 2 =
        (‖γ - denseRatComplexSeq k‖ * ((n : ℝ) / 2)) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by
      field_simp [hm1]
    calc (1 : ℝ) ^ 2 ≤ (‖γ - denseRatComplexSeq k‖ * ((n : ℝ) / (2 * ((m : ℝ) + 1)))) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hprod 2
      _ = (‖γ - denseRatComplexSeq k‖ * ((n : ℝ) / 2)) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := hrew
      _ ≤ (‖γ - denseRatComplexSeq k‖ * ((n : ℝ) / 2)) ^ 2 *
            ((scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (scalePow_sq_mul_half_pow_ge m) (sq_nonneg _)
      _ = (‖γ - denseRatComplexSeq k‖ * ((n : ℝ) / 2) * scalePow m) ^ 2 *
            (1 / 2 : ℝ) ^ (m + 1) := by ring
      _ ≤ _ := hge
  exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp h1sq

private lemma y02_tail_sum_le (k : ℕ) :
    (∑' m : ℕ, if nsB k ≤ m then y02SqBound m * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
      (1 / 2 : ℝ) ^ (2 * k + 10) * (nsExp k : ℝ)⁻¹ ^ 2 := by
  have hs_tail : Summable fun m : ℕ ↦
      if nsB k ≤ m then y02SqBound m * (1 / 2 : ℝ) ^ (m + 1) else 0 :=
    Summable.of_nonneg_of_le
      (fun m ↦ by
        split_ifs <;> [exact mul_nonneg (y02SqBound_nonneg m) (by positivity); exact le_rfl])
      (fun m ↦ by
        split_ifs <;> [exact le_rfl; exact mul_nonneg (y02SqBound_nonneg m) (by positivity)])
      summable_y02SqBound_half
  refine hs_tail.tsum_le_of_sum_range_le fun L ↦ ?_
  have heq : (∑ m ∈ Finset.range L, if nsB k ≤ m then y02SqBound m * (1 / 2 : ℝ) ^ (m + 1) else 0) =
      ∑ j ∈ Finset.Ico (k + 1) L, ∑ m ∈ Finset.range L,
        if nsN j ≤ m ∧ m < nsB j
        then ‖denseRatComplexSeq j‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0 := by
    calc (∑ m ∈ Finset.range L,
            if nsB k ≤ m then y02SqBound m * (1 / 2 : ℝ) ^ (m + 1) else 0)
        = ∑ m ∈ Finset.range L, ∑ j ∈ Finset.Ico (k + 1) L,
            if nsN j ≤ m ∧ m < nsB j
            then ‖denseRatComplexSeq j‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)
            else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmL := Finset.mem_range.mp hm
          split_ifs with hmk
          · dsimp [y02SqBound]
            rw [Finset.sum_mul]
            simp_rw [ite_mul, zero_mul]
            rw [← Finset.sum_filter (s := Finset.range (m + 1)),
              ← Finset.sum_filter (s := Finset.Ico (k + 1) L)]
            refine Finset.sum_congr ?_ fun j _ ↦ rfl
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro ⟨_, hjN, hjB⟩
              refine ⟨⟨?_, by omega⟩, hjN, hjB⟩
              by_contra hle
              have hjk : j ≤ k := not_lt.mp hle
              have hBj : nsB j ≤ nsB k := nsB_strictMono.monotone hjk
              omega
            · rintro ⟨⟨_, hjL⟩, hjN, hjB⟩
              have := nsN_ge_succ j
              exact ⟨by omega, hjN, hjB⟩
          · rw [Finset.sum_eq_zero]
            intro j hj
            rw [Finset.mem_Ico] at hj
            have hBkN := nsB_lt_nsN_of_lt (by omega : k < j)
            simp [show ¬ (nsN j ≤ m ∧ m < nsB j) by omega]
      _ = _ := Finset.sum_comm
  rw [heq]
  have h1 : (∑ j ∈ Finset.Ico (k + 1) L, ∑ m ∈ Finset.range L,
      if nsN j ≤ m ∧ m < nsB j
      then ‖denseRatComplexSeq j‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
      ∑ j ∈ Finset.Ico (k + 1) L,
        (1 / 2 : ℝ) ^ (j - (k + 1)) * ((1 / 2 : ℝ) ^ (3 * k + 14) * (nsExp k : ℝ)⁻¹ ^ 2) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hts := (summable_y02_block_terms j).sum_le_tsum (Finset.range L)
      fun _ _ ↦ by split_ifs <;> positivity
    have hblk := y02_block_sum_le j
    have hj_ne : j ≠ 0 := by omega
    simp only [hj_ne, ↓reduceIte] at hblk
    have hexp_le : (nsExp k : ℝ) ≤ (nsExp (j - 1) : ℝ) := by
      rw [nsExp_eq, nsExp_eq]
      exact_mod_cast Nat.le_of_dvd (cantorDenom_pos _)
        (cantorDenom_dvd (nsS_strictMono.monotone (by omega)))
    have hinv_le : (nsExp (j - 1) : ℝ)⁻¹ ^ 2 ≤ (nsExp k : ℝ)⁻¹ ^ 2 := by
      have hk_pos : (0 : ℝ) < (nsExp k : ℝ) := by exact_mod_cast nsExp_pos k
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hk_pos hexp_le) 2
    have hpow_le : (1 / 2 : ℝ) ^ (3 * j + 11) ≤
        (1 / 2 : ℝ) ^ (j - (k + 1)) * (1 / 2 : ℝ) ^ (3 * k + 14) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (∑ m ∈ Finset.range L, if nsN j ≤ m ∧ m < nsB j
          then ‖denseRatComplexSeq j‖ ^ 2 * (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0)
        ≤ (1 / 2 : ℝ) ^ (3 * j + 11) * (nsExp (j - 1) : ℝ)⁻¹ ^ 2 := hts.trans hblk
      _ ≤ ((1 / 2 : ℝ) ^ (j - (k + 1)) * (1 / 2 : ℝ) ^ (3 * k + 14)) *
            (nsExp k : ℝ)⁻¹ ^ 2 := mul_le_mul hpow_le hinv_le (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (j - (k + 1)) * ((1 / 2 : ℝ) ^ (3 * k + 14) * (nsExp k : ℝ)⁻¹ ^ 2) := by
          ring
  have h2 : (∑ j ∈ Finset.Ico (k + 1) L,
      (1 / 2 : ℝ) ^ (j - (k + 1)) * ((1 / 2 : ℝ) ^ (3 * k + 14) * (nsExp k : ℝ)⁻¹ ^ 2)) ≤
      2 * ((1 / 2 : ℝ) ^ (3 * k + 14) * (nsExp k : ℝ)⁻¹ ^ 2) := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have heq' : (∑ j ∈ Finset.Ico (k + 1) L, (1 / 2 : ℝ) ^ (j - (k + 1))) =
        ∑ r ∈ Finset.range (L - (k + 1)), (1 / 2 : ℝ) ^ r := by
      by_cases hL : k + 1 ≤ L
      · obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le hL
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
      · rw [Finset.Ico_eq_empty_of_le (not_le.mp hL).le, show L - (k + 1) = 0 by omega]
        simp
    rw [heq']
    have hts := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).sum_le_tsum (Finset.range (L - (k + 1))) fun _ _ ↦ by positivity
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hts
    linarith
  have h3 : 2 * ((1 / 2 : ℝ) ^ (3 * k + 14) * (nsExp k : ℝ)⁻¹ ^ 2) ≤
      (1 / 2 : ℝ) ^ (2 * k + 10) * (nsExp k : ℝ)⁻¹ ^ 2 := by
    have hpow : 2 * (1 / 2 : ℝ) ^ (3 * k + 14) ≤ (1 / 2 : ℝ) ^ (2 * k + 10) := by
      rw [show 3 * k + 14 = (3 * k + 13) + 1 by omega, pow_succ']
      have heq3 : 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 * k + 13)) = (1 / 2 : ℝ) ^ (3 * k + 13) := by
        ring
      rw [heq3]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc 2 * ((1 / 2 : ℝ) ^ (3 * k + 14) * (nsExp k : ℝ)⁻¹ ^ 2)
        = (2 * (1 / 2 : ℝ) ^ (3 * k + 14)) * (nsExp k : ℝ)⁻¹ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) ^ (2 * k + 10) * (nsExp k : ℝ)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  exact (h1.trans h2).trans h3

private lemma head_factor_le (k : ℕ) :
    ((cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11)) *
      (((Nat.ceil ‖denseRatComplexSeq k‖ : ℕ) : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ (k + 15) := by
  have hS : (2 ^ (k + 4) * cantorDenom (nsN k) * (Nat.ceil ‖denseRatComplexSeq k‖ + 1) : ℝ) ≤
      (2 : ℝ) ^ nsS k := by
    have h1 := nsS_bound k
    have h2 : nsS k < 2 ^ nsS k := Nat.lt_two_pow_self
    exact_mod_cast h1.trans h2.le
  rw [pow_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hpow_eq : (1 / 2 : ℝ) ^ (k + 15) * ((2 : ℝ) ^ nsS k * (2 : ℝ) ^ 11) =
      (1 / 2 : ℝ) ^ (k + 4) * (2 : ℝ) ^ nsS k := by
    rw [show k + 15 = (k + 4) + 11 by omega, pow_add]
    calc (1 / 2 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ 11 * ((2 : ℝ) ^ nsS k * (2 : ℝ) ^ 11)
        = (1 / 2 : ℝ) ^ (k + 4) * ((1 / 2 : ℝ) ^ 11 * (2 : ℝ) ^ 11) * (2 : ℝ) ^ nsS k := by ring
      _ = (1 / 2 : ℝ) ^ (k + 4) * (2 : ℝ) ^ nsS k := by norm_num
  rw [hpow_eq]
  calc (cantorDenom (nsN k) : ℝ) * (((Nat.ceil ‖denseRatComplexSeq k‖ : ℕ) : ℝ) + 1)
      = (1 / 2 : ℝ) ^ (k + 4) *
          ((2 : ℝ) ^ (k + 4) * (cantorDenom (nsN k) : ℝ) *
            (((Nat.ceil ‖denseRatComplexSeq k‖ : ℕ) : ℝ) + 1)) := by
          have hinv : (1 / 2 : ℝ) ^ (k + 4) * (2 : ℝ) ^ (k + 4) = 1 := by
            rw [← mul_pow]; norm_num
          linear_combination -((cantorDenom (nsN k) : ℝ) *
            (((Nat.ceil ‖denseRatComplexSeq k‖ : ℕ) : ℝ) + 1)) * hinv
    _ ≤ (1 / 2 : ℝ) ^ (k + 4) * (2 : ℝ) ^ nsS k :=
        mul_le_mul_of_nonneg_left hS (by positivity)

private lemma norm_sum_nsExp_le_of_vanish (k : ℕ) {h : K0Space} {seq : ℕ → ℂ} {b : ℕ → ℝ}
    (hae : (h : ℝ → ℂ) =ᵐ[k0Measure] dyadicStepFun seq)
    (hb0 : ∀ m, 0 ≤ b m)
    (hbd : ∀ m, ‖seq m‖ ^ 2 ≤ b m)
    (hvan : ∀ m, nsN k ≤ m → m < nsB k → seq m = 0)
    (hs : Summable fun m ↦ b m * (1 / 2 : ℝ) ^ (m + 1))
    (hhead : ((cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11)) ^ 2 *
      (∑' m : ℕ, b m * (1 / 2 : ℝ) ^ (m + 1)) ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2)
    (htail : (nsExp k : ℝ) ^ 2 *
      (∑' m : ℕ, if nsB k ≤ m then b m * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2) :
    ‖∑ j ∈ Finset.range (nsExp k), (rigidUnitaryOp ^ j) h‖ ≤ (1 / 2 : ℝ) ^ k := by
  let headFac : ℝ := ((cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11)) ^ 2
  let c : ℕ → ℝ := fun m ↦
    if m < nsN k then headFac * b m
    else if nsB k ≤ m then (nsExp k : ℝ) ^ 2 * b m
    else 0
  have hc0 : ∀ m, 0 ≤ c m := fun m ↦ by
    have := hb0 m
    dsimp [c]
    split_ifs <;> positivity
  let f : ℝ → ℂ := fun x ↦
    (∑ j ∈ Finset.range (nsExp k), cantorPhase x ^ j) * dyadicStepFun seq x
  have hsum_ae : (((∑ j ∈ Finset.range (nsExp k), (rigidUnitaryOp ^ j) h : K0Space) :
      ℝ → ℂ)) =ᵐ[k0Measure] f := by
    have hsr := sum_rigidUnitaryOp_pow_ae (nsExp k) h
    filter_upwards [hsr, hae] with x hx1 hx2
    rw [hx1, hx2]
  have hf_bd : ∀ m x, x ∈ dyadicInterval m → ‖f x‖ ^ 2 ≤ c m := fun m x hx ↦ by
    dsimp [f]
    rw [dyadicStepFun_of_mem hx, norm_mul, mul_pow]
    have hsum_triv : ‖∑ j ∈ Finset.range (nsExp k), cantorPhase x ^ j‖ ^ 2 ≤ (nsExp k : ℝ) ^ 2 := by
      have h1 : ‖∑ j ∈ Finset.range (nsExp k), cantorPhase x ^ j‖ ≤ (nsExp k : ℝ) := by
        calc ‖∑ j ∈ Finset.range (nsExp k), cantorPhase x ^ j‖
            ≤ ∑ j ∈ Finset.range (nsExp k), ‖cantorPhase x ^ j‖ := norm_sum_le _ _
          _ = ∑ _ ∈ Finset.range (nsExp k), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_pow, norm_cantorPhase, one_pow]
          _ = (nsExp k : ℝ) := by simp
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    dsimp [c]
    split_ifs with hmN hmB
    · have hph0 := phaseSum_norm_le_of_mem_dyadicInterval (s := nsS k) hmN.le hx
      have hph : ‖∑ j ∈ Finset.range (nsExp k), cantorPhase x ^ j‖ ^ 2 ≤ headFac := by
        dsimp only [headFac]
        rw [nsExp_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) hph0 2
      exact mul_le_mul hph (hbd m) (sq_nonneg _) (by positivity)
    · exact mul_le_mul hsum_triv (hbd m) (sq_nonneg _) (by positivity)
    · rw [hvan m (not_lt.mp hmN) (not_le.mp hmB), norm_zero, zero_pow (by norm_num), mul_zero]
  have hs_c : Summable fun m : ℕ ↦ c m * (1 / 2 : ℝ) ^ (m + 1) := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hc0 m) (by positivity)) (fun m ↦ ?_)
      (hs.mul_left (headFac + (nsExp k : ℝ) ^ 2))
    have hcm : c m ≤ (headFac + (nsExp k : ℝ) ^ 2) * b m := by
      dsimp [c]
      split_ifs
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (hb0 m)
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (hb0 m)
      · exact mul_nonneg (by positivity) (hb0 m)
    calc c m * (1 / 2 : ℝ) ^ (m + 1)
        ≤ (headFac + (nsExp k : ℝ) ^ 2) * b m * (1 / 2 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hcm (by positivity)
      _ = (headFac + (nsExp k : ℝ) ^ 2) * (b m * (1 / 2 : ℝ) ^ (m + 1)) := by ring
  have hsq_le := norm_sq_le_of_ae_dyadic_bound hsum_ae hc0 hf_bd hs_c
  have hsplit_c : (∑' m : ℕ, c m * (1 / 2 : ℝ) ^ (m + 1)) ≤
      headFac * (∑' m : ℕ, b m * (1 / 2 : ℝ) ^ (m + 1)) +
        (nsExp k : ℝ) ^ 2 *
          (∑' m : ℕ, if nsB k ≤ m then b m * (1 / 2 : ℝ) ^ (m + 1) else 0) := by
    have hs1 := hs.mul_left headFac
    have hs2 : Summable fun m : ℕ ↦
        (nsExp k : ℝ) ^ 2 * (if nsB k ≤ m then b m * (1 / 2 : ℝ) ^ (m + 1) else 0) :=
      (Summable.of_nonneg_of_le
        (fun m ↦ by split_ifs <;> [exact mul_nonneg (hb0 m) (by positivity); exact le_rfl])
        (fun m ↦ by
          split_ifs <;> [exact le_rfl; exact mul_nonneg (hb0 m) (by positivity)]) hs).mul_left
        _
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
    refine hs_c.tsum_le_tsum (fun m ↦ ?_) (hs1.add hs2)
    have hnn : 0 ≤ b m * (1 / 2 : ℝ) ^ (m + 1) := mul_nonneg (hb0 m) (by positivity)
    dsimp [c]
    split_ifs <;> linarith [mul_nonneg (by positivity : 0 ≤ headFac) hnn,
      mul_nonneg (sq_nonneg (nsExp k : ℝ)) hnn]
  dsimp only [headFac] at hsplit_c
  have hsq_final : ‖∑ j ∈ Finset.range (nsExp k), (rigidUnitaryOp ^ j) h‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ k) ^ 2 := by
    linarith [hsq_le, hsplit_c, hhead, htail, sq_nonneg ((1 / 2 : ℝ) ^ k)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_final

lemma norm_driftY01_nsExp_le (k : ℕ) :
    ‖∑ j ∈ Finset.range (nsExp k), (rigidUnitaryOp ^ j) (vVec + y01Vec)‖ ≤ (1 / 2 : ℝ) ^ k := by
  let seq : ℕ → ℂ := fun m ↦ vSeq m + y01Seq m
  have hae : ((vVec + y01Vec : K0Space) : ℝ → ℂ) =ᵐ[k0Measure] dyadicStepFun seq := by
    have hadd := MeasureTheory.Lp.coeFn_add vVec y01Vec
    filter_upwards [hadd, vVec_ae, y01Vec_ae] with x hxa hxv hxy
    rw [hxa, Pi.add_apply, hxv, hxy, ← dyadicStepFun_add]
  have hbd : ∀ m : ℕ, ‖seq m‖ ^ 2 ≤ (scalePow m) ^ 2 := fun m ↦ by
    classical
    dsimp [seq, vSeq, y01Seq]
    split_ifs
    · rw [add_neg_cancel, norm_zero, zero_pow (by norm_num)]; exact sq_nonneg _
    · rw [add_zero, Complex.norm_real, Real.norm_of_nonneg (scalePow_nonneg m)]
  have hvan : ∀ m : ℕ, nsN k ≤ m → m < nsB k → seq m = 0 := fun m hmN hmB ↦ by
    classical
    have hex : ∃ j ∈ Finset.range (m + 1), nsN j ≤ m ∧ m < nsB j :=
      ⟨k, Finset.mem_range.mpr (by have := nsN_ge_succ k; omega), hmN, hmB⟩
    dsimp [seq, vSeq, y01Seq]
    split_ifs
    exact add_neg_cancel _
  have hhead : ((cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11)) ^ 2 *
      (∑' m : ℕ, (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) ≤
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    have hfl := head_factor_le k
    have h1 : (1 : ℝ) ≤ ((Nat.ceil ‖denseRatComplexSeq k‖ : ℕ) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ‖denseRatComplexSeq k‖)]
    have h2 : (cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11) ≤ (1 / 2 : ℝ) ^ (k + 15) :=
      le_trans (le_mul_of_one_le_right (by positivity) h1) hfl
    calc ((cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11)) ^ 2 *
          ∑' m : ℕ, (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)
        ≤ ((1 / 2 : ℝ) ^ (k + 15)) ^ 2 * 4 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h2 2) tsum_scalePow_sq_half_le_four
            (tsum_nonneg fun _ ↦ by positivity) (by positivity)
      _ ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
          rw [pow_add, mul_pow]
          have h30 : ((1 / 2 : ℝ) ^ 15) ^ 2 * 4 ≤ 1 / 4 := by norm_num
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * k),
            show ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 2 : ℝ) ^ (2 * k) by rw [← pow_mul]; ring_nf]
  have htail : (nsExp k : ℝ) ^ 2 *
      (∑' m : ℕ, if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    have hv_tail : (∑' m : ℕ, if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
        2 * (nsB k : ℝ)⁻¹ := by
      have hs1 : Summable fun m : ℕ ↦
          if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0 :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_scalePow_sq_half
      have hs2 : Summable fun m : ℕ ↦ 2 * (if nsB k ≤ m then 1 / ((m : ℝ) + 1) ^ 2 else 0) :=
        (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_inv_sq).mul_left 2
      calc (∑' m : ℕ, if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0)
          ≤ ∑' m : ℕ, 2 * (if nsB k ≤ m then 1 / ((m : ℝ) + 1) ^ 2 else 0) :=
            hs1.tsum_le_tsum (fun m ↦ by
              split_ifs
              · exact (scalePow_sq_mul_half_pow_le m).trans_eq (div_eq_mul_one_div _ _)
              · simp) hs2
        _ = 2 * ∑' m : ℕ, (if nsB k ≤ m then 1 / ((m : ℝ) + 1) ^ 2 else 0) := tsum_mul_left
        _ ≤ 2 * (nsB k : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (tsum_inv_sq_ge_le (by
              have := nsN_ge_ten k; have := nsN_lt_nsS k; have := nsS_add_one_lt_nsB k; omega))
              (by norm_num)
    have he_pos : (0 : ℝ) < (nsExp k : ℝ) := by exact_mod_cast nsExp_pos k
    have hBk : (2 * (nsExp k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 10)) ≤ (nsB k : ℝ) := by
      have h1 : 1 ≤ Nat.ceil (‖denseRatComplexSeq k‖ ^ 2) + 1 := Nat.le_add_left 1 _
      have hmul : 2 * (nsExp k) ^ 2 * 2 ^ (2 * k + 10) ≤
          2 * (Nat.ceil (‖denseRatComplexSeq k‖ ^ 2) + 1) * (nsExp k) ^ 2 * 2 ^ (2 * k + 10) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 h1))
      exact_mod_cast hmul.trans (nsB_bound k)
    have hinv : (nsB k : ℝ)⁻¹ ≤ (2 * (nsExp k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 10))⁻¹ :=
      inv_anti₀ (by positivity) hBk
    calc (nsExp k : ℝ) ^ 2 *
          ∑' m : ℕ, (if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0)
        ≤ (nsExp k : ℝ) ^ 2 * (2 * (nsB k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hv_tail (sq_nonneg _)
      _ ≤ (nsExp k : ℝ) ^ 2 * (2 * (2 * (nsExp k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 10))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num)) (sq_nonneg _)
      _ = (1 / 2 : ℝ) ^ (2 * k + 10) := by
          rw [one_div, inv_pow]; field_simp [he_pos.ne']
      _ ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
          rw [pow_add,
            show ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 2 : ℝ) ^ (2 * k) by rw [← pow_mul]; ring_nf]
          have h10 : (1 / 2 : ℝ) ^ 10 ≤ 1 / 4 := by norm_num
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * k)]
  exact norm_sum_nsExp_le_of_vanish k hae (fun m ↦ sq_nonneg (scalePow m)) hbd hvan
    summable_scalePow_sq_half hhead htail

lemma norm_driftY02_nsExp_le (k : ℕ) :
    ‖∑ j ∈ Finset.range (nsExp k),
      (rigidUnitaryOp ^ j) (y02Vec + denseRatComplexSeq k • vVec)‖ ≤ (1 / 2 : ℝ) ^ k := by
  let q : ℂ := denseRatComplexSeq k
  let seq : ℕ → ℂ := fun m ↦ y02Seq m + q * vSeq m
  let b : ℕ → ℝ := fun m ↦ 2 * y02SqBound m + 2 * ‖q‖ ^ 2 * (scalePow m) ^ 2
  have hae : ((y02Vec + q • vVec : K0Space) : ℝ → ℂ) =ᵐ[k0Measure] dyadicStepFun seq := by
    have hadd := MeasureTheory.Lp.coeFn_add y02Vec (q • vVec)
    have hsmul := MeasureTheory.Lp.coeFn_smul q vVec
    filter_upwards [hadd, hsmul, vVec_ae, y02Vec_ae] with x hxa hxsm hxv hxy2
    rw [hxa, Pi.add_apply, hxsm, Pi.smul_apply, smul_eq_mul, hxy2, hxv,
      ← dyadicStepFun_smul, ← dyadicStepFun_add]
  have hb0 : ∀ m : ℕ, 0 ≤ b m := fun m ↦ by
    have := y02SqBound_nonneg m
    dsimp [b]
    positivity
  have hbd : ∀ m : ℕ, ‖seq m‖ ^ 2 ≤ b m := fun m ↦ by
    have htri : ‖y02Seq m + q * vSeq m‖ ^ 2 ≤ 2 * ‖y02Seq m‖ ^ 2 + 2 * ‖q * vSeq m‖ ^ 2 := by
      have h1 : ‖y02Seq m + q * vSeq m‖ ≤ ‖y02Seq m‖ + ‖q * vSeq m‖ := norm_add_le _ _
      have h2 : (‖y02Seq m‖ + ‖q * vSeq m‖) ^ 2 ≤ 2 * ‖y02Seq m‖ ^ 2 + 2 * ‖q * vSeq m‖ ^ 2 := by
        nlinarith [sq_nonneg (‖y02Seq m‖ - ‖q * vSeq m‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hv_norm : ‖q * vSeq m‖ ^ 2 = ‖q‖ ^ 2 * (scalePow m) ^ 2 := by
      rw [norm_mul, mul_pow, norm_vSeq_sq]
    dsimp [seq, b]
    linarith [norm_y02Seq_sq_le m]
  have hvan : ∀ m : ℕ, nsN k ≤ m → m < nsB k → seq m = 0 := fun m hmN hmB ↦ by
    dsimp [seq, q, vSeq]
    rw [y02Seq_eq_of_mem_block ⟨hmN, hmB⟩]
    ring
  have hs_b : Summable fun m : ℕ ↦ b m * (1 / 2 : ℝ) ^ (m + 1) := by
    have h1 := summable_y02SqBound_half.mul_left 2
    have h2 := summable_scalePow_sq_half.mul_left (2 * ‖q‖ ^ 2)
    exact (h1.add h2).congr fun m ↦ by dsimp [b]; ring
  have hhead : ((cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11)) ^ 2 *
      (∑' m : ℕ, b m * (1 / 2 : ℝ) ^ (m + 1)) ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    have hsum_base : (∑' m : ℕ, b m * (1 / 2 : ℝ) ^ (m + 1)) ≤ 4 + 8 * ‖q‖ ^ 2 := by
      have h1 := summable_y02SqBound_half.mul_left 2
      have h2 := summable_scalePow_sq_half.mul_left (2 * ‖q‖ ^ 2)
      have heq : (fun m : ℕ ↦ b m * (1 / 2 : ℝ) ^ (m + 1)) =
          fun m ↦ 2 * (y02SqBound m * (1 / 2 : ℝ) ^ (m + 1)) +
            2 * ‖q‖ ^ 2 * ((scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) := funext fun m ↦ by
          dsimp [b]; ring
      rw [heq, h1.tsum_add h2, tsum_mul_left, tsum_mul_left]
      have hq_nn : 0 ≤ ‖q‖ ^ 2 := sq_nonneg _
      nlinarith [tsum_y02SqBound_half_le_two, tsum_scalePow_sq_half_le_four]
    have hq_ceil : ‖q‖ ≤ ((Nat.ceil ‖q‖ : ℕ) : ℝ) + 1 := by linarith [Nat.le_ceil ‖q‖]
    have h12 : 4 + 8 * ‖q‖ ^ 2 ≤ 12 * (((Nat.ceil ‖q‖ : ℕ) : ℝ) + 1) ^ 2 := by
      have hq_sq : ‖q‖ ^ 2 ≤ (((Nat.ceil ‖q‖ : ℕ) : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hq_ceil 2
      have h1 : (1 : ℝ) ≤ (((Nat.ceil ‖q‖ : ℕ) : ℝ) + 1) ^ 2 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ‖q‖)])
      linarith
    have hfl := head_factor_le k
    have hhf : ((cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11)) ^ 2 * (4 + 8 * ‖q‖ ^ 2) ≤
        12 * ((1 / 2 : ℝ) ^ (k + 15)) ^ 2 := by
      calc ((cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11)) ^ 2 * (4 + 8 * ‖q‖ ^ 2)
          ≤ ((cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11)) ^ 2 *
              (12 * (((Nat.ceil ‖q‖ : ℕ) : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = 12 * (((cantorDenom (nsN k) : ℝ) / (2 : ℝ) ^ (nsS k + 11)) *
              (((Nat.ceil ‖q‖ : ℕ) : ℝ) + 1)) ^ 2 := by ring
        _ ≤ 12 * ((1 / 2 : ℝ) ^ (k + 15)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfl 2) (by norm_num)
    have hpow : 12 * ((1 / 2 : ℝ) ^ (k + 15)) ^ 2 ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [pow_add, mul_pow]
      have h30 : 12 * ((1 / 2 : ℝ) ^ 15) ^ 2 ≤ 1 / 4 := by norm_num
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * k),
        show ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 2 : ℝ) ^ (2 * k) by rw [← pow_mul]; ring_nf]
    exact (mul_le_mul_of_nonneg_left hsum_base (by positivity)).trans (hhf.trans hpow)
  have htail : (nsExp k : ℝ) ^ 2 *
      (∑' m : ℕ, if nsB k ≤ m then b m * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    have hy_tail := y02_tail_sum_le k
    have hv_tail : (∑' m : ℕ, if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
        2 * (nsB k : ℝ)⁻¹ := by
      have hs1 : Summable fun m : ℕ ↦
          if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0 :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_scalePow_sq_half
      have hs2 : Summable fun m : ℕ ↦ 2 * (if nsB k ≤ m then 1 / ((m : ℝ) + 1) ^ 2 else 0) :=
        (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_inv_sq).mul_left 2
      calc (∑' m : ℕ, if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0)
          ≤ ∑' m : ℕ, 2 * (if nsB k ≤ m then 1 / ((m : ℝ) + 1) ^ 2 else 0) :=
            hs1.tsum_le_tsum (fun m ↦ by
              split_ifs
              · exact (scalePow_sq_mul_half_pow_le m).trans_eq (div_eq_mul_one_div _ _)
              · simp) hs2
        _ = 2 * ∑' m : ℕ, (if nsB k ≤ m then 1 / ((m : ℝ) + 1) ^ 2 else 0) := tsum_mul_left
        _ ≤ 2 * (nsB k : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (tsum_inv_sq_ge_le (by
              have := nsN_ge_ten k; have := nsN_lt_nsS k; have := nsS_add_one_lt_nsB k; omega))
              (by norm_num)
    have he_pos : (0 : ℝ) < (nsExp k : ℝ) := by exact_mod_cast nsExp_pos k
    have hq_tail : 2 * ‖q‖ ^ 2 *
        (∑' m : ℕ, if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) ≤
        2 * (1 / 2 : ℝ) ^ (2 * k + 10) * (nsExp k : ℝ)⁻¹ ^ 2 := by
      have hceil : ‖q‖ ^ 2 ≤ ((Nat.ceil (‖q‖ ^ 2) + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (‖q‖ ^ 2); push_cast; linarith
      have hBk :
          2 * ((Nat.ceil (‖q‖ ^ 2) + 1 : ℕ) : ℝ) * (nsExp k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 10) ≤
          (nsB k : ℝ) := by
        exact_mod_cast nsB_bound k
      have hinv : (nsB k : ℝ)⁻¹ ≤
          (2 * ((Nat.ceil (‖q‖ ^ 2) + 1 : ℕ) : ℝ) * (nsExp k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 10))⁻¹ :=
        inv_anti₀ (by positivity) hBk
      have hc_pos : ((Nat.ceil (‖q‖ ^ 2) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc 2 * ‖q‖ ^ 2 *
            (∑' m : ℕ, if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0)
          ≤ 2 * ((Nat.ceil (‖q‖ ^ 2) + 1 : ℕ) : ℝ) * (2 * (nsB k : ℝ)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hceil (by norm_num)) hv_tail
              (tsum_nonneg fun _ ↦ by split_ifs <;> positivity) (by positivity)
        _ ≤ 2 * ((Nat.ceil (‖q‖ ^ 2) + 1 : ℕ) : ℝ) * (2 * (2 * ((Nat.ceil (‖q‖ ^ 2) + 1 : ℕ) : ℝ) *
              (nsExp k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k + 10))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num)) (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ (2 * k + 10) * (nsExp k : ℝ)⁻¹ ^ 2 := by
            rw [one_div, inv_pow]; field_simp [hc_pos, he_pos.ne']
    have hcomb : (∑' m : ℕ, if nsB k ≤ m then b m * (1 / 2 : ℝ) ^ (m + 1) else 0) =
        2 * (∑' m : ℕ, if nsB k ≤ m then y02SqBound m * (1 / 2 : ℝ) ^ (m + 1) else 0) +
          2 * ‖q‖ ^ 2 *
            (∑' m : ℕ, if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) := by
      have hsA : Summable fun m : ℕ ↦
          2 * (if nsB k ≤ m then y02SqBound m * (1 / 2 : ℝ) ^ (m + 1) else 0) :=
        (Summable.of_nonneg_of_le
          (fun m ↦ by
            split_ifs <;> [exact mul_nonneg (y02SqBound_nonneg m) (by positivity); exact le_rfl])
          (fun m ↦ by
            split_ifs <;> [exact le_rfl; exact mul_nonneg (y02SqBound_nonneg m) (by positivity)])
          summable_y02SqBound_half).mul_left 2
      have hsB : Summable fun m : ℕ ↦
          2 * ‖q‖ ^ 2 * (if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) :=
        (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun m ↦ by split_ifs <;> [exact le_rfl; positivity])
          summable_scalePow_sq_half).mul_left _
      have heq : (fun m : ℕ ↦ if nsB k ≤ m then b m * (1 / 2 : ℝ) ^ (m + 1) else 0) =
          fun m ↦ 2 * (if nsB k ≤ m then y02SqBound m * (1 / 2 : ℝ) ^ (m + 1) else 0) +
            2 * ‖q‖ ^ 2 *
              (if nsB k ≤ m then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0) := by
        ext m; dsimp [b]; split_ifs <;> ring
      rw [heq, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left]
    rw [hcomb]
    have hmul : (nsExp k : ℝ) ^ 2 * (2 * (∑' m : ℕ, if nsB k ≤ m
          then y02SqBound m * (1 / 2 : ℝ) ^ (m + 1) else 0) +
          2 * ‖q‖ ^ 2 * (∑' m : ℕ, if nsB k ≤ m
          then (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) else 0)) ≤
        (nsExp k : ℝ) ^ 2 * (4 * (1 / 2 : ℝ) ^ (2 * k + 10) * (nsExp k : ℝ)⁻¹ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      linarith [hy_tail, hq_tail]
    have heq_s : (nsExp k : ℝ) ^ 2 * (4 * (1 / 2 : ℝ) ^ (2 * k + 10) * (nsExp k : ℝ)⁻¹ ^ 2) =
        4 * (1 / 2 : ℝ) ^ (2 * k + 10) := by
      field_simp [he_pos.ne']
    have hpow : 4 * (1 / 2 : ℝ) ^ (2 * k + 10) ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [pow_add, show ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 2 : ℝ) ^ (2 * k) by rw [← pow_mul]; ring_nf]
      have h10 : 4 * (1 / 2 : ℝ) ^ 10 ≤ 1 / 4 := by norm_num
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * k)]
    exact (hmul.trans_eq heq_s).trans hpow
  exact norm_sum_nsExp_le_of_vanish k hae hb0 hbd hvan hs_b hhead htail

end DriftVectors

end Papers.arxiv_2102_12170
