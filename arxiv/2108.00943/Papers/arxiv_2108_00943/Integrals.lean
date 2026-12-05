module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Locus Dawsey, Tyler Russell, and
   Dannie Urban, "Derivatives and Integrals of Polynomials Associated with Integer Partitions",
   arXiv:2108.00943, https://arxiv.org/abs/2108.00943 (Journal of Integer Sequences, Vol. 25
   (2022), Article 22.5.1). Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2108_00943.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals of Normalized Partition Polynomials and Density in `[0, 1/2]`

Formalization of Sections 4 and 5 (and the density theorem from Section 1) of Dawsey, Russell,
and Urban, "Derivatives and Integrals of Polynomials Associated with Integer Partitions"
(`arXiv:2108.00943`), built directly on `Nat.Partition`, `Polynomial`, and `intervalIntegral`.

## Main declarations

- **Boundary values and pointwise upper bound**:
  `Papers.arxiv_2108_00943.not_eval_partitionPoly_one_eq_one`,
    `Papers.arxiv_2108_00943.normPartitionPoly_eval_le_self`,
  `Papers.arxiv_2108_00943.normPartitionPolyFun_le`,
  `Papers.arxiv_2108_00943.normPartitionPoly_eval_eq_iff_of_mem_Ioo`,
  `Papers.arxiv_2108_00943.normPartitionPolyFun_eq_val_iff`,
  `Papers.arxiv_2108_00943.normPartitionPoly_eval_lt_of_isNonTrivial`.
- **Integral formulas and bounds**: `Papers.arxiv_2108_00943.integral_normPartitionPoly`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_eq_sum_parts`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_eq_sum_Icc`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_pos`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_le_half`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_lt_half_of_isNonTrivial`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_eq_half_iff`.
- **Integrals under partition sum**: `Papers.arxiv_2108_00943.integral_normPartitionPoly_oplus`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_oplus_self`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_oplus_of_card_eq`.
- **Endpoint sequences, binary search, and density**: `Papers.arxiv_2108_00943.alphaSeq`,
  `Papers.arxiv_2108_00943.alphaSeq_def`, `Papers.arxiv_2108_00943.alphaSeq_parts`,
  `Papers.arxiv_2108_00943.alphaSeq_isNonTrivial`, `Papers.arxiv_2108_00943.card_alphaSeq`,
    `Papers.arxiv_2108_00943.integral_alphaSeq`,
  `Papers.arxiv_2108_00943.tendsto_integral_alphaSeq`,
    `Papers.arxiv_2108_00943.betaSeq`, `Papers.arxiv_2108_00943.betaSeq_def`,
  `Papers.arxiv_2108_00943.betaSeq_parts`,
  `Papers.arxiv_2108_00943.betaSeq_isNonTrivial`, `Papers.arxiv_2108_00943.card_betaSeq`,
    `Papers.arxiv_2108_00943.integral_betaSeq`,
  `Papers.arxiv_2108_00943.tendsto_integral_betaSeq`,
  `Papers.arxiv_2108_00943.exists_seq_tendsto_integral_of_lt`,
  `Papers.arxiv_2108_00943.closure_range_integral_normPartitionPoly`,
  `Papers.arxiv_2108_00943.closure_range_integral_normPartitionPoly_nonTrivial`.

## Source correspondence

Source file: `Partition_polynomials.tex`:

- Section 4, `` (lines 336–347):
  `Papers.arxiv_2108_00943.eval_normPartitionPoly_one` (from `Defs.lean`),
  `Papers.arxiv_2108_00943.not_eval_partitionPoly_one_eq_one`,
    `Papers.arxiv_2108_00943.normPartitionPoly_eval_le_self`,
  `Papers.arxiv_2108_00943.normPartitionPolyFun_le`.
- Section 4, `` (lines 351–358):
  `Papers.arxiv_2108_00943.normPartitionPoly_eval_eq_iff_of_mem_Ioo`,
  `Papers.arxiv_2108_00943.normPartitionPolyFun_eq_val_iff`,
  `Papers.arxiv_2108_00943.normPartitionPoly_eval_lt_of_isNonTrivial`.
- Section 4.1, `` (lines 365–378):
  `Papers.arxiv_2108_00943.integral_normPartitionPoly`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_eq_sum_parts`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_eq_sum_Icc`.
- Section 4.1, `` (lines 382–393):
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_pos`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_le_half`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_lt_half_of_isNonTrivial`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_eq_half_iff`.
- Section 4.2, ``, ``, `` (lines 406–447):
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_oplus`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_oplus_self`,
  `Papers.arxiv_2108_00943.integral_normPartitionPoly_oplus_of_card_eq`.
- Section 5, `` (lines 456–469): `Papers.arxiv_2108_00943.alphaSeq` and its
  lemmas.
- Section 5, `` (lines 472–485): `Papers.arxiv_2108_00943.betaSeq` and its
  lemmas.
- Section 5, `` (lines 488–525):
  `Papers.arxiv_2108_00943.exists_seq_tendsto_integral_of_lt`.
- Section 1, `` (lines 111–114) and Section 5 (lines 529–544):
  `Papers.arxiv_2108_00943.closure_range_integral_normPartitionPoly`,
  `Papers.arxiv_2108_00943.closure_range_integral_normPartitionPoly_nonTrivial`.

## Formalization Notes

- Section 4, `` (line 340): the source prints `$f_\lambda(1) = 1$` instead of
  `$\hat{f}_\lambda(1) = 1$`. In general `$((partitionPoly ℝ p)).eval 1 = p.parts.card$`, which is
  refuted as a universal identity at `$\lambda = \langle 1^2 \rangle$`
  (`Papers.arxiv_2108_00943.not_eval_partitionPoly_one_eq_one`).
- Section 5, `` (line 465) and `` (line 481): the
  explicit families require `$s \ge 2$` so that `$s - 1 > 0$` (formalized with index shift
  `$s + 2 \ge 2$`).
- Section 5, `` (lines 498–523): starting from `$\alpha_1 = \alpha$`,
  `$\beta_1 = \beta$`, and `$\delta_1 = \alpha_1 \oplus \beta_1$`, the inductive lengths are
  `$\ell(\alpha_{r+1}) = \ell(\beta_{r+1}) = 2^r \ell(\alpha)$` (rather than
  `$2^{r+1}\ell(\alpha)$`) and the gap bound at step `$s \ge 1$` is `$(b - a)/2^{s-1}$`
  (rather than `$(b - a)/2^s$`), which still converges to `0` as `$s \to \infty$`.
-/

@[expose] public section

namespace Papers.arxiv_2108_00943

open Nat.Partition

private theorem sum_map_parts_eq_sum_Icc_real {n : ℕ} (p : Nat.Partition n) (g : ℕ → ℝ) :
    (p.parts.map g).sum = ∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) * g i := by
  rw [Finset.sum_multiset_map_count]
  calc ∑ m ∈ p.parts.toFinset, p.parts.count m • g m
      = ∑ m ∈ Finset.Icc 1 p.largestPart, p.parts.count m • g m := by
        refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
        · have himem := Multiset.mem_toFinset.mp hi
          exact Finset.mem_Icc.mpr ⟨p.parts_pos himem, p.le_largestPart_of_mem himem⟩
        · rw [Multiset.mem_toFinset] at hi
          rw [Multiset.count_eq_zero_of_notMem hi, zero_smul]
    _ = ∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) * g i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [nsmul_eq_mul]

/-! ### Boundary Values, Pointwise Bounds, and Fixed Points -/

/-- Refutation of the unnormalized evaluation `$f_\lambda(1) = 1$` printed in place of
`$\hat{f}_\lambda(1) = 1$`: for the partition $\langle 1^2 \rangle$ of `2`,
`((partitionPoly ℝ p)).eval 1 = 2 ≠ 1`. -/
theorem not_eval_partitionPoly_one_eq_one :
    ∃ p : Nat.Partition 2, ((partitionPoly ℝ p)).eval 1 ≠ 1 := by
  refine ⟨TauCeti.Nat.Partition.ones 2, ?_⟩
  rw [eval_partitionPoly_one, TauCeti.Nat.Partition.ones_parts]
  norm_num

/-- Every normalized partition polynomial satisfies `(normPartitionPoly p).eval x ≤ x` for
`x ∈ [0, 1]`. -/
theorem normPartitionPoly_eval_le_self {n : ℕ} (p : Nat.Partition n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : (normPartitionPoly p).eval x ≤ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hx0]
  rw [normPartitionPoly_eq_div_sum_Icc]
  have hcard_pos : (0 : ℝ) < (p.parts.card : ℝ) := Nat.cast_pos.mpr (card_parts_pos hn p)
  rw [div_le_iff₀ hcard_pos]
  have hsum_le :
      ∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) * x ^ i ≤
        ∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) * x := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hpow : x ^ i ≤ x := by
      simpa using pow_le_pow_of_le_one hx0 hx1 hi1
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hcount :
      ∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) = (p.parts.card : ℝ) := by
    have h1 := eval_partitionPoly ℝ p 1
    rw [eval_partitionPoly_one] at h1
    simpa using h1.symm
  calc ∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) * x ^ i
      ≤ ∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) * x := hsum_le
    _ = (∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ)) * x := by
        rw [Finset.sum_mul]
    _ = x * (p.parts.card : ℝ) := by rw [hcount, mul_comm]

/-- Pointwise upper bound on `[0, 1]`: `normPartitionPolyFun p x ≤ x.1`. -/
theorem normPartitionPolyFun_le {n : ℕ} (p : Nat.Partition n) (x : Set.Icc (0 : ℝ) 1) :
    normPartitionPolyFun p x ≤ x.1 :=
  normPartitionPoly_eval_le_self p x.2.1 x.2.2

private theorem eval_partitionPoly_eq_sum_map {n : ℕ} (p : Nat.Partition n) (x : ℝ) :
    ((partitionPoly ℝ p)).eval x = (p.parts.map fun i : ℕ ↦ x ^ i).sum := by
  rw [eval_partitionPoly, sum_map_parts_eq_sum_Icc_real]

private theorem normPartitionPoly_eval_eq_self_of_count_one_eq_card {n : ℕ} (hn : 0 < n)
    {p : Nat.Partition n} (hcount : p.parts.count 1 = p.parts.card) (x : ℝ) :
    (normPartitionPoly p).eval x = x := by
  have hparts : p.parts = Multiset.replicate p.parts.card 1 :=
    Multiset.eq_replicate_card.mpr fun a ha ↦ by
      by_contra hne
      have hsub : p.parts.count 1 < p.parts.card :=
        (isNonTrivial_iff_count_one_lt_card p).mp ⟨a, ha, by have := p.parts_pos ha; omega⟩
      omega
  have hcard : (p.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_parts_pos hn p).ne'
  rw [normPartitionPoly_eval, eval_partitionPoly_eq_sum_map, hparts, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, pow_one, Multiset.card_replicate,
    mul_div_cancel_left₀ _ hcard]

/-- On the open unit interval `(0, 1)`, a normalized partition polynomial of positive size meets
the diagonal `y = x` if and only if every part has size `1`. -/
theorem normPartitionPoly_eval_eq_iff_of_mem_Ioo {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (normPartitionPoly p).eval x = x ↔ p.parts.count 1 = p.parts.card := by
  constructor
  · intro heq
    by_contra hne
    have hlt : p.parts.count 1 < p.parts.card :=
      lt_of_le_of_ne (Multiset.count_le_card 1 p.parts) hne
    obtain ⟨j, hj_mem, hj1⟩ := (isNonTrivial_iff_count_one_lt_card p).mpr hlt
    have hcard_pos : (0 : ℝ) < (p.parts.card : ℝ) := Nat.cast_pos.mpr (card_parts_pos hn p)
    have hpow_strict : x ^ j < x := by
      simpa using pow_lt_pow_right_of_lt_one₀ hx0 hx1 hj1
    have hpart_le : ∀ a ∈ p.parts, x ^ a ≤ x := fun a ha ↦ by
      simpa using pow_le_pow_of_le_one hx0.le hx1.le (p.parts_pos ha)
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hj_mem
    have hsum_lt : (p.parts.map fun i : ℕ ↦ x ^ i).sum < (p.parts.card : ℝ) * x := by
      rw [hs, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      have hs_le : (s.map fun i : ℕ ↦ x ^ i).sum ≤ (s.card : ℝ) * x := by
        have hle := Multiset.sum_le_card_nsmul (s.map fun i : ℕ ↦ x ^ i) x fun y hy ↦ by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
          exact hpart_le a (hs ▸ Multiset.mem_cons_of_mem ha)
        simpa [nsmul_eq_mul] using hle
      linarith
    have hpoly_lt : (normPartitionPoly p).eval x < x := by
      rw [normPartitionPoly_eval, div_lt_iff₀ hcard_pos, eval_partitionPoly_eq_sum_map]
      linarith
    exact hpoly_lt.ne heq
  · intro hcount
    exact normPartitionPoly_eval_eq_self_of_count_one_eq_card hn hcount x

/-- As a function on `[0, 1]`, a normalized partition polynomial of positive size equals
`Subtype.val` if and only if every part has size `1`. -/
theorem normPartitionPolyFun_eq_val_iff {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    normPartitionPolyFun p = Subtype.val ↔ p.parts.count 1 = p.parts.card := by
  constructor
  · intro heq
    have hhalf := congrArg (fun f ↦ f ⟨(1 / 2 : ℝ), by norm_num⟩) heq
    rw [normPartitionPolyFun_apply] at hhalf
    exact (normPartitionPoly_eval_eq_iff_of_mem_Ioo hn p (by norm_num) (by norm_num)).mp hhalf
  · intro hcount
    ext x
    exact normPartitionPoly_eval_eq_self_of_count_one_eq_card hn hcount x.1

/-- For every non-trivial partition `p` and `x ∈ (0, 1)`, `(normPartitionPoly p).eval x < x`. -/
theorem normPartitionPoly_eval_lt_of_isNonTrivial {n : ℕ} {p : Nat.Partition n}
    (hp : IsNonTrivial p) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (normPartitionPoly p).eval x < x := by
  obtain ⟨i, hi, hi1⟩ := (isNonTrivial_iff p).mp hp
  have hn : 0 < n := hi1.trans_le (p.le_of_mem_parts hi) |>.trans_le' (by omega)
  have hle : (normPartitionPoly p).eval x ≤ x := normPartitionPoly_eval_le_self p hx0.le hx1.le
  have hne : (normPartitionPoly p).eval x ≠ x := by
    intro heq
    have hcnt := (normPartitionPoly_eval_eq_iff_of_mem_Ioo hn p hx0 hx1).mp heq
    have hlt := (isNonTrivial_iff_count_one_lt_card p).mp hp
    omega
  exact lt_of_le_of_ne hle hne

/-! ### Integration Basics -/

/-- Direct integration formula for `normPartitionPoly p` over `[0, 1]` as a sum over parts:
$\int_0^1 \hat{f}_\lambda(x)\,dx = \frac{1}{\ell(\lambda)} \sum_{i \in \lambda} \frac{1}{i+1}$. -/
theorem integral_normPartitionPoly_eq_sum_parts {n : ℕ} (p : Nat.Partition n) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x =
      (p.parts.map fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹).sum / (p.parts.card : ℝ) := by
  have heval : ∀ x : ℝ, (normPartitionPoly p).eval x =
      (p.parts.card : ℝ)⁻¹ *
        ∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) * x ^ i := by
    intro x
    rw [normPartitionPoly_eq_div_sum_Icc, div_eq_inv_mul]
  simp_rw [heval, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ i ∈ Finset.Icc 1 p.largestPart,
        ∫ x in (0 : ℝ)..1, (p.parts.count i : ℝ) * x ^ i =
          (p.parts.count i : ℝ) * ((i : ℝ) + 1)⁻¹ := by
      intro i _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, div_eq_inv_mul,
      ← sum_map_parts_eq_sum_Icc_real p fun i ↦ ((i : ℝ) + 1)⁻¹, mul_comm]
  · intro i _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1

/-- Frequency-notation integral formula for `normPartitionPoly p` over `[0, 1]`:
$\int_0^1 \hat{f}_\lambda(x)\,dx =
\left(\sum_{i=1}^{k} \frac{m_i}{i+1}\right) / \ell(\lambda)$. -/
theorem integral_normPartitionPoly {n : ℕ} (p : Nat.Partition n) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x =
      (∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) / (i + 1 : ℝ)) /
        (p.parts.card : ℝ) := by
  rw [integral_normPartitionPoly_eq_sum_parts, sum_map_parts_eq_sum_Icc_real]
  simp_rw [div_eq_mul_inv]

/-- Multiplicative frequency-notation integral formula matching `1 / ℓ(λ) * ∑ m_i / (i + 1)`. -/
theorem integral_normPartitionPoly_eq_sum_Icc {n : ℕ} (p : Nat.Partition n) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x =
      1 / (p.parts.card : ℝ) *
        ∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) / (i + 1 : ℝ) := by
  rw [integral_normPartitionPoly, one_div, mul_comm, div_eq_mul_inv]

/-- For every partition `p` of a positive integer `n`, the integral of `normPartitionPoly p` over
`[0, 1]` is strictly positive. -/
theorem integral_normPartitionPoly_pos {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    0 < ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x := by
  rw [integral_normPartitionPoly_eq_sum_parts]
  have hcard_pos : (0 : ℝ) < (p.parts.card : ℝ) := Nat.cast_pos.mpr (card_parts_pos hn p)
  have hsum_pos : 0 < (p.parts.map fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹).sum := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (card_parts_pos hn p)
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
    rw [hs, Multiset.map_cons, Multiset.sum_cons]
    have ha_pos : (0 : ℝ) < ((a : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hs_nonneg : 0 ≤ (s.map fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹).sum :=
      Multiset.sum_nonneg fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
        positivity
    linarith
  exact _root_.div_pos hsum_pos hcard_pos

/-- For every partition `p`, the integral of `normPartitionPoly p` over `[0, 1]` is at most
`1 / 2`. -/
theorem integral_normPartitionPoly_le_half {n : ℕ} (p : Nat.Partition n) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [integral_normPartitionPoly_eq_sum_parts]
  have hcard_pos : (0 : ℝ) < (p.parts.card : ℝ) := Nat.cast_pos.mpr (card_parts_pos hn p)
  rw [div_le_iff₀ hcard_pos]
  have hsum_le : (p.parts.map fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹).sum ≤
      (p.parts.card : ℝ) * (1 / 2) := by
    have hle := Multiset.sum_le_card_nsmul (p.parts.map fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) (1 / 2)
      fun y hy ↦ by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hy
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (p.parts_pos hi)
        rw [one_div, inv_le_inv₀ (by linarith) (by norm_num)]
        linarith
    simpa [nsmul_eq_mul] using hle
  linarith

/-- For every non-trivial partition `p`, the integral of `normPartitionPoly p` over `[0, 1]` is
strictly less than `1 / 2`. -/
theorem integral_normPartitionPoly_lt_half_of_isNonTrivial {n : ℕ} {p : Nat.Partition n}
    (hp : IsNonTrivial p) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x < 1 / 2 := by
  obtain ⟨j, hj_mem, hj1⟩ := (isNonTrivial_iff p).mp hp
  have hn : 0 < n := (hj1.trans_le (p.le_of_mem_parts hj_mem)).trans_le' (by omega)
  have hcard_pos : (0 : ℝ) < (p.parts.card : ℝ) := Nat.cast_pos.mpr (card_parts_pos hn p)
  rw [integral_normPartitionPoly_eq_sum_parts, div_lt_iff₀ hcard_pos]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hj_mem
  rw [hs, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
  have hj_lt : ((j : ℝ) + 1)⁻¹ < 1 / 2 := by
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj1
    rw [one_div, inv_lt_inv₀ (by linarith) (by norm_num)]
    linarith
  have hs_le : (s.map fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹).sum ≤ (s.card : ℝ) * (1 / 2) := by
    have hle := Multiset.sum_le_card_nsmul (s.map fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) (1 / 2)
      fun y hy ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
        have ha1 : (1 : ℝ) ≤ (a : ℝ) :=
          Nat.one_le_cast.mpr (p.parts_pos (hs ▸ Multiset.mem_cons_of_mem ha))
        rw [one_div, inv_le_inv₀ (by linarith) (by norm_num)]
        linarith
    simpa [nsmul_eq_mul] using hle
  linarith

/-- For a partition `p` of a positive integer `n`, the integral of `normPartitionPoly p` over
`[0, 1]` equals `1 / 2` if and only if every part of `p` has size `1`. -/
theorem integral_normPartitionPoly_eq_half_iff {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x = 1 / 2 ↔ p.parts.count 1 = p.parts.card := by
  constructor
  · intro heq
    by_contra hne
    have hlt : p.parts.count 1 < p.parts.card :=
      lt_of_le_of_ne (Multiset.count_le_card 1 p.parts) hne
    have hp := (isNonTrivial_iff_count_one_lt_card p).mpr hlt
    exact (integral_normPartitionPoly_lt_half_of_isNonTrivial hp).ne heq
  · intro hcount
    have hfun : ∀ x : ℝ, (normPartitionPoly p).eval x = x :=
      normPartitionPoly_eval_eq_self_of_count_one_eq_card hn hcount
    simp_rw [hfun]
    simp [one_div]

/-! ### Integrals Under Partition Sum `⊕` -/

/-- Weighted average formula for the integral of `normPartitionPoly (oplus p q)` over `[0, 1]`. -/
theorem integral_normPartitionPoly_oplus {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : Nat.Partition m) (q : Nat.Partition n) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly (oplus p q)).eval x =
      (p.parts.card : ℝ) / ((p.parts.card : ℝ) + q.parts.card) *
          (∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x) +
        (q.parts.card : ℝ) / ((p.parts.card : ℝ) + q.parts.card) *
          (∫ x in (0 : ℝ)..1, (normPartitionPoly q).eval x) := by
  have hp_card : (p.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_parts_pos hm p).ne'
  have hq_card : (q.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_parts_pos hn q).ne'
  have hpq_card : (p.parts.card : ℝ) + (q.parts.card : ℝ) ≠ 0 := by
    have hpos : 0 < p.parts.card + q.parts.card := Nat.add_pos_left (card_parts_pos hm p) _
    exact_mod_cast hpos.ne'
  rw [integral_normPartitionPoly_eq_sum_parts, integral_normPartitionPoly_eq_sum_parts,
    integral_normPartitionPoly_eq_sum_parts]
  simp only [oplus_parts, Multiset.map_add, Multiset.sum_add, Multiset.card_add, Nat.cast_add]
  field_simp

/-- Doubling a partition via `oplus p p` preserves the integral of its normalized partition
polynomial. -/
theorem integral_normPartitionPoly_oplus_self {n : ℕ} (p : Nat.Partition n) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly (oplus p p)).eval x =
      ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [integral_normPartitionPoly_oplus hn hn p p]
  have hp_card : (p.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_parts_pos hn p).ne'
  field_simp

/-- The integral of the sum `oplus p q` of two partitions of equal length equals the average of
their individual integrals. -/
theorem integral_normPartitionPoly_oplus_of_card_eq {m n : ℕ}
    (p : Nat.Partition m) (q : Nat.Partition n) (hcard : p.parts.card = q.parts.card) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly (oplus p q)).eval x =
      1 / 2 * ((∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x) +
        ∫ x in (0 : ℝ)..1, (normPartitionPoly q).eval x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hq0 : q.parts.card = 0 := by simpa using hcard.symm
    obtain rfl : n = 0 := (card_parts_eq_zero_iff q).mp hq0
    simp
  have hq_pos : 0 < q.parts.card := hcard ▸ card_parts_pos hm p
  have hn : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'
    simp at hq_pos
  rw [integral_normPartitionPoly_oplus hm hn p q, hcard]
  have hq_card : (q.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  field_simp
  ring

/-! ### Endpoint Sequences, Binary Search, and Density in `[0, 1/2]` -/

/-- The family of non-trivial partitions $\langle 1^1, (s+2)^{s+1} \rangle$ of
`1 + (s + 1) * (s + 2)` whose normalized integrals converge to `0` as `s → ∞`. -/
def alphaSeq (s : ℕ) : Nat.Partition (1 + (s + 1) * (s + 2)) where
  parts := 1 ::ₘ Multiset.replicate (s + 1) (s + 2)
  parts_pos hi := by
    rcases Multiset.mem_cons.mp hi with rfl | hi'
    · omega
    · rw [(Multiset.mem_replicate.mp hi').2]
      omega
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]

/-- Definitional unfolding of `Papers.arxiv_2108_00943.alphaSeq`. -/
theorem alphaSeq_def (s : ℕ) :
    alphaSeq s =
      ⟨1 ::ₘ Multiset.replicate (s + 1) (s + 2),
        fun hi ↦ by
          rcases Multiset.mem_cons.mp hi with rfl | hi'
          · omega
          · rw [(Multiset.mem_replicate.mp hi').2]; omega,
        by rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]⟩ :=
  rfl

/-- The multiset of parts of `alphaSeq s`. -/
@[simp, grind =]
theorem alphaSeq_parts (s : ℕ) :
    (alphaSeq s).parts = 1 ::ₘ Multiset.replicate (s + 1) (s + 2) :=
  rfl

/-- Every `alphaSeq s` is a non-trivial partition. -/
theorem alphaSeq_isNonTrivial (s : ℕ) : IsNonTrivial (alphaSeq s) := by
  refine ⟨s + 2, ?_, by omega⟩
  rw [alphaSeq_parts, Multiset.mem_cons]
  exact Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)

/-- The length of `alphaSeq s` is `s + 2`. -/
@[grind =]
theorem card_alphaSeq (s : ℕ) : (alphaSeq s).parts.card = s + 2 := by
  rw [alphaSeq_parts, Multiset.card_cons, Multiset.card_replicate]

/-- Closed-form integral of `normPartitionPoly (alphaSeq s)` over `[0, 1]`. -/
theorem integral_alphaSeq (s : ℕ) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly (alphaSeq s)).eval x =
      1 / ((s : ℝ) + 2) * (1 / 2 + ((s : ℝ) + 1) / ((s : ℝ) + 3)) := by
  rw [integral_normPartitionPoly_eq_sum_parts, alphaSeq_parts, Multiset.map_cons,
    Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
    Multiset.card_cons, Multiset.card_replicate]
  push_cast
  have h2 : (s : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (s : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- The normalized integrals of `alphaSeq s` converge to `0` as `s → ∞`. -/
theorem tendsto_integral_alphaSeq :
    Filter.Tendsto (fun s ↦ ∫ x in (0 : ℝ)..1, (normPartitionPoly (alphaSeq s)).eval x)
      Filter.atTop (nhds 0) := by
  simp_rw [integral_alphaSeq]
  have hinv : Filter.Tendsto (fun s : ℕ ↦ (1 : ℝ) / ((s : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hratio :
      Filter.Tendsto (fun s : ℕ ↦ ((s : ℝ) + 1) / ((s : ℝ) + 3)) Filter.atTop (nhds 1) := by
    have heq : ∀ s : ℕ, ((s : ℝ) + 1) / ((s : ℝ) + 3) = 1 - 2 / ((s : ℝ) + 3) := fun s ↦ by
      have h3 : (s : ℝ) + 3 ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [heq]
    have h2 : Filter.Tendsto (fun s : ℕ ↦ (2 : ℝ) / ((s : ℝ) + 3)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h2
  have hmul : Filter.Tendsto
      (fun s : ℕ ↦ (1 : ℝ) / ((s : ℝ) + 2) * (1 / 2 + ((s : ℝ) + 1) / ((s : ℝ) + 3)))
      Filter.atTop (nhds (0 * (1 / 2 + 1))) :=
    hinv.mul (tendsto_const_nhds.add hratio)
  simpa using hmul

/-- The family of non-trivial partitions $\langle 1^{s+1}, (s+2)^1 \rangle$ of `(s + 1) + (s + 2)`
whose normalized integrals converge to `1 / 2` as `s → ∞`. -/
def betaSeq (s : ℕ) : Nat.Partition ((s + 1) + (s + 2)) where
  parts := (s + 2) ::ₘ Multiset.replicate (s + 1) 1
  parts_pos hi := by
    rcases Multiset.mem_cons.mp hi with rfl | hi'
    · omega
    · rw [(Multiset.mem_replicate.mp hi').2]
      omega
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one, add_comm]

/-- Definitional unfolding of `Papers.arxiv_2108_00943.betaSeq`. -/
theorem betaSeq_def (s : ℕ) :
    betaSeq s =
      ⟨(s + 2) ::ₘ Multiset.replicate (s + 1) 1,
        fun hi ↦ by
          rcases Multiset.mem_cons.mp hi with rfl | hi'
          · omega
          · rw [(Multiset.mem_replicate.mp hi').2]; omega,
        by rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one, add_comm]⟩ :=
  rfl

/-- The multiset of parts of `betaSeq s`. -/
@[simp, grind =]
theorem betaSeq_parts (s : ℕ) :
    (betaSeq s).parts = (s + 2) ::ₘ Multiset.replicate (s + 1) 1 :=
  rfl

/-- Every `betaSeq s` is a non-trivial partition. -/
theorem betaSeq_isNonTrivial (s : ℕ) : IsNonTrivial (betaSeq s) := by
  refine ⟨s + 2, ?_, by omega⟩
  rw [betaSeq_parts]
  exact Multiset.mem_cons_self _ _

/-- The length of `betaSeq s` is `s + 2`. -/
@[grind =]
theorem card_betaSeq (s : ℕ) : (betaSeq s).parts.card = s + 2 := by
  rw [betaSeq_parts, Multiset.card_cons, Multiset.card_replicate]

/-- Closed-form integral of `normPartitionPoly (betaSeq s)` over `[0, 1]`. -/
theorem integral_betaSeq (s : ℕ) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly (betaSeq s)).eval x =
      1 / ((s : ℝ) + 2) * (((s : ℝ) + 1) / 2 + 1 / ((s : ℝ) + 3)) := by
  rw [integral_normPartitionPoly_eq_sum_parts, betaSeq_parts, Multiset.map_cons,
    Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
    Multiset.card_cons, Multiset.card_replicate]
  push_cast
  have h2 : (s : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (s : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- The normalized integrals of `betaSeq s` converge to `1 / 2` as `s → ∞`. -/
theorem tendsto_integral_betaSeq :
    Filter.Tendsto (fun s ↦ ∫ x in (0 : ℝ)..1, (normPartitionPoly (betaSeq s)).eval x)
      Filter.atTop (nhds (1 / 2)) := by
  have heq : ∀ s : ℕ, ∫ x in (0 : ℝ)..1, (normPartitionPoly (betaSeq s)).eval x =
      ((s : ℝ) + 1) / (2 * ((s : ℝ) + 2)) + 1 / (((s : ℝ) + 2) * ((s : ℝ) + 3)) := fun s ↦ by
    rw [integral_betaSeq]
    have h2 : (s : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (s : ℝ) + 3 ≠ 0 := by positivity
    field_simp
  simp_rw [heq]
  have hleft : Filter.Tendsto (fun s : ℕ ↦ ((s : ℝ) + 1) / (2 * ((s : ℝ) + 2)))
      Filter.atTop (nhds (1 / 2)) := by
    have hsplit : ∀ s : ℕ, ((s : ℝ) + 1) / (2 * ((s : ℝ) + 2)) =
        1 / 2 - 1 / (2 * ((s : ℝ) + 2)) := fun s ↦ by
      have h2 : (s : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [hsplit]
    have hzero : Filter.Tendsto (fun s : ℕ ↦ (1 : ℝ) / (2 * ((s : ℝ) + 2)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop |>.const_mul_atTop
          (by norm_num))
    simpa using tendsto_const_nhds.sub hzero
  have hright : Filter.Tendsto (fun s : ℕ ↦ (1 : ℝ) / (((s : ℝ) + 2) * ((s : ℝ) + 3)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
        (Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop))
  simpa using hleft.add hright

private noncomputable def bisectStep (c : ℝ)
    (pair : (Σ k : ℕ, Nat.Partition k) × (Σ k : ℕ, Nat.Partition k)) :
    (Σ k : ℕ, Nat.Partition k) × (Σ k : ℕ, Nat.Partition k) :=
  if c < ∫ x in (0 : ℝ)..1, (normPartitionPoly (oplus pair.1.2 pair.2.2)).eval x then
    (⟨pair.1.1 + pair.1.1, oplus pair.1.2 pair.1.2⟩,
     ⟨pair.1.1 + pair.2.1, oplus pair.1.2 pair.2.2⟩)
  else
    (⟨pair.1.1 + pair.2.1, oplus pair.1.2 pair.2.2⟩,
     ⟨pair.2.1 + pair.2.1, oplus pair.2.2 pair.2.2⟩)

private noncomputable def bisectPair (c : ℝ)
    (α₀ β₀ : Σ k : ℕ, Nat.Partition k) :
    ℕ → (Σ k : ℕ, Nat.Partition k) × (Σ k : ℕ, Nat.Partition k)
  | 0 => (α₀, β₀)
  | s + 1 => bisectStep c (bisectPair c α₀ β₀ s)

private noncomputable def bisectMid (c : ℝ)
    (α₀ β₀ : Σ k : ℕ, Nat.Partition k) (s : ℕ) :
    Σ k : ℕ, Nat.Partition k :=
  let pair := bisectPair c α₀ β₀ s
  ⟨pair.1.1 + pair.2.1, oplus pair.1.2 pair.2.2⟩

private theorem bisectStep_eq_left (c : ℝ)
    {pair : (Σ k : ℕ, Nat.Partition k) × (Σ k : ℕ, Nat.Partition k)}
    (hlt : c < ∫ x in (0 : ℝ)..1, (normPartitionPoly (oplus pair.1.2 pair.2.2)).eval x) :
    bisectStep c pair =
      (⟨pair.1.1 + pair.1.1, oplus pair.1.2 pair.1.2⟩,
       ⟨pair.1.1 + pair.2.1, oplus pair.1.2 pair.2.2⟩) := by
  simp [bisectStep, hlt]

private theorem bisectStep_eq_right (c : ℝ)
    {pair : (Σ k : ℕ, Nat.Partition k) × (Σ k : ℕ, Nat.Partition k)}
    (hle : ¬ c < ∫ x in (0 : ℝ)..1, (normPartitionPoly (oplus pair.1.2 pair.2.2)).eval x) :
    bisectStep c pair =
      (⟨pair.1.1 + pair.2.1, oplus pair.1.2 pair.2.2⟩,
       ⟨pair.2.1 + pair.2.1, oplus pair.2.2 pair.2.2⟩) := by
  simp [bisectStep, hle]

private theorem bisectStep_card (c : ℝ)
    {pair : (Σ k : ℕ, Nat.Partition k) × (Σ k : ℕ, Nat.Partition k)}
    (hcard : pair.1.2.parts.card = pair.2.2.parts.card) :
    (bisectStep c pair).1.2.parts.card = (bisectStep c pair).2.2.parts.card := by
  by_cases hlt : c < ∫ x in (0 : ℝ)..1, (normPartitionPoly (oplus pair.1.2 pair.2.2)).eval x
  · rw [bisectStep_eq_left c hlt]
    simp [hcard]
  · rw [bisectStep_eq_right c hlt]
    simp [hcard]

private theorem bisectPair_card (c : ℝ) (α₀ β₀ : Σ k : ℕ, Nat.Partition k)
    (hcard : α₀.2.parts.card = β₀.2.parts.card) (s : ℕ) :
    (bisectPair c α₀ β₀ s).1.2.parts.card = (bisectPair c α₀ β₀ s).2.2.parts.card := by
  induction s with
  | zero => exact hcard
  | succ s ih => exact bisectStep_card c ih

private theorem bisectMid_pos (c : ℝ) (α₀ β₀ : Σ k : ℕ, Nat.Partition k)
    (hα0 : 0 < α₀.1) (hβ0 : 0 < β₀.1) (s : ℕ) :
    0 < (bisectMid c α₀ β₀ s).1 := by
  have haux : ∀ r, 0 < (bisectPair c α₀ β₀ r).1.1 ∧ 0 < (bisectPair c α₀ β₀ r).2.1 := by
    intro r
    induction r with
    | zero => exact ⟨hα0, hβ0⟩
    | succ r ih =>
      dsimp [bisectPair]
      by_cases hlt : c < ∫ x in (0 : ℝ)..1,
          (normPartitionPoly
            (oplus (bisectPair c α₀ β₀ r).1.2 (bisectPair c α₀ β₀ r).2.2)).eval x
      · rw [bisectStep_eq_left c hlt]
        exact ⟨Nat.add_pos_left ih.1 _, Nat.add_pos_left ih.1 _⟩
      · rw [bisectStep_eq_right c hlt]
        exact ⟨Nat.add_pos_left ih.1 _, Nat.add_pos_left ih.2 _⟩
  exact Nat.add_pos_left (haux s).1 _

private theorem bisectMid_isNonTrivial (c : ℝ) (α₀ β₀ : Σ k : ℕ, Nat.Partition k)
    (hnt : IsNonTrivial α₀.2 ∨ IsNonTrivial β₀.2) (s : ℕ) :
    IsNonTrivial (bisectMid c α₀ β₀ s).2 := by
  have haux : ∀ r, IsNonTrivial (bisectPair c α₀ β₀ r).1.2 ∨
      IsNonTrivial (bisectPair c α₀ β₀ r).2.2 := by
    intro r
    induction r with
    | zero => exact hnt
    | succ r ih =>
      dsimp [bisectPair]
      by_cases hlt : c < ∫ x in (0 : ℝ)..1,
          (normPartitionPoly
            (oplus (bisectPair c α₀ β₀ r).1.2 (bisectPair c α₀ β₀ r).2.2)).eval x
      · rw [bisectStep_eq_left c hlt]
        rcases ih with h1 | h2
        · exact Or.inl (isNonTrivial_oplus_left h1)
        · exact Or.inr (isNonTrivial_oplus_right h2)
      · rw [bisectStep_eq_right c hlt]
        rcases ih with h1 | h2
        · exact Or.inl (isNonTrivial_oplus_left h1)
        · exact Or.inr (isNonTrivial_oplus_right h2)
  dsimp [bisectMid]
  rw [isNonTrivial_oplus_iff]
  exact haux s

private theorem bisectStep_bounds {c d : ℝ}
    {pair : (Σ k : ℕ, Nat.Partition k) × (Σ k : ℕ, Nat.Partition k)}
    (hcard : pair.1.2.parts.card = pair.2.2.parts.card)
    (hl : ∫ x in (0 : ℝ)..1, (normPartitionPoly pair.1.2).eval x ≤ c)
    (hr : c ≤ ∫ x in (0 : ℝ)..1, (normPartitionPoly pair.2.2).eval x)
    (hgap : (∫ x in (0 : ℝ)..1, (normPartitionPoly pair.2.2).eval x) -
        (∫ x in (0 : ℝ)..1, (normPartitionPoly pair.1.2).eval x) = d) :
    (∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectStep c pair).1.2).eval x) ≤ c ∧
      c ≤ (∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectStep c pair).2.2).eval x) ∧
      (∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectStep c pair).2.2).eval x) -
          (∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectStep c pair).1.2).eval x) = d / 2 := by
  have hmid : ∫ x in (0 : ℝ)..1, (normPartitionPoly (oplus pair.1.2 pair.2.2)).eval x =
      1 / 2 * ((∫ x in (0 : ℝ)..1, (normPartitionPoly pair.1.2).eval x) +
        ∫ x in (0 : ℝ)..1, (normPartitionPoly pair.2.2).eval x) :=
    integral_normPartitionPoly_oplus_of_card_eq _ _ hcard
  by_cases hlt : c < ∫ x in (0 : ℝ)..1, (normPartitionPoly (oplus pair.1.2 pair.2.2)).eval x
  · rw [bisectStep_eq_left c hlt]
    refine ⟨?_, hlt.le, ?_⟩
    · dsimp
      rw [integral_normPartitionPoly_oplus_self]
      exact hl
    · dsimp
      rw [integral_normPartitionPoly_oplus_self, hmid]
      linarith
  · rw [bisectStep_eq_right c hlt]
    refine ⟨le_of_not_gt hlt, ?_, ?_⟩
    · dsimp
      rw [integral_normPartitionPoly_oplus_self]
      exact hr
    · dsimp
      rw [integral_normPartitionPoly_oplus_self, hmid]
      linarith

private theorem bisectPair_bounds {c a b : ℝ} (α₀ β₀ : Σ k : ℕ, Nat.Partition k)
    (hcard : α₀.2.parts.card = β₀.2.parts.card)
    (ha : ∫ x in (0 : ℝ)..1, (normPartitionPoly α₀.2).eval x = a)
    (hb : ∫ x in (0 : ℝ)..1, (normPartitionPoly β₀.2).eval x = b)
    (hc : c ∈ Set.Ioo a b) (s : ℕ) :
    (∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectPair c α₀ β₀ s).1.2).eval x) ≤ c ∧
      c ≤ (∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectPair c α₀ β₀ s).2.2).eval x) ∧
      (∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectPair c α₀ β₀ s).2.2).eval x) -
          (∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectPair c α₀ β₀ s).1.2).eval x) =
        (b - a) / (2 : ℝ) ^ s := by
  induction s with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [bisectPair, ha] using hc.1.le
    · simpa [bisectPair, hb] using hc.2.le
    · simp [bisectPair, ha, hb]
  | succ s ih =>
    rcases ih with ⟨ih_l, ih_r, ih_gap⟩
    have hstep := bisectStep_bounds (bisectPair_card c α₀ β₀ hcard s) ih_l ih_r ih_gap
    refine ⟨hstep.1, hstep.2.1, ?_⟩
    rw [bisectPair, hstep.2.2, pow_succ]
    ring

/-- Binary-search construction: given two equal-length partitions `p` and `q` with integrals
`0 < a < b < 1 / 2`, every `c ∈ (a, b)` is the limit of normalized partition polynomial integrals
along a sequence of non-trivial positive-size partitions formed recursively via `oplus`. -/
theorem exists_seq_tendsto_integral_of_lt {m n : ℕ}
    (p : Nat.Partition m) (q : Nat.Partition n) (hcard : p.parts.card = q.parts.card)
    {a b c : ℝ} (ha : ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x = a)
    (hb : ∫ x in (0 : ℝ)..1, (normPartitionPoly q).eval x = b)
    (ha0 : 0 < a) (hab : a < b) (hb_half : b < 1 / 2) (hc : c ∈ Set.Ioo a b) :
    ∃ δ : ℕ → Σ k : ℕ, Nat.Partition k,
      (∀ s, 0 < (δ s).1) ∧
      (∀ s, IsNonTrivial (δ s).2) ∧
      Filter.Tendsto (fun s ↦ ∫ x in (0 : ℝ)..1, (normPartitionPoly (δ s).2).eval x)
        Filter.atTop (nhds c) := by
  have hm : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    simp [normPartitionPoly_zero] at ha
    linarith
  have hn : 0 < n := by
    by_contra hn0
    have hn' : n = 0 := by omega
    subst hn'
    have hq0 : q.parts.card = 0 := by simp
    have hpcard := (card_parts_eq_zero_iff p).mp (hcard.trans hq0)
    omega
  have hp_nt : IsNonTrivial p := by
    rw [isNonTrivial_iff_count_one_lt_card]
    refine lt_of_le_of_ne (Multiset.count_le_card 1 p.parts) fun heq ↦ ?_
    have hhalf := (integral_normPartitionPoly_eq_half_iff hm p).mpr heq
    linarith
  refine ⟨fun s ↦ bisectMid c ⟨m, p⟩ ⟨n, q⟩ s,
    bisectMid_pos c ⟨m, p⟩ ⟨n, q⟩ hm hn,
    bisectMid_isNonTrivial c ⟨m, p⟩ ⟨n, q⟩ (Or.inl hp_nt), ?_⟩
  have hmid_eq : ∀ s : ℕ,
      ∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectMid c ⟨m, p⟩ ⟨n, q⟩ s).2).eval x =
        1 / 2 *
          ((∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectPair c ⟨m, p⟩ ⟨n, q⟩ s).1.2).eval x) +
           ∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectPair c ⟨m, p⟩ ⟨n, q⟩ s).2.2).eval x) :=
    fun s ↦ integral_normPartitionPoly_oplus_of_card_eq _ _
      (bisectPair_card c ⟨m, p⟩ ⟨n, q⟩ hcard s)
  have hbound : ∀ s : ℕ,
      c - (b - a) * (1 / 2 : ℝ) ^ s ≤
          ∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectMid c ⟨m, p⟩ ⟨n, q⟩ s).2).eval x ∧
        ∫ x in (0 : ℝ)..1, (normPartitionPoly (bisectMid c ⟨m, p⟩ ⟨n, q⟩ s).2).eval x ≤
          c + (b - a) * (1 / 2 : ℝ) ^ s := by
    intro s
    obtain ⟨hl, hr, hgap⟩ := bisectPair_bounds ⟨m, p⟩ ⟨n, q⟩ hcard ha hb hc s
    rw [hmid_eq s]
    have hpow : (b - a) / (2 : ℝ) ^ s = (b - a) * (1 / 2 : ℝ) ^ s := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hpow] at hgap
    constructor <;> linarith
  have hhalf_tend : Filter.Tendsto (fun s : ℕ ↦ (1 / 2 : ℝ) ^ s) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlow : Filter.Tendsto (fun s : ℕ ↦ c - (b - a) * (1 / 2 : ℝ) ^ s)
      Filter.atTop (nhds c) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hhalf_tend)
  have hhigh : Filter.Tendsto (fun s : ℕ ↦ c + (b - a) * (1 / 2 : ℝ) ^ s)
      Filter.atTop (nhds c) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hhalf_tend)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun s ↦ (hbound s).1) (fun s ↦ (hbound s).2)

/-- The set of integrals over `[0, 1]` of normalized partition polynomials of non-trivial
partitions is dense in `[0, 1 / 2]`. -/
theorem closure_range_integral_normPartitionPoly_nonTrivial :
    closure {y : ℝ | ∃ (n : ℕ) (p : Nat.Partition n), IsNonTrivial p ∧
        ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x = y} = Set.Icc (0 : ℝ) (1 / 2) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_Icc
    rintro y ⟨n, p, hp, rfl⟩
    have hn : 0 < n := by
      by_contra h0
      have h0' : n = 0 := by omega
      subst h0'
      exact not_isNonTrivial_zero p hp
    exact ⟨(integral_normPartitionPoly_pos hn p).le, integral_normPartitionPoly_le_half p⟩
  · intro c hc
    rcases hc.1.eq_or_lt with rfl | hc0
    · exact mem_closure_of_tendsto tendsto_integral_alphaSeq <|
        Filter.Eventually.of_forall fun s ↦ ⟨_, alphaSeq s, alphaSeq_isNonTrivial s, rfl⟩
    rcases hc.2.eq_or_lt with rfl | hc_half
    · exact mem_closure_of_tendsto tendsto_integral_betaSeq <|
        Filter.Eventually.of_forall fun s ↦ ⟨_, betaSeq s, betaSeq_isNonTrivial s, rfl⟩
    have hα : ∀ᶠ s in Filter.atTop,
        ∫ x in (0 : ℝ)..1, (normPartitionPoly (alphaSeq s)).eval x < c :=
      tendsto_integral_alphaSeq.eventually (gt_mem_nhds hc0)
    have hβ : ∀ᶠ s in Filter.atTop,
        c < ∫ x in (0 : ℝ)..1, (normPartitionPoly (betaSeq s)).eval x :=
      tendsto_integral_betaSeq.eventually (lt_mem_nhds hc_half)
    obtain ⟨s, hsα, hsβ⟩ := (hα.and hβ).exists
    have hα_pos : 0 < ∫ x in (0 : ℝ)..1, (normPartitionPoly (alphaSeq s)).eval x :=
      integral_normPartitionPoly_pos (by omega) (alphaSeq s)
    have hβ_lt : ∫ x in (0 : ℝ)..1, (normPartitionPoly (betaSeq s)).eval x < 1 / 2 :=
      integral_normPartitionPoly_lt_half_of_isNonTrivial (betaSeq_isNonTrivial s)
    have hcard : (alphaSeq s).parts.card = (betaSeq s).parts.card := by
      rw [card_alphaSeq, card_betaSeq]
    obtain ⟨δ, _, hδ_nt, hδ_tend⟩ := exists_seq_tendsto_integral_of_lt
      (alphaSeq s) (betaSeq s) hcard rfl rfl hα_pos (hsα.trans hsβ) hβ_lt ⟨hsα, hsβ⟩
    exact mem_closure_of_tendsto hδ_tend <|
      Filter.Eventually.of_forall fun k ↦ ⟨(δ k).1, (δ k).2, hδ_nt k, rfl⟩

/-- The set of integrals over `[0, 1]` of normalized partition polynomials of positive-size
partitions is dense in `[0, 1 / 2]`. -/
theorem closure_range_integral_normPartitionPoly :
    closure {y : ℝ | ∃ (n : ℕ) (_ : 0 < n) (p : Nat.Partition n),
        ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x = y} = Set.Icc (0 : ℝ) (1 / 2) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_Icc
    rintro y ⟨n, hn, p, rfl⟩
    exact ⟨(integral_normPartitionPoly_pos hn p).le, integral_normPartitionPoly_le_half p⟩
  · rw [← closure_range_integral_normPartitionPoly_nonTrivial]
    refine closure_mono ?_
    rintro y ⟨n, p, hp, rfl⟩
    have hn : 0 < n := by
      by_contra h0
      have h0' : n = 0 := by omega
      subst h0'
      exact not_isNonTrivial_zero p hp
    exact ⟨n, hn, p, rfl⟩

end Papers.arxiv_2108_00943
