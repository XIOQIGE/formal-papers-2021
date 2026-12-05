module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import TauCeti.Analysis.Normed.Module.Bases.Reflexive
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

/-!
# Summing Schauder Basis of $c_0 = C_0(\mathbb{N}, \mathbb{R})$

This module constructs the classical summing Schauder basis $(s_n)_{n \in \mathbb{N}}$ of
$c_0 = C_0(\mathbb{N}, \mathbb{R})$, where $s_n = \sum_{k \le n} e_k$ and the biorthogonal
coordinate functionals are $x \mapsto x_n - x_{n+1}$, together with its prefix-sum, block-sum,
and alternating-series norm identities and proofs that it is neither shrinking nor boundedly
complete.

## Main declarations

* `Papers.«arxiv-2104.06497».not_isShrinking_of_forall_apply_eq_one`: general non-shrinking
  criterion for a unit-ball Schauder basis admitting a functional evaluating to `1` on every basis
  vector.
* `Papers.«arxiv-2104.06497».c0SummingVec`, `Papers.«arxiv-2104.06497».c0SummingBasis`:
  the normalized summing vectors $s_n = \sum_{k \le n} e_k$ and summing Schauder basis of
  $C_0(\mathbb{N}, \mathbb{R})$.
* `Papers.«arxiv-2104.06497».norm_sum_range_smul_c0SummingBasis`,
  `Papers.«arxiv-2104.06497».norm_sum_range_smul_c0SummingBasis_le_iff`,
  `Papers.«arxiv-2104.06497».norm_sum_Ico_smul_c0SummingBasis_le_one`,
  `Papers.«arxiv-2104.06497».norm_sum_range_neg_one_pow_smul_c0SummingBasis_le_one`,
  `Papers.«arxiv-2104.06497».norm_sum_Ico_neg_one_pow_smul_c0SummingBasis_eq_one`:
  prefix-sum, block-sum, and alternating-series norm identities for `c0SummingBasis`.
* `Papers.«arxiv-2104.06497».not_isShrinking_c0SummingBasis`,
  `Papers.«arxiv-2104.06497».not_isBoundedlyComplete_c0SummingBasis`:
  failure of shrinkingness and bounded completeness for `c0SummingBasis`.

## Source correspondence

* `arXiv:2104.06497v1`, Section 2.2 (lines 250–257): summing basis of $c_0$.
* `arXiv:2104.06497v1`, Section 3, Example 3.2(2) (lines 396–403): normalized summing basis of
  $c_0$ (`norm_c0SummingVec`, `not_isShrinking_c0SummingBasis`).
* `arXiv:2104.06497v1`, Section 4, Example 4.2(2) (lines 480, 486–501): prefix and block norm
  estimates for the summing basis of $c_0$ (`norm_sum_Ico_smul_c0SummingBasis_le_one`,
  `norm_sum_range_neg_one_pow_smul_c0SummingBasis_le_one`,
  `norm_sum_Ico_neg_one_pow_smul_c0SummingBasis_eq_one`, `not_isBoundedlyComplete_c0SummingBasis`).
-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal ZeroAtInfty

/-! ### Telescoping, alternating-sum, and non-shrinking helpers -/

/-- Telescoping identity $\sum_{i=k}^{N-1} (f(i) - f(i + 1)) = f(k) - f(N)$ for `k ≤ N`. -/
theorem sum_Ico_sub_succ (f : ℕ → ℝ) {k N : ℕ} (hk : k ≤ N) :
    ∑ i ∈ Finset.Ico k N, (f i - f (i + 1)) = f k - f N := by
  induction N with
  | zero => rw [Nat.le_zero.1 hk, Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Finset.Ico_self, Finset.sum_empty, sub_self]
    · rw [Finset.sum_Ico_succ_top (Nat.le_of_lt_succ hlt), ih (Nat.le_of_lt_succ hlt)]; ring

/-- Expresses an interval sum $\sum_{i \in [p, q)} c_i$ as the difference of prefix sums. -/
theorem sum_Ico_eq_sum_range_sub (c : ℕ → ℝ) {p q : ℕ} (hpq : p ≤ q) :
    ∑ i ∈ Finset.Ico p q, c i = (∑ i ∈ Finset.range q, c i) - ∑ i ∈ Finset.range p, c i := by
  have h := sum_Ico_sub_succ (fun m ↦ -∑ i ∈ Finset.range m, c i) hpq
  have hterm (i : ℕ) :
      (-∑ j ∈ Finset.range i, c j) - (-∑ j ∈ Finset.range (i + 1), c j) = c i := by
    rw [Finset.sum_range_succ]; ring
  simp_rw [hterm] at h
  linarith

private lemma sum_range_neg_one_pow (d : ℕ) :
    ∑ j ∈ Finset.range d, (-1 : ℝ) ^ j = if d % 2 = 0 then 0 else 1 := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
      have hpow : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
      simp [hm0, hpow, show (2 * q + 1) % 2 = 1 by omega]
    · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
      have hpow : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      simp [hm1, hpow, show (2 * q + 1 + 1) % 2 = 0 by omega]

private lemma sum_Ico_neg_one_pow_add (k d : ℕ) :
    ∑ i ∈ Finset.Ico k (k + d), (-1 : ℝ) ^ i =
      (-1 : ℝ) ^ k * ∑ j ∈ Finset.range d, (-1 : ℝ) ^ j := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k m), ih,
      Finset.sum_range_succ, mul_add, ← pow_add]

private lemma abs_sum_Ico_neg_one_pow_le_one (k n : ℕ) :
    |∑ i ∈ Finset.Ico k n, (-1 : ℝ) ^ i| ≤ 1 := by
  rcases le_or_gt n k with hnk | hkn
  · rw [Finset.Ico_eq_empty (not_lt.2 hnk), Finset.sum_empty, abs_zero]; exact zero_le_one
  · rw [show n = k + (n - k) by omega, sum_Ico_neg_one_pow_add, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, sum_range_neg_one_pow]
    split_ifs <;> norm_num

private lemma abs_sum_Ico_neg_one_pow_odd (n m : ℕ) :
    |∑ i ∈ Finset.Ico n (n + 2 * m + 1), (-1 : ℝ) ^ i| = 1 := by
  rw [show n + 2 * m + 1 = n + (2 * m + 1) by omega, sum_Ico_neg_one_pow_add,
    sum_range_neg_one_pow, show (2 * m + 1) % 2 = 1 by omega]
  simp

/-- Any Schauder basis whose vectors lie in the unit ball and admit a continuous linear functional
evaluating to `1` on every basis vector cannot be shrinking. -/
theorem not_isShrinking_of_forall_apply_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : SchauderBasis ℝ E) (hb : ∀ n, ‖b n‖ ≤ 1)
    (f : StrongDual ℝ E) (hf : ∀ n, f (b n) = 1) : ¬ b.IsShrinking := by
  rw [b.isShrinking_iff]
  intro htop
  have hmem : f ∈ (Submodule.span ℝ (range b.coord)).topologicalClosure := by rw [htop]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨g, hg, hdist⟩ := hmem (1 / 2) (by norm_num)
  have hg_vanish : ∃ N : ℕ, ∀ k ≥ N, g (b k) = 0 := by
    refine Submodule.span_induction (p := fun φ _ ↦ ∃ N : ℕ, ∀ k ≥ N, φ (b k) = 0)
      ?mem ?zero ?add ?smul hg
    · rintro _ ⟨i, rfl⟩
      refine ⟨i + 1, fun k hk ↦ ?_⟩
      simp [b.ortho, show i ≠ k by omega]
    · exact ⟨0, fun _ _ ↦ rfl⟩
    · rintro φ₁ φ₂ _ _ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
      exact ⟨max N₁ N₂, fun k hk ↦ by
        simp [h₁ k ((le_max_left _ _).trans hk), h₂ k ((le_max_right _ _).trans hk)]⟩
    · rintro c φ _ ⟨N, hN⟩
      exact ⟨N, fun k hk ↦ by simp [hN k hk]⟩
  obtain ⟨N, hN⟩ := hg_vanish
  have hlow : (1 : ℝ) ≤ ‖f - g‖ := by
    calc (1 : ℝ)
        = ‖(f - g) (b N)‖ := by rw [_root_.sub_apply, hf N, hN N le_rfl, sub_zero, norm_one]
      _ ≤ ‖f - g‖ * ‖b N‖ := (f - g).le_opNorm (b N)
      _ ≤ ‖f - g‖ * 1 := mul_le_mul_of_nonneg_left (hb N) (norm_nonneg _)
      _ = ‖f - g‖ := mul_one _
  rw [dist_eq_norm] at hdist
  linarith

/-! ### Summing basis of `C₀(ℕ, ℝ)` -/

/-- The `n`-th summing vector $s_n = \sum_{k \le n} e_k$ in `C₀(ℕ, ℝ)`. -/
def c0SummingVec (n : ℕ) : C₀(ℕ, ℝ) :=
  ∑ k ∈ Finset.range (n + 1), ZeroAtInftyContinuousMap.single k (1 : ℝ)

/-- Definitional expansion of `c0SummingVec n` as a prefix sum of coordinate vectors. -/
theorem c0SummingVec_def (n : ℕ) :
    c0SummingVec n = ∑ k ∈ Finset.range (n + 1), ZeroAtInftyContinuousMap.single k (1 : ℝ) :=
  (rfl)

@[simp]
theorem c0SummingVec_apply (n k : ℕ) : c0SummingVec n k = if k ≤ n then 1 else 0 := by
  rw [c0SummingVec_def]
  simpa only [Finset.mem_range, Nat.lt_succ_iff] using
    ZeroAtInftyContinuousMap.sum_single_apply (fun _ : ℕ ↦ (1 : ℝ)) (Finset.range (n + 1)) k

/-- Every summing vector `c0SummingVec n` in `C₀(ℕ, ℝ)` has supremum norm `1`. -/
@[simp]
theorem norm_c0SummingVec (n : ℕ) : ‖c0SummingVec n‖ = 1 := by
  refine le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun k ↦ ?_) ?_
  · rw [c0SummingVec_apply]; split_ifs <;> simp
  · simpa [c0SummingVec_apply] using ZeroAtInftyContinuousMap.norm_coe_le_norm (c0SummingVec n) 0

private lemma sum_Ico_smul_c0SummingVec_apply (m n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.Ico m n, a i • c0SummingVec i) k = ∑ i ∈ Finset.Ico (max m k) n, a i := by
  rw [← ZeroAtInftyContinuousMap.evalCLM_apply ℝ k, map_sum]
  simp only [map_smul, ZeroAtInftyContinuousMap.evalCLM_apply, smul_eq_mul, c0SummingVec_apply,
    mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega

private lemma sum_range_smul_c0SummingVec_apply (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range n, a i • c0SummingVec i) k = ∑ i ∈ Finset.Ico k n, a i := by
  simpa only [Nat.Ico_zero_eq_range, Nat.zero_max] using sum_Ico_smul_c0SummingVec_apply 0 n a k

/-- The classical **summing Schauder basis** $(s_n)_{n \in \mathbb{N}}$ of `C₀(ℕ, ℝ)`, with
basis vectors $s_n = \sum_{k \le n} e_k$ and biorthogonal functionals $x \mapsto x_n - x_{n+1}$. -/
def c0SummingBasis : SchauderBasis ℝ C₀(ℕ, ℝ) where
  basis := c0SummingVec
  coord n := ZeroAtInftyContinuousMap.evalCLM ℝ n - ZeroAtInftyContinuousMap.evalCLM ℝ (n + 1)
  ortho i j := by
    simp only [_root_.sub_apply, ZeroAtInftyContinuousMap.evalCLM_apply, c0SummingVec_apply,
      Pi.single_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.le, Nat.succ_le_of_lt hij, hij.ne]
    · simp
    · simp [not_le.2 hji, not_le.2 (Nat.lt_succ_of_lt hji), hji.ne']
  expansion x := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    have hx0 : Tendsto (⇑x : ℕ → ℝ) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using x.tendsto_cofinite
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hx0 (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm']
    refine ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).2 fun k ↦ ?_).trans_lt
      (half_lt_self hε)
    have hcoord :
        (x - ∑ i ∈ Finset.range N,
          (ZeroAtInftyContinuousMap.evalCLM ℝ i x -
            ZeroAtInftyContinuousMap.evalCLM ℝ (i + 1) x) • c0SummingVec i) k =
          x (max k N) := by
      rw [← ZeroAtInftyContinuousMap.evalCLM_apply ℝ k, map_sub,
        ZeroAtInftyContinuousMap.evalCLM_apply, ZeroAtInftyContinuousMap.evalCLM_apply]
      simp only [ZeroAtInftyContinuousMap.evalCLM_apply, sum_range_smul_c0SummingVec_apply]
      rcases lt_or_ge k N with hkN | hNk
      · rw [sum_Ico_sub_succ (⇑x) hkN.le, max_eq_right hkN.le]; ring
      · rw [Finset.Ico_eq_empty (not_lt.2 hNk), Finset.sum_empty, sub_zero, max_eq_left hNk]
    rw [Function.comp_apply]
    simpa only [_root_.sub_apply, hcoord, ← dist_zero_right] using
      (hN₀ (max k N) (hN.trans (le_max_right k N))).le

@[simp]
theorem c0SummingBasis_apply (n : ℕ) : c0SummingBasis n = c0SummingVec n := (rfl)

/-- Functional formula for the `n`-th coordinate functional of `c0SummingBasis`. -/
theorem c0SummingBasis_coord (n : ℕ) :
    c0SummingBasis.coord n =
      ZeroAtInftyContinuousMap.evalCLM ℝ n - ZeroAtInftyContinuousMap.evalCLM ℝ (n + 1) :=
  (rfl)

@[simp]
theorem c0SummingBasis_coord_apply (n : ℕ) (x : C₀(ℕ, ℝ)) :
    c0SummingBasis.coord n x = x n - x (n + 1) := by
  rw [c0SummingBasis_coord, _root_.sub_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
    ZeroAtInftyContinuousMap.evalCLM_apply]

/-- Pointwise formula for a finite prefix expansion in `c0SummingBasis`. -/
theorem sum_range_smul_c0SummingBasis_apply (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range n, a i • c0SummingBasis i) k = ∑ i ∈ Finset.Ico k n, a i :=
  sum_range_smul_c0SummingVec_apply n a k

/-- Pointwise formula for a finite block sum in `c0SummingBasis`. -/
theorem sum_Ico_smul_c0SummingBasis_apply (m n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.Ico m n, a i • c0SummingBasis i) k = ∑ i ∈ Finset.Ico (max m k) n, a i :=
  sum_Ico_smul_c0SummingVec_apply m n a k

/-- Pointwise formula for the `N`-th basis projection of `c0SummingBasis` on `C₀(ℕ, ℝ)`. -/
theorem c0SummingBasis_proj_apply (N : ℕ) (x : C₀(ℕ, ℝ)) (k : ℕ) :
    c0SummingBasis.proj N x k = if k < N then x k - x N else 0 := by
  rw [SchauderBasis.proj_apply]
  simp only [c0SummingBasis_coord_apply, sum_range_smul_c0SummingBasis_apply]
  split_ifs with hkN
  · exact sum_Ico_sub_succ (⇑x) hkN.le
  · rw [Finset.Ico_eq_empty hkN, Finset.sum_empty]

/-- Norm formula for a finite prefix combination $\sum_{i < n} a_i s_i$ in `C₀(ℕ, ℝ)` as the
finite supremum of tail sums $\max_{k < n} |\sum_{k \le i < n} a_i|$. -/
theorem norm_sum_range_smul_c0SummingBasis (n : ℕ) (a : ℕ → ℝ) :
    ‖∑ i ∈ Finset.range n, a i • c0SummingBasis i‖ =
      (((Finset.range n).sup fun k ↦ ‖∑ i ∈ Finset.Ico k n, a i‖₊ : NNReal) : ℝ) := by
  have hzero : ∀ k ∉ Finset.range n, (∑ i ∈ Finset.range n, a i • c0SummingBasis i) k = 0 := by
    intro k hk
    rw [sum_range_smul_c0SummingBasis_apply,
      Finset.Ico_eq_empty (by simp only [Finset.mem_range, not_lt] at hk; exact not_lt.2 hk),
      Finset.sum_empty]
  rw [ZeroAtInftyContinuousMap.norm_eq_sup_of_forall_eq_zero hzero]
  exact congrArg NNReal.toReal
    (Finset.sup_congr rfl fun k _ ↦ by rw [sum_range_smul_c0SummingBasis_apply])

/-- Upper-bound characterization of `‖∑ i ∈ Finset.range n, a i • c0SummingBasis i‖ ≤ C` in
`C₀(ℕ, ℝ)` for `0 ≤ C`. -/
theorem norm_sum_range_smul_c0SummingBasis_le_iff {n : ℕ} {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    ‖∑ i ∈ Finset.range n, a i • c0SummingBasis i‖ ≤ C ↔
      ∀ k < n, |∑ i ∈ Finset.Ico k n, a i| ≤ C := by
  rw [ZeroAtInftyContinuousMap.norm_le hC]
  refine ⟨fun h k _ ↦ by simpa only [sum_range_smul_c0SummingBasis_apply,
    Real.norm_eq_abs] using h k,
    fun h k ↦ ?_⟩
  rw [sum_range_smul_c0SummingBasis_apply, Real.norm_eq_abs]
  rcases lt_or_ge k n with hkn | hnk
  · exact h k hkn
  · rw [Finset.Ico_eq_empty (not_lt.2 hnk), Finset.sum_empty, abs_zero]; exact hC

/-- If all initial partial sums $\sum_{i < n} a_i s_i$ in `C₀(ℕ, ℝ)` lie in the closed unit ball,
then every block sum $\sum_{m \le i < n} a_i s_i$ also has norm at most `1`. -/
theorem norm_sum_Ico_smul_c0SummingBasis_le_one {a : ℕ → ℝ}
    (ha : ∀ n, ‖∑ i ∈ Finset.range n, a i • c0SummingBasis i‖ ≤ 1) (m n : ℕ) :
    ‖∑ i ∈ Finset.Ico m n, a i • c0SummingBasis i‖ ≤ 1 := by
  refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun k ↦ ?_
  rw [sum_Ico_smul_c0SummingBasis_apply, ← sum_range_smul_c0SummingBasis_apply]
  exact (ZeroAtInftyContinuousMap.norm_coe_le_norm _ _).trans (ha n)

/-- Every prefix sum $\sum_{i < n} (-1)^i s_i$ of the summing basis of `C₀(ℕ, ℝ)` has norm at
most `1`. -/
theorem norm_sum_range_neg_one_pow_smul_c0SummingBasis_le_one (n : ℕ) :
    ‖∑ i ∈ Finset.range n, (-1 : ℝ) ^ i • c0SummingBasis i‖ ≤ 1 :=
  (norm_sum_range_smul_c0SummingBasis_le_iff zero_le_one).2 fun k _ ↦
    abs_sum_Ico_neg_one_pow_le_one k n

/-- Every odd-length alternating block $\sum_{i = n}^{n + 2m} (-1)^i s_i$ of the summing basis of
`C₀(ℕ, ℝ)` has norm `1`. -/
theorem norm_sum_Ico_neg_one_pow_smul_c0SummingBasis_eq_one (n m : ℕ) :
    ‖∑ i ∈ Finset.Ico n (n + 2 * m + 1), (-1 : ℝ) ^ i • c0SummingBasis i‖ = 1 := by
  refine le_antisymm
    (norm_sum_Ico_smul_c0SummingBasis_le_one norm_sum_range_neg_one_pow_smul_c0SummingBasis_le_one
      n (n + 2 * m + 1)) ?_
  have heval := ZeroAtInftyContinuousMap.norm_coe_le_norm
    (∑ i ∈ Finset.Ico n (n + 2 * m + 1), (-1 : ℝ) ^ i • c0SummingBasis i) n
  rwa [sum_Ico_smul_c0SummingBasis_apply, max_self, Real.norm_eq_abs,
    abs_sum_Ico_neg_one_pow_odd] at heval

/-- The summing basis of `C₀(ℕ, ℝ)` is **not** shrinking. -/
theorem not_isShrinking_c0SummingBasis : ¬ c0SummingBasis.IsShrinking :=
  not_isShrinking_of_forall_apply_eq_one c0SummingBasis (fun n ↦ (norm_c0SummingVec n).le)
    (ZeroAtInftyContinuousMap.evalCLM ℝ 0) fun n ↦ by simp

/-- The summing basis of `C₀(ℕ, ℝ)` is **not** boundedly complete, witnessed by the bounded
alternating series $\sum_{i=0}^\infty (-1)^i s_i$. -/
theorem not_isBoundedlyComplete_c0SummingBasis : ¬ c0SummingBasis.IsBoundedlyComplete := by
  rw [c0SummingBasis.isBoundedlyComplete_iff]
  intro hbc
  obtain ⟨x, hx⟩ := hbc (fun i ↦ (-1 : ℝ) ^ i) ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact norm_sum_range_neg_one_pow_smul_c0SummingBasis_le_one n⟩
  have hx0 : Tendsto (⇑x : ℕ → ℝ) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using x.tendsto_cofinite
  have hdiff : Tendsto (fun n ↦ x n - x (n + 1)) atTop (𝓝 0) := by
    simpa using hx0.sub (hx0.comp (tendsto_add_atTop_nat 1))
  have hnorm : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    have h1 := hdiff.norm
    rw [norm_zero] at h1
    exact h1.congr fun n ↦ by
      rw [← c0SummingBasis_coord_apply, hx n, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
        one_pow]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end

end Papers.arxiv_2104_06497
