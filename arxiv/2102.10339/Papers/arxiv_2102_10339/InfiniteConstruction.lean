module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "The Hilbert cube
   contains a minimal subshift of full mean dimension", arXiv:2102.10339,
   https://arxiv.org/abs/2102.10339. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Amenable.GromovMeanDimension
public import Papers.arxiv_2102_10339.Defs

import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Inductive Block Subshift Construction on $(([0, 1]^\mathbb{N})^\mathbb{Z}, \sigma)$

This module constructs the compatible product metrics and the inductive interval-block subshift
$(X, \sigma|_X)$ on $([0, 1]^\mathbb{N})^\mathbb{Z}$ underlying the infinite-alphabet
($D = +\infty$) case of Lei Jin and Yixiao Qiao, *The Hilbert cube contains a minimal subshift of
full mean dimension*, together with the infinite mean dimension of the ambient full shift
$(([0, 1]^\mathbb{N})^\mathbb{Z}, \sigma)$.

At step $t \to t + 1$, only prefix coordinates $r < t + 1$ at the $b_t$ block positions are
subdivided into $2^{t+1}$ equal closed subintervals while tail coordinates $r \ge t + 1$ remain
equal to $[0, 1]$, and $r_t$ copies of $B_t$ preserve at least an $\eta(0, k) > \eta(0) > 0$
fraction of full-unit columns across all $r \in \mathbb{N}$.

## Main declarations

- `Papers.«arxiv-2102.10339».meanDim_hilbertCubeShiftNat`,
  `Papers.«arxiv-2102.10339».mulAction_meanDim_hilbertCubeShiftNat`: infinite mean dimension of
  the full shift on $([0, 1]^\mathbb{N})^\mathbb{Z}$.
- `Papers.«arxiv-2102.10339».natAlphabetDist`,
  `Papers.«arxiv-2102.10339».natHilbertCubeDist`,
  `Papers.«arxiv-2102.10339».exists_window_natHilbertCubeDist_lt`,
  `Papers.«arxiv-2102.10339».isCompatibleMetric_natHilbertCubeDist`: compatible product metrics
  on $[0, 1]^\mathbb{N}$ and $([0, 1]^\mathbb{N})^\mathbb{Z}$.
- `Papers.«arxiv-2102.10339».natBlockLen`, `Papers.«arxiv-2102.10339».natRepeatCount`,
  `Papers.«arxiv-2102.10339».natStepInterval`, `Papers.«arxiv-2102.10339».natUnitIndices`,
  `Papers.«arxiv-2102.10339».natBlockSet`, `Papers.«arxiv-2102.10339».natZeroAlignedSet`,
  `Papers.«arxiv-2102.10339».natStepShiftSet`, `Papers.«arxiv-2102.10339».natLimitShiftSet`,
  `Papers.«arxiv-2102.10339».natLimitSubshift`,
  `Papers.«arxiv-2102.10339».natSubshiftHomeomorph`,
  `Papers.«arxiv-2102.10339».natSubshiftDist`,
  `Papers.«arxiv-2102.10339».isCompatibleMetric_natSubshiftDist`: inductive block subshift,
  restricted shift homeomorphism, and compatible subshift metric on
  $([0, 1]^\mathbb{N})^\mathbb{Z}$.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`Terminologies`, lines 86–97): `meanDim_hilbertCubeShiftNat`,
  `mulAction_meanDim_hilbertCubeShiftNat`.
- Section 1 (`Remark`, lines 70–74) and Section 3.1 (`Construction of (X, σ)`, lines 106–150,
  adapted to $[0, 1]^\mathbb{N}$): `natAlphabetDist`, `natHilbertCubeDist`,
  `isCompatibleMetric_natHilbertCubeDist`, `natBlockLen`, `natRepeatCount`, `natStepInterval`,
  `natUnitIndices`, `natUnitIndices_proportion_ge`, `natBlockSet`, `natZeroAlignedSet`,
  `natStepShiftSet`, `natLimitShiftSet`, `natSubshiftHomeomorph`, `natSubshiftDist`,
  `isCompatibleMetric_natSubshiftDist`.

## Formalization notes

See `Papers.«arxiv-2102.10339».Defs` regarding the finite-window threshold $\epsilon / 4$
(`exists_window_natHilbertCubeDist_lt`) in the two-sided product metric.
-/

@[expose] public section

namespace Papers.arxiv_2102_10339

open Filter Set Topology
open scoped BigOperators ENNReal

noncomputable section

/-! ### Full-shift mean dimension on $([0, 1]^\mathbb{N})^\mathbb{Z}$ -/

/-- The two-sided full shift on $([0, 1]^\mathbb{N})^\mathbb{Z}$ has infinite Gromov mean
dimension. -/
@[simp] theorem meanDim_hilbertCubeShiftNat : Dynamics.meanDim ⇑hilbertCubeShiftNat = ⊤ := by
  rw [hilbertCubeShiftNat_def, Dynamics.meanDim_twoSidedShift_nat_unitInterval]

/-- Open-cover `MulAction.meanDim` formulation for `hilbertCubeShiftNat`. -/
theorem mulAction_meanDim_hilbertCubeShiftNat :
    @MulAction.meanDim (Multiplicative ℤ) (ℤ → ℕ → unitInterval) _ _
      (Homeomorph.mulActionMultiplicativeInt hilbertCubeShiftNat) = ⊤ := by
  rw [← Dynamics.meanDim_homeomorph_eq_mulAction_meanDim hilbertCubeShiftNat,
    meanDim_hilbertCubeShiftNat]

/-! ### Compatible metrics on $[0, 1]^\mathbb{N}$ and $([0, 1]^\mathbb{N})^\mathbb{Z}$ -/

private lemma abs_coe_sub_coe_le_one' (u v : unitInterval) : |(u : ℝ) - (v : ℝ)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [u.2.1, v.2.2], by linarith [u.2.2, v.2.1]⟩

private lemma hasSum_one_div_two_pow_succ :
    HasSum (fun r : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (r + 1)) 1 := by
  have h := hasSum_geometric_two.mul_left ((1 : ℝ) / 2)
  have hc : (fun n : ℕ ↦ ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ n) =
      fun r : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (r + 1) := by ext r; rw [one_div_pow, pow_succ]; ring
  rwa [hc, show ((1 : ℝ) / 2) * 2 = 1 by norm_num] at h

private lemma sum_range_one_div_two_pow_succ (R : ℕ) :
    (∑ r ∈ Finset.range R, (1 : ℝ) / (2 : ℝ) ^ (r + 1)) = 1 - 1 / (2 : ℝ) ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    have : (2 : ℝ) ^ R ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring

private lemma sum_Icc_one_div_two_pow_natAbs' (L : ℕ) :
    (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℝ) / (2 : ℝ) ^ n.natAbs) = 3 - 2 / (2 : ℝ) ^ L := by
  induction L with
  | zero => simp; norm_num
  | succ L ih =>
    have hs : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) =
        insert (-((L + 1 : ℕ) : ℤ)) (insert ((L + 1 : ℕ) : ℤ) (Finset.Icc (-(L : ℤ)) (L : ℤ))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, pow_succ]
    have : (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp; ring

private lemma tsum_le_sum_add_rem {ι : Type*} {g w : ι → ℝ} {C : ℝ}
    (hg_sum : Summable g) (hw : HasSum w C) (hgw : ∀ i, g i ≤ w i) (S : Finset ι) :
    (∑' i, g i) ≤ (∑ i ∈ S, g i) + (C - ∑ i ∈ S, w i) := by
  classical
  let f : ι → ℝ := fun i ↦ if i ∈ S then g i - w i else 0
  have hf₀ : HasSum f (∑ i ∈ S, f i) := hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
  have hsf : (∑ i ∈ S, f i) = ∑ i ∈ S, (g i - w i) := Finset.sum_congr rfl fun _ h ↦ ite_eq_left h
  have hwf : HasSum (fun i ↦ w i + f i) (C + ∑ i ∈ S, (g i - w i)) := hw.add (hsf ▸ hf₀)
  have hle : (∑' i, g i) ≤ C + ∑ i ∈ S, (g i - w i) := by
    rw [← hwf.tsum_eq]
    refine hg_sum.tsum_le_tsum (fun i ↦ ?_) hwf.summable
    by_cases hi : i ∈ S
    · linarith [show f i = g i - w i from ite_eq_left hi]
    · linarith [show f i = 0 from ite_eq_right hi, hgw i]
  linarith [Finset.sum_sub_distrib (s := S) (f := g) (g := w)]

/-- Compatible product metric $d_{\mathbb{N}}(u, v) = \sum_{r = 0}^{\infty} |u_r - v_r| / 2^{r + 1}$
on $[0, 1]^\mathbb{N}$. -/
def natAlphabetDist (u v : ℕ → unitInterval) : ℝ :=
  ∑' r : ℕ, |(u r : ℝ) - (v r : ℝ)| / (2 : ℝ) ^ (r + 1)
/-- Definitional formula for `natAlphabetDist`. -/
theorem natAlphabetDist_def (u v : ℕ → unitInterval) :
    natAlphabetDist u v = ∑' r : ℕ, |(u r : ℝ) - (v r : ℝ)| / (2 : ℝ) ^ (r + 1) := rfl

/-- Summability of the coordinate-difference series defining `natAlphabetDist u v`. -/
theorem summable_natAlphabetDist_term (u v : ℕ → unitInterval) :
    Summable fun r : ℕ ↦ |(u r : ℝ) - (v r : ℝ)| / (2 : ℝ) ^ (r + 1) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun r ↦ div_le_div_of_nonneg_right (abs_coe_sub_coe_le_one' (u r) (v r)) (by positivity))
    hasSum_one_div_two_pow_succ.summable

/-- `natAlphabetDist` is nonnegative. -/
theorem natAlphabetDist_nonneg (u v : ℕ → unitInterval) : 0 ≤ natAlphabetDist u v :=
  tsum_nonneg fun _ ↦ by positivity

/-- `natAlphabetDist` is bounded above by $1$. -/
theorem natAlphabetDist_le_one (u v : ℕ → unitInterval) : natAlphabetDist u v ≤ 1 := by
  rw [natAlphabetDist_def, ← hasSum_one_div_two_pow_succ.tsum_eq]
  exact (summable_natAlphabetDist_term u v).tsum_le_tsum
    (fun r ↦ div_le_div_of_nonneg_right (abs_coe_sub_coe_le_one' (u r) (v r)) (by positivity))
    hasSum_one_div_two_pow_succ.summable

@[simp, grind =] theorem natAlphabetDist_self (u : ℕ → unitInterval) : natAlphabetDist u u = 0 := by
  simp [natAlphabetDist_def]
/-- `natAlphabetDist` is symmetric. -/
theorem natAlphabetDist_comm (u v : ℕ → unitInterval) :
    natAlphabetDist u v = natAlphabetDist v u := by simp only [natAlphabetDist_def, abs_sub_comm]

/-- `natAlphabetDist` satisfies the triangle inequality. -/
theorem natAlphabetDist_triangle (u v w : ℕ → unitInterval) :
    natAlphabetDist u w ≤ natAlphabetDist u v + natAlphabetDist v w := by
  rw [natAlphabetDist_def, natAlphabetDist_def, natAlphabetDist_def,
    ← (summable_natAlphabetDist_term u v).tsum_add (summable_natAlphabetDist_term v w)]
  refine (summable_natAlphabetDist_term u w).tsum_le_tsum (fun r ↦ ?_)
    ((summable_natAlphabetDist_term u v).add (summable_natAlphabetDist_term v w))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (abs_sub_le (u r : ℝ) (v r : ℝ) (w r : ℝ)) (by positivity)

/-- Coordinate lower bound $|u_r - v_r| / 2^{r + 1} \le d_{\mathbb{N}}(u, v)$. -/
theorem div_le_natAlphabetDist (u v : ℕ → unitInterval) (r : ℕ) :
    |(u r : ℝ) - (v r : ℝ)| / (2 : ℝ) ^ (r + 1) ≤ natAlphabetDist u v :=
  (summable_natAlphabetDist_term u v).le_tsum r fun _ _ ↦ by positivity

private lemma eq_of_natAlphabetDist_eq_zero {u v : ℕ → unitInterval} (h : natAlphabetDist u v = 0) :
    u = v := by
  ext r
  have hle : |(u r : ℝ) - (v r : ℝ)| / (2 : ℝ) ^ (r + 1) ≤ 0 := h ▸ div_le_natAlphabetDist u v r
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  rw [div_mul_cancel₀ _ hpos.ne', zero_mul] at hmul
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hmul)

/-- Finite-prefix tail bound
$d_{\mathbb{N}}(u, v) \le \sum_{r = 0}^{R - 1} |u_r - v_r| / 2^{r + 1} + 1 / 2^R$. -/
theorem natAlphabetDist_le_sum_range_add_tail (u v : ℕ → unitInterval) (R : ℕ) :
    natAlphabetDist u v ≤
      (∑ r ∈ Finset.range R, |(u r : ℝ) - (v r : ℝ)| / (2 : ℝ) ^ (r + 1)) + 1 / (2 : ℝ) ^ R := by
  have hle := tsum_le_sum_add_rem (summable_natAlphabetDist_term u v) hasSum_one_div_two_pow_succ
    (fun r ↦ div_le_div_of_nonneg_right (abs_coe_sub_coe_le_one' (u r) (v r)) (by positivity))
    (Finset.range R)
  rw [sum_range_one_div_two_pow_succ R, ← natAlphabetDist_def] at hle; linarith

/-- Compatible product metric $d(x, y) = \sum_{n \in \mathbb{Z}} d_{\mathbb{N}}(x_n, y_n) / 2^{|n|}$
on $([0, 1]^\mathbb{N})^\mathbb{Z}$. -/
def natHilbertCubeDist (x y : ℤ → ℕ → unitInterval) : ℝ :=
  ∑' n : ℤ, natAlphabetDist (x n) (y n) / (2 : ℝ) ^ n.natAbs
/-- Definitional formula for `natHilbertCubeDist`. -/
theorem natHilbertCubeDist_def (x y : ℤ → ℕ → unitInterval) :
    natHilbertCubeDist x y = ∑' n : ℤ, natAlphabetDist (x n) (y n) / (2 : ℝ) ^ n.natAbs := rfl

private lemma summable_natHilbertCubeDist_term (x y : ℤ → ℕ → unitInterval) :
    Summable fun n : ℤ ↦ natAlphabetDist (x n) (y n) / (2 : ℝ) ^ n.natAbs :=
  Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (natAlphabetDist_nonneg _ _) (by positivity))
    (fun n ↦ div_le_div_of_nonneg_right (natAlphabetDist_le_one (x n) (y n)) (by positivity))
    summable_one_div_two_pow_natAbs

private lemma natHilbertCubeDist_nonneg (x y : ℤ → ℕ → unitInterval) :
    0 ≤ natHilbertCubeDist x y :=
  tsum_nonneg fun n ↦ div_nonneg (natAlphabetDist_nonneg (x n) (y n)) (by positivity)

@[simp, grind =] theorem natHilbertCubeDist_self (x : ℤ → ℕ → unitInterval) :
    natHilbertCubeDist x x = 0 := by simp [natHilbertCubeDist_def]

private lemma natHilbertCubeDist_comm (x y : ℤ → ℕ → unitInterval) :
    natHilbertCubeDist x y = natHilbertCubeDist y x := by
  simp only [natHilbertCubeDist_def, natAlphabetDist_comm]

private lemma natHilbertCubeDist_triangle (x y z : ℤ → ℕ → unitInterval) :
    natHilbertCubeDist x z ≤ natHilbertCubeDist x y + natHilbertCubeDist y z := by
  rw [natHilbertCubeDist_def, natHilbertCubeDist_def, natHilbertCubeDist_def,
    ← (summable_natHilbertCubeDist_term x y).tsum_add (summable_natHilbertCubeDist_term y z)]
  refine (summable_natHilbertCubeDist_term x z).tsum_le_tsum (fun n ↦ ?_)
    ((summable_natHilbertCubeDist_term x y).add (summable_natHilbertCubeDist_term y z))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (natAlphabetDist_triangle (x n) (y n) (z n)) (by positivity)

private lemma div_le_natHilbertCubeDist (x y : ℤ → ℕ → unitInterval) (n : ℤ) :
    natAlphabetDist (x n) (y n) / (2 : ℝ) ^ n.natAbs ≤ natHilbertCubeDist x y :=
  (summable_natHilbertCubeDist_term x y).le_tsum n fun m _ ↦
    div_nonneg (natAlphabetDist_nonneg (x m) (y m)) (by positivity)

/-- Zero-coordinate lower bound $d_{\mathbb{N}}(x_0, y_0) \le d(x, y)$. -/
theorem natAlphabetDist_zero_le_natHilbertCubeDist (x y : ℤ → ℕ → unitInterval) :
    natAlphabetDist (x 0) (y 0) ≤ natHilbertCubeDist x y := by
  simpa using div_le_natHilbertCubeDist x y 0

private lemma eq_of_natHilbertCubeDist_eq_zero {x y : ℤ → ℕ → unitInterval}
    (h : natHilbertCubeDist x y = 0) : x = y := by
  ext n r
  have hle : natAlphabetDist (x n) (y n) / (2 : ℝ) ^ n.natAbs ≤ 0 :=
    h ▸ div_le_natHilbertCubeDist x y n
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n.natAbs := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  rw [div_mul_cancel₀ _ hpos.ne', zero_mul] at hmul
  exact congrArg (fun u ↦ (u r : ℝ))
    (eq_of_natAlphabetDist_eq_zero (le_antisymm hmul (natAlphabetDist_nonneg (x n) (y n))))

/-- Finite-window approximation for `natHilbertCubeDist`: for $\epsilon > 0$, there exists $L > 0$
such that $d_{\mathbb{N}}(x_n, y_n) < \epsilon / 4$ on $[-L, L]$ implies $d(x, y) < \epsilon$. -/
theorem exists_window_natHilbertCubeDist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ x y : ℤ → ℕ → unitInterval,
      (∀ n : ℤ, -(L : ℤ) ≤ n → n ≤ (L : ℤ) → natAlphabetDist (x n) (y n) < ε / 4) →
        natHilbertCubeDist x y < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
  refine ⟨K + 1, Nat.succ_pos K, fun x y hwin ↦ ?_⟩
  let L := K + 1
  have hpow : (8 / ε : ℝ) < (2 : ℝ) ^ L := by
    linarith [show (K : ℝ) < (L : ℝ) by exact_mod_cast Nat.lt_succ_self K,
      show (L : ℝ) < (2 : ℝ) ^ L by exact_mod_cast Nat.lt_two_pow_self]
  have htail : 2 / (2 : ℝ) ^ L < ε / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hpow hε
    rw [div_mul_cancel₀ 8 hε.ne'] at hmul; linarith
  have hrem := tsum_le_sum_add_rem (summable_natHilbertCubeDist_term x y)
    hasSum_one_div_two_pow_natAbs
    (fun n ↦ div_le_div_of_nonneg_right (natAlphabetDist_le_one (x n) (y n)) (by positivity))
    (Finset.Icc (-(L : ℤ)) (L : ℤ))
  rw [sum_Icc_one_div_two_pow_natAbs' L, ← natHilbertCubeDist_def] at hrem
  have hsum_win : (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      natAlphabetDist (x n) (y n) / (2 : ℝ) ^ n.natAbs) ≤ (ε / 4) * (3 - 2 / (2 : ℝ) ^ L) := by
    rw [← sum_Icc_one_div_two_pow_natAbs' L, Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn ↦ by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (hwin n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2).le (by positivity)
  have : 0 < 2 / (2 : ℝ) ^ L := by positivity
  nlinarith

private lemma continuous_natAlphabetDist :
    Continuous fun p : (ℕ → unitInterval) × (ℕ → unitInterval) ↦ natAlphabetDist p.1 p.2 :=
  continuous_tsum
    (fun r ↦ (((continuous_subtype_val.comp ((continuous_apply r).comp continuous_fst)).sub
      (continuous_subtype_val.comp ((continuous_apply r).comp continuous_snd))).abs.div_const
      _).congr fun _ ↦ rfl)
    hasSum_one_div_two_pow_succ.summable fun r p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (abs_coe_sub_coe_le_one' (p.1 r) (p.2 r)) (by positivity)

private lemma continuous_natHilbertCubeDist :
    Continuous fun p : (ℤ → ℕ → unitInterval) × (ℤ → ℕ → unitInterval) ↦
      natHilbertCubeDist p.1 p.2 :=
  continuous_tsum
    (fun n ↦ (((continuous_natAlphabetDist.comp
      (((continuous_apply n).comp continuous_fst).prodMk
        ((continuous_apply n).comp continuous_snd))).div_const _).congr fun _ ↦ rfl))
    summable_one_div_two_pow_natAbs fun n p ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (natAlphabetDist_nonneg _ _) (by positivity))]
      exact div_le_div_of_nonneg_right (natAlphabetDist_le_one (p.1 n) (p.2 n)) (by positivity)

/-- Compatibility of `natHilbertCubeDist` with the product topology on `ℤ → ℕ → unitInterval`. -/
theorem isOpen_iff_natHilbertCubeDist (s : Set (ℤ → ℕ → unitInterval)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ y, natHilbertCubeDist y x < r → y ∈ s := by
  have hc_left : ∀ x, Continuous fun y ↦ natHilbertCubeDist y x := fun x ↦
    continuous_natHilbertCubeDist.comp (continuous_id.prodMk continuous_const)
  constructor
  · intro hs x hx
    rcases sᶜ.eq_empty_or_nonempty with h_emp | h_ne
    · exact ⟨1, zero_lt_one, fun y _ ↦ notMem_compl_iff.mp (h_emp ▸ notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmin⟩ :=
        hs.isClosed_compl.isCompact.exists_isMinOn h_ne (hc_left x).continuousOn
      have hpos : 0 < natHilbertCubeDist y₀ x := lt_of_le_of_ne (natHilbertCubeDist_nonneg y₀ x)
        fun h0 ↦ hy₀ (eq_of_natHilbertCubeDist_eq_zero h0.symm ▸ hx)
      exact ⟨natHilbertCubeDist y₀ x, hpos, fun y hy ↦
        by_contra fun hny ↦ hy.not_ge (isMinOn_iff.mp hmin y hny)⟩
  · intro hs
    have heq : s = ⋃ (x : ℤ → ℕ → unitInterval) (hx : x ∈ s),
        {y | natHilbertCubeDist y x < (hs x hx).choose} := by
      ext y; simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hy ↦ ⟨y, hy, by rw [natHilbertCubeDist_self]; exact (hs y hy).choose_spec.1⟩,
        fun ⟨x, hx, hr⟩ ↦ (hs x hx).choose_spec.2 y hr⟩
    rw [heq]
    exact isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ isOpen_lt (hc_left x) continuous_const

/-- `natHilbertCubeDist` is a topology-compatible metric on `ℤ → ℕ → unitInterval`. -/
theorem isCompatibleMetric_natHilbertCubeDist :
    TopologicalSpace.IsCompatibleMetric natHilbertCubeDist where
  nonneg := natHilbertCubeDist_nonneg
  dist_self := natHilbertCubeDist_self
  dist_comm := natHilbertCubeDist_comm
  dist_triangle := natHilbertCubeDist_triangle
  eq_of_dist_eq_zero := eq_of_natHilbertCubeDist_eq_zero
  isOpen_iff := isOpen_iff_natHilbertCubeDist

/-! ### Inductive block subshift construction on $([0, 1]^\mathbb{N})^\mathbb{Z}$ -/

/-- Canonical enumeration of $(2^k)^{b \cdot k}$ subdivision choices. -/
def natSubdivEquiv (b k : ℕ) : Fin ((2 ^ k) ^ (b * k)) ≃ (Fin b × Fin k → Fin (2 ^ k)) :=
  ((Fintype.equivFin (Fin b × Fin k → Fin (2 ^ k))).trans (finCongr (by simp))).symm

private lemma mul_add_div_eq' {b : ℕ} (hb : 0 < b) (q : ℕ) (r : Fin b) :
    (b * q + r.val) / b = q := by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt, add_zero]

private lemma mul_add_mod_eq' {b : ℕ} (q : ℕ) (r : Fin b) : (b * q + r.val) % b = r.val := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

/-- Inductive stage presentation $(b_k, (I_{j, r}^{(k)})_{j < b_k, r \in \mathbb{N}})$ on
$[0, 1]^\mathbb{N}$. -/
structure NatBlockStage (sched : EtaSchedule) (k : ℕ) where
  /-- Length $b_k$ of the $k$-th block. -/
  b : ℕ
  /-- Positivity $0 < b_k$. -/
  hb_pos : 0 < b
  /-- Closed subintervals $I_{j, r}^{(k)} \subseteq [0, 1]$ for $j < b_k$ and $r \in \mathbb{N}$. -/
  intervals : Fin b → ℕ → ClosedSubinterval
  /-- Coordinates $r \ge k$ remain equal to `ClosedSubinterval.unit`. -/
  unit_of_ge : ∀ (j : Fin b) {r : ℕ}, k ≤ r → intervals j r = ClosedSubinterval.unit
  /-- At step $k \ge 1$, at least an $\eta(0, k)$ fraction of columns equal `[0, 1]` on $r < k$. -/
  unit_col_prop : k = 0 ∨ sched.η₂ 0 k ≤
    ((Finset.univ.filter fun j : Fin b ↦
      ∀ r < k, intervals j r = ClosedSubinterval.unit).card : ℝ) / (b : ℝ)

/-- Copy count $r_t$ selected at step $t \to t + 1$. -/
def chooseNatRepeatCount (sched : EtaSchedule) (t : ℕ) (st : NatBlockStage sched t) : ℕ :=
  let nSub : ℕ := (2 ^ (t + 1)) ^ (st.b * (t + 1))
  let unitCard : ℕ := (Finset.univ.filter fun j : Fin st.b ↦
    ∀ r < t, st.intervals j r = ClosedSubinterval.unit).card
  let ratio : ℝ := sched.η₂ 0 (t + 1) / ((unitCard : ℝ) / (st.b : ℝ))
  ⌈ratio * (nSub : ℝ) / (1 - ratio)⌉₊ + 1

/-- Specification of `chooseNatRepeatCount` at step $t \to t + 1$. -/
lemma chooseNatRepeatCount_spec (sched : EtaSchedule) (t : ℕ) (st : NatBlockStage sched t) :
    0 < chooseNatRepeatCount sched t st ∧
      sched.η₂ 0 (t + 1) ≤
        ((Finset.univ.filter fun j : Fin st.b ↦
            ∀ coord < t, st.intervals j coord = ClosedSubinterval.unit).card : ℝ) *
          (chooseNatRepeatCount sched t st : ℝ) /
          ((st.b : ℝ) * ((chooseNatRepeatCount sched t st : ℝ) +
            (((2 ^ (t + 1)) ^ (st.b * (t + 1)) : ℕ) : ℝ))) := by
  set nSub : ℕ := (2 ^ (t + 1)) ^ (st.b * (t + 1))
  set unitCard : ℕ := (Finset.univ.filter fun j : Fin st.b ↦
    ∀ coord < t, st.intervals j coord = ClosedSubinterval.unit).card
  set alpha : ℝ := (unitCard : ℝ) / (st.b : ℝ)
  set ratio : ℝ := sched.η₂ 0 (t + 1) / alpha
  set r : ℕ := chooseNatRepeatCount sched t st
  have hb_pos_r : (0 : ℝ) < (st.b : ℝ) := Nat.cast_pos.mpr st.hb_pos
  have halpha_gt : sched.η₂ 0 (t + 1) < alpha := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hall : unitCard = st.b := by
        dsimp [unitCard]
        rw [Finset.filter_true_of_mem fun _ _ coord hc ↦ (Nat.not_lt_zero coord hc).elim,
          Finset.card_fin]
      rw [show alpha = 1 by dsimp [alpha]; rw [hall, div_self hb_pos_r.ne']]
      exact sched.η₂_lt_one zero_lt_one
    · exact (sched.η₂_strictAnti ht_pos).trans_le (st.unit_col_prop.resolve_left ht_pos.ne')
  have halpha_pos : 0 < alpha := (sched.η₂_pos (Nat.succ_pos t)).trans halpha_gt
  have hone_sub : 0 < 1 - ratio := sub_pos.mpr ((div_lt_one halpha_pos).mpr halpha_gt)
  have hr_ge : ratio * (nSub : ℝ) / (1 - ratio) ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hfrac_ge : ratio ≤ (r : ℝ) / ((r : ℝ) + (nSub : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hr_ge hone_sub.le
    rw [div_mul_cancel₀ _ hone_sub.ne'] at hmul; linarith
  refine ⟨Nat.succ_pos _, ?_⟩
  have hmul_a := mul_le_mul_of_nonneg_left hfrac_ge halpha_pos.le
  rw [mul_div_cancel₀ _ halpha_pos.ne'] at hmul_a
  dsimp [alpha] at hmul_a; rwa [div_mul_div_comm] at hmul_a

/-- Inductive step transition $(b_t, B_t) \mapsto (b_{t+1}, B_{t+1})$ on $[0, 1]^\mathbb{N}$. -/
def nextNatBlockStage (sched : EtaSchedule) (t : ℕ)
    (st : NatBlockStage sched t) : NatBlockStage sched (t + 1) :=
  let nSub : ℕ := (2 ^ (t + 1)) ^ (st.b * (t + 1))
  let r : ℕ := chooseNatRepeatCount sched t st
  let hspec := chooseNatRepeatCount_spec sched t st
  let bNext : ℕ := st.b * (r + nSub)
  let intervalsNext : Fin bNext → ℕ → ClosedSubinterval := fun j coord ↦
    let q := j.val / st.b
    let rem : Fin st.b := ⟨j.val % st.b, Nat.mod_lt j.val st.hb_pos⟩
    if hq : q < r then st.intervals rem coord
    else if hc : coord < t + 1 then
      (st.intervals rem coord).subdivide (t + 1)
        (natSubdivEquiv st.b (t + 1) ⟨q - r, by have := Nat.div_lt_of_lt_mul j.isLt; omega⟩
          (rem, ⟨coord, hc⟩))
    else ClosedSubinterval.unit
  { b := bNext
    hb_pos := Nat.mul_pos st.hb_pos (Nat.add_pos_left hspec.1 nSub)
    intervals := intervalsNext
    unit_of_ge := fun j coord hcoord ↦ by
      dsimp [intervalsNext]; split_ifs with hq hc
      · exact st.unit_of_ge _ (Nat.le_of_succ_le hcoord)
      · omega
      · rfl
    unit_col_prop := Or.inr <| by
      set S_prev := Finset.univ.filter fun i : Fin st.b ↦
        ∀ coord < t, st.intervals i coord = ClosedSubinterval.unit
      set S_next := Finset.univ.filter fun j : Fin bNext ↦
        ∀ coord < t + 1, intervalsNext j coord = ClosedSubinterval.unit
      let emb : Fin r × Fin st.b → Fin bNext := fun p ↦ ⟨st.b * p.1.val + p.2.val, by
        calc st.b * p.1.val + p.2.val < st.b * p.1.val + st.b := Nat.add_lt_add_left p.2.isLt _
          _ = st.b * (p.1.val + 1) := by ring
          _ ≤ st.b * (r + nSub) := Nat.mul_le_mul_left st.b (by omega)⟩
      have hemb_maps : ∀ p ∈ (Finset.univ : Finset (Fin r)) ×ˢ S_prev, emb p ∈ S_next := by
        intro p hp
        have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun coord _ ↦ ?_⟩
        have hrem_eq : (⟨(emb p).val % st.b, Nat.mod_lt _ st.hb_pos⟩ : Fin st.b) = p.2 := by
          ext; exact mul_add_mod_eq' p.1.val p.2
        have hq_lt : (emb p).val / st.b < r := by
          change (st.b * p.1.val + p.2.val) / st.b < r
          rw [mul_add_div_eq' st.hb_pos]; exact p.1.isLt
        rw [show intervalsNext (emb p) coord = st.intervals p.2 coord by
          dsimp [intervalsNext]; rw [dite_eq_left hq_lt, hrem_eq]]
        exact if hlt : coord < t then hp2 coord hlt else st.unit_of_ge p.2 (not_lt.mp hlt)
      have hemb_inj :
          Set.InjOn emb (((Finset.univ : Finset (Fin r)) ×ˢ S_prev : Finset _) : Set _) := by
        intro p₁ _ p₂ _ heq
        have hv : st.b * p₁.1.val + p₁.2.val = st.b * p₂.1.val + p₂.2.val := congrArg Fin.val heq
        ext
        · rw [← mul_add_div_eq' st.hb_pos p₁.1.val p₁.2, hv, mul_add_div_eq' st.hb_pos p₂.1.val]
        · rw [← mul_add_mod_eq' p₁.1.val p₁.2, hv, mul_add_mod_eq' p₂.1.val]
      have hcard_le : r * S_prev.card ≤ S_next.card := by
        simpa [Finset.card_product] using Finset.card_le_card_of_injOn emb hemb_maps hemb_inj
      have hcard_r : (S_prev.card : ℝ) * (r : ℝ) ≤ (S_next.card : ℝ) := by
        have hc : ((r * S_prev.card : ℕ) : ℝ) ≤ (S_next.card : ℝ) := by exact_mod_cast hcard_le
        push_cast at hc; linarith
      rw [show (bNext : ℝ) = (st.b : ℝ) * ((r : ℝ) + (nSub : ℝ)) by dsimp [bNext]; push_cast; ring]
      exact hspec.2.trans (div_le_div_of_nonneg_right hcard_r
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) }

/-- Inductive stage sequence `k ↦ NatBlockStage sched k` on $[0, 1]^\mathbb{N}$. -/
def natBlockStage (sched : EtaSchedule) : (k : ℕ) → NatBlockStage sched k
  | 0 => ⟨1, zero_lt_one, fun _ _ ↦ ClosedSubinterval.unit, fun _ _ _ ↦ rfl, Or.inl rfl⟩
  | t + 1 => nextNatBlockStage sched t (natBlockStage sched t)

/-- Length $b_k$ of the $k$-th block in the $[0, 1]^\mathbb{N}$-alphabet subshift construction. -/
def natBlockLen (sched : EtaSchedule) (k : ℕ) : ℕ := (natBlockStage sched k).b
/-- Copy count $r_k$ of the $k$-th block inside the $(k + 1)$-th block. -/
def natRepeatCount (sched : EtaSchedule) (k : ℕ) : ℕ :=
  chooseNatRepeatCount sched k (natBlockStage sched k)
/-- Closed subinterval $I_{j, r}^{(k)} \subseteq [0, 1]$ at position $j < b_k$ and coordinate $r$.
-/
def natStepInterval (sched : EtaSchedule) (k : ℕ) (j : Fin (natBlockLen sched k)) (r : ℕ) :
    ClosedSubinterval := (natBlockStage sched k).intervals j r

@[simp, grind =] theorem natBlockLen_zero (sched : EtaSchedule) : natBlockLen sched 0 = 1 := rfl
/-- Inductive block-length formula $b_{t+1} = b_t \cdot (r_t + (2^{t+1})^{b_t (t + 1)})$. -/
theorem natBlockLen_succ (sched : EtaSchedule) (t : ℕ) :
    natBlockLen sched (t + 1) = natBlockLen sched t *
      (natRepeatCount sched t + (2 ^ (t + 1)) ^ (natBlockLen sched t * (t + 1))) := rfl
/-- Positivity $0 < b_k$ at every step $k$. -/
theorem natBlockLen_pos (sched : EtaSchedule) (k : ℕ) : 0 < natBlockLen sched k :=
  (natBlockStage sched k).hb_pos
/-- Positivity $0 < r_t$ of the copy count at every step $t$. -/
theorem natRepeatCount_pos (sched : EtaSchedule) (t : ℕ) : 0 < natRepeatCount sched t :=
  (chooseNatRepeatCount_spec sched t (natBlockStage sched t)).1
@[simp, grind =] theorem natStepInterval_zero (sched : EtaSchedule) (j : Fin (natBlockLen sched 0))
    (r : ℕ) : natStepInterval sched 0 j r = ClosedSubinterval.unit := rfl

/-- Unsubdivided tail coordinates: for $k \le r$, $I_{j, r}^{(k)} = [0, 1]$. -/
theorem natStepInterval_eq_unit_of_ge (sched : EtaSchedule) (k : ℕ)
    (j : Fin (natBlockLen sched k)) {r : ℕ} (hr : k ≤ r) :
    natStepInterval sched k j r = ClosedSubinterval.unit := (natBlockStage sched k).unit_of_ge j hr

/-- Set of block indices $j < b_k$ whose prefix coordinates $r < k$ all equal `[0, 1]`. -/
def natUnitIndices (sched : EtaSchedule) (k : ℕ) : Finset (Fin (natBlockLen sched k)) :=
  Finset.univ.filter fun j : Fin (natBlockLen sched k) ↦
    ∀ r < k, natStepInterval sched k j r = ClosedSubinterval.unit
/-- Definitional formula for `natUnitIndices`. -/
theorem natUnitIndices_def (sched : EtaSchedule) (k : ℕ) :
    natUnitIndices sched k = Finset.univ.filter fun j : Fin (natBlockLen sched k) ↦
      ∀ r < k, natStepInterval sched k j r = ClosedSubinterval.unit := rfl
@[simp, grind =] theorem mem_natUnitIndices_iff {sched : EtaSchedule} {k : ℕ}
    {j : Fin (natBlockLen sched k)} : j ∈ natUnitIndices sched k ↔
      ∀ r < k, natStepInterval sched k j r = ClosedSubinterval.unit := Finset.mem_filter_univ j

/-- Every block position $j \in \mathrm{natUnitIndices}\ k$ equals `[0, 1]` on all $r \in
\mathbb{N}$. -/
theorem natStepInterval_eq_unit_of_mem_natUnitIndices {sched : EtaSchedule} {k : ℕ}
    {j : Fin (natBlockLen sched k)} (hj : j ∈ natUnitIndices sched k) (r : ℕ) :
    natStepInterval sched k j r = ClosedSubinterval.unit :=
  if hr : r < k then mem_natUnitIndices_iff.mp hj r hr
  else natStepInterval_eq_unit_of_ge sched k j (not_lt.mp hr)

/-- Full-unit column proportion lower bound at step $k \ge 1$. -/
theorem natUnitIndices_proportion_ge (sched : EtaSchedule) {k : ℕ} (hk : 0 < k) :
    sched.η₂ 0 k ≤ ((natUnitIndices sched k).card : ℝ) / (natBlockLen sched k : ℝ) :=
  ((natBlockStage sched k).unit_col_prop).resolve_left hk.ne'

private lemma natStepInterval_succ_of_div_lt (sched : EtaSchedule) (t : ℕ)
    (j : Fin (natBlockLen sched (t + 1)))
    (hq : j.val / natBlockLen sched t < natRepeatCount sched t) (coord : ℕ) :
    natStepInterval sched (t + 1) j coord =
      natStepInterval sched t ⟨j.val % natBlockLen sched t,
        Nat.mod_lt j.val (natBlockLen_pos sched t)⟩ coord := by
  change (nextNatBlockStage sched t (natBlockStage sched t)).intervals j coord = _
  dsimp [nextNatBlockStage]; exact dite_eq_left hq

/-- Evaluation of `natStepInterval` at step $t + 1$ in the subdivided range $r_t \le j / b_t$
for prefix coordinates `coord < t + 1`. -/
theorem natStepInterval_succ_of_le_div_of_lt (sched : EtaSchedule) (t : ℕ)
    (j : Fin (natBlockLen sched (t + 1)))
    (hq : natRepeatCount sched t ≤ j.val / natBlockLen sched t)
    {coord : ℕ} (hc : coord < t + 1) :
    natStepInterval sched (t + 1) j coord =
      (natStepInterval sched t ⟨j.val % natBlockLen sched t,
          Nat.mod_lt j.val (natBlockLen_pos sched t)⟩ coord).subdivide (t + 1)
        (natSubdivEquiv (natBlockLen sched t) (t + 1)
          ⟨j.val / natBlockLen sched t - natRepeatCount sched t, by
            have := Nat.div_lt_of_lt_mul (j.isLt.trans_eq (natBlockLen_succ sched t)); omega⟩
          (⟨j.val % natBlockLen sched t, Nat.mod_lt j.val (natBlockLen_pos sched t)⟩,
            ⟨coord, hc⟩)) := by
  change (nextNatBlockStage sched t (natBlockStage sched t)).intervals j coord = _
  dsimp [nextNatBlockStage]; exact (dite_eq_right (not_lt.mpr hq)).trans (dite_eq_left hc)

/-- Strict monotonicity $b_t < b_{t+1}$ of block lengths. -/
theorem natBlockLen_lt_succ (sched : EtaSchedule) (t : ℕ) :
    natBlockLen sched t < natBlockLen sched (t + 1) := by
  rw [natBlockLen_succ]
  have hr : 0 < natRepeatCount sched t := natRepeatCount_pos sched t
  have hsub : 0 < (2 ^ (t + 1)) ^ (natBlockLen sched t * (t + 1)) :=
    pow_pos (pow_pos zero_lt_two _) _
  exact lt_mul_of_one_lt_right (natBlockLen_pos sched t) (by omega)

/-- Strict monotonicity of `k ↦ natBlockLen sched k`. -/
theorem strictMono_natBlockLen (sched : EtaSchedule) : StrictMono (natBlockLen sched) :=
  strictMono_nat_of_lt_succ (natBlockLen_lt_succ sched)
/-- Monotonicity of `k ↦ natBlockLen sched k`. -/
theorem natBlockLen_mono (sched : EtaSchedule) : Monotone (natBlockLen sched) :=
  (strictMono_natBlockLen sched).monotone
/-- Linear lower bound `k ≤ natBlockLen sched k` for all `k : ℕ`. -/
theorem le_natBlockLen (sched : EtaSchedule) (k : ℕ) : k ≤ natBlockLen sched k :=
  (strictMono_natBlockLen sched).id_le k
/-- Divergence $b_k \to +\infty$ as $k \to +\infty$. -/
theorem tendsto_natBlockLen_atTop (sched : EtaSchedule) :
    Tendsto (natBlockLen sched) atTop atTop := (strictMono_natBlockLen sched).tendsto_atTop

/-- Prefix stability of `natStepInterval`: for `k ≤ t` and `j < natBlockLen sched k`, step `t`
agrees with step `k` at position `j`. -/
theorem natStepInterval_prefix_eq (sched : EtaSchedule) {k t : ℕ} (hkt : k ≤ t) {j : ℕ}
    (hj : j < natBlockLen sched k) (r : ℕ) :
    natStepInterval sched t ⟨j, lt_of_lt_of_le hj (natBlockLen_mono sched hkt)⟩ r =
      natStepInterval sched k ⟨j, hj⟩ r := by
  induction t with
  | zero => have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkt; subst hk0; rfl
  | succ t ih =>
    rcases eq_or_lt_of_le hkt with rfl | hlt
    · rfl
    · have hkt' : k ≤ t := Nat.lt_succ_iff.mp hlt
      have hjt : j < natBlockLen sched t := lt_of_lt_of_le hj (natBlockLen_mono sched hkt')
      have hdiv : j / natBlockLen sched t < natRepeatCount sched t := by
        rw [Nat.div_eq_of_lt hjt]; exact natRepeatCount_pos sched t
      have hstep := natStepInterval_succ_of_div_lt sched t
        ⟨j, lt_of_lt_of_le hj (natBlockLen_mono sched hkt)⟩ hdiv r
      have hrem : (⟨j % natBlockLen sched t, Nat.mod_lt j (natBlockLen_pos sched t)⟩ :
          Fin (natBlockLen sched t)) = ⟨j, hjt⟩ := by ext; exact Nat.mod_eq_of_lt hjt
      rw [hstep, hrem, ih hkt']

/-- Sub-block index bound `b_t * m + i < b_{t+1}` when `m < r_t + (2^{t+1})^{b_t (t + 1)}`. -/
theorem nat_subblock_index_lt (sched : EtaSchedule) (t : ℕ) {m : ℕ}
    (hm : m < natRepeatCount sched t + (2 ^ (t + 1)) ^ (natBlockLen sched t * (t + 1)))
    (i : Fin (natBlockLen sched t)) :
    natBlockLen sched t * m + i.val < natBlockLen sched (t + 1) := by
  rw [natBlockLen_succ]
  calc natBlockLen sched t * m + i.val
      < natBlockLen sched t * m + natBlockLen sched t := Nat.add_lt_add_left i.isLt _
    _ = natBlockLen sched t * (m + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hm)

private lemma natStepInterval_subblock_carrier_subset (sched : EtaSchedule) (t : ℕ) {m : ℕ}
    (hm : m < natRepeatCount sched t + (2 ^ (t + 1)) ^ (natBlockLen sched t * (t + 1)))
    (i : Fin (natBlockLen sched t)) (r : ℕ) :
    (natStepInterval sched (t + 1)
      ⟨natBlockLen sched t * m + i.val, nat_subblock_index_lt sched t hm i⟩ r).carrier ⊆
      (natStepInterval sched t i r).carrier := by
  set j : Fin (natBlockLen sched (t + 1)) :=
    ⟨natBlockLen sched t * m + i.val, nat_subblock_index_lt sched t hm i⟩
  have hrem : (⟨j.val % natBlockLen sched t, Nat.mod_lt j.val (natBlockLen_pos sched t)⟩ :
      Fin (natBlockLen sched t)) = i := by ext; exact mul_add_mod_eq' m i
  by_cases hq : j.val / natBlockLen sched t < natRepeatCount sched t
  · rw [natStepInterval_succ_of_div_lt sched t j hq r, hrem]
  · by_cases hr : r < t + 1
    · rw [natStepInterval_succ_of_le_div_of_lt sched t j (not_lt.mp hq) hr, hrem]
      exact ClosedSubinterval.subdivide_carrier_subset _ _ _
    · rw [natStepInterval_eq_unit_of_ge sched (t + 1) j (not_lt.mp hr),
        natStepInterval_eq_unit_of_ge sched t i (Nat.le_of_succ_le (not_lt.mp hr))]

/-- The $k$-th block set $B_k \subseteq ([0, 1]^\mathbb{N})^{b_k}$. -/
def natBlockSet (sched : EtaSchedule) (k : ℕ) :
    Set (Fin (natBlockLen sched k) → ℕ → unitInterval) :=
  {w | ∀ (j : Fin (natBlockLen sched k)) (r : ℕ), w j r ∈ (natStepInterval sched k j r).carrier}
/-- Definitional formula for `natBlockSet`. -/
theorem natBlockSet_def (sched : EtaSchedule) (k : ℕ) :
    natBlockSet sched k = {w | ∀ (j : Fin (natBlockLen sched k)) (r : ℕ),
      w j r ∈ (natStepInterval sched k j r).carrier} := rfl
@[simp, grind =] theorem mem_natBlockSet_iff {sched : EtaSchedule} {k : ℕ}
    {w : Fin (natBlockLen sched k) → ℕ → unitInterval} :
    w ∈ natBlockSet sched k ↔ ∀ (j : Fin (natBlockLen sched k)) (r : ℕ),
      w j r ∈ (natStepInterval sched k j r).carrier := Iff.rfl

/-- Zero-aligned configurations at step $k$ in $([0, 1]^\mathbb{N})^\mathbb{Z}$. -/
def natZeroAlignedSet (sched : EtaSchedule) (k : ℕ) : Set (ℤ → ℕ → unitInterval) :=
  {z | ∀ m : ℤ, (fun j : Fin (natBlockLen sched k) ↦
    z ((natBlockLen sched k : ℤ) * m + (j : ℤ))) ∈ natBlockSet sched k}
/-- Definitional formula for `natZeroAlignedSet`. -/
theorem natZeroAlignedSet_def (sched : EtaSchedule) (k : ℕ) :
    natZeroAlignedSet sched k = {z | ∀ m : ℤ, (fun j : Fin (natBlockLen sched k) ↦
      z ((natBlockLen sched k : ℤ) * m + (j : ℤ))) ∈ natBlockSet sched k} := rfl
@[simp, grind =] theorem mem_natZeroAlignedSet_iff {sched : EtaSchedule} {k : ℕ}
    {z : ℤ → ℕ → unitInterval} : z ∈ natZeroAlignedSet sched k ↔ ∀ m : ℤ,
      (fun j : Fin (natBlockLen sched k) ↦
        z ((natBlockLen sched k : ℤ) * m + (j : ℤ))) ∈ natBlockSet sched k := Iff.rfl

/-- `natZeroAlignedSet` is closed in `ℤ → ℕ → unitInterval`. -/
theorem isClosed_natZeroAlignedSet (sched : EtaSchedule) (k : ℕ) :
    IsClosed (natZeroAlignedSet sched k) := by
  rw [show natZeroAlignedSet sched k = ⋂ (m : ℤ) (j : Fin (natBlockLen sched k)) (r : ℕ),
    (fun z : ℤ → ℕ → unitInterval ↦ z ((natBlockLen sched k : ℤ) * m + (j : ℤ)) r) ⁻¹'
      (natStepInterval sched k j r).carrier by ext; simp]
  exact isClosed_iInter fun m ↦ isClosed_iInter fun j ↦ isClosed_iInter fun r ↦
    (natStepInterval sched k j r).isClosed.preimage
      ((continuous_apply r).comp (continuous_apply ((natBlockLen sched k : ℤ) * m + (j : ℤ))))

/-- `natZeroAlignedSet` is nonempty at every step $k$. -/
theorem nonempty_natZeroAlignedSet (sched : EtaSchedule) (k : ℕ) :
    (natZeroAlignedSet sched k).Nonempty := by
  have hb := natBlockLen_pos sched k
  refine ⟨fun n r ↦ (natStepInterval sched k
      ⟨(n % (natBlockLen sched k : ℤ)).toNat, emod_toNat_lt_of_pos hb n⟩ r).leftEndpoint,
    fun m j r ↦ ?_⟩
  have hmod : ((natBlockLen sched k : ℤ) * m + (j : ℤ)) % (natBlockLen sched k : ℤ) = (j : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Nat.cast_nonneg j.val) (Nat.cast_lt.mpr j.isLt)]
  have hfin : (⟨(((natBlockLen sched k : ℤ) * m + (j : ℤ)) % (natBlockLen sched k : ℤ)).toNat,
      emod_toNat_lt_of_pos hb _⟩ : Fin (natBlockLen sched k)) = j := by ext; simp [hmod]
  dsimp only; rw [hfin]; exact (natStepInterval sched k j r).leftEndpoint_mem

/-- Shifting a configuration in `natZeroAlignedSet sched k` by an integer multiple of
`natBlockLen sched k` preserves zero-alignment. -/
theorem zpow_mul_mem_natZeroAlignedSet {sched : EtaSchedule} {k : ℕ}
    {z : ℤ → ℕ → unitInterval} (hz : z ∈ natZeroAlignedSet sched k) (q : ℤ) :
    (hilbertCubeShiftNat ^ ((natBlockLen sched k : ℤ) * q)) z ∈ natZeroAlignedSet sched k := by
  rw [mem_natZeroAlignedSet_iff] at hz ⊢
  intro m j r; dsimp only; simp only [hilbertCubeShiftNat_zpow_apply]
  rw [show (natBlockLen sched k : ℤ) * m + (j : ℤ) + (natBlockLen sched k : ℤ) * q =
      (natBlockLen sched k : ℤ) * (m + q) + (j : ℤ) by ring]
  exact hz (m + q) j r

private lemma exists_lt_natBlockLen_zpow_mem_natZeroAlignedSet {sched : EtaSchedule} {k : ℕ}
    {x : ℤ → ℕ → unitInterval} {M : ℤ}
    (hM : (hilbertCubeShiftNat ^ M) x ∈ natZeroAlignedSet sched k) :
    ∃ l : ℕ, l < natBlockLen sched k ∧
      (hilbertCubeShiftNat ^ (l : ℤ)) x ∈ natZeroAlignedSet sched k := by
  have hb := natBlockLen_pos sched k
  have hb_z : (0 : ℤ) < (natBlockLen sched k : ℤ) := Nat.cast_pos.mpr hb
  let l : ℕ := (M % (natBlockLen sched k : ℤ)).toNat
  let q : ℤ := M / (natBlockLen sched k : ℤ)
  have hM_eq : (l : ℤ) = M + (natBlockLen sched k : ℤ) * (-q) := by
    linarith [Int.toNat_of_nonneg (Int.emod_nonneg M hb_z.ne'),
      Int.mul_ediv_add_emod M (natBlockLen sched k : ℤ)]
  refine ⟨l, emod_toNat_lt_of_pos hb M, ?_⟩
  have hshift := zpow_mul_mem_natZeroAlignedSet hM (-q)
  rwa [← Homeomorph.mul_apply, ← zpow_add, add_comm, ← hM_eq] at hshift

/-- Stepwise inclusion `natZeroAlignedSet sched (t + 1) ⊆ natZeroAlignedSet sched t`. -/
theorem natZeroAlignedSet_succ_subset (sched : EtaSchedule) (t : ℕ) :
    natZeroAlignedSet sched (t + 1) ⊆ natZeroAlignedSet sched t := by
  intro z hz; rw [mem_natZeroAlignedSet_iff] at hz ⊢; intro m i r
  let mult : ℕ := natRepeatCount sched t + (2 ^ (t + 1)) ^ (natBlockLen sched t * (t + 1))
  have hmult_pos : 0 < mult := Nat.add_pos_left (natRepeatCount_pos sched t) _
  have hmult_z : (0 : ℤ) < (mult : ℤ) := Nat.cast_pos.mpr hmult_pos
  let q : ℤ := m / (mult : ℤ)
  let rem_nat : ℕ := (m % (mult : ℤ)).toNat
  have hm_lt : rem_nat < mult := emod_toNat_lt_of_pos hmult_pos m
  have hm_eq : m = (mult : ℤ) * q + (rem_nat : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg m hmult_z.ne')]
    exact (Int.mul_ediv_add_emod m (mult : ℤ)).symm
  have hidx : (natBlockLen sched t : ℤ) * m + (i : ℤ) =
      (natBlockLen sched (t + 1) : ℤ) * q + ((natBlockLen sched t * rem_nat + i.val : ℕ) : ℤ) := by
    rw [hm_eq, natBlockLen_succ]; push_cast
    change (natBlockLen sched t : ℤ) * ((mult : ℤ) * q + (rem_nat : ℤ)) + (i : ℤ) =
      (natBlockLen sched t : ℤ) * (mult : ℤ) * q +
        ((natBlockLen sched t : ℤ) * (rem_nat : ℤ) + (i : ℤ)); ring
  dsimp only; rw [hidx]
  exact natStepInterval_subblock_carrier_subset sched t hm_lt i r
    (hz q ⟨natBlockLen sched t * rem_nat + i.val, nat_subblock_index_lt sched t hm_lt i⟩ r)

/-- Nonemptiness of $\bigcap_{k \in \mathbb{N}} \mathrm{natZeroAlignedSet}_k$ by compactness. -/
theorem exists_mem_iInter_natZeroAlignedSet (sched : EtaSchedule) :
    (⋂ k : ℕ, natZeroAlignedSet sched k).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (natZeroAlignedSet sched) (natZeroAlignedSet_succ_subset sched)
    (nonempty_natZeroAlignedSet sched) (isClosed_natZeroAlignedSet sched 0).isCompact
    (isClosed_natZeroAlignedSet sched)

/-- The $k$-th step shift space $X_k \subseteq ([0, 1]^\mathbb{N})^\mathbb{Z}$. -/
def natStepShiftSet (sched : EtaSchedule) (k : ℕ) : Set (ℤ → ℕ → unitInterval) :=
  {x | ∃ l : ℕ, l < natBlockLen sched k ∧
    (hilbertCubeShiftNat ^ (l : ℤ)) x ∈ natZeroAlignedSet sched k}
/-- Definitional formula for `natStepShiftSet`. -/
theorem natStepShiftSet_def (sched : EtaSchedule) (k : ℕ) :
    natStepShiftSet sched k = {x | ∃ l : ℕ, l < natBlockLen sched k ∧
      (hilbertCubeShiftNat ^ (l : ℤ)) x ∈ natZeroAlignedSet sched k} := rfl
@[simp, grind =] theorem mem_natStepShiftSet_iff {sched : EtaSchedule} {k : ℕ}
    {x : ℤ → ℕ → unitInterval} : x ∈ natStepShiftSet sched k ↔
      ∃ l : ℕ, l < natBlockLen sched k ∧
        (hilbertCubeShiftNat ^ (l : ℤ)) x ∈ natZeroAlignedSet sched k := Iff.rfl

/-- Closedness of `natStepShiftSet sched k` in `ℤ → ℕ → unitInterval`. -/
theorem isClosed_natStepShiftSet (sched : EtaSchedule) (k : ℕ) :
    IsClosed (natStepShiftSet sched k) := by
  rw [show natStepShiftSet sched k = ⋃ l ∈ (Finset.range (natBlockLen sched k) : Set ℕ),
    (hilbertCubeShiftNat ^ (l : ℤ)) ⁻¹' natZeroAlignedSet sched k by ext; simp]
  exact (Finset.finite_toSet _).isClosed_biUnion fun l _ ↦
    (isClosed_natZeroAlignedSet sched k).preimage (hilbertCubeShiftNat ^ (l : ℤ)).continuous

/-- Two-sided shift invariance of `natStepShiftSet sched k`. -/
theorem mapsTo_zpow_natStepShiftSet (sched : EtaSchedule) (k : ℕ) (n : ℤ) :
    MapsTo ⇑(hilbertCubeShiftNat ^ n) (natStepShiftSet sched k) (natStepShiftSet sched k) := by
  rintro x ⟨l, _, hl⟩
  have hmul : (hilbertCubeShiftNat ^ ((l : ℤ) - n)) ((hilbertCubeShiftNat ^ n) x) =
      (hilbertCubeShiftNat ^ (l : ℤ)) x := by
    rw [← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel]
  exact exists_lt_natBlockLen_zpow_mem_natZeroAlignedSet (hmul.symm ▸ hl)

/-- Limit subshift carrier $X = \bigcap_{k \in \mathbb{N}} X_k \subseteq
([0, 1]^\mathbb{N})^\mathbb{Z}$. -/
def natLimitShiftSet (sched : EtaSchedule) : Set (ℤ → ℕ → unitInterval) :=
  ⋂ k : ℕ, natStepShiftSet sched k
/-- Definitional formula for `natLimitShiftSet`. -/
theorem natLimitShiftSet_def (sched : EtaSchedule) :
    natLimitShiftSet sched = ⋂ k : ℕ, natStepShiftSet sched k := rfl
@[simp, grind =] theorem mem_natLimitShiftSet_iff {sched : EtaSchedule} {x : ℤ → ℕ → unitInterval} :
    x ∈ natLimitShiftSet sched ↔ ∀ k : ℕ, x ∈ natStepShiftSet sched k := mem_iInter

/-- Every point in $\bigcap_{k \in \mathbb{N}} \mathrm{natZeroAlignedSet}_k$ belongs to $X$. -/
lemma iInter_natZeroAlignedSet_subset_natLimitShiftSet (sched : EtaSchedule) :
    (⋂ k : ℕ, natZeroAlignedSet sched k) ⊆ natLimitShiftSet sched :=
  iInter_mono fun k _ hz ↦ ⟨0, natBlockLen_pos sched k, by simpa using hz⟩

/-- Closedness of `natLimitShiftSet sched` in `ℤ → ℕ → unitInterval`. -/
theorem isClosed_natLimitShiftSet (sched : EtaSchedule) : IsClosed (natLimitShiftSet sched) :=
  isClosed_iInter (isClosed_natStepShiftSet sched)
/-- Two-sided shift invariance of `natLimitShiftSet sched`. -/
theorem mapsTo_zpow_natLimitShiftSet (sched : EtaSchedule) (n : ℤ) :
    MapsTo ⇑(hilbertCubeShiftNat ^ n) (natLimitShiftSet sched) (natLimitShiftSet sched) :=
  fun _ hx ↦ mem_natLimitShiftSet_iff.mpr fun k ↦
    mapsTo_zpow_natStepShiftSet sched k n (mem_natLimitShiftSet_iff.mp hx k)

/-- Bundled `SymbolicDynamics.FullShift.Subshift (ℕ → unitInterval) ℤ` for `natLimitShiftSet`. -/
def natLimitSubshift (sched : EtaSchedule) :
    SymbolicDynamics.FullShift.Subshift (ℕ → unitInterval) ℤ where
  carrier := natLimitShiftSet sched
  isClosed := isClosed_natLimitShiftSet sched
  mapsTo m _ hx := hilbertCubeShiftNat_zpow_eq_shift m _ ▸ mapsTo_zpow_natLimitShiftSet sched m hx
@[simp] theorem coe_natLimitSubshift (sched : EtaSchedule) :
    ((natLimitSubshift sched : SymbolicDynamics.FullShift.Subshift (ℕ → unitInterval) ℤ) :
      Set (ℤ → ℕ → unitInterval)) = natLimitShiftSet sched := rfl

/-- Compactness of `↥(natLimitShiftSet sched)`. -/
instance instCompactSpaceNatLimitShiftSet (sched : EtaSchedule) :
    CompactSpace ↥(natLimitShiftSet sched) :=
  isCompact_iff_compactSpace.mp (isClosed_natLimitShiftSet sched).isCompact
/-- Nonemptiness of `↥(natLimitShiftSet sched)`. -/
instance instNonemptyNatLimitShiftSet (sched : EtaSchedule) :
    Nonempty ↥(natLimitShiftSet sched) :=
  ((exists_mem_iInter_natZeroAlignedSet sched).mono
    (iInter_natZeroAlignedSet_subset_natLimitShiftSet sched)).to_subtype

/-- Restricted shift homeomorphism $\sigma|_X : X \simeq_t X$ on `↥(natLimitShiftSet sched)`. -/
def natSubshiftHomeomorph (sched : EtaSchedule) :
    ↥(natLimitShiftSet sched) ≃ₜ ↥(natLimitShiftSet sched) where
  toFun x := ⟨hilbertCubeShiftNat x.1, by simpa using mapsTo_zpow_natLimitShiftSet sched 1 x.2⟩
  invFun x := ⟨hilbertCubeShiftNat.symm x.1, by
    have heq : (hilbertCubeShiftNat ^ (-1 : ℤ)) x.1 = hilbertCubeShiftNat.symm x.1 := by
      ext n r; simp
    exact heq ▸ mapsTo_zpow_natLimitShiftSet sched (-1) x.2⟩
  left_inv x := Subtype.ext (hilbertCubeShiftNat.symm_apply_apply x.1)
  right_inv x := Subtype.ext (hilbertCubeShiftNat.apply_symm_apply x.1)
  continuous_toFun := (hilbertCubeShiftNat.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (hilbertCubeShiftNat.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =] theorem coe_natSubshiftHomeomorph (sched : EtaSchedule)
    (x : ↥(natLimitShiftSet sched)) :
    (natSubshiftHomeomorph sched x : ℤ → ℕ → unitInterval) = hilbertCubeShiftNat x.1 := rfl
@[simp, grind =] theorem coe_natSubshiftHomeomorph_symm (sched : EtaSchedule)
    (x : ↥(natLimitShiftSet sched)) :
    ((natSubshiftHomeomorph sched).symm x : ℤ → ℕ → unitInterval) =
      hilbertCubeShiftNat.symm x.1 := rfl
@[simp, grind =] theorem coe_natSubshiftHomeomorph_zpow (sched : EtaSchedule) (m : ℤ)
    (x : ↥(natLimitShiftSet sched)) :
    (((natSubshiftHomeomorph sched) ^ m) x : ℤ → ℕ → unitInterval) =
      (hilbertCubeShiftNat ^ m) x.1 :=
  (Function.Semiconj.homeomorph_zpow_right
    (u := (Subtype.val : ↥(natLimitShiftSet sched) → ℤ → ℕ → unitInterval)) (fun _ ↦ rfl) m).eq x
@[simp] theorem coe_natSubshiftHomeomorph_iterate (sched : EtaSchedule) (n : ℕ)
    (x : ↥(natLimitShiftSet sched)) :
    ((⇑(natSubshiftHomeomorph sched))^[n] x : ℤ → ℕ → unitInterval) =
      (⇑hilbertCubeShiftNat)^[n] x.1 :=
  (Function.Semiconj.iterate_right
    (f := (Subtype.val : ↥(natLimitShiftSet sched) → ℤ → ℕ → unitInterval)) (fun _ ↦ rfl) n).eq x

/-- Induced compatible metric on `↥(natLimitShiftSet sched)` restricting `natHilbertCubeDist`. -/
def natSubshiftDist (sched : EtaSchedule) (x y : ↥(natLimitShiftSet sched)) : ℝ :=
  natHilbertCubeDist x.1 y.1
/-- Definitional formula for `natSubshiftDist`. -/
theorem natSubshiftDist_def (sched : EtaSchedule) :
    natSubshiftDist sched = fun x y ↦ natHilbertCubeDist x.1 y.1 := rfl
@[simp, grind =] theorem natSubshiftDist_apply (sched : EtaSchedule)
    (x y : ↥(natLimitShiftSet sched)) :
    natSubshiftDist sched x y = natHilbertCubeDist x.1 y.1 := rfl

/-- `natSubshiftDist sched` is a topology-compatible metric on `↥(natLimitShiftSet sched)`. -/
theorem isCompatibleMetric_natSubshiftDist (sched : EtaSchedule) :
    TopologicalSpace.IsCompatibleMetric (natSubshiftDist sched) :=
  isCompatibleMetric_natHilbertCubeDist.comap Topology.IsEmbedding.subtypeVal

/-- Metrizability of `↥(natLimitShiftSet sched)`. -/
instance instMetrizableSpaceNatLimitShiftSet (sched : EtaSchedule) :
    TopologicalSpace.MetrizableSpace ↥(natLimitShiftSet sched) :=
  (isCompatibleMetric_natSubshiftDist sched).metrizableSpace

/-- Distance `natSubshiftDist` between forward iterates of `natSubshiftHomeomorph sched` in
terms of `natHilbertCubeDist` and `hilbertCubeShiftNat`. -/
theorem natSubshiftDist_iterate_natSubshiftHomeomorph (sched : EtaSchedule) (i : ℕ)
    (x y : ↥(natLimitShiftSet sched)) :
    natSubshiftDist sched ((⇑(natSubshiftHomeomorph sched))^[i] x)
      ((⇑(natSubshiftHomeomorph sched))^[i] y) =
      natHilbertCubeDist ((hilbertCubeShiftNat ^ (i : ℤ)) x.1)
        ((hilbertCubeShiftNat ^ (i : ℤ)) y.1) := by
  rw [natSubshiftDist_apply, coe_natSubshiftHomeomorph_iterate, coe_natSubshiftHomeomorph_iterate,
    ← Dynamics.homeomorph_zpow_natCast_eq_iterate, ← Dynamics.homeomorph_zpow_natCast_eq_iterate]

end

end Papers.arxiv_2102_10339
