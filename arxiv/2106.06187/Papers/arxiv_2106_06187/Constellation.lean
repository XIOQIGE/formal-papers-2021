module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Uday, Abhinav Kumar, L. Natarajan,
   "Non-orthogonal Multiple Access for Multi-cell Indoor VLC", arXiv:2106.06187 (v1),
   https://arxiv.org/abs/2106.06187. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06187.ChannelModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Cell NOMA-VLC Constellations, Zero-BER Conditions, Algorithm 1, and Normalization

This module formalizes the unipolar pulse-amplitude modulation (PAM) user constellations, the
noiseless zero-bit-error-rate (BER) decoding constraints, the constructive constellation
generation algorithm (Algorithm 1), average transmit power normalization, and peak transmit
power bounds from Section III.1 of Uday, Kumar, and Natarajan (`arXiv:2106.06187v1`).

## Main declarations

- `Papers.arxiv_2106_06187.UserConstellation` and `UserConstellation.IsUniformlySpaced`:
  $2^\eta$-ary ordered constellations with uniform adjacent spacing $\lambda > 0$ (Eq. (2)).
- `Papers.arxiv_2106_06187.MultiCellNomaAllocation`: unnormalized power allocations
  $(P_{1,1}, P_{1,2}, P_{2,2}, P_{2,3})$ across the two cells and three users.
- `Papers.arxiv_2106_06187.ZeroBerNoiselessConditionEq1`, `ZeroBerNoiselessConditionEq3`, and
  `ZeroBerDeltaCondition`: noiseless zero-BER conditions at $U_2$ (Eqs. (1) and (3)), their
  equivalence (`zeroBerEq1_iff_zeroBerEq3`, `zeroBerEq3_iff_zeroBerDelta`), and nearest-neighbor
  noiseless recovery (`noiseless_u2_nearest_neighbor`).
- `Papers.arxiv_2106_06187.algo1Allocation`: Algorithm 1 constellation construction and proofs
  of uniform spacing (`algo1Allocation_isOrdered`) and zero-BER admissibility
  (`algo1Allocation_zeroBerEq1`).
- `Papers.arxiv_2106_06187.MultiCellNomaAllocation.normalize`: transmit power normalization
  (Eqs. (4)–(5)) preserving average power $P$ (`normalize_cell1_avg_power`,
  `normalize_cell2_avg_power`), peak power bounds (Eqs. (6)–(7)), and zero-BER separation
  (`MultiCellNomaAllocation.normalize_zeroBerDelta_of_equal_sum`).

## Source correspondence

- `bare_jrnl_comsoc.tex` (Section III.1, lines 110–241; Eqs.
  `\label{ber_constr_1}`; Algorithm 1 `\label{algo_convnoma}`).
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2106_06187

/-! ### User constellations and uniform spacing (Eq. (2)) -/

/-- A $2^\eta$-ary unipolar constellation of allocated power levels $P_{i,w}^{u_w}$ for a user
with spectral efficiency $\eta$ bits per channel use (indexed by `Fin (2 ^ η)`). -/
@[ext]
structure UserConstellation (η : ℕ) where
  /-- Power level assigned to symbol index $u_w \in \{0, \dots, 2^\eta - 1\}$. -/
  power : Fin (2 ^ η) → ℝ

/-- Uniform constellation ordering and spacing condition from Eq. (2): $P_{i,w}^1 < P_{i,w}^2 <
\dots < P_{i,w}^{2^{\eta_w}}$ with
constant step size $|P_{i,w}^{u_w} - P_{i,w}^{u_w+1}| = \lambda_w > 0$. -/
def UserConstellation.IsUniformlySpaced {η : ℕ} (c : UserConstellation η) (step : ℝ) : Prop :=
  0 < step ∧
    ∀ (k : ℕ) (hk : k + 1 < 2 ^ η),
      c.power ⟨k + 1, hk⟩ - c.power ⟨k, Nat.lt_of_succ_lt hk⟩ = step

/-- Arithmetic progression formula $P(k) = P(0) + k \cdot \lambda$ for a uniformly spaced
constellation. -/
theorem UserConstellation.power_eq_of_isUniformlySpaced {η : ℕ} {c : UserConstellation η}
    {step : ℝ} (hc : c.IsUniformlySpaced step) (u : Fin (2 ^ η)) :
    c.power u = c.power ⟨0, Nat.two_pow_pos η⟩ + (u.1 : ℝ) * step := by
  rcases u with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hc.2 k hk
    have ih' := ih (Nat.lt_of_succ_lt hk)
    push_cast
    linarith

/-- A uniformly spaced constellation with positive step is strictly increasing in the symbol
index. -/
theorem UserConstellation.strictMono_of_isUniformlySpaced {η : ℕ} {c : UserConstellation η}
    {step : ℝ} (hc : c.IsUniformlySpaced step) : StrictMono c.power := by
  intro u v huv
  rw [c.power_eq_of_isUniformlySpaced hc u, c.power_eq_of_isUniformlySpaced hc v]
  have huv' : (u.1 : ℝ) < (v.1 : ℝ) := Nat.cast_lt.mpr huv
  nlinarith [hc.1]

/-- Absolute difference between consecutive constellation points equals `step` (Eq. (2)). -/
theorem UserConstellation.abs_sub_succ_of_isUniformlySpaced {η : ℕ} {c : UserConstellation η}
    {step : ℝ} (hc : c.IsUniformlySpaced step) (k : ℕ) (hk : k + 1 < 2 ^ η) :
    |c.power ⟨k, Nat.lt_of_succ_lt hk⟩ - c.power ⟨k + 1, hk⟩| = step := by
  have hdiff := hc.2 k hk
  rw [show c.power ⟨k, Nat.lt_of_succ_lt hk⟩ - c.power ⟨k + 1, hk⟩ = -step by linarith,
    abs_neg, abs_of_pos hc.1]

/-- Every point of a uniformly spaced constellation with positive initial level is positive. -/
theorem UserConstellation.power_pos_of_isUniformlySpaced {η : ℕ} {c : UserConstellation η}
    {step : ℝ} (hc : c.IsUniformlySpaced step)
    (h0 : 0 < c.power ⟨0, Nat.two_pow_pos η⟩) (u : Fin (2 ^ η)) :
    0 < c.power u := by
  rw [c.power_eq_of_isUniformlySpaced hc u]
  have hk : (0 : ℝ) ≤ (u.1 : ℝ) := Nat.cast_nonneg u.1
  nlinarith [hc.1]

/-- The first symbol ($u_w = 0$) achieves the minimum constellation power. -/
theorem UserConstellation.first_le_of_isUniformlySpaced {η : ℕ} {c : UserConstellation η}
    {step : ℝ} (hc : c.IsUniformlySpaced step) (u : Fin (2 ^ η)) :
    c.power ⟨0, Nat.two_pow_pos η⟩ ≤ c.power u :=
  (c.strictMono_of_isUniformlySpaced hc).monotone (Nat.zero_le u.1)

/-- The last symbol ($u_w = 2^\eta - 1$) achieves the maximum constellation power. -/
theorem UserConstellation.le_last_of_isUniformlySpaced {η : ℕ} {c : UserConstellation η}
    {step : ℝ} (hc : c.IsUniformlySpaced step) (u : Fin (2 ^ η)) :
    c.power u ≤ c.power ⟨2 ^ η - 1, Nat.sub_lt (Nat.two_pow_pos η) Nat.one_pos⟩ :=
  (c.strictMono_of_isUniformlySpaced hc).monotone (Nat.le_pred_of_lt u.2)

/-! ### Two-cell three-user NOMA power allocation and zero-BER conditions (Eqs. (1), (3)) -/

/-- Unnormalized power allocations $(P_{1,1}, P_{1,2}, P_{2,2}, P_{2,3})$ for the two-cell
three-user indoor VLC NOMA scheme of Section III.1. -/
@[ext]
structure MultiCellNomaAllocation (η₁ η₂ η₃ : ℕ) where
  /-- Constellation points $P_{1,1}^{u_1}$ allocated to cell-center user $U_1$ by Tx1. -/
  p11 : UserConstellation η₁
  /-- Constellation points $P_{1,2}^{u_2}$ allocated to cell-edge user $U_2$ by Tx1. -/
  p12 : UserConstellation η₂
  /-- Constellation points $P_{2,2}^{u_2}$ allocated to cell-edge user $U_2$ by Tx2. -/
  p22 : UserConstellation η₂
  /-- Constellation points $P_{2,3}^{u_3}$ allocated to cell-center user $U_3$ by Tx2. -/
  p23 : UserConstellation η₃

/-- All four user constellations satisfy the ordering and uniform spacing assumption (Eq. (2)). -/
def IsOrderedAllocation {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (lam1 lam12 lam22 lam3 : ℝ) : Prop :=
  alloc.p11.IsUniformlySpaced lam1 ∧
    alloc.p12.IsUniformlySpaced lam12 ∧
    alloc.p22.IsUniformlySpaced lam22 ∧
    alloc.p23.IsUniformlySpaced lam3

/-- All constellation points across both cells are strictly positive. -/
def IsPositiveAllocation {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃) : Prop :=
  (∀ u₁, 0 < alloc.p11.power u₁) ∧
    (∀ u₂, 0 < alloc.p12.power u₂) ∧
    (∀ u₂, 0 < alloc.p22.power u₂) ∧
    (∀ u₃, 0 < alloc.p23.power u₃)

/-- Combined noiseless received signal component $\Delta_{U_2}^{u_2} =
P_{1,2}^{u_2} h_{21} + P_{2,2}^{u_2} h_{22}$ intended for the cell-edge user $U_2$. -/
def u2Signal {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (u₂ : Fin (2 ^ η₂)) : ℝ :=
  alloc.p12.power u₂ * ch.h21 + alloc.p22.power u₂ * ch.h22

/-- Definitional unfolding of `u2Signal`. -/
theorem u2Signal_def {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (u₂ : Fin (2 ^ η₂)) :
    u2Signal alloc ch u₂ = alloc.p12.power u₂ * ch.h21 + alloc.p22.power u₂ * ch.h22 := rfl

/-- Twice the peak interference $\Delta = 2 P_{1,1}^{2^{\eta_1}} h_{21} +
2 P_{2,3}^{2^{\eta_3}} h_{22}$ treated as noise during direct decoding at $U_2$. -/
def u2MaxInterference {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) : ℝ :=
  2 * (alloc.p11.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩ * ch.h21) +
    2 * (alloc.p23.power ⟨2 ^ η₃ - 1, Nat.sub_lt (Nat.two_pow_pos η₃) Nat.one_pos⟩ * ch.h22)

/-- Definitional unfolding of `u2MaxInterference`. -/
theorem u2MaxInterference_def {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) :
    u2MaxInterference alloc ch =
      2 * (alloc.p11.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩ * ch.h21) +
        2 * (alloc.p23.power ⟨2 ^ η₃ - 1, Nat.sub_lt (Nat.two_pow_pos η₃) Nat.one_pos⟩ * ch.h22) :=
  rfl

/-- Zero-BER condition under noiseless channel and perfect CSI from Eq. (1): for every adjacent
pair $(u_2, u_2 + 1)$, the peak received power at
$U_2$ lies strictly below the midpoint of consecutive $U_2$ signal levels. -/
def ZeroBerNoiselessConditionEq1 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < 2 ^ η₂),
    alloc.p12.power ⟨k, Nat.lt_of_succ_lt hk⟩ * ch.h21 +
        alloc.p22.power ⟨k, Nat.lt_of_succ_lt hk⟩ * ch.h22 +
        (Finset.univ.sup' Finset.univ_nonempty fun u₁ : Fin (2 ^ η₁) ↦
          alloc.p11.power u₁ * ch.h21) +
        (Finset.univ.sup' Finset.univ_nonempty fun u₃ : Fin (2 ^ η₃) ↦
          alloc.p23.power u₃ * ch.h22) <
      ((alloc.p12.power ⟨k + 1, hk⟩ * ch.h21 + alloc.p22.power ⟨k + 1, hk⟩ * ch.h22) +
          (alloc.p12.power ⟨k, Nat.lt_of_succ_lt hk⟩ * ch.h21 +
            alloc.p22.power ⟨k, Nat.lt_of_succ_lt hk⟩ * ch.h22)) / 2

/-- Simplified zero-BER condition from Eq. (3). -/
def ZeroBerNoiselessConditionEq3 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < 2 ^ η₂),
    (alloc.p12.power ⟨k, Nat.lt_of_succ_lt hk⟩ * ch.h21 +
          alloc.p22.power ⟨k, Nat.lt_of_succ_lt hk⟩ * ch.h22) / 2 +
        alloc.p11.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩ * ch.h21 +
        alloc.p23.power ⟨2 ^ η₃ - 1, Nat.sub_lt (Nat.two_pow_pos η₃) Nat.one_pos⟩ * ch.h22 <
      (alloc.p12.power ⟨k + 1, hk⟩ * ch.h21 + alloc.p22.power ⟨k + 1, hk⟩ * ch.h22) / 2

/-- Separation condition $\Delta_{U_2}^{u_2 + 1} > \Delta_{U_2}^{u_2} + \Delta$ from Section III.1
(line 216). -/
def ZeroBerDeltaCondition {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < 2 ^ η₂),
    u2Signal alloc ch ⟨k, Nat.lt_of_succ_lt hk⟩ + u2MaxInterference alloc ch <
      u2Signal alloc ch ⟨k + 1, hk⟩

/-- Under constellation ordering (Eq. (2)) and $h_{21} > 0$,
$\max_{u_1} \{ P_{1,1}^{u_1} h_{21} \} = P_{1,1}^{2^{\eta_1}} h_{21}$ (line 175). -/
theorem sup'_p11_mul_h21_eq {η₁ : ℕ} {p11 : UserConstellation η₁} {lam1 h21 : ℝ}
    (hp11 : p11.IsUniformlySpaced lam1) (hh21 : 0 < h21) :
    (Finset.univ.sup' Finset.univ_nonempty fun u₁ : Fin (2 ^ η₁) ↦ p11.power u₁ * h21) =
      p11.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩ * h21 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun u₁ _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (p11.le_last_of_isUniformlySpaced hp11 u₁) hh21.le
  · exact Finset.le_sup' (f := fun u₁ : Fin (2 ^ η₁) ↦ p11.power u₁ * h21)
      (Finset.mem_univ ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩)

/-- Under constellation ordering (Eq. (2)) and $h_{22} > 0$,
$\max_{u_3} \{ P_{2,3}^{u_3} h_{22} \} = P_{2,3}^{2^{\eta_3}} h_{22}$ (line 179). -/
theorem sup'_p23_mul_h22_eq {η₃ : ℕ} {p23 : UserConstellation η₃} {lam3 h22 : ℝ}
    (hp23 : p23.IsUniformlySpaced lam3) (hh22 : 0 < h22) :
    (Finset.univ.sup' Finset.univ_nonempty fun u₃ : Fin (2 ^ η₃) ↦ p23.power u₃ * h22) =
      p23.power ⟨2 ^ η₃ - 1, Nat.sub_lt (Nat.two_pow_pos η₃) Nat.one_pos⟩ * h22 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun u₃ _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (p23.le_last_of_isUniformlySpaced hp23 u₃) hh22.le
  · exact Finset.le_sup' (f := fun u₃ : Fin (2 ^ η₃) ↦ p23.power u₃ * h22)
      (Finset.mem_univ ⟨2 ^ η₃ - 1, Nat.sub_lt (Nat.two_pow_pos η₃) Nat.one_pos⟩)

/-- Equivalence between the zero-BER condition Eq. (1) and the
simplified form Eq. (3) under Eq. (2) and positive channel gains. -/
theorem zeroBerEq1_iff_zeroBerEq3 {η₁ η₂ η₃ : ℕ} {alloc : MultiCellNomaAllocation η₁ η₂ η₃}
    {ch : TwoCellVlcChannel} {lam1 lam12 lam22 lam3 : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hh21 : 0 < ch.h21) (hh22 : 0 < ch.h22) :
    ZeroBerNoiselessConditionEq1 alloc ch ↔ ZeroBerNoiselessConditionEq3 alloc ch := by
  unfold ZeroBerNoiselessConditionEq1 ZeroBerNoiselessConditionEq3
  rw [sup'_p11_mul_h21_eq hord.1 hh21, sup'_p23_mul_h22_eq hord.2.2.2 hh22]
  constructor <;> intro h k hk <;> have h' := h k hk <;> linarith

/-- Equivalence between Eq. (3) and the consecutive signal separation
inequality $\Delta_{U_2}^{u_2 + 1} > \Delta_{U_2}^{u_2} + \Delta$. -/
theorem zeroBerEq3_iff_zeroBerDelta {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) :
    ZeroBerNoiselessConditionEq3 alloc ch ↔ ZeroBerDeltaCondition alloc ch := by
  unfold ZeroBerNoiselessConditionEq3 ZeroBerDeltaCondition u2Signal u2MaxInterference
  constructor <;> intro h k hk <;> have h' := h k hk <;> linarith

/-- Noiseless zero-error decodability at $U_2$: if `ZeroBerDeltaCondition` holds with positive
constellations and positive channel gains $h_{21}, h_{22}$, then for any transmitted triple
$(u_1, u_2, u_3)$, the noiseless received signal
$y_2 = \Delta_{U_2}^{u_2} + P_{1,1}^{u_1} h_{21} + P_{2,3}^{u_3} h_{22}$ is strictly closer to
$\Delta_{U_2}^{u_2}$ than to $\Delta_{U_2}^{v_2}$ for every $v_2 \neq u_2$. -/
theorem noiseless_u2_nearest_neighbor {η₁ η₂ η₃ : ℕ}
    {alloc : MultiCellNomaAllocation η₁ η₂ η₃} {ch : TwoCellVlcChannel}
    {lam1 lam12 lam22 lam3 : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hpos : IsPositiveAllocation alloc)
    (hh21 : 0 < ch.h21) (hh22 : 0 < ch.h22)
    (hber : ZeroBerDeltaCondition alloc ch)
    (u₁ : Fin (2 ^ η₁)) (u₂ v₂ : Fin (2 ^ η₂)) (u₃ : Fin (2 ^ η₃)) (hne : v₂ ≠ u₂) :
    let y₂ := u2Signal alloc ch u₂ + (alloc.p11.power u₁ * ch.h21 + alloc.p23.power u₃ * ch.h22)
    |y₂ - u2Signal alloc ch u₂| < |y₂ - u2Signal alloc ch v₂| := by
  intro y₂
  set interf := alloc.p11.power u₁ * ch.h21 + alloc.p23.power u₃ * ch.h22
  have hinterf_pos : 0 < interf := by
    have := hpos.1 u₁
    have := hpos.2.2.2 u₃
    positivity
  have hinterf_le : 2 * interf ≤ u2MaxInterference alloc ch := by
    unfold u2MaxInterference
    have h1 := alloc.p11.le_last_of_isUniformlySpaced hord.1 u₁
    have h3 := alloc.p23.le_last_of_isUniformlySpaced hord.2.2.2 u₃
    nlinarith
  have hsig_mono : StrictMono (u2Signal alloc ch) := by
    intro a b hab
    unfold u2Signal
    have ha := alloc.p12.strictMono_of_isUniformlySpaced hord.2.1 hab
    have hb := alloc.p22.strictMono_of_isUniformlySpaced hord.2.2.1 hab
    nlinarith
  have hy_sub : y₂ - u2Signal alloc ch u₂ = interf := by ring
  rw [hy_sub, abs_of_pos hinterf_pos]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hv_succ : v₂.1 + 1 < 2 ^ η₂ := by omega
    have hsucc_le : u2Signal alloc ch ⟨v₂.1 + 1, hv_succ⟩ ≤ u2Signal alloc ch u₂ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
      · have hfin : (⟨v₂.1 + 1, hv_succ⟩ : Fin (2 ^ η₂)) = u₂ := Fin.ext heq
        rw [hfin]
      · exact (hsig_mono hlt2).le
    have hstep := hber v₂.1 hv_succ
    have hlt_sig : u2Signal alloc ch v₂ < y₂ := by linarith
    rw [abs_of_pos (sub_pos.mpr hlt_sig)]
    linarith
  · have hu_succ : u₂.1 + 1 < 2 ^ η₂ := by omega
    have hle_pred : u2Signal alloc ch ⟨u₂.1 + 1, hu_succ⟩ ≤ u2Signal alloc ch v₂ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt2
      · have hfin : (⟨u₂.1 + 1, hu_succ⟩ : Fin (2 ^ η₂)) = v₂ := Fin.ext heq
        rw [hfin]
      · exact (hsig_mono hlt2).le
    have hstep := hber u₂.1 hu_succ
    have hgt_sig : y₂ < u2Signal alloc ch v₂ := by linarith
    rw [abs_of_neg (sub_neg.mpr hgt_sig)]
    linarith

/-! ### Algorithm 1 constellation construction -/

/-- Constructive constellation allocation generated by Algorithm 1:
- $P_{1,1}^{u_1} = u_1 + 1$ for $u_1 \in \{0, \dots, 2^{\eta_1} - 1\}$ ($1, \dots, 2^{\eta_1}$),
- $P_{2,3}^{u_3} = u_3 + 1$ for $u_3 \in \{0, \dots, 2^{\eta_3} - 1\}$ ($1, \dots, 2^{\eta_3}$),
- $P_{1,2}^{u_2} = (2^{\eta_1} + 1) + u_2 (2 \cdot 2^{\eta_1} + 1)$,
- $P_{2,2}^{u_2} = (2^{\eta_3} + 1) + u_2 (2 \cdot 2^{\eta_3} + 1)$. -/
def algo1Allocation (η₁ η₂ η₃ : ℕ) : MultiCellNomaAllocation η₁ η₂ η₃ where
  p11 := ⟨fun u₁ ↦ (u₁.1 : ℝ) + 1⟩
  p12 := ⟨fun u₂ ↦ ((2 ^ η₁ : ℕ) : ℝ) + 1 + (u₂.1 : ℝ) * (2 * ((2 ^ η₁ : ℕ) : ℝ) + 1)⟩
  p22 := ⟨fun u₂ ↦ ((2 ^ η₃ : ℕ) : ℝ) + 1 + (u₂.1 : ℝ) * (2 * ((2 ^ η₃ : ℕ) : ℝ) + 1)⟩
  p23 := ⟨fun u₃ ↦ (u₃.1 : ℝ) + 1⟩

/-- Initial constellation level $P_{1,2}^1 = 2^{\eta_1} + 1$ from Step 3 of Algorithm 1. -/
theorem algo1Allocation_p12_zero (η₁ η₂ η₃ : ℕ) :
    (algo1Allocation η₁ η₂ η₃).p12.power ⟨0, Nat.two_pow_pos η₂⟩ =
      ((2 ^ η₁ : ℕ) : ℝ) + 1 := by
  simp [algo1Allocation]

/-- Initial constellation level $P_{2,2}^1 = 2^{\eta_3} + 1$ from Step 3 of Algorithm 1. -/
theorem algo1Allocation_p22_zero (η₁ η₂ η₃ : ℕ) :
    (algo1Allocation η₁ η₂ η₃).p22.power ⟨0, Nat.two_pow_pos η₂⟩ =
      ((2 ^ η₃ : ℕ) : ℝ) + 1 := by
  simp [algo1Allocation]

/-- Step 5–6 recurrence property of Algorithm 1: before the unit increment in Step 6, the
incremental signal step equals $\Delta$, and after the unit increment in Step 6,
$\Delta_{U_2}^{u_2 + 1} = \Delta_{U_2}^{u_2} + \Delta + h_{21} + h_{22}$. -/
theorem algo1Allocation_step5_6_recurrence (η₁ η₂ η₃ : ℕ) (ch : TwoCellVlcChannel)
    (k : ℕ) (hk : k + 1 < 2 ^ η₂) :
    let a := algo1Allocation η₁ η₂ η₃
    u2Signal a ch ⟨k + 1, hk⟩ - u2Signal a ch ⟨k, Nat.lt_of_succ_lt hk⟩ =
      u2MaxInterference a ch + ch.h21 + ch.h22 := by
  intro a
  dsimp only [a]
  unfold u2Signal u2MaxInterference algo1Allocation
  dsimp only
  have hlast1 : ((2 ^ η₁ - 1 : ℕ) : ℝ) + 1 = ((2 ^ η₁ : ℕ) : ℝ) := by
    have hpos : 1 ≤ 2 ^ η₁ := Nat.one_le_two_pow
    rw [Nat.cast_sub hpos, Nat.cast_one]
    ring
  have hlast3 : ((2 ^ η₃ - 1 : ℕ) : ℝ) + 1 = ((2 ^ η₃ : ℕ) : ℝ) := by
    have hpos : 1 ≤ 2 ^ η₃ := Nat.one_le_two_pow
    rw [Nat.cast_sub hpos, Nat.cast_one]
    ring
  rw [hlast1, hlast3]
  push_cast
  ring

/-- Algorithm 1 produces uniformly spaced constellations satisfying Eq. (2) with steps
$\lambda_1 = 1$, $\lambda_{1,2} = 2^{\eta_1+1} + 1$, $\lambda_{2,2} = 2^{\eta_3+1} + 1$, and
$\lambda_3 = 1$. -/
theorem algo1Allocation_isOrdered (η₁ η₂ η₃ : ℕ) :
    IsOrderedAllocation (algo1Allocation η₁ η₂ η₃)
      1 (2 * ((2 ^ η₁ : ℕ) : ℝ) + 1) (2 * ((2 ^ η₃ : ℕ) : ℝ) + 1) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨zero_lt_one, fun k hk ↦ ?_⟩
    simp only [algo1Allocation, Nat.cast_add, Nat.cast_one]
    ring
  · refine ⟨by positivity, fun k hk ↦ ?_⟩
    simp only [algo1Allocation, Nat.cast_add, Nat.cast_one]
    ring
  · refine ⟨by positivity, fun k hk ↦ ?_⟩
    simp only [algo1Allocation, Nat.cast_add, Nat.cast_one]
    ring
  · refine ⟨zero_lt_one, fun k hk ↦ ?_⟩
    simp only [algo1Allocation, Nat.cast_add, Nat.cast_one]
    ring

/-- Every constellation point produced by Algorithm 1 is strictly positive. -/
theorem algo1Allocation_isPositive (η₁ η₂ η₃ : ℕ) :
    IsPositiveAllocation (algo1Allocation η₁ η₂ η₃) := by
  refine ⟨fun u₁ ↦ ?_, fun u₂ ↦ ?_, fun u₂ ↦ ?_, fun u₃ ↦ ?_⟩ <;>
    simp only [algo1Allocation] <;> positivity

/-- Algorithm 1 satisfies `ZeroBerDeltaCondition` for positive channel gains
$h_{21}, h_{22}$. -/
theorem algo1Allocation_zeroBerDelta (η₁ η₂ η₃ : ℕ) {ch : TwoCellVlcChannel}
    (hh21 : 0 < ch.h21) (hh22 : 0 < ch.h22) :
    ZeroBerDeltaCondition (algo1Allocation η₁ η₂ η₃) ch := by
  intro k hk
  have hrec := algo1Allocation_step5_6_recurrence η₁ η₂ η₃ ch k hk
  linarith

/-- Algorithm 1 satisfies the zero-BER condition Eq. (1) for all
positive channel gains $h_{21}, h_{22}$. -/
theorem algo1Allocation_zeroBerEq1 (η₁ η₂ η₃ : ℕ) {ch : TwoCellVlcChannel}
    (hh21 : 0 < ch.h21) (hh22 : 0 < ch.h22) :
    ZeroBerNoiselessConditionEq1 (algo1Allocation η₁ η₂ η₃) ch := by
  rw [zeroBerEq1_iff_zeroBerEq3 (algo1Allocation_isOrdered η₁ η₂ η₃) hh21 hh22,
    zeroBerEq3_iff_zeroBerDelta]
  exact algo1Allocation_zeroBerDelta η₁ η₂ η₃ hh21 hh22

/-! ### Transmit power normalization (Eqs. (4)–(5)) and peak power bounds (Eqs. (6)–(7)) -/

/-- Total unnormalized constellation sum $\sum_{u_1=1}^{2^{\eta_1}} \sum_{u_2=1}^{2^{\eta_2}}
(P_{1,1}^{u_1} + P_{1,2}^{u_2})$ in Cell 1 (denominator of Eq. (4)). -/
def MultiCellNomaAllocation.cell1Sum {η₁ η₂ η₃ : ℕ}
    (alloc : MultiCellNomaAllocation η₁ η₂ η₃) : ℝ :=
  ∑ u₁ : Fin (2 ^ η₁), ∑ u₂ : Fin (2 ^ η₂), (alloc.p11.power u₁ + alloc.p12.power u₂)

/-- Total unnormalized constellation sum $\sum_{u_3=1}^{2^{\eta_3}} \sum_{u_2=1}^{2^{\eta_2}}
(P_{2,3}^{u_3} + P_{2,2}^{u_2})$ in Cell 2 (denominator of Eq. (5)). -/
def MultiCellNomaAllocation.cell2Sum {η₁ η₂ η₃ : ℕ}
    (alloc : MultiCellNomaAllocation η₁ η₂ η₃) : ℝ :=
  ∑ u₃ : Fin (2 ^ η₃), ∑ u₂ : Fin (2 ^ η₂), (alloc.p23.power u₃ + alloc.p22.power u₂)

/-- Positive allocation implies strict positivity of `cell1Sum`. -/
theorem MultiCellNomaAllocation.cell1Sum_pos {η₁ η₂ η₃ : ℕ}
    {alloc : MultiCellNomaAllocation η₁ η₂ η₃} (hpos : IsPositiveAllocation alloc) :
    0 < alloc.cell1Sum := by
  unfold MultiCellNomaAllocation.cell1Sum
  refine Finset.sum_pos (fun u₁ _ ↦ Finset.sum_pos (fun u₂ _ ↦ ?_) Finset.univ_nonempty)
    Finset.univ_nonempty
  linarith [hpos.1 u₁, hpos.2.1 u₂]

/-- Positive allocation implies strict positivity of `cell2Sum`. -/
theorem MultiCellNomaAllocation.cell2Sum_pos {η₁ η₂ η₃ : ℕ}
    {alloc : MultiCellNomaAllocation η₁ η₂ η₃} (hpos : IsPositiveAllocation alloc) :
    0 < alloc.cell2Sum := by
  unfold MultiCellNomaAllocation.cell2Sum
  refine Finset.sum_pos (fun u₃ _ ↦ Finset.sum_pos (fun u₂ _ ↦ ?_) Finset.univ_nonempty)
    Finset.univ_nonempty
  linarith [hpos.2.2.2 u₃, hpos.2.2.1 u₂]

/-- Transmit power normalization from Eqs. (4) and (5), scaling Cell 1 by $2^{\eta_1 + \eta_2} P
/ \mathrm{cell1Sum}$ and Cell 2
by $2^{\eta_2 + \eta_3} P / \mathrm{cell2Sum}$. -/
def MultiCellNomaAllocation.normalize {η₁ η₂ η₃ : ℕ}
    (alloc : MultiCellNomaAllocation η₁ η₂ η₃) (P : ℝ) :
    MultiCellNomaAllocation η₁ η₂ η₃ where
  p11 := ⟨fun u₁ ↦ (((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) * alloc.p11.power u₁⟩
  p12 := ⟨fun u₂ ↦ (((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) * alloc.p12.power u₂⟩
  p22 := ⟨fun u₂ ↦ (((2 ^ (η₂ + η₃) : ℕ) : ℝ) * P / alloc.cell2Sum) * alloc.p22.power u₂⟩
  p23 := ⟨fun u₃ ↦ (((2 ^ (η₂ + η₃) : ℕ) : ℝ) * P / alloc.cell2Sum) * alloc.p23.power u₃⟩

/-- Average transmit power per channel use in Cell 1 after normalization (Eq. (4)) equals $P$. -/
theorem MultiCellNomaAllocation.normalize_cell1_avg_power {η₁ η₂ η₃ : ℕ}
    {alloc : MultiCellNomaAllocation η₁ η₂ η₃} (hpos : IsPositiveAllocation alloc) (P : ℝ) :
    ((alloc.normalize P).cell1Sum) / ((2 ^ (η₁ + η₂) : ℕ) : ℝ) = P := by
  have hsum_ne : alloc.cell1Sum ≠ 0 := (alloc.cell1Sum_pos hpos).ne'
  have hpow_ne : ((2 ^ (η₁ + η₂) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  have hfactor : (alloc.normalize P).cell1Sum =
      (((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) * alloc.cell1Sum := by
    conv_lhs => unfold MultiCellNomaAllocation.cell1Sum MultiCellNomaAllocation.normalize
    dsimp only
    simp_rw [← mul_add, ← Finset.mul_sum]
    rfl
  rw [hfactor, div_mul_cancel₀ _ hsum_ne, mul_div_cancel_left₀ _ hpow_ne]

/-- Average transmit power per channel use in Cell 2 after normalization (Eq. (5)) equals $P$. -/
theorem MultiCellNomaAllocation.normalize_cell2_avg_power {η₁ η₂ η₃ : ℕ}
    {alloc : MultiCellNomaAllocation η₁ η₂ η₃} (hpos : IsPositiveAllocation alloc) (P : ℝ) :
    ((alloc.normalize P).cell2Sum) / ((2 ^ (η₂ + η₃) : ℕ) : ℝ) = P := by
  have hsum_ne : alloc.cell2Sum ≠ 0 := (alloc.cell2Sum_pos hpos).ne'
  have hpow_ne : ((2 ^ (η₂ + η₃) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  have hfactor : (alloc.normalize P).cell2Sum =
      (((2 ^ (η₂ + η₃) : ℕ) : ℝ) * P / alloc.cell2Sum) * alloc.cell2Sum := by
    conv_lhs => unfold MultiCellNomaAllocation.cell2Sum MultiCellNomaAllocation.normalize
    dsimp only
    simp_rw [← mul_add, ← Finset.mul_sum]
    rfl
  rw [hfactor, div_mul_cancel₀ _ hsum_ne, mul_div_cancel_left₀ _ hpow_ne]

/-- Peak transmit power $P_1 = \widetilde{P_{1,1}^{2^{\eta_1}}} + \widetilde{P_{1,2}^{2^{\eta_2}}}$
required by Tx1 (Eq. (6)). -/
def MultiCellNomaAllocation.cell1PeakPower {η₁ η₂ η₃ : ℕ}
    (alloc : MultiCellNomaAllocation η₁ η₂ η₃) : ℝ :=
  alloc.p11.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩ +
    alloc.p12.power ⟨2 ^ η₂ - 1, Nat.sub_lt (Nat.two_pow_pos η₂) Nat.one_pos⟩

/-- Peak transmit power $P_2 = \widetilde{P_{2,3}^{2^{\eta_3}}} + \widetilde{P_{2,2}^{2^{\eta_2}}}$
required by Tx2 (Eq. (7)). -/
def MultiCellNomaAllocation.cell2PeakPower {η₁ η₂ η₃ : ℕ}
    (alloc : MultiCellNomaAllocation η₁ η₂ η₃) : ℝ :=
  alloc.p23.power ⟨2 ^ η₃ - 1, Nat.sub_lt (Nat.two_pow_pos η₃) Nat.one_pos⟩ +
    alloc.p22.power ⟨2 ^ η₂ - 1, Nat.sub_lt (Nat.two_pow_pos η₂) Nat.one_pos⟩

/-- Normalization preserves constellation ordering and uniform spacing (Eq. (2)) for $P > 0$. -/
theorem MultiCellNomaAllocation.normalize_isOrdered {η₁ η₂ η₃ : ℕ}
    {alloc : MultiCellNomaAllocation η₁ η₂ η₃} {lam1 lam12 lam22 lam3 P : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hpos : IsPositiveAllocation alloc) (hP : 0 < P) :
    let c1 := ((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum
    let c2 := ((2 ^ (η₂ + η₃) : ℕ) : ℝ) * P / alloc.cell2Sum
    IsOrderedAllocation (alloc.normalize P) (c1 * lam1) (c1 * lam12) (c2 * lam22) (c2 * lam3) := by
  intro c1 c2
  have hc1 : 0 < c1 := div_pos (mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos _)) hP)
    (alloc.cell1Sum_pos hpos)
  have hc2 : 0 < c2 := div_pos (mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos _)) hP)
    (alloc.cell2Sum_pos hpos)
  refine ⟨⟨mul_pos hc1 hord.1.1, fun k hk ↦ ?_⟩, ⟨mul_pos hc1 hord.2.1.1, fun k hk ↦ ?_⟩,
    ⟨mul_pos hc2 hord.2.2.1.1, fun k hk ↦ ?_⟩, ⟨mul_pos hc2 hord.2.2.2.1, fun k hk ↦ ?_⟩⟩ <;>
    simp only [MultiCellNomaAllocation.normalize]
  · rw [← mul_sub, hord.1.2 k hk]
  · rw [← mul_sub, hord.2.1.2 k hk]
  · rw [← mul_sub, hord.2.2.1.2 k hk]
  · rw [← mul_sub, hord.2.2.2.2 k hk]

/-- Peak transmit power bound Eq. (6): in every channel use,
$\widetilde{P_{1,1}^{u_1}} + \widetilde{P_{1,2}^{u_2}} \le P_1$. -/
theorem MultiCellNomaAllocation.normalize_cell1_peak_le {η₁ η₂ η₃ : ℕ}
    {alloc : MultiCellNomaAllocation η₁ η₂ η₃} {lam1 lam12 lam22 lam3 P : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hpos : IsPositiveAllocation alloc) (hP : 0 < P)
    (u₁ : Fin (2 ^ η₁)) (u₂ : Fin (2 ^ η₂)) :
    (alloc.normalize P).p11.power u₁ + (alloc.normalize P).p12.power u₂ ≤
      (alloc.normalize P).cell1PeakPower := by
  have hord' := alloc.normalize_isOrdered hord hpos hP
  exact add_le_add ((alloc.normalize P).p11.le_last_of_isUniformlySpaced hord'.1 u₁)
    ((alloc.normalize P).p12.le_last_of_isUniformlySpaced hord'.2.1 u₂)

/-- Peak transmit power bound Eq. (7): in every channel use,
$\widetilde{P_{2,3}^{u_3}} + \widetilde{P_{2,2}^{u_2}} \le P_2$. -/
theorem MultiCellNomaAllocation.normalize_cell2_peak_le {η₁ η₂ η₃ : ℕ}
    {alloc : MultiCellNomaAllocation η₁ η₂ η₃} {lam1 lam12 lam22 lam3 P : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hpos : IsPositiveAllocation alloc) (hP : 0 < P)
    (u₂ : Fin (2 ^ η₂)) (u₃ : Fin (2 ^ η₃)) :
    (alloc.normalize P).p23.power u₃ + (alloc.normalize P).p22.power u₂ ≤
      (alloc.normalize P).cell2PeakPower := by
  have hord' := alloc.normalize_isOrdered hord hpos hP
  exact add_le_add ((alloc.normalize P).p23.le_last_of_isUniformlySpaced hord'.2.2.2 u₃)
    ((alloc.normalize P).p22.le_last_of_isUniformlySpaced hord'.2.2.1 u₂)

/-- Normalization preserves the zero-BER separation condition `ZeroBerDeltaCondition` when the
two cells share equal constellation sums (as in symmetric spectral efficiencies $\eta_1 = \eta_3$
under Algorithm 1) or whenever $c_1 \Delta_1 + c_2 \Delta_2$ remains strictly smaller than
the scaled signal step. -/
theorem MultiCellNomaAllocation.normalize_zeroBerDelta_of_equal_sum {η₁ η₂ η₃ : ℕ}
    {alloc : MultiCellNomaAllocation η₁ η₂ η₃} {ch : TwoCellVlcChannel} (P : ℝ)
    (hpos : IsPositiveAllocation alloc) (hP : 0 < P)
    (heq : alloc.cell1Sum = alloc.cell2Sum) (hη : η₁ = η₃)
    (hber : ZeroBerDeltaCondition alloc ch) :
    ZeroBerDeltaCondition (alloc.normalize P) ch := by
  intro k hk
  have hexp : η₁ + η₂ = η₂ + η₃ := by omega
  have hc : ((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum =
      ((2 ^ (η₂ + η₃) : ℕ) : ℝ) * P / alloc.cell2Sum := by
    rw [heq, hexp]
  have hc_pos : 0 < ((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum :=
    div_pos (mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos _)) hP) (alloc.cell1Sum_pos hpos)
  unfold u2Signal u2MaxInterference MultiCellNomaAllocation.normalize
  dsimp only
  rw [← hc]
  have hstep := hber k hk
  unfold u2Signal u2MaxInterference at hstep
  have h1 : (((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) *
        alloc.p12.power ⟨k, Nat.lt_of_succ_lt hk⟩ * ch.h21 +
      (((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) *
        alloc.p22.power ⟨k, Nat.lt_of_succ_lt hk⟩ * ch.h22 +
      (2 * ((((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) *
        alloc.p11.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩ * ch.h21) +
       2 * ((((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) *
        alloc.p23.power ⟨2 ^ η₃ - 1, Nat.sub_lt (Nat.two_pow_pos η₃) Nat.one_pos⟩ * ch.h22)) =
      (((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) *
        (alloc.p12.power ⟨k, Nat.lt_of_succ_lt hk⟩ * ch.h21 +
         alloc.p22.power ⟨k, Nat.lt_of_succ_lt hk⟩ * ch.h22 +
         (2 * (alloc.p11.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩ * ch.h21) +
          2 * (alloc.p23.power ⟨2 ^ η₃ - 1, Nat.sub_lt (Nat.two_pow_pos η₃) Nat.one_pos⟩ *
            ch.h22))) := by ring
  have h2 : (((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) *
        alloc.p12.power ⟨k + 1, hk⟩ * ch.h21 +
      (((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) *
        alloc.p22.power ⟨k + 1, hk⟩ * ch.h22 =
      (((2 ^ (η₁ + η₂) : ℕ) : ℝ) * P / alloc.cell1Sum) *
        (alloc.p12.power ⟨k + 1, hk⟩ * ch.h21 + alloc.p22.power ⟨k + 1, hk⟩ * ch.h22) := by ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left hstep hc_pos

end Papers.arxiv_2106_06187

end
