module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Weng, Yang Yu, "Labor-right
   Protecting Dispatch of Meal Delivery Platforms", arXiv:2109.14156 (v1),
   https://arxiv.org/abs/2109.14156. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14156.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ENat.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2109_14156.Stationary

/-!
# Policy Improvement Using Restaurant Queue Information

Formalizes Section 4.2, the corresponding appendix proof, and the Section 6.2 policy-improvement
benchmark of Weng–Yu (`arXiv:2109.14156v1`) under standard Lean axioms. When a restaurant lowers
its disclosure threshold from $M$ to $m < M$, Algorithm 2 (`policyImproveTau`) constructs a new
dispatch rate vector $\vec{\tau}$ that couples the decoupled 1D stationary distribution at
state $m$, preserves expected rider waiting time, and weakly reduces expected order waiting time,
with strict improvement unless the shifted tail weights already decay geometrically at the maximum
dispatch rate $\Lambda$.

## Main declarations

- **Normalization mass and admissibility**: `policyImproveNormSum_pos`,
  `rho_div_le_policyImproveNormSum`, `one_div_le_policyImproveNormSum`,
  `policyImproveTau_one_pos`, `policyImproveTau_one_le`, `stationaryTailSum_policyImproveTau`,
  `isStableDispatch_policyImproveTau`, `isDispatchPolicy_policyImproveTau`,
  `summable_decoupledPosMean_policyImproveTau`.
- **Coupling at threshold $m$ and rider-wait invariance**: `stationaryNormConst_eq_ratio`,
  `stationaryNormConst_policyImproveTau`, `decoupledDist1D_policyImproveTau_eq_of_le`,
  `expectedRiderWait_policyImproveTau`.
- **Order-wait improvement and equality characterization**:
  `expectedOrderWait_policyImproveTau_le`, `expectedOrderWait_policyImproveTau_eq_iff`,
  `expectedOrderWait_policyImproveTau_eq_only_if`, `isWaitFeasible_policyImproveTau`.
- **Infinite-threshold specialization ($M = \infty$)**:
  `expectedOrderWait_policyImproveTau_top_le`, `expectedRiderWait_policyImproveTau_top`,
  `expectedOrderWait_policyImproveTau_top_eq_iff`, `isWaitFeasible_policyImproveTau_top`.
- **Concrete intended-domain witness**: `policyImprove_strict_improvement_witness`.

## Source correspondence

Corresponds to Section 4.2 (`main.tex:276-304`, ``,
``, `\eqref{eq:policy-improve}`, and Remark 1 at `main.tex:301-303`),
`appendix.tex:106-145` (`\eqref{eq:optimize-delay}`), and Section 6.2 (`main.tex:332-340`),
formalized for `arXiv:2109.14156v1`.

## Formalization Notes

None. Note that `main.tex:296-299` states the equality condition as "only if"
(`expectedOrderWait_policyImproveTau_eq_only_if`); we prove both the full equivalence
(`expectedOrderWait_policyImproveTau_eq_iff`) and the one-directional projection.
-/

public section

namespace Papers.arxiv_2109_14156

open scoped BigOperators

/-! ### 1. Shifted Tail Weights, Normalization Mass, and Policy Admissibility -/

private noncomputable def shiftedTailWeight (lam : ℕ → ℝ) (M : WithTop ℕ) (m k : ℕ) : ℝ :=
  decoupledWeight1D lam M ((m : ℤ) + (k : ℤ) + 1) / (1 / lam 0) ^ m
private lemma shiftedTailWeight_apply (lam : ℕ → ℝ) (M : WithTop ℕ) (m k : ℕ) :
    shiftedTailWeight lam M m k =
      decoupledWeight1D lam M ((m : ℤ) + (k : ℤ) + 1) / (1 / lam 0) ^ m := rfl
private lemma policyImproveNormSum_self (lam : ℕ → ℝ) (m : ℕ) :
    policyImproveNormSum lam (m : WithTop ℕ) m = stationaryTailSum lam := by
  rw [policyImproveNormSum_coe, Nat.sub_self]; simp
private lemma shiftedTailWeight_pos {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (m k : ℕ) :
    0 < shiftedTailWeight lam M m k := by
  rw [shiftedTailWeight_apply]
  exact div_pos (decoupledWeight1D_pos hlam0 hlam M _)
    (pow_pos (one_div_pos.mpr (zero_lt_one.trans hlam0)) m)
private lemma shiftedTailWeight_nonneg {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (m k : ℕ) :
    0 ≤ shiftedTailWeight lam M m k := (shiftedTailWeight_pos hlam0 hlam M m k).le
private lemma decoupledWeight1D_eq_pow_of_le_threshold {lam : ℕ → ℝ} {M : WithTop ℕ} {m : ℕ}
    (hm : (m : WithTop ℕ) ≤ M) {q : ℤ} (hq : q ≤ (m : ℤ)) :
    decoupledWeight1D lam M q = (1 / lam 0) ^ q := by
  cases M with
  | top => exact decoupledWeight1D_top lam q
  | coe M₀ =>
    rw [ENat.some_eq_natCast] at hm ⊢
    exact decoupledWeight1D_coe_of_le lam M₀ (hq.trans (Int.ofNat_le.mpr (Nat.cast_le.mp hm)))
private lemma shiftedTailWeight_zero_of_lt {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) {M : WithTop ℕ}
    {m : ℕ} (hm : (m : WithTop ℕ) < M) : shiftedTailWeight lam M m 0 = 1 / lam 0 := by
  have hρ_ne : (1 / lam 0 : ℝ) ≠ 0 := one_div_ne_zero (zero_lt_one.trans hlam0).ne'
  have hm1 : ((m + 1 : ℕ) : WithTop ℕ) ≤ M := by
    cases M with
    | top => exact le_top
    | coe M₀ =>
      rw [ENat.some_eq_natCast] at hm ⊢
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hm))
  rw [shiftedTailWeight_apply,
    show (m : ℤ) + ((0 : ℕ) : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    decoupledWeight1D_eq_pow_of_le_threshold hm1 le_rfl, zpow_natCast, pow_succ]
  exact mul_div_cancel_left₀ (1 / lam 0) (pow_ne_zero m hρ_ne)
private lemma shiftedTailWeight_step {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (m k : ℕ) :
    shiftedTailWeight lam M m k =
      shiftedTailWeight lam M m (k + 1) * lam (disclosureSignal M ((m : ℤ) + (k : ℤ) + 2)) := by
  rw [shiftedTailWeight_apply, shiftedTailWeight_apply]
  have hdb := decoupledWeight1D_detailed_balance hlam0 hlam M ((m : ℤ) + (k : ℤ) + 1)
  rw [show (m : ℤ) + (k : ℤ) + 1 + 1 = (m : ℤ) + ((k + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at hdb
  rw [hdb, show (m : ℤ) + ((k + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + (k : ℤ) + 2 by push_cast; ring]; ring
private lemma one_div_mul_shiftedTailWeight_le {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hpol : IsDispatchPolicy μ Λ lam) (M : WithTop ℕ) (m k : ℕ) :
    (1 / Λ) * shiftedTailWeight lam M m k ≤ shiftedTailWeight lam M m (k + 1) := by
  rcases isDispatchPolicy_iff.mp hpol with ⟨hstab, hle⟩
  rcases isStableDispatch_iff.mp hstab with ⟨_, hΛ, hlam0, hlam, _⟩
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hbound : shiftedTailWeight lam M m k ≤ shiftedTailWeight lam M m (k + 1) * Λ := by
    rw [shiftedTailWeight_step hlam0 hlam M m k]
    exact mul_le_mul_of_nonneg_left (hle _) (shiftedTailWeight_nonneg hlam0 hlam M m (k + 1))
  calc
    (1 / Λ) * shiftedTailWeight lam M m k
      ≤ (1 / Λ) * (shiftedTailWeight lam M m (k + 1) * Λ) :=
        mul_le_mul_of_nonneg_left hbound (one_div_pos.mpr hΛ_pos).le
    _ = shiftedTailWeight lam M m (k + 1) := by field_simp [hΛ_pos.ne']
private lemma geom_le_shiftedTailWeight {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hpol : IsDispatchPolicy μ Λ lam) {M : WithTop ℕ} {m : ℕ} (hm : (m : WithTop ℕ) < M)
    (k : ℕ) : (1 / lam 0) * (1 / Λ) ^ k ≤ shiftedTailWeight lam M m k := by
  rcases isDispatchPolicy_iff.mp hpol with ⟨hstab, _⟩
  rcases isStableDispatch_iff.mp hstab with ⟨_, hΛ, hlam0, _, _⟩
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  induction k with
  | zero => simp [shiftedTailWeight_zero_of_lt hlam0 hm]
  | succ k ih =>
    calc
      (1 / lam 0) * (1 / Λ) ^ (k + 1) = (1 / Λ) * ((1 / lam 0) * (1 / Λ) ^ k) := by
        rw [pow_succ]; ring
      _ ≤ (1 / Λ) * shiftedTailWeight lam M m k :=
        mul_le_mul_of_nonneg_left ih (one_div_pos.mpr hΛ_pos).le
      _ ≤ shiftedTailWeight lam M m (k + 1) := one_div_mul_shiftedTailWeight_le hpol M m k
private lemma hasSum_shiftedTailWeight {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (htail : Summable (stationaryTailTerm lam)) {M : WithTop ℕ} {m : ℕ}
    (hm : (m : WithTop ℕ) ≤ M) :
    HasSum (shiftedTailWeight lam M m) (policyImproveNormSum lam M m) := by
  have hlam0_pos : 0 < lam 0 := zero_lt_one.trans hlam0
  set ρ : ℝ := 1 / lam 0
  have hρ_pos : 0 < ρ := one_div_pos.mpr hlam0_pos
  have hρ_lt : ρ < 1 := (div_lt_one hlam0_pos).mpr hlam0
  have h1ρ_ne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ_lt).ne'
  cases M with
  | top =>
    have hgeom := (hasSum_geometric_of_lt_one hρ_pos.le hρ_lt).mul_left ρ
    rw [show ρ * (1 - ρ)⁻¹ = policyImproveNormSum lam ⊤ m by
      rw [policyImproveNormSum_top, div_eq_mul_inv]] at hgeom
    refine hgeom.congr_fun fun k ↦ ?_
    rw [shiftedTailWeight_apply, decoupledWeight1D_top,
      show (m : ℤ) + (k : ℤ) + 1 = ((m + k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    dsimp only [ρ]
    rw [show m + k + 1 = m + (k + 1) by omega, pow_add,
      mul_div_cancel_left₀ _ (pow_ne_zero m hρ_pos.ne'), pow_succ']
  | coe M₀ =>
    rw [ENat.some_eq_natCast] at hm ⊢
    have hm₀ : m ≤ M₀ := Nat.cast_le.mp hm
    let L : ℕ := M₀ - m
    have htail_part : HasSum (fun n : ℕ ↦ shiftedTailWeight lam (M₀ : WithTop ℕ) m (n + L))
        (ρ ^ L * stationaryTailSum lam) := by
      have hmul := htail.hasSum.mul_left (ρ ^ L)
      rw [← stationaryTailSum_def] at hmul
      refine hmul.congr_fun fun n ↦ ?_
      rw [shiftedTailWeight_apply, decoupledWeight1D_coe_of_gt lam M₀ (by dsimp [L]; omega),
        show ((m : ℤ) + ((n + L : ℕ) : ℤ) + 1 - (M₀ : ℤ)).toNat = n + 1 by dsimp [L]; omega,
        zpow_natCast, ← stationaryTailTerm_def]
      dsimp only [ρ]
      rw [show M₀ = m + L by dsimp [L]; omega, pow_add, mul_assoc,
        mul_div_cancel_left₀ _ (pow_ne_zero m hρ_pos.ne')]
    have hpre : ∑ k ∈ Finset.range L, shiftedTailWeight lam (M₀ : WithTop ℕ) m k =
        (ρ - ρ ^ (L + 1)) / (1 - ρ) := by
      have hcongr : ∑ k ∈ Finset.range L, shiftedTailWeight lam (M₀ : WithTop ℕ) m k =
          ρ * ∑ k ∈ Finset.range L, ρ ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt := Finset.mem_range.mp hk
        rw [shiftedTailWeight_apply,
          decoupledWeight1D_coe_of_le lam M₀ (by dsimp [L] at hk_lt; omega),
          show (m : ℤ) + (k : ℤ) + 1 = ((m + k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        dsimp only [ρ]
        rw [show m + k + 1 = m + (k + 1) by omega, pow_add,
          mul_div_cancel_left₀ _ (pow_ne_zero m hρ_pos.ne'), pow_succ']
      rw [hcongr, geom_sum_eq hρ_lt.ne]
      field_simp [h1ρ_ne, sub_ne_zero.mpr hρ_lt.ne]; rw [pow_succ']; ring
    have hfull := (hasSum_nat_add_iff L).mp htail_part
    rw [hpre, show ρ ^ L * stationaryTailSum lam + (ρ - ρ ^ (L + 1)) / (1 - ρ) =
        policyImproveNormSum lam (M₀ : WithTop ℕ) m by
      rw [policyImproveNormSum_coe]; dsimp [L, ρ]; ring] at hfull
    exact hfull

/-- The normalization sum `policyImproveNormSum lam M m` is positive whenever `1 < lam 0`,
`lam i > 0` for all `i > 0`, and `(m : WithTop ℕ) < M`. -/
theorem policyImproveNormSum_pos {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) {M : WithTop ℕ} {m : ℕ} (hm : (m : WithTop ℕ) < M) :
    0 < policyImproveNormSum lam M m := by
  have hlam0_pos : 0 < lam 0 := zero_lt_one.trans hlam0
  set ρ : ℝ := 1 / lam 0
  have hρ_pos : 0 < ρ := one_div_pos.mpr hlam0_pos
  have hρ_lt : ρ < 1 := (div_lt_one hlam0_pos).mpr hlam0
  cases M with
  | top => rw [policyImproveNormSum_top]; exact div_pos hρ_pos (sub_pos.mpr hρ_lt)
  | coe M₀ =>
    rw [ENat.some_eq_natCast] at hm ⊢
    have hm₀ : m < M₀ := Nat.cast_lt.mp hm
    rw [policyImproveNormSum_coe]
    have hpow_lt : ρ ^ (M₀ - m + 1) < ρ := by
      simpa only [pow_one] using
        pow_lt_pow_right_of_lt_one₀ hρ_pos hρ_lt (by omega : 1 < M₀ - m + 1)
    linarith [div_pos (sub_pos.mpr hpow_lt) (sub_pos.mpr hρ_lt),
      mul_nonneg (pow_nonneg hρ_pos.le (M₀ - m)) (stationaryTailSum_nonneg hlam)]

/-- Under any admissible dispatch policy `IsDispatchPolicy μ Λ lam` and reduced threshold `m < M`,
`(1 / lam 0) / (1 - 1 / Λ) ≤ policyImproveNormSum lam M m`. -/
theorem rho_div_le_policyImproveNormSum {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {m : ℕ}
    (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M) :
    (1 / lam 0) / (1 - 1 / Λ) ≤ policyImproveNormSum lam M m := by
  rcases isStableDispatch_iff.mp (isDispatchPolicy_iff.mp hpol).1 with ⟨_, hΛ, hlam0, _, htail⟩
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hgeom := (hasSum_geometric_of_lt_one (one_div_pos.mpr hΛ_pos).le
    ((div_lt_one hΛ_pos).mpr hΛ)).mul_left (1 / lam 0)
  rw [← div_eq_mul_inv] at hgeom
  exact hasSum_le (geom_le_shiftedTailWeight hpol hm) hgeom
    (hasSum_shiftedTailWeight hlam0 htail hm.le)

/-- Under any admissible dispatch policy `IsDispatchPolicy μ Λ lam` and reduced threshold `m < M`,
`1 / (Λ - 1) ≤ policyImproveNormSum lam M m`. -/
theorem one_div_le_policyImproveNormSum {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {m : ℕ}
    (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M) :
    1 / (Λ - 1) ≤ policyImproveNormSum lam M m := by
  rcases isDispatchPolicy_iff.mp hpol with ⟨hstab, hle⟩
  rcases isStableDispatch_iff.mp hstab with ⟨_, hΛ, hlam0, _, _⟩
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have h1Λ_pos : 0 < 1 - 1 / Λ := sub_pos.mpr ((div_lt_one hΛ_pos).mpr hΛ)
  calc
    1 / (Λ - 1) = (1 / Λ) / (1 - 1 / Λ) := by
      field_simp [hΛ_pos.ne', (sub_pos.mpr hΛ).ne', h1Λ_pos.ne']
    _ ≤ (1 / lam 0) / (1 - 1 / Λ) :=
      div_le_div_of_nonneg_right (one_div_le_one_div_of_le (zero_lt_one.trans hlam0) (hle 0))
        h1Λ_pos.le
    _ ≤ policyImproveNormSum lam M m := rho_div_le_policyImproveNormSum hpol hm

/-- The first post-threshold dispatch rate `policyImproveTau Λ lam M m 1` is strictly positive
whenever `1 < Λ`, `1 < lam 0`, `lam i > 0` for all `i > 0`, and `(m : WithTop ℕ) < M`. -/
theorem policyImproveTau_one_pos {Λ : ℝ} (hΛ : 1 < Λ) {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) {M : WithTop ℕ} {m : ℕ} (hm : (m : WithTop ℕ) < M) :
    0 < policyImproveTau Λ lam M m 1 := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ; rw [policyImproveTau_one]
  exact one_div_pos.mpr (mul_pos (sub_pos.mpr ((div_lt_one hΛ_pos).mpr hΛ))
    (policyImproveNormSum_pos hlam0 hlam hm))

/-- Under an admissible dispatch policy `IsDispatchPolicy μ Λ lam` and `(m : WithTop ℕ) < M`,
the improved dispatch rate at signal `1` satisfies `policyImproveTau Λ lam M m 1 ≤ Λ`. -/
theorem policyImproveTau_one_le {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {m : ℕ}
    (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M) :
    policyImproveTau Λ lam M m 1 ≤ Λ := by
  rcases isStableDispatch_iff.mp (isDispatchPolicy_iff.mp hpol).1 with ⟨_, hΛ, _, _, _⟩
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have h1Λ_pos : 0 < 1 - 1 / Λ := sub_pos.mpr ((div_lt_one hΛ_pos).mpr hΛ)
  have hprod : 1 / Λ ≤ (1 - 1 / Λ) * policyImproveNormSum lam M m := by
    calc
      1 / Λ = (1 - 1 / Λ) * (1 / (Λ - 1)) := by field_simp [hΛ_pos.ne', (sub_pos.mpr hΛ).ne']
      _ ≤ (1 - 1 / Λ) * policyImproveNormSum lam M m :=
        mul_le_mul_of_nonneg_left (one_div_le_policyImproveNormSum hpol hm) h1Λ_pos.le
  rw [policyImproveTau_one]
  simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hΛ_pos) hprod

private lemma stationaryTailTerm_policyImproveTau (Λ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ)
    (m k : ℕ) : stationaryTailTerm (policyImproveTau Λ lam M m) k =
      (1 - 1 / Λ) * policyImproveNormSum lam M m * (1 / Λ) ^ k := by
  induction k with
  | zero => rw [stationaryTailTerm_zero, policyImproveTau_one, one_div_one_div, pow_zero, mul_one]
  | succ k ih => rw [stationaryTailTerm_succ, policyImproveTau_add_two, ih, pow_succ]; ring
private lemma hasSum_stationaryTailTerm_policyImproveTau {Λ : ℝ} (hΛ : 1 < Λ) (lam : ℕ → ℝ)
    (M : WithTop ℕ) (m : ℕ) :
    HasSum (stationaryTailTerm (policyImproveTau Λ lam M m)) (policyImproveNormSum lam M m) := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hr_lt : 1 / Λ < 1 := (div_lt_one hΛ_pos).mpr hΛ
  have h1r_ne : 1 - 1 / Λ ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have hgeom := (hasSum_geometric_of_lt_one (one_div_pos.mpr hΛ_pos).le hr_lt).mul_left
    ((1 - 1 / Λ) * policyImproveNormSum lam M m)
  rw [show (1 - 1 / Λ) * policyImproveNormSum lam M m * (1 - 1 / Λ)⁻¹ =
      policyImproveNormSum lam M m by field_simp [h1r_ne]] at hgeom
  exact hgeom.congr_fun fun k ↦ stationaryTailTerm_policyImproveTau Λ lam M m k

/-- For `1 < Λ`, the tail product series of `policyImproveTau Λ lam M m` equals
`policyImproveNormSum lam M m`. -/
theorem stationaryTailSum_policyImproveTau {Λ : ℝ} (hΛ : 1 < Λ) (lam : ℕ → ℝ) (M : WithTop ℕ)
    (m : ℕ) : stationaryTailSum (policyImproveTau Λ lam M m) = policyImproveNormSum lam M m := by
  rw [stationaryTailSum_def]
  exact (hasSum_stationaryTailTerm_policyImproveTau hΛ lam M m).tsum_eq

/-- Stability of the improved dispatch rate vector `policyImproveTau Λ lam M m` whenever the base
rates satisfy `IsStableDispatch μ Λ lam` and `(m : WithTop ℕ) < M`. -/
theorem isStableDispatch_policyImproveTau {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {m : ℕ}
    (hstab : IsStableDispatch μ Λ lam) (hm : (m : WithTop ℕ) < M) :
    IsStableDispatch μ Λ (policyImproveTau Λ lam M m) := by
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, hΛ, hlam0, hlam, _⟩; rw [isStableDispatch_iff]
  refine ⟨hμ, hΛ, by simpa only [policyImproveTau_zero] using hlam0, fun i hi ↦ ?_,
    (hasSum_stationaryTailTerm_policyImproveTau hΛ lam M m).summable⟩
  rcases i with _ | _ | k
  · omega
  · exact policyImproveTau_one_pos hΛ hlam0 hlam hm
  · rw [policyImproveTau_add_two]; exact zero_lt_one.trans hΛ

/-- Admissibility of the improved dispatch policy `policyImproveTau Λ lam M m`: if `(lam, M)` is
an admissible dispatch policy (`IsDispatchPolicy μ Λ lam`) and `(m : WithTop ℕ) < M`, then
`policyImproveTau Λ lam M m` also satisfies `IsDispatchPolicy μ Λ`. -/
theorem isDispatchPolicy_policyImproveTau {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {m : ℕ}
    (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M) :
    IsDispatchPolicy μ Λ (policyImproveTau Λ lam M m) := by
  rcases isDispatchPolicy_iff.mp hpol with ⟨hstab, hle⟩; rw [isDispatchPolicy_iff]
  refine ⟨isStableDispatch_policyImproveTau hstab hm, fun i ↦ ?_⟩
  rcases i with _ | _ | k
  · simpa only [policyImproveTau_zero] using hle 0
  · exact policyImproveTau_one_le hpol hm
  · rw [policyImproveTau_add_two]

/-- Because `policyImproveTau Λ lam M m` dispatches at constant rate `Λ > 1` for all signals at
least `2`, the positive-part first moment of its decoupled 1D queue is automatically summable. -/
theorem summable_decoupledPosMean_policyImproveTau {Λ : ℝ} (hΛ : 1 < Λ) (lam : ℕ → ℝ)
    (M : WithTop ℕ) (m d : ℕ) :
    Summable (fun q : BufferState d ↦
      max (q.1 : ℝ) 0 *
        decoupledDist1D (policyImproveTau Λ lam M m) (m : WithTop ℕ) d q) := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hr_pos : 0 < 1 / Λ := one_div_pos.mpr hΛ_pos
  have hr_lt : 1 / Λ < 1 := (div_lt_one hΛ_pos).mpr hΛ
  let f : BufferState d → ℝ := fun q ↦
    max (q.1 : ℝ) 0 * decoupledDist1D (policyImproveTau Λ lam M m) (m : WithTop ℕ) d q
  let ι : ℕ → BufferState d := fun n ↦ ⟨(n : ℤ), by omega⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Nat.cast_inj.mp (congrArg Subtype.val h)
  have hvanish : ∀ q : BufferState d, q ∉ Set.range ι → f q = 0 := fun q hq ↦ by
    have hneg : q.1 < 0 := by
      by_contra hge; exact hq ⟨q.1.toNat, Subtype.ext (by dsimp [ι]; omega)⟩
    dsimp [f]; rw [max_eq_right (by exact_mod_cast hneg.le : (q.1 : ℝ) ≤ 0), zero_mul]
  rw [← hι_inj.summable_iff hvanish, ← summable_nat_add_iff (m + 1)]
  let K : ℝ := stationaryNormConst (policyImproveTau Λ lam M m) (m : WithTop ℕ) d *
    (1 / lam 0) ^ (m : ℤ) * ((1 - 1 / Λ) * policyImproveNormSum lam M m)
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * (1 / Λ) ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr_pos.le])).summable
  have hs2 : Summable (fun k : ℕ ↦ (1 / Λ) ^ k) := summable_geometric_of_lt_one hr_pos.le hr_lt
  refine ((hs1.mul_left K).add (hs2.mul_left (((m : ℝ) + 1) * K))).congr fun k ↦ ?_
  dsimp only [Function.comp_apply, f, ι]
  have hgt : (m : ℤ) < ((k + (m + 1) : ℕ) : ℤ) := by omega
  have hnn : (0 : ℝ) ≤ (((k + (m + 1) : ℕ) : ℤ) : ℝ) := by positivity
  rw [max_eq_left hnn, decoupledDist1D_apply, decoupledWeight1D_coe_of_gt _ m hgt,
    policyImproveTau_zero, show (((k + (m + 1) : ℕ) : ℤ) - (m : ℤ)).toNat = k + 1 by omega,
    ← stationaryTailTerm_def, stationaryTailTerm_policyImproveTau]
  dsimp only [K]; push_cast; ring

/-! ### 2. Coupling at State `m` and Invariance of Rider Waiting Time -/

/-- Normalization identity at state `m`: `1 / stationaryNormConst lam M d` factored through
`(1 / lam 0) ^ m` splits into the lower buffer geometric sum from `-d` to `m` plus
`policyImproveNormSum lam M m`. -/
theorem stationaryNormConst_eq_ratio {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) {M : WithTop ℕ} {m : ℕ}
    (hm : (m : WithTop ℕ) ≤ M) (d : ℕ) :
    1 / stationaryNormConst lam M d =
      (1 / lam 0) ^ m *
        (((1 / lam 0) ^ (-(d : ℤ) - (m : ℤ)) - (1 / lam 0)) / (1 - 1 / lam 0) +
          policyImproveNormSum lam M m) := by
  have hlam0_pos : 0 < lam 0 := zero_lt_one.trans hlam0
  set ρ : ℝ := 1 / lam 0
  have hρ_pos : 0 < ρ := one_div_pos.mpr hlam0_pos
  have hρ_lt : ρ < 1 := (div_lt_one hlam0_pos).mpr hlam0
  have h1ρ_ne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ_lt).ne'
  have hzpow : ρ ^ m * ρ ^ (-(d : ℤ) - (m : ℤ)) = ρ ^ (-(d : ℤ)) := by
    rw [← zpow_natCast ρ m, ← zpow_add₀ hρ_pos.ne',
      show (m : ℤ) + (-(d : ℤ) - (m : ℤ)) = -(d : ℤ) by ring]
  cases M with
  | top =>
    rw [stationaryNormConst_top, policyImproveNormSum_top]
    have hzd : ρ ^ (-(d : ℤ)) = (ρ ^ (d : ℤ))⁻¹ := zpow_neg ρ (d : ℤ)
    have hzd_ne : ρ ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hρ_pos.ne'
    dsimp only [ρ] at hzpow hzd hzd_ne h1ρ_ne ⊢
    calc
      1 / ((1 - 1 / lam 0) * (1 / lam 0) ^ (d : ℤ))
        = (1 / lam 0) ^ (-(d : ℤ)) / (1 - 1 / lam 0) := by rw [hzd]; field_simp [h1ρ_ne, hzd_ne]
      _ = (1 / lam 0) ^ m *
            (((1 / lam 0) ^ (-(d : ℤ) - (m : ℤ)) - 1 / lam 0) / (1 - 1 / lam 0) +
              (1 / lam 0) / (1 - 1 / lam 0)) := by
          rw [← add_div, sub_add_cancel, mul_div_assoc', hzpow]
  | coe M₀ =>
    rw [ENat.some_eq_natCast] at hm ⊢
    have hm₀ : m ≤ M₀ := Nat.cast_le.mp hm
    rw [stationaryNormConst_coe, policyImproveNormSum_coe, one_div_div]
    have hpow1 : ρ ^ m * ρ ^ (M₀ - m + 1) = ρ ^ (M₀ + 1) := by
      rw [← pow_add, show m + (M₀ - m + 1) = M₀ + 1 by omega]
    have hpow0 : ρ ^ m * ρ ^ (M₀ - m) = ρ ^ M₀ := by
      rw [← pow_add, show m + (M₀ - m) = M₀ by omega]
    change (ρ ^ (-(d : ℤ)) - ρ ^ (M₀ + 1) + (1 - ρ) * ρ ^ M₀ * stationaryTailSum lam) /
        (1 - ρ) =
      ρ ^ m * ((ρ ^ (-(d : ℤ) - (m : ℤ)) - ρ) / (1 - ρ) +
        ((ρ - ρ ^ (M₀ - m + 1)) / (1 - ρ) + ρ ^ (M₀ - m) * stationaryTailSum lam))
    rw [← add_assoc, ← add_div, sub_add_sub_cancel, mul_add, mul_div_assoc', mul_sub,
      hzpow, hpow1, ← mul_assoc, hpow0]
    field_simp [h1ρ_ne]

/-- The normalizing constant `stationaryNormConst` of the improved policy at threshold `m` equals
that of the original policy at threshold `M`. -/
theorem stationaryNormConst_policyImproveTau {Λ : ℝ} (hΛ : 1 < Λ) {lam : ℕ → ℝ}
    (hlam0 : 1 < lam 0) {M : WithTop ℕ} {m : ℕ} (hm : (m : WithTop ℕ) ≤ M) (d : ℕ) :
    stationaryNormConst (policyImproveTau Λ lam M m) (m : WithTop ℕ) d =
      stationaryNormConst lam M d := by
  have hτ0 : 1 < policyImproveTau Λ lam M m 0 := by
    simpa only [policyImproveTau_zero] using hlam0
  have h1 := stationaryNormConst_eq_ratio hτ0 (m := m) le_rfl d
  have h2 := stationaryNormConst_eq_ratio hlam0 hm d
  rw [policyImproveTau_zero, policyImproveNormSum_self,
    stationaryTailSum_policyImproveTau hΛ] at h1
  exact inv_inj.mp (by simpa only [one_div] using h1.trans h2.symm)

/-- Coupling of the decoupled 1D stationary distribution on `(-∞, m]`: for every buffer state
`q` with `q ≤ m`, the stationary probability under `(policyImproveTau Λ lam M m, m)` equals that
under `(lam, M)`. -/
theorem decoupledDist1D_policyImproveTau_eq_of_le {Λ : ℝ} (hΛ : 1 < Λ) {lam : ℕ → ℝ}
    (hlam0 : 1 < lam 0) {M : WithTop ℕ} {m : ℕ} (hm : (m : WithTop ℕ) ≤ M) (d : ℕ)
    {q : BufferState d} (hq : q.1 ≤ (m : ℤ)) :
    decoupledDist1D (policyImproveTau Λ lam M m) (m : WithTop ℕ) d q =
      decoupledDist1D lam M d q := by
  rw [decoupledDist1D_apply, decoupledDist1D_apply,
    stationaryNormConst_policyImproveTau hΛ hlam0 hm d,
    decoupledWeight1D_coe_of_le _ m hq, policyImproveTau_zero,
    decoupledWeight1D_eq_pow_of_le_threshold hm hq]

/-- Policy improvement preserves expected rider waiting time when lowering the threshold from `M`
to `m < M`. -/
theorem expectedRiderWait_policyImproveTau {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {m : ℕ}
    (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M) (d : ℕ) :
    expectedRiderWait μ (policyImproveTau Λ lam M m) (m : WithTop ℕ) d =
      expectedRiderWait μ lam M d := by
  rcases isDispatchPolicy_iff.mp hpol with ⟨hstab, _⟩
  rcases isStableDispatch_iff.mp hstab with ⟨_, hΛ, hlam0, _, _⟩
  have hstab_tau := isStableDispatch_policyImproveTau hstab hm
  rw [expectedRiderWait_eq_neg_decoupledNegMean hstab_tau (m : WithTop ℕ) d,
    expectedRiderWait_eq_neg_decoupledNegMean hstab M d, decoupledNegMean_def,
    decoupledNegMean_def]
  congr 1; refine tsum_congr fun q ↦ ?_
  by_cases hq : q.1 < 0
  · exact congrArg _ (decoupledDist1D_policyImproveTau_eq_of_le hΛ hlam0 hm.le d (by omega))
  · rw [min_eq_right (by exact_mod_cast not_lt.mp hq : (0 : ℝ) ≤ (q.1 : ℝ)), zero_mul, zero_mul]

/-! ### 3. Shifted Tail Domination and Order Waiting Time Improvement -/

private lemma hasSum_tailSums_eq_weighted {x : ℕ → ℝ} (hx_nn : ∀ k, 0 ≤ x k)
    (hkx : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * x k)) :
    HasSum (fun N : ℕ ↦ ∑' j : ℕ, x (N + j)) (∑' k : ℕ, ((k : ℝ) + 1) * x k) := by
  have hx_summ : Summable x :=
    Summable.of_nonneg_of_le hx_nn (fun k ↦ by nlinarith [hx_nn k]) hkx
  let F : ℕ × ℕ → ℝ := fun p ↦ if p.1 ≤ p.2 then x p.2 else 0
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ by dsimp [F]; split_ifs <;> [exact hx_nn p.2; exact le_rfl]
  have hcol : ∀ k : ℕ, HasSum (fun N : ℕ ↦ F (N, k)) (((k : ℝ) + 1) * x k) := fun k ↦ by
    have hsum_col : (∑ N ∈ Finset.range (k + 1), F (N, k)) = ((k : ℝ) + 1) * x k := by
      have hcongr : ∀ N ∈ Finset.range (k + 1), F (N, k) = x k := fun N hN ↦ by
        dsimp [F]
        exact ite_eq_left_iff.mpr fun h ↦
          (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hN))).elim
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rfl
    rw [← hsum_col]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (k + 1)) fun N hN ↦ ?_
    dsimp [F]
    exact ite_eq_right_iff.mpr fun hle ↦
      (hN (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
  have hswap_summ : Summable (fun p : ℕ × ℕ ↦ F (p.2, p.1)) :=
    (summable_prod_of_nonneg fun p ↦ hF_nn (p.2, p.1)).mpr
      ⟨fun k ↦ (hcol k).summable, by simpa only [(hcol _).tsum_eq] using hkx⟩
  have hF_summ : Summable F := hswap_summ.prod_symm
  have hrow : ∀ N : ℕ, HasSum (fun k : ℕ ↦ F (N, k)) (∑' j : ℕ, x (N + j)) := fun N ↦ by
    let eN : ℕ → ℕ := fun j ↦ N + j
    have heN_inj : Function.Injective eN := fun _ _ h ↦ Nat.add_left_cancel h
    have hvanish : ∀ k : ℕ, k ∉ Set.range eN → F (N, k) = 0 := fun k hk ↦ by
      dsimp [F]
      refine ite_eq_right_iff.mpr fun hle ↦ (hk ⟨k - N, ?_⟩).elim
      dsimp [eN]; omega
    have hshift : Summable (fun j : ℕ ↦ x (N + j)) :=
      ((summable_nat_add_iff N).mpr hx_summ).congr fun j ↦ congrArg x (Nat.add_comm j N)
    refine (heN_inj.hasSum_iff hvanish).mp (hshift.hasSum.congr_fun fun j ↦ ?_)
    dsimp [F, eN]
    exact ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_right N j)).elim
  have hF_parts := (summable_prod_of_nonneg hF_nn).mp hF_summ
  have hT_summ : Summable (fun N : ℕ ↦ ∑' j : ℕ, x (N + j)) :=
    hF_parts.2.congr fun N ↦ (hrow N).tsum_eq
  have hcomm :=
    hF_summ.tsum_comm' (fun N ↦ hF_summ.prod_factor N) (fun k ↦ hswap_summ.prod_factor k)
  have htsum : (∑' N : ℕ, ∑' j : ℕ, x (N + j)) = ∑' k : ℕ, ((k : ℝ) + 1) * x k := by
    calc
      (∑' N : ℕ, ∑' j : ℕ, x (N + j))
        = ∑' N : ℕ, ∑' k : ℕ, F (N, k) := tsum_congr fun N ↦ ((hrow N).tsum_eq).symm
      _ = ∑' k : ℕ, ∑' N : ℕ, F (N, k) := hcomm.symm
      _ = ∑' k : ℕ, ((k : ℝ) + 1) * x k := tsum_congr fun k ↦ (hcol k).tsum_eq
  exact htsum ▸ hT_summ.hasSum

private lemma shiftedTailWeight_policyImproveTau (Λ : ℝ) {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (M : WithTop ℕ) (m k : ℕ) :
    shiftedTailWeight (policyImproveTau Λ lam M m) (m : WithTop ℕ) m k =
      (1 - 1 / Λ) * policyImproveNormSum lam M m * (1 / Λ) ^ k := by
  have hρ_ne : (1 / lam 0 : ℝ) ≠ 0 := one_div_ne_zero (zero_lt_one.trans hlam0).ne'
  rw [shiftedTailWeight_apply,
    decoupledWeight1D_coe_of_gt _ m (by omega : (m : ℤ) < (m : ℤ) + (k : ℤ) + 1),
    policyImproveTau_zero, zpow_natCast,
    show ((m : ℤ) + (k : ℤ) + 1 - (m : ℤ)).toNat = k + 1 by omega,
    ← stationaryTailTerm_def, stationaryTailTerm_policyImproveTau,
    mul_div_cancel_left₀ _ (pow_ne_zero m hρ_ne)]

private lemma tsum_shiftedTailWeight_policyImproveTau_add {Λ : ℝ} (hΛ : 1 < Λ) {lam : ℕ → ℝ}
    (hlam0 : 1 < lam 0) (M : WithTop ℕ) (m N : ℕ) :
    (∑' j : ℕ, shiftedTailWeight (policyImproveTau Λ lam M m) (m : WithTop ℕ) m (N + j)) =
      policyImproveNormSum lam M m * (1 / Λ) ^ N := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hr_lt : 1 / Λ < 1 := (div_lt_one hΛ_pos).mpr hΛ
  have h1r_ne : 1 - 1 / Λ ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have hgeom := (hasSum_geometric_of_lt_one (one_div_pos.mpr hΛ_pos).le hr_lt).mul_left
    ((1 - 1 / Λ) * policyImproveNormSum lam M m * (1 / Λ) ^ N)
  rw [show (1 - 1 / Λ) * policyImproveNormSum lam M m * (1 / Λ) ^ N * (1 - 1 / Λ)⁻¹ =
      policyImproveNormSum lam M m * (1 / Λ) ^ N by field_simp [h1r_ne]] at hgeom
  refine (hgeom.congr_fun fun j ↦ ?_).tsum_eq
  rw [shiftedTailWeight_policyImproveTau Λ hlam0 M m (N + j), pow_add]; ring

private lemma tailSum_policyImproveTau_le {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hpol : IsDispatchPolicy μ Λ lam) {M : WithTop ℕ} {m : ℕ} (hm : (m : WithTop ℕ) ≤ M)
    (N : ℕ) :
    (∑' j : ℕ, shiftedTailWeight (policyImproveTau Λ lam M m) (m : WithTop ℕ) m (N + j)) ≤
      ∑' j : ℕ, shiftedTailWeight lam M m (N + j) := by
  rcases isDispatchPolicy_iff.mp hpol with ⟨hstab, _⟩
  rcases isStableDispatch_iff.mp hstab with ⟨_, hΛ, hlam0, _, htail⟩
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have ha_summ : Summable (shiftedTailWeight lam M m) :=
    (hasSum_shiftedTailWeight hlam0 htail hm).summable
  have hshift_summ : ∀ K : ℕ, Summable (fun j : ℕ ↦ shiftedTailWeight lam M m (K + j)) :=
    fun K ↦ ((summable_nat_add_iff K).mpr ha_summ).congr fun j ↦ by rw [Nat.add_comm]
  rw [tsum_shiftedTailWeight_policyImproveTau_add hΛ hlam0 M m N]
  induction N with
  | zero =>
    rw [pow_zero, mul_one]; simp_rw [zero_add]
    exact (hasSum_shiftedTailWeight hlam0 htail hm).tsum_eq.ge
  | succ N ih =>
    calc
      policyImproveNormSum lam M m * (1 / Λ) ^ (N + 1)
        = (1 / Λ) * (policyImproveNormSum lam M m * (1 / Λ) ^ N) := by rw [pow_succ]; ring
      _ ≤ (1 / Λ) * ∑' j : ℕ, shiftedTailWeight lam M m (N + j) :=
        mul_le_mul_of_nonneg_left ih (one_div_pos.mpr hΛ_pos).le
      _ = ∑' j : ℕ, (1 / Λ) * shiftedTailWeight lam M m (N + j) := tsum_mul_left.symm
      _ ≤ ∑' j : ℕ, shiftedTailWeight lam M m (N + 1 + j) :=
        ((hshift_summ N).mul_left (1 / Λ)).tsum_le_tsum
          (fun j ↦ by
            simpa only [show N + j + 1 = N + 1 + j by omega] using
              one_div_mul_shiftedTailWeight_le hpol M m (N + j))
          (hshift_summ (N + 1))

private lemma decoupledPosMean_tsum_decomp {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (htail : Summable (stationaryTailTerm lam))
    {M : WithTop ℕ} {m : ℕ} (hm : (m : WithTop ℕ) ≤ M) (d : ℕ)
    (hsumm : Summable (fun q : BufferState d ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam M d q)) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * shiftedTailWeight lam M m k) ∧
      (∑' q : BufferState d, max (q.1 : ℝ) 0 * decoupledDist1D lam M d q) =
        (∑ n ∈ Finset.range (m + 1),
          max ((n : ℤ) : ℝ) 0 * decoupledDist1D lam M d ⟨(n : ℤ), by omega⟩) +
        stationaryNormConst lam M d * (1 / lam 0) ^ m *
          ((m : ℝ) * policyImproveNormSum lam M m +
            ∑' k : ℕ, ((k : ℝ) + 1) * shiftedTailWeight lam M m k) := by
  have hρ_pos : 0 < 1 / lam 0 := one_div_pos.mpr (zero_lt_one.trans hlam0)
  let C₁ : ℝ := stationaryNormConst lam M d
  have hscale_pos : 0 < C₁ * (1 / lam 0) ^ m :=
    mul_pos (stationaryNormConst_pos hlam0 hlam M d) (pow_pos hρ_pos m)
  let g : BufferState d → ℝ := fun q ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam M d q
  let ι : ℕ → BufferState d := fun n ↦ ⟨(n : ℤ), by omega⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Nat.cast_inj.mp (congrArg Subtype.val h)
  have hvanish : ∀ q : BufferState d, q ∉ Set.range ι → g q = 0 := fun q hq ↦ by
    have hneg : q.1 < 0 := by
      by_contra hge
      exact hq ⟨q.1.toNat, Subtype.ext (by dsimp [ι]; omega)⟩
    dsimp [g]
    rw [max_eq_right (by exact_mod_cast hneg.le : (q.1 : ℝ) ≤ 0), zero_mul]
  let S : ℝ := ∑' q : BufferState d, g q
  have hg_sum : HasSum (g ∘ ι) S := (hι_inj.hasSum_iff hvanish).mpr hsumm.hasSum
  let pre : ℝ := ∑ n ∈ Finset.range (m + 1), (g ∘ ι) n
  have htail_g : HasSum (fun k : ℕ ↦ (g ∘ ι) (k + (m + 1))) (S - pre) := by
    refine (hasSum_nat_add_iff (m + 1)).mpr ?_
    rw [show pre = ∑ n ∈ Finset.range (m + 1), (g ∘ ι) n from rfl, sub_add_cancel]
    exact hg_sum
  have hterm : ∀ k : ℕ, (g ∘ ι) (k + (m + 1)) =
      C₁ * (1 / lam 0) ^ m * (m : ℝ) * shiftedTailWeight lam M m k +
        C₁ * (1 / lam 0) ^ m * (((k : ℝ) + 1) * shiftedTailWeight lam M m k) := fun k ↦ by
    dsimp only [Function.comp_apply, g, ι, C₁]
    have hnn : (0 : ℝ) ≤ (((k + (m + 1) : ℕ) : ℤ) : ℝ) := by positivity
    rw [max_eq_left hnn, decoupledDist1D_apply]
    dsimp only
    rw [shiftedTailWeight_apply,
      show ((k + (m + 1) : ℕ) : ℤ) = (m : ℤ) + (k : ℤ) + 1 by push_cast; ring]
    push_cast
    field_simp [pow_ne_zero m hρ_pos.ne']; ring
  have hm_part := (hasSum_shiftedTailWeight hlam0 htail hm).mul_left
    (C₁ * (1 / lam 0) ^ m * (m : ℝ))
  have hweighted : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * shiftedTailWeight lam M m k)
      ((C₁ * (1 / lam 0) ^ m)⁻¹ *
        (S - pre - C₁ * (1 / lam 0) ^ m * (m : ℝ) * policyImproveNormSum lam M m)) :=
    ((htail_g.sub hm_part).mul_left (C₁ * (1 / lam 0) ^ m)⁻¹).congr_fun fun k ↦ by
      rw [hterm k, add_sub_cancel_left, inv_mul_cancel_left₀ hscale_pos.ne']
  refine ⟨hweighted.summable, ?_⟩
  have hmul := congrArg (fun z : ℝ ↦ C₁ * (1 / lam 0) ^ m * z) hweighted.tsum_eq
  rw [← mul_assoc, mul_inv_cancel₀ hscale_pos.ne', one_mul] at hmul
  dsimp only [C₁, S, pre, Function.comp_apply, g, ι] at hmul ⊢
  linarith

private lemma expectedOrderWait_eq_ofReal_of_summable {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ)
    (hsumm : Summable (fun q : BufferState d ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam M d q)) :
    expectedOrderWait μ lam M d =
      ENNReal.ofReal (1 / (μ - 1) +
        ∑' q : BufferState d, max (q.1 : ℝ) 0 * decoupledDist1D lam M d q) := by
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, _, hlam0, hlam, _⟩
  have h1 : 0 ≤ 1 / (μ - 1) := div_nonneg zero_le_one (sub_nonneg.mpr hμ.le)
  have h2 : 0 ≤ ∑' q : BufferState d, max (q.1 : ℝ) 0 * decoupledDist1D lam M d q :=
    tsum_nonneg fun q ↦ mul_nonneg (le_max_right _ _) (decoupledDist1D_nonneg hlam0 hlam M d q)
  rw [expectedOrderWait_eq_one_div_add_decoupledPosMean hstab M d,
    decoupledPosMean_eq_ofReal_tsum hlam0 hlam M d hsumm, ENNReal.ofReal_add h1 h2]

private lemma expectedOrderWait_eq_top_of_not_summable {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ)
    (hnsumm : ¬ Summable (fun q : BufferState d ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam M d q)) :
    expectedOrderWait μ lam M d = ⊤ := by
  rcases isStableDispatch_iff.mp hstab with ⟨_, _, hlam0, hlam, _⟩
  have htop : decoupledPosMean lam M d = ⊤ := by
    by_contra hne
    exact hnsumm ((decoupledPosMean_ne_top_iff hlam0 hlam M d).mp hne)
  rw [expectedOrderWait_eq_one_div_add_decoupledPosMean hstab M d, htop, add_top]

private lemma expectedOrderWait_real_diff_eq_tailSums {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ}
    {m : ℕ} (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M) (d : ℕ)
    (hsumm : Summable (fun q : BufferState d ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam M d q)) :
    Summable (fun N : ℕ ↦ ∑' j : ℕ, shiftedTailWeight lam M m (N + j)) ∧
    Summable (fun N : ℕ ↦
      ∑' j : ℕ, shiftedTailWeight (policyImproveTau Λ lam M m) (m : WithTop ℕ) m (N + j)) ∧
    (∑' q : BufferState d, max (q.1 : ℝ) 0 * decoupledDist1D lam M d q) -
        (∑' q : BufferState d, max (q.1 : ℝ) 0 *
          decoupledDist1D (policyImproveTau Λ lam M m) (m : WithTop ℕ) d q) =
      stationaryNormConst lam M d * (1 / lam 0) ^ m *
        ((∑' N : ℕ, ∑' j : ℕ, shiftedTailWeight lam M m (N + j)) -
          ∑' N : ℕ, ∑' j : ℕ,
            shiftedTailWeight (policyImproveTau Λ lam M m) (m : WithTop ℕ) m (N + j)) := by
  rcases isDispatchPolicy_iff.mp hpol with ⟨hstab, _⟩
  rcases isStableDispatch_iff.mp hstab with ⟨_, hΛ, hlam0, hlam, htail⟩
  have hstab_tau := isStableDispatch_policyImproveTau hstab hm
  rcases isStableDispatch_iff.mp hstab_tau with ⟨_, _, hτ0, hτ_pos, hτ_tail⟩
  have hsumm_tau := summable_decoupledPosMean_policyImproveTau hΛ lam M m d
  obtain ⟨hw_lam, hpos_lam⟩ := decoupledPosMean_tsum_decomp hlam0 hlam htail hm.le d hsumm
  obtain ⟨hw_tau, hpos_tau⟩ :=
    decoupledPosMean_tsum_decomp hτ0 hτ_pos hτ_tail (m := m) le_rfl d hsumm_tau
  have hpre_eq :
      (∑ n ∈ Finset.range (m + 1),
        max ((n : ℤ) : ℝ) 0 *
          decoupledDist1D (policyImproveTau Λ lam M m) (m : WithTop ℕ) d ⟨(n : ℤ), by omega⟩) =
      ∑ n ∈ Finset.range (m + 1),
        max ((n : ℤ) : ℝ) 0 * decoupledDist1D lam M d ⟨(n : ℤ), by omega⟩ :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hn_le : (n : ℤ) ≤ (m : ℤ) := by have := Finset.mem_range.mp hn; omega
      rw [decoupledDist1D_policyImproveTau_eq_of_le hΛ hlam0 hm.le d hn_le]
  rw [hpre_eq, stationaryNormConst_policyImproveTau hΛ hlam0 hm.le d, policyImproveTau_zero,
    policyImproveNormSum_self, stationaryTailSum_policyImproveTau hΛ] at hpos_tau
  have hT_lam := hasSum_tailSums_eq_weighted (shiftedTailWeight_nonneg hlam0 hlam M m) hw_lam
  have hT_tau :=
    hasSum_tailSums_eq_weighted (shiftedTailWeight_nonneg hτ0 hτ_pos (m : WithTop ℕ) m) hw_tau
  refine ⟨hT_lam.summable, hT_tau.summable, ?_⟩
  rw [hpos_lam, hpos_tau, ← hT_lam.tsum_eq, ← hT_tau.tsum_eq]; ring

private lemma shiftedTailWeight_eq_of_rho_eq {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {m : ℕ}
    (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M)
    (hρ_eq : 1 / lam 0 = ((Λ - 1) / Λ) * policyImproveNormSum lam M m) :
    ∀ k : ℕ, shiftedTailWeight (policyImproveTau Λ lam M m) (m : WithTop ℕ) m k =
      shiftedTailWeight lam M m k := by
  rcases isDispatchPolicy_iff.mp hpol with ⟨hstab, _⟩
  rcases isStableDispatch_iff.mp hstab with ⟨_, hΛ, hlam0, _, htail⟩
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have h1Λ_eq : 1 - 1 / Λ = (Λ - 1) / Λ := by field_simp [hΛ_pos.ne']
  have hρ_eq' : 1 / lam 0 = (1 - 1 / Λ) * policyImproveNormSum lam M m := by rwa [← h1Λ_eq] at hρ_eq
  have hle_pt : ∀ k : ℕ,
      shiftedTailWeight (policyImproveTau Λ lam M m) (m : WithTop ℕ) m k ≤
        shiftedTailWeight lam M m k := fun k ↦ by
    rw [shiftedTailWeight_policyImproveTau Λ hlam0 M m k, ← hρ_eq']
    exact geom_le_shiftedTailWeight hpol hm k
  have hb_has : HasSum (shiftedTailWeight (policyImproveTau Λ lam M m) (m : WithTop ℕ) m)
      (policyImproveNormSum lam M m) := by
    rcases isStableDispatch_iff.mp (isStableDispatch_policyImproveTau hstab hm) with
      ⟨_, _, hτ0, _, hτ_tail⟩
    have h := hasSum_shiftedTailWeight hτ0 hτ_tail (m := m) le_rfl
    rwa [policyImproveNormSum_self, stationaryTailSum_policyImproveTau hΛ] at h
  have ha_has := hasSum_shiftedTailWeight hlam0 htail hm.le
  intro k; by_contra hne
  linarith [hb_has.summable.tsum_lt_tsum hle_pt (lt_of_le_of_ne (hle_pt k) hne) ha_has.summable,
    hb_has.tsum_eq, ha_has.tsum_eq]

/-- Reducing the restaurant disclosure threshold from `M` to `m < M` via `policyImproveTau`
unconditionally weakly reduces the expected order waiting time in `[0, ∞]`. -/
theorem expectedOrderWait_policyImproveTau_le {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {m : ℕ}
    (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M) (d : ℕ) :
    expectedOrderWait μ (policyImproveTau Λ lam M m) (m : WithTop ℕ) d ≤
      expectedOrderWait μ lam M d := by
  rcases isDispatchPolicy_iff.mp hpol with ⟨hstab, _⟩
  rcases isStableDispatch_iff.mp hstab with ⟨_, hΛ, hlam0, hlam, _⟩
  by_cases hsumm : Summable (fun q : BufferState d ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam M d q)
  · have hstab_tau := isStableDispatch_policyImproveTau hstab hm
    have hsumm_tau := summable_decoupledPosMean_policyImproveTau hΛ lam M m d
    obtain ⟨hT_lam, hT_tau, hdiff⟩ := expectedOrderWait_real_diff_eq_tailSums hpol hm d hsumm
    have hle := hT_tau.tsum_le_tsum (tailSum_policyImproveTau_le hpol hm.le) hT_lam
    have hc_pos : 0 < stationaryNormConst lam M d * (1 / lam 0) ^ m :=
      mul_pos (stationaryNormConst_pos hlam0 hlam M d)
        (pow_pos (one_div_pos.mpr (zero_lt_one.trans hlam0)) m)
    have hnonneg : 0 ≤ (∑' q : BufferState d, max (q.1 : ℝ) 0 * decoupledDist1D lam M d q) -
        (∑' q : BufferState d, max (q.1 : ℝ) 0 *
          decoupledDist1D (policyImproveTau Λ lam M m) (m : WithTop ℕ) d q) := by
      rw [hdiff]; exact mul_nonneg hc_pos.le (sub_nonneg.mpr hle)
    rw [expectedOrderWait_eq_ofReal_of_summable hstab M d hsumm,
      expectedOrderWait_eq_ofReal_of_summable hstab_tau (m : WithTop ℕ) d hsumm_tau]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [expectedOrderWait_eq_top_of_not_summable hstab M d hsumm]
    exact le_top

/-- Necessary and sufficient condition for policy improvement to leave expected order waiting time
unchanged: equality holds if and only if
`1 / lam 0 = ((Λ - 1) / Λ) * policyImproveNormSum lam M m`. -/
theorem expectedOrderWait_policyImproveTau_eq_iff {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ}
    {m : ℕ} (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M) (d : ℕ) :
    expectedOrderWait μ (policyImproveTau Λ lam M m) (m : WithTop ℕ) d =
        expectedOrderWait μ lam M d ↔
      1 / lam 0 = ((Λ - 1) / Λ) * policyImproveNormSum lam M m := by
  rcases isDispatchPolicy_iff.mp hpol with ⟨hstab, _⟩
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, hΛ, hlam0, hlam, htail⟩
  have hstab_tau := isStableDispatch_policyImproveTau hstab hm
  have hsumm_tau := summable_decoupledPosMean_policyImproveTau hΛ lam M m d
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hc_pos : 0 < stationaryNormConst lam M d * (1 / lam 0) ^ m :=
    mul_pos (stationaryNormConst_pos hlam0 hlam M d)
      (pow_pos (one_div_pos.mpr (zero_lt_one.trans hlam0)) m)
  have h1Λ_eq : 1 - 1 / Λ = (Λ - 1) / Λ := by field_simp [hΛ_pos.ne']
  constructor
  · intro heq
    have hsumm : Summable (fun q : BufferState d ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam M d q) :=
      by
      by_contra hns
      rw [expectedOrderWait_eq_top_of_not_summable hstab M d hns,
        expectedOrderWait_eq_ofReal_of_summable hstab_tau (m : WithTop ℕ) d hsumm_tau] at heq
      exact ENNReal.ofReal_ne_top heq
    obtain ⟨hT_lam, hT_tau, hdiff⟩ := expectedOrderWait_real_diff_eq_tailSums hpol hm d hsumm
    rw [expectedOrderWait_eq_ofReal_of_summable hstab M d hsumm,
      expectedOrderWait_eq_ofReal_of_summable hstab_tau (m : WithTop ℕ) d hsumm_tau] at heq
    have hμ1 : 0 < 1 / (μ - 1) := one_div_pos.mpr (sub_pos.mpr hμ)
    rcases isStableDispatch_iff.mp hstab_tau with ⟨_, _, hτ0, hτ_pos, _⟩
    have hnn_lam : 0 ≤ ∑' q : BufferState d, max (q.1 : ℝ) 0 * decoupledDist1D lam M d q :=
      tsum_nonneg fun q ↦ mul_nonneg (le_max_right _ _) (decoupledDist1D_nonneg hlam0 hlam M d q)
    have hnn_tau : 0 ≤ ∑' q : BufferState d, max (q.1 : ℝ) 0 *
        decoupledDist1D (policyImproveTau Λ lam M m) (m : WithTop ℕ) d q :=
      tsum_nonneg fun q ↦ mul_nonneg (le_max_right _ _)
        (decoupledDist1D_nonneg hτ0 hτ_pos (m : WithTop ℕ) d q)
    have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)).mp heq
    have htsum_eq :
        (∑' N : ℕ,
          ∑' j : ℕ, shiftedTailWeight (policyImproveTau Λ lam M m) (m : WithTop ℕ) m (N + j)) =
        ∑' N : ℕ, ∑' j : ℕ, shiftedTailWeight lam M m (N + j) := by
      have h0 : (∑' q : BufferState d, max (q.1 : ℝ) 0 * decoupledDist1D lam M d q) -
          (∑' q : BufferState d, max (q.1 : ℝ) 0 *
            decoupledDist1D (policyImproveTau Λ lam M m) (m : WithTop ℕ) d q) = 0 := by linarith
      rw [hdiff, mul_eq_zero] at h0; linarith [h0.resolve_left hc_pos.ne']
    have hN1 :
        (∑' j : ℕ, shiftedTailWeight (policyImproveTau Λ lam M m) (m : WithTop ℕ) m (1 + j)) =
        ∑' j : ℕ, shiftedTailWeight lam M m (1 + j) := by
      by_contra hne
      have hlt := lt_of_le_of_ne (tailSum_policyImproveTau_le hpol hm.le 1) hne
      linarith [hT_tau.tsum_lt_tsum (tailSum_policyImproveTau_le hpol hm.le) hlt hT_lam]
    rw [tsum_shiftedTailWeight_policyImproveTau_add hΛ hlam0 M m 1, pow_one] at hN1
    have ha_split : HasSum (fun j : ℕ ↦ shiftedTailWeight lam M m (j + 1))
        (policyImproveNormSum lam M m - shiftedTailWeight lam M m 0) := by
      refine (hasSum_nat_add_iff 1).mpr ?_
      rw [Finset.sum_range_one, sub_add_cancel]; exact hasSum_shiftedTailWeight hlam0 htail hm.le
    have ha_tsum : (∑' j : ℕ, shiftedTailWeight lam M m (1 + j)) =
        policyImproveNormSum lam M m - 1 / lam 0 := by
      rw [← shiftedTailWeight_zero_of_lt hlam0 hm, ← ha_split.tsum_eq]
      exact tsum_congr fun j ↦ congrArg (shiftedTailWeight lam M m) (Nat.add_comm 1 j)
    rw [ha_tsum] at hN1
    have hsolve : 1 / lam 0 = (1 - 1 / Λ) * policyImproveNormSum lam M m := by linarith
    rwa [h1Λ_eq] at hsolve
  · intro hρ_eq
    have hpt_eq := shiftedTailWeight_eq_of_rho_eq hpol hm hρ_eq
    have hdist_eq : decoupledDist1D (policyImproveTau Λ lam M m) (m : WithTop ℕ) d =
        decoupledDist1D lam M d := by
      ext q
      by_cases hqm : q.1 ≤ (m : ℤ)
      · exact decoupledDist1D_policyImproveTau_eq_of_le hΛ hlam0 hm.le d hqm
      · have hk_gt : (m : ℤ) < q.1 := not_le.mp hqm
        let k : ℕ := (q.1 - (m : ℤ) - 1).toNat
        have hqk : q.1 = (m : ℤ) + (k : ℤ) + 1 := by dsimp [k]; omega
        have h1 := hpt_eq k
        rw [shiftedTailWeight_apply, shiftedTailWeight_apply, policyImproveTau_zero] at h1
        have hρ_ne : (1 / lam 0 : ℝ) ^ m ≠ 0 :=
          pow_ne_zero m (one_div_pos.mpr (zero_lt_one.trans hlam0)).ne'
        have hw_eq : decoupledWeight1D (policyImproveTau Λ lam M m) (m : WithTop ℕ) q.1 =
            decoupledWeight1D lam M q.1 := by
          rw [hqk]
          exact div_left_inj₀ hρ_ne |>.mp h1
        rw [decoupledDist1D_apply, decoupledDist1D_apply,
          stationaryNormConst_policyImproveTau hΛ hlam0 hm.le d, hw_eq]
    rw [expectedOrderWait_eq_one_div_add_decoupledPosMean hstab_tau (m : WithTop ℕ) d,
      expectedOrderWait_eq_one_div_add_decoupledPosMean hstab M d,
      decoupledPosMean_def, decoupledPosMean_def, hdist_eq]

/-- Necessary condition for equality in expected order waiting time after policy improvement. -/
theorem expectedOrderWait_policyImproveTau_eq_only_if {μ Λ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ}
    {m : ℕ} (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M) (d : ℕ)
    (heq : expectedOrderWait μ (policyImproveTau Λ lam M m) (m : WithTop ℕ) d =
      expectedOrderWait μ lam M d) :
    1 / lam 0 = ((Λ - 1) / Λ) * policyImproveNormSum lam M m :=
  (expectedOrderWait_policyImproveTau_eq_iff hpol hm d).mp heq

/-- Policy improvement unconditionally preserves customer order-wait feasibility `IsWaitFeasible`.
-/
theorem isWaitFeasible_policyImproveTau {μ Λ Tstar : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {m d : ℕ}
    (hpol : IsDispatchPolicy μ Λ lam) (hm : (m : WithTop ℕ) < M)
    (hfeas : IsWaitFeasible μ Tstar lam M d) :
    IsWaitFeasible μ Tstar (policyImproveTau Λ lam M m) (m : WithTop ℕ) d := by
  rw [isWaitFeasible_iff] at hfeas ⊢
  exact ⟨hfeas.1, (expectedOrderWait_policyImproveTau_le hpol hm d).trans hfeas.2⟩

/-! ### 4. Infinite-Threshold Specialization (`M = ∞`) -/

/-- When the initial policy uses no restaurant queue disclosure (`M = ⊤`), policy improvement to
any finite threshold `m` weakly reduces expected order waiting time. -/
theorem expectedOrderWait_policyImproveTau_top_le {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hpol : IsDispatchPolicy μ Λ lam) (m d : ℕ) :
    expectedOrderWait μ (policyImproveTau Λ lam ⊤ m) (m : WithTop ℕ) d ≤
      expectedOrderWait μ lam ⊤ d :=
  expectedOrderWait_policyImproveTau_le hpol (WithTop.coe_lt_top m) d

/-- When the initial policy uses no restaurant queue disclosure (`M = ⊤`), policy improvement to
any finite threshold `m` preserves expected rider waiting time. -/
theorem expectedRiderWait_policyImproveTau_top {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hpol : IsDispatchPolicy μ Λ lam) (m d : ℕ) :
    expectedRiderWait μ (policyImproveTau Λ lam ⊤ m) (m : WithTop ℕ) d =
      expectedRiderWait μ lam ⊤ d :=
  expectedRiderWait_policyImproveTau hpol (WithTop.coe_lt_top m) d

/-- Starting from `M = ⊤`, policy improvement to threshold `m` leaves expected order waiting time
unchanged if and only if `lam 0 = Λ` (the base policy already dispatches at full capacity). -/
theorem expectedOrderWait_policyImproveTau_top_eq_iff {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hpol : IsDispatchPolicy μ Λ lam) (m d : ℕ) :
    expectedOrderWait μ (policyImproveTau Λ lam ⊤ m) (m : WithTop ℕ) d =
        expectedOrderWait μ lam ⊤ d ↔
      lam 0 = Λ := by
  rcases isStableDispatch_iff.mp (isDispatchPolicy_iff.mp hpol).1 with ⟨_, hΛ, hlam0, _, _⟩
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hlam0_pos : 0 < lam 0 := zero_lt_one.trans hlam0
  have h1ρ_ne : 1 - 1 / lam 0 ≠ 0 := (sub_pos.mpr ((div_lt_one hlam0_pos).mpr hlam0)).ne'
  rw [expectedOrderWait_policyImproveTau_eq_iff hpol (WithTop.coe_lt_top m) d,
    policyImproveNormSum_top]
  constructor
  · intro h
    have hmul : (1 / lam 0) * (Λ * (1 - 1 / lam 0)) = (Λ - 1) * (1 / lam 0) := by
      field_simp [hΛ_pos.ne', h1ρ_ne] at h ⊢; linarith
    have hcancel : Λ * (1 - 1 / lam 0) = Λ - 1 :=
      mul_left_cancel₀ (one_div_ne_zero hlam0_pos.ne') (by linarith)
    field_simp [hlam0_pos.ne'] at hcancel; linarith
  · intro h
    rw [h]
    have h1Λ_ne : 1 - 1 / Λ ≠ 0 := (sub_pos.mpr ((div_lt_one hΛ_pos).mpr hΛ)).ne'
    field_simp [hΛ_pos.ne', h1Λ_ne]

/-- Policy improvement from `M = ⊤` to any finite threshold `m` preserves `IsWaitFeasible`. -/
theorem isWaitFeasible_policyImproveTau_top {μ Λ Tstar : ℝ} {lam : ℕ → ℝ} (m d : ℕ)
    (hpol : IsDispatchPolicy μ Λ lam) (hfeas : IsWaitFeasible μ Tstar lam ⊤ d) :
    IsWaitFeasible μ Tstar (policyImproveTau Λ lam ⊤ m) (m : WithTop ℕ) d :=
  isWaitFeasible_policyImproveTau hpol (WithTop.coe_lt_top m) hfeas

/-! ### 5. Concrete Intended-Domain Strict Improvement Witness -/

/-- Concrete numerical benchmark (`μ = 3 / 2`, `Λ = 3 / 2`, `lam ≡ 6 / 5`, `M = ⊤`, `m = 0`,
`d = 0`): policy improvement constructs an admissible dispatch policy `τ` (with `τ 0 = 6 / 5`,
`τ 1 = 3 / 5`, and `τ (k + 2) = 3 / 2`) that preserves expected rider waiting time while strictly
reducing expected order waiting time from `7` to `9 / 2`. -/
theorem policyImprove_strict_improvement_witness :
    let μ : ℝ := 3 / 2
    let Λ : ℝ := 3 / 2
    let lam : ℕ → ℝ := fun _ ↦ 6 / 5
    let τ : ℕ → ℝ := policyImproveTau Λ lam ⊤ 0
    IsDispatchPolicy μ Λ lam ∧
      IsDispatchPolicy μ Λ τ ∧
      expectedOrderWait μ lam ⊤ 0 = ENNReal.ofReal 7 ∧
      expectedOrderWait μ τ (0 : WithTop ℕ) 0 = ENNReal.ofReal (9 / 2) ∧
      expectedOrderWait μ τ (0 : WithTop ℕ) 0 < expectedOrderWait μ lam ⊤ 0 ∧
      expectedRiderWait μ τ (0 : WithTop ℕ) 0 = expectedRiderWait μ lam ⊤ 0 := by
  intro μ Λ lam τ
  have htail : Summable (stationaryTailTerm lam) := by
    have hg : Summable (fun k : ℕ ↦ (5 / 6 : ℝ) * (5 / 6 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (5 / 6 : ℝ)
    refine hg.congr fun k ↦ ?_
    rw [stationaryTailTerm_def]; dsimp only [lam]
    conv_rhs =>
      rw [Finset.prod_const, Nat.card_Icc, show k + 1 + 1 - 1 = k + 1 by omega, pow_succ']
    norm_num
  have hstab : IsStableDispatch μ Λ lam := isStableDispatch_iff.mpr
    ⟨by norm_num [μ], by norm_num [Λ], by norm_num [lam], fun _ _ ↦ by norm_num [lam], htail⟩
  have hpol : IsDispatchPolicy μ Λ lam :=
    isDispatchPolicy_iff.mpr ⟨hstab, fun _ ↦ by norm_num [lam, Λ]⟩
  have hpol_tau : IsDispatchPolicy μ Λ τ :=
    isDispatchPolicy_policyImproveTau hpol (WithTop.coe_lt_top 0)
  have hwait_lam : expectedOrderWait μ lam ⊤ 0 = ENNReal.ofReal 7 := by
    rw [expectedOrderWait_top (by norm_num [μ]) (by norm_num [lam]) 0]
    congr 1; norm_num [μ, lam]
  have hwait_tau : expectedOrderWait μ τ (0 : WithTop ℕ) 0 = ENNReal.ofReal (9 / 2) := by
    have hstab_tau := (isDispatchPolicy_iff.mp hpol_tau).1
    rcases isStableDispatch_iff.mp hstab_tau with ⟨_, hΛ, hτ0, hτ_pos, hτ_tail⟩
    have hsumm_tau := summable_decoupledPosMean_policyImproveTau hΛ lam ⊤ 0 0
    obtain ⟨hw_tau, hpos_tau⟩ :=
      decoupledPosMean_tsum_decomp hτ0 hτ_pos hτ_tail (m := 0) le_rfl 0 hsumm_tau
    have hT_tau :=
      hasSum_tailSums_eq_weighted (shiftedTailWeight_nonneg hτ0 hτ_pos ((0 : ℕ) : WithTop ℕ) 0)
        hw_tau
    have hgeom : HasSum (fun N : ℕ ↦ policyImproveNormSum lam ⊤ 0 * (1 / Λ) ^ N)
        (policyImproveNormSum lam ⊤ 0 / (1 - 1 / Λ)) := by
      have hg := (hasSum_geometric_of_lt_one (r := 1 / Λ) (by norm_num [Λ])
        (by norm_num [Λ])).mul_left (policyImproveNormSum lam ⊤ 0)
      rwa [← div_eq_mul_inv] at hg
    have hlam0 : 1 < lam 0 := by norm_num [lam]
    have hT_val :
        (∑' k : ℕ, ((k : ℝ) + 1) * shiftedTailWeight τ ((0 : ℕ) : WithTop ℕ) 0 k) =
          policyImproveNormSum lam ⊤ 0 / (1 - 1 / Λ) := by
      have hcongr : HasSum
          (fun N : ℕ ↦ ∑' j : ℕ, shiftedTailWeight τ ((0 : ℕ) : WithTop ℕ) 0 (N + j))
          (policyImproveNormSum lam ⊤ 0 / (1 - 1 / Λ)) :=
        hgeom.congr_fun fun N ↦ tsum_shiftedTailWeight_policyImproveTau_add hΛ hlam0 ⊤ 0 N
      exact hT_tau.unique hcongr
    rw [← Nat.cast_zero]
    dsimp only [τ] at hpos_tau hT_val ⊢
    have hzero_term : max (((0 : ℕ) : ℤ) : ℝ) 0 = 0 := by simp
    rw [expectedOrderWait_eq_ofReal_of_summable hstab_tau ((0 : ℕ) : WithTop ℕ) 0 hsumm_tau,
      hpos_tau, hT_val, Finset.sum_range_one, hzero_term, zero_mul, zero_add,
      stationaryNormConst_policyImproveTau hΛ hlam0 (m := 0) le_top 0,
      stationaryNormConst_top, policyImproveTau_zero, policyImproveNormSum_top]
    congr 1; norm_num [μ, Λ, lam]
  have hlt : expectedOrderWait μ τ (0 : WithTop ℕ) 0 < expectedOrderWait μ lam ⊤ 0 := by
    rw [hwait_tau, hwait_lam]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  refine ⟨hpol, hpol_tau, hwait_lam, hwait_tau, hlt, ?_⟩
  simpa only [Nat.cast_zero] using expectedRiderWait_policyImproveTau_top hpol 0 0

end Papers.arxiv_2109_14156
