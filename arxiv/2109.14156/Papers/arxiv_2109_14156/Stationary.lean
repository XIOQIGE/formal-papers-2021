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
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Stationary Distribution, Global Balance, Queue Decoupling, and `M = ∞` Closed Forms

Establishes the product-form stationary distribution of the 2D meal-delivery Markov chain, its
uniqueness among nonnegative normalized global-balance solutions, queue decoupling onto the 1D
chain `Q*` (and generator stationarity on `ProbabilityTheory.intBirthDeathGen`), arrival-rate
conservation, Little's Law waiting-time identities, and closed-form waiting times for $M = \infty$.

## Main declarations

- **Normalization and marginals**: `hasSum_stationaryDist2D`, `tsum_stationaryDist2D`,
  `hasSum_stationaryDist2D_q1`, `hasSum_decoupledDist1D`, `tsum_decoupledDist1D`.
- **2D global balance and uniqueness**: `isGlobalBalance2D_stationaryDist2D`,
  `eq_stationaryDist2D_of_isGlobalBalance2D`.
- **Queue decoupling and 1D balance**: `decoupledDist1D_detailed_balance`,
  `decoupledDist1D_global_balance`, `tsum_decoupledDist1D_mul_decoupledIntGen_eq_zero`,
  `eq_decoupledDist1D_of_isGlobalBalance1D`.
- **Little's Law waiting times and lower bound**: `effectiveOrderArrivalRate_eq_one`,
  `effectiveRiderArrivalRate_eq_one`, `expectedOrderWait_eq_one_div_add_decoupledPosMean`,
  `one_div_le_expectedOrderWait`, `expectedRiderWait_eq_neg_decoupledNegMean`.
- **Closed forms for $M = \infty$**: `expectedOrderWait_top`,
  `expectedOrderWait_top_eq_excessDelay`, `expectedRiderWait_top`,
  `expectedRiderWait_top_eq_constantRate`, `expectedRiderWait_top_eq_sub_div`.
- **Source-errata counterexample**: `exists_isDispatchPolicy_literalC1Typo_ne`.

## Source correspondence

Corresponds to Section 3 (`main.tex:173-252`, Proposition 1, Lemma 1 ``,
Section 3.2.2 ``, Lemma 2 ``, and Lemma 3
``) and `appendix.tex:1-71` of Weng–Yu (`arXiv:2109.14156v1`).

## Formalization Notes

`exists_isDispatchPolicy_literalC1Typo_ne` verifies the normalization-constant index discrepancy in
`main.tex:213` (and `main.tex:158`), recorded in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2109_14156

open scoped BigOperators ENNReal
/-! ### 0. Internal State-Shift and Constant-Tail Helpers -/

private abbrev bZero (d : ℕ) : BufferState d := ⟨-(d : ℤ), le_rfl⟩
private def bSucc {d : ℕ} (q : BufferState d) : BufferState d := ⟨q.1 + 1, by have := q.2; omega⟩
private def bMaxPred {d : ℕ} (q : BufferState d) : BufferState d :=
  ⟨max (-(d : ℤ)) (q.1 - 1), le_max_left _ _⟩
private lemma bSucc_inj {d : ℕ} : Function.Injective (@bSucc d) := fun _ _ h ↦
  Subtype.ext (by have := congrArg Subtype.val h; dsimp [bSucc] at this; omega)
private lemma bMaxPred_bSucc {d : ℕ} (q : BufferState d) : bMaxPred (bSucc q) = q :=
  Subtype.ext (by have := q.2; dsimp [bMaxPred, bSucc]; omega)
private def bufferNatEquiv (d : ℕ) : ℕ ≃ BufferState d where
  toFun k := ⟨(k : ℤ) - (d : ℤ), by omega⟩
  invFun q := (q.1 + (d : ℤ)).toNat
  left_inv k := by simp
  right_inv q := Subtype.ext (by have := q.2; dsimp; omega)
@[simp] private lemma bufferNatEquiv_apply (d k : ℕ) :
    (bufferNatEquiv d k).1 = (k : ℤ) - (d : ℤ) := rfl
private lemma bSucc_bufferNatEquiv (d k : ℕ) :
    bSucc (bufferNatEquiv d k) = bufferNatEquiv d (k + 1) :=
  Subtype.ext (by dsimp [bSucc, bufferNatEquiv]; omega)
private lemma hasSum_bPred_ite {d : ℕ} {f : BufferState d → ℝ} {s : ℝ} (hf : HasSum f s) :
    HasSum (fun q : BufferState d ↦ if -(d : ℤ) < q.1 then f (bMaxPred q) else 0) s := by
  refine (bSucc_inj.hasSum_iff fun q hq ↦ ?_).mp (hf.congr_fun fun q ↦ ?_)
  · split_ifs with hgt
    · exact (hq ⟨bMaxPred q, Subtype.ext (by dsimp [bMaxPred, bSucc]; omega)⟩).elim
    · rfl
  · have hgt : -(d : ℤ) < (bSucc q).1 := by have := q.2; dsimp [bSucc]; omega
    dsimp only [Function.comp_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim), bMaxPred_bSucc]
private lemma hasSum_dPred_ite {d : ℕ} {f : DispatchState d → ℝ} {s : ℝ} (hf : HasSum f s) :
    HasSum (fun P : DispatchState d ↦
      if -(d : ℤ) < P.2.1 then f (P.1, bMaxPred P.2) else 0) s := by
  let shift : DispatchState d → DispatchState d := fun P ↦ (P.1, bSucc P.2)
  have hinj : Function.Injective shift := fun _ _ hab ↦ Prod.ext
    (by simpa [shift] using congrArg Prod.fst hab)
    (bSucc_inj (by simpa [shift] using congrArg Prod.snd hab))
  refine (hinj.hasSum_iff fun P hP ↦ ?_).mp (hf.congr_fun fun P ↦ ?_)
  · split_ifs with hgt
    · exact (hP ⟨(P.1, bMaxPred P.2),
        Prod.ext rfl (Subtype.ext (by dsimp [shift, bMaxPred, bSucc]; omega))⟩).elim
    · rfl
  · have hgt : -(d : ℤ) < (shift P).2.1 := by have := P.2.2; dsimp [shift, bSucc]; omega
    dsimp only [Function.comp_apply]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim)]
    exact congrArg f (Prod.ext rfl (by dsimp [shift]; exact bMaxPred_bSucc P.2))
private lemma hasSum_geometric_q1 {μ : ℝ} (hμ : 1 < μ) :
    HasSum (fun q₁ : ℕ ↦ (1 - 1 / μ) * (1 / μ) ^ q₁) 1 := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hr_lt : 1 / μ < 1 := (div_lt_one hμ_pos).mpr hμ
  have h := (hasSum_geometric_of_lt_one (one_div_pos.mpr hμ_pos).le hr_lt).mul_left (1 - 1 / μ)
  rwa [mul_inv_cancel₀ (sub_pos.mpr hr_lt).ne'] at h
private lemma q1_nonneg {μ : ℝ} (hμ : 1 < μ) (q₁ : ℕ) : 0 ≤ (1 - 1 / μ) * (1 / μ) ^ q₁ :=
  mul_nonneg (sub_nonneg.mpr ((div_lt_one (zero_lt_one.trans hμ)).mpr hμ).le) (by positivity)
private lemma topConstLam_isStable {μ lam₀ : ℝ} (hμ : 1 < μ) (hlam0 : 1 < lam₀) :
    IsStableDispatch μ 2 (fun i ↦ if i = 0 then lam₀ else 2) := by
  rw [isStableDispatch_iff]
  refine ⟨hμ, by norm_num, by simpa using hlam0, fun i hi ↦ by simp [hi.ne'], ?_⟩
  refine ((summable_geometric_two.mul_left (1 / 2 : ℝ)).congr
    fun k ↦ (pow_succ' (1 / 2 : ℝ) k).symm).congr fun k ↦ ?_
  rw [stationaryTailTerm_def, Finset.prod_congr rfl fun j hj ↦ ?_, Finset.prod_const,
    Nat.card_Icc, show k + 1 + 1 - 1 = k + 1 by omega]
  simp [Nat.ne_of_gt (Finset.mem_Icc.mp hj).1]

/-! ### 1. Tail Series, Normalizing Constant, Weights, and Normalization -/

lemma stationaryTailTerm_pos {lam : ℕ → ℝ} (hlam : ∀ i, 0 < i → 0 < lam i) (k : ℕ) :
    0 < stationaryTailTerm lam k := by
  rw [stationaryTailTerm_def]
  exact Finset.prod_pos fun j hj ↦ one_div_pos.mpr (hlam j (Finset.mem_Icc.mp hj).1)
lemma stationaryTailTerm_nonneg {lam : ℕ → ℝ} (hlam : ∀ i, 0 < i → 0 < lam i) (k : ℕ) :
    0 ≤ stationaryTailTerm lam k := (stationaryTailTerm_pos hlam k).le
lemma stationaryTailSum_nonneg {lam : ℕ → ℝ} (hlam : ∀ i, 0 < i → 0 < lam i) :
    0 ≤ stationaryTailSum lam := by
  rw [stationaryTailSum_def]; exact tsum_nonneg (stationaryTailTerm_nonneg hlam)
private lemma normDenom_pos {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (m d : ℕ) :
    0 < (1 / lam 0) ^ (-(d : ℤ)) - (1 / lam 0) ^ (m + 1) +
      (1 - 1 / lam 0) * (1 / lam 0) ^ m * stationaryTailSum lam := by
  have hρ_pos : 0 < 1 / lam 0 := one_div_pos.mpr (zero_lt_one.trans hlam0)
  have hρ_lt : 1 / lam 0 < 1 := (div_lt_one (zero_lt_one.trans hlam0)).mpr hlam0
  have h1 : 1 ≤ (1 / lam 0) ^ (-(d : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact one_le_inv_iff₀.mpr ⟨pow_pos hρ_pos d, pow_le_one₀ hρ_pos.le hρ_lt.le⟩
  linarith [show (1 / lam 0) ^ (m + 1) < 1 from pow_lt_one₀ hρ_pos.le hρ_lt (Nat.succ_ne_zero m),
    mul_nonneg (mul_nonneg (sub_pos.mpr hρ_lt).le (pow_nonneg hρ_pos.le m))
      (stationaryTailSum_nonneg hlam)]
lemma stationaryNormConst_pos {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (d : ℕ) :
    0 < stationaryNormConst lam M d := by
  have hρ_lt : 1 / lam 0 < 1 := (div_lt_one (zero_lt_one.trans hlam0)).mpr hlam0; cases M with
  | top =>
    rw [stationaryNormConst_top]
    exact mul_pos (sub_pos.mpr hρ_lt) (zpow_pos (one_div_pos.mpr (zero_lt_one.trans hlam0)) _)
  | coe m =>
    rw [ENat.some_eq_natCast, stationaryNormConst_coe]
    exact div_pos (sub_pos.mpr hρ_lt) (normDenom_pos hlam0 hlam m d)
lemma decoupledWeight1D_pos {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (q : ℤ) :
    0 < decoupledWeight1D lam M q := by
  have hρ_pos : 0 < 1 / lam 0 := one_div_pos.mpr (zero_lt_one.trans hlam0); cases M with
  | top => rw [decoupledWeight1D_top]; exact zpow_pos hρ_pos q
  | coe m =>
    rw [ENat.some_eq_natCast]; by_cases hq : q ≤ (m : ℤ)
    · rw [decoupledWeight1D_coe_of_le lam m hq]; exact zpow_pos hρ_pos q
    · rw [decoupledWeight1D_coe_of_gt lam m (not_le.mp hq)]
      exact mul_pos (zpow_pos hρ_pos _)
        (Finset.prod_pos fun i hi ↦ one_div_pos.mpr (hlam i (Finset.mem_Icc.mp hi).1))
lemma decoupledWeight1D_detailed_balance {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (q : ℤ) : decoupledWeight1D lam M q =
      decoupledWeight1D lam M (q + 1) * lam (disclosureSignal M (q + 1)) := by
  have h0 : lam 0 ≠ 0 := (zero_lt_one.trans hlam0).ne'; cases M with
  | top => rw [decoupledWeight1D_top, decoupledWeight1D_top, disclosureSignal_top,
      zpow_add_one₀ (one_div_ne_zero h0), mul_assoc, one_div_mul_cancel h0, mul_one]
  | coe m =>
    rw [ENat.some_eq_natCast]; by_cases hq1 : q + 1 ≤ (m : ℤ)
    · rw [decoupledWeight1D_coe_of_le lam m (by omega), decoupledWeight1D_coe_of_le lam m hq1,
        disclosureSignal_of_le hq1, zpow_add_one₀ (one_div_ne_zero h0), mul_assoc,
        one_div_mul_cancel h0, mul_one]
    · rw [decoupledWeight1D_coe_of_gt lam m (not_le.mp hq1),
        disclosureSignal_of_gt (not_le.mp hq1)]; by_cases hqm : q ≤ (m : ℤ)
      · have heq : q = (m : ℤ) := by omega
        subst heq; rw [decoupledWeight1D_coe_of_le lam m le_rfl,
          show ((m : ℤ) + 1 - (m : ℤ)).toNat = 1 by omega, Finset.Icc_self, Finset.prod_singleton,
          mul_assoc, one_div_mul_cancel (hlam 1 Nat.zero_lt_one).ne', mul_one]
      · rw [decoupledWeight1D_coe_of_gt lam m (not_le.mp hqm),
          show (q + 1 - (m : ℤ)).toNat = (q - (m : ℤ)).toNat + 1 by omega,
          Finset.prod_Icc_succ_top (by omega : 1 ≤ (q - (m : ℤ)).toNat + 1),
          mul_assoc, mul_assoc, one_div_mul_cancel (hlam _ (Nat.succ_pos _)).ne', mul_one]
private lemma dw1_db_pred {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (q : ℤ) :
    decoupledWeight1D lam M (q - 1) = decoupledWeight1D lam M q * lam (disclosureSignal M q) := by
  simpa only [sub_add_cancel] using decoupledWeight1D_detailed_balance hlam0 hlam M (q - 1)
/-- The unnormalized 1D weight `decoupledWeight1D lam M` sums over `BufferState d` to
`1 / stationaryNormConst lam M d`. -/
theorem hasSum_decoupledWeight1D {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (htail : Summable (stationaryTailTerm lam))
    (M : WithTop ℕ) (d : ℕ) : HasSum (fun q : BufferState d ↦ decoupledWeight1D lam M q.1)
      (1 / stationaryNormConst lam M d) := by
  have hlam0_pos : 0 < lam 0 := zero_lt_one.trans hlam0; set ρ : ℝ := 1 / lam 0
  have hρ_pos : 0 < ρ := one_div_pos.mpr hlam0_pos
  have hρ_lt : ρ < 1 := (div_lt_one hlam0_pos).mpr hlam0
  have h1ρ_ne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ_lt).ne'; rw [← (bufferNatEquiv d).hasSum_iff]
  cases M with
  | top =>
    have h := (hasSum_geometric_of_lt_one hρ_pos.le hρ_lt).mul_left (ρ ^ (-(d : ℤ)))
    rw [show ρ ^ (-(d : ℤ)) * (1 - ρ)⁻¹ = 1 / stationaryNormConst lam ⊤ d by
      rw [stationaryNormConst_top, zpow_neg, one_div, mul_inv, mul_comm]] at h
    refine h.congr_fun fun k ↦ ?_; simp only [Function.comp_apply, bufferNatEquiv_apply,
      decoupledWeight1D_top]; rw [← zpow_natCast ρ k, ← zpow_add₀ hρ_pos.ne', add_comm,
      ← sub_eq_add_neg]
  | coe m =>
    rw [ENat.some_eq_natCast]
    let f : ℕ → ℝ := fun k ↦ decoupledWeight1D lam (m : WithTop ℕ) (bufferNatEquiv d k).1
    have htail_sum : HasSum (fun n ↦ f (n + (d + m + 1))) (ρ ^ m * stationaryTailSum lam) := by
      have hmul := htail.hasSum.mul_left (ρ ^ m); rw [← stationaryTailSum_def] at hmul
      refine hmul.congr_fun fun n ↦ ?_; dsimp only [f]
      rw [decoupledWeight1D_coe_of_gt lam m (by simp; omega),
        show ((bufferNatEquiv d (n + (d + m + 1))).1 - (m : ℤ)).toNat = n + 1 by simp; omega,
        zpow_natCast, stationaryTailTerm_def]
    have hpre : ∑ k ∈ Finset.range (d + m + 1), f k =
        (ρ ^ (-(d : ℤ)) - ρ ^ (m + 1)) / (1 - ρ) := by
      rw [Finset.sum_congr rfl fun k hk ↦ ?_, ← Finset.mul_sum, geom_sum_eq hρ_lt.ne]
      · have hcancel : ρ ^ (-(d : ℤ)) * ρ ^ (d + m + 1) = ρ ^ (m + 1) := by
          rw [show d + m + 1 = d + (m + 1) by omega, pow_add, ← mul_assoc, zpow_neg,
            zpow_natCast, inv_mul_cancel₀ (pow_ne_zero d hρ_pos.ne'), one_mul]
        rw [mul_div_assoc', mul_sub, mul_one, hcancel]
        field_simp [h1ρ_ne, sub_ne_zero.mpr hρ_lt.ne]; ring
      · have hk_lt := Finset.mem_range.mp hk; dsimp only [f]
        rw [decoupledWeight1D_coe_of_le lam m (by simp; omega), bufferNatEquiv_apply,
          sub_eq_neg_add, zpow_add₀ hρ_pos.ne', zpow_natCast]
    have hfull := (hasSum_nat_add_iff (d + m + 1)).mp htail_sum
    rw [hpre, show ρ ^ m * stationaryTailSum lam + (ρ ^ (-(d : ℤ)) - ρ ^ (m + 1)) / (1 - ρ) =
        1 / stationaryNormConst lam (m : WithTop ℕ) d by
      rw [stationaryNormConst_coe]; have hden := (normDenom_pos hlam0 hlam m d).ne'
      dsimp only [ρ] at h1ρ_ne ⊢; field_simp [h1ρ_ne, hden]; ring] at hfull; exact hfull

/-- The decoupled 1D distribution `decoupledDist1D lam M d` sums to `1`. -/
theorem hasSum_decoupledDist1D {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (hlam : ∀ i, 0 < i → 0 < lam i)
    (htail : Summable (stationaryTailTerm lam)) (M : WithTop ℕ) (d : ℕ) :
    HasSum (decoupledDist1D lam M d) 1 := by
  have h := (hasSum_decoupledWeight1D hlam0 hlam htail M d).mul_left (stationaryNormConst lam M d)
  rw [mul_one_div_cancel (stationaryNormConst_pos hlam0 hlam M d).ne'] at h
  exact h.congr_fun fun q ↦ (decoupledDist1D_apply lam M d q).symm
lemma summable_decoupledDist1D {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (hlam : ∀ i, 0 < i → 0 < lam i)
    (htail : Summable (stationaryTailTerm lam)) (M : WithTop ℕ) (d : ℕ) :
    Summable (decoupledDist1D lam M d) := (hasSum_decoupledDist1D hlam0 hlam htail M d).summable
lemma tsum_decoupledDist1D {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (hlam : ∀ i, 0 < i → 0 < lam i)
    (htail : Summable (stationaryTailTerm lam)) (M : WithTop ℕ) (d : ℕ) :
    ∑' q : BufferState d, decoupledDist1D lam M d q = 1 :=
  (hasSum_decoupledDist1D hlam0 hlam htail M d).tsum_eq
lemma decoupledDist1D_pos {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (hlam : ∀ i, 0 < i → 0 < lam i)
    (M : WithTop ℕ) (d : ℕ) (q : BufferState d) : 0 < decoupledDist1D lam M d q := by
  rw [decoupledDist1D_apply]
  exact mul_pos (stationaryNormConst_pos hlam0 hlam M d) (decoupledWeight1D_pos hlam0 hlam M q.1)
lemma decoupledDist1D_nonneg {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (hlam : ∀ i, 0 < i → 0 < lam i)
    (M : WithTop ℕ) (d : ℕ) (q : BufferState d) : 0 ≤ decoupledDist1D lam M d q :=
  (decoupledDist1D_pos hlam0 hlam M d q).le
lemma stationaryDist2D_pos {μ : ℝ} (hμ : 1 < μ) {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (d : ℕ) (P : DispatchState d) :
    0 < stationaryDist2D μ lam M d P := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ; rw [stationaryDist2D_apply]
  exact mul_pos (mul_pos (mul_pos (stationaryNormConst_pos hlam0 hlam M d)
    (sub_pos.mpr ((div_lt_one hμ_pos).mpr hμ))) (pow_pos (one_div_pos.mpr hμ_pos) P.1))
    (decoupledWeight1D_pos hlam0 hlam M P.2.1)
lemma stationaryDist2D_nonneg {μ : ℝ} (hμ : 1 < μ) {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (d : ℕ) (P : DispatchState d) :
    0 ≤ stationaryDist2D μ lam M d P := (stationaryDist2D_pos hμ hlam0 hlam M d P).le

/-- Under `IsStableDispatch`, the product-form 2D distribution `stationaryDist2D μ lam M d` sums
to `1`. -/
theorem hasSum_stationaryDist2D {μ Λ : ℝ} {lam : ℕ → ℝ} (hstab : IsStableDispatch μ Λ lam)
    (M : WithTop ℕ) (d : ℕ) : HasSum (stationaryDist2D μ lam M d) 1 := by
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, _, hlam0, hlam, htail⟩
  have hq1 := hasSum_geometric_q1 hμ; have hq2 := hasSum_decoupledDist1D hlam0 hlam htail M d
  have hprod := hq1.mul hq2 (hq1.summable.mul_of_nonneg hq2.summable (q1_nonneg hμ)
    (decoupledDist1D_nonneg hlam0 hlam M d)); rw [one_mul] at hprod
  refine hprod.congr_fun fun P ↦ by rw [stationaryDist2D_apply, decoupledDist1D_apply]; ring
lemma summable_stationaryDist2D {μ Λ : ℝ} {lam : ℕ → ℝ} (hstab : IsStableDispatch μ Λ lam)
    (M : WithTop ℕ) (d : ℕ) : Summable (stationaryDist2D μ lam M d) :=
  (hasSum_stationaryDist2D hstab M d).summable
lemma tsum_stationaryDist2D {μ Λ : ℝ} {lam : ℕ → ℝ} (hstab : IsStableDispatch μ Λ lam)
    (M : WithTop ℕ) (d : ℕ) : ∑' P : DispatchState d, stationaryDist2D μ lam M d P = 1 :=
  (hasSum_stationaryDist2D hstab M d).tsum_eq

/-- Marginalizing `stationaryDist2D μ lam M d` over `q₁ : ℕ` yields `decoupledDist1D lam M d q₂`.
-/
theorem hasSum_stationaryDist2D_q1 {μ : ℝ} (hμ : 1 < μ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (q₂ : BufferState d) :
    HasSum (fun q₁ : ℕ ↦ stationaryDist2D μ lam M d (q₁, q₂)) (decoupledDist1D lam M d q₂) := by
  have h := (hasSum_geometric_q1 hμ).mul_right (decoupledDist1D lam M d q₂); rw [one_mul] at h
  refine h.congr_fun fun q₁ ↦ by rw [stationaryDist2D_apply, decoupledDist1D_apply]; ring
lemma tsum_stationaryDist2D_q1 {μ : ℝ} (hμ : 1 < μ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (q₂ : BufferState d) : (∑' q₁ : ℕ, stationaryDist2D μ lam M d (q₁, q₂)) =
      decoupledDist1D lam M d q₂ := (hasSum_stationaryDist2D_q1 hμ lam M d q₂).tsum_eq

/-! ### 2. Detailed Balance, Global Balance, Generator Stationarity, and Uniqueness -/

private lemma bSucc_bMaxPred_of_gt {d : ℕ} {q : BufferState d} (hq : -(d : ℤ) < q.1) :
    bSucc (bMaxPred q) = q := Subtype.ext (by dsimp [bSucc, bMaxPred]; omega)

/-- The decoupled 1D distribution `decoupledDist1D lam M d` satisfies 1D detailed balance
`IsDetailedBalance1D`. -/
theorem decoupledDist1D_detailed_balance {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (d : ℕ) :
    IsDetailedBalance1D lam M d (decoupledDist1D lam M d) := by
  rw [isDetailedBalance1D_iff]; intro q
  rw [decoupledDist1D_apply, decoupledDist1D_apply, mul_assoc,
    ← decoupledWeight1D_detailed_balance hlam0 hlam M q.1]
private lemma hasSum_decoupledOffDiagRate (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (ν : BufferState d → ℝ) (q : BufferState d) :
    HasSum (fun p : BufferState d ↦ ν p * decoupledOffDiagRate lam M d p q)
      ((if -(d : ℤ) < q.1 then ν (bMaxPred q) else 0) +
        ν (bSucc q) * lam (disclosureSignal M (bSucc q).1)) := by
  have hq := q.2; have hne : bMaxPred q ≠ bSucc q := fun h ↦ by
    have := congrArg Subtype.val h; dsimp [bMaxPred, bSucc] at this; omega
  convert (hasSum_sum_of_ne_finset_zero (s := ({bMaxPred q, bSucc q} : Finset (BufferState d)))
      fun p hp ↦ ?_ : HasSum _ _) using 1
  · rw [Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
      show decoupledOffDiagRate lam M d (bSucc q) q = lam (disclosureSignal M (bSucc q).1) by
        rw [decoupledOffDiagRate_def]
        simp [bSucc, show q.1 ≠ q.1 + 1 + 1 by omega, show -(d : ℤ) < q.1 + 1 by omega],
      show ν (bMaxPred q) * decoupledOffDiagRate lam M d (bMaxPred q) q =
          if -(d : ℤ) < q.1 then ν (bMaxPred q) else 0 by
        by_cases hq : -(d : ℤ) < q.1
        · rw [decoupledOffDiagRate_def]; simp [bMaxPred, hq]
        · rw [show bMaxPred q = q from Subtype.ext (by dsimp [bMaxPred]; omega),
            decoupledOffDiagRate_def]; simp [hq]]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have hp2 := p.2; rw [decoupledOffDiagRate_def]; split_ifs
    · exact (hp.1 (Subtype.ext (by dsimp [bMaxPred]; omega))).elim
    · exact (hp.2 (Subtype.ext (by dsimp [bSucc]; omega))).elim
    · simp

/-- Any weight function satisfying 1D detailed balance `IsDetailedBalance1D` also satisfies 1D
global balance `IsGlobalBalance1D`. -/
theorem isGlobalBalance1D_of_isDetailedBalance1D {lam : ℕ → ℝ} {M : WithTop ℕ} {d : ℕ}
    {ν : BufferState d → ℝ} (hdb : IsDetailedBalance1D lam M d ν) :
    IsGlobalBalance1D lam M d ν := by
  rw [isDetailedBalance1D_iff] at hdb; rw [isGlobalBalance1D_iff]; intro q
  convert hasSum_decoupledOffDiagRate lam M d ν q using 1
  rw [decoupledOutgoingRate_def, decoupledDeathRate_def]; by_cases hq : -(d : ℤ) < q.1
  · have hstep := hdb (bMaxPred q)
    rw [show (⟨(bMaxPred q).1 + 1, _⟩ : BufferState d) = bSucc (bMaxPred q) from rfl,
      bSucc_bMaxPred_of_gt hq, show (bMaxPred q).1 + 1 = q.1 by dsimp [bMaxPred]; omega] at hstep
    simp only [hq, ↓reduceIte]; dsimp only [bSucc]; rw [hstep, ← hdb q]; ring
  · simp only [hq, ↓reduceIte, add_zero, zero_add]; dsimp only [bSucc]; rw [mul_one]; exact hdb q

/-- The decoupled 1D distribution `decoupledDist1D lam M d` satisfies 1D global balance
`IsGlobalBalance1D`. -/
theorem decoupledDist1D_global_balance {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (d : ℕ) :
    IsGlobalBalance1D lam M d (decoupledDist1D lam M d) :=
  isGlobalBalance1D_of_isDetailedBalance1D (decoupledDist1D_detailed_balance hlam0 hlam M d)

/-- Generator stationarity of `decoupledDist1D` with respect to `decoupledIntGen`
(`ProbabilityTheory.intBirthDeathGen`): `∑' q, ν(q) (L f)(q) = 0` whenever `ν f` and `ν (f ∘ (·+1))`
are summable. -/
theorem tsum_decoupledDist1D_mul_decoupledIntGen_eq_zero {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (d : ℕ) {f : ℤ → ℝ}
    (hf0 : Summable (fun q : BufferState d ↦ decoupledDist1D lam M d q * f q.1))
    (hf1 : Summable (fun q : BufferState d ↦ decoupledDist1D lam M d q * f (q.1 + 1))) :
    (∑' q : BufferState d, decoupledDist1D lam M d q * decoupledIntGen lam M d f q.1) = 0 := by
  have hdb := isDetailedBalance1D_iff.mp (decoupledDist1D_detailed_balance hlam0 hlam M d)
  let g : BufferState d → ℝ := fun q ↦ decoupledDist1D lam M d q * (f (q.1 + 1) - f q.1)
  have hg_summ : Summable g := (hf1.sub hf0).congr fun q ↦ by dsimp [g]; ring
  have hshift := hasSum_bPred_ite hg_summ.hasSum
  have hterm : ∀ q, decoupledDist1D lam M d q * decoupledIntGen lam M d f q.1 =
      g q - (if -(d : ℤ) < q.1 then g (bMaxPred q) else 0) := fun q ↦ by
    rw [decoupledIntGen_def, ProbabilityTheory.intBirthDeathGen_apply,
      decoupledBirthRate_of_ge q.2, decoupledDeathRate_def]; by_cases hq : -(d : ℤ) < q.1
    · have hstep := hdb (bMaxPred q)
      rw [show (⟨(bMaxPred q).1 + 1, _⟩ : BufferState d) = bSucc (bMaxPred q) from rfl,
        bSucc_bMaxPred_of_gt hq,
        show (bMaxPred q).1 + 1 = q.1 by dsimp [bMaxPred]; omega] at hstep
      simp only [hq, ↓reduceIte]; dsimp only [g]
      rw [hstep, show (bMaxPred q).1 = q.1 - 1 by dsimp [bMaxPred]; omega, sub_add_cancel]; ring
    · simp only [hq, ↓reduceIte, zero_mul, add_zero, sub_zero]; dsimp only [g]; ring
  simp_rw [hterm]; rw [hg_summ.tsum_sub hshift.summable, hshift.tsum_eq, sub_self]

/-- On `BufferState d` with reflecting lower boundary `-d`, any solution of 1D global balance
`IsGlobalBalance1D` satisfies 1D detailed balance `IsDetailedBalance1D`. -/
theorem isDetailedBalance1D_of_isGlobalBalance1D {lam : ℕ → ℝ} {M : WithTop ℕ} {d : ℕ}
    {ν : BufferState d → ℝ} (hbal : IsGlobalBalance1D lam M d ν) :
    IsDetailedBalance1D lam M d ν := by
  rw [isGlobalBalance1D_iff] at hbal; rw [isDetailedBalance1D_iff]
  have hind : ∀ k, ν (bufferNatEquiv d k) = ν (bSucc (bufferNatEquiv d k)) *
      lam (disclosureSignal M (bSucc (bufferNatEquiv d k)).1) := fun k ↦ by
    induction k with
    | zero =>
      have hq := (hbal (bufferNatEquiv d 0)).unique (hasSum_decoupledOffDiagRate lam M d ν _)
      rw [decoupledOutgoingRate_def, decoupledDeathRate_of_le (by simp), add_zero, mul_one,
        ite_eq_right_iff.mpr (by simp), zero_add] at hq; exact hq
    | succ k ih =>
      have hq := (hbal (bufferNatEquiv d (k + 1))).unique
        (hasSum_decoupledOffDiagRate lam M d ν _)
      have hgt : -(d : ℤ) < (bufferNatEquiv d (k + 1)).1 := by simp
      rw [bSucc_bufferNatEquiv] at ih
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim), ← bSucc_bufferNatEquiv, bMaxPred_bSucc,
        bSucc_bufferNatEquiv, decoupledOutgoingRate_def, decoupledDeathRate_of_gt hgt, ih] at hq
      linarith
  intro q; simpa only [Equiv.apply_symm_apply, bSucc] using hind ((bufferNatEquiv d).symm q)

/-- Uniqueness of the normalized solution to 1D detailed balance `IsDetailedBalance1D`. -/
theorem eq_decoupledDist1D_of_isDetailedBalance1D {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (htail : Summable (stationaryTailTerm lam))
    (M : WithTop ℕ) (d : ℕ) {ν : BufferState d → ℝ}
    (hsum : HasSum ν 1) (hdb : IsDetailedBalance1D lam M d ν) : ν = decoupledDist1D lam M d := by
  have hdb_val := isDetailedBalance1D_iff.mp hdb
  have hlam_pos : ∀ q : ℤ, 0 < lam (disclosureSignal M q) := fun q ↦ by
    cases disclosureSignal M q with
    | zero => exact zero_lt_one.trans hlam0 | succ n => exact hlam (n + 1) (Nat.succ_pos n)
  let c : ℝ := ν (bZero d) / decoupledDist1D lam M d (bZero d); have hc_scale : ∀ k,
      ν (bufferNatEquiv d k) = c * decoupledDist1D lam M d (bufferNatEquiv d k) := fun k ↦ by
    induction k with
    | zero =>
      rw [show bufferNatEquiv d 0 = bZero d from Subtype.ext (by simp)]
      exact (div_mul_cancel₀ _ (decoupledDist1D_pos hlam0 hlam M d (bZero d)).ne').symm
    | succ k ih =>
      have hk := hdb_val (bufferNatEquiv d k); have hdk := (isDetailedBalance1D_iff.mp
        (decoupledDist1D_detailed_balance hlam0 hlam M d)) (bufferNatEquiv d k)
      rw [show (⟨(bufferNatEquiv d k).1 + 1, _⟩ : BufferState d) = bSucc (bufferNatEquiv d k)
          from rfl, bSucc_bufferNatEquiv,
        show (bufferNatEquiv d k).1 + 1 = (bufferNatEquiv d (k + 1)).1 by simp; omega] at hk hdk
      exact (mul_right_cancel₀ (hlam_pos _).ne' (by rw [ih, hdk] at hk; linarith)).symm
  have hscale : ∀ q, ν q = c * decoupledDist1D lam M d q := fun q ↦ by
    simpa only [Equiv.apply_symm_apply] using hc_scale ((bufferNatEquiv d).symm q)
  have hc1 : c = 1 := by linarith [(((hasSum_decoupledDist1D hlam0 hlam htail M d).mul_left
    c).congr_fun fun q ↦ hscale q).unique hsum]
  ext q; rw [hscale q, hc1, one_mul]

/-- Uniqueness of the normalized stationary distribution of the decoupled 1D Markov chain `Q*`. -/
theorem eq_decoupledDist1D_of_isGlobalBalance1D {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (htail : Summable (stationaryTailTerm lam))
    (M : WithTop ℕ) (d : ℕ) {ν : BufferState d → ℝ}
    (hsum : HasSum ν 1) (hbal : IsGlobalBalance1D lam M d ν) : ν = decoupledDist1D lam M d :=
  eq_decoupledDist1D_of_isDetailedBalance1D hlam0 hlam htail M d hsum
    (isDetailedBalance1D_of_isGlobalBalance1D hbal)
private def predLeft {d : ℕ} (Q : DispatchState d) : DispatchState d := (Q.1 - 1, Q.2)
private def predUpLeft {d : ℕ} (Q : DispatchState d) : DispatchState d := (Q.1 + 1, bMaxPred Q.2)
private def predDown {d : ℕ} (Q : DispatchState d) : DispatchState d := (Q.1, bSucc Q.2)
private def succRight {d : ℕ} (P : DispatchState d) : DispatchState d := (P.1 + 1, P.2)
private def succDownLeft {d : ℕ} (P : DispatchState d) : DispatchState d := (P.1 - 1, bSucc P.2)
private def succUp {d : ℕ} (P : DispatchState d) : DispatchState d := (P.1, bMaxPred P.2)
private lemma prod_fst_ne {α β : Type*} {a b : α × β} (h : a.1 ≠ b.1) : a ≠ b :=
  fun e ↦ h (congrArg Prod.fst e)
private lemma state_snd_ne {d : ℕ} {a b : DispatchState d} (h : a.2.1 ≠ b.2.1) : a ≠ b :=
  fun e ↦ h (congrArg (fun x ↦ x.2.1) e)
private lemma sum_triple {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (f : α → ℝ) : ∑ x ∈ ({a, b, c} : Finset α), f x = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (Finset.notMem_singleton.mpr hbc),
    Finset.sum_singleton, add_assoc]
private lemma hasSum_offDiag_pred (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (π : DispatchState d → ℝ) (Q : DispatchState d) :
    HasSum (fun P : DispatchState d ↦ π P * dispatchOffDiagRate μ lam M d P Q)
      ((if 0 < Q.1 then π (predLeft Q) else 0) +
        (if -(d : ℤ) < Q.2.1 then π (predUpLeft Q) * μ else 0) +
        π (predDown Q) * lam (disclosureSignal M (Q.2.1 + 1))) := by
  have hq := Q.2.2
  convert (hasSum_sum_of_ne_finset_zero (s := ({predLeft Q, predUpLeft Q, predDown Q} :
      Finset (DispatchState d))) fun P hP ↦ ?_ : HasSum _ _) using 1
  · rw [sum_triple _ _ _ (prod_fst_ne (by dsimp [predLeft, predUpLeft]; omega))
      (state_snd_ne (by dsimp [predLeft, predDown, bSucc]; omega))
      (state_snd_ne (by dsimp [predUpLeft, predDown, bMaxPred, bSucc]; omega))]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · by_cases hq0 : 0 < Q.1
      · rw [dispatchOffDiagRate_def]; simp [predLeft, hq0, show Q.1 - 1 + 1 = Q.1 by omega]
      · rw [show predLeft Q = Q from Prod.ext (by dsimp [predLeft]; omega) rfl,
          dispatchOffDiagRate_self, mul_zero]; simp [hq0]
    · rw [dispatchOffDiagRate_def]; by_cases hqd : -(d : ℤ) < Q.2.1
      · simp [predUpLeft, bMaxPred, hqd, show Q.1 ≠ Q.1 + 1 + 1 by omega]
      · simp [predUpLeft, bMaxPred, show Q.1 ≠ Q.1 + 1 + 1 by omega,
          show Q.2.1 = -(d : ℤ) by omega]
    · rw [dispatchOffDiagRate_def]
      simp [predDown, bSucc, show Q.2.1 ≠ Q.2.1 + 1 by omega, show -(d : ℤ) < Q.2.1 + 1 by omega]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hP
    have hp := P.2.2; rw [dispatchOffDiagRate_def]; split_ifs with h1 h2 h3
    · exact (hP.1 (Prod.ext (by dsimp [predLeft]; omega) (Subtype.ext h1.2.symm))).elim
    · exact (hP.2.1 (Prod.ext (by dsimp [predUpLeft]; omega)
        (Subtype.ext (by dsimp [predUpLeft, bMaxPred]; omega)))).elim
    · exact (hP.2.2 (Prod.ext h3.2.1.symm (Subtype.ext h3.2.2))).elim
    · simp

/-- The explicit product-form distribution `stationaryDist2D` satisfies the 2D global balance
equations `IsGlobalBalance2D`. -/
theorem isGlobalBalance2D_stationaryDist2D {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ) :
    IsGlobalBalance2D μ lam M d (stationaryDist2D μ lam M d) := by
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, _, hlam0, hlam, _⟩
  have hμ_ne : μ ≠ 0 := (zero_lt_one.trans hμ).ne'; rw [isGlobalBalance2D_iff]; intro Q
  convert hasSum_offDiag_pred μ lam M d (stationaryDist2D μ lam M d) Q using 1
  have hleft : (if 0 < Q.1 then stationaryDist2D μ lam M d (predLeft Q) else 0) =
      stationaryDist2D μ lam M d Q * (if 0 < Q.1 then μ else 0) := by
    by_cases hq : 0 < Q.1
    · have hpow : (1 / μ) ^ (predLeft Q).1 = (1 / μ) ^ Q.1 * μ := by
        dsimp [predLeft]; conv_rhs => rw [show Q.1 = Q.1 - 1 + 1 by omega, pow_succ]
        field_simp [hμ_ne]
      simp only [hq, ↓reduceIte, stationaryDist2D_apply, show (predLeft Q).2 = Q.2 from rfl, hpow]
      ring
    · simp [hq]
  have hupleft : (if -(d : ℤ) < Q.2.1 then stationaryDist2D μ lam M d (predUpLeft Q) * μ else 0) =
      stationaryDist2D μ lam M d Q *
        (if -(d : ℤ) < Q.2.1 then lam (disclosureSignal M Q.2.1) else 0) := by
    by_cases hq : -(d : ℤ) < Q.2.1
    · simp only [hq, ↓reduceIte, stationaryDist2D_apply, show (predUpLeft Q).1 = Q.1 + 1 from rfl,
        show (predUpLeft Q).2.1 = Q.2.1 - 1 by dsimp [predUpLeft, bMaxPred]; omega,
        dw1_db_pred hlam0 hlam M Q.2.1, pow_succ]; field_simp [hμ_ne]
    · simp [hq]
  have hdown : stationaryDist2D μ lam M d (predDown Q) * lam (disclosureSignal M (Q.2.1 + 1)) =
      stationaryDist2D μ lam M d Q := by
    rw [stationaryDist2D_apply, stationaryDist2D_apply, show (predDown Q).1 = Q.1 from rfl,
      show (predDown Q).2.1 = Q.2.1 + 1 from rfl, mul_assoc,
      ← decoupledWeight1D_detailed_balance hlam0 hlam M Q.2.1]
  rw [hleft, hupleft, hdown, dispatchOutgoingRate_apply]; ring
private lemma hasSum_offDiag_succ (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (v : DispatchState d → ℝ) (P : DispatchState d) :
    HasSum (fun Q : DispatchState d ↦ v P * dispatchOffDiagRate μ lam M d P Q)
      (v P * dispatchOutgoingRate μ lam M d P) := by
  have hp := P.2.2
  convert (hasSum_sum_of_ne_finset_zero (s := ({succRight P, succDownLeft P, succUp P} :
      Finset (DispatchState d))) fun Q hQ ↦ ?_ : HasSum _ _) using 1
  · rw [sum_triple _ _ _ (state_snd_ne (by dsimp [succRight, succDownLeft, bSucc]; omega))
      (prod_fst_ne (by dsimp [succRight, succUp]; omega))
      (state_snd_ne (by dsimp [succDownLeft, succUp, bSucc, bMaxPred]; omega)),
      dispatchOutgoingRate_apply]
    have h1 : dispatchOffDiagRate μ lam M d P (succRight P) = 1 := by
      rw [dispatchOffDiagRate_def]; simp [succRight]
    have h2 : dispatchOffDiagRate μ lam M d P (succDownLeft P) = if 0 < P.1 then μ else 0 := by
      rw [dispatchOffDiagRate_def]; by_cases hp0 : 0 < P.1
      · simp [succDownLeft, bSucc, hp0, Nat.sub_add_cancel hp0]
      · simp [succDownLeft, bSucc, Nat.eq_zero_of_not_pos hp0,
          show P.2.1 ≠ P.2.1 + 1 + 1 by omega]
    have h3 : dispatchOffDiagRate μ lam M d P (succUp P) =
        if -(d : ℤ) < P.2.1 then lam (disclosureSignal M P.2.1) else 0 := by
      by_cases hpd : -(d : ℤ) < P.2.1
      · rw [dispatchOffDiagRate_def]
        simp [succUp, bMaxPred, hpd, show P.2.1 - 1 ≠ P.2.1 by omega]
      · rw [show succUp P = P from
            Prod.ext rfl (Subtype.ext (by dsimp [succUp, bMaxPred]; omega)),
          dispatchOffDiagRate_self]; simp [hpd]
    rw [h1, h2, h3]; ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
    have hq := Q.2.2; rw [dispatchOffDiagRate_def]; split_ifs with h1 h2 h3
    · exact (hQ.1 (Prod.ext h1.1 (Subtype.ext h1.2))).elim
    · exact (hQ.2.1 (Prod.ext (by dsimp [succDownLeft]; omega)
        (Subtype.ext (by dsimp [succDownLeft, bSucc]; omega)))).elim
    · exact (hQ.2.2 (Prod.ext h3.2.1 (Subtype.ext (by dsimp [succUp, bMaxPred]; omega)))).elim
    · simp
private lemma summable_pi_out {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ) :
    Summable (fun P : DispatchState d ↦
      stationaryDist2D μ lam M d P * dispatchOutgoingRate μ lam M d P) := by
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, _, hlam0, hlam, _⟩
  have h1 : Summable (fun P : DispatchState d ↦
      stationaryDist2D μ lam M d P * (1 + if 0 < P.1 then μ else 0)) :=
    Summable.of_nonneg_of_le (fun P ↦ mul_nonneg (stationaryDist2D_nonneg hμ hlam0 hlam M d P)
      (by split_ifs <;> linarith))
      (fun P ↦ mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
        (stationaryDist2D_nonneg hμ hlam0 hlam M d P))
      ((summable_stationaryDist2D hstab M d).mul_right (1 + μ))
  refine (h1.add (hasSum_dPred_ite (hasSum_stationaryDist2D hstab M d)).summable).congr fun P ↦ ?_
  rw [dispatchOutgoingRate_apply]; by_cases hq : -(d : ℤ) < P.2.1
  · have hpi : stationaryDist2D μ lam M d P * lam (disclosureSignal M P.2.1) =
        stationaryDist2D μ lam M d (P.1, bMaxPred P.2) := by
      rw [stationaryDist2D_apply, stationaryDist2D_apply, mul_assoc,
        ← dw1_db_pred hlam0 hlam M P.2.1]; congr 2; dsimp [bMaxPred]; omega
    simp only [hq, ↓reduceIte]; linarith
  · simp only [hq, ↓reduceIte]; ring
private inductive CanReach2D {d : ℕ} (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) :
    DispatchState d → DispatchState d → Prop
  | refl (P : DispatchState d) : CanReach2D μ lam M P P
  | step {P Q R : DispatchState d} :
      0 < dispatchOffDiagRate μ lam M d P Q → CanReach2D μ lam M Q R → CanReach2D μ lam M P R
private lemma canReach2D_trans {d : ℕ} {μ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ}
    {P Q R : DispatchState d} (h1 : CanReach2D μ lam M P Q) (h2 : CanReach2D μ lam M Q R) :
    CanReach2D μ lam M P R := by
  induction h1 with | refl _ => exact h2 | step hr _ ih => exact CanReach2D.step hr (ih h2)
private lemma canReach2D_add_left {μ : ℝ} (hμ : 0 < μ) (lam : ℕ → ℝ) (M : WithTop ℕ)
    (d k a : ℕ) (q : BufferState d) :
    CanReach2D μ lam M (a + k, q) (a, ⟨q.1 + k, by have := q.2; omega⟩) := by
  induction k generalizing q with
  | zero => simpa [show (⟨q.1 + ((0 : ℕ) : ℤ), by have := q.2; omega⟩ : BufferState d) = q from
      Subtype.ext (by simp)] using CanReach2D.refl (a, q)
  | succ k ih =>
    have hr : 0 < dispatchOffDiagRate μ lam M d (a + (k + 1), q) (a + k, bSucc q) := by
      rw [dispatchOffDiagRate_def]; simp [bSucc, show a + (k + 1) = a + k + 1 by omega, hμ]
    have hnext := ih (bSucc q)
    rw [show (⟨(bSucc q).1 + (k : ℤ), by have := q.2; dsimp [bSucc]; omega⟩ : BufferState d) =
        ⟨q.1 + ((k + 1 : ℕ) : ℤ), by have := q.2; omega⟩ from
      Subtype.ext (by dsimp [bSucc]; omega)] at hnext; exact CanReach2D.step hr hnext
private lemma canReach2D_all {μ : ℝ} (hμ : 0 < μ) {lam : ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i) (M : WithTop ℕ) (d : ℕ) (P Q : DispatchState d) :
    CanReach2D μ lam M P Q := by
  have h1 := canReach2D_add_left hμ lam M d P.1 0 P.2; rw [zero_add] at h1
  have h2 : ∀ n : ℕ, ∀ p₂ : BufferState d, (p₂.1 + (d : ℤ)).toNat = n →
      CanReach2D μ lam M (0, p₂) (0, bZero d) := fun n ↦ by
    induction n with
    | zero => intro p₂ _; rw [show p₂ = bZero d from Subtype.ext (by have := p₂.2; dsimp; omega)]
              exact CanReach2D.refl _
    | succ k ih =>
      intro p₂ _; have hp : -(d : ℤ) < p₂.1 := by have := p₂.2; omega
      exact CanReach2D.step (by rw [dispatchOffDiagRate_def]; simp [bMaxPred, hp, hlam _])
        (ih (bMaxPred p₂) (by dsimp [bMaxPred]; omega))
  have h3 : ∀ n : ℕ, CanReach2D μ lam M (0, bZero d) (n, bZero d) := fun n ↦ by
    induction n with | zero => exact CanReach2D.refl _ | succ _ ih =>
      exact canReach2D_trans ih
        (CanReach2D.step (by rw [dispatchOffDiagRate_def]; simp) (.refl _))
  have h4 := canReach2D_add_left hμ lam M d (Q.2.1 + (d : ℤ)).toNat Q.1 (bZero d)
  have hq2 := Q.2.2; rw [show (Q.1, (⟨(bZero d).1 + ((Q.2.1 + (d : ℤ)).toNat : ℤ), by
      dsimp [bZero]; omega⟩ : BufferState d)) = Q from
    Prod.ext rfl (Subtype.ext (by dsimp; omega))] at h4
  exact canReach2D_trans (canReach2D_trans h1 (h2 _ _ rfl)) (canReach2D_trans (h3 _) h4)
/-- Uniqueness of the 2D stationary distribution: `stationaryDist2D` is the unique nonnegative
normalized solution of `IsGlobalBalance2D`. -/
theorem eq_stationaryDist2D_of_isGlobalBalance2D {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ)
    {π' : DispatchState d → ℝ} (hnn : ∀ P : DispatchState d, 0 ≤ π' P)
    (hsum' : HasSum π' 1) (hbal' : IsGlobalBalance2D μ lam M d π') :
    π' = stationaryDist2D μ lam M d := by
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, _, hlam0, hlam, _⟩
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ; have hlam_all : ∀ i, 0 < lam i := fun i ↦ by
    cases i with | zero => exact zero_lt_one.trans hlam0 | succ k => exact hlam (k + 1) (by omega)
  let π := stationaryDist2D μ lam M d; let v : DispatchState d → ℝ := fun P ↦ max (π P - π' P) 0
  have hv_nn : ∀ P, 0 ≤ v P := fun _ ↦ le_max_right _ _
  have hrate_nn : ∀ P Q, 0 ≤ dispatchOffDiagRate μ lam M d P Q := fun P Q ↦ by
    rw [dispatchOffDiagRate_def]
    split_ifs <;> [exact zero_le_one; exact hμ_pos.le; exact (hlam_all _).le; exact le_rfl]
  have hout_nn : ∀ P, 0 ≤ dispatchOutgoingRate μ lam M d P := fun P ↦ by
    rw [dispatchOutgoingRate_apply]
    split_ifs <;> linarith [(hlam_all (disclosureSignal M P.2.1)).le]
  have hv_out_summ : Summable (fun P ↦ v P * dispatchOutgoingRate μ lam M d P) :=
    Summable.of_nonneg_of_le (fun P ↦ mul_nonneg (hv_nn P) (hout_nn P))
      (fun P ↦ mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (hnn P))
        (stationaryDist2D_nonneg hμ hlam0 hlam M d P)) (hout_nn P)) (summable_pi_out hstab M d)
  have hprod_summ : Summable (fun x : DispatchState d × DispatchState d ↦
      v x.1 * dispatchOffDiagRate μ lam M d x.1 x.2) :=
    (summable_prod_of_nonneg fun x ↦ mul_nonneg (hv_nn x.1) (hrate_nn x.1 x.2)).mpr
      ⟨fun P ↦ (hasSum_offDiag_succ μ lam M d v P).summable,
       by simpa only [(hasSum_offDiag_succ μ lam M d v _).tsum_eq] using hv_out_summ⟩
  have hin_factor : ∀ Q, Summable (fun P ↦ v P * dispatchOffDiagRate μ lam M d P Q) :=
    fun Q ↦ (hprod_summ.prod_symm.prod_factor Q).congr fun _ ↦ rfl
  have htsum_eq : (∑' Q, ∑' P, v P * dispatchOffDiagRate μ lam M d P Q) =
      ∑' P, v P * dispatchOutgoingRate μ lam M d P := by
    rw [hprod_summ.tsum_comm' (fun P ↦ hprod_summ.prod_factor P) hin_factor]
    exact tsum_congr fun P ↦ (hasSum_offDiag_succ μ lam M d v P).tsum_eq
  have hin_ge : ∀ Q, v Q * dispatchOutgoingRate μ lam M d Q ≤
      ∑' P, v P * dispatchOffDiagRate μ lam M d P Q := fun Q ↦ by
    have hbal_diff : HasSum (fun P ↦ (π P - π' P) * dispatchOffDiagRate μ lam M d P Q)
        ((π Q - π' Q) * dispatchOutgoingRate μ lam M d Q) := by
      simpa only [sub_mul] using (isGlobalBalance2D_iff.mp
        (isGlobalBalance2D_stationaryDist2D hstab M d) Q).sub (isGlobalBalance2D_iff.mp hbal' Q)
    have hle := hasSum_le (fun P ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hrate_nn P Q))
      hbal_diff (hin_factor Q).hasSum
    have hmax : max ((π Q - π' Q) * dispatchOutgoingRate μ lam M d Q) 0 =
        v Q * dispatchOutgoingRate μ lam M d Q := by
      simpa only [zero_mul] using (max_mul_of_nonneg (π Q - π' Q) 0 (hout_nn Q)).symm
    exact hmax ▸ max_le hle (tsum_nonneg fun P ↦ mul_nonneg (hv_nn P) (hrate_nn P Q))
  have hin_eq : ∀ Q, v Q * dispatchOutgoingRate μ lam M d Q =
      ∑' P, v P * dispatchOffDiagRate μ lam M d P Q := fun Q ↦ by
    by_contra hne; linarith [hv_out_summ.tsum_lt_tsum hin_ge
      (lt_of_le_of_ne (hin_ge Q) hne) hprod_summ.prod_symm.prod, htsum_eq]
  have hprop : ∀ P Q, v Q = 0 → 0 < dispatchOffDiagRate μ lam M d P Q → v P = 0 :=
    fun P Q hQ hr ↦ by
      have hsum0 : ∑' R, v R * dispatchOffDiagRate μ lam M d R Q = 0 := by
        rw [← hin_eq Q, hQ, zero_mul]
      have hterm0 : v P * dispatchOffDiagRate μ lam M d P Q = 0 := by
        by_contra hne; linarith [(hin_factor Q).tsum_pos (fun R ↦ mul_nonneg (hv_nn R)
          (hrate_nn R Q)) P (lt_of_le_of_ne (mul_nonneg (hv_nn P) (hrate_nn P Q)) (Ne.symm hne))]
      exact (mul_eq_zero.mp hterm0).resolve_right hr.ne'
  have hsum := hasSum_stationaryDist2D hstab M d; obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, v Q₀ = 0 := by
    by_contra hall; push Not at hall; have hlt : ∀ Q, π' Q < π Q := fun Q ↦ by
      have hv_pos := lt_of_le_of_ne (hv_nn Q) (Ne.symm (hall Q))
      linarith [(lt_max_iff.mp hv_pos).resolve_right (lt_irrefl 0)]
    linarith [hsum'.summable.tsum_lt_tsum (fun Q ↦ (hlt Q).le) (hlt (0, bZero d)) hsum.summable,
      hsum.tsum_eq, hsum'.tsum_eq]
  have hreach_imp : ∀ {P Q}, CanReach2D μ lam M P Q → v Q = 0 → v P = 0 := fun hr ↦ by
    induction hr with | refl _ => exact id | step h _ ih => exact fun hq ↦ hprop _ _ (ih hq) h
  ext P; by_contra hne; have hle_all : ∀ R, π R ≤ π' R := fun R ↦ by
    linarith [hreach_imp (canReach2D_all hμ_pos hlam_all M d R Q₀) hQ₀,
      show π R - π' R ≤ v R from le_max_left _ _]
  linarith [hsum.summable.tsum_lt_tsum hle_all (lt_of_le_of_ne (hle_all P) (Ne.symm hne))
    hsum'.summable, hsum.tsum_eq, hsum'.tsum_eq]
/-! ### 3. Effective Arrival Rates, Lower Bound, and Queue Decoupling -/

/-- Under `IsStableDispatch`, the effective arrival rate of orders joining the restaurant equals
`1` in `ℝ≥0∞`. -/
theorem effectiveOrderArrivalRate_eq_one {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ) :
    effectiveOrderArrivalRate μ lam M d = 1 := by
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, _, hlam0, hlam, _⟩
  rw [effectiveOrderArrivalRate_def]; simp_rw [mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (stationaryDist2D_nonneg hμ hlam0 hlam M d)
    (summable_stationaryDist2D hstab M d), tsum_stationaryDist2D hstab M d, ENNReal.ofReal_one]

/-- Under `IsStableDispatch`, the effective arrival rate of dispatched riders entering the
restaurant equals `1`. -/
theorem effectiveRiderArrivalRate_eq_one {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ) :
    effectiveRiderArrivalRate μ lam M d = 1 := by
  rcases isStableDispatch_iff.mp hstab with ⟨_, _, hlam0, hlam, _⟩
  rw [effectiveRiderArrivalRate_def]
  refine ((hasSum_dPred_ite (hasSum_stationaryDist2D hstab M d)).congr_fun fun P ↦ ?_).tsum_eq
  by_cases hp : -(d : ℤ) < P.2.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hp).elim), decoupledDeathRate_of_gt hp,
      stationaryDist2D_apply, stationaryDist2D_apply, mul_assoc,
      ← dw1_db_pred hlam0 hlam M P.2.1]; congr 2; dsimp [bMaxPred]; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hp h).elim),
      decoupledDeathRate_of_le (not_lt.mp hp), mul_zero]

lemma hasSum_q1_mul_stationaryDist2D {μ Λ : ℝ} {lam : ℕ → ℝ} (hstab : IsStableDispatch μ Λ lam)
    (M : WithTop ℕ) (d : ℕ) : HasSum (fun P : DispatchState d ↦
      (P.1 : ℝ) * stationaryDist2D μ lam M d P) (1 / (μ - 1)) := by
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, _, hlam0, hlam, htail⟩
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ; have hr_pos : 0 < 1 / μ := one_div_pos.mpr hμ_pos
  have hr_lt : 1 / μ < 1 := (div_lt_one hμ_pos).mpr hμ
  have hq1 : HasSum (fun q₁ : ℕ ↦ (q₁ : ℝ) * (1 - 1 / μ) * (1 / μ) ^ q₁) (1 / (μ - 1)) := by
    have hmul := (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rwa [Real.norm_of_nonneg hr_pos.le])).mul_left (1 - 1 / μ)
    rw [show (1 - 1 / μ) * ((1 / μ) / (1 - 1 / μ) ^ 2) = 1 / (μ - 1) by
      field_simp [hμ_pos.ne', (sub_pos.mpr hμ).ne', (sub_pos.mpr hr_lt).ne']] at hmul
    exact hmul.congr_fun fun q₁ ↦ by ring
  have hq2 := hasSum_decoupledDist1D hlam0 hlam htail M d
  have hprod := hq1.mul hq2 (hq1.summable.mul_of_nonneg hq2.summable
    (fun q₁ ↦ by positivity) (decoupledDist1D_nonneg hlam0 hlam M d)); rw [mul_one] at hprod
  refine hprod.congr_fun fun P ↦ by rw [stationaryDist2D_apply, decoupledDist1D_apply]; ring

private lemma hasSum_posMean_top {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (d : ℕ) :
    HasSum (fun q : BufferState d ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam ⊤ d q)
      ((1 / lam 0) ^ (d + 1) / (1 - 1 / lam 0)) := by
  have hlam0_pos : 0 < lam 0 := zero_lt_one.trans hlam0; set ρ : ℝ := 1 / lam 0
  have hρ_pos : 0 < ρ := one_div_pos.mpr hlam0_pos
  have h1ρ_ne : 1 - ρ ≠ 0 := (sub_pos.mpr ((div_lt_one hlam0_pos).mpr hlam0)).ne'
  let ι : ℕ → BufferState d := fun k ↦ ⟨(k : ℤ), by omega⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Nat.cast_inj.mp (congrArg Subtype.val h)
  have hvanish : ∀ q : BufferState d, q ∉ Set.range ι →
      max (q.1 : ℝ) 0 * decoupledDist1D lam ⊤ d q = 0 := fun q hq ↦ by
    have hneg : q.1 < 0 := by
      by_contra hge; exact hq ⟨q.1.toNat, Subtype.ext (by dsimp [ι]; omega)⟩
    rw [max_eq_right (by exact_mod_cast hneg.le : (q.1 : ℝ) ≤ 0), zero_mul]
  have hbase : HasSum (fun k : ℕ ↦ (k : ℝ) * ρ ^ k) (ρ / (1 - ρ) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one
      (by have h : ρ < 1 := (div_lt_one hlam0_pos).mpr hlam0; rwa [Real.norm_of_nonneg hρ_pos.le])
  have hscaled := hbase.mul_left ((1 - ρ) * ρ ^ d)
  rw [show (1 - ρ) * ρ ^ d * (ρ / (1 - ρ) ^ 2) = ρ ^ (d + 1) / (1 - ρ) by
    rw [pow_succ]; field_simp [h1ρ_ne]; ring] at hscaled
  refine (hι_inj.hasSum_iff hvanish).mp (hscaled.congr_fun fun k ↦ ?_)
  simp only [Function.comp_apply, decoupledDist1D_apply, stationaryNormConst_top,
    decoupledWeight1D_top, zpow_natCast, ι]; push_cast; rw [max_eq_left (Nat.cast_nonneg k)]; ring

lemma summable_decoupledPosMean_top {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (d : ℕ) :
    Summable (fun q : BufferState d ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam ⊤ d q) :=
  (hasSum_posMean_top hlam0 d).summable

lemma decoupledPosMean_eq_ofReal_tsum {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (d : ℕ)
    (hsumm : Summable (fun q : BufferState d ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam M d q)) :
    decoupledPosMean lam M d =
      ENNReal.ofReal (∑' q : BufferState d, max (q.1 : ℝ) 0 * decoupledDist1D lam M d q) := by
  rw [decoupledPosMean_def, ENNReal.ofReal_tsum_of_nonneg
    (fun q ↦ mul_nonneg (le_max_right _ _) (decoupledDist1D_nonneg hlam0 hlam M d q)) hsumm]

lemma decoupledPosMean_ne_top_iff {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (hlam : ∀ i, 0 < i → 0 < lam i) (M : WithTop ℕ) (d : ℕ) :
    decoupledPosMean lam M d ≠ ⊤ ↔
      Summable (fun q : BufferState d ↦ max (q.1 : ℝ) 0 * decoupledDist1D lam M d q) := by
  rw [decoupledPosMean_def]
  constructor
  · intro hne
    have hnn : Summable (fun q : BufferState d ↦
        (max (q.1 : ℝ) 0 * decoupledDist1D lam M d q).toNNReal) := by
      unfold ENNReal.ofReal at hne
      rwa [ENNReal.tsum_coe_ne_top_iff_summable] at hne
    refine (NNReal.summable_coe.mpr hnn).congr fun q ↦ ?_
    exact Real.coe_toNNReal _
      (mul_nonneg (le_max_right _ _) (decoupledDist1D_nonneg hlam0 hlam M d q))
  · exact fun hs ↦ hs.tsum_ofReal_ne_top

/-- Under `IsStableDispatch`, the mean order waiting time decomposes unconditionally in `[0, ∞]`
as `ENNReal.ofReal (1 / (μ - 1)) + decoupledPosMean lam M d`. -/
theorem expectedOrderWait_eq_one_div_add_decoupledPosMean {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ) :
    expectedOrderWait μ lam M d =
      ENNReal.ofReal (1 / (μ - 1)) + decoupledPosMean lam M d := by
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, _, hlam0, hlam, _⟩
  have hdist_nn := stationaryDist2D_nonneg hμ hlam0 hlam M d
  have hq1_sum := hasSum_q1_mul_stationaryDist2D hstab M d
  have hq1_en : (∑' P : DispatchState d,
      ENNReal.ofReal ((P.1 : ℝ) * stationaryDist2D μ lam M d P)) =
      ENNReal.ofReal (1 / (μ - 1)) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun P : DispatchState d ↦
      mul_nonneg (Nat.cast_nonneg P.1) (hdist_nn P)) hq1_sum.summable).symm.trans
      (congrArg ENNReal.ofReal hq1_sum.tsum_eq)
  have hq1_geom := hasSum_geometric_q1 hμ
  have hq1_geom_en : (∑' q₁ : ℕ, ENNReal.ofReal ((1 - 1 / μ) * (1 / μ) ^ q₁)) = 1 :=
    (ENNReal.ofReal_tsum_of_nonneg (q1_nonneg hμ) hq1_geom.summable).symm.trans
      ((congrArg ENNReal.ofReal hq1_geom.tsum_eq).trans ENNReal.ofReal_one)
  have hq2_en : (∑' P : DispatchState d,
      ENNReal.ofReal (max (P.2.1 : ℝ) 0 * stationaryDist2D μ lam M d P)) =
      decoupledPosMean lam M d := by
    have hprod_step : (∑' P : DispatchState d,
        ENNReal.ofReal (max (P.2.1 : ℝ) 0 * stationaryDist2D μ lam M d P)) =
        ∑' (q₁ : ℕ) (q₂ : BufferState d),
          ENNReal.ofReal (max (q₂.1 : ℝ) 0 * stationaryDist2D μ lam M d (q₁, q₂)) :=
      CompleteLattice.summable.tsum_prod' fun _ ↦ CompleteLattice.summable
    have hinner : ∀ q₁ : ℕ, (∑' q₂ : BufferState d,
        ENNReal.ofReal (max (q₂.1 : ℝ) 0 * stationaryDist2D μ lam M d (q₁, q₂))) =
        ENNReal.ofReal ((1 - 1 / μ) * (1 / μ) ^ q₁) * decoupledPosMean lam M d := fun q₁ ↦ by
      have hcongr : (∑' q₂ : BufferState d,
          ENNReal.ofReal (max (q₂.1 : ℝ) 0 * stationaryDist2D μ lam M d (q₁, q₂))) =
          ∑' q₂ : BufferState d,
            ENNReal.ofReal ((1 - 1 / μ) * (1 / μ) ^ q₁) *
              ENNReal.ofReal (max (q₂.1 : ℝ) 0 * decoupledDist1D lam M d q₂) :=
        tsum_congr fun q₂ ↦ by
          rw [← ENNReal.ofReal_mul (q1_nonneg hμ q₁), stationaryDist2D_apply, decoupledDist1D_apply]
          congr 1; ring
      exact hcongr.trans (ENNReal.tsum_mul_left.trans
        (congrArg (ENNReal.ofReal ((1 - 1 / μ) * (1 / μ) ^ q₁) * ·)
          (decoupledPosMean_def lam M d).symm))
    exact hprod_step.trans ((tsum_congr hinner).trans
      (ENNReal.tsum_mul_right.trans (by rw [hq1_geom_en, one_mul])))
  have horders : expectedOrdersInSystem μ lam M d =
      ENNReal.ofReal (1 / (μ - 1)) + decoupledPosMean lam M d := by
    let f1 : DispatchState d → ℝ≥0∞ :=
      fun P ↦ ENNReal.ofReal ((P.1 : ℝ) * stationaryDist2D μ lam M d P)
    let f2 : DispatchState d → ℝ≥0∞ :=
      fun P ↦ ENNReal.ofReal (max (P.2.1 : ℝ) 0 * stationaryDist2D μ lam M d P)
    have hsplit : (∑' P : DispatchState d,
        ENNReal.ofReal (((P.1 : ℝ) + max (P.2.1 : ℝ) 0) * stationaryDist2D μ lam M d P)) =
        ∑' P : DispatchState d, (f1 P + f2 P) :=
      tsum_congr fun P ↦ by
        dsimp only [f1, f2]
        rw [add_mul, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg P.1) (hdist_nn P))
          (mul_nonneg (le_max_right _ _) (hdist_nn P))]
    have hadd : (∑' P : DispatchState d, (f1 P + f2 P)) =
        (∑' P : DispatchState d, f1 P) + ∑' P : DispatchState d, f2 P :=
      CompleteLattice.summable.tsum_add CompleteLattice.summable
    exact (expectedOrdersInSystem_def μ lam M d).trans
      (hsplit.trans (hadd.trans (by dsimp only [f1, f2]; rw [hq1_en, hq2_en])))
  rw [expectedOrderWait_def, horders, effectiveOrderArrivalRate_eq_one hstab M d, div_one]

private lemma top_eq_constLam (μ : ℝ) (lam : ℕ → ℝ) (d : ℕ) :
    let lc : ℕ → ℝ := fun i ↦ if i = 0 then lam 0 else 2
    expectedOrderWait μ lam ⊤ d = expectedOrderWait μ lc ⊤ d ∧
    expectedRiderWait μ lam ⊤ d = expectedRiderWait μ lc ⊤ d ∧
    decoupledPosMean lam ⊤ d = decoupledPosMean lc ⊤ d := by
  intro lc; have hd2 : stationaryDist2D μ lam ⊤ d = stationaryDist2D μ lc ⊤ d := by
    ext P; simp [stationaryDist2D_apply, stationaryNormConst_top, decoupledWeight1D_top, lc]
  have hd1 : decoupledDist1D lam ⊤ d = decoupledDist1D lc ⊤ d := by
    ext q; simp [decoupledDist1D_apply, stationaryNormConst_top, decoupledWeight1D_top, lc]
  have hdt : decoupledDeathRate lam ⊤ d = decoupledDeathRate lc ⊤ d := by
    ext q; simp [decoupledDeathRate_def, lc]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [expectedOrderWait_def, expectedOrdersInSystem_def,
    effectiveOrderArrivalRate_def, expectedRiderWait_def, expectedWaitingRiders_def,
    effectiveRiderArrivalRate_def, decoupledPosMean_def, hd2, hd1, hdt]

/-- For `M = ∞` (`⊤`), `expectedOrderWait μ lam ⊤ d` decomposes as
`ENNReal.ofReal (1 / (μ - 1)) + decoupledPosMean lam ⊤ d` for any `1 < μ` and `1 < lam 0`. -/
theorem expectedOrderWait_top_eq_one_div_add_decoupledPosMean {μ : ℝ} (hμ : 1 < μ)
    {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (d : ℕ) :
    expectedOrderWait μ lam ⊤ d =
      ENNReal.ofReal (1 / (μ - 1)) + decoupledPosMean lam ⊤ d := by
  obtain ⟨h1, _, h3⟩ := top_eq_constLam μ lam d; rw [h1, h3]
  exact expectedOrderWait_eq_one_div_add_decoupledPosMean (topConstLam_isStable hμ hlam0) ⊤ d

/-- Under `IsStableDispatch`, the mean order waiting time is unconditionally at least
`ENNReal.ofReal (1 / (μ - 1))`. -/
theorem one_div_le_expectedOrderWait {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ) :
    ENNReal.ofReal (1 / (μ - 1)) ≤ expectedOrderWait μ lam M d := by
  rw [expectedOrderWait_eq_one_div_add_decoupledPosMean hstab M d]
  exact le_self_add

/-- For `M = ∞` (`⊤`), the mean order waiting time is at least `ENNReal.ofReal (1 / (μ - 1))`
for any `1 < μ` and `1 < lam 0`. -/
theorem one_div_le_expectedOrderWait_top {μ : ℝ} (hμ : 1 < μ) {lam : ℕ → ℝ}
    (hlam0 : 1 < lam 0) (d : ℕ) :
    ENNReal.ofReal (1 / (μ - 1)) ≤ expectedOrderWait μ lam ⊤ d := by
  obtain ⟨h1, _, _⟩ := top_eq_constLam μ lam d; rw [h1]
  exact one_div_le_expectedOrderWait (topConstLam_isStable hμ hlam0) ⊤ d

private def negBufferState (d k : ℕ) : BufferState d := ⟨-(d : ℤ) + (k : ℤ), by omega⟩
private lemma negBufferState_inj (d : ℕ) : Function.Injective (negBufferState d) := fun _ _ h ↦ by
  have := congrArg Subtype.val h; dsimp [negBufferState] at this; omega
private def negBufferFinset (d : ℕ) : Finset (BufferState d) :=
  (Finset.range d).map ⟨negBufferState d, negBufferState_inj d⟩
private lemma mem_negBufferFinset_of_lt {d : ℕ} {q : BufferState d} (hq : q.1 < 0) :
    q ∈ negBufferFinset d := by
  have := q.2; simp only [negBufferFinset, Finset.mem_map, Finset.mem_range]
  exact ⟨(q.1 + (d : ℤ)).toNat, by omega, Subtype.ext (by dsimp [negBufferState]; omega)⟩
private lemma hasSum_decoupledNegMean_finset (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    HasSum (fun q : BufferState d ↦ min (q.1 : ℝ) 0 * decoupledDist1D lam M d q)
      (∑ q ∈ negBufferFinset d, min (q.1 : ℝ) 0 * decoupledDist1D lam M d q) := by
  refine hasSum_sum_of_ne_finset_zero (s := negBufferFinset d) fun q hq ↦ ?_
  have hge : (0 : ℤ) ≤ q.1 := not_lt.mp fun hlt ↦ hq (mem_negBufferFinset_of_lt hlt)
  rw [min_eq_right (by exact_mod_cast hge : (0 : ℝ) ≤ (q.1 : ℝ)), zero_mul]
lemma summable_decoupledNegMean (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    Summable (fun q : BufferState d ↦ min (q.1 : ℝ) 0 * decoupledDist1D lam M d q) :=
  (hasSum_decoupledNegMean_finset lam M d).summable
lemma expectedWaitingRiders_eq_neg_decoupledNegMean {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ) :
    expectedWaitingRiders μ lam M d = -decoupledNegMean lam M d := by
  rcases isStableDispatch_iff.mp hstab with ⟨hμ, _, hlam0, hlam, _⟩
  have hq1_geom := hasSum_geometric_q1 hμ; have hneg_sum : HasSum (fun q : BufferState d ↦
      max (-(q.1 : ℝ)) 0 * decoupledDist1D lam M d q) (-decoupledNegMean lam M d) := by
    have h := (summable_decoupledNegMean lam M d).hasSum.neg; rw [← decoupledNegMean_def] at h
    refine h.congr_fun fun q ↦ ?_; rcases le_total (q.1 : ℝ) 0 with hle | hge
    · rw [min_eq_left hle, max_eq_left (neg_nonneg.mpr hle), neg_mul]
    · rw [min_eq_right hge, max_eq_right (neg_nonpos.mpr hge), zero_mul, neg_zero]
  have hprod := hq1_geom.mul hneg_sum (hq1_geom.summable.mul_of_nonneg hneg_sum.summable
    (q1_nonneg hμ) fun q ↦ mul_nonneg (le_max_right _ _)
      (decoupledDist1D_nonneg hlam0 hlam M d q))
  rw [one_mul] at hprod; rw [expectedWaitingRiders_def]
  refine (hprod.congr_fun fun P ↦ by
    rw [stationaryDist2D_apply, decoupledDist1D_apply]; ring).tsum_eq

/-- Under stability `IsStableDispatch μ Λ lam`, the mean rider waiting time equals
`-decoupledNegMean lam M d`. -/
theorem expectedRiderWait_eq_neg_decoupledNegMean {μ Λ : ℝ} {lam : ℕ → ℝ}
    (hstab : IsStableDispatch μ Λ lam) (M : WithTop ℕ) (d : ℕ) :
    expectedRiderWait μ lam M d = -decoupledNegMean lam M d := by
  rw [expectedRiderWait_def, expectedWaitingRiders_eq_neg_decoupledNegMean hstab M d,
    effectiveRiderArrivalRate_eq_one hstab M d, div_one]

/-! ### 4. Closed-Form Expectations for `M = ∞` and `C₁` Typo Counterexample -/

lemma decoupledPosMean_top {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (d : ℕ) :
    decoupledPosMean lam ⊤ d =
      ENNReal.ofReal ((1 / lam 0) ^ (d + 1) / (1 - 1 / lam 0)) := by
  have hpos := hasSum_posMean_top hlam0 d
  have hnn : ∀ q : BufferState d, 0 ≤ max (q.1 : ℝ) 0 * decoupledDist1D lam ⊤ d q := fun q ↦ by
    have hlam0_pos : 0 < lam 0 := zero_lt_one.trans hlam0
    have hρ_pos : 0 < 1 / lam 0 := one_div_pos.mpr hlam0_pos
    have hρ_lt : 1 / lam 0 < 1 := (div_lt_one hlam0_pos).mpr hlam0
    rw [decoupledDist1D_apply, stationaryNormConst_top, decoupledWeight1D_top]
    exact mul_nonneg (le_max_right _ _) (mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ_lt.le)
      (zpow_nonneg hρ_pos.le _)) (zpow_nonneg hρ_pos.le _))
  rw [decoupledPosMean_def, ← ENNReal.ofReal_tsum_of_nonneg hnn hpos.summable, hpos.tsum_eq]

/-- Closed-form mean order waiting time for `M = ∞` (`⊤`):
`expectedOrderWait μ lam ⊤ d = ENNReal.ofReal (1 / (μ - 1) + ρ ^ (d + 1) / (1 - ρ))`
where `ρ = 1 / lam 0`. -/
theorem expectedOrderWait_top {μ : ℝ} (hμ : 1 < μ) {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (d : ℕ) :
    expectedOrderWait μ lam ⊤ d =
      ENNReal.ofReal (1 / (μ - 1) + (1 / lam 0) ^ (d + 1) / (1 - 1 / lam 0)) := by
  have hlam0_pos : 0 < lam 0 := zero_lt_one.trans hlam0
  have h1 : 0 ≤ 1 / (μ - 1) := div_nonneg zero_le_one (sub_nonneg.mpr hμ.le)
  have h2 : 0 ≤ (1 / lam 0) ^ (d + 1) / (1 - 1 / lam 0) :=
    div_nonneg (pow_nonneg (one_div_nonneg.mpr hlam0_pos.le) _)
      (sub_nonneg.mpr ((div_lt_one hlam0_pos).mpr hlam0).le)
  rw [expectedOrderWait_top_eq_one_div_add_decoupledPosMean hμ hlam0 d,
    decoupledPosMean_top hlam0 d, ENNReal.ofReal_add h1 h2]

lemma expectedOrderWait_top_eq_excessDelay {μ : ℝ} (hμ : 1 < μ) {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (d : ℕ) :
    expectedOrderWait μ lam ⊤ d = ENNReal.ofReal (1 / (μ - 1) + excessDelay (1 / lam 0) d) := by
  rw [expectedOrderWait_top hμ hlam0 d, excessDelay_apply]

lemma isWaitFeasible_top_iff {μ Tstar : ℝ} {lam : ℕ → ℝ} (hμ : 1 < μ) (hlam0 : 1 < lam 0)
    {d : ℕ} :
    IsWaitFeasible μ Tstar lam ⊤ d ↔ excessDelay (1 / lam 0) d ≤ Tstar := by
  have hlam0_pos : 0 < lam 0 := zero_lt_one.trans hlam0
  have hμ1 : 0 < 1 / (μ - 1) := one_div_pos.mpr (sub_pos.mpr hμ)
  have hex : 0 ≤ excessDelay (1 / lam 0) d := by
    rw [excessDelay_apply]
    exact div_nonneg (pow_nonneg (one_div_nonneg.mpr hlam0_pos.le) _)
      (sub_nonneg.mpr ((div_lt_one hlam0_pos).mpr hlam0).le)
  rw [isWaitFeasible_iff, expectedOrderWait_top_eq_excessDelay hμ hlam0 d]
  constructor
  · rintro ⟨hrhs, hle⟩
    have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs).mp hle
    linarith
  · intro hle
    have hrhs : 0 ≤ 1 / (μ - 1) + Tstar := by linarith
    exact ⟨hrhs, ENNReal.ofReal_le_ofReal (by linarith)⟩

lemma decoupledNegMean_top {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (d : ℕ) :
    decoupledNegMean lam ⊤ d =
      -((d : ℝ) - ((1 / lam 0) - (1 / lam 0) ^ (d + 1)) / (1 - 1 / lam 0)) := by
  set ρ : ℝ := 1 / lam 0; have hρ_pos : 0 < ρ := one_div_pos.mpr (zero_lt_one.trans hlam0)
  have h1ρ_ne : 1 - ρ ≠ 0 := (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hlam0)).mpr hlam0)).ne'
  rw [decoupledNegMean_def, (hasSum_decoupledNegMean_finset lam ⊤ d).tsum_eq]
  simp only [negBufferFinset, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hcongr : ∑ k ∈ Finset.range d,
      min ((negBufferState d k).1 : ℝ) 0 * decoupledDist1D lam ⊤ d (negBufferState d k) =
      -∑ j ∈ Finset.Icc 1 d, (j : ℝ) * (1 - ρ) * ρ ^ (d - j) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_bij (fun k _ ↦ d - k)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, Nat.sub_le d k⟩)
      (fun _ ha _ hb hab ↦ by
        have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
      (fun j hj ↦ ⟨d - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := (Finset.mem_Icc.mp hj).2; omega⟩) fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk; dsimp only [negBufferState]
    have hnp : ((-(d : ℤ) + (k : ℤ) : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
    have hp : ρ ^ (d : ℤ) * ρ ^ (-(d : ℤ) + (k : ℤ)) = ρ ^ (d - (d - k)) := by
      rw [← zpow_add₀ hρ_pos.ne', show (d : ℤ) + (-(d : ℤ) + k) = k by ring, zpow_natCast,
        show d - (d - k) = k by omega]
    rw [decoupledDist1D_apply, stationaryNormConst_top, decoupledWeight1D_top, min_eq_left hnp,
      Nat.cast_sub hk_lt.le]; push_cast; dsimp only [ρ] at hp ⊢
    rw [mul_assoc (1 - 1 / lam 0), hp]; ring
  rw [hcongr]; congr 1; clear hcongr; induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos d)]
    have hsplit : ∑ j ∈ Finset.Icc 1 d, (j : ℝ) * (1 - ρ) * ρ ^ (d + 1 - j) =
        ρ * ∑ j ∈ Finset.Icc 1 d, (j : ℝ) * (1 - ρ) * ρ ^ (d - j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := (Finset.mem_Icc.mp hj).2; rw [show d + 1 - j = d - j + 1 by omega, pow_succ']; ring
    rw [hsplit, ih, Nat.sub_self, pow_zero, mul_one]; push_cast; field_simp [h1ρ_ne]; ring

/-- Closed-form mean rider waiting time for `M = ∞` (`⊤`):
`expectedRiderWait μ lam ⊤ d = d - (ρ - ρ ^ (d + 1)) / (1 - ρ)` where `ρ = 1 / lam 0`. -/
theorem expectedRiderWait_top {μ : ℝ} (hμ : 1 < μ) {lam : ℕ → ℝ} (hlam0 : 1 < lam 0) (d : ℕ) :
    expectedRiderWait μ lam ⊤ d =
      (d : ℝ) - ((1 / lam 0) - (1 / lam 0) ^ (d + 1)) / (1 - 1 / lam 0) := by
  obtain ⟨_, h2, _⟩ := top_eq_constLam μ lam d
  rw [h2, expectedRiderWait_eq_neg_decoupledNegMean (topConstLam_isStable hμ hlam0) ⊤ d,
    decoupledNegMean_top (lam := fun i ↦ if i = 0 then lam 0 else 2) (by simpa using hlam0) d,
    neg_neg]; simp
lemma expectedRiderWait_top_eq_constantRate {μ : ℝ} (hμ : 1 < μ) {lam : ℕ → ℝ} (hlam0 : 1 < lam 0)
    (d : ℕ) : expectedRiderWait μ lam ⊤ d = constantRateRiderWait (1 / lam 0) d := by
  rw [expectedRiderWait_top hμ hlam0 d, constantRateRiderWait_apply]
lemma expectedRiderWait_top_eq_sub_div {μ : ℝ} (hμ : 1 < μ) {lam : ℕ → ℝ}
    (hlam0 : 1 < lam 0) (d : ℕ) :
    expectedRiderWait μ lam ⊤ d = (d : ℝ) - (1 - (1 / lam 0) ^ d) / (lam 0 - 1) := by
  rw [expectedRiderWait_top hμ hlam0 d]; have hlam0_pos : 0 < lam 0 := zero_lt_one.trans hlam0
  have h1ρ_ne : 1 - 1 / lam 0 ≠ 0 := (sub_pos.mpr ((div_lt_one hlam0_pos).mpr hlam0)).ne'
  rw [pow_succ']; field_simp [hlam0_pos.ne', h1ρ_ne, (sub_pos.mpr hlam0).ne']
lemma expectedOrderWait_top_eq_of_const {μ : ℝ} (hμ : 1 < μ) {lam lam' : ℕ → ℝ}
    (hlam0 : 1 < lam 0) (h0 : lam 0 = lam' 0) (d : ℕ) :
    expectedOrderWait μ lam ⊤ d = expectedOrderWait μ lam' ⊤ d := by
  rw [expectedOrderWait_top hμ hlam0 d, expectedOrderWait_top hμ (h0 ▸ hlam0) d, h0]
lemma expectedRiderWait_top_eq_of_const {μ : ℝ} (hμ : 1 < μ) {lam lam' : ℕ → ℝ}
    (hlam0 : 1 < lam 0) (h0 : lam 0 = lam' 0) (d : ℕ) :
    expectedRiderWait μ lam ⊤ d = expectedRiderWait μ lam' ⊤ d := by
  rw [expectedRiderWait_top hμ hlam0 d, expectedRiderWait_top hμ (h0 ▸ hlam0) d, h0]

/-- Counterexample showing `literalC1Typo` fails to normalize the stationary distribution even when
both tail series converge: for `μ = 2`, `Λ = 4`, `lam 0 = 2`, `lam 1 = 4`, `lam (i + 2) = 2`,
`m = 0`, `d = 0`, the series inside `literalC1Typo` is `Summable`, `literalC1Typo lam 0 0 = 4 / 7 ≠
2 / 3 = stationaryNormConst lam 0 0`, and the resulting weights sum to `6 / 7 ≠ 1`. -/
theorem exists_isDispatchPolicy_literalC1Typo_ne : ∃ (μ Λ : ℝ) (lam : ℕ → ℝ) (m d : ℕ),
      IsDispatchPolicy μ Λ lam ∧
      Summable (fun k : ℕ ↦ ∏ _j ∈ Finset.Icc 1 (k + 1), (1 / lam (k + 1))) ∧
      literalC1Typo lam m d ≠ stationaryNormConst lam (m : WithTop ℕ) d ∧
      (∑' P : DispatchState d, literalC1Typo lam m d * (1 - 1 / μ) * (1 / μ) ^ P.1 *
          decoupledWeight1D lam (m : WithTop ℕ) P.2.1) ≠ 1 := by
  let lam : ℕ → ℝ := fun i ↦ if i = 1 then 4 else 2
  have htail_has : HasSum (stationaryTailTerm lam) (1 / 2) := by
    have h := hasSum_geometric_two.mul_left (1 / 4 : ℝ); norm_num at h
    refine h.congr_fun fun k ↦ ?_; induction k with
    | zero => simp [stationaryTailTerm_zero, lam]
    | succ k ih =>
      rw [stationaryTailTerm_succ, ih, pow_succ]; simp [lam, show k + 2 ≠ 1 by omega]; ring
  have hstab : IsStableDispatch 2 4 lam := isStableDispatch_iff.mpr ⟨by norm_num, by norm_num,
    by simp [lam], fun i _ ↦ by dsimp [lam]; split_ifs <;> norm_num, htail_has.summable⟩
  have hpol : IsDispatchPolicy 2 4 lam :=
    isDispatchPolicy_iff.mpr ⟨hstab, fun i ↦ by dsimp [lam]; split_ifs <;> norm_num⟩
  have hC1 : stationaryNormConst lam ((0 : ℕ) : WithTop ℕ) 0 = 2 / 3 := by
    rw [stationaryNormConst_coe, stationaryTailSum_def, htail_has.tsum_eq]; norm_num [lam]
  have htypo_tail : HasSum
      (fun k : ℕ ↦ ∏ _j ∈ Finset.Icc 1 (k + 1), (1 / lam (k + 1))) (3 / 4) := by
    have hsplit : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
      have h := hasSum_geometric_two.mul_left (1 / 2 : ℝ); norm_num at h; simpa [pow_succ'] using h
    have hupd := hsplit.update 0 (1 / 4 : ℝ); norm_num at hupd
    refine hupd.congr_fun fun k ↦ ?_; cases k with
    | zero => simp [lam]
    | succ k => simp [lam, show k + 1 + 1 + 1 - 1 = k + 1 + 1 by omega]
  have htypo : literalC1Typo lam 0 0 = 4 / 7 := by
    rw [literalC1Typo_def, htypo_tail.tsum_eq]; norm_num [lam]
  refine ⟨2, 4, lam, 0, 0, hpol, htypo_tail.summable, by rw [htypo, hC1]; norm_num, ?_⟩
  have hscale : ∀ P : DispatchState 0, literalC1Typo lam 0 0 * (1 - 1 / 2) * (1 / 2) ^ P.1 *
      decoupledWeight1D lam ((0 : ℕ) : WithTop ℕ) P.2.1 =
      (literalC1Typo lam 0 0 / stationaryNormConst lam ((0 : ℕ) : WithTop ℕ) 0) *
        stationaryDist2D 2 lam ((0 : ℕ) : WithTop ℕ) 0 P := fun P ↦ by
    rw [stationaryDist2D_apply, hC1, htypo]; ring
  simp_rw [hscale]; rw [tsum_mul_left, tsum_stationaryDist2D hstab ((0 : ℕ) : WithTop ℕ) 0,
    mul_one, htypo, hC1]; norm_num

end Papers.arxiv_2109_14156
