module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Kim Thang, Christoph Durr, "Online
   Primal-Dual Algorithms with Predictions for Packing Problems", arXiv:2110.00391,
   https://arxiv.org/abs/2110.00391. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ad-Auction Revenue Maximization with Predictions

Complete formalization of Section 3 (`sec:ad-auction`, `main.tex:869-1059`) of Nguyen Kim Thang
and Christoph Durr, *Online Primal-Dual Algorithms with Predictions for Packing Problems*
(`arXiv:2110.00391`).

## Main definitions

* `AdAuctionInstance`: online ad-auction instance with buyers `I`, positive budgets `B`,
  non-negative bids `b`, and binary predictions `xPred`.
* `IsAdAuctionPrimalFeasible`, `IsAdAuctionApproxPrimalFeasible`, `IsAdAuctionDualFeasible`,
  `adAuctionPrimalObj`, `adAuctionDualObj`: primal and dual LPs (`main.tex:885-900`).
* `adAuctionC`, `adAuctionRmax`: parameters `C = (1 + R_max)^{η / R_max}` and
  `R_max = max_{i,e} b_{i,e} / B_i` (`main.tex:912-913`).
* `adAuctionStep`, `adAuctionState`, `adAuctionRun`, `adAuctionScaledX`: exact online primal-dual
  Algorithm 2 (`algo:ad-auctions`, `main.tex:915-943`) and its strictly feasible scaled allocation
  `x / (1 + R_max)`.

## Main results

* `adAuction_weak_duality`: weak duality for the ad-auctions LP (`main.tex:885-904`).
* `adAuction_alpha_lower_bound` (**Lemma 5**, `lem:alpha`, `main.tex:946-996`): exponential lower
  bound `α_i ≥ (1 / (C - 1)) * (C^{(∑_{e ∈ M(i)} b_{i,e}) / (η B_i)} - 1)`.
* `adAuction_primal_feasible_approx`, `adAuction_scaled_primal_feasible` (**Lemma 6**,
  `lem:ad-auctions-primal-feasibility`, `main.tex:999-1022`): `(1 + R_max)`-approximate primal
  feasibility of Algorithm 2 and strict primal feasibility of `x / (1 + R_max)`.
* `adAuction_dual_feasible`: dual feasibility of `(α, β)`.
* `adAuction_unscaled_consistent`, `adAuction_unscaled_robust`, `adAuction_scaled_consistent`,
  `adAuction_scaled_robust`, `adAuction_robustness_tendsto` (**Theorem 2**, `main.tex:1024-1059`):
  consistency, robustness, and exact limit `1 - e^{-η}` as `R_max → 0⁺`.
* `adAuction_scaled_not_strictly_consistent_witness`, `adAuction_nonvacuous`: scaling-consistency
  sharpness witness and joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2110_00391

open scoped Topology

section AdAuctionModel

/-- An online ad-auctions revenue maximization instance with buyer type `I` and `n` arriving items
(`main.tex:871-879`). -/
structure AdAuctionInstance (I : Type*) (n : ℕ) where
  /-- Buyer budgets `B_i > 0`. -/
  B : I → ℝ
  /-- Positivity of buyer budgets. -/
  B_pos : ∀ i, 0 < B i
  /-- Buyer bids `b_{i,e} ≥ 0`. -/
  b : I → Fin n → ℝ
  /-- Non-negativity of bids. -/
  b_nonneg : ∀ i e, 0 ≤ b i e
  /-- Binary prediction `x^pred_{i,e} ∈ {0, 1}`. -/
  xPred : I → Fin n → Bool

/-- Fractional ad-auction primal objective `∑_e ∑_i b_{i,e} x_{i,e}` (`main.tex:887`). -/
def adAuctionPrimalObj {I : Type*} [Fintype I] {n : ℕ}
    (b : I → Fin n → ℝ) (x : I → Fin n → ℝ) : ℝ :=
  ∑ e : Fin n, ∑ i : I, b i e * x i e

/-- Strict primal feasibility for the fractional ad-auctions LP (`main.tex:888-890`). -/
structure IsAdAuctionPrimalFeasible {I : Type*} [Fintype I] {n : ℕ}
    (B : I → ℝ) (b : I → Fin n → ℝ) (x : I → Fin n → ℝ) : Prop where
  /-- Non-negativity of allocations `x_{i,e} ≥ 0`. -/
  x_nonneg : ∀ i e, 0 ≤ x i e
  /-- Each item allocated to at most one buyer in total: `∑_i x_{i,e} ≤ 1`. -/
  item_cap : ∀ e, ∑ i : I, x i e ≤ 1
  /-- Each buyer respects her budget: `∑_e b_{i,e} x_{i,e} ≤ B_i`. -/
  budget_cap : ∀ i, ∑ e : Fin n, b i e * x i e ≤ B i

/-- Primal feasibility up to budget factor `factor` (`main.tex:999-1001`). -/
structure IsAdAuctionApproxPrimalFeasible {I : Type*} [Fintype I] {n : ℕ}
    (B : I → ℝ) (b : I → Fin n → ℝ) (x : I → Fin n → ℝ) (factor : ℝ) : Prop where
  /-- Non-negativity of allocations `x_{i,e} ≥ 0`. -/
  x_nonneg : ∀ i e, 0 ≤ x i e
  /-- Each item allocated to at most one buyer in total: `∑_i x_{i,e} ≤ 1`. -/
  item_cap : ∀ e, ∑ i : I, x i e ≤ 1
  /-- Approximate budget constraint: `∑_e b_{i,e} x_{i,e} ≤ factor * B_i`. -/
  budget_cap : ∀ i, ∑ e : Fin n, b i e * x i e ≤ factor * B i

/-- Dual objective `∑_i B_i α_i + ∑_e β_e` for the ad-auctions dual LP (`main.tex:896`). -/
def adAuctionDualObj {I : Type*} [Fintype I] {n : ℕ}
    (B : I → ℝ) (α : I → ℝ) (β : Fin n → ℝ) : ℝ :=
  (∑ i : I, B i * α i) + ∑ e : Fin n, β e

/-- Dual feasibility for the ad-auctions dual LP (`main.tex:897-898`). -/
structure IsAdAuctionDualFeasible {I : Type*} {n : ℕ}
    (b : I → Fin n → ℝ) (α : I → ℝ) (β : Fin n → ℝ) : Prop where
  /-- Non-negativity of `α_i`. -/
  alpha_nonneg : ∀ i, 0 ≤ α i
  /-- Non-negativity of `β_e`. -/
  beta_nonneg : ∀ e, 0 ≤ β e
  /-- Dual covering constraint `b_{i,e} α_i + β_e ≥ b_{i,e}`. -/
  dual_ineq : ∀ i e, b i e ≤ b i e * α i + β e

/-- Weak duality for the fractional ad-auctions LP (`main.tex:885-904`). -/
theorem adAuction_weak_duality {I : Type*} [Fintype I] {n : ℕ}
    {B : I → ℝ} {b : I → Fin n → ℝ} {x : I → Fin n → ℝ} {α : I → ℝ} {β : Fin n → ℝ}
    (hp : IsAdAuctionPrimalFeasible B b x) (hd : IsAdAuctionDualFeasible b α β) :
    adAuctionPrimalObj b x ≤ adAuctionDualObj B α β := by
  have h1 : ∑ e : Fin n, ∑ i : I, b i e * x i e ≤
      ∑ e : Fin n, ∑ i : I, (b i e * α i + β e) * x i e := by
    refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hd.dual_ineq i e) (hp.x_nonneg i e)
  have h2 : ∑ e : Fin n, ∑ i : I, (b i e * α i + β e) * x i e =
      (∑ i : I, α i * ∑ e : Fin n, b i e * x i e) + ∑ e : Fin n, β e * ∑ i : I, x i e := by
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    · refine Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
  have h3 : ∑ i : I, α i * ∑ e : Fin n, b i e * x i e ≤ ∑ i : I, B i * α i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc α i * ∑ e : Fin n, b i e * x i e
        ≤ α i * B i := mul_le_mul_of_nonneg_left (hp.budget_cap i) (hd.alpha_nonneg i)
      _ = B i * α i := mul_comm _ _
  have h4 : ∑ e : Fin n, β e * ∑ i : I, x i e ≤ ∑ e : Fin n, β e := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    calc β e * ∑ i : I, x i e
        ≤ β e * 1 := mul_le_mul_of_nonneg_left (hp.item_cap e) (hd.beta_nonneg e)
      _ = β e := mul_one _
  rw [adAuctionPrimalObj, adAuctionDualObj]
  linarith

/-- Real-valued prediction vector `x^pred_{i,e} ∈ {0, 1}`. -/
def AdAuctionInstance.predVec {I : Type*} {n : ℕ} (inst : AdAuctionInstance I n)
    (i : I) (e : Fin n) : ℝ :=
  if inst.xPred i e then 1 else 0

@[simp]
theorem AdAuctionInstance.predVec_of_true {I : Type*} {n : ℕ} {inst : AdAuctionInstance I n}
    {i : I} {e : Fin n} (h : inst.xPred i e = true) :
    inst.predVec i e = 1 := by
  simp [AdAuctionInstance.predVec, h]

@[simp]
theorem AdAuctionInstance.predVec_of_false {I : Type*} {n : ℕ} {inst : AdAuctionInstance I n}
    {i : I} {e : Fin n} (h : inst.xPred i e = false) :
    inst.predVec i e = 0 := by
  simp [AdAuctionInstance.predVec, h]

theorem AdAuctionInstance.predVec_nonneg {I : Type*} {n : ℕ} (inst : AdAuctionInstance I n)
    (i : I) (e : Fin n) : 0 ≤ inst.predVec i e := by
  cases h : inst.xPred i e <;> simp [AdAuctionInstance.predVec, h]

/-- Objective value `P(I)` of the prediction (`0` whenever infeasible; `main.tex:188`). -/
noncomputable def AdAuctionInstance.predObj {I : Type*} [Fintype I] {n : ℕ}
    (inst : AdAuctionInstance I n) : ℝ :=
  let _ := Classical.dec (IsAdAuctionPrimalFeasible inst.B inst.b inst.predVec)
  if IsAdAuctionPrimalFeasible inst.B inst.b inst.predVec then
    adAuctionPrimalObj inst.b inst.predVec
  else 0

/-- Constant `C = (1 + R_max)^{η / R_max}` (`main.tex:912`). -/
noncomputable def adAuctionC (η Rmax : ℝ) : ℝ :=
  (1 + Rmax) ^ (η / Rmax)

theorem adAuctionC_gt_one {η Rmax : ℝ} (hη : 0 < η) (hR : 0 < Rmax) :
    1 < adAuctionC η Rmax := by
  unfold adAuctionC
  exact Real.one_lt_rpow (by linarith) (div_pos hη hR)

/-- Exact maximum bid-to-budget ratio `R_max = max_{i,e} b_{i,e} / B_i` (`main.tex:913`). -/
noncomputable def adAuctionRmax {I : Type*} [Fintype I] {n : ℕ}
    (inst : AdAuctionInstance I n) : ℝ :=
  if h : (Finset.univ : Finset (I × Fin n)).Nonempty then
    Finset.univ.sup' h (fun p ↦ inst.b p.1 p.2 / inst.B p.1)
  else 0

theorem div_le_adAuctionRmax {I : Type*} [Fintype I] {n : ℕ}
    (inst : AdAuctionInstance I n) (i : I) (e : Fin n) :
    inst.b i e / inst.B i ≤ adAuctionRmax inst := by
  unfold adAuctionRmax
  have hne : (Finset.univ : Finset (I × Fin n)).Nonempty := ⟨(i, e), Finset.mem_univ _⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (f := fun p : I × Fin n ↦ inst.b p.1 p.2 / inst.B p.1)
    (Finset.mem_univ (i, e))

theorem adAuctionRmax_pos_of_exists {I : Type*} [Fintype I] {n : ℕ}
    (inst : AdAuctionInstance I n) (h : ∃ i e, 0 < inst.b i e) :
    0 < adAuctionRmax inst := by
  obtain ⟨i, e, hb⟩ := h
  exact lt_of_lt_of_le (div_pos hb (inst.B_pos i)) (div_le_adAuctionRmax inst i e)

end AdAuctionModel

section Algorithm2

/-- Online prefix feasibility of the prediction up to arrival `e` (`main.tex:920`). -/
structure AdAuctionPredPrefixFeasible {I : Type*} [Fintype I] {n : ℕ}
    (inst : AdAuctionInstance I n) (e : Fin n) : Prop where
  /-- Every arrived item `e' ≤ e` is predicted to at most one buyer. -/
  item_cap : ∀ e' : Fin n, e'.1 ≤ e.1 → ∑ i : I, inst.predVec i e' ≤ 1
  /-- Every buyer's budget is respected on the prefix `e' ≤ e`. -/
  budget_cap : ∀ i : I,
    ∑ e' : Fin n with e'.1 ≤ e.1, inst.b i e' * inst.predVec i e' ≤ inst.B i

/-- Full prediction feasibility implies prefix feasibility at every arrival `e`. -/
theorem adAuctionPredPrefixFeasible_of_feasible {I : Type*} [Fintype I] {n : ℕ}
    {inst : AdAuctionInstance I n} (hfeas : IsAdAuctionPrimalFeasible inst.B inst.b inst.predVec)
    (e : Fin n) : AdAuctionPredPrefixFeasible inst e := by
  refine ⟨fun e' _ ↦ hfeas.item_cap e', fun i ↦ ?_⟩
  refine le_trans ?_ (hfeas.budget_cap i)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e' _ _ ↦
    mul_nonneg (inst.b_nonneg i e') (inst.predVec_nonneg i e')

/-- Predicted buyer `i*` at arrival `e` (`none` is fictitious buyer `0`; `main.tex:920-922`). -/
noncomputable def adAuctionPredBuyer {I : Type*} [Fintype I] {n : ℕ}
    (inst : AdAuctionInstance I n) (e : Fin n) : Option I :=
  let _ := Classical.dec (AdAuctionPredPrefixFeasible inst e)
  if AdAuctionPredPrefixFeasible inst e then
    let _ := Classical.dec (∃ i : I, inst.xPred i e = true)
    if h : ∃ i : I, inst.xPred i e = true then some (Classical.choose h) else none
  else none

/-- Bid of `o : Option I` on item `e`, with fictitious buyer `none` bidding `0`
(`main.tex:908-911`). -/
def optBid {I : Type*} {n : ℕ} (inst : AdAuctionInstance I n) (e : Fin n) : Option I → ℝ
  | none => 0
  | some i => inst.b i e

theorem optBid_nonneg {I : Type*} {n : ℕ} (inst : AdAuctionInstance I n)
    (e : Fin n) (o : Option I) : 0 ≤ optBid inst e o := by
  cases o with
  | none => exact le_rfl
  | some i => exact inst.b_nonneg i e

/-- Uniqueness of the predicted buyer when prefix feasibility holds at `e`. -/
theorem adAuctionPredBuyer_eq_some_of_true {I : Type*} [Fintype I] {n : ℕ}
    {inst : AdAuctionInstance I n} {e : Fin n} (hpref : AdAuctionPredPrefixFeasible inst e)
    {i : I} (hi : inst.xPred i e = true) :
    adAuctionPredBuyer inst e = some i := by
  classical
  unfold adAuctionPredBuyer
  have hex : ∃ j : I, inst.xPred j e = true := ⟨i, hi⟩
  simp only [hpref, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  set j := Classical.choose hex
  have hj : inst.xPred j e = true := Classical.choose_spec hex
  by_contra hne
  have hcap := hpref.item_cap e le_rfl
  have hsub : ({j, i} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
  have hsum2 : ∑ k ∈ ({j, i} : Finset I), inst.predVec k e ≤ ∑ k : I, inst.predVec k e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ inst.predVec_nonneg k e
  rw [Finset.sum_pair hne, AdAuctionInstance.predVec_of_true hj,
    AdAuctionInstance.predVec_of_true hi] at hsum2
  linarith

theorem adAuctionPredBuyer_spec {I : Type*} [Fintype I] {n : ℕ}
    {inst : AdAuctionInstance I n} {e : Fin n} {i : I}
    (h : adAuctionPredBuyer inst e = some i) :
    AdAuctionPredPrefixFeasible inst e ∧ inst.xPred i e = true := by
  unfold adAuctionPredBuyer at h
  by_cases hpref : AdAuctionPredPrefixFeasible inst e
  · simp only [hpref, ↓reduceIte] at h
    by_cases hex : ∃ j : I, inst.xPred j e = true
    · rw [dite_eq_left_of_eq_true (eq_true hex)] at h
      have heq : Classical.choose hex = i := Option.some.inj h
      exact ⟨hpref, heq ▸ Classical.choose_spec hex⟩
    · rw [dite_eq_right_of_eq_false (eq_false hex)] at h
      cases h
  · simp only [hpref, ↓reduceIte] at h
    cases h

theorem adAuctionPredBuyer_none_bid_sum {I : Type*} [Fintype I] {n : ℕ}
    {inst : AdAuctionInstance I n} {e : Fin n}
    (hpref : AdAuctionPredPrefixFeasible inst e) (hnone : adAuctionPredBuyer inst e = none) :
    ∑ i : I, inst.b i e * inst.predVec i e = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  cases hi : inst.xPred i e
  · simp [AdAuctionInstance.predVec_of_false hi]
  · exfalso
    have hsome := adAuctionPredBuyer_eq_some_of_true hpref hi
    rw [hsome] at hnone
    cases hnone

/-- Dual-maximizing buyer `i` at arrival `e` (`none` represents fictitious buyer `0` when
`max_{i'} b_{i',e}(1 - α_{i'}) ≤ 0`; `main.tex:923-925`). -/
noncomputable def adAuctionDualBuyer {I : Type*} [Fintype I] {n : ℕ}
    (inst : AdAuctionInstance I n) (α : I → ℝ) (e : Fin n) : Option I :=
  let _ := Classical.dec (Nonempty I)
  if hI : (Finset.univ : Finset I).Nonempty then
    let hmax := Finset.exists_max_image Finset.univ (fun i : I ↦ inst.b i e * (1 - α i)) hI
    let i := Classical.choose hmax
    let _ := Classical.dec (0 < inst.b i e * (1 - α i))
    if 0 < inst.b i e * (1 - α i) then some i else none
  else none

theorem adAuctionDualBuyer_spec_some {I : Type*} [Fintype I] {n : ℕ}
    {inst : AdAuctionInstance I n} {α : I → ℝ} {e : Fin n} {i : I}
    (h : adAuctionDualBuyer inst α e = some i) :
    0 < inst.b i e * (1 - α i) ∧ ∀ j : I, inst.b j e * (1 - α j) ≤ inst.b i e * (1 - α i) := by
  unfold adAuctionDualBuyer at h
  by_cases hI : (Finset.univ : Finset I).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hI)] at h
    dsimp only at h
    set hmax := Finset.exists_max_image Finset.univ (fun j : I ↦ inst.b j e * (1 - α j)) hI
    set i₀ := Classical.choose hmax
    have hi₀ := Classical.choose_spec hmax
    by_cases hpos : 0 < inst.b i₀ e * (1 - α i₀)
    · simp only [hpos, ↓reduceIte] at h
      have heq : i₀ = i := Option.some.inj h
      subst heq
      exact ⟨hpos, fun j ↦ hi₀.2 j (Finset.mem_univ j)⟩
    · simp only [hpos, ↓reduceIte] at h
      cases h
  · rw [dite_eq_right_of_eq_false (eq_false hI)] at h
    cases h

theorem adAuctionDualBuyer_spec_none {I : Type*} [Fintype I] {n : ℕ}
    {inst : AdAuctionInstance I n} {α : I → ℝ} {e : Fin n}
    (h : adAuctionDualBuyer inst α e = none) :
    ∀ j : I, inst.b j e * (1 - α j) ≤ 0 := by
  intro j
  unfold adAuctionDualBuyer at h
  have hI : (Finset.univ : Finset I).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [dite_eq_left_of_eq_true (eq_true hI)] at h
  dsimp only at h
  set hmax := Finset.exists_max_image Finset.univ (fun k : I ↦ inst.b k e * (1 - α k)) hI
  set i₀ := Classical.choose hmax
  have hi₀ := Classical.choose_spec hmax
  by_cases hpos : 0 < inst.b i₀ e * (1 - α i₀)
  · simp only [hpos, ↓reduceIte] at h
    cases h
  · exact (hi₀.2 j (Finset.mem_univ j)).trans (not_lt.mp hpos)

/-- State of Algorithm 2 (`algo:ad-auctions`, `main.tex:915-943`) after processing a prefix of
arriving items. -/
structure AdAuctionState (I : Type*) (n : ℕ) where
  /-- Primal allocation `x_{i,e}`. -/
  x : I → Fin n → ℝ
  /-- Dual variables `α_i`. -/
  α : I → ℝ
  /-- Dual variables `β_e`. -/
  β : Fin n → ℝ
  /-- Analysis sets `M(i)` of items where buyer `i` was selected in line 5. -/
  M : I → Finset (Fin n)
  /-- Analysis sets `N(i)` of items where buyer `i` received the `(1 - η)` predicted share. -/
  N : I → Finset (Fin n)

/-- Single online step of Algorithm 2 upon arrival of item `e` (`main.tex:919-938`). -/
noncomputable def adAuctionStep {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) (η Rmax : ℝ) (st : AdAuctionState I n) (e : Fin n) :
    AdAuctionState I n :=
  let iStar := adAuctionPredBuyer inst e
  let iOpt := adAuctionDualBuyer inst st.α e
  let βe : ℝ := match iOpt with | none => 0 | some i => inst.b i e * (1 - st.α i)
  let C : ℝ := adAuctionC η Rmax
  let isSplit : Prop := optBid inst e iOpt < optBid inst e iStar
  let _ := Classical.dec isSplit
  let stepAlloc : I → ℝ := fun j ↦
    if isSplit then
      if some j = iOpt then η else if some j = iStar then 1 - η else 0
    else
      if some j = iOpt then 1 else 0
  let x' : I → Fin n → ℝ := fun j e' ↦ if e' = e then stepAlloc j else st.x j e'
  let β' : Fin n → ℝ := Function.update st.β e βe
  let α' : I → ℝ := match iOpt with
    | none => st.α
    | some i => Function.update st.α i
        (st.α i * (1 + inst.b i e / inst.B i) + (inst.b i e / inst.B i) / (C - 1))
  let M' : I → Finset (Fin n) := match iOpt with
    | none => st.M
    | some i => Function.update st.M i (insert e (st.M i))
  let N' : I → Finset (Fin n) :=
    if isSplit then
      match iStar with
      | none => st.N
      | some iS => Function.update st.N iS (insert e (st.N iS))
    else st.N
  ⟨x', α', β', M', N'⟩

/-- State of Algorithm 2 after processing the first `k` items (`0 ≤ k ≤ n`). -/
noncomputable def adAuctionState {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) (η Rmax : ℝ) : ℕ → AdAuctionState I n
  | 0 => ⟨fun _ _ ↦ 0, 0, 0, fun _ ↦ ∅, fun _ ↦ ∅⟩
  | k + 1 =>
    if hk : k < n then adAuctionStep inst η Rmax (adAuctionState inst η Rmax k) ⟨k, hk⟩
    else adAuctionState inst η Rmax k

/-- Final state of Algorithm 2 after all `n` items have arrived (`main.tex:915-943`). -/
noncomputable def adAuctionRun {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) (η Rmax : ℝ) : AdAuctionState I n :=
  adAuctionState inst η Rmax n

/-- Strictly feasible scaled allocation `x' = x / (1 + R_max)` obtained from Algorithm 2. -/
noncomputable def adAuctionScaledX {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) (η Rmax : ℝ) (i : I) (e : Fin n) : ℝ :=
  (adAuctionRun inst η Rmax).x i e / (1 + Rmax)

end Algorithm2

section Section3Proofs

/-- Concavity inequality for `log (1 + t)` (`main.tex:982-994`):
for `0 < η`, `0 < Rmax`, and `0 ≤ y ≤ Rmax`, `C^{y / η} ≤ 1 + y` where
`C = (1 + Rmax)^{η / Rmax}`. -/
theorem adAuctionC_rpow_le_one_add {η Rmax y : ℝ}
    (hη : 0 < η) (hR : 0 < Rmax) (hy0 : 0 ≤ y) (hyR : y ≤ Rmax) :
    adAuctionC η Rmax ^ (y / η) ≤ 1 + y := by
  have h1R_pos : 0 < 1 + Rmax := by linarith
  have h1y_pos : 0 < 1 + y := by linarith
  have hC_pos : 0 < adAuctionC η Rmax := Real.rpow_pos_of_pos h1R_pos _
  have hpow : adAuctionC η Rmax ^ (y / η) = Real.exp ((y / Rmax) * Real.log (1 + Rmax)) := by
    unfold adAuctionC
    rw [← Real.rpow_mul h1R_pos.le, Real.rpow_def_of_pos h1R_pos]
    congr 1
    field_simp [hη.ne', hR.ne']
  rw [hpow, ← Real.exp_log h1y_pos]
  apply Real.exp_le_exp.mpr
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp
  rcases eq_or_lt_of_le hyR with rfl | hy_lt
  · rw [div_self hR.ne', one_mul]
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t)
  let g' : ℝ → ℝ := fun t ↦ 1 / (1 + t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) Rmax, HasDerivAt g (g' t) t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    have hlog : HasDerivAt (Real.log ∘ fun s : ℝ ↦ 1 + s) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1t).comp t hlin
    simpa only [Function.comp_def, mul_one, ← one_div] using hlog
  have hcont : ContinuousOn g (Set.Icc 0 Rmax) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope g g' hy_pos
    (hcont.mono (Set.Icc_subset_Icc_right hy_lt.le))
    (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le.trans hy_lt.le⟩)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope g g' hy_lt
    (hcont.mono (Set.Icc_subset_Icc_left hy_pos.le))
    (fun t ht ↦ hderiv t ⟨hy_pos.le.trans ht.1.le, ht.2.le⟩)
  have h1c₁ : 0 < 1 + c₁ := by linarith [hc₁.1]
  have h1c₂ : 0 < 1 + c₂ := by linarith [hc₂.1]
  have hslope_le : g' c₂ ≤ g' c₁ := by
    simp only [g']
    exact one_div_le_one_div_of_le h1c₁ (by linarith [hc₁.2, hc₂.1])
  rw [hs₁, hs₂] at hslope_le
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hslope_le
  have hmul : (g Rmax - g y) * y ≤ g y * (Rmax - y) := by
    have h1 := (div_le_div_iff₀ (by linarith : 0 < Rmax - y) hy_pos).mp hslope_le
    linarith
  have hmain : y * g Rmax ≤ Rmax * g y := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hR]
  simpa [g, mul_comm] using hmain

/-- Helper structural invariants of Algorithm 2 maintained across steps `k ≤ n`. -/
private structure AdAuctionInv {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) (η Rmax : ℝ) (k : ℕ) (st : AdAuctionState I n) : Prop where
  alpha_nonneg : ∀ i, 0 ≤ st.α i
  beta_nonneg : ∀ e, 0 ≤ st.β e
  x_nonneg : ∀ i e, 0 ≤ st.x i e
  x_item_cap : ∀ e, ∑ i : I, st.x i e ≤ 1
  x_zero_ge : ∀ i (e : Fin n), k ≤ e.1 → st.x i e = 0
  M_lt : ∀ i (e : Fin n), e ∈ st.M i → e.1 < k
  N_lt : ∀ i (e : Fin n), e ∈ st.N i → e.1 < k
  MN_disjoint : ∀ i, Disjoint (st.M i) (st.N i)
  x_le_one_M : ∀ i (e : Fin n), e ∈ st.M i → st.x i e ≤ 1
  x_eq_N : ∀ i (e : Fin n), e ∈ st.N i → st.x i e = 1 - η
  x_supp : ∀ i (e : Fin n), st.x i e ≠ 0 → e ∈ st.M i ∨ e ∈ st.N i
  N_spec : ∀ i (e : Fin n), e ∈ st.N i →
    AdAuctionPredPrefixFeasible inst e ∧ inst.xPred i e = true
  dual_ineq : ∀ i (e : Fin n), e.1 < k → inst.b i e ≤ inst.b i e * st.α i + st.β e
  alpha_lb : ∀ i, (1 / (adAuctionC η Rmax - 1)) *
    (adAuctionC η Rmax ^ ((∑ e ∈ st.M i, inst.b i e) / (η * inst.B i)) - 1) ≤ st.α i
  sum_M_le : ∀ i, ∑ e ∈ st.M i, inst.b i e ≤ (η + Rmax) * inst.B i
  primal_dual : (1 - 1 / adAuctionC η Rmax) *
      ((∑ i : I, inst.B i * st.α i) + ∑ e : Fin n with e.1 < k, st.β e) ≤
    ∑ e : Fin n with e.1 < k, ∑ i : I, inst.b i e * st.x i e
  consistent : IsAdAuctionPrimalFeasible inst.B inst.b inst.predVec →
    (1 - η) * (∑ e : Fin n with e.1 < k, ∑ i : I, inst.b i e * inst.predVec i e) ≤
    ∑ e : Fin n with e.1 < k, ∑ i : I, inst.b i e * st.x i e

private theorem adAuctionState_inv {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) {η Rmax : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 0 < Rmax)
    (hRmax : ∀ i e, inst.b i e / inst.B i ≤ Rmax) :
    ∀ k : ℕ, k ≤ n → AdAuctionInv inst η Rmax k (adAuctionState inst η Rmax k) := by
  have hC_gt : 1 < adAuctionC η Rmax := adAuctionC_gt_one hη0 hR
  have hC_pos : 0 < adAuctionC η Rmax := zero_lt_one.trans hC_gt
  have hC1_pos : 0 < adAuctionC η Rmax - 1 := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ by simp [adAuctionState],
      fun _ _ _ ↦ rfl, fun _ _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ Finset.disjoint_empty_left _,
      fun _ _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ h ↦ absurd rfl h, fun _ _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ h ↦ absurd h (Nat.not_lt_zero _), ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [adAuctionState, Finset.sum_empty, zero_div, Real.rpow_zero, sub_self, mul_zero]
      exact le_rfl
    · intro i; simp only [adAuctionState, Finset.sum_empty]
      exact mul_nonneg (by linarith) (inst.B_pos i).le
    · simp [adAuctionState]
    · intro _; simp [adAuctionState]
  | succ k ih =>
    intro hkn
    have hk_lt : k < n := Nat.lt_of_succ_le hkn
    have hst := ih (Nat.le_of_succ_le hkn)
    set st := adAuctionState inst η Rmax k
    set e : Fin n := ⟨k, hk_lt⟩
    set st' := adAuctionStep inst η Rmax st e
    have hstate_eq : adAuctionState inst η Rmax (k + 1) = st' := by
      simp [adAuctionState, hk_lt, st, st', e]
    rw [hstate_eq]
    set iStar := adAuctionPredBuyer inst e with hiStar
    set iOpt := adAuctionDualBuyer inst st.α e with hiOpt
    set C := adAuctionC η Rmax with hC
    -- Useful step characterizations
    have hα_ge : ∀ j, st.α j ≤ st'.α j := by
      intro j
      simp only [st', adAuctionStep]
      cases hopt : adAuctionDualBuyer inst st.α e with
      | none => exact le_rfl
      | some i =>
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          have h1 : 0 ≤ st.α j * (inst.b j e / inst.B j) :=
            mul_nonneg (hst.alpha_nonneg j) (div_nonneg (inst.b_nonneg j e) (inst.B_pos j).le)
          have h2 : 0 ≤ (inst.b j e / inst.B j) / (C - 1) :=
            div_nonneg (div_nonneg (inst.b_nonneg j e) (inst.B_pos j).le) hC1_pos.le
          linarith
        · simp [Function.update_of_ne hj]
    have hβ_e_nonneg : 0 ≤ st'.β e := by
      simp only [st', adAuctionStep, Function.update_self]
      cases hopt : adAuctionDualBuyer inst st.α e with
      | none => exact le_rfl
      | some i => exact (adAuctionDualBuyer_spec_some hopt).1.le
    have hstep_x_nonneg : ∀ j, 0 ≤ st'.x j e := by
      intro j
      simp only [st', adAuctionStep, ↓reduceIte]
      split_ifs <;> linarith
    have hstep_x_sum_le : ∑ j : I, st'.x j e ≤ 1 := by
      simp only [st', adAuctionStep, ← hiOpt, ← hiStar, ↓reduceIte]
      by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
      · simp only [hsplit, ↓reduceIte]
        have hne_opt : iOpt ≠ iStar := fun heq ↦ lt_irrefl _ (heq ▸ hsplit)
        have hsum_eq : ∑ j : I, (if some j = iOpt then η else if some j = iStar then 1 - η else 0) =
            (∑ j : I, if some j = iOpt then η else 0) +
            (∑ j : I, if some j = iStar then 1 - η else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h1 : some j = iOpt
          · simp [h1, hne_opt]
          · simp [h1]
        rw [hsum_eq]
        have h1 : ∑ j : I, (if some j = iOpt then η else 0) ≤ η := by
          cases iOpt with
          | none => simp [hη0.le]
          | some i => simp
        have h2 : ∑ j : I, (if some j = iStar then 1 - η else 0) ≤ 1 - η := by
          cases iStar with
          | none => simp [hη1]
          | some iS => simp
        linarith
      · simp only [hsplit, ↓reduceIte]
        cases iOpt with
        | none => simp
        | some i => simp
    -- Step item revenue lower bounds (for robustness and consistency)
    have hstep_rev_opt : optBid inst e iOpt ≤ ∑ j : I, inst.b j e * st'.x j e := by
      simp only [st', adAuctionStep, ← hiOpt, ← hiStar, ↓reduceIte]
      by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
      · simp only [hsplit, ↓reduceIte]
        have hne_opt : iOpt ≠ iStar := fun heq ↦ lt_irrefl _ (heq ▸ hsplit)
        have hsum_eq : ∑ j : I, inst.b j e *
              (if some j = iOpt then η else if some j = iStar then 1 - η else 0) =
            η * optBid inst e iOpt + (1 - η) * optBid inst e iStar := by
          have hterm : ∀ j : I, inst.b j e *
                (if some j = iOpt then η else if some j = iStar then 1 - η else 0) =
              (if some j = iOpt then η * inst.b j e else 0) +
              (if some j = iStar then (1 - η) * inst.b j e else 0) := by
            intro j
            by_cases h1 : some j = iOpt
            · simp [h1, hne_opt, mul_comm]
            · by_cases h2 : some j = iStar
              · simp [h2, hne_opt.symm, mul_comm]
              · simp [h1, h2]
          simp only [hterm, Finset.sum_add_distrib]
          congr 1
          · cases iOpt with
            | none => simp [optBid]
            | some i => simp [optBid]
          · cases iStar with
            | none => simp [optBid]
            | some iS => simp [optBid]
        rw [hsum_eq]
        nlinarith [hsplit, hη0, hη1]
      · simp only [hsplit, ↓reduceIte]
        have hsum_eq : ∑ j : I, inst.b j e * (if some j = iOpt then (1 : ℝ) else 0) =
            optBid inst e iOpt := by
          cases iOpt with
          | none => simp [optBid]
          | some i => simp [optBid]
        rw [hsum_eq]
    have hstep_rev_pred : (1 - η) * optBid inst e iStar ≤ ∑ j : I, inst.b j e * st'.x j e := by
      simp only [st', adAuctionStep, ← hiOpt, ← hiStar, ↓reduceIte]
      by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
      · simp only [hsplit, ↓reduceIte]
        have hne_opt : iOpt ≠ iStar := fun heq ↦ lt_irrefl _ (heq ▸ hsplit)
        have hsum_eq : ∑ j : I, inst.b j e *
              (if some j = iOpt then η else if some j = iStar then 1 - η else 0) =
            η * optBid inst e iOpt + (1 - η) * optBid inst e iStar := by
          have hterm : ∀ j : I, inst.b j e *
                (if some j = iOpt then η else if some j = iStar then 1 - η else 0) =
              (if some j = iOpt then η * inst.b j e else 0) +
              (if some j = iStar then (1 - η) * inst.b j e else 0) := by
            intro j
            by_cases h1 : some j = iOpt
            · simp [h1, hne_opt, mul_comm]
            · by_cases h2 : some j = iStar
              · simp [h2, hne_opt.symm, mul_comm]
              · simp [h1, h2]
          simp only [hterm, Finset.sum_add_distrib]
          congr 1
          · cases iOpt with
            | none => simp [optBid]
            | some i => simp [optBid]
          · cases iStar with
            | none => simp [optBid]
            | some iS => simp [optBid]
        rw [hsum_eq]
        have hnn : 0 ≤ η * optBid inst e iOpt := mul_nonneg hη0.le (optBid_nonneg inst e iOpt)
        linarith
      · simp only [hsplit, ↓reduceIte]
        have hsum_eq : ∑ j : I, inst.b j e * (if some j = iOpt then (1 : ℝ) else 0) =
            optBid inst e iOpt := by
          cases iOpt with
          | none => simp [optBid]
          | some i => simp [optBid]
        rw [hsum_eq]
        have hge : optBid inst e iStar ≤ optBid inst e iOpt := not_lt.mp hsplit
        have hnn : 0 ≤ optBid inst e iStar := optBid_nonneg inst e iStar
        nlinarith
    -- Step dual increase identity: ∑ j, B j * (α' j - α j) + β' e = (C / (C - 1)) * optBid e iOpt
    have hstep_dual : (∑ j : I, inst.B j * st'.α j) - (∑ j : I, inst.B j * st.α j) + st'.β e =
        (C / (C - 1)) * optBid inst e iOpt := by
      simp only [st', adAuctionStep, Function.update_self, ← hiOpt, ← hC]
      cases iOpt with
      | none => simp [optBid]
      | some i =>
        rw [← Finset.sum_sub_distrib]
        have hdiff : ∀ j : I, inst.B j * Function.update st.α i
              (st.α i * (1 + inst.b i e / inst.B i) +
                (inst.b i e / inst.B i) / (C - 1)) j - inst.B j * st.α j =
            if j = i then inst.b i e * st.α i + inst.b i e / (C - 1) else 0 := by
          intro j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, ↓reduceIte]
            have hBi : inst.B j ≠ 0 := (inst.B_pos j).ne'
            field_simp [hBi, hC1_pos.ne']
            ring
          · simp [hj]
        simp only [hdiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, optBid]
        field_simp [hC1_pos.ne']
        ring
    -- Helper set identity for `{e' : Fin n | e'.1 < k + 1}`
    have hfilt_succ : (Finset.univ.filter fun e' : Fin n ↦ e'.1 < k + 1) =
        insert e (Finset.univ.filter fun e' : Fin n ↦ e'.1 < k) := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with heq | hlt
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr hlt
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt hlt
    have he_notMem_filt : e ∉ (Finset.univ.filter fun e' : Fin n ↦ e'.1 < k) := by
      simp [e]
    -- Assemble all 17 invariant fields
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- alpha_nonneg
      exact fun j ↦ (hst.alpha_nonneg j).trans (hα_ge j)
    · -- beta_nonneg
      intro e'
      by_cases he' : e' = e
      · subst he'; exact hβ_e_nonneg
      · simp only [st', adAuctionStep, Function.update_of_ne he']
        exact hst.beta_nonneg e'
    · -- x_nonneg
      intro j e'
      by_cases he' : e' = e
      · subst he'; exact hstep_x_nonneg j
      · simp only [st', adAuctionStep, he', ↓reduceIte]
        exact hst.x_nonneg j e'
    · -- x_item_cap
      intro e'
      by_cases he' : e' = e
      · subst he'; exact hstep_x_sum_le
      · simp only [st', adAuctionStep, he', ↓reduceIte]
        exact hst.x_item_cap e'
    · -- x_zero_ge
      intro j e' hge
      have hne : e' ≠ e := fun heq ↦ by
        have : e'.1 = k := congrArg Fin.val heq
        omega
      simp only [st', adAuctionStep, hne, ↓reduceIte]
      exact hst.x_zero_ge j e' (Nat.le_of_succ_le hge)
    · -- M_lt
      intro j e' hm
      simp only [st', adAuctionStep] at hm
      cases hopt : adAuctionDualBuyer inst st.α e with
      | none =>
        rw [hopt] at hm
        exact Nat.lt_succ_of_lt (hst.M_lt j e' hm)
      | some i =>
        rw [hopt] at hm
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Finset.mem_insert] at hm
          rcases hm with rfl | hm'
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt (hst.M_lt j e' hm')
        · simp only [Function.update_of_ne hj] at hm
          exact Nat.lt_succ_of_lt (hst.M_lt j e' hm)
    · -- N_lt
      intro j e' hn
      simp only [st', adAuctionStep, ← hiOpt, ← hiStar] at hn
      by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
      · simp only [hsplit, ↓reduceIte] at hn
        cases hstar : iStar with
        | none =>
          rw [hstar] at hn
          exact Nat.lt_succ_of_lt (hst.N_lt j e' hn)
        | some iS =>
          rw [hstar] at hn
          by_cases hj : j = iS
          · subst hj
            simp only [Function.update_self, Finset.mem_insert] at hn
            rcases hn with rfl | hn'
            · exact Nat.lt_succ_self k
            · exact Nat.lt_succ_of_lt (hst.N_lt j e' hn')
          · simp only [Function.update_of_ne hj] at hn
            exact Nat.lt_succ_of_lt (hst.N_lt j e' hn)
      · simp only [hsplit, ↓reduceIte] at hn
        exact Nat.lt_succ_of_lt (hst.N_lt j e' hn)
    · -- MN_disjoint
      intro j
      rw [Finset.disjoint_left]
      intro e' hm hn
      have he_notM : e ∉ st.M j := fun h ↦ lt_irrefl k (hst.M_lt j e h)
      have he_notN : e ∉ st.N j := fun h ↦ lt_irrefl k (hst.N_lt j e h)
      by_cases he' : e' = e
      · subst he'
        simp only [st', adAuctionStep, ← hiOpt, ← hiStar] at hm hn
        by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
        · simp only [hsplit, ↓reduceIte] at hn
          have hiOpt_j : iOpt = some j := by
            cases hopt : iOpt with
            | none => rw [hopt] at hm; exact absurd hm he_notM
            | some i =>
              rw [hopt] at hm
              by_cases hj : j = i
              · subst hj; rfl
              · simp only [Function.update_of_ne hj] at hm; exact absurd hm he_notM
          have hiStar_j : iStar = some j := by
            cases hstar : iStar with
            | none => rw [hstar] at hn; exact absurd hn he_notN
            | some iS =>
              rw [hstar] at hn
              by_cases hj : j = iS
              · subst hj; rfl
              · simp only [Function.update_of_ne hj] at hn; exact absurd hn he_notN
          rw [hiOpt_j, hiStar_j] at hsplit
          exact lt_irrefl _ hsplit
        · simp only [hsplit, ↓reduceIte] at hn
          exact he_notN hn
      · have hm_old : e' ∈ st.M j := by
          simp only [st', adAuctionStep, ← hiOpt] at hm
          cases hopt : iOpt with
          | none => rw [hopt] at hm; exact hm
          | some i =>
            rw [hopt] at hm
            by_cases hj : j = i
            · subst hj; simp only [Function.update_self, Finset.mem_insert, he', false_or] at hm
              exact hm
            · simp only [Function.update_of_ne hj] at hm; exact hm
        have hn_old : e' ∈ st.N j := by
          simp only [st', adAuctionStep, ← hiOpt, ← hiStar] at hn
          by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
          · simp only [hsplit, ↓reduceIte] at hn
            cases hstar : iStar with
            | none => rw [hstar] at hn; exact hn
            | some iS =>
              rw [hstar] at hn
              by_cases hj : j = iS
              · subst hj; simp only [Function.update_self, Finset.mem_insert, he', false_or] at hn
                exact hn
              · simp only [Function.update_of_ne hj] at hn; exact hn
          · simp only [hsplit, ↓reduceIte] at hn; exact hn
        exact Finset.disjoint_left.mp (hst.MN_disjoint j) hm_old hn_old
    · -- x_le_one_M
      intro j e' hm
      by_cases he' : e' = e
      · subst he'
        simp only [st', adAuctionStep, ↓reduceIte]
        split_ifs <;> linarith
      · have hm_old : e' ∈ st.M j := by
          simp only [st', adAuctionStep, ← hiOpt] at hm
          cases hopt : iOpt with
          | none => rw [hopt] at hm; exact hm
          | some i =>
            rw [hopt] at hm
            by_cases hj : j = i
            · subst hj; simp only [Function.update_self, Finset.mem_insert, he', false_or] at hm
              exact hm
            · simp only [Function.update_of_ne hj] at hm; exact hm
        simp only [st', adAuctionStep, he', ↓reduceIte]
        exact hst.x_le_one_M j e' hm_old
    · -- x_eq_N
      intro j e' hn
      by_cases he' : e' = e
      · subst he'
        have he_notN : e ∉ st.N j := fun h ↦ lt_irrefl k (hst.N_lt j e h)
        simp only [st', adAuctionStep, ← hiOpt, ← hiStar] at hn
        by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
        · simp only [hsplit, ↓reduceIte] at hn
          have hiStar_j : iStar = some j := by
            cases hstar : iStar with
            | none => rw [hstar] at hn; exact absurd hn he_notN
            | some iS =>
              rw [hstar] at hn
              by_cases hj : j = iS
              · subst hj; rfl
              · simp only [Function.update_of_ne hj] at hn; exact absurd hn he_notN
          have hne_opt : some j ≠ iOpt := fun heq ↦
            lt_irrefl _ (by rw [← heq, hiStar_j] at hsplit; exact hsplit)
          simp only [st', adAuctionStep, ← hiOpt, ← hiStar, ↓reduceIte, hsplit]
          simp [hne_opt, hiStar_j]
        · simp only [hsplit, ↓reduceIte] at hn
          exact absurd hn he_notN
      · have hn_old : e' ∈ st.N j := by
          simp only [st', adAuctionStep, ← hiOpt, ← hiStar] at hn
          by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
          · simp only [hsplit, ↓reduceIte] at hn
            cases hstar : iStar with
            | none => rw [hstar] at hn; exact hn
            | some iS =>
              rw [hstar] at hn
              by_cases hj : j = iS
              · subst hj; simp only [Function.update_self, Finset.mem_insert, he', false_or] at hn
                exact hn
              · simp only [Function.update_of_ne hj] at hn; exact hn
          · simp only [hsplit, ↓reduceIte] at hn; exact hn
        simp only [st', adAuctionStep, he', ↓reduceIte]
        exact hst.x_eq_N j e' hn_old
    · -- x_supp
      intro j e' hne0
      by_cases he' : e' = e
      · subst he'
        simp only [st', adAuctionStep, ← hiOpt, ← hiStar, ↓reduceIte] at hne0 ⊢
        by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
        · simp only [hsplit, ↓reduceIte] at hne0 ⊢
          by_cases h1 : some j = iOpt
          · left
            rw [← h1]
            simp
          · by_cases h2 : some j = iStar
            · right
              rw [← h2]
              simp
            · simp [h1, h2] at hne0
        · simp only [hsplit, ↓reduceIte] at hne0 ⊢
          by_cases h1 : some j = iOpt
          · left
            rw [← h1]
            simp
          · simp [h1] at hne0
      · simp only [st', adAuctionStep, he', ↓reduceIte] at hne0
        rcases hst.x_supp j e' hne0 with hm | hn
        · left
          simp only [st', adAuctionStep, ← hiOpt]
          cases iOpt with
          | none => exact hm
          | some i =>
            by_cases hj : j = i
            · subst hj; simp [hm]
            · simp [Function.update_of_ne hj, hm]
        · right
          simp only [st', adAuctionStep, ← hiOpt, ← hiStar]
          by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
          · simp only [hsplit, ↓reduceIte]
            cases iStar with
            | none => exact hn
            | some iS =>
              by_cases hj : j = iS
              · subst hj; simp [hn]
              · simp [Function.update_of_ne hj, hn]
          · simp only [hsplit, ↓reduceIte]
            exact hn
    · -- N_spec
      intro j e' hn
      by_cases he' : e' = e
      · subst he'
        have he_notN : e ∉ st.N j := fun h ↦ lt_irrefl k (hst.N_lt j e h)
        simp only [st', adAuctionStep, ← hiOpt, ← hiStar] at hn
        by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
        · simp only [hsplit, ↓reduceIte] at hn
          cases hstar : iStar with
          | none => rw [hstar] at hn; exact absurd hn he_notN
          | some iS =>
            rw [hstar] at hn
            by_cases hj : j = iS
            · subst hj; exact adAuctionPredBuyer_spec (hiStar.symm.trans hstar)
            · simp only [Function.update_of_ne hj] at hn; exact absurd hn he_notN
        · simp only [hsplit, ↓reduceIte] at hn; exact absurd hn he_notN
      · have hn_old : e' ∈ st.N j := by
          simp only [st', adAuctionStep, ← hiOpt, ← hiStar] at hn
          by_cases hsplit : optBid inst e iOpt < optBid inst e iStar
          · simp only [hsplit, ↓reduceIte] at hn
            cases hstar : iStar with
            | none => rw [hstar] at hn; exact hn
            | some iS =>
              rw [hstar] at hn
              by_cases hj : j = iS
              · subst hj; simp only [Function.update_self, Finset.mem_insert, he', false_or] at hn
                exact hn
              · simp only [Function.update_of_ne hj] at hn; exact hn
          · simp only [hsplit, ↓reduceIte] at hn; exact hn
        exact hst.N_spec j e' hn_old
    · -- dual_ineq
      intro j e' hlt
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt_k
      · have he' : e' = e := Fin.ext heq
        subst he'
        have hβ_ge : inst.b j e * (1 - st.α j) ≤ st'.β e := by
          simp only [st', adAuctionStep, Function.update_self]
          cases hopt : adAuctionDualBuyer inst st.α e with
          | none => exact adAuctionDualBuyer_spec_none hopt j
          | some i => exact (adAuctionDualBuyer_spec_some hopt).2 j
        have hmono_b : inst.b j e * st.α j ≤ inst.b j e * st'.α j :=
          mul_le_mul_of_nonneg_left (hα_ge j) (inst.b_nonneg j e)
        linarith
      · have hne : e' ≠ e := fun heq ↦ by subst heq; exact lt_irrefl k hlt_k
        have hβ_eq : st'.β e' = st.β e' := by simp [st', adAuctionStep, Function.update_of_ne hne]
        rw [hβ_eq]
        have hmono_b : inst.b j e' * st.α j ≤ inst.b j e' * st'.α j :=
          mul_le_mul_of_nonneg_left (hα_ge j) (inst.b_nonneg j e')
        linarith [hst.dual_ineq j e' hlt_k]
    · -- alpha_lb (Lemma 5, lem:alpha)
      intro j
      simp only [st', adAuctionStep]
      cases hopt : adAuctionDualBuyer inst st.α e with
      | none =>
        exact hst.alpha_lb j
      | some i =>
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          have he_notM : e ∉ st.M j := fun h ↦ lt_irrefl k (hst.M_lt j e h)
          rw [Finset.sum_insert he_notM]
          set S := ∑ e' ∈ st.M j, inst.b j e'
          set y := inst.b j e / inst.B j
          have hy0 : 0 ≤ y := div_nonneg (inst.b_nonneg j e) (inst.B_pos j).le
          have hyR : y ≤ Rmax := hRmax j e
          have h1y_ge : C ^ (y / η) ≤ 1 + y := adAuctionC_rpow_le_one_add hη0 hR hy0 hyR
          have hih := hst.alpha_lb j
          have hstep1 : (1 / (C - 1)) * (C ^ (S / (η * inst.B j)) * (1 + y) - 1) ≤
              st.α j * (1 + y) + y / (C - 1) := by
            have hm : (1 / (C - 1)) * (C ^ (S / (η * inst.B j)) - 1) * (1 + y) ≤
                st.α j * (1 + y) :=
              mul_le_mul_of_nonneg_right hih (by linarith)
            have halg : (1 / (C - 1)) * (C ^ (S / (η * inst.B j)) * (1 + y) - 1) =
                (1 / (C - 1)) * (C ^ (S / (η * inst.B j)) - 1) * (1 + y) + y / (C - 1) := by
              field_simp [hC1_pos.ne']
              ring
            linarith
          have hexp_eq : (inst.b j e + S) / (η * inst.B j) = S / (η * inst.B j) + y / η := by
            simp only [y]
            have hBi : inst.B j ≠ 0 := (inst.B_pos j).ne'
            field_simp [hη0.ne', hBi]
            ring
          rw [hexp_eq, Real.rpow_add hC_pos]
          have hstep2 : (1 / (C - 1)) * (C ^ (S / (η * inst.B j)) * C ^ (y / η) - 1) ≤
              (1 / (C - 1)) * (C ^ (S / (η * inst.B j)) * (1 + y) - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine sub_le_sub_right ?_ 1
            exact mul_le_mul_of_nonneg_left h1y_ge (Real.rpow_pos_of_pos hC_pos _).le
          exact hstep2.trans hstep1
        · simp only [Function.update_of_ne hj]
          exact hst.alpha_lb j
    · -- sum_M_le (key bound of Lemma 6)
      intro j
      simp only [st', adAuctionStep]
      cases hopt : adAuctionDualBuyer inst st.α e with
      | none => exact hst.sum_M_le j
      | some i =>
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          have he_notM : e ∉ st.M j := fun h ↦ lt_irrefl k (hst.M_lt j e h)
          rw [Finset.sum_insert he_notM]
          have hpos_margin := (adAuctionDualBuyer_spec_some hopt).1
          have hα_lt_one : st.α j < 1 := by
            by_contra hge
            have h1 : 1 - st.α j ≤ 0 := by linarith [not_lt.mp hge]
            have h2 : inst.b j e * (1 - st.α j) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (inst.b_nonneg j e) h1
            linarith
          have hlb := hst.alpha_lb j
          have hrpow_lt : C ^ ((∑ e' ∈ st.M j, inst.b j e') / (η * inst.B j)) < C ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            have hlt1 : (1 / (C - 1)) *
                (C ^ ((∑ e' ∈ st.M j, inst.b j e') / (η * inst.B j)) - 1) < 1 :=
              lt_of_le_of_lt hlb hα_lt_one
            have hmul := mul_lt_mul_of_pos_left hlt1 hC1_pos
            have hcancel : (C - 1) * ((1 / (C - 1)) *
                (C ^ ((∑ e' ∈ st.M j, inst.b j e') / (η * inst.B j)) - 1)) =
                C ^ ((∑ e' ∈ st.M j, inst.b j e') / (η * inst.B j)) - 1 := by
              field_simp [hC1_pos.ne']
            linarith
          have hdiv_lt : (∑ e' ∈ st.M j, inst.b j e') / (η * inst.B j) < 1 :=
            (Real.rpow_lt_rpow_left_iff hC_gt).mp hrpow_lt
          have hS_lt : ∑ e' ∈ st.M j, inst.b j e' < η * inst.B j :=
            (div_lt_one (mul_pos hη0 (inst.B_pos j))).mp hdiv_lt
          have hb_le : inst.b j e ≤ Rmax * inst.B j :=
            (div_le_iff₀ (inst.B_pos j)).mp (hRmax j e)
          linarith
        · simp only [Function.update_of_ne hj]
          exact hst.sum_M_le j
    · -- primal_dual
      rw [hfilt_succ, Finset.sum_insert he_notMem_filt, Finset.sum_insert he_notMem_filt]
      have hβ_prev : ∑ e' ∈ Finset.univ.filter (fun e' : Fin n ↦ e'.1 < k), st'.β e' =
          ∑ e' ∈ Finset.univ.filter (fun e' : Fin n ↦ e'.1 < k), st.β e' := by
        refine Finset.sum_congr rfl fun e' he' ↦ ?_
        have hne : e' ≠ e := fun heq ↦ by subst heq; exact lt_irrefl k (Finset.mem_filter.mp he').2
        simp [st', adAuctionStep, Function.update_of_ne hne]
      have hx_prev : ∑ e' ∈ Finset.univ.filter (fun e' : Fin n ↦ e'.1 < k),
            ∑ i : I, inst.b i e' * st'.x i e' =
          ∑ e' ∈ Finset.univ.filter (fun e' : Fin n ↦ e'.1 < k),
            ∑ i : I, inst.b i e' * st.x i e' := by
        refine Finset.sum_congr rfl fun e' he' ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : e' ≠ e := fun heq ↦ by subst heq; exact lt_irrefl k (Finset.mem_filter.mp he').2
        simp [st', adAuctionStep, hne]
      rw [hβ_prev, hx_prev]
      have hstep_pd : (1 - 1 / C) * ((∑ j : I, inst.B j * st'.α j) -
            (∑ j : I, inst.B j * st.α j) + st'.β e) = optBid inst e iOpt := by
        rw [hstep_dual]
        field_simp [hC_pos.ne', hC1_pos.ne']
      have hih_pd := hst.primal_dual
      linarith [hstep_rev_opt]
    · -- consistent
      intro hfeas
      rw [hfilt_succ, Finset.sum_insert he_notMem_filt, Finset.sum_insert he_notMem_filt]
      have hx_prev : ∑ e' ∈ Finset.univ.filter (fun e' : Fin n ↦ e'.1 < k),
            ∑ i : I, inst.b i e' * st'.x i e' =
          ∑ e' ∈ Finset.univ.filter (fun e' : Fin n ↦ e'.1 < k),
            ∑ i : I, inst.b i e' * st.x i e' := by
        refine Finset.sum_congr rfl fun e' he' ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : e' ≠ e := fun heq ↦ by subst heq; exact lt_irrefl k (Finset.mem_filter.mp he').2
        simp [st', adAuctionStep, hne]
      rw [hx_prev]
      have hpref := adAuctionPredPrefixFeasible_of_feasible hfeas e
      have hpred_eq : ∑ i : I, inst.b i e * inst.predVec i e = optBid inst e iStar := by
        cases hstar : adAuctionPredBuyer inst e with
        | none =>
          simp only [iStar, hstar, optBid]
          exact adAuctionPredBuyer_none_bid_sum hpref hstar
        | some iS =>
          simp only [iStar, hstar, optBid]
          have hiS : inst.xPred iS e = true := (adAuctionPredBuyer_spec hstar).2
          rw [Finset.sum_eq_single iS]
          · simp [AdAuctionInstance.predVec_of_true hiS]
          · intro j _ hne
            cases hj : inst.xPred j e
            · simp [AdAuctionInstance.predVec_of_false hj]
            · exfalso
              have hjs := adAuctionPredBuyer_eq_some_of_true hpref hj
              rw [hstar] at hjs
              exact hne (Option.some.inj hjs).symm
          · intro habs; exact absurd (Finset.mem_univ iS) habs
      rw [hpred_eq]
      have hih_con := hst.consistent hfeas
      linarith [hstep_rev_pred]

/-- **Lemma 5** (`lem:alpha`, `main.tex:946-996`): at every step `k ≤ n` and for every buyer `i`,
`α_i ≥ (1 / (C - 1)) * (C^{(∑_{e ∈ M(i)} b_{i,e}) / (η B_i)} - 1)`. -/
theorem adAuction_alpha_lower_bound {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) {η Rmax : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 0 < Rmax)
    (hRmax : ∀ i e, inst.b i e / inst.B i ≤ Rmax)
    {k : ℕ} (hk : k ≤ n) (i : I) :
    (1 / (adAuctionC η Rmax - 1)) *
      (adAuctionC η Rmax ^
        ((∑ e ∈ (adAuctionState inst η Rmax k).M i, inst.b i e) / (η * inst.B i)) - 1) ≤
      (adAuctionState inst η Rmax k).α i :=
  (adAuctionState_inv inst hη0 hη1 hR hRmax k hk).alpha_lb i

/-- **Lemma 6** (`lem:ad-auctions-primal-feasibility`, `main.tex:999-1022`): the primal allocation
constructed by Algorithm 2 is feasible up to a budget factor `(1 + R_max)`. -/
theorem adAuction_primal_feasible_approx {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) {η Rmax : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 0 < Rmax)
    (hRmax : ∀ i e, inst.b i e / inst.B i ≤ Rmax) :
    IsAdAuctionApproxPrimalFeasible inst.B inst.b (adAuctionRun inst η Rmax).x (1 + Rmax) := by
  have hinv := adAuctionState_inv inst hη0 hη1 hR hRmax n le_rfl
  change IsAdAuctionApproxPrimalFeasible inst.B inst.b (adAuctionState inst η Rmax n).x (1 + Rmax)
  set st := adAuctionState inst η Rmax n
  refine ⟨hinv.x_nonneg, hinv.x_item_cap, fun i ↦ ?_⟩
  have hsub : Finset.univ.filter (fun e : Fin n ↦ st.x i e ≠ 0) ⊆ st.M i ∪ st.N i := by
    intro e he
    rw [Finset.mem_union]
    exact hinv.x_supp i e (Finset.mem_filter.mp he).2
  have hsum_split : ∑ e : Fin n, inst.b i e * st.x i e =
      (∑ e ∈ st.M i, inst.b i e * st.x i e) + ∑ e ∈ st.N i, inst.b i e * st.x i e := by
    rw [← Finset.sum_union (hinv.MN_disjoint i)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ henot ↦ ?_
    have hx0 : st.x i e = 0 := by
      by_contra hne
      exact henot (Finset.mem_union.mpr (hinv.x_supp i e hne))
    simp [hx0]
  have hM_bound : ∑ e ∈ st.M i, inst.b i e * st.x i e ≤ (η + Rmax) * inst.B i := by
    calc ∑ e ∈ st.M i, inst.b i e * st.x i e
        ≤ ∑ e ∈ st.M i, inst.b i e * 1 := Finset.sum_le_sum fun e he ↦
            mul_le_mul_of_nonneg_left (hinv.x_le_one_M i e he) (inst.b_nonneg i e)
      _ = ∑ e ∈ st.M i, inst.b i e := by simp
      _ ≤ (η + Rmax) * inst.B i := hinv.sum_M_le i
  have hN_bound : ∑ e ∈ st.N i, inst.b i e * st.x i e ≤ (1 - η) * inst.B i := by
    have hN_eq : ∑ e ∈ st.N i, inst.b i e * st.x i e =
        (1 - η) * ∑ e ∈ st.N i, inst.b i e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ by rw [hinv.x_eq_N i e he, mul_comm]
    rw [hN_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    by_cases hne : (st.N i).Nonempty
    · let emax := (st.N i).max' hne
      have hemax_mem : emax ∈ st.N i := Finset.max'_mem (st.N i) hne
      have hpref := (hinv.N_spec i emax hemax_mem).1
      calc ∑ e ∈ st.N i, inst.b i e
          = ∑ e ∈ st.N i, inst.b i e * inst.predVec i e := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              rw [AdAuctionInstance.predVec_of_true (hinv.N_spec i e he).2, mul_one]
        _ ≤ ∑ e ∈ Finset.univ.filter (fun e' : Fin n ↦ e'.1 ≤ emax.1),
              inst.b i e * inst.predVec i e := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦
                mul_nonneg (inst.b_nonneg i e) (inst.predVec_nonneg i e)
              intro e he
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.le_max' (st.N i) e he⟩
        _ ≤ inst.B i := hpref.budget_cap i
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact (inst.B_pos i).le
  linarith

/-- Corollary of **Lemma 6**: scaling Algorithm 2's allocation by `1 / (1 + R_max)` yields a
strictly primal-feasible solution. -/
theorem adAuction_scaled_primal_feasible {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) {η Rmax : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 0 < Rmax)
    (hRmax : ∀ i e, inst.b i e / inst.B i ≤ Rmax) :
    IsAdAuctionPrimalFeasible inst.B inst.b (adAuctionScaledX inst η Rmax) := by
  have happrox := adAuction_primal_feasible_approx inst hη0 hη1 hR hRmax
  have h1R_pos : 0 < 1 + Rmax := by linarith
  refine ⟨fun i e ↦ div_nonneg (happrox.x_nonneg i e) h1R_pos.le, fun e ↦ ?_, fun i ↦ ?_⟩
  · simp only [adAuctionScaledX, ← Finset.sum_div]
    rw [div_le_one h1R_pos]
    exact (happrox.item_cap e).trans (by linarith)
  · have hsum : ∑ e : Fin n, inst.b i e * adAuctionScaledX inst η Rmax i e =
        (∑ e : Fin n, inst.b i e * (adAuctionRun inst η Rmax).x i e) / (1 + Rmax) := by
      simp only [adAuctionScaledX, ← mul_div_assoc, ← Finset.sum_div]
    rw [hsum, div_le_iff₀ h1R_pos, mul_comm]
    exact happrox.budget_cap i

/-- Dual feasibility of Algorithm 2's final dual solution `(α, β)` (`main.tex:897-898, 926`). -/
theorem adAuction_dual_feasible {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) {η Rmax : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 0 < Rmax)
    (hRmax : ∀ i e, inst.b i e / inst.B i ≤ Rmax) :
    IsAdAuctionDualFeasible inst.b (adAuctionRun inst η Rmax).α (adAuctionRun inst η Rmax).β := by
  have hinv := adAuctionState_inv inst hη0 hη1 hR hRmax n le_rfl
  exact ⟨hinv.alpha_nonneg, hinv.beta_nonneg, fun i e ↦ hinv.dual_ineq i e e.2⟩

/-- **Theorem 2 (Consistency — unscaled Algorithm 2)** (`main.tex:1024-1027, 1057-1058`):
Algorithm 2's unscaled `(1 + R_max)`-feasible output is `(1 - η)`-consistent. -/
theorem adAuction_unscaled_consistent {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) {η Rmax : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 0 < Rmax)
    (hRmax : ∀ i e, inst.b i e / inst.B i ≤ Rmax) :
    (1 - η) * inst.predObj ≤ adAuctionPrimalObj inst.b (adAuctionRun inst η Rmax).x := by
  have hinv := adAuctionState_inv inst hη0 hη1 hR hRmax n le_rfl
  unfold AdAuctionInstance.predObj
  by_cases hfeas : IsAdAuctionPrimalFeasible inst.B inst.b inst.predVec
  · simp only [hfeas, ↓reduceIte]
    have hfilt : (Finset.univ.filter fun e : Fin n ↦ e.1 < n) = Finset.univ := by
      ext e; simp
    have hcon := hinv.consistent hfeas
    rw [hfilt] at hcon
    exact hcon
  · simp only [hfeas, ↓reduceIte, mul_zero]
    exact Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (inst.b_nonneg i e) (hinv.x_nonneg i e)

/-- **Theorem 2 (Robustness — unscaled Algorithm 2)** (`main.tex:1024-1055`):
Algorithm 2's unscaled `(1 + R_max)`-feasible output achieves revenue at least
`(1 - 1 / C) * O(I)`. -/
theorem adAuction_unscaled_robust {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) {η Rmax : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 0 < Rmax)
    (hRmax : ∀ i e, inst.b i e / inst.B i ≤ Rmax)
    {xOpt : I → Fin n → ℝ} (hOpt : IsAdAuctionPrimalFeasible inst.B inst.b xOpt) :
    (1 - 1 / adAuctionC η Rmax) * adAuctionPrimalObj inst.b xOpt ≤
      adAuctionPrimalObj inst.b (adAuctionRun inst η Rmax).x := by
  have hinv := adAuctionState_inv inst hη0 hη1 hR hRmax n le_rfl
  have hdual := adAuction_dual_feasible inst hη0 hη1 hR hRmax
  have hweak := adAuction_weak_duality hOpt hdual
  have hC_gt : 1 < adAuctionC η Rmax := adAuctionC_gt_one hη0 hR
  have hfac_nn : 0 ≤ 1 - 1 / adAuctionC η Rmax := by
    have : 1 / adAuctionC η Rmax ≤ 1 := (div_le_one (zero_lt_one.trans hC_gt)).mpr hC_gt.le
    linarith
  have hfilt : (Finset.univ.filter fun e : Fin n ↦ e.1 < n) = Finset.univ := by
    ext e; simp
  have hpd := hinv.primal_dual
  rw [hfilt] at hpd
  exact (mul_le_mul_of_nonneg_left hweak hfac_nn).trans hpd

/-- **Theorem 2 (Robustness — scaled strictly-feasible Algorithm 2)** (`main.tex:1025, 1054-1055`):
the strictly primal-feasible scaled allocation `x / (1 + R_max)` is
`(1 - 1 / C) / (1 + R_max)`-robust. -/
theorem adAuction_scaled_robust {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) {η Rmax : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 0 < Rmax)
    (hRmax : ∀ i e, inst.b i e / inst.B i ≤ Rmax)
    {xOpt : I → Fin n → ℝ} (hOpt : IsAdAuctionPrimalFeasible inst.B inst.b xOpt) :
    ((1 - 1 / adAuctionC η Rmax) / (1 + Rmax)) * adAuctionPrimalObj inst.b xOpt ≤
      adAuctionPrimalObj inst.b (adAuctionScaledX inst η Rmax) := by
  have h1R_pos : 0 < 1 + Rmax := by linarith
  have hobj : adAuctionPrimalObj inst.b (adAuctionScaledX inst η Rmax) =
      adAuctionPrimalObj inst.b (adAuctionRun inst η Rmax).x / (1 + Rmax) := by
    simp only [adAuctionPrimalObj, adAuctionScaledX, ← mul_div_assoc, ← Finset.sum_div]
  rw [hobj, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (adAuction_unscaled_robust inst hη0 hη1 hR hRmax hOpt) h1R_pos.le

/-- **Theorem 2 (Consistency — scaled strictly-feasible Algorithm 2)**: the strictly
primal-feasible scaled allocation `x / (1 + R_max)` is `(1 - η) / (1 + R_max)`-consistent
(approaching `1 - η` as `R_max → 0⁺`). -/
theorem adAuction_scaled_consistent {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst : AdAuctionInstance I n) {η Rmax : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 0 < Rmax)
    (hRmax : ∀ i e, inst.b i e / inst.B i ≤ Rmax) :
    ((1 - η) / (1 + Rmax)) * inst.predObj ≤
      adAuctionPrimalObj inst.b (adAuctionScaledX inst η Rmax) := by
  have h1R_pos : 0 < 1 + Rmax := by linarith
  have hobj : adAuctionPrimalObj inst.b (adAuctionScaledX inst η Rmax) =
      adAuctionPrimalObj inst.b (adAuctionRun inst η Rmax).x / (1 + Rmax) := by
    simp only [adAuctionPrimalObj, adAuctionScaledX, ← mul_div_assoc, ← Finset.sum_div]
  rw [hobj, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (adAuction_unscaled_consistent inst hη0 hη1 hR hRmax) h1R_pos.le

/-- **Theorem 2 (Asymptotic robustness limit)** (`main.tex:1026`): as `R_max → 0⁺`,
`(1 - 1 / C) / (1 + R_max) → 1 - e^{-η}`. -/
theorem adAuction_robustness_tendsto (η : ℝ) :
    Filter.Tendsto (fun R : ℝ ↦ (1 - 1 / adAuctionC η R) / (1 + R))
      (𝓝[>] 0) (𝓝 (1 - Real.exp (-η))) := by
  have hderiv : HasDerivAt (fun R : ℝ ↦ Real.log (1 + R)) 1 0 := by
    have hlin : HasDerivAt (fun R : ℝ ↦ 1 + R) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id 0)
    have hlog : HasDerivAt Real.log (1 : ℝ)⁻¹ (1 + 0) := by
      simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
    have hcomp : HasDerivAt (Real.log ∘ fun R : ℝ ↦ 1 + R) ((1 : ℝ)⁻¹ * 1) 0 := hlog.comp 0 hlin
    simpa only [Function.comp_def, inv_one, mul_one] using hcomp
  have hslope : Filter.Tendsto (fun R : ℝ ↦ Real.log (1 + R) / R) (𝓝[>] 0) (𝓝 1) := by
    have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono (0 : ℝ) fun (x : ℝ) (hx : (0 : ℝ) < x) ↦ ne_of_gt hx
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left hmono
    refine ht.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun R _ ↦ ?_)
    simp [div_eq_inv_mul]
  have hexp_arg : Filter.Tendsto (fun R : ℝ ↦ Real.log (1 + R) * (η / R)) (𝓝[>] 0) (𝓝 η) := by
    have hm := hslope.const_mul η
    rw [mul_one] at hm
    refine hm.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun R _ ↦ ?_)
    ring
  have hC_lim : Filter.Tendsto (fun R : ℝ ↦ adAuctionC η R) (𝓝[>] 0) (𝓝 (Real.exp η)) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun R (hR : 0 < R) ↦ ?_)
    change Real.exp (Real.log (1 + R) * (η / R)) = adAuctionC η R
    unfold adAuctionC
    rw [Real.rpow_def_of_pos (by linarith)]
  have hnum : Filter.Tendsto (fun R : ℝ ↦ 1 - 1 / adAuctionC η R) (𝓝[>] 0)
      (𝓝 (1 - Real.exp (-η))) := by
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hC_lim (Real.exp_ne_zero η)
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rwa [one_div, ← Real.exp_neg] at hsub
  have hden : Filter.Tendsto (fun R : ℝ ↦ 1 + R) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Filter.Tendsto (fun R : ℝ ↦ R) (𝓝[>] 0) (𝓝 0) :=
      continuousWithinAt_id.tendsto
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hq := hnum.div hden one_ne_zero
  rw [div_one] at hq
  exact hq.congr fun _ ↦ rfl

/-- Asymptotic consistency limit for the strictly feasible scaled allocation:
`(1 - η) / (1 + R_max) → 1 - η` as `R_max → 0⁺`. -/
theorem adAuction_scaled_consistency_tendsto (η : ℝ) :
    Filter.Tendsto (fun R : ℝ ↦ (1 - η) / (1 + R)) (𝓝[>] 0) (𝓝 (1 - η)) := by
  have hden : Filter.Tendsto (fun R : ℝ ↦ 1 + R) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Filter.Tendsto (fun R : ℝ ↦ R) (𝓝[>] 0) (𝓝 0) :=
      continuousWithinAt_id.tendsto
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hq := (tendsto_const_nhds (x := 1 - η)).div hden one_ne_zero
  rw [div_one] at hq
  exact hq.congr fun _ ↦ rfl

/-- Sharpness witness for `## Formalization Notes`: after scaling Algorithm 2's output by
`1 / (1 + R_max)` for strict feasibility, exact `(1 - η)`-consistency can fail when `R_max > 0`
and `η` is small (`B = 1`, `b = 1/2`, `R_max = 1/2`, `η = 1/10`, `x^pred = 1` gives scaled
revenue `1/3 < 9/20 = (1 - 1/10) * P(I)`). -/
theorem adAuction_scaled_not_strictly_consistent_witness :
    ∃ (inst : AdAuctionInstance (Fin 1) 1),
      (∀ i e, inst.b i e / inst.B i ≤ (1 / 2 : ℝ)) ∧
      adAuctionRmax inst = 1 / 2 ∧
      IsAdAuctionPrimalFeasible inst.B inst.b inst.predVec ∧
      adAuctionPrimalObj inst.b (adAuctionScaledX inst (1 / 10) (1 / 2)) <
        (1 - 1 / 10 : ℝ) * inst.predObj := by
  let inst : AdAuctionInstance (Fin 1) 1 :=
    ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ _ ↦ 1 / 2, fun _ _ ↦ by norm_num, fun _ _ ↦ true⟩
  have hRle : ∀ i e, inst.b i e / inst.B i ≤ (1 / 2 : ℝ) := fun _ _ ↦ by norm_num [inst]
  have hRmax : adAuctionRmax inst = 1 / 2 := by
    refine le_antisymm ?_ (by simpa [inst] using div_le_adAuctionRmax inst 0 0)
    unfold adAuctionRmax
    have hne : (Finset.univ : Finset (Fin 1 × Fin 1)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.sup'_le hne _ fun p _ ↦ by norm_num [inst]
  have hfeas : IsAdAuctionPrimalFeasible inst.B inst.b inst.predVec := by
    refine ⟨inst.predVec_nonneg, fun e ↦ ?_, fun i ↦ ?_⟩
    · rw [Fin.sum_univ_one, AdAuctionInstance.predVec_of_true (inst := inst) (i := 0) (e := e) rfl]
    · rw [Fin.sum_univ_one, AdAuctionInstance.predVec_of_true (inst := inst) (i := i) (e := 0) rfl]
      norm_num [inst]
  have hpredObj : inst.predObj = 1 / 2 := by
    unfold AdAuctionInstance.predObj
    simp only [hfeas, ↓reduceIte, adAuctionPrimalObj, Fin.sum_univ_one,
      AdAuctionInstance.predVec_of_true (inst := inst) (i := 0) (e := 0) rfl]
    norm_num [inst]
  have hdual0 : adAuctionDualBuyer inst 0 0 = some 0 := by
    unfold adAuctionDualBuyer
    have hI : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    rw [dite_eq_left_of_eq_true (eq_true hI)]
    dsimp only
    set hmax := Finset.exists_max_image Finset.univ (fun i : Fin 1 ↦ inst.b i 0 * (1 - 0)) hI
    have heq : Classical.choose hmax = 0 := Subsingleton.elim _ _
    rw [heq]
    have hpos : (0 : ℝ) < inst.b 0 0 * (1 - (0 : Fin 1 → ℝ) 0) := by norm_num [inst]
    simp only [hpos, ↓reduceIte]
  have hpred0 : adAuctionPredBuyer inst 0 = some 0 :=
    adAuctionPredBuyer_eq_some_of_true (adAuctionPredPrefixFeasible_of_feasible hfeas 0) rfl
  have hx00 : (adAuctionRun inst (1 / 10) (1 / 2)).x 0 0 = 1 := by
    change (adAuctionStep inst (1 / 10) (1 / 2) ⟨fun _ _ ↦ 0, 0, 0, fun _ ↦ ∅, fun _ ↦ ∅⟩ 0).x 0 0 =
      1
    simp only [adAuctionStep, ↓reduceIte, hdual0, hpred0, lt_self_iff_false]
  refine ⟨inst, hRle, hRmax, hfeas, ?_⟩
  rw [hpredObj]
  simp only [adAuctionPrimalObj, adAuctionScaledX, Fin.sum_univ_one, hx00]
  norm_num [inst]

/-- Joint non-vacuity witness for Section 3 (Lemma 5, Lemma 6, and Theorem 2) on a non-degenerate
2-buyer, 2-item ad-auction instance. -/
theorem adAuction_nonvacuous :
    ∃ (inst : AdAuctionInstance (Fin 2) 2),
      0 < adAuctionRmax inst ∧
      IsAdAuctionPrimalFeasible inst.B inst.b inst.predVec ∧
      0 < inst.predObj ∧
      IsAdAuctionPrimalFeasible inst.B inst.b (adAuctionScaledX inst (1 / 2) (adAuctionRmax inst)) ∧
      IsAdAuctionDualFeasible inst.b (adAuctionRun inst (1 / 2) (adAuctionRmax inst)).α
        (adAuctionRun inst (1 / 2) (adAuctionRmax inst)).β := by
  let B : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else 20
  let b : Fin 2 → Fin 2 → ℝ := fun i e ↦ if i = e then 2 else 1
  let xPred : Fin 2 → Fin 2 → Bool := fun i e ↦ decide (i = e)
  let inst : AdAuctionInstance (Fin 2) 2 :=
    ⟨B, fun i ↦ by fin_cases i <;> norm_num [B],
      b, fun i e ↦ by fin_cases i <;> fin_cases e <;> norm_num [b], xPred⟩
  have hRpos : 0 < adAuctionRmax inst :=
    adAuctionRmax_pos_of_exists inst ⟨0, 0, by norm_num [inst, b]⟩
  have hRmax : ∀ i e, inst.b i e / inst.B i ≤ adAuctionRmax inst := div_le_adAuctionRmax inst
  have hfeas : IsAdAuctionPrimalFeasible inst.B inst.b inst.predVec := by
    refine ⟨inst.predVec_nonneg, fun e ↦ ?_, fun i ↦ ?_⟩
    · fin_cases e <;>
        (rw [Fin.sum_univ_two]; simp [AdAuctionInstance.predVec, inst, xPred])
    · fin_cases i <;>
        (rw [Fin.sum_univ_two]; norm_num [AdAuctionInstance.predVec, inst, B, b, xPred])
  have hpred_pos : 0 < inst.predObj := by
    unfold AdAuctionInstance.predObj
    simp only [hfeas, ↓reduceIte, adAuctionPrimalObj, Fin.sum_univ_two]
    norm_num [AdAuctionInstance.predVec, inst, b, xPred]
  exact ⟨inst, hRpos, hfeas, hpred_pos,
    adAuction_scaled_primal_feasible inst (by norm_num) (by norm_num) hRpos hRmax,
    adAuction_dual_feasible inst (by norm_num) (by norm_num) hRpos hRmax⟩

end Section3Proofs

end Papers.arxiv_2110_00391
