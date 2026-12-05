module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuguang Gao, Khaled Alshehri, John R.
   Birge, "On Efficient Aggregation of Distributed Energy Resources", arXiv:2103.14254,
   https://arxiv.org/abs/2103.14254. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14254.Assumptions
public import Papers.arxiv_2103_14254.DirectModel
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Proposed Efficient Aggregation Model

Formalizes the two-part pricing aggregation model, Stackelberg equilibrium, social-welfare
efficiency equivalence, and competitive equilibrium analysis from Section III and the Appendix of
*On Efficient Aggregation of Distributed Energy Resources* (`arXiv:2103.14254`,
`efficient_model.tex`, `appendix.tex`), building on
`Papers.arxiv_2103_14254.Assumptions` and `Papers.arxiv_2103_14254.DirectModel`:

1. **Prosumer problem (``, ``)**:
   `aggProsumerPayoff`, `IsAggProsumerFeasible`, `aggProsumerFeasibleSet`, `aggProsumerOptX`,
   `aggProsumerOptD`, `isMaxOn_aggProsumerOpt`, `aggProsumerBestResponse`,
   `isMaxOn_aggProsumerBestResponse`, `aggProsumerBestResponse_eq_opt`, and
   `eq_zero_of_isMaxOn_aggProsumerPayoff_of_p_zero`.
2. **Aggregator problem (``, ``, ``)**:
   `aggregatorAgentProfit`, `aggregatorTotalProfit`, `aggregatorOptimalP`,
   `aggregatorAgentProfit_le_of_bestResponse`, `aggregatorOptimalP_pos_of_lt`,
   `aggOptimal_isMax`, `aggProfit_eq_zero_of_le`, and `aggProfit_le_zero_of_le`.
3. **Stackelberg game (`Definition 1`, ``)**:
   `IsStackelbergEquilibrium` and `stackelbergEquilibrium_of_pos`.
4. **ISO economic dispatch under aggregation (``, ``,
   ``, ``, ``, ``)**:
   `IsAggDispatchFeasible`, `prosumerSurplusAgg`, `aggregatorSurplusAgg`, `socialWelfareA`,
   `surplus_sum_eq_socialWelfareA`, `socialWelfareA_eq_socialWelfareB`, `IsAggDispatchOpt`,
   `isAggDispatchOpt_posPart_negPart_of_isDirectDispatchOpt`,
   `isDirectDispatchOpt_of_isAggDispatchOpt`, `exists_isAggDispatchOpt_and_eff`,
   `IsAggDispatchKKT`, `isAggDispatchKKT_of_isDirectDispatchKKT`,
   `aggCompetitiveEquilibrium_of_lam_pos`, and `aggCompetitiveEquilibrium_of_uncongested`.

## Main declarations

- `Papers.arxiv_2103_14254.aggProsumerPayoff`,
  `Papers.arxiv_2103_14254.IsAggProsumerFeasible`,
  `Papers.arxiv_2103_14254.aggProsumerFeasibleSet`,
  `Papers.arxiv_2103_14254.aggProsumerOptX`, `Papers.arxiv_2103_14254.aggProsumerOptD`,
  `Papers.arxiv_2103_14254.isMaxOn_aggProsumerOpt`,
  `Papers.arxiv_2103_14254.aggProsumerBestResponse`,
  `Papers.arxiv_2103_14254.isMaxOn_aggProsumerBestResponse`
- `Papers.arxiv_2103_14254.aggregatorAgentProfit`,
  `Papers.arxiv_2103_14254.aggregatorTotalProfit`,
  `Papers.arxiv_2103_14254.aggregatorOptimalP`,
  `Papers.arxiv_2103_14254.aggOptimal_isMax`,
  `Papers.arxiv_2103_14254.IsStackelbergEquilibrium`,
  `Papers.arxiv_2103_14254.stackelbergEquilibrium_of_pos`
- `Papers.arxiv_2103_14254.IsAggDispatchFeasible`,
  `Papers.arxiv_2103_14254.prosumerSurplusAgg`,
  `Papers.arxiv_2103_14254.aggregatorSurplusAgg`,
  `Papers.arxiv_2103_14254.socialWelfareA`,
  `Papers.arxiv_2103_14254.IsAggDispatchOpt`,
  `Papers.arxiv_2103_14254.exists_isAggDispatchOpt_and_eff`,
  `Papers.arxiv_2103_14254.IsAggDispatchKKT`,
  `Papers.arxiv_2103_14254.isAggDispatchKKT_of_isDirectDispatchKKT`,
  `Papers.arxiv_2103_14254.aggCompetitiveEquilibrium_of_lam_pos`,
  `Papers.arxiv_2103_14254.aggCompetitiveEquilibrium_of_uncongested`

## Source correspondence

- ``, ``: `aggProsumerPayoff`, `IsAggProsumerFeasible`,
  `aggProsumerOptX`, `aggProsumerOptD`, `isMaxOn_aggProsumerOpt`, `aggProsumerBestResponse`,
  `isMaxOn_aggProsumerBestResponse`
- ``, ``, ``: `aggregatorAgentProfit`,
  `aggregatorTotalProfit`, `aggregatorOptimalP`, `aggOptimal_isMax`, `aggProfit_eq_zero_of_le`,
  `aggProfit_le_zero_of_le`
- `Definition 1`, ``: `IsStackelbergEquilibrium`, `stackelbergEquilibrium_of_pos`
- ``, ``, ``, ``, ``:
  `IsAggDispatchFeasible`, `prosumerSurplusAgg`, `aggregatorSurplusAgg`, `socialWelfareA`,
  `surplus_sum_eq_socialWelfareA`, `IsAggDispatchOpt`, `exists_isAggDispatchOpt_and_eff`
- ``: `IsAggDispatchKKT`, `isAggDispatchKKT_of_isDirectDispatchKKT`,
  `aggCompetitiveEquilibrium_of_lam_pos`, `aggCompetitiveEquilibrium_of_uncongested`

## Formalization Notes

See `Papers/arxiv_2103_14254/DirectModel.lean` for the network-congestion issue on nodal
multipliers. On the single-agent side: at `p = 0` (`p ≤ 0`), no interior root `z₂ ∈ (0, Z)` of
`deriv u z₂ = p` exists and every prosumer maximizer satisfies `x = 0`; for `z₁ ≥ C` and `p > lam`
with small `P` and `C > 0`, bounded demand allows strictly negative aggregator profit (still `≤ 0`
and bounded below, rather than `-∞`), while restricting to `0 ≤ p ≤ lam` yields zero profit. In
`appendix.tex` (proof of `lem:aggopt`), the final display prints `u^i_j(C^i_j - z_1)` instead of
`u^i_j(z_1)` from `efficient_model.tex`.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators

namespace Papers.arxiv_2103_14254

/-! ### 1. Prosumer Problem under Two-Part Pricing -/

section AggProsumer

/-- Prosumer payoff under two-part pricing `(P, p)` and wholesale price `lam`. -/
noncomputable def aggProsumerPayoff (C P p lam : ℝ) (u : ℝ → ℝ) (x d : ℝ) : ℝ :=
  if 0 < x then p * x - P + u (d + C - x) - lam * d else u (d + C) - lam * d

theorem aggProsumerPayoff_def (C P p lam : ℝ) (u : ℝ → ℝ) (x d : ℝ) :
    aggProsumerPayoff C P p lam u x d =
      if 0 < x then p * x - P + u (d + C - x) - lam * d else u (d + C) - lam * d := rfl

@[simp, grind =]
theorem aggProsumerPayoff_pos (C P p lam : ℝ) (u : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (d : ℝ) :
    aggProsumerPayoff C P p lam u x d = p * x - P + u (d + C - x) - lam * d := by
  rw [aggProsumerPayoff_def, ite_eq_left hx]

@[simp, grind =]
theorem aggProsumerPayoff_zero (C P p lam : ℝ) (u : ℝ → ℝ) (d : ℝ) :
    aggProsumerPayoff C P p lam u 0 d = u (d + C) - lam * d := by
  rw [aggProsumerPayoff_def, ite_eq_right (lt_irrefl (0 : ℝ))]

theorem aggProsumerPayoff_nonpos (C P p lam : ℝ) (u : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) (d : ℝ) :
    aggProsumerPayoff C P p lam u x d = u (d + C) - lam * d := by
  rw [aggProsumerPayoff_def, ite_eq_right (not_lt.2 hx)]

/-- Decomposition of `aggProsumerPayoff` at `0 < x` in terms of `directProsumerNetPayoff`. -/
theorem aggProsumerPayoff_pos_eq_net (C P p lam : ℝ) (u : ℝ → ℝ) {x : ℝ} (hx : 0 < x)
    (d : ℝ) :
    aggProsumerPayoff C P p lam u x d =
      (p - lam) * x - P + directProsumerNetPayoff C lam u (x - d) := by
  rw [aggProsumerPayoff_pos C P p lam u hx d, directProsumerNetPayoff_def]
  have harg : d + C - x = C - (x - d) := by ring
  rw [harg]
  ring

/-- Characterization of `aggProsumerPayoff` at `x = 0` in terms of `directProsumerNetPayoff`. -/
theorem aggProsumerPayoff_zero_eq_net (C P p lam : ℝ) (u : ℝ → ℝ) (d : ℝ) :
    aggProsumerPayoff C P p lam u 0 d = directProsumerNetPayoff C lam u (-d) := by
  rw [aggProsumerPayoff_zero, directProsumerNetPayoff_def]
  have harg : d + C = C - -d := by ring
  rw [harg]
  ring

/-- Feasibility condition for a prosumer's `(x, d)` decision in the aggregation model. -/
def IsAggProsumerFeasible (Z C x d : ℝ) : Prop :=
  x ∈ Icc 0 C ∧ d ∈ Icc 0 (Z - C + x)

theorem isAggProsumerFeasible_def (Z C x d : ℝ) :
    IsAggProsumerFeasible Z C x d = (x ∈ Icc 0 C ∧ d ∈ Icc 0 (Z - C + x)) := rfl

@[simp, grind =]
theorem isAggProsumerFeasible_iff (Z C x d : ℝ) :
    IsAggProsumerFeasible Z C x d ↔ x ∈ Icc 0 C ∧ d ∈ Icc 0 (Z - C + x) := Iff.rfl

/-- Feasible `(x, d)` set for a prosumer with capacity `C` and consumption cap `Z`. -/
def aggProsumerFeasibleSet (Z C : ℝ) : Set (ℝ × ℝ) :=
  {q | IsAggProsumerFeasible Z C q.1 q.2}

theorem aggProsumerFeasibleSet_def (Z C : ℝ) :
    aggProsumerFeasibleSet Z C = {q | IsAggProsumerFeasible Z C q.1 q.2} := rfl

@[simp, grind =]
theorem mem_aggProsumerFeasibleSet_iff (Z C : ℝ) (q : ℝ × ℝ) :
    q ∈ aggProsumerFeasibleSet Z C ↔ IsAggProsumerFeasible Z C q.1 q.2 := Iff.rfl

theorem IsAggProsumerFeasible.sub_mem_Icc {Z C x d : ℝ} (hf : IsAggProsumerFeasible Z C x d) :
    x - d ∈ Icc (C - Z) C := by
  rw [isAggProsumerFeasible_iff] at hf
  exact ⟨by linarith [hf.2.2], by linarith [hf.1.2, hf.2.1]⟩

theorem IsAggProsumerFeasible.consumption_mem_Icc {Z C x d : ℝ}
    (hf : IsAggProsumerFeasible Z C x d) : d + C - x ∈ Icc 0 Z := by
  rw [isAggProsumerFeasible_iff] at hf
  exact ⟨by linarith [hf.1.2, hf.2.1], by linarith [hf.2.2]⟩

private lemma mul_sub_lt_u_sub_of_le_utilityInv {Z : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) {p a b : ℝ} (hp : 0 < p)
    (ha : a ∈ Icc 0 Z) (hb : b ∈ Icc 0 Z) (hab : a < b) (hbz : b ≤ utilityInv u Z p) :
    p * (b - a) < u b - u a := by
  have hz := utilityInv_mem hu hp
  have hIoo : Ioo a b ⊆ Ioo 0 Z := Ioo_subset_Ioo ha.1 hb.2
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hab
    (hu.continuousOn.mono (Icc_subset_Icc ha.1 hb.2))
    (fun t ht ↦ (hu.differentiableAt (hIoo ht)).differentiableWithinAt)
  have hderiv : p < deriv u ξ := by
    rw [← deriv_utilityInv hu hp]
    exact hu.strictAntiOn_deriv (hIoo hξ) hz (hξ.2.trans_le hbz)
  rw [hslope, lt_div_iff₀ (sub_pos.2 hab)] at hderiv
  exact hderiv

private lemma u_sub_lt_mul_sub_of_utilityInv_le {Z : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) {p a b : ℝ} (hp : 0 < p)
    (ha : a ∈ Icc 0 Z) (hb : b ∈ Icc 0 Z) (hab : a < b) (hza : utilityInv u Z p ≤ a) :
    u b - u a < p * (b - a) := by
  have hz := utilityInv_mem hu hp
  have hIoo : Ioo a b ⊆ Ioo 0 Z := Ioo_subset_Ioo ha.1 hb.2
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hab
    (hu.continuousOn.mono (Icc_subset_Icc ha.1 hb.2))
    (fun t ht ↦ (hu.differentiableAt (hIoo ht)).differentiableWithinAt)
  have hderiv : deriv u ξ < p := by
    rw [← deriv_utilityInv hu hp]
    exact hu.strictAntiOn_deriv hz (hIoo hξ) (hza.trans_lt hξ.1)
  rw [hslope, div_lt_iff₀ (sub_pos.2 hab)] at hderiv
  exact hderiv

private lemma zero_optD_feasible {Z C lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hC0 : 0 ≤ C) (hCZ : C ≤ Z) (hlam : 0 < lam) :
    IsAggProsumerFeasible Z C 0 (max (utilityInv u Z lam - C) 0) := by
  have hz₁ := utilityInv_mem hu hlam
  rw [isAggProsumerFeasible_iff]
  refine ⟨⟨le_rfl, hC0⟩, le_max_right _ _, ?_⟩
  rcases le_or_gt (utilityInv u Z lam) C with hle | hlt
  · rw [max_eq_right (sub_nonpos.2 hle)]
    linarith
  · rw [max_eq_left (sub_nonneg.2 hlt.le)]
    linarith [hz₁.2]

private lemma zero_zero_feasible {Z C : ℝ} (hC0 : 0 ≤ C) (hCZ : C ≤ Z) :
    IsAggProsumerFeasible Z C 0 0 := by
  rw [isAggProsumerFeasible_iff]
  exact ⟨⟨le_rfl, hC0⟩, le_rfl, by linarith⟩

private lemma directProsumerNetPayoff_le_opt {Z C lam w : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hlam : 0 < lam) (hw : w ∈ Icc (C - Z) C) :
    directProsumerNetPayoff C lam u w ≤
      directProsumerNetPayoff C lam u (C - utilityInv u Z lam) := by
  have hz := utilityInv_mem hu hlam
  have hmax : IsMaxOn (directProsumerNetPayoff C lam u) (Icc (C - Z) C)
      (C - utilityInv u Z lam) :=
    (isMaxOn_directProsumerNetPayoff_iff hu hlam
      ⟨by linarith [hz.2], by linarith [hz.1]⟩).2 rfl
  exact hmax hw

private lemma aggProsumer_zero_branch_le {Z C P p lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hC0 : 0 ≤ C) (hCZ : C ≤ Z) (hlam : 0 < lam)
    {d : ℝ} (hd : IsAggProsumerFeasible Z C 0 d) :
    aggProsumerPayoff C P p lam u 0 d ≤
      aggProsumerPayoff C P p lam u 0 (max (utilityInv u Z lam - C) 0) := by
  let z₁ := utilityInv u Z lam
  rw [isAggProsumerFeasible_iff] at hd
  rcases le_or_gt C z₁ with hCz | hzC
  · rw [max_eq_left (sub_nonneg.2 hCz)]
    have hmem : -d ∈ Icc (C - Z) C := ⟨by linarith [hd.2.2], by linarith [hd.2.1, hC0]⟩
    have hle := directProsumerNetPayoff_le_opt hu hlam hmem
    rw [aggProsumerPayoff_zero_eq_net, aggProsumerPayoff_zero_eq_net]
    simpa [neg_sub] using hle
  · rw [max_eq_right (sub_nonpos.2 hzC.le), aggProsumerPayoff_zero, aggProsumerPayoff_zero,
      zero_add]
    rcases eq_or_lt_of_le hd.2.1 with rfl | hd_pos
    · simp
    · have hlt := u_sub_lt_mul_sub_of_utilityInv_le hu hlam (a := C) (b := d + C) ⟨hC0, hCZ⟩
        ⟨by linarith, by linarith [hd.2.2]⟩ (by linarith) hzC.le
      linarith

/-- Prosumer optimal energy sale `x*` when `0 < p ≤ lam`. -/
noncomputable def aggProsumerOptX (Z C P p : ℝ) (u : ℝ → ℝ) : ℝ :=
  if C ≤ utilityInv u Z p then 0
  else if P ≤ p * (C - utilityInv u Z p) + u (utilityInv u Z p) - u C
    then C - utilityInv u Z p
    else 0

theorem aggProsumerOptX_def (Z C P p : ℝ) (u : ℝ → ℝ) :
    aggProsumerOptX Z C P p u =
      if C ≤ utilityInv u Z p then 0
      else if P ≤ p * (C - utilityInv u Z p) + u (utilityInv u Z p) - u C
        then C - utilityInv u Z p
        else 0 := rfl

/-- Prosumer optimal energy purchase `d*` when `0 < p ≤ lam`. -/
noncomputable def aggProsumerOptD (Z C p lam : ℝ) (u : ℝ → ℝ) : ℝ :=
  if C ≤ utilityInv u Z p then max (utilityInv u Z lam - C) 0 else 0

theorem aggProsumerOptD_def (Z C p lam : ℝ) (u : ℝ → ℝ) :
    aggProsumerOptD Z C p lam u =
      if C ≤ utilityInv u Z p then max (utilityInv u Z lam - C) 0 else 0 := rfl

/-- Under `0 < p ≤ lam` and `0 ≤ P`, `(aggProsumerOptX, aggProsumerOptD)` is feasible,
maximizes `aggProsumerPayoff` over `aggProsumerFeasibleSet Z C`, and satisfies `x* = 0 ∨ d* = 0`. -/
theorem isMaxOn_aggProsumerOpt {Z C P p lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hC0 : 0 ≤ C) (hCZ : C ≤ Z)
    (hp0 : 0 < p) (hplam : p ≤ lam) (hP0 : 0 ≤ P) :
    (aggProsumerOptX Z C P p u, aggProsumerOptD Z C p lam u) ∈ aggProsumerFeasibleSet Z C ∧
    IsMaxOn (fun q : ℝ × ℝ ↦ aggProsumerPayoff C P p lam u q.1 q.2)
      (aggProsumerFeasibleSet Z C)
      (aggProsumerOptX Z C P p u, aggProsumerOptD Z C p lam u) ∧
    (aggProsumerOptX Z C P p u = 0 ∨ aggProsumerOptD Z C p lam u = 0) := by
  have hlam0 : 0 < lam := hp0.trans_le hplam
  let z₁ := utilityInv u Z lam
  let z₂ := utilityInv u Z p
  have hz₂ := utilityInv_mem hu hp0
  have hz₁_le_z₂ : z₁ ≤ z₂ := utilityInv_antitone hu hp0 hplam
  rcases le_or_gt C z₂ with hCz₂ | hz₂C
  · have hx_eq : aggProsumerOptX Z C P p u = 0 := by rw [aggProsumerOptX_def, ite_eq_left hCz₂]
    have hd_eq : aggProsumerOptD Z C p lam u = max (z₁ - C) 0 := by
      rw [aggProsumerOptD_def, ite_eq_left hCz₂]
    rw [hx_eq, hd_eq]
    refine ⟨zero_optD_feasible hu hC0 hCZ hlam0, ?_, Or.inl rfl⟩
    intro ⟨x, d⟩ hq; dsimp only
    rw [mem_aggProsumerFeasibleSet_iff] at hq
    rcases eq_or_lt_of_le (isAggProsumerFeasible_iff Z C x d |>.1 hq).1.1 with rfl | hx_pos
    · exact aggProsumer_zero_branch_le hu hC0 hCZ hlam0 hq
    · rcases le_or_gt d x with hdx | hxd
      · have hdx' : 0 ≤ x - d := sub_nonneg.2 hdx
        have hv_mem : C - (x - d) ∈ Icc 0 Z := by
          simpa [show d + C - x = C - (x - d) by ring] using hq.consumption_mem_Icc
        have hle_p : aggProsumerPayoff C P p lam u x d ≤ p * (x - d) + u (C - (x - d)) := by
          rw [aggProsumerPayoff_pos C P p lam u hx_pos d]
          have hd0 : 0 ≤ d := (isAggProsumerFeasible_iff Z C x d |>.1 hq).2.1
          have harg : d + C - x = C - (x - d) := by ring
          rw [harg]; nlinarith
        have hle_uC : p * (x - d) + u (C - (x - d)) ≤ u C := by
          rcases eq_or_lt_of_le hdx' with heq | hlt
          · rw [← heq, sub_zero, mul_zero, zero_add]
          · have hmul := mul_sub_lt_u_sub_of_le_utilityInv hu hp0 hv_mem ⟨hC0, hCZ⟩
              (by linarith) hCz₂
            linarith
        have h00_le := aggProsumer_zero_branch_le (P := P) (p := p) hu hC0 hCZ hlam0
          (zero_zero_feasible hC0 hCZ)
        rw [aggProsumerPayoff_zero, zero_add, mul_zero, sub_zero] at h00_le
        exact (hle_p.trans hle_uC).trans h00_le
      · let d' : ℝ := d - x
        have hd'_feas : IsAggProsumerFeasible Z C 0 d' := by
          rw [isAggProsumerFeasible_iff] at hq ⊢
          exact ⟨⟨le_rfl, hC0⟩, (sub_pos.2 hxd).le, by linarith [hq.2.2]⟩
        have h0_le := aggProsumer_zero_branch_le (P := P) (p := p) hu hC0 hCZ hlam0 hd'_feas
        have hle : aggProsumerPayoff C P p lam u x d ≤ aggProsumerPayoff C P p lam u 0 d' := by
          rw [aggProsumerPayoff_pos C P p lam u hx_pos d, aggProsumerPayoff_zero]
          have harg : d' + C = d + C - x := by dsimp only [d']; ring
          rw [harg]
          have hpl : (p - lam) * x - P ≤ 0 := by nlinarith
          dsimp only [d']; linarith
        exact hle.trans h0_le
  · have hCz₂_not : ¬ C ≤ z₂ := not_le.2 hz₂C
    have hd_eq : aggProsumerOptD Z C p lam u = 0 := by
      rw [aggProsumerOptD_def, ite_eq_right hCz₂_not]
    have hopt_feas : IsAggProsumerFeasible Z C (aggProsumerOptX Z C P p u) 0 := by
      rw [aggProsumerOptX_def, ite_eq_right hCz₂_not]
      split_ifs with hP
      · rw [isAggProsumerFeasible_iff]
        exact ⟨⟨sub_nonneg.2 hz₂C.le, by linarith [hz₂.1]⟩, le_rfl, by linarith [hz₂.2]⟩
      · exact zero_zero_feasible hC0 hCZ
    rw [hd_eq]
    refine ⟨hopt_feas, ?_, Or.inr rfl⟩
    have huC_le : u C ≤ aggProsumerPayoff C P p lam u (aggProsumerOptX Z C P p u) 0 := by
      rw [aggProsumerOptX_def, ite_eq_right hCz₂_not]
      split_ifs with hP
      · rw [aggProsumerPayoff_pos C P p lam u (sub_pos.2 hz₂C) 0]
        have harg : 0 + C - (C - z₂) = z₂ := by ring
        rw [harg, mul_zero, sub_zero]
        dsimp only [z₂] at hP ⊢; linarith
      · rw [aggProsumerPayoff_zero, zero_add, mul_zero, sub_zero]
    have hsell_le : p * (C - z₂) - P + u z₂ ≤
        aggProsumerPayoff C P p lam u (aggProsumerOptX Z C P p u) 0 := by
      rw [aggProsumerOptX_def, ite_eq_right hCz₂_not]
      split_ifs with hP
      · rw [aggProsumerPayoff_pos C P p lam u (sub_pos.2 hz₂C) 0]
        have harg : 0 + C - (C - z₂) = z₂ := by ring
        rw [harg, mul_zero, sub_zero]
      · rw [aggProsumerPayoff_zero, zero_add, mul_zero, sub_zero]
        dsimp only [z₂] at hP ⊢; linarith
    have hz₁C : z₁ < C := hz₁_le_z₂.trans_lt hz₂C
    have h00_uC : aggProsumerPayoff C P p lam u 0 (max (z₁ - C) 0) = u C := by
      rw [max_eq_right (sub_nonpos.2 hz₁C.le), aggProsumerPayoff_zero, zero_add, mul_zero, sub_zero]
    intro ⟨x, d⟩ hq
    rw [mem_aggProsumerFeasibleSet_iff] at hq
    dsimp only at hq
    change aggProsumerPayoff C P p lam u x d ≤
      aggProsumerPayoff C P p lam u (aggProsumerOptX Z C P p u) 0
    rcases eq_or_lt_of_le (isAggProsumerFeasible_iff Z C x d |>.1 hq).1.1 with rfl | hx_pos
    · have h0_le := aggProsumer_zero_branch_le (P := P) (p := p) hu hC0 hCZ hlam0 hq
      dsimp only [z₁] at h00_uC
      rw [h00_uC] at h0_le
      exact h0_le.trans huC_le
    · rcases le_or_gt d x with hdx | hxd
      · have hle_net : aggProsumerPayoff C P p lam u x d ≤
            directProsumerNetPayoff C p u (x - d) - P := by
          rw [aggProsumerPayoff_pos C P p lam u hx_pos d, directProsumerNetPayoff_def]
          have hd0 : 0 ≤ d := (isAggProsumerFeasible_iff Z C x d |>.1 hq).2.1
          have harg : d + C - x = C - (x - d) := by ring
          rw [harg]; nlinarith
        have hle_z₂ := directProsumerNetPayoff_le_opt hu hp0 hq.sub_mem_Icc
        rw [directProsumerNetPayoff_def (w := C - utilityInv u Z p), sub_sub_cancel] at hle_z₂
        dsimp only [z₂] at hsell_le
        linarith
      · let d' : ℝ := d - x
        have hd'_feas : IsAggProsumerFeasible Z C 0 d' := by
          rw [isAggProsumerFeasible_iff] at hq ⊢
          exact ⟨⟨le_rfl, hC0⟩, (sub_pos.2 hxd).le, by linarith [hq.2.2]⟩
        have h0_le := aggProsumer_zero_branch_le (P := P) (p := p) hu hC0 hCZ hlam0 hd'_feas
        dsimp only [z₁] at h00_uC
        rw [h00_uC] at h0_le
        have hle : aggProsumerPayoff C P p lam u x d ≤ aggProsumerPayoff C P p lam u 0 d' := by
          rw [aggProsumerPayoff_pos C P p lam u hx_pos d, aggProsumerPayoff_zero]
          have harg : d' + C = d + C - x := by dsimp only [d']; ring
          rw [harg]
          have hpl : (p - lam) * x - P ≤ 0 := by nlinarith
          dsimp only [d']; linarith
        exact hle.trans (h0_le.trans huC_le)

/-- Complete prosumer best response across all `(P, p)` with `P ≥ 0` and `p ≥ 0` (matching
`aggProsumerOptX`/`aggProsumerOptD` on `0 < p ≤ lam`). -/
noncomputable def aggProsumerBestResponse (Z C P p lam : ℝ) (u : ℝ → ℝ) : ℝ × ℝ :=
  if p ≤ 0 then (0, max (utilityInv u Z lam - C) 0)
  else if p ≤ lam then (aggProsumerOptX Z C P p u, aggProsumerOptD Z C p lam u)
  else if 0 < C ∧
      aggProsumerPayoff C P p lam u 0 (max (utilityInv u Z lam - C) 0) ≤
        aggProsumerPayoff C P p lam u C (utilityInv u Z lam)
    then (C, utilityInv u Z lam)
    else (0, max (utilityInv u Z lam - C) 0)

theorem aggProsumerBestResponse_def (Z C P p lam : ℝ) (u : ℝ → ℝ) :
    aggProsumerBestResponse Z C P p lam u =
      if p ≤ 0 then (0, max (utilityInv u Z lam - C) 0)
      else if p ≤ lam then (aggProsumerOptX Z C P p u, aggProsumerOptD Z C p lam u)
      else if 0 < C ∧
          aggProsumerPayoff C P p lam u 0 (max (utilityInv u Z lam - C) 0) ≤
            aggProsumerPayoff C P p lam u C (utilityInv u Z lam)
        then (C, utilityInv u Z lam)
        else (0, max (utilityInv u Z lam - C) 0) := rfl

@[simp, grind =]
theorem aggProsumerBestResponse_eq_opt {Z C P p lam : ℝ} {u : ℝ → ℝ}
    (hp0 : 0 < p) (hplam : p ≤ lam) :
    aggProsumerBestResponse Z C P p lam u =
      (aggProsumerOptX Z C P p u, aggProsumerOptD Z C p lam u) := by
  rw [aggProsumerBestResponse_def, ite_eq_right (not_le.2 hp0), ite_eq_left hplam]

private lemma aggProsumerPayoff_lt_of_p_nonpos_of_x_pos {Z C P p lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hC0 : 0 ≤ C) (hCZ : C ≤ Z)
    (hlam : 0 < lam) (hp : p ≤ 0) (hP : 0 ≤ P)
    {x d : ℝ} (hf : IsAggProsumerFeasible Z C x d) (hx : 0 < x) :
    ∃ d', IsAggProsumerFeasible Z C 0 d' ∧
      aggProsumerPayoff C P p lam u x d < aggProsumerPayoff C P p lam u 0 d' := by
  rw [isAggProsumerFeasible_iff] at hf
  rcases le_or_gt d x with hdx | hxd
  · refine ⟨0, zero_zero_feasible hC0 hCZ, ?_⟩
    rw [aggProsumerPayoff_pos C P p lam u hx d, aggProsumerPayoff_zero, zero_add, mul_zero,
      sub_zero]
    have hpx : p * x - P ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hp hx.le]
    rcases eq_or_lt_of_le hdx with rfl | hlt
    · have harg : d + C - d = C := by ring
      rw [harg]
      nlinarith [mul_pos hlam hx]
    · have hcon : d + C - x ∈ Icc 0 Z := ⟨by linarith [hf.1.2, hf.2.1], by linarith [hf.2.2]⟩
      have hu_lt : u (d + C - x) < u C := hu.strictMonoOn hcon ⟨hC0, hCZ⟩ (by linarith)
      have hld : 0 ≤ lam * d := mul_nonneg hlam.le hf.2.1
      linarith
  · refine ⟨d - x, ⟨⟨le_rfl, hC0⟩, (sub_pos.2 hxd).le, by linarith [hf.2.2]⟩, ?_⟩
    rw [aggProsumerPayoff_pos C P p lam u hx d, aggProsumerPayoff_zero]
    have harg : d - x + C = d + C - x := by ring
    rw [harg]
    have hlt : (p - lam) * x - P < 0 := by
      nlinarith [mul_neg_of_neg_of_pos (by linarith : p - lam < 0) hx]
    linarith

/-- At `p = 0`, any feasible maximizer of `aggProsumerPayoff` satisfies `x = 0`. -/
theorem eq_zero_of_isMaxOn_aggProsumerPayoff_of_p_zero {Z C P lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hC0 : 0 ≤ C) (hCZ : C ≤ Z)
    (hlam : 0 < lam) (hP : 0 ≤ P) {x d : ℝ}
    (hmax : IsMaxOn (fun q : ℝ × ℝ ↦ aggProsumerPayoff C P 0 lam u q.1 q.2)
      (aggProsumerFeasibleSet Z C) (x, d))
    (hf : IsAggProsumerFeasible Z C x d) : x = 0 := by
  by_contra hne
  have hx_pos : 0 < x :=
    lt_of_le_of_ne (isAggProsumerFeasible_iff Z C x d |>.1 hf).1.1 (Ne.symm hne)
  obtain ⟨d', hf', hlt⟩ :=
    aggProsumerPayoff_lt_of_p_nonpos_of_x_pos hu hC0 hCZ hlam le_rfl hP hf hx_pos
  have hle : aggProsumerPayoff C P 0 lam u 0 d' ≤ aggProsumerPayoff C P 0 lam u x d :=
    hmax ((mem_aggProsumerFeasibleSet_iff Z C (0, d')).2 hf')
  linarith

/-- For all nonnegative prices `0 ≤ P` and `0 ≤ p` (with `0 < lam` and `0 ≤ C ≤ Z`),
`aggProsumerBestResponse` is feasible and maximizes `aggProsumerPayoff` over
`aggProsumerFeasibleSet Z C`. -/
theorem isMaxOn_aggProsumerBestResponse {Z C P p lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hC0 : 0 ≤ C) (hCZ : C ≤ Z)
    (hlam : 0 < lam) (hP : 0 ≤ P) (hp : 0 ≤ p) :
    aggProsumerBestResponse Z C P p lam u ∈ aggProsumerFeasibleSet Z C ∧
    IsMaxOn (fun q : ℝ × ℝ ↦ aggProsumerPayoff C P p lam u q.1 q.2)
      (aggProsumerFeasibleSet Z C) (aggProsumerBestResponse Z C P p lam u) := by
  rw [aggProsumerBestResponse_def]
  split_ifs with hp0 hplam hcond
  · refine ⟨zero_optD_feasible hu hC0 hCZ hlam, ?_⟩
    have hp_zero : p = 0 := le_antisymm hp0 hp
    subst hp_zero
    intro ⟨x, d⟩ hq
    rw [mem_aggProsumerFeasibleSet_iff] at hq
    dsimp only at hq
    change aggProsumerPayoff C P 0 lam u x d ≤
      aggProsumerPayoff C P 0 lam u 0 (max (utilityInv u Z lam - C) 0)
    rcases eq_or_lt_of_le (isAggProsumerFeasible_iff Z C x d |>.1 hq).1.1 with rfl | hx_pos
    · exact aggProsumer_zero_branch_le hu hC0 hCZ hlam hq
    · obtain ⟨d', hf', hlt⟩ :=
        aggProsumerPayoff_lt_of_p_nonpos_of_x_pos hu hC0 hCZ hlam le_rfl hP hq hx_pos
      exact hlt.le.trans (aggProsumer_zero_branch_le hu hC0 hCZ hlam hf')
  · have hopt := isMaxOn_aggProsumerOpt hu hC0 hCZ (not_le.1 hp0) hplam hP
    exact ⟨hopt.1, hopt.2.1⟩
  · have hz₁ := utilityInv_mem hu hlam
    have hfeas_sell : IsAggProsumerFeasible Z C C (utilityInv u Z lam) := by
      rw [isAggProsumerFeasible_iff]
      exact ⟨⟨hC0, le_rfl⟩, hz₁.1.le, by linarith [hz₁.2]⟩
    refine ⟨hfeas_sell, ?_⟩
    intro ⟨x, d⟩ hq
    rw [mem_aggProsumerFeasibleSet_iff] at hq
    dsimp only at hq
    change aggProsumerPayoff C P p lam u x d ≤
      aggProsumerPayoff C P p lam u C (utilityInv u Z lam)
    rcases eq_or_lt_of_le (isAggProsumerFeasible_iff Z C x d |>.1 hq).1.1 with rfl | hx_pos
    · exact (aggProsumer_zero_branch_le hu hC0 hCZ hlam hq).trans hcond.2
    · rw [aggProsumerPayoff_pos_eq_net C P p lam u hx_pos d,
        aggProsumerPayoff_pos_eq_net C P p lam u hcond.1 (utilityInv u Z lam)]
      have hnet_le := directProsumerNetPayoff_le_opt hu hlam hq.sub_mem_Icc
      have hx_le : x ≤ C := (isAggProsumerFeasible_iff Z C x d |>.1 hq).1.2
      have hpl : (p - lam) * x ≤ (p - lam) * C :=
        mul_le_mul_of_nonneg_left hx_le (by linarith)
      linarith
  · refine ⟨zero_optD_feasible hu hC0 hCZ hlam, ?_⟩
    intro ⟨x, d⟩ hq
    rw [mem_aggProsumerFeasibleSet_iff] at hq
    dsimp only at hq
    change aggProsumerPayoff C P p lam u x d ≤
      aggProsumerPayoff C P p lam u 0 (max (utilityInv u Z lam - C) 0)
    rcases eq_or_lt_of_le (isAggProsumerFeasible_iff Z C x d |>.1 hq).1.1 with rfl | hx_pos
    · exact aggProsumer_zero_branch_le hu hC0 hCZ hlam hq
    · have hx_le : x ≤ C := (isAggProsumerFeasible_iff Z C x d |>.1 hq).1.2
      have hC_pos : 0 < C := hx_pos.trans_le hx_le
      have hcond2 : aggProsumerPayoff C P p lam u C (utilityInv u Z lam) <
          aggProsumerPayoff C P p lam u 0 (max (utilityInv u Z lam - C) 0) := by
        by_contra hle; exact hcond ⟨hC_pos, not_lt.1 hle⟩
      have hnet_le := directProsumerNetPayoff_le_opt hu hlam hq.sub_mem_Icc
      have hpl : (p - lam) * x ≤ (p - lam) * C :=
        mul_le_mul_of_nonneg_left hx_le (by linarith)
      rw [aggProsumerPayoff_pos_eq_net C P p lam u hx_pos d]
      rw [aggProsumerPayoff_pos_eq_net C P p lam u hC_pos (utilityInv u Z lam)] at hcond2
      linarith

end AggProsumer

/-! ### 2. Aggregator Problem -/

section AggregatorProblem

/-- Aggregator's profit from a single prosumer offering `(P, p)` at wholesale price `lam` when
the prosumer sells `x`. -/
noncomputable def aggregatorAgentProfit (lam P p x : ℝ) : ℝ :=
  (if 0 < x then P else 0) + (lam - p) * x

theorem aggregatorAgentProfit_def (lam P p x : ℝ) :
    aggregatorAgentProfit lam P p x = (if 0 < x then P else 0) + (lam - p) * x := rfl

@[simp, grind =]
theorem aggregatorAgentProfit_pos (lam P p : ℝ) {x : ℝ} (hx : 0 < x) :
    aggregatorAgentProfit lam P p x = P + (lam - p) * x := by
  rw [aggregatorAgentProfit_def, ite_eq_left hx]

@[simp, grind =]
theorem aggregatorAgentProfit_zero (lam P p : ℝ) :
    aggregatorAgentProfit lam P p 0 = 0 := by
  rw [aggregatorAgentProfit_def, ite_eq_right (lt_irrefl (0 : ℝ)), mul_zero, add_zero]

/-- Aggregator's total profit across all nodes and prosumers. -/
noncomputable def aggregatorTotalProfit {Node : Type*} [Fintype Node]
    {Pros : Node → Type*} [∀ i, Fintype (Pros i)]
    (lam : Node → ℝ) (P p x : ∀ i, Pros i → ℝ) : ℝ :=
  ∑ i, ∑ j, aggregatorAgentProfit (lam i) (P i j) (p i j) (x i j)

theorem aggregatorTotalProfit_def {Node : Type*} [Fintype Node]
    {Pros : Node → Type*} [∀ i, Fintype (Pros i)]
    (lam : Node → ℝ) (P p x : ∀ i, Pros i → ℝ) :
    aggregatorTotalProfit lam P p x =
      ∑ i, ∑ j, aggregatorAgentProfit (lam i) (P i j) (p i j) (x i j) := rfl

/-- Optimal participation fee `P*` announced by the aggregator at wholesale price `lam`. -/
noncomputable def aggregatorOptimalP (Z C lam : ℝ) (u : ℝ → ℝ) : ℝ :=
  max (lam * (C - utilityInv u Z lam) + u (utilityInv u Z lam) - u C) 0

theorem aggregatorOptimalP_def (Z C lam : ℝ) (u : ℝ → ℝ) :
    aggregatorOptimalP Z C lam u =
      max (lam * (C - utilityInv u Z lam) + u (utilityInv u Z lam) - u C) 0 := rfl

/-- Conservation identity: for any `0 ≤ x`, the sum of prosumer payoff and aggregator profit
equals the direct net-sale payoff at `w = x - d`. -/
theorem aggProsumerPayoff_add_aggregatorAgentProfit (C P p lam : ℝ) (u : ℝ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) (d : ℝ) :
    aggProsumerPayoff C P p lam u x d + aggregatorAgentProfit lam P p x =
      directProsumerNetPayoff C lam u (x - d) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [aggProsumerPayoff_zero_eq_net, aggregatorAgentProfit_zero, add_zero, zero_sub]
  · rw [aggProsumerPayoff_pos_eq_net C P p lam u hx_pos d,
      aggregatorAgentProfit_pos lam P p hx_pos]
    ring

/-- When `utilityInv u Z lam < C`, the surplus gain `lam * (C - z₁) + u z₁ - u C` is strictly
positive, so `aggregatorOptimalP Z C lam u` equals it. -/
theorem aggregatorOptimalP_pos_of_lt {Z C lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hCZ : C ≤ Z) (hlam : 0 < lam)
    (hlt : utilityInv u Z lam < C) :
    0 < lam * (C - utilityInv u Z lam) + u (utilityInv u Z lam) - u C := by
  let z₁ := utilityInv u Z lam
  have hz₁ := utilityInv_mem hu hlam
  have hlt_u := u_sub_lt_mul_sub_of_utilityInv_le hu hlam (Ioo_subset_Icc_self hz₁)
    ⟨hz₁.1.le.trans hlt.le, hCZ⟩ hlt le_rfl
  linarith

theorem aggregatorOptimalP_eq_of_lt {Z C lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hCZ : C ≤ Z) (hlam : 0 < lam)
    (hlt : utilityInv u Z lam < C) :
    aggregatorOptimalP Z C lam u =
      lam * (C - utilityInv u Z lam) + u (utilityInv u Z lam) - u C :=
  max_eq_left (aggregatorOptimalP_pos_of_lt hu hCZ hlam hlt).le

/-- Conservation upper bound: for any `(P, p)` and any feasible maximizer `(x, d)` of
`aggProsumerPayoff`, the aggregator's profit is bounded above by `aggregatorOptimalP Z C lam u`
(and by `0` when `C ≤ utilityInv u Z lam`). -/
theorem aggregatorAgentProfit_le_of_bestResponse {Z C P p lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hC0 : 0 ≤ C) (hCZ : C ≤ Z) (hlam : 0 < lam)
    {x d : ℝ} (hf : IsAggProsumerFeasible Z C x d)
    (hmax : IsMaxOn (fun q : ℝ × ℝ ↦ aggProsumerPayoff C P p lam u q.1 q.2)
      (aggProsumerFeasibleSet Z C) (x, d)) :
    aggregatorAgentProfit lam P p x ≤ aggregatorOptimalP Z C lam u ∧
      (C ≤ utilityInv u Z lam → aggregatorAgentProfit lam P p x ≤ 0) := by
  let z₁ := utilityInv u Z lam
  have hcons := aggProsumerPayoff_add_aggregatorAgentProfit C P p lam u
    (isAggProsumerFeasible_iff Z C x d |>.1 hf).1.1 d
  have hnet_le := directProsumerNetPayoff_le_opt hu hlam hf.sub_mem_Icc
  have h0_feas := zero_optD_feasible hu hC0 hCZ hlam
  have h0_le : aggProsumerPayoff C P p lam u 0 (max (z₁ - C) 0) ≤
      aggProsumerPayoff C P p lam u x d :=
    hmax ((mem_aggProsumerFeasibleSet_iff Z C (0, max (z₁ - C) 0)).2 h0_feas)
  have hbound : aggregatorAgentProfit lam P p x ≤
      directProsumerNetPayoff C lam u (C - z₁) -
        aggProsumerPayoff C P p lam u 0 (max (z₁ - C) 0) := by linarith
  rcases le_or_gt C z₁ with hCz | hzC
  · have hdiff0 : directProsumerNetPayoff C lam u (C - z₁) -
        aggProsumerPayoff C P p lam u 0 (max (z₁ - C) 0) = 0 := by
      rw [max_eq_left (sub_nonneg.2 hCz), aggProsumerPayoff_zero, directProsumerNetPayoff_def,
        sub_sub_cancel, sub_add_cancel]
      ring
    rw [hdiff0] at hbound
    exact ⟨hbound.trans (by rw [aggregatorOptimalP_def]; exact le_max_right _ _), fun _ ↦ hbound⟩
  · have hdiffP : directProsumerNetPayoff C lam u (C - z₁) -
        aggProsumerPayoff C P p lam u 0 (max (z₁ - C) 0) =
        lam * (C - z₁) + u z₁ - u C := by
      rw [max_eq_right (sub_nonpos.2 hzC.le), aggProsumerPayoff_zero, directProsumerNetPayoff_def,
        sub_sub_cancel, zero_add, mul_zero, sub_zero]
    rw [hdiffP, ← aggregatorOptimalP_eq_of_lt hu hCZ hlam hzC] at hbound
    exact ⟨hbound, fun hle ↦ absurd hle (not_le.2 hzC)⟩

/-- When `utilityInv u Z lam < C`, setting `p* = lam` and
`P* = lam * (C - z₁) + u z₁ - u C = aggregatorOptimalP Z C lam u` achieves the exact maximum
aggregator profit over all `0 ≤ P` and `0 ≤ p`. -/
theorem aggOptimal_isMax {Z C lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hC0 : 0 ≤ C) (hCZ : C ≤ Z) (hlam : 0 < lam)
    (hlt : utilityInv u Z lam < C) :
    let PStar := aggregatorOptimalP Z C lam u
    0 < PStar ∧
    (aggProsumerBestResponse Z C PStar lam lam u).1 = C - utilityInv u Z lam ∧
    aggregatorAgentProfit lam PStar lam (aggProsumerBestResponse Z C PStar lam lam u).1 =
      PStar ∧
    ∀ P p : ℝ, 0 ≤ P → 0 ≤ p →
      aggregatorAgentProfit lam P p (aggProsumerBestResponse Z C P p lam u).1 ≤
        aggregatorAgentProfit lam PStar lam (aggProsumerBestResponse Z C PStar lam lam u).1 := by
  let z₁ := utilityInv u Z lam
  let PStar := aggregatorOptimalP Z C lam u
  have hPStar_eq : PStar = lam * (C - z₁) + u z₁ - u C :=
    aggregatorOptimalP_eq_of_lt hu hCZ hlam hlt
  have hPStar_pos : 0 < PStar := by
    rw [hPStar_eq]
    exact aggregatorOptimalP_pos_of_lt hu hCZ hlam hlt
  have hx_eq : (aggProsumerBestResponse Z C PStar lam lam u).1 = C - z₁ := by
    rw [aggProsumerBestResponse_eq_opt hlam le_rfl, aggProsumerOptX_def,
      ite_eq_right (not_le.2 hlt), ite_eq_left hPStar_eq.le]
  have hprof_eq :
      aggregatorAgentProfit lam PStar lam (aggProsumerBestResponse Z C PStar lam lam u).1 =
        PStar := by
    rw [hx_eq, aggregatorAgentProfit_pos lam PStar lam (sub_pos.2 hlt)]
    ring
  refine ⟨hPStar_pos, hx_eq, hprof_eq, fun P p hP hp ↦ ?_⟩
  rw [hprof_eq]
  have hbr := isMaxOn_aggProsumerBestResponse hu hC0 hCZ hlam hP hp
  exact (aggregatorAgentProfit_le_of_bestResponse hu hC0 hCZ hlam hbr.1 hbr.2).1

/-- When `C ≤ utilityInv u Z lam`, the aggregator earns zero profit for all `0 ≤ P` and
`0 ≤ p ≤ lam`. -/
theorem aggProfit_eq_zero_of_le {Z C P p lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u)
    (hle : C ≤ utilityInv u Z lam) (hp : 0 ≤ p) (hplam : p ≤ lam) :
    aggregatorAgentProfit lam P p (aggProsumerBestResponse Z C P p lam u).1 = 0 := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rw [aggProsumerBestResponse_def, ite_eq_left le_rfl]
    exact aggregatorAgentProfit_zero lam P 0
  · have hCz₂ : C ≤ utilityInv u Z p := hle.trans (utilityInv_antitone hu hp_pos hplam)
    rw [aggProsumerBestResponse_eq_opt hp_pos hplam, aggProsumerOptX_def, ite_eq_left hCz₂]
    exact aggregatorAgentProfit_zero lam P p

/-- When `C ≤ utilityInv u Z lam`, the aggregator earns at most zero profit for all `0 ≤ P` and
`0 ≤ p` (with equality at `(0, lam)`). -/
theorem aggProfit_le_zero_of_le {Z C P p lam : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) (hC0 : 0 ≤ C) (hCZ : C ≤ Z) (hlam : 0 < lam)
    (hle : C ≤ utilityInv u Z lam) (hP : 0 ≤ P) (hp : 0 ≤ p) :
    aggregatorAgentProfit lam P p (aggProsumerBestResponse Z C P p lam u).1 ≤ 0 := by
  have hbr := isMaxOn_aggProsumerBestResponse hu hC0 hCZ hlam hP hp
  exact (aggregatorAgentProfit_le_of_bestResponse hu hC0 hCZ hlam hbr.1 hbr.2).2 hle

end AggregatorProblem

/-! ### 3. Aggregator-Prosumers Stackelberg Game -/

section StackelbergGame

/-- Stackelberg equilibrium for the aggregator-prosumer game at wholesale prices `lam`:
for every nonnegative pricing `(P, p)`, `(xResp P p, dResp P p)` is feasible and maximizes
`aggProsumerPayoff`, and `(PStar, pStar)` is nonnegative and maximizes `aggregatorTotalProfit`
over all nonnegative `(P, p)`. -/
def IsStackelbergEquilibrium {Node : Type*} [Fintype Node]
    {Pros : Node → Type*} [∀ i, Fintype (Pros i)]
    (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ) (lam : Node → ℝ)
    (PStar pStar : ∀ i, Pros i → ℝ)
    (xResp dResp : (∀ i, Pros i → ℝ) → (∀ i, Pros i → ℝ) → ∀ i, Pros i → ℝ) : Prop :=
  (∀ i j, 0 ≤ PStar i j ∧ 0 ≤ pStar i j) ∧
  (∀ P p, (∀ i j, 0 ≤ P i j ∧ 0 ≤ p i j) → ∀ i j,
    (xResp P p i j, dResp P p i j) ∈ aggProsumerFeasibleSet Z (C i j) ∧
    IsMaxOn (fun q : ℝ × ℝ ↦ aggProsumerPayoff (C i j) (P i j) (p i j) (lam i) (u i j) q.1 q.2)
      (aggProsumerFeasibleSet Z (C i j)) (xResp P p i j, dResp P p i j)) ∧
  (∀ P p, (∀ i j, 0 ≤ P i j ∧ 0 ≤ p i j) →
    aggregatorTotalProfit lam P p (xResp P p) ≤
      aggregatorTotalProfit lam PStar pStar (xResp PStar pStar))

theorem isStackelbergEquilibrium_def {Node : Type*} [Fintype Node]
    {Pros : Node → Type*} [∀ i, Fintype (Pros i)]
    (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ) (lam : Node → ℝ)
    (PStar pStar : ∀ i, Pros i → ℝ)
    (xResp dResp : (∀ i, Pros i → ℝ) → (∀ i, Pros i → ℝ) → ∀ i, Pros i → ℝ) :
    IsStackelbergEquilibrium Z C u lam PStar pStar xResp dResp =
      ((∀ i j, 0 ≤ PStar i j ∧ 0 ≤ pStar i j) ∧
      (∀ P p, (∀ i j, 0 ≤ P i j ∧ 0 ≤ p i j) → ∀ i j,
        (xResp P p i j, dResp P p i j) ∈ aggProsumerFeasibleSet Z (C i j) ∧
        IsMaxOn
          (fun q : ℝ × ℝ ↦ aggProsumerPayoff (C i j) (P i j) (p i j) (lam i) (u i j) q.1 q.2)
          (aggProsumerFeasibleSet Z (C i j)) (xResp P p i j, dResp P p i j)) ∧
      (∀ P p, (∀ i j, 0 ≤ P i j ∧ 0 ≤ p i j) →
        aggregatorTotalProfit lam P p (xResp P p) ≤
          aggregatorTotalProfit lam PStar pStar (xResp PStar pStar))) := rfl

@[simp, grind =]
theorem isStackelbergEquilibrium_iff {Node : Type*} [Fintype Node]
    {Pros : Node → Type*} [∀ i, Fintype (Pros i)]
    (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ) (lam : Node → ℝ)
    (PStar pStar : ∀ i, Pros i → ℝ)
    (xResp dResp : (∀ i, Pros i → ℝ) → (∀ i, Pros i → ℝ) → ∀ i, Pros i → ℝ) :
    IsStackelbergEquilibrium Z C u lam PStar pStar xResp dResp ↔
      (∀ i j, 0 ≤ PStar i j ∧ 0 ≤ pStar i j) ∧
      (∀ P p, (∀ i j, 0 ≤ P i j ∧ 0 ≤ p i j) → ∀ i j,
        (xResp P p i j, dResp P p i j) ∈ aggProsumerFeasibleSet Z (C i j) ∧
        IsMaxOn
          (fun q : ℝ × ℝ ↦ aggProsumerPayoff (C i j) (P i j) (p i j) (lam i) (u i j) q.1 q.2)
          (aggProsumerFeasibleSet Z (C i j)) (xResp P p i j, dResp P p i j)) ∧
      (∀ P p, (∀ i j, 0 ≤ P i j ∧ 0 ≤ p i j) →
        aggregatorTotalProfit lam P p (xResp P p) ≤
          aggregatorTotalProfit lam PStar pStar (xResp PStar pStar)) := Iff.rfl

/-- Under prosumer utility regularity and positive wholesale prices `0 < lam i`, the two-part
tariff `(P*, p*) = (aggregatorOptimalP, lam)` together with `aggProsumerBestResponse` forms a
Stackelberg equilibrium satisfying `x* = [C - z₁]⁺` and `d* = [z₁ - C]⁺`. -/
theorem stackelbergEquilibrium_of_pos {Node : Type*} [Fintype Node]
    {Pros : Node → Type*} [∀ i, Fintype (Pros i)]
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ} {lam : Node → ℝ}
    (hu : ∀ i j, IsProsumerUtility Z (u i j))
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z)
    (hlam : ∀ i, 0 < lam i) :
    let PStar : ∀ i, Pros i → ℝ := fun i j ↦ aggregatorOptimalP Z (C i j) (lam i) (u i j)
    let pStar : ∀ i, Pros i → ℝ := fun i _ ↦ lam i
    let xResp : (∀ i, Pros i → ℝ) → (∀ i, Pros i → ℝ) → ∀ i, Pros i → ℝ :=
      fun P p i j ↦ (aggProsumerBestResponse Z (C i j) (P i j) (p i j) (lam i) (u i j)).1
    let dResp : (∀ i, Pros i → ℝ) → (∀ i, Pros i → ℝ) → ∀ i, Pros i → ℝ :=
      fun P p i j ↦ (aggProsumerBestResponse Z (C i j) (P i j) (p i j) (lam i) (u i j)).2
    IsStackelbergEquilibrium Z C u lam PStar pStar xResp dResp ∧
      (∀ i j, xResp PStar pStar i j = max (C i j - utilityInv (u i j) Z (lam i)) 0) ∧
      (∀ i j, dResp PStar pStar i j = max (utilityInv (u i j) Z (lam i) - C i j) 0) := by
  let PStar : ∀ i, Pros i → ℝ := fun i j ↦ aggregatorOptimalP Z (C i j) (lam i) (u i j)
  let pStar : ∀ i, Pros i → ℝ := fun i _ ↦ lam i
  let xResp : (∀ i, Pros i → ℝ) → (∀ i, Pros i → ℝ) → ∀ i, Pros i → ℝ :=
    fun P p i j ↦ (aggProsumerBestResponse Z (C i j) (P i j) (p i j) (lam i) (u i j)).1
  let dResp : (∀ i, Pros i → ℝ) → (∀ i, Pros i → ℝ) → ∀ i, Pros i → ℝ :=
    fun P p i j ↦ (aggProsumerBestResponse Z (C i j) (P i j) (p i j) (lam i) (u i j)).2
  have hPStar0 : ∀ i j, 0 ≤ PStar i j := fun i j ↦ by
    dsimp only [PStar]; rw [aggregatorOptimalP_def]; exact le_max_right _ _
  refine ⟨⟨fun i j ↦ ⟨hPStar0 i j, (hlam i).le⟩, fun P p hPp i j ↦ ?_, fun P p hPp ↦ ?_⟩,
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simpa [xResp, dResp] using
      isMaxOn_aggProsumerBestResponse (hu i j) (hC i j).1 (hC i j).2 (hlam i)
        (hPp i j).1 (hPp i j).2
  · rw [aggregatorTotalProfit_def, aggregatorTotalProfit_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases le_or_gt (C i j) (utilityInv (u i j) Z (lam i)) with hCz | hzC
    · have hle := aggProfit_le_zero_of_le (hu i j) (hC i j).1 (hC i j).2 (hlam i) hCz
        (hPp i j).1 (hPp i j).2
      have heq := aggProfit_eq_zero_of_le (hu i j) (P := PStar i j) hCz (hlam i).le le_rfl
      dsimp only [xResp, PStar, pStar]
      linarith
    · have hmax := (aggOptimal_isMax (hu i j) (hC i j).1 (hC i j).2 (hlam i) hzC).2.2.2
      exact hmax (P i j) (p i j) (hPp i j).1 (hPp i j).2
  · dsimp only [xResp, PStar, pStar]
    rw [aggProsumerBestResponse_eq_opt (hlam i) le_rfl]
    rcases le_or_gt (C i j) (utilityInv (u i j) Z (lam i)) with hCz | hzC
    · rw [aggProsumerOptX_def, ite_eq_left hCz, max_eq_right (sub_nonpos.2 hCz)]
    · have hPeq := aggregatorOptimalP_eq_of_lt (hu i j) (hC i j).2 (hlam i) hzC
      rw [aggProsumerOptX_def, ite_eq_right (not_le.2 hzC), ite_eq_left hPeq.le,
        max_eq_left (sub_nonneg.2 hzC.le)]
  · dsimp only [dResp, PStar, pStar]
    rw [aggProsumerBestResponse_eq_opt (hlam i) le_rfl]
    rcases le_or_gt (C i j) (utilityInv (u i j) Z (lam i)) with hCz | hzC
    · rw [aggProsumerOptD_def, ite_eq_left hCz]
    · rw [aggProsumerOptD_def, ite_eq_right (not_le.2 hzC),
        max_eq_right (sub_nonpos.2 hzC.le)]

end StackelbergGame

/-! ### 4. ISO Economic Dispatch under Aggregation -/

section AggDispatch

section AggDispatchDefs

variable {Node Line : Type*} [Fintype Node]
  {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]

/-- Feasibility predicate for the ISO's economic dispatch problem under aggregation in terms of
nodal injections `h`, prosumer sales `x`, prosumer purchases `d`, and generator dispatches `y`. -/
def IsAggDispatchFeasible (Z : ℝ) (C : ∀ i, Pros i → ℝ) (yLo yHi : ∀ i, Gen i → ℝ)
    (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) : Prop :=
  (∀ i, h i = (∑ j, d i j) - (∑ j, y i j) - ∑ j, x i j) ∧ (∑ i, h i = 0) ∧
    (∀ l, (B *ᵥ h) l ≤ f l) ∧
    (∀ i j, IsAggProsumerFeasible Z (C i j) (x i j) (d i j)) ∧
    (∀ i j, y i j ∈ Icc (yLo i j) (yHi i j))

theorem isAggDispatchFeasible_def (Z : ℝ) (C : ∀ i, Pros i → ℝ) (yLo yHi : ∀ i, Gen i → ℝ)
    (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    IsAggDispatchFeasible Z C yLo yHi B f h x d y =
      ((∀ i, h i = (∑ j, d i j) - (∑ j, y i j) - ∑ j, x i j) ∧ (∑ i, h i = 0) ∧
        (∀ l, (B *ᵥ h) l ≤ f l) ∧
        (∀ i j, IsAggProsumerFeasible Z (C i j) (x i j) (d i j)) ∧
        (∀ i j, y i j ∈ Icc (yLo i j) (yHi i j))) := rfl

@[simp, grind =]
theorem isAggDispatchFeasible_iff (Z : ℝ) (C : ∀ i, Pros i → ℝ) (yLo yHi : ∀ i, Gen i → ℝ)
    (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    IsAggDispatchFeasible Z C yLo yHi B f h x d y ↔
      (∀ i, h i = (∑ j, d i j) - (∑ j, y i j) - ∑ j, x i j) ∧ (∑ i, h i = 0) ∧
        (∀ l, (B *ᵥ h) l ≤ f l) ∧
        (∀ i j, IsAggProsumerFeasible Z (C i j) (x i j) (d i j)) ∧
        (∀ i j, y i j ∈ Icc (yLo i j) (yHi i j)) := Iff.rfl

/-- Prosumer surplus `PS` in the aggregation model. -/
noncomputable def prosumerSurplusAgg (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (lam : Node → ℝ) (P p x d : ∀ i, Pros i → ℝ) : ℝ :=
  ∑ i, ∑ j,
    (u i j (d i j - x i j + C i j) - lam i * d i j + p i j * x i j -
      if 0 < x i j then P i j else 0)

theorem prosumerSurplusAgg_def (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (lam : Node → ℝ) (P p x d : ∀ i, Pros i → ℝ) :
    prosumerSurplusAgg C u lam P p x d =
      ∑ i, ∑ j,
        (u i j (d i j - x i j + C i j) - lam i * d i j + p i j * x i j -
          if 0 < x i j then P i j else 0) := rfl

/-- Aggregator surplus `AS` in the aggregation model. -/
noncomputable def aggregatorSurplusAgg (lam : Node → ℝ) (P p x : ∀ i, Pros i → ℝ) : ℝ :=
  ∑ i, ∑ j, ((if 0 < x i j then P i j else 0) + lam i * x i j - p i j * x i j)

theorem aggregatorSurplusAgg_def (lam : Node → ℝ) (P p x : ∀ i, Pros i → ℝ) :
    aggregatorSurplusAgg lam P p x =
      ∑ i, ∑ j, ((if 0 < x i j then P i j else 0) + lam i * x i j - p i j * x i j) := rfl

theorem aggregatorSurplusAgg_eq_aggregatorTotalProfit (lam : Node → ℝ)
    (P p x : ∀ i, Pros i → ℝ) :
    aggregatorSurplusAgg lam P p x = aggregatorTotalProfit lam P p x := by
  rw [aggregatorSurplusAgg_def, aggregatorTotalProfit_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [aggregatorAgentProfit_def]
  ring

/-- Total social welfare `W_A` in the aggregation model. -/
def socialWelfareA (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (c : ∀ i, Gen i → ℝ → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) : ℝ :=
  ∑ i, ((∑ j, u i j (d i j + C i j - x i j)) - ∑ j, c i j (y i j))

theorem socialWelfareA_def (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (c : ∀ i, Gen i → ℝ → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    socialWelfareA C u c x d y =
      ∑ i, ((∑ j, u i j (d i j + C i j - x i j)) - ∑ j, c i j (y i j)) := rfl

/-- Exact surplus decomposition `W_A = PS + AS + GS + MS` under nodal power balance. -/
theorem surplus_sum_eq_socialWelfareA (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (c : ∀ i, Gen i → ℝ → ℝ) (lam : Node → ℝ) (P p : ∀ i, Pros i → ℝ)
    {h : Node → ℝ} {x d : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    (hbal : ∀ i, h i = (∑ j, d i j) - (∑ j, y i j) - ∑ j, x i j) :
    prosumerSurplusAgg C u lam P p x d + aggregatorSurplusAgg lam P p x +
        generatorSurplus c lam y + merchandisingSurplus lam h =
      socialWelfareA C u c x d y := by
  rw [prosumerSurplusAgg_def, aggregatorSurplusAgg_def, generatorSurplus_def,
    merchandisingSurplus_def, socialWelfareA_def]
  have hbal_sum : ∑ i, lam i * h i =
      ∑ i, (∑ j, lam i * d i j - ∑ j, lam i * y i j - ∑ j, lam i * x i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbal i]
    simp only [mul_sub, Finset.mul_sum]
  rw [hbal_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpros : ∑ j, (u i j (d i j - x i j + C i j) - lam i * d i j + p i j * x i j -
        if 0 < x i j then P i j else 0) +
      ∑ j, ((if 0 < x i j then P i j else 0) + lam i * x i j - p i j * x i j) =
      ∑ j, u i j (d i j + C i j - x i j) + ∑ j, lam i * x i j - ∑ j, lam i * d i j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : d i j - x i j + C i j = d i j + C i j - x i j := by ring
    rw [harg]
    ring
  have hgen : ∑ j, (lam i * y i j - c i j (y i j)) =
      ∑ j, lam i * y i j - ∑ j, c i j (y i j) := by
    rw [Finset.sum_sub_distrib]
  linarith

/-- Social welfare equality `W_A(h, x, d, y) = W_B(h, x - d, y)`. -/
theorem socialWelfareA_eq_socialWelfareB (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (c : ∀ i, Gen i → ℝ → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    socialWelfareA C u c x d y = socialWelfareB C u c (fun i j ↦ x i j - d i j) y := by
  rw [socialWelfareA_def, socialWelfareB_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : d i j + C i j - x i j = C i j - (x i j - d i j) := by ring
  rw [harg]

/-- Optimality predicate for the ISO's economic dispatch problem under aggregation. -/
def IsAggDispatchOpt (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) : Prop :=
  IsAggDispatchFeasible Z C yLo yHi B f h x d y ∧
    ∀ h' x' d' y', IsAggDispatchFeasible Z C yLo yHi B f h' x' d' y' →
      socialWelfareA C u c x' d' y' ≤ socialWelfareA C u c x d y

theorem isAggDispatchOpt_def (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    IsAggDispatchOpt Z C u yLo yHi c B f h x d y =
      (IsAggDispatchFeasible Z C yLo yHi B f h x d y ∧
        ∀ h' x' d' y', IsAggDispatchFeasible Z C yLo yHi B f h' x' d' y' →
          socialWelfareA C u c x' d' y' ≤ socialWelfareA C u c x d y) := rfl

@[simp, grind =]
theorem isAggDispatchOpt_iff (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    IsAggDispatchOpt Z C u yLo yHi c B f h x d y ↔
      IsAggDispatchFeasible Z C yLo yHi B f h x d y ∧
        ∀ h' x' d' y', IsAggDispatchFeasible Z C yLo yHi B f h' x' d' y' →
          socialWelfareA C u c x' d' y' ≤ socialWelfareA C u c x d y := Iff.rfl

theorem IsAggDispatchOpt.feasible {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ} {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {h : Node → ℝ} {x d : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    (hopt : IsAggDispatchOpt Z C u yLo yHi c B f h x d y) :
    IsAggDispatchFeasible Z C yLo yHi B f h x d y := hopt.1

theorem IsAggDispatchOpt.le {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ} {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {h : Node → ℝ} {x d : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    (hopt : IsAggDispatchOpt Z C u yLo yHi c B f h x d y)
    {h' : Node → ℝ} {x' d' : ∀ i, Pros i → ℝ} {y' : ∀ i, Gen i → ℝ}
    (hf : IsAggDispatchFeasible Z C yLo yHi B f h' x' d' y') :
    socialWelfareA C u c x' d' y' ≤ socialWelfareA C u c x d y := hopt.2 h' x' d' y' hf

/-- Feasibility correspondence: every feasible aggregated dispatch induces a feasible direct
dispatch via `w = x - d`. -/
theorem isDirectDispatchFeasible_of_isAggDispatchFeasible
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {yLo yHi : ∀ i, Gen i → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {h : Node → ℝ} {x d : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    (hf : IsAggDispatchFeasible Z C yLo yHi B f h x d y) :
    IsDirectDispatchFeasible Z C yLo yHi B f h (fun i j ↦ x i j - d i j) y := by
  rw [isAggDispatchFeasible_iff] at hf
  rw [isDirectDispatchFeasible_iff]
  refine ⟨fun i ↦ ?_, hf.2.1, hf.2.2.1, fun i j ↦ (hf.2.2.2.1 i j).sub_mem_Icc, hf.2.2.2.2⟩
  rw [hf.1 i, Finset.sum_sub_distrib]
  ring

/-- Feasibility correspondence: under `0 ≤ C ≤ Z`, every feasible direct dispatch induces a
feasible aggregated dispatch via `x = [w]⁺` and `d = [-w]⁺`. -/
theorem isAggDispatchFeasible_posPart_negPart_of_isDirectDispatchFeasible
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {yLo yHi : ∀ i, Gen i → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z)
    {h : Node → ℝ} {w : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    (hf : IsDirectDispatchFeasible Z C yLo yHi B f h w y) :
    IsAggDispatchFeasible Z C yLo yHi B f h
      (fun i j ↦ max (w i j) 0) (fun i j ↦ max (-w i j) 0) y := by
  rw [isDirectDispatchFeasible_iff] at hf
  rw [isAggDispatchFeasible_iff]
  refine ⟨fun i ↦ ?_, hf.2.1, hf.2.2.1, fun i j ↦ ?_, hf.2.2.2.2⟩
  · rw [hf.1 i]
    have hsum : ∑ j, (max (w i j) 0 - max (-w i j) 0) = ∑ j, w i j :=
      Finset.sum_congr rfl fun j _ ↦ (posPart_sub_negPart (w i j)).1
    rw [Finset.sum_sub_distrib] at hsum
    linarith
  · rw [isAggProsumerFeasible_iff]
    have hw := hf.2.2.2.1 i j
    refine ⟨⟨le_max_right _ _, max_le hw.2 (hC i j).1⟩, le_max_right _ _, ?_⟩
    rcases le_total (w i j) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.2 hle)]
      linarith [hw.1]
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.2 hge)]
      linarith [(hC i j).2]

end AggDispatchDefs

section EfficiencyEquivalence

variable {Node Line : Type*} [Fintype Node]
  {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]

/-- Lifting an optimal direct dispatch `(h*, w*, y*)` via `x* = [w*]⁺`, `d* = [-w*]⁺` yields
an optimal aggregated dispatch. -/
theorem isAggDispatchOpt_posPart_negPart_of_isDirectDispatchOpt
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z)
    {h : Node → ℝ} {w : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    (hopt : IsDirectDispatchOpt Z C u yLo yHi c B f h w y) :
    IsAggDispatchOpt Z C u yLo yHi c B f h
      (fun i j ↦ max (w i j) 0) (fun i j ↦ max (-w i j) 0) y := by
  refine ⟨isAggDispatchFeasible_posPart_negPart_of_isDirectDispatchFeasible hC hopt.feasible, ?_⟩
  intro h' x' d' y' hf'
  rw [socialWelfareA_eq_socialWelfareB, socialWelfareA_eq_socialWelfareB]
  have hsub : (fun i j ↦ max (w i j) 0 - max (-w i j) 0) = w :=
    funext fun i ↦ funext fun j ↦ (posPart_sub_negPart (w i j)).1
  rw [hsub]
  exact hopt.le (isDirectDispatchFeasible_of_isAggDispatchFeasible hf')

/-- Projecting any optimal aggregated dispatch `(h*, x*, d*, y*)` via `w* = x* - d*` yields an
optimal direct dispatch. -/
theorem isDirectDispatchOpt_of_isAggDispatchOpt
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z)
    {h : Node → ℝ} {x d : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    (hopt : IsAggDispatchOpt Z C u yLo yHi c B f h x d y) :
    IsDirectDispatchOpt Z C u yLo yHi c B f h (fun i j ↦ x i j - d i j) y := by
  refine ⟨isDirectDispatchFeasible_of_isAggDispatchFeasible hopt.feasible, ?_⟩
  intro h' w' y' hf'
  rw [← socialWelfareA_eq_socialWelfareB]
  have hle := hopt.le (isAggDispatchFeasible_posPart_negPart_of_isDirectDispatchFeasible hC hf')
  rw [socialWelfareA_eq_socialWelfareB] at hle
  have hsub : (fun i j ↦ max (w' i j) 0 - max (-w' i j) 0) = w' :=
    funext fun i ↦ funext fun j ↦ (posPart_sub_negPart (w' i j)).1
  rwa [hsub] at hle

/-- Market efficiency theorem: under participant regularity, capacity bounds `0 ≤ C ≤ Z`, and
feasibility, an optimal aggregated dispatch exists, achieves the exact same optimal social welfare
`W_A* = W_B*` as the direct model, has the same unique `(h*, x* - d*, y*)`, and satisfies
`(x', d') = ([w*]⁺, [-w*]⁺)` whenever `x' = 0 ∨ d' = 0`. -/
theorem exists_isAggDispatchOpt_and_eff
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    (hu : ∀ i j, IsProsumerUtility Z (u i j))
    (hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j))
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z)
    (hfeas : ∃ h x d y, IsAggDispatchFeasible Z C yLo yHi B f h x d y) :
    ∃ hStar xStar dStar yStar,
      IsAggDispatchOpt Z C u yLo yHi c B f hStar xStar dStar yStar ∧
      IsDirectDispatchOpt Z C u yLo yHi c B f hStar (fun i j ↦ xStar i j - dStar i j) yStar ∧
      (∀ i j, xStar i j = 0 ∨ dStar i j = 0) ∧
      ∀ h' x' d' y', IsAggDispatchOpt Z C u yLo yHi c B f h' x' d' y' →
        ∀ hB wB yB, IsDirectDispatchOpt Z C u yLo yHi c B f hB wB yB →
          socialWelfareA C u c x' d' y' = socialWelfareB C u c wB yB ∧
          h' = hB ∧ (fun i j ↦ x' i j - d' i j) = wB ∧ y' = yB ∧
          ((∀ i j, x' i j = 0 ∨ d' i j = 0) →
            x' = (fun i j ↦ max (wB i j) 0) ∧ d' = (fun i j ↦ max (-wB i j) 0)) := by
  have hfeas_dir : ∃ h w y, IsDirectDispatchFeasible Z C yLo yHi B f h w y := by
    obtain ⟨h₀, x₀, d₀, y₀, hf₀⟩ := hfeas
    exact ⟨h₀, fun i j ↦ x₀ i j - d₀ i j, y₀, isDirectDispatchFeasible_of_isAggDispatchFeasible hf₀⟩
  obtain ⟨⟨hB₀, wB₀, yB₀⟩, hopt₀, huniq⟩ := existsUnique_isDirectDispatchOpt hu hc hfeas_dir
  dsimp only at hopt₀ huniq
  refine ⟨hB₀, fun i j ↦ max (wB₀ i j) 0, fun i j ↦ max (-wB₀ i j) 0, yB₀,
    isAggDispatchOpt_posPart_negPart_of_isDirectDispatchOpt hC hopt₀, ?_,
    fun i j ↦ (posPart_sub_negPart (wB₀ i j)).2.2.2, ?_⟩
  · have hsub : (fun i j ↦ max (wB₀ i j) 0 - max (-wB₀ i j) 0) = wB₀ :=
      funext fun i ↦ funext fun j ↦ (posPart_sub_negPart (wB₀ i j)).1
    rwa [hsub]
  · intro h' x' d' y' hoptA hB wB yB hoptB
    have hoptA_dir := isDirectDispatchOpt_of_isAggDispatchOpt hC hoptA
    have heqA := huniq (h', fun i j ↦ x' i j - d' i j, y') hoptA_dir
    have heqB := huniq (hB, wB, yB) hoptB
    have hh : h' = hB := (congrArg Prod.fst heqA).trans (congrArg Prod.fst heqB).symm
    have hw : (fun i j ↦ x' i j - d' i j) = wB :=
      (congrArg (fun p ↦ p.2.1) heqA).trans (congrArg (fun p ↦ p.2.1) heqB).symm
    have hy : y' = yB := (congrArg (fun p ↦ p.2.2) heqA).trans (congrArg (fun p ↦ p.2.2) heqB).symm
    refine ⟨?_, hh, hw, hy, fun hcomp ↦ ?_⟩
    · rw [socialWelfareA_eq_socialWelfareB, hw, hy]
    · have hfA := hoptA.feasible
      rw [isAggDispatchFeasible_iff] at hfA
      constructor <;> refine funext fun i ↦ funext fun j ↦ ?_
      · have hw_ij : x' i j - d' i j = wB i j := congrFun (congrFun hw i) j
        have hx0 : 0 ≤ x' i j := (isAggProsumerFeasible_iff Z (C i j) (x' i j) (d' i j) |>.1
          (hfA.2.2.2.1 i j)).1.1
        have hd0 : 0 ≤ d' i j := (isAggProsumerFeasible_iff Z (C i j) (x' i j) (d' i j) |>.1
          (hfA.2.2.2.1 i j)).2.1
        rcases hcomp i j with hx_eq | hd_eq
        · rw [hx_eq, zero_sub] at hw_ij
          rw [hx_eq, ← hw_ij, eq_comm, max_eq_right (neg_nonpos.2 hd0)]
        · rw [hd_eq, sub_zero] at hw_ij
          rw [← hw_ij, eq_comm, max_eq_left hx0]
      · have hw_ij : x' i j - d' i j = wB i j := congrFun (congrFun hw i) j
        have hx0 : 0 ≤ x' i j := (isAggProsumerFeasible_iff Z (C i j) (x' i j) (d' i j) |>.1
          (hfA.2.2.2.1 i j)).1.1
        have hd0 : 0 ≤ d' i j := (isAggProsumerFeasible_iff Z (C i j) (x' i j) (d' i j) |>.1
          (hfA.2.2.2.1 i j)).2.1
        rcases hcomp i j with hx_eq | hd_eq
        · rw [hx_eq, zero_sub] at hw_ij
          rw [← hw_ij, neg_neg, eq_comm, max_eq_left hd0]
        · rw [hd_eq, sub_zero] at hw_ij
          rw [hd_eq, ← hw_ij, eq_comm, max_eq_right (neg_nonpos.2 hx0)]

end EfficiencyEquivalence

section AggKKT

variable {Node Line : Type*} [Fintype Node] [Fintype Line]
  {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]

/-- KKT optimality conditions for the ISO's economic dispatch problem under aggregation at a
point with strictly positive residual consumption (`x - d < C`) and upper-interior generation
(`y < yHi`), recording nodal multipliers `lam`, network balance multiplier `γ`, line multipliers
`ν`, prosumer box multipliers `αHi`, `αLo`, `βHi`, `βLo`, and generator lower-box multipliers
`κLo`. -/
def IsAggDispatchKKT (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ)
    (lam : Node → ℝ) (γ : ℝ) (ν : Line → ℝ)
    (αHi αLo βHi βLo : ∀ i, Pros i → ℝ) (κLo : ∀ i, Gen i → ℝ) : Prop :=
  IsAggDispatchFeasible Z C yLo yHi B f h x d y ∧
    (∀ i j, x i j - d i j < C i j) ∧ (∀ i j, y i j < yHi i j) ∧
    (∀ l, 0 ≤ ν l ∧ ν l * ((B *ᵥ h) l - f l) = 0) ∧
    (∀ i, lam i = γ + ∑ l, ν l * B l i) ∧
    (∀ i j, 0 ≤ αHi i j ∧ αHi i j * (x i j - C i j) = 0) ∧
    (∀ i j, 0 ≤ αLo i j ∧ αLo i j * (-x i j) = 0) ∧
    (∀ i j, 0 ≤ βHi i j ∧ βHi i j * (Z - C i j + x i j - d i j) = 0) ∧
    (∀ i j, 0 ≤ βLo i j ∧ βLo i j * (-d i j) = 0) ∧
    (∀ i j, 0 ≤ κLo i j ∧ κLo i j * (yLo i j - y i j) = 0) ∧
    (∀ i j, (if d i j + C i j - x i j = Z then 0 else deriv (u i j) (d i j + C i j - x i j)) +
      αHi i j - αLo i j - βHi i j = lam i) ∧
    (∀ i j, (if d i j + C i j - x i j = Z then 0 else deriv (u i j) (d i j + C i j - x i j)) -
      βHi i j + βLo i j = lam i) ∧
    (∀ i j, (if y i j = yLo i j then 0 else deriv (c i j) (y i j)) - κLo i j = lam i)

theorem isAggDispatchKKT_def (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ)
    (lam : Node → ℝ) (γ : ℝ) (ν : Line → ℝ)
    (αHi αLo βHi βLo : ∀ i, Pros i → ℝ) (κLo : ∀ i, Gen i → ℝ) :
    IsAggDispatchKKT Z C u yLo yHi c B f h x d y lam γ ν αHi αLo βHi βLo κLo =
      (IsAggDispatchFeasible Z C yLo yHi B f h x d y ∧
        (∀ i j, x i j - d i j < C i j) ∧ (∀ i j, y i j < yHi i j) ∧
        (∀ l, 0 ≤ ν l ∧ ν l * ((B *ᵥ h) l - f l) = 0) ∧
        (∀ i, lam i = γ + ∑ l, ν l * B l i) ∧
        (∀ i j, 0 ≤ αHi i j ∧ αHi i j * (x i j - C i j) = 0) ∧
        (∀ i j, 0 ≤ αLo i j ∧ αLo i j * (-x i j) = 0) ∧
        (∀ i j, 0 ≤ βHi i j ∧ βHi i j * (Z - C i j + x i j - d i j) = 0) ∧
        (∀ i j, 0 ≤ βLo i j ∧ βLo i j * (-d i j) = 0) ∧
        (∀ i j, 0 ≤ κLo i j ∧ κLo i j * (yLo i j - y i j) = 0) ∧
        (∀ i j,
          (if d i j + C i j - x i j = Z then 0 else deriv (u i j) (d i j + C i j - x i j)) +
            αHi i j - αLo i j - βHi i j = lam i) ∧
        (∀ i j,
          (if d i j + C i j - x i j = Z then 0 else deriv (u i j) (d i j + C i j - x i j)) -
            βHi i j + βLo i j = lam i) ∧
        (∀ i j, (if y i j = yLo i j then 0 else deriv (c i j) (y i j)) - κLo i j = lam i)) := rfl

@[simp, grind =]
theorem isAggDispatchKKT_iff (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (x d : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ)
    (lam : Node → ℝ) (γ : ℝ) (ν : Line → ℝ)
    (αHi αLo βHi βLo : ∀ i, Pros i → ℝ) (κLo : ∀ i, Gen i → ℝ) :
    IsAggDispatchKKT Z C u yLo yHi c B f h x d y lam γ ν αHi αLo βHi βLo κLo ↔
      IsAggDispatchFeasible Z C yLo yHi B f h x d y ∧
        (∀ i j, x i j - d i j < C i j) ∧ (∀ i j, y i j < yHi i j) ∧
        (∀ l, 0 ≤ ν l ∧ ν l * ((B *ᵥ h) l - f l) = 0) ∧
        (∀ i, lam i = γ + ∑ l, ν l * B l i) ∧
        (∀ i j, 0 ≤ αHi i j ∧ αHi i j * (x i j - C i j) = 0) ∧
        (∀ i j, 0 ≤ αLo i j ∧ αLo i j * (-x i j) = 0) ∧
        (∀ i j, 0 ≤ βHi i j ∧ βHi i j * (Z - C i j + x i j - d i j) = 0) ∧
        (∀ i j, 0 ≤ βLo i j ∧ βLo i j * (-d i j) = 0) ∧
        (∀ i j, 0 ≤ κLo i j ∧ κLo i j * (yLo i j - y i j) = 0) ∧
        (∀ i j,
          (if d i j + C i j - x i j = Z then 0 else deriv (u i j) (d i j + C i j - x i j)) +
            αHi i j - αLo i j - βHi i j = lam i) ∧
        (∀ i j,
          (if d i j + C i j - x i j = Z then 0 else deriv (u i j) (d i j + C i j - x i j)) -
            βHi i j + βLo i j = lam i) ∧
        (∀ i j, (if y i j = yLo i j then 0 else deriv (c i j) (y i j)) - κLo i j = lam i) :=
  Iff.rfl

/-- Lifting direct dispatch KKT conditions to aggregated dispatch KKT conditions at
`x = [w]⁺`, `d = [-w]⁺` under `0 ≤ C < Z`. -/
theorem isAggDispatchKKT_of_isDirectDispatchKKT
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {h : Node → ℝ} {w : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    {lam : Node → ℝ} {γ : ℝ} {ν : Line → ℝ}
    {μLo : ∀ i, Pros i → ℝ} {κLo : ∀ i, Gen i → ℝ}
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j < Z)
    (hkkt : IsDirectDispatchKKT Z C u yLo yHi c B f h w y lam γ ν μLo κLo) :
    IsAggDispatchKKT Z C u yLo yHi c B f h
      (fun i j ↦ max (w i j) 0) (fun i j ↦ max (-w i j) 0) y
      lam γ ν (fun _ _ ↦ 0) (fun _ _ ↦ 0) μLo (fun _ _ ↦ 0) κLo := by
  rw [isDirectDispatchKKT_iff] at hkkt
  obtain ⟨hf, hw_lt, hy_lt, hν, hlam, hμ, hκ, hstat_u, hstat_c⟩ := hkkt
  have hC_le : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z := fun i j ↦ ⟨(hC i j).1, (hC i j).2.le⟩
  have hf_agg := isAggDispatchFeasible_posPart_negPart_of_isDirectDispatchFeasible hC_le hf
  have hsub : ∀ i j, max (w i j) 0 - max (-w i j) 0 = w i j :=
    fun i j ↦ (posPart_sub_negPart (w i j)).1
  have harg : ∀ i j, max (-w i j) 0 + C i j - max (w i j) 0 = C i j - w i j := fun i j ↦ by
    have h := hsub i j; linarith
  have hif : ∀ i j, (C i j - w i j = Z) ↔ (w i j = C i j - Z) :=
    fun i j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [isAggDispatchKKT_iff]
  refine ⟨hf_agg, fun i j ↦ by rw [hsub i j]; exact hw_lt i j, hy_lt, hν, hlam,
    fun _ _ ↦ ⟨le_rfl, zero_mul _⟩, fun _ _ ↦ ⟨le_rfl, zero_mul _⟩,
    fun i j ↦ ⟨(hμ i j).1, ?_⟩, fun _ _ ↦ ⟨le_rfl, zero_mul _⟩, hκ,
    fun i j ↦ ?_, fun i j ↦ ?_, hstat_c⟩
  · have hc0 := (hμ i j).2
    have heq : Z - C i j + max (w i j) 0 - max (-w i j) 0 = -(C i j - Z - w i j) := by
      have h := hsub i j; linarith
    rw [heq]; linarith
  · have hst := hstat_u i j
    rw [harg i j]
    simp only [hif i j]
    linarith
  · have hst := hstat_u i j
    rw [harg i j]
    simp only [hif i j]
    linarith

/-- Given aggregated KKT multipliers with strictly positive nodal prices `0 < lam i`, every
prosumer and generator satisfies the marginal first-order conditions, the Stackelberg equilibrium
holds at `lam`, and any complementary `(x*, d*)` (`x* = 0 ∨ d* = 0`) equals the canonical
prosumer optimal response and achieves optimal aggregator profit. -/
theorem aggCompetitiveEquilibrium_of_lam_pos
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {hStar : Node → ℝ} {xStar dStar : ∀ i, Pros i → ℝ} {yStar : ∀ i, Gen i → ℝ}
    {lam : Node → ℝ} {γ : ℝ} {ν : Line → ℝ}
    {αHi αLo βHi βLo : ∀ i, Pros i → ℝ} {κLo : ∀ i, Gen i → ℝ}
    (hu : ∀ i j, IsProsumerUtility Z (u i j))
    (hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j))
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z)
    (hkkt : IsAggDispatchKKT Z C u yLo yHi c B f hStar xStar dStar yStar
      lam γ ν αHi αLo βHi βLo κLo)
    (hlam_pos : ∀ i, 0 < lam i) :
    let PStar : ∀ i, Pros i → ℝ := fun i j ↦ aggregatorOptimalP Z (C i j) (lam i) (u i j)
    let pStar : ∀ i, Pros i → ℝ := fun i _ ↦ lam i
    (∀ i j, dStar i j + C i j - xStar i j ∈ Ioo 0 Z ∧
      deriv (u i j) (dStar i j + C i j - xStar i j) = lam i ∧
      xStar i j - dStar i j = C i j - utilityInv (u i j) Z (lam i) ∧
      βHi i j = 0 ∧ βLo i j = 0 ∧
      ((xStar i j = 0 ∨ dStar i j = 0) →
        xStar i j = aggProsumerOptX Z (C i j) (PStar i j) (pStar i j) (u i j) ∧
        dStar i j = aggProsumerOptD Z (C i j) (pStar i j) (lam i) (u i j) ∧
        IsMaxOn (fun q : ℝ × ℝ ↦
          aggProsumerPayoff (C i j) (PStar i j) (pStar i j) (lam i) (u i j) q.1 q.2)
          (aggProsumerFeasibleSet Z (C i j)) (xStar i j, dStar i j) ∧
        ∀ P p : ℝ, 0 ≤ P → 0 ≤ p →
          aggregatorAgentProfit (lam i) P p
            (aggProsumerBestResponse Z (C i j) P p (lam i) (u i j)).1 ≤
            aggregatorAgentProfit (lam i) (PStar i j) (pStar i j) (xStar i j))) ∧
    IsStackelbergEquilibrium Z C u lam PStar pStar
      (fun P p i j ↦ (aggProsumerBestResponse Z (C i j) (P i j) (p i j) (lam i) (u i j)).1)
      (fun P p i j ↦ (aggProsumerBestResponse Z (C i j) (P i j) (p i j) (lam i) (u i j)).2) ∧
    (∀ i j, yStar i j ∈ Ioo (yLo i j) (yHi i j) ∧ deriv (c i j) (yStar i j) = lam i ∧
      IsMaxOn (directGeneratorPayoff (lam i) (c i j))
        (Icc (yLo i j) (yHi i j)) (yStar i j) ∧ κLo i j = 0) := by
  rw [isAggDispatchKKT_iff] at hkkt
  obtain ⟨hfeas, hxw_lt, hy_lt, _, _, hαHi, hαLo, hβHi, hβLo, hκ, hstat_x, hstat_d, hstat_c⟩ :=
    hkkt
  rw [isAggDispatchFeasible_iff] at hfeas
  have hstack := stackelbergEquilibrium_of_pos hu hC hlam_pos
  refine ⟨fun i j ↦ ?_, hstack.1, fun i j ↦ ?_⟩
  · have hf_ij := hfeas.2.2.2.1 i j
    have hz_mem := hf_ij.consumption_mem_Icc
    have hz_pos : 0 < dStar i j + C i j - xStar i j := by linarith [hxw_lt i j]
    have hz_ne : dStar i j + C i j - xStar i j ≠ Z := by
      intro heq
      have hst_d := hstat_d i j
      have hst_x := hstat_x i j
      rw [ite_eq_left heq] at hst_d hst_x
      rcases lt_or_eq_of_le (hC i j).2 with hCZ | hCZ
      · have hd_pos : 0 < dStar i j := by
          have hx0 := (isAggProsumerFeasible_iff Z (C i j) (xStar i j) (dStar i j) |>.1
            hf_ij).1.1
          linarith
        have hβLo0 : βLo i j = 0 :=
          (mul_eq_zero.1 (hβLo i j).2).resolve_right (neg_ne_zero.2 hd_pos.ne')
        linarith [(hβHi i j).1, hlam_pos i]
      · have hC_pos : 0 < C i j := by rw [hCZ]; exact (hu i j).z_pos
        rcases lt_or_eq_of_le (isAggProsumerFeasible_iff Z (C i j) (xStar i j) (dStar i j) |>.1
            hf_ij).1.2 with hxC | hxC
        · have hαHi0 : αHi i j = 0 :=
            (mul_eq_zero.1 (hαHi i j).2).resolve_right (sub_ne_zero.2 hxC.ne)
          linarith [(hαLo i j).1, (hβHi i j).1, hlam_pos i]
        · have hd_pos : 0 < dStar i j := by linarith [hC_pos]
          have hβLo0 : βLo i j = 0 :=
            (mul_eq_zero.1 (hβLo i j).2).resolve_right (neg_ne_zero.2 hd_pos.ne')
          linarith [(hβHi i j).1, hlam_pos i]
    have hz_ioo : dStar i j + C i j - xStar i j ∈ Ioo 0 Z :=
      ⟨hz_pos, lt_of_le_of_ne hz_mem.2 hz_ne⟩
    have hβHi0 : βHi i j = 0 := by
      refine (mul_eq_zero.1 (hβHi i j).2).resolve_right ?_
      intro heq; apply hz_ne; linarith
    have hβLo0 : βLo i j = 0 := by
      by_contra hne
      have hd0 : dStar i j = 0 := by
        have h := (mul_eq_zero.1 (hβLo i j).2).resolve_left hne
        linarith
      have hsub : αHi i j - αLo i j = βLo i j := by linarith [hstat_x i j, hstat_d i j]
      have hαHi_pos : 0 < αHi i j := by
        have hβ_pos : 0 < βLo i j := lt_of_le_of_ne (hβLo i j).1 (Ne.symm hne)
        linarith [(hαLo i j).1]
      have hxC : xStar i j = C i j := by
        have h := (mul_eq_zero.1 (hαHi i j).2).resolve_left hαHi_pos.ne'
        linarith
      linarith
    have hdu : deriv (u i j) (dStar i j + C i j - xStar i j) = lam i := by
      have hst := hstat_d i j
      rwa [ite_eq_right hz_ne, hβHi0, hβLo0, sub_zero, add_zero] at hst
    have hw_eq : xStar i j - dStar i j = C i j - utilityInv (u i j) Z (lam i) := by
      have h := utilityInv_eq_of_deriv_eq (hu i j) (hlam_pos i) hz_ioo hdu
      linarith
    refine ⟨hz_ioo, hdu, hw_eq, hβHi0, hβLo0, fun hcomp ↦ ?_⟩
    have hx_pos_part : xStar i j = max (C i j - utilityInv (u i j) Z (lam i)) 0 := by
      have hx0 := (isAggProsumerFeasible_iff Z (C i j) (xStar i j) (dStar i j) |>.1 hf_ij).1.1
      have hd0 := (isAggProsumerFeasible_iff Z (C i j) (xStar i j) (dStar i j) |>.1 hf_ij).2.1
      rcases hcomp with hx_eq | hd_eq
      · rw [hx_eq, zero_sub] at hw_eq
        rw [hx_eq, ← hw_eq, eq_comm, max_eq_right (neg_nonpos.2 hd0)]
      · rw [hd_eq, sub_zero] at hw_eq
        rw [hw_eq, eq_comm, max_eq_left (by linarith)]
    have hd_neg_part : dStar i j = max (utilityInv (u i j) Z (lam i) - C i j) 0 := by
      have hx0 := (isAggProsumerFeasible_iff Z (C i j) (xStar i j) (dStar i j) |>.1 hf_ij).1.1
      have hd0 := (isAggProsumerFeasible_iff Z (C i j) (xStar i j) (dStar i j) |>.1 hf_ij).2.1
      rcases hcomp with hx_eq | hd_eq
      · rw [hx_eq, zero_sub] at hw_eq
        rw [show utilityInv (u i j) Z (lam i) - C i j = dStar i j by linarith, eq_comm,
          max_eq_left hd0]
      · rw [hd_eq, sub_zero] at hw_eq
        rw [hd_eq, show utilityInv (u i j) Z (lam i) - C i j = -xStar i j by linarith, eq_comm,
          max_eq_right (neg_nonpos.2 hx0)]
    have hbr_x := hstack.2.1 i j
    have hbr_d := hstack.2.2 i j
    dsimp only at hbr_x hbr_d
    rw [aggProsumerBestResponse_eq_opt (hlam_pos i) le_rfl] at hbr_x hbr_d
    have hx_opt : xStar i j = aggProsumerOptX Z (C i j)
        (aggregatorOptimalP Z (C i j) (lam i) (u i j)) (lam i) (u i j) :=
      hx_pos_part.trans hbr_x.symm
    have hd_opt : dStar i j = aggProsumerOptD Z (C i j) (lam i) (lam i) (u i j) :=
      hd_neg_part.trans hbr_d.symm
    refine ⟨hx_opt, hd_opt, ?_, fun P p hP hp ↦ ?_⟩
    · rw [hx_opt, hd_opt]
      exact (isMaxOn_aggProsumerOpt (hu i j) (hC i j).1 (hC i j).2 (hlam_pos i) le_rfl
        (by dsimp only; rw [aggregatorOptimalP_def]; exact le_max_right _ _)).2.1
    · have hx_br : xStar i j = (aggProsumerBestResponse Z (C i j)
          (aggregatorOptimalP Z (C i j) (lam i) (u i j)) (lam i) (lam i) (u i j)).1 := by
        rw [aggProsumerBestResponse_eq_opt (hlam_pos i) le_rfl]; exact hx_opt
      rw [hx_br]
      rcases le_or_gt (C i j) (utilityInv (u i j) Z (lam i)) with hCz | hzC
      · have hle := aggProfit_le_zero_of_le (hu i j) (hC i j).1 (hC i j).2 (hlam_pos i) hCz hP hp
        have heq := aggProfit_eq_zero_of_le (hu i j)
          (P := aggregatorOptimalP Z (C i j) (lam i) (u i j)) hCz (hlam_pos i).le le_rfl
        linarith
      · exact (aggOptimal_isMax (hu i j) (hC i j).1 (hC i j).2 (hlam_pos i) hzC).2.2.2
          P p hP hp
  · have hy_ne : yStar i j ≠ yLo i j := by
      intro heq; have hst := hstat_c i j; rw [ite_eq_left heq] at hst
      linarith [(hκ i j).1, hlam_pos i]
    have hy_ioo : yStar i j ∈ Ioo (yLo i j) (yHi i j) :=
      ⟨lt_of_le_of_ne (hfeas.2.2.2.2 i j).1 (Ne.symm hy_ne), hy_lt i j⟩
    have hκ0 : κLo i j = 0 :=
      (mul_eq_zero.1 (hκ i j).2).resolve_right (sub_ne_zero.2 (Ne.symm hy_ne))
    have hdc : deriv (c i j) (yStar i j) = lam i := by
      have hst := hstat_c i j; rwa [ite_eq_right hy_ne, hκ0, sub_zero] at hst
    have hinv : yStar i j = costInv (c i j) (yLo i j) (yHi i j) (lam i) :=
      (costInv_eq_of_deriv_eq (hc i j) (hlam_pos i) hy_ioo hdc).symm
    exact ⟨hy_ioo, hdc,
      (isMaxOn_directGeneratorPayoff_iff (hc i j) (hlam_pos i) (hfeas.2.2.2.2 i j)).2 hinv,
      hκ0⟩

/-- In an uncongested network (`(B *ᵥ h*) l < f l` for all lines `l`) with `0 ≤ C < Z` and at
least one market participant, the aggregated dispatch `(h*, x*, d*, y*)` with `x* = [w*]⁺` and
`d* = [-w*]⁺` achieves social welfare `W_A* = W_B*`, satisfies the aggregated KKT conditions with
strictly positive uniform nodal prices `lam i = γ > 0`, matches the prosumer and generator
best-response rules, maximizes aggregator profit, and forms a Stackelberg equilibrium. -/
theorem aggCompetitiveEquilibrium_of_uncongested
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {hStar : Node → ℝ} {wStar : ∀ i, Pros i → ℝ} {yStar : ∀ i, Gen i → ℝ}
    (hu : ∀ i j, IsProsumerUtility Z (u i j))
    (hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j))
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j < Z)
    (hstrict : IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f)
    (hopt : IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar)
    (hagent : (∃ i, Nonempty (Pros i)) ∨ (∃ i, Nonempty (Gen i)))
    (huncong : ∀ l, (B *ᵥ hStar) l < f l) :
    let xStar : ∀ i, Pros i → ℝ := fun i j ↦ max (wStar i j) 0
    let dStar : ∀ i, Pros i → ℝ := fun i j ↦ max (-wStar i j) 0
    IsAggDispatchOpt Z C u yLo yHi c B f hStar xStar dStar yStar ∧
    socialWelfareA C u c xStar dStar yStar = socialWelfareB C u c wStar yStar ∧
    ∃ lam γ ν αHi αLo βHi βLo κLo,
      IsAggDispatchKKT Z C u yLo yHi c B f hStar xStar dStar yStar
        lam γ ν αHi αLo βHi βLo κLo ∧
      ν = 0 ∧ (∀ i, lam i = γ) ∧ 0 < γ ∧ (∀ i, 0 < lam i) ∧
      (let PStar : ∀ i, Pros i → ℝ := fun i j ↦ aggregatorOptimalP Z (C i j) (lam i) (u i j)
       let pStar : ∀ i, Pros i → ℝ := fun i _ ↦ lam i
       (∀ i j,
         xStar i j = aggProsumerOptX Z (C i j) (PStar i j) (pStar i j) (u i j) ∧
         dStar i j = aggProsumerOptD Z (C i j) (pStar i j) (lam i) (u i j) ∧
         IsMaxOn (fun q : ℝ × ℝ ↦
           aggProsumerPayoff (C i j) (PStar i j) (pStar i j) (lam i) (u i j) q.1 q.2)
           (aggProsumerFeasibleSet Z (C i j)) (xStar i j, dStar i j) ∧
         ∀ P p : ℝ, 0 ≤ P → 0 ≤ p →
           aggregatorAgentProfit (lam i) P p
             (aggProsumerBestResponse Z (C i j) P p (lam i) (u i j)).1 ≤
             aggregatorAgentProfit (lam i) (PStar i j) (pStar i j) (xStar i j)) ∧
       IsStackelbergEquilibrium Z C u lam PStar pStar
         (fun P p i j ↦ (aggProsumerBestResponse Z (C i j) (P i j) (p i j) (lam i) (u i j)).1)
         (fun P p i j ↦ (aggProsumerBestResponse Z (C i j) (P i j) (p i j) (lam i) (u i j)).2)) ∧
      (∀ i j, yStar i j ∈ Ioo (yLo i j) (yHi i j) ∧ deriv (c i j) (yStar i j) = lam i ∧
        IsMaxOn (directGeneratorPayoff (lam i) (c i j))
          (Icc (yLo i j) (yHi i j)) (yStar i j) ∧ κLo i j = 0) := by
  let xStar : ∀ i, Pros i → ℝ := fun i j ↦ max (wStar i j) 0
  let dStar : ∀ i, Pros i → ℝ := fun i j ↦ max (-wStar i j) 0
  have hC_le : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z := fun i j ↦ ⟨(hC i j).1, (hC i j).2.le⟩
  have hopt_agg := isAggDispatchOpt_posPart_negPart_of_isDirectDispatchOpt hC_le hopt
  have hW : socialWelfareA C u c xStar dStar yStar = socialWelfareB C u c wStar yStar := by
    rw [socialWelfareA_eq_socialWelfareB]
    have hsub : (fun i j ↦ xStar i j - dStar i j) = wStar :=
      funext fun i ↦ funext fun j ↦ (posPart_sub_negPart (wStar i j)).1
    rw [hsub]
  obtain ⟨lam, γ, ν, μLo, κLo, hkkt_dir, hν0, hlam_eq, hγ_pos, _, _⟩ :=
    competitiveEquilibrium_of_uncongested hu hc hstrict hopt hagent huncong
  have hkkt_agg := isAggDispatchKKT_of_isDirectDispatchKKT hC hkkt_dir
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by rw [hlam_eq i]; exact hγ_pos
  obtain ⟨hce_p, hstack, hce_g⟩ :=
    aggCompetitiveEquilibrium_of_lam_pos hu hc hC_le hkkt_agg hlam_pos
  refine ⟨hopt_agg, hW, lam, γ, ν, fun _ _ ↦ 0, fun _ _ ↦ 0, μLo, fun _ _ ↦ 0, κLo,
    hkkt_agg, hν0, hlam_eq, hγ_pos, hlam_pos, ⟨fun i j ↦ ?_, hstack⟩, hce_g⟩
  have hcomp : xStar i j = 0 ∨ dStar i j = 0 := (posPart_sub_negPart (wStar i j)).2.2.2
  exact (hce_p i j).2.2.2.2.2 hcomp

end AggKKT

end AggDispatch

end Papers.arxiv_2103_14254
