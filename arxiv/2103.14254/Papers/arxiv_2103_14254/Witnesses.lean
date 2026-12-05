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
public import Papers.arxiv_2103_14254.EfficientModel
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Canonical Regular Witnesses and 2-Node Network Equilibrium

Provides explicit square-root utility and generator cost functions satisfying `IsProsumerUtility`
and `IsGeneratorCost`, together with a concrete 2-node, 1-line intended-domain network witness
jointly inhabiting every assumption and theorem from Sections II–III of *On Efficient Aggregation
of Distributed Energy Resources* (`arXiv:2103.14254`).

## Main declarations

- `Papers.arxiv_2103_14254.sqrtUtility`,
  `Papers.arxiv_2103_14254.hasDerivAt_sqrtUtility`,
  `Papers.arxiv_2103_14254.isProsumerUtility_sqrtUtility`
- `Papers.arxiv_2103_14254.sqrtGenCost`,
  `Papers.arxiv_2103_14254.hasDerivAt_sqrtGenCost`,
  `Papers.arxiv_2103_14254.isGeneratorCost_sqrtGenCost`
- `Papers.arxiv_2103_14254.fin2_efficientAggregation_witness`

## Source correspondence

- ``, ``, ``, ``,
  ``, ``: `sqrtUtility`, `sqrtGenCost`,
  `fin2_efficientAggregation_witness`
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators

namespace Papers.arxiv_2103_14254

section CanonicalWitnesses

/-- Canonical square-root prosumer utility `u(z) = 2 √z - z / √Z` on `[0, Z]`. -/
noncomputable def sqrtUtility (Z z : ℝ) : ℝ :=
  2 * Real.sqrt z - z / Real.sqrt Z

theorem sqrtUtility_def (Z z : ℝ) :
    sqrtUtility Z z = 2 * Real.sqrt z - z / Real.sqrt Z := rfl

/-- Derivative of `sqrtUtility Z` at any strictly positive consumption level `z > 0`. -/
theorem hasDerivAt_sqrtUtility (Z : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (sqrtUtility Z) (1 / Real.sqrt z - 1 / Real.sqrt Z) z := by
  have h1 : HasDerivAt (fun t ↦ 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt z))) z :=
    (Real.hasDerivAt_sqrt hz.ne').const_mul 2
  have h2 : HasDerivAt (fun t ↦ t / Real.sqrt Z) (1 / Real.sqrt Z) z :=
    (hasDerivAt_id z).div_const (Real.sqrt Z)
  convert h1.sub h2 using 1
  · ext t; rw [sqrtUtility_def, Pi.sub_apply]
  · have hsz : Real.sqrt z ≠ 0 := (Real.sqrt_pos.2 hz).ne'; field_simp

/-- `sqrtUtility Z` satisfies `IsProsumerUtility Z` whenever `0 < Z`. -/
theorem isProsumerUtility_sqrtUtility {Z : ℝ} (hZ : 0 < Z) :
    IsProsumerUtility Z (sqrtUtility Z) := by
  have hcont : ContinuousOn (sqrtUtility Z) (Icc 0 Z) :=
    ((Real.continuous_sqrt.const_mul 2).sub
      (continuous_id.div_const (Real.sqrt Z))).continuousOn
  have hdiff : DifferentiableOn ℝ (sqrtUtility Z) (Ioo 0 Z) := fun z hz ↦
    (hasDerivAt_sqrtUtility Z hz.1).differentiableAt.differentiableWithinAt
  have hderiv : ∀ z, 0 < z → deriv (sqrtUtility Z) z = 1 / Real.sqrt z - 1 / Real.sqrt Z :=
    fun z hz ↦ (hasDerivAt_sqrtUtility Z hz).deriv
  have hmono : MonotoneOn (sqrtUtility Z) (Icc 0 Z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Z) hcont
      (by rw [interior_Icc]; exact hdiff) fun z hz ↦ ?_
    rw [interior_Icc] at hz; rw [hderiv z hz.1]
    have hdiv : 1 / Real.sqrt Z < 1 / Real.sqrt z :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hz.1) (Real.sqrt_lt_sqrt hz.1.le hz.2)
    linarith
  have hconc : StrictConcaveOn ℝ (Icc 0 Z) (sqrtUtility Z) := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 Z) hcont fun z₁ hz₁ z₂ hz₂ hlt ↦ ?_
    rw [interior_Icc] at hz₁ hz₂; rw [hderiv z₁ hz₁.1, hderiv z₂ hz₂.1]
    have hdiv : 1 / Real.sqrt z₂ < 1 / Real.sqrt z₁ :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hz₁.1) (Real.sqrt_lt_sqrt hz₁.1.le hlt)
    linarith
  have htend0 : Tendsto (deriv (sqrtUtility Z)) (𝓝[>] 0) atTop := by
    have hsqrt_tend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hz ↦ Real.sqrt_pos.2 hz⟩
    have hsub : Tendsto (fun z : ℝ ↦ 1 / Real.sqrt z - 1 / Real.sqrt Z) (𝓝[>] 0) atTop := by
      simpa [one_div, sub_eq_add_neg] using
        (tendsto_inv_nhdsGT_zero.comp hsqrt_tend).atTop_add tendsto_const_nhds
    exact hsub.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hderiv z hz).symm)
  have htendZ : Tendsto (deriv (sqrtUtility Z)) (𝓝[<] Z) (𝓝 0) := by
    have hcontZ : ContinuousAt (fun z : ℝ ↦ 1 / Real.sqrt z - 1 / Real.sqrt Z) Z :=
      (continuousAt_const.div Real.continuous_sqrt.continuousAt
        (Real.sqrt_pos.2 hZ).ne').sub continuousAt_const
    have hlim : Tendsto (fun z : ℝ ↦ 1 / Real.sqrt z - 1 / Real.sqrt Z) (𝓝[<] Z) (𝓝 0) := by
      simpa [sub_self] using hcontZ.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' (by filter_upwards [Ioo_mem_nhdsLT hZ] with z hz using (hderiv z hz.1).symm)
  rw [isProsumerUtility_iff]
  exact ⟨hZ, hmono, hconc, hcont, hdiff, htend0, htendZ⟩

/-- Canonical square-root generator cost `c(y) = -2 √(yHi - y) - y / √(yHi - yLo)` on
`[yLo, yHi]`. -/
noncomputable def sqrtGenCost (yLo yHi y : ℝ) : ℝ :=
  -2 * Real.sqrt (yHi - y) - y / Real.sqrt (yHi - yLo)

theorem sqrtGenCost_def (yLo yHi y : ℝ) :
    sqrtGenCost yLo yHi y = -2 * Real.sqrt (yHi - y) - y / Real.sqrt (yHi - yLo) := rfl

/-- Derivative of `sqrtGenCost yLo yHi` at any generation level `y < yHi`. -/
theorem hasDerivAt_sqrtGenCost (yLo yHi : ℝ) {y : ℝ} (hy : y < yHi) :
    HasDerivAt (sqrtGenCost yLo yHi)
      (1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo)) y := by
  have hsub : HasDerivAt (fun t ↦ yHi - t) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub yHi
  have hsqrt : HasDerivAt (fun t ↦ -2 * Real.sqrt (yHi - t))
      (-2 * ((-1) / (2 * Real.sqrt (yHi - y)))) y :=
    (hsub.sqrt (sub_pos.2 hy).ne').const_mul (-2)
  have hlin : HasDerivAt (fun t ↦ t / Real.sqrt (yHi - yLo)) (1 / Real.sqrt (yHi - yLo)) y :=
    (hasDerivAt_id y).div_const (Real.sqrt (yHi - yLo))
  convert hsqrt.sub hlin using 1
  · ext t; rw [sqrtGenCost_def, Pi.sub_apply]
  · have hsy : Real.sqrt (yHi - y) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hy)).ne'; field_simp

/-- `sqrtGenCost yLo yHi` satisfies `IsGeneratorCost yLo yHi` whenever `yLo < yHi`. -/
theorem isGeneratorCost_sqrtGenCost {yLo yHi : ℝ} (hlt : yLo < yHi) :
    IsGeneratorCost yLo yHi (sqrtGenCost yLo yHi) := by
  have hcont : ContinuousOn (sqrtGenCost yLo yHi) (Icc yLo yHi) :=
    (((continuous_const.sub continuous_id).sqrt.const_mul (-2)).sub
      (continuous_id.div_const (Real.sqrt (yHi - yLo)))).continuousOn
  have hdiff : DifferentiableOn ℝ (sqrtGenCost yLo yHi) (Ioo yLo yHi) := fun y hy ↦
    (hasDerivAt_sqrtGenCost yLo yHi hy.2).differentiableAt.differentiableWithinAt
  have hderiv : ∀ y, y < yHi →
      deriv (sqrtGenCost yLo yHi) y = 1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo) :=
    fun y hy ↦ (hasDerivAt_sqrtGenCost yLo yHi hy).deriv
  have hmono : MonotoneOn (sqrtGenCost yLo yHi) (Icc yLo yHi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc yLo yHi) hcont
      (by rw [interior_Icc]; exact hdiff) fun y hy ↦ ?_
    rw [interior_Icc] at hy; rw [hderiv y hy.2]
    have hdiv : 1 / Real.sqrt (yHi - yLo) < 1 / Real.sqrt (yHi - y) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (sub_pos.2 hy.2))
        (Real.sqrt_lt_sqrt (sub_pos.2 hy.2).le (by linarith [hy.1]))
    linarith
  have hconv : StrictConvexOn ℝ (Icc yLo yHi) (sqrtGenCost yLo yHi) := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc yLo yHi) hcont
      fun y₁ hy₁ y₂ hy₂ _ ↦ ?_
    rw [interior_Icc] at hy₁ hy₂; rw [hderiv y₁ hy₁.2, hderiv y₂ hy₂.2]
    have hdiv : 1 / Real.sqrt (yHi - y₁) < 1 / Real.sqrt (yHi - y₂) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (sub_pos.2 hy₂.2))
        (Real.sqrt_lt_sqrt (sub_pos.2 hy₂.2).le (by linarith))
    linarith
  have htendLo : Tendsto (deriv (sqrtGenCost yLo yHi)) (𝓝[>] yLo) (𝓝 0) := by
    have hcontLo : ContinuousAt
        (fun y : ℝ ↦ 1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo)) yLo :=
      (continuousAt_const.div
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id))
        (Real.sqrt_pos.2 (sub_pos.2 hlt)).ne').sub continuousAt_const
    have hlim : Tendsto
        (fun y : ℝ ↦ 1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo)) (𝓝[>] yLo) (𝓝 0) := by
      simpa [sub_self] using hcontLo.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' (by filter_upwards [Ioo_mem_nhdsGT hlt] with y hy using (hderiv y hy.2).symm)
  have htendHi : Tendsto (deriv (sqrtGenCost yLo yHi)) (𝓝[<] yHi) atTop := by
    have hgap : Tendsto (fun y : ℝ ↦ yHi - y) (𝓝[<] yHi) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have h0 : Tendsto (fun y : ℝ ↦ yHi - y) (𝓝[<] yHi) (𝓝 (yHi - yHi)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      exact ⟨by simpa [sub_self] using h0,
        eventually_nhdsWithin_of_forall fun _ hy ↦ sub_pos.2 hy⟩
    have hsqrt_tend : Tendsto (fun y : ℝ ↦ Real.sqrt (yHi - y)) (𝓝[<] yHi) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have h0 : Tendsto (fun y : ℝ ↦ Real.sqrt (yHi - y)) (𝓝[<] yHi) (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp (hgap.mono_right nhdsWithin_le_nhds)
      exact ⟨by simpa using h0,
        eventually_nhdsWithin_of_forall fun _ hy ↦ Real.sqrt_pos.2 (sub_pos.2 hy)⟩
    have hsub : Tendsto
        (fun y : ℝ ↦ 1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo)) (𝓝[<] yHi) atTop := by
      simpa [one_div, sub_eq_add_neg] using
        (tendsto_inv_nhdsGT_zero.comp hsqrt_tend).atTop_add tendsto_const_nhds
    exact hsub.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hderiv y hy).symm)
  rw [isGeneratorCost_iff]
  exact ⟨hlt, hmono, hconv, hcont, hdiff, htendLo, htendHi⟩

/-- Concrete 2-node, 1-line intended-domain witness inhabiting all participant assumptions, strict
box feasibility, unique direct dispatch optimality, uncongestedness from box bounds, competitive
equilibrium, market efficiency equivalence, and Stackelberg equilibrium. -/
theorem fin2_efficientAggregation_witness :
    let Z : ℝ := 10
    let C : ∀ _ : Fin 2, Fin 1 → ℝ := fun i _ ↦ if i = 0 then 8 else 2
    let u : ∀ _ : Fin 2, Fin 1 → ℝ → ℝ := fun _ _ ↦ sqrtUtility 10
    let yLo : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ _ ↦ 0
    let yHi : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ _ ↦ 10
    let c : ∀ _ : Fin 2, Fin 1 → ℝ → ℝ := fun _ _ ↦ sqrtGenCost 0 10
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ i ↦ if i = 0 then (1 : ℝ) else -1
    let f : Fin 1 → ℝ := fun _ ↦ 50
    (∀ i j, IsProsumerUtility Z (u i j)) ∧
    (∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j)) ∧
    (∀ i j, 0 ≤ C i j ∧ C i j < Z) ∧
    IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f ∧
    (∃! sol : (Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ),
      IsDirectDispatchOpt Z C u yLo yHi c B f sol.1 sol.2.1 sol.2.2) ∧
    (∃ hStar wStar yStar,
      IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar ∧
      (∀ l, (B *ᵥ hStar) l < f l) ∧
      (∃ lam γ ν μLo κLo,
        IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo ∧
        ν = 0 ∧ (∀ i, lam i = γ) ∧ 0 < γ ∧
        (∀ i j, wStar i j ∈ Ioo (C i j - Z) (C i j) ∧
          deriv (u i j) (C i j - wStar i j) = lam i ∧
          IsMaxOn (directProsumerNetPayoff (C i j) (lam i) (u i j))
            (Icc (C i j - Z) (C i j)) (wStar i j) ∧ μLo i j = 0) ∧
        (∀ i j, yStar i j ∈ Ioo (yLo i j) (yHi i j) ∧
          deriv (c i j) (yStar i j) = lam i ∧
          IsMaxOn (directGeneratorPayoff (lam i) (c i j))
            (Icc (yLo i j) (yHi i j)) (yStar i j) ∧ κLo i j = 0)) ∧
      (let xStar : Fin 2 → Fin 1 → ℝ := fun i j ↦ max (wStar i j) 0
       let dStar : Fin 2 → Fin 1 → ℝ := fun i j ↦ max (-wStar i j) 0
       IsAggDispatchOpt Z C u yLo yHi c B f hStar xStar dStar yStar ∧
       socialWelfareA C u c xStar dStar yStar = socialWelfareB C u c wStar yStar ∧
       (∀ h' x' d' y', IsAggDispatchOpt Z C u yLo yHi c B f h' x' d' y' →
         socialWelfareA C u c x' d' y' = socialWelfareB C u c wStar yStar ∧
         h' = hStar ∧ (fun i j ↦ x' i j - d' i j) = wStar ∧ y' = yStar) ∧
       ∃ lam γ ν αHi αLo βHi βLo κLo,
         IsAggDispatchKKT Z C u yLo yHi c B f hStar xStar dStar yStar
           lam γ ν αHi αLo βHi βLo κLo ∧
         ν = 0 ∧ (∀ i, lam i = γ) ∧ 0 < γ ∧ (∀ i, 0 < lam i) ∧
         (let PStar : Fin 2 → Fin 1 → ℝ := fun i j ↦ aggregatorOptimalP Z (C i j) (lam i) (u i j)
          let pStar : Fin 2 → Fin 1 → ℝ := fun i _ ↦ lam i
          let xResp : (Fin 2 → Fin 1 → ℝ) → (Fin 2 → Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ :=
            fun P p i j ↦ (aggProsumerBestResponse Z (C i j) (P i j) (p i j) (lam i) (u i j)).1
          let dResp : (Fin 2 → Fin 1 → ℝ) → (Fin 2 → Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ :=
            fun P p i j ↦ (aggProsumerBestResponse Z (C i j) (P i j) (p i j) (lam i) (u i j)).2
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
          IsStackelbergEquilibrium Z C u lam PStar pStar xResp dResp ∧
          (∀ i j, xResp PStar pStar i j = max (C i j - utilityInv (u i j) Z (lam i)) 0) ∧
          (∀ i j, dResp PStar pStar i j = max (utilityInv (u i j) Z (lam i) - C i j) 0) ∧
          0 < xResp PStar pStar 0 0 ∧ 0 < dResp PStar pStar 1 0 ∧ 0 < PStar 0 0) ∧
         (∀ i j, yStar i j ∈ Ioo (yLo i j) (yHi i j) ∧
           deriv (c i j) (yStar i j) = lam i ∧
           IsMaxOn (directGeneratorPayoff (lam i) (c i j))
             (Icc (yLo i j) (yHi i j)) (yStar i j) ∧ κLo i j = 0))) := by
  intro Z C u yLo yHi c B f
  have hu : ∀ i j, IsProsumerUtility Z (u i j) := fun _ _ ↦
    isProsumerUtility_sqrtUtility (by norm_num)
  have hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j) := fun _ _ ↦
    isGeneratorCost_sqrtGenCost (by norm_num)
  have hC : ∀ i j, 0 ≤ C i j ∧ C i j < Z := fun i _ ↦ by
    fin_cases i <;> simp [C, Z] <;> norm_num
  have hC_le : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z := fun i j ↦ ⟨(hC i j).1, (hC i j).2.le⟩
  let w₀ : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 5 else -7
  let y₀ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let h₀ : Fin 2 → ℝ := fun i ↦ -(∑ j, y₀ i j) - ∑ j, w₀ i j
  have hfeas₀ : IsDirectDispatchFeasible Z C yLo yHi B f h₀ w₀ y₀ := by
    rw [isDirectDispatchFeasible_iff]
    refine ⟨fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
    · simp [h₀, w₀, y₀, Fin.sum_univ_two]; norm_num
    · intro l; fin_cases l
      simp [B, h₀, w₀, y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp [C, Z, w₀] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp [yLo, yHi, y₀]
  have hstrict : IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f :=
    (isDirectDispatchStrictBoxFeasible_iff _ _ _ _ _ _).2 ⟨h₀, w₀, y₀, hfeas₀,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C, Z, w₀] <;> norm_num,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [yLo, yHi, y₀]⟩
  have huniq := existsUnique_isDirectDispatchOpt hu hc ⟨h₀, w₀, y₀, hfeas₀⟩
  refine ⟨hu, hc, hC, hstrict, huniq, ?_⟩
  obtain ⟨⟨hStar, wStar, yStar⟩, hopt, _⟩ := huniq
  dsimp only at hopt
  have huncong : ∀ l, (B *ᵥ hStar) l < f l := fun l ↦ by
    fin_cases l
    have hf := (isDirectDispatchFeasible_iff _ _ _ _ _ _ _ _ _).1 hopt.feasible
    have hb0 := hf.1 0; have hb1 := hf.1 1
    have hw0 := hf.2.2.2.1 0 0; have hw1 := hf.2.2.2.1 1 0
    have hy0 := hf.2.2.2.2 0 0; have hy1 := hf.2.2.2.2 1 0
    simp only [C, Z, yLo, yHi] at hw0 hw1 hy0 hy1
    simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    simp only [Fin.sum_univ_one] at hb0 hb1
    norm_num at hw0 hw1 hy0 hy1 ⊢
    linarith [hb0, hb1, hw0.1, hw1.2, hy0.1, hy1.2]
  have hagent : (∃ i : Fin 2, Nonempty (Fin 1)) ∨ (∃ i : Fin 2, Nonempty (Fin 1)) :=
    Or.inl ⟨0, ⟨0⟩⟩
  have hCE := competitiveEquilibrium_of_uncongested hu hc hstrict hopt hagent huncong
  have hAgg := aggCompetitiveEquilibrium_of_uncongested hu hc hC hstrict hopt hagent huncong
  have hfeas_agg : ∃ h x d y, IsAggDispatchFeasible Z C yLo yHi B f h x d y :=
    ⟨h₀, fun i j ↦ max (w₀ i j) 0, fun i j ↦ max (-w₀ i j) 0, y₀,
      isAggDispatchFeasible_posPart_negPart_of_isDirectDispatchFeasible hC_le hfeas₀⟩
  obtain ⟨_, _, _, _, _, _, _, hEff⟩ := exists_isAggDispatchOpt_and_eff hu hc hC_le hfeas_agg
  refine ⟨hStar, wStar, yStar, hopt, huncong, hCE, ?_⟩
  rcases hAgg with ⟨hoptA, hW, lam, γ, ν, αHi, αLo, βHi, βLo, κLo,
    hkktA, hν0, hlam_eq, hγ_pos, hlam_pos, ⟨hbr_eq, hstack⟩, hce_g⟩
  have hstack2 := stackelbergEquilibrium_of_pos hu hC_le hlam_pos
  have hzS_eq : utilityInv (sqrtUtility 10) 10 γ = 7.5 := by
    let zS := utilityInv (sqrtUtility 10) 10 γ
    have hw_val : ∀ i, wStar i 0 = C i 0 - zS := fun i ↦ by
      have hx := hstack2.2.1 i 0; have hd := hstack2.2.2 i 0
      dsimp only at hx hd; rw [aggProsumerBestResponse_eq_opt (hlam_pos i) le_rfl] at hx hd
      dsimp only at hx hd
      have hsub := (posPart_sub_negPart (wStar i 0)).1
      have hbr1 := (hbr_eq i 0).1; have hbr2 := (hbr_eq i 0).2.1
      dsimp only at hbr1 hbr2
      rw [hbr1, hbr2, hx, hd, hlam_eq i] at hsub
      have hp := (posPart_sub_negPart (C i 0 - zS)).1
      rw [show -(C i 0 - zS) = zS - C i 0 by ring] at hp
      exact hsub.symm.trans hp
    have hy_val : ∀ i, yStar i 0 = 10 - zS := fun i ↦ by
      have hy_mem := (hce_g i 0).1; dsimp only [yLo, yHi] at hy_mem
      have hdu : deriv (sqrtUtility 10) (10 - yStar i 0) = γ := by
        have hdg := (hasDerivAt_sqrtGenCost 0 10 hy_mem.2).deriv
        rw [sub_zero] at hdg
        rw [(hasDerivAt_sqrtUtility 10 (sub_pos.2 hy_mem.2)).deriv, ← hdg]
        exact (hce_g i 0).2.1.trans (hlam_eq i)
      have hz := utilityInv_eq_of_deriv_eq (hu i 0) hγ_pos
        ⟨sub_pos.2 hy_mem.2, by linarith [hy_mem.1]⟩ hdu
      linarith
    have hf := hopt.feasible; rw [isDirectDispatchFeasible_iff] at hf
    have hb0 := hf.1 0; have hb1 := hf.1 1; have hsum := hf.2.1
    simp only [Fin.sum_univ_two, Fin.sum_univ_one] at hb0 hb1 hsum
    have h0 := hw_val 0; have h1 := hw_val 1
    dsimp only [C] at h0 h1; norm_num at h0 h1; linarith [hy_val 0, hy_val 1]
  have hz0_lt : utilityInv (u 0 0) Z (lam 0) < C 0 0 := by
    rw [hlam_eq 0]; dsimp only [C, u]; rw [hzS_eq]; norm_num
  have hx0_pos : 0 < (aggProsumerBestResponse Z (C 0 0)
      (aggregatorOptimalP Z (C 0 0) (lam 0) (u 0 0)) (lam 0) (lam 0) (u 0 0)).1 := by
    have hx0_eq := hstack2.2.1 0 0; dsimp only at hx0_eq
    rw [hx0_eq, lt_max_iff]; exact Or.inl (sub_pos.2 hz0_lt)
  have hd1_pos : 0 < (aggProsumerBestResponse Z (C 1 0)
      (aggregatorOptimalP Z (C 1 0) (lam 1) (u 1 0)) (lam 1) (lam 1) (u 1 0)).2 := by
    have hd1_eq := hstack2.2.2 1 0; dsimp only at hd1_eq
    rw [hd1_eq, hlam_eq 1]; dsimp only [C, u]; rw [hzS_eq]; norm_num
  have hP0_pos : 0 < aggregatorOptimalP Z (C 0 0) (lam 0) (u 0 0) :=
    (aggOptimal_isMax (hu 0 0) (hC 0 0).1 (hC 0 0).2.le (hlam_pos 0) hz0_lt).1
  refine ⟨hoptA, hW, ?_, lam, γ, ν, αHi, αLo, βHi, βLo, κLo, hkktA, hν0, hlam_eq, hγ_pos,
    hlam_pos, ⟨hbr_eq, hstack, hstack2.2.1, hstack2.2.2, hx0_pos, hd1_pos, hP0_pos⟩, hce_g⟩
  intro h' x' d' y' hopt'
  obtain ⟨hW', hh', hw', hy', _⟩ := hEff h' x' d' y' hopt' hStar wStar yStar hopt
  exact ⟨hW', hh', hw', hy'⟩

end CanonicalWitnesses

end Papers.arxiv_2103_14254
