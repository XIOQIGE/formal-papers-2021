module

public import Papers.arxiv_2112_14876.JumpSIRSFlow

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stochastic SIRS Pathwise Uniqueness, Jump-Drift Properties, and Itô Log Identity

This module proves the pathwise uniqueness and global positive existence theorem (`Theorem 5`,
`\label{Ext.Soln}`), the analytical properties of the jump-drift functional (`\label{P}`), and
the pathwise Itô logarithmic decomposition (`\label{I1}`–`\label{I11}`) for `arXiv:2112.14876`:

1. **Pathwise uniqueness and global positive existence (`Theorem 5`, `\label{Ext.Soln}`)**:
   `IsSimpleJumpMeasure.eq_sirJumpSol_of_isJumpSIRSIntegralSol` and
   `IsSimpleJumpMeasure.existsUnique_global_positive_jumpSIRS`.
2. **Jump-drift functional properties (`\label{P}`)**: `jumpLogDrift_zero`, `jumpLogDrift_nonpos`,
   `paperPhi_nonpos`, `paperPhi_lt_zero_of_exists_nonzero`, `stochRepro_le_basicRepro`,
   `stochRepro_lt_basicRepro`, `jumpLogDrift_antitoneOn`, `jumpLogDrift_concaveOn`, and
   `jumpLogDrift_continuousOn`.
3. **Itô logarithmic identity and SLLN (`\label{I1}`–`\label{I11}`)**: `logJumpKernel`,
   `logJumpKernel_def`, `IsSimpleJumpMeasure.log_sirJumpSol_one_sub_log_zero`,
   `ae_tendsto_logJumpCompensated_div_zero`, and `ae_tendsto_linearJumpCompensated_div_zero`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Pathwise Uniqueness and Global Positive Existence (`Theorem 5`) -/

section PathwiseUniqueness

variable {Z : Type*} [MeasurableSpace Z]

private lemma integrable_eps_of_bound {ε : Z → ℝ} {M : ℝ} {ν : Measure Z} [IsFiniteMeasure ν]
    (hbound : HasJumpPositivityBound ε M) : Integrable ε ν := by
  obtain ⟨hε, B, _, _, hε_bd⟩ := hbound
  exact Integrable.of_bound hε.aestronglyMeasurable B
    (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hε_bd u)

private lemma safeFlow_eq_of_mem {p : SIRParams} {ξEff : ℝ} {x : Fin 3 → ℝ} {t : ℝ}
    (hx : x ∈ nonnegOrthant3) (ht : 0 ≤ t) :
    safeFlow p ξEff x t = sirFlowWith p ξEff x t := by
  classical
  change (if x ∈ nonnegOrthant3 then sirFlowWith p ξEff x (max t 0) else x) = _
  rw [ite_eq_left hx, max_eq_left ht]

private lemma jumpCount_toNNReal_eq_iff' {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {t : ℝ} (_ht : 0 ≤ t) (k : ℕ) :
    jumpCount μ t.toNNReal = k ↔
      (match k with
        | 0 => (t.toNNReal : ℝ≥0∞) < jumpTimeNN μ 0
        | m + 1 => jumpTimeNN μ m ≤ t.toNNReal ∧ (t.toNNReal : ℝ≥0∞) < jumpTimeNN μ (m + 1)) := by
  cases k with
  | zero =>
    constructor
    · intro h0; exact hμ.lt_jumpTimeNN_of_jumpCount_le h0.le
    · intro hlt
      by_contra! hne
      have hpos : 0 < jumpCount μ t.toNNReal := Nat.pos_of_ne_zero hne
      exact hlt.not_ge ((hμ.jumpTimeNN_le_iff 0 t.toNNReal).mpr hpos)
  | succ m =>
    constructor
    · intro hk
      exact ⟨(hμ.jumpTimeNN_le_iff m t.toNNReal).mpr (by omega),
        hμ.lt_jumpTimeNN_of_jumpCount_le hk.le⟩
    · rintro ⟨hle, hlt⟩
      have hm_lt : m < jumpCount μ t.toNNReal := (hμ.jumpTimeNN_le_iff m t.toNNReal).mp hle
      have hnot_lt : ¬ (m + 1 < jumpCount μ t.toNNReal) := fun hgt ↦
        hlt.not_ge ((hμ.jumpTimeNN_le_iff (m + 1) t.toNNReal).mpr hgt)
      omega

private lemma prevJumpTime_le_of_jumpCount_eq' {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : jumpCount μ t.toNNReal = k) :
    0 ≤ prevJumpTime μ k ∧ prevJumpTime μ k ≤ t ∧
      (jumpTimeNN μ k = ∞ ∨ t < jumpTime μ k) ∧
      (k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) := by
  rw [jumpCount_toNNReal_eq_iff' hμ ht] at hk
  have hlt_or : ∀ (m : ℕ), (t.toNNReal : ℝ≥0∞) < jumpTimeNN μ m →
      jumpTimeNN μ m = ∞ ∨ t < jumpTime μ m := by
    intro m hlt
    by_cases hinf : jumpTimeNN μ m = ∞
    · exact Or.inl hinf
    · refine Or.inr ?_
      rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal, ← Real.coe_toNNReal t ht]
      have hnn : t.toNNReal < (jumpTimeNN μ m).toNNReal := by
        rw [← ENNReal.coe_toNNReal hinf] at hlt
        exact_mod_cast hlt
      exact_mod_cast hnn
  cases k with
  | zero =>
    exact ⟨le_rfl, ht, hlt_or 0 hk, Or.inl rfl⟩
  | succ m =>
    have hm_fin : jumpTimeNN μ m < ∞ := hk.1.trans_lt (by simp)
    have hprev_nn : 0 ≤ jumpTime μ m := ENNReal.toReal_nonneg
    have hprev_le : jumpTime μ m ≤ t := by
      rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal]
      have hcoe : ((jumpTimeNN μ m).toNNReal : ℝ≥0∞) ≤ t.toNNReal := by
        rw [ENNReal.coe_toNNReal hm_fin.ne]; exact hk.1
      calc
        ((jumpTimeNN μ m).toNNReal : ℝ) ≤ (t.toNNReal : ℝ) := by exact_mod_cast hcoe
        _ = t := Real.coe_toNNReal t ht
    exact ⟨hprev_nn, hprev_le, hlt_or (m + 1) hk.2, Or.inr hm_fin⟩

private lemma isJumpSIRSIntegralSol_eff_form [StandardBorelSpace Z]
    {p : SIRParams} {ν : Measure Z} [IsFiniteMeasure ν] {ε : Z → ℝ} {x₀ : Fin 3 → ℝ}
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {X : ℝ → Fin 3 → ℝ} (hX : IsJumpSIRSIntegralSol p ν ε μ x₀ X)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ i : Fin 3,
      X t i = x₀ i + (∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) i) +
        ∑ j ∈ Finset.range (jumpCount μ t.toNNReal),
          Option.elim (jumpMark μ j) (0 : ℝ)
            (fun u ↦ (sirVec
              (-ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
                Function.leftLim (fun s ↦ X s 1) (jumpTime μ j))
              (ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
                Function.leftLim (fun s ↦ X s 1) (jumpTime μ j)) 0) i) := by
  obtain ⟨_, _, hX_int1, hX_int2, _, hX_eq⟩ := hX
  have hint_eps : Integrable ε ν := integrable_eps_of_bound hbound
  have hcomp_nu (s : ℝ) :
      ∫ u, ε u * X s 0 * X s 1 ∂ν = (∫ u, ε u ∂ν) * X s 0 * X s 1 := by
    have hr : (fun u ↦ ε u * X s 0 * X s 1) = fun u ↦ ε u * (X s 0 * X s 1) := by
      funext u; ring
    rw [hr, integral_mul_const]; ring
  have hjump_eval := (hμ.integral_Ioc_eq_finset_sum t.toNNReal
    (fun q : ℝ≥0 × Z ↦
      ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
        Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ))).2
  have hint_0 : IntervalIntegrable (fun s ↦ sirField p (X s) 0) volume 0 t := by
    let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
    have h0 := hX_int1 t ht
    exact ⟨proj.integrable_comp h0.1, proj.integrable_comp h0.2⟩
  have hint_1 : IntervalIntegrable (fun s ↦ sirField p (X s) 1) volume 0 t := by
    let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1
    have h1 := hX_int1 t ht
    exact ⟨proj.integrable_comp h1.1, proj.integrable_comp h1.2⟩
  have hint_2 : IntervalIntegrable (fun s ↦ sirField p (X s) 2) volume 0 t := by
    let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2
    have h2 := hX_int1 t ht
    exact ⟨proj.integrable_comp h2.1, proj.integrable_comp h2.2⟩
  have heff_0 : ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) 0 =
      (∫ s in (0 : ℝ)..t, sirField p (X s) 0) +
        ∫ s in (0 : ℝ)..t, ∫ u, ε u * X s 0 * X s 1 ∂ν := by
    rw [← intervalIntegral.integral_add hint_0 (hX_int2 t ht)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [sirFieldWith_zero, sirField_zero, effRate_def, hcomp_nu]
    ring
  have heff_1 : ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) 1 =
      (∫ s in (0 : ℝ)..t, sirField p (X s) 1) -
        ∫ s in (0 : ℝ)..t, ∫ u, ε u * X s 0 * X s 1 ∂ν := by
    rw [← intervalIntegral.integral_sub hint_1 (hX_int2 t ht)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [sirFieldWith_one, sirField_one, effRate_def, hcomp_nu]
    ring
  have heff_2 : ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) 2 =
      ∫ s in (0 : ℝ)..t, sirField p (X s) 2 := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [sirFieldWith_two, sirField_two]
  obtain ⟨hc0, hc1, hc2⟩ := hX_eq t ht
  rw [hjump_eval] at hc0 hc1
  have hi0 : X t 0 =
      (x₀ 0 + ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) 0) +
        ∑ j ∈ Finset.range (jumpCount μ t.toNNReal),
          Option.elim (jumpMark μ j) (0 : ℝ)
            (fun u ↦ sirVec
              (-ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
                Function.leftLim (fun s ↦ X s 1) (jumpTime μ j))
              (ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
                Function.leftLim (fun s ↦ X s 1) (jumpTime μ j))
              0 0) := by
    rw [hc0, heff_0]
    have hneg : -(∑ j ∈ Finset.range (jumpCount μ t.toNNReal),
        Option.elim (jumpMark μ j) (0 : ℝ)
          (fun u ↦ ε u * Function.leftLim (fun s ↦ X s 0) ((jumpTimeNN μ j).toNNReal : ℝ) *
            Function.leftLim (fun s ↦ X s 1) ((jumpTimeNN μ j).toNNReal : ℝ))) =
        ∑ j ∈ Finset.range (jumpCount μ t.toNNReal),
          Option.elim (jumpMark μ j) (0 : ℝ)
            (fun u ↦ -ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
              Function.leftLim (fun s ↦ X s 1) (jumpTime μ j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases jumpMark μ j with
      | none => simp
      | some u =>
        simp only [Option.elim_some, jumpTime_def, ENNReal.coe_toNNReal_eq_toReal]
        ring
    simp only [sirVec_zero]
    linarith
  have hi1 : X t 1 =
      (x₀ 1 + ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) 1) +
        ∑ j ∈ Finset.range (jumpCount μ t.toNNReal),
          Option.elim (jumpMark μ j) (0 : ℝ)
            (fun u ↦ sirVec
              (-ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
                Function.leftLim (fun s ↦ X s 1) (jumpTime μ j))
              (ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
                Function.leftLim (fun s ↦ X s 1) (jumpTime μ j))
              0 1) := by
    rw [hc1, heff_1]
    have hpos_sum : (∑ j ∈ Finset.range (jumpCount μ t.toNNReal),
        Option.elim (jumpMark μ j) (0 : ℝ)
          (fun u ↦ ε u * Function.leftLim (fun s ↦ X s 0) ((jumpTimeNN μ j).toNNReal : ℝ) *
            Function.leftLim (fun s ↦ X s 1) ((jumpTimeNN μ j).toNNReal : ℝ))) =
        ∑ j ∈ Finset.range (jumpCount μ t.toNNReal),
          Option.elim (jumpMark μ j) (0 : ℝ)
            (fun u ↦ ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
              Function.leftLim (fun s ↦ X s 1) (jumpTime μ j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases jumpMark μ j with
      | none => simp
      | some u =>
        simp only [Option.elim_some, jumpTime_def, ENNReal.coe_toNNReal_eq_toReal]
    simp only [sirVec_one]
    linarith
  have hi2 : X t 2 =
      (x₀ 2 + ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) 2) +
        ∑ j ∈ Finset.range (jumpCount μ t.toNNReal),
          Option.elim (jumpMark μ j) (0 : ℝ)
            (fun u ↦ sirVec
              (-ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
                Function.leftLim (fun s ↦ X s 1) (jumpTime μ j))
              (ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
                Function.leftLim (fun s ↦ X s 1) (jumpTime μ j))
              0 2) := by
    rw [hc2, heff_2]
    simp only [sirVec_two]
    rw [Finset.sum_eq_zero fun j _ ↦ by cases jumpMark μ j <;> rfl, add_zero]
  intro i
  fin_cases i
  · exact hi0
  · exact hi1
  · exact hi2

private lemma intervalIntegrable_sirFieldWith_of_isJumpSIRSIntegralSol
    {p : SIRParams} {ν : Measure Z} [IsFiniteMeasure ν] {ε : Z → ℝ}
    {M : ℝ} (hbound : HasJumpPositivityBound ε M)
    {μ : Measure (ℝ≥0 × Z)} {x₀ : Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    (hX : IsJumpSIRSIntegralSol p ν ε μ x₀ X) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ sirFieldWith p (effRate p ν ε) (X s)) volume 0 t := by
  obtain ⟨_, _, hX_int1, hX_int2, _, _⟩ := hX
  have hint_eps : Integrable ε ν := integrable_eps_of_bound hbound
  have hcomp_nu (s : ℝ) :
      ∫ u, ε u * X s 0 * X s 1 ∂ν = (∫ u, ε u ∂ν) * X s 0 * X s 1 := by
    have hr : (fun u ↦ ε u * X s 0 * X s 1) = fun u ↦ ε u * (X s 0 * X s 1) := by
      funext u; ring
    rw [hr, integral_mul_const]; ring
  have h0 : IntervalIntegrable (fun s ↦ (∫ u, ε u ∂ν) * X s 0 * X s 1) volume 0 t :=
    (hX_int2 t ht).congr fun s _ ↦ hcomp_nu s
  have hvec_int : IntervalIntegrable
      (fun s ↦ ((∫ u, ε u ∂ν) * X s 0 * X s 1) • sirVec 1 (-1) 0) volume 0 t :=
    ⟨h0.1.smul_const (sirVec 1 (-1) 0), h0.2.smul_const (sirVec 1 (-1) 0)⟩
  refine ((hX_int1 t ht).add hvec_int).congr fun s _ ↦ ?_
  ext i
  fin_cases i
  · simp [sirFieldWith_zero, sirField_zero, effRate_def]; ring
  · simp [sirFieldWith_one, sirField_one, effRate_def]; ring
  · simp [sirFieldWith_two, sirField_two]

private lemma prevJumpTime_nonneg {μ : Measure (ℝ≥0 × Z)} (k : ℕ) : 0 ≤ prevJumpTime μ k := by
  cases k with
  | zero => exact le_rfl
  | succ m => exact ENNReal.toReal_nonneg

private lemma prevJumpTime_lt_jumpTime_of_fin {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {k : ℕ} (hk : jumpTimeNN μ k < ∞) : prevJumpTime μ k < jumpTime μ k := by
  cases k with
  | zero =>
    rw [prevJumpTime_zero, jumpTime_def]
    exact ENNReal.toReal_pos (hμ.jumpTimeNN_pos 0).ne' hk.ne
  | succ m =>
    rw [prevJumpTime_succ, jumpTime_def, jumpTime_def]
    exact (ENNReal.toReal_lt_toReal ((hμ.jumpTimeNN_strictMono hk).trans hk).ne hk.ne).mpr
      (hμ.jumpTimeNN_strictMono hk)

private lemma jumpCount_eq_on_interval' {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {k : ℕ} (hk_prev : k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) {r : ℝ}
    (hr_ge : prevJumpTime μ k ≤ r) (hr_lt : jumpTimeNN μ k = ∞ ∨ r < jumpTime μ k) :
    jumpCount μ r.toNNReal = k := by
  have hr_nn : 0 ≤ r := (prevJumpTime_nonneg k).trans hr_ge
  have hr_lt_nn : (r.toNNReal : ℝ≥0∞) < jumpTimeNN μ k := by
    rcases hr_lt with hinf | hlt
    · rw [hinf]; exact ENNReal.coe_lt_top
    · rw [jumpTime_def] at hlt
      have hfin : jumpTimeNN μ k < ∞ := by
        by_contra! hge
        have htop : jumpTimeNN μ k = ∞ := top_unique hge
        rw [htop, ENNReal.toReal_top] at hlt
        linarith
      rw [← ENNReal.coe_toNNReal hfin.ne, ENNReal.coe_lt_coe]
      have hcoe : (r.toNNReal : ℝ) < ((jumpTimeNN μ k).toNNReal : ℝ) := by
        rw [Real.coe_toNNReal r hr_nn, ENNReal.coe_toNNReal_eq_toReal]
        exact hlt
      exact_mod_cast hcoe
  rw [jumpCount_toNNReal_eq_iff' hμ hr_nn]
  cases k with
  | zero => exact hr_lt_nn
  | succ m =>
    have hm_fin : jumpTimeNN μ m < ∞ := by
      rcases hk_prev with h0 | hfin
      · cases h0
      · simpa using hfin
    refine ⟨?_, hr_lt_nn⟩
    rw [prevJumpTime_succ, jumpTime_def] at hr_ge
    have hcoe : ((jumpTimeNN μ m).toNNReal : ℝ) ≤ (r.toNNReal : ℝ) := by
      rw [ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal r hr_nn]
      exact hr_ge
    have hnn : (jumpTimeNN μ m).toNNReal ≤ r.toNNReal := by exact_mod_cast hcoe
    rw [← ENNReal.coe_toNNReal hm_fin.ne]
    exact_mod_cast hnn

/-- **Pathwise uniqueness for `\label{CV-stoch}`**: for any simple marked jump measure `μ` and
parameters satisfying `p.IsNonneg` and `HasJumpPositivityBound`, every pathwise integral solution
`IsJumpSIRSIntegralSol p ν ε μ x₀ X` coincides identically with `sirJumpSol p ν ε μ x₀` on
`[0, ∞)`. -/
theorem IsSimpleJumpMeasure.eq_sirJumpSol_of_isJumpSIRSIntegralSol [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z} [IsFiniteMeasure ν] {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {X : ℝ → Fin 3 → ℝ} (hX : IsJumpSIRSIntegralSol p ν ε μ x₀ X) :
    ∀ t ≥ (0 : ℝ), X t = sirJumpSol p ν ε μ x₀ t := by
  let ξEff := effRate p ν ε
  have hseq_nn := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ
  have hint_eff : ∀ T ≥ (0 : ℝ),
      IntervalIntegrable (fun s ↦ sirFieldWith p ξEff (X s)) volume 0 T :=
    fun T hT ↦ intervalIntegrable_sirFieldWith_of_isJumpSIRSIntegralSol hbound hX hT
  have hclaim : ∀ k : ℕ, (k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) →
      X (prevJumpTime μ k) = jumpStateSeq p ν ε x₀ μ k ∧
      ∀ t, prevJumpTime μ k ≤ t → (jumpTimeNN μ k = ∞ ∨ t < jumpTime μ k) →
        X t = sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ k) (t - prevJumpTime μ k) := by
    have hstep_interval : ∀ (k : ℕ), (k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) →
        X (prevJumpTime μ k) = jumpStateSeq p ν ε x₀ μ k →
        ∀ t, prevJumpTime μ k ≤ t → (jumpTimeNN μ k = ∞ ∨ t < jumpTime μ k) →
          X t = sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ k) (t - prevJumpTime μ k) := by
      intro k hk_prev hXa t ht_ge ht_lt
      let a := prevJumpTime μ k
      let yk := jumpStateSeq p ν ε x₀ μ k
      have ha_nn : 0 ≤ a := prevJumpTime_nonneg k
      let b : ℝ := if jumpTimeNN μ k = ∞ then t + 1 else jumpTime μ k
      have hab : a < b := by
        dsimp only [b, a]
        split_ifs with hinf
        · linarith
        · exact prevJumpTime_lt_jumpTime_of_fin hμ (lt_of_le_of_ne le_top hinf)
      have htb : t < b := by
        dsimp only [b]
        split_ifs with hinf
        · exact lt_add_one t
        · exact ht_lt.resolve_left hinf
      have hca : jumpCount μ a.toNNReal = k :=
        jumpCount_eq_on_interval' hμ hk_prev le_rfl
          (ht_lt.imp_right fun hlt ↦ ht_ge.trans_lt hlt)
      have hX_int_eq : ∀ r ∈ Ico a b,
          X r = yk + ∫ s in a..r, sirFieldWith p ξEff (X s) := by
        intro r hr
        have hr_nn : 0 ≤ r := ha_nn.trans hr.1
        have hr_lt' : jumpTimeNN μ k = ∞ ∨ r < jumpTime μ k := by
          by_cases hinf : jumpTimeNN μ k = ∞
          · exact Or.inl hinf
          · refine Or.inr (hr.2.trans_eq ?_)
            simp [b, hinf]
        have hcr : jumpCount μ r.toNNReal = k := jumpCount_eq_on_interval' hμ hk_prev hr.1 hr_lt'
        ext i
        have h1 := isJumpSIRSIntegralSol_eff_form hbound hμ hX hr_nn i
        have h2 := isJumpSIRSIntegralSol_eff_form hbound hμ hX ha_nn i
        rw [hcr] at h1
        rw [hca] at h2
        have hint_0a := (hint_eff r hr_nn).mono_set (Set.uIcc_subset_uIcc_left
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_nn, hr.1⟩)))
        have hint_ar := (hint_eff r hr_nn).mono_set (Set.uIcc_subset_uIcc_right
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_nn, hr.1⟩)))
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ar
        let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i
        have hsplit_i := congrArg proj hsplit
        rw [map_add, ← proj.intervalIntegral_comp_comm hint_0a,
          ← proj.intervalIntegral_comp_comm hint_ar,
          ← proj.intervalIntegral_comp_comm (hint_eff r hr_nn)] at hsplit_i
        have hproj_ar : (∫ s in a..r, sirFieldWith p ξEff (X s)) i =
            ∫ s in a..r, sirFieldWith p ξEff (X s) i :=
          (proj.intervalIntegral_comp_comm hint_ar).symm
        simp only [proj, ContinuousLinearMap.proj_apply] at hsplit_i hproj_ar
        rw [Pi.add_apply, hproj_ar]
        dsimp only [yk, ξEff] at *
        rw [← hXa]
        dsimp only [a] at *
        linarith
      let Y : ℝ → Fin 3 → ℝ := fun u ↦ X (a + u)
      let Zint : ℝ → Fin 3 → ℝ := fun u ↦ yk + ∫ s in a..(a + u), sirFieldWith p ξEff (X s)
      have hb_nn : 0 ≤ b := ha_nn.trans hab.le
      have hint_ab : IntervalIntegrable (fun s ↦ sirFieldWith p ξEff (X s)) volume a b :=
        (hint_eff b hb_nn).mono_set (Set.uIcc_subset_uIcc_right
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_nn, hab.le⟩)))
      have hZint_cont : ContinuousOn Zint (Icc 0 (b - a)) := by
        refine continuousOn_const.add ?_
        have hprim := intervalIntegral.continuousOn_primitive_Icc
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hint_ab)
        have hadd : ContinuousOn (fun u : ℝ ↦ a + u) (Icc 0 (b - a)) :=
          continuousOn_const.add continuousOn_id
        have hcomp := hprim.comp hadd (fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        refine hcomp.congr fun u hu ↦ ?_
        dsimp only [Function.comp_apply]
        rw [intervalIntegral.integral_of_le (by linarith [hu.1]), integral_Icc_eq_integral_Ioc]
      have hY_eq_Zint : EqOn Y Zint (Ico 0 (b - a)) := fun u hu ↦
        hX_int_eq (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hY_cont : ContinuousOn Y (Ico 0 (b - a)) :=
        (hZint_cont.mono Ico_subset_Icc_self).congr hY_eq_Zint
      have hF_cont : ContinuousOn (fun u ↦ sirFieldWith p ξEff (Y u)) (Ico 0 (b - a)) :=
        (contDiff_sirFieldWith p ξEff).continuous.comp_continuousOn hY_cont
      have hY_deriv : ∀ u ∈ Ico 0 (b - a),
          HasDerivWithinAt Y (sirFieldWith p ξEff (Y u)) (Ici 0) u := by
        intro u hu
        have hF_cont_Icc : ContinuousOn (fun s ↦ sirFieldWith p ξEff (X s)) (Icc a (a + u)) := by
          have hsub : Icc 0 u ⊆ Ico 0 (b - a) := fun w hw ↦ ⟨hw.1, hw.2.trans_lt hu.2⟩
          have hsub_c : ContinuousOn (fun s : ℝ ↦ s - a) (Icc a (a + u)) :=
            continuousOn_id.sub continuousOn_const
          have hc1 := (hF_cont.mono hsub).comp hsub_c
            (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          exact hc1.congr fun s _ ↦ by dsimp only [Function.comp_apply, Y]; rw [add_sub_cancel]
        have hint_au : IntervalIntegrable (fun s ↦ sirFieldWith p ξEff (X s)) volume a (a + u) :=
          hF_cont_Icc.intervalIntegrable_of_Icc (by linarith [hu.1])
        have hc_ico : ContinuousOn (fun s ↦ sirFieldWith p ξEff (X s)) (Ico a b) := by
          have hsub_c : ContinuousOn (fun s : ℝ ↦ s - a) (Ico a b) :=
            continuousOn_id.sub continuousOn_const
          have hc_y := hY_cont.comp hsub_c
            (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          exact ((contDiff_sirFieldWith p ξEff).continuous.comp_continuousOn hc_y).congr
            fun s _ ↦ by dsimp only [Function.comp_apply, Y]; rw [add_sub_cancel]
        have hnhds : Ico 0 (b - a) ∈ 𝓝[Ici 0] u :=
          mem_nhdsWithin.mpr ⟨Iio (b - a), isOpen_Iio, by simp [hu.2], fun w hw ↦ ⟨hw.2, hw.1⟩⟩
        by_cases hu0 : u = 0
        · subst hu0
          have hmem : Ioo a b ∈ 𝓝[Ioi a] a := Ioo_mem_nhdsGT hab
          have hsm : StronglyMeasurableAtFilter (fun s ↦ sirFieldWith p ξEff (X s))
              (𝓝[Ioi a] a) volume :=
            AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
              ((hc_ico.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo) hmem
          have hca_pt : ContinuousWithinAt (fun s ↦ sirFieldWith p ξEff (X s)) (Ioi a) a :=
            ((hc_ico a ⟨le_rfl, hab⟩).mono_of_mem_nhdsWithin
              (Ico_mem_nhdsGE hab)).mono Ioi_subset_Ici_self
          have hint_aa : IntervalIntegrable (fun s ↦ sirFieldWith p ξEff (X s)) volume a a := by
            simpa only [add_zero] using hint_au
          have hdr_prim : HasDerivWithinAt (fun x ↦ ∫ s in a..x, sirFieldWith p ξEff (X s))
              (sirFieldWith p ξEff (X a)) (Ici a) a :=
            intervalIntegral.integral_hasDerivWithinAt_right hint_aa hsm hca_pt
          have hdr_prim' : HasDerivWithinAt (fun x ↦ ∫ s in a..x, sirFieldWith p ξEff (X s))
              (sirFieldWith p ξEff (X a)) (Ici a) (a + 0) := by
            simpa only [add_zero] using hdr_prim
          have hshift : HasDerivWithinAt (fun w : ℝ ↦ a + w) 1 (Ici 0) 0 :=
            ((hasDerivWithinAt_id 0 (Ici 0)).const_add a).congr_deriv (by ring)
          have hcomp := (hdr_prim'.scomp 0 hshift fun w hw ↦
            Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hw])).congr_deriv (one_smul _ _)
          have hZ_deriv : HasDerivWithinAt Zint (sirFieldWith p ξEff (Y 0)) (Ici 0) 0 := by
            dsimp only [Function.comp_def, Zint]
            exact (hcomp.const_add yk).congr_deriv (by simp [Y])
          exact hZ_deriv.congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhds fun w hw ↦ hY_eq_Zint hw) (hY_eq_Zint hu)
        · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
          have hau_mem : a + u ∈ Ioo a b := ⟨by linarith, by linarith [hu.2]⟩
          have hmem : Ioo a b ∈ 𝓝 (a + u) := isOpen_Ioo.mem_nhds hau_mem
          have hsm : StronglyMeasurableAtFilter (fun s ↦ sirFieldWith p ξEff (X s))
              (𝓝 (a + u)) volume :=
            AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
              ((hc_ico.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo) hmem
          have hca_pt : ContinuousAt (fun s ↦ sirFieldWith p ξEff (X s)) (a + u) :=
            (hc_ico.mono Ioo_subset_Ico_self).continuousAt hmem
          have hdr_prim : HasDerivAt (fun x ↦ ∫ s in a..x, sirFieldWith p ξEff (X s))
              (sirFieldWith p ξEff (X (a + u))) (a + u) :=
            intervalIntegral.integral_hasDerivAt_right hint_au hsm hca_pt
          have hshift : HasDerivAt (fun w : ℝ ↦ a + w) 1 u :=
            ((hasDerivAt_id u).const_add a).congr_deriv (by ring)
          have hcomp := (hdr_prim.scomp u hshift).congr_deriv (one_smul _ _)
          have hZ_deriv : HasDerivWithinAt Zint (sirFieldWith p ξEff (Y u)) (Ici 0) u :=
            (hcomp.const_add yk).hasDerivWithinAt
          exact hZ_deriv.congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhds fun w hw ↦ hY_eq_Zint hw) (hY_eq_Zint hu)
      have hY0 : Y 0 = yk := by dsimp only [Y]; rw [add_zero]; exact hXa
      have huniq := eqOn_Ico_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        (hseq_nn k).1 (sub_pos.mpr hab) hY0 hY_deriv
      have hmem_t : t - a ∈ Ico 0 (b - a) := ⟨sub_nonneg.mpr ht_ge, sub_lt_sub_right htb a⟩
      have hres := huniq hmem_t
      dsimp only [Y] at hres
      rwa [add_sub_cancel] at hres
    intro k
    induction k with
    | zero =>
      intro _
      have hX0 : X (prevJumpTime μ 0) = jumpStateSeq p ν ε x₀ μ 0 := by
        rw [prevJumpTime_zero, jumpStateSeq_zero, hX.1]
      exact ⟨hX0, hstep_interval 0 (Or.inl rfl) hX0⟩
    | succ k ih =>
      intro hk_prev
      have hk_fin : jumpTimeNN μ k < ∞ := by
        rcases hk_prev with h0 | hfin
        · cases h0
        · simpa using hfin
      have hk_prev' : k = 0 ∨ jumpTimeNN μ (k - 1) < ∞ := by
        cases k with
        | zero => exact Or.inl rfl
        | succ m => exact Or.inr ((hμ.jumpTimeNN_strictMono hk_fin).trans hk_fin)
      obtain ⟨_, ih_int⟩ := ih hk_prev'
      let a := prevJumpTime μ k
      let tk := jumpTime μ k
      let yk := jumpStateSeq p ν ε x₀ μ k
      have hatk : a < tk := prevJumpTime_lt_jumpTime_of_fin hμ hk_fin
      have htk_nn : 0 ≤ tk := (prevJumpTime_nonneg k).trans hatk.le
      let xMinus := sirFlowWith p ξEff yk (tk - a)
      have hX_tend : Tendsto X (𝓝[<] tk) (𝓝 xMinus) := by
        have hcont_f : ContinuousAt (fun r ↦ sirFlowWith p ξEff yk (r - a)) tk :=
          ((continuousOn_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
            (hseq_nn k).1).comp (continuousOn_id.sub continuousOn_const)
            fun _ hr ↦ sub_nonneg.mpr hr).continuousAt (Ici_mem_nhds hatk)
        refine (hcont_f.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hatk] with r hr
        exact (ih_int r hr.1.le (Or.inr hr.2)).symm
      have hll0 : Function.leftLim (fun s ↦ X s 0) tk = xMinus 0 :=
        leftLim_eq_of_tendsto ((continuous_apply 0).continuousAt.tendsto.comp hX_tend)
      have hll1 : Function.leftLim (fun s ↦ X s 1) tk = xMinus 1 :=
        leftLim_eq_of_tendsto ((continuous_apply 1).continuousAt.tendsto.comp hX_tend)
      have htk_cnt : jumpCount μ tk.toNNReal = k + 1 := by
        have hjt_nn : tk.toNNReal = (jumpTimeNN μ k).toNNReal := by
          rw [show tk = jumpTime μ k from rfl, jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal,
            Real.toNNReal_coe]
        rw [hjt_nn]
        have hIic := (hμ.map_fst_Iio_jumpTimeNN hk_fin).2.2
        have hce := hμ.jumpCount_eq_self (jumpTimeNN μ k).toNNReal
        rw [hIic] at hce
        exact_mod_cast hce
      have hX_tk : X (prevJumpTime μ (k + 1)) = jumpStateSeq p ν ε x₀ μ (k + 1) := by
        rw [prevJumpTime_succ, jumpStateSeq_succ,
          safeFlow_eq_of_mem (hseq_nn k).1 (sub_nonneg.mpr hatk.le)]
        change X tk = (jumpMark μ k).elim xMinus (fun u ↦ jumpUpdate ε u xMinus)
        ext i
        have h_at_tk := isJumpSIRSIntegralSol_eff_form hbound hμ hX htk_nn i
        rw [htk_cnt, Finset.sum_range_succ] at h_at_tk
        have hlim_rhs : Tendsto (fun r ↦ X r i) (𝓝[<] tk)
            (𝓝 (x₀ i + (∫ s in (0 : ℝ)..tk, sirFieldWith p ξEff (X s) i) +
              ∑ j ∈ Finset.range k,
                Option.elim (jumpMark μ j) (0 : ℝ)
                  (fun u ↦ (sirVec
                    (-ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
                      Function.leftLim (fun s ↦ X s 1) (jumpTime μ j))
                    (ε u * Function.leftLim (fun s ↦ X s 0) (jumpTime μ j) *
                      Function.leftLim (fun s ↦ X s 1) (jumpTime μ j)) 0) i))) := by
          have hint_0tk : IntervalIntegrable (fun s ↦ sirFieldWith p ξEff (X s) i) volume 0 tk := by
            let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i
            exact ⟨proj.integrable_comp (hint_eff tk htk_nn).1,
              proj.integrable_comp (hint_eff tk htk_nn).2⟩
          have hprim := intervalIntegral.continuousOn_primitive_Icc
            ((intervalIntegrable_iff_integrableOn_Icc_of_le htk_nn).mp hint_0tk)
          have hprim_tend : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..r, sirFieldWith p ξEff (X s) i)
              (𝓝[<] tk) (𝓝 (∫ s in (0 : ℝ)..tk, sirFieldWith p ξEff (X s) i)) := by
            have htk_pos : 0 < tk := (prevJumpTime_nonneg k).trans_lt hatk
            have hmem_Icc : Icc 0 tk ∈ 𝓝[<] tk :=
              mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, htk_pos, fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩⟩
            have hca :=
              (hprim tk ⟨htk_nn, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem_Icc)
            have hca' : Tendsto (fun x ↦ ∫ s in Ioc 0 x, sirFieldWith p ξEff (X s) i)
                (𝓝[<] tk) (𝓝 (∫ s in (0 : ℝ)..tk, sirFieldWith p ξEff (X s) i)) := by
              simpa only [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le htk_nn]
                using hca
            refine hca'.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT hatk] with r hr
            have hr_nn : 0 ≤ r := (prevJumpTime_nonneg k).trans hr.1.le
            rw [intervalIntegral.integral_of_le hr_nn]
          refine ((tendsto_const_nhds.add hprim_tend).add tendsto_const_nhds).congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hatk] with r hr
          have hr_nn : 0 ≤ r := (prevJumpTime_nonneg k).trans hr.1.le
          have hcr : jumpCount μ r.toNNReal = k :=
            jumpCount_eq_on_interval' hμ hk_prev' hr.1.le (Or.inr hr.2)
          have h_at_r := isJumpSIRSIntegralSol_eff_form hbound hμ hX hr_nn i
          rw [hcr] at h_at_r
          exact h_at_r.symm
        have hlim_lhs : Tendsto (fun r ↦ X r i) (𝓝[<] tk) (𝓝 (xMinus i)) :=
          (continuous_apply i).continuousAt.tendsto.comp hX_tend
        have h_xMinus_eq := tendsto_nhds_unique hlim_lhs hlim_rhs
        rw [h_at_tk, ← add_assoc, ← h_xMinus_eq, hll0, hll1]
        cases jumpMark μ k with
        | none => simp
        | some u =>
          fin_cases i
          · simp [jumpUpdate_zero]; ring
          · simp [jumpUpdate_one]
          · simp [jumpUpdate_two]
      exact ⟨hX_tk, hstep_interval (k + 1) hk_prev hX_tk⟩
  intro t ht
  let n := jumpCount μ t.toNNReal
  have hprev := prevJumpTime_le_of_jumpCount_eq' hμ ht rfl
  have hres := (hclaim n hprev.2.2.2).2 t hprev.2.1 hprev.2.2.1
  rw [sirJumpSol_def]
  change X t = safeFlow p ξEff (jumpStateSeq p ν ε x₀ μ n) (t - prevJumpTime μ n)
  rw [safeFlow_eq_of_mem (hseq_nn n).1 (sub_nonneg.mpr hprev.2.1)]
  exact hres

/-- **Theorem 5 (Global existence, uniqueness, and positivity, `\label{Ext.Soln}`)**: under
`p.IsNonneg`, finite mark intensity `ν`, and `HasJumpPositivityBound ε M` with
`M = max (totalPop x₀) (p.θ / p.η)`, for every initial state `x₀ ∈ posOrthant3` and every simple
marked jump measure `μ`, `sirJumpSol p ν ε μ x₀` is the unique global pathwise solution of
`\label{CV-stoch}` on `[0, ∞)` and remains in `posOrthant3` for all `t ≥ 0`. -/
theorem IsSimpleJumpMeasure.existsUnique_global_positive_jumpSIRS [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z} [IsFiniteMeasure ν] {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) :
    IsJumpSIRSIntegralSol p ν ε μ x₀ (sirJumpSol p ν ε μ x₀) ∧
      (∀ t ≥ (0 : ℝ), sirJumpSol p ν ε μ x₀ t ∈ posOrthant3) ∧
      ∀ X : ℝ → Fin 3 → ℝ, IsJumpSIRSIntegralSol p ν ε μ x₀ X →
        ∀ t ≥ (0 : ℝ), X t = sirJumpSol p ν ε μ x₀ t :=
  ⟨hμ.isJumpSIRSIntegralSol_sirJumpSol hp ν (posOrthant3_subset_nonnegOrthant3 hx₀) hbound,
    fun _ ht ↦ hμ.sirJumpSol_mem_posOrthant3 hp ν hx₀ hbound ht,
    fun _ hX _ ht ↦ hμ.eq_sirJumpSol_of_isJumpSIRSIntegralSol hp
      (posOrthant3_subset_nonnegOrthant3 hx₀) hbound hX _ ht⟩

end PathwiseUniqueness

/-! ### 2. Properties of the Jump-Drift Functional and Thresholds -/

section JumpDriftProperties

variable {Z : Type*} [MeasurableSpace Z]

omit [MeasurableSpace Z] in
private lemma one_add_eps_mul_pos {ε : Z → ℝ} {B M s : ℝ}
    (hB_nn : 0 ≤ B) (hBM : B * M < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    (hs0 : 0 ≤ s) (hsM : s ≤ M) (u : Z) :
    0 < 1 + ε u * s ∧ 1 + ε u * s ≤ 1 + B * M := by
  have hεu := abs_le.mp (hε_bd u)
  have hmul_lo : -(B * M) ≤ ε u * s := by nlinarith
  have hmul_hi : ε u * s ≤ B * M := mul_le_mul hεu.2 hsM hs0 hB_nn
  exact ⟨by linarith, by linarith⟩

/-- At `s = 0`, `jumpLogDrift ν ε 0 = 0`. -/
@[simp]
theorem jumpLogDrift_zero (ν : Measure Z) (ε : Z → ℝ) :
    jumpLogDrift ν ε 0 = 0 := by
  simp [jumpLogDrift_def]

/-- Nonpositivity `jumpLogDrift ν ε s ≤ 0` for `0 ≤ s ≤ M` under `HasJumpPositivityBound ε M`. -/
theorem jumpLogDrift_nonpos {ν : Measure Z} {ε : Z → ℝ} {M : ℝ}
    (hbound : HasJumpPositivityBound ε M) {s : ℝ} (hs0 : 0 ≤ s) (hsM : s ≤ M) :
    jumpLogDrift ν ε s ≤ 0 := by
  obtain ⟨_, B, hB_nn, hBM, hε_bd⟩ := hbound
  rw [jumpLogDrift_def]
  refine integral_nonpos_of_ae (ae_of_all _ fun u ↦ ?_)
  have hpos := (one_add_eps_mul_pos hB_nn hBM hε_bd hs0 hsM u).1
  simp only [Pi.zero_apply]
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- Nonpositivity `paperPhi p ν ε ≤ 0` when `p.θ ≥ 0`, `p.η > 0`, and `p.θ / p.η ≤ M`. -/
theorem paperPhi_nonpos {p : SIRParams} (hθ : 0 ≤ p.θ) (hη : 0 < p.η)
    {ν : Measure Z} {ε : Z → ℝ} {M : ℝ}
    (hbound : HasJumpPositivityBound ε M) (hM : p.θ / p.η ≤ M) :
    paperPhi p ν ε ≤ 0 :=
  jumpLogDrift_nonpos hbound (div_nonneg hθ hη.le) hM

/-- Strict negativity `paperPhi p ν ε < 0` whenever `p.θ > 0`, `p.η > 0`, `p.θ / p.η ≤ M`, and
`ε u ≠ 0` on a measurable set of positive `ν`-measure. -/
theorem paperPhi_lt_zero_of_exists_nonzero {p : SIRParams} (hθ : 0 < p.θ) (hη : 0 < p.η)
    {ν : Measure Z} [IsFiniteMeasure ν] {ε : Z → ℝ} {M : ℝ}
    (hbound : HasJumpPositivityBound ε M) (hM : p.θ / p.η ≤ M)
    (hsupp : ∃ A : Set Z, MeasurableSet A ∧ 0 < ν A ∧ ∀ u ∈ A, ε u ≠ 0) :
    paperPhi p ν ε < 0 := by
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  obtain ⟨A, hA_meas, hA_pos, hA_nz⟩ := hsupp
  have hdfe_nn : 0 ≤ p.θ / p.η := div_nonneg hθ.le hη.le
  let g : Z → ℝ := fun u ↦ ε u * (p.θ / p.η) - Real.log (1 + ε u * (p.θ / p.η))
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ by
    have hpos := (one_add_eps_mul_pos hB_nn hBM hε_bd hdfe_nn hM u).1
    dsimp only [g]
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hg_int : Integrable g ν := by
    have hbd : ∀ u, |g u| ≤ 2 * (B * M) + |Real.log (1 - B * M)| := fun u ↦ by
      have hpos := one_add_eps_mul_pos hB_nn hBM hε_bd hdfe_nn hM u
      have hεu := abs_le.mp (hε_bd u)
      have hmul_hi : ε u * (p.θ / p.η) ≤ B * M := mul_le_mul hεu.2 hM hdfe_nn hB_nn
      have hmul_lo : -(B * M) ≤ ε u * (p.θ / p.η) := by nlinarith
      have hlog_lo : Real.log (1 - B * M) ≤ Real.log (1 + ε u * (p.θ / p.η)) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_hi : Real.log (1 + ε u * (p.θ / p.η)) ≤ ε u * (p.θ / p.η) := by
        linarith [Real.log_le_sub_one_of_pos hpos.1]
      dsimp only [g]
      rw [abs_of_nonneg (hg_nn u)]
      linarith [neg_abs_le (Real.log (1 - B * M))]
    refine Integrable.of_bound ?_ (2 * (B * M) + |Real.log (1 - B * M)|)
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hbd u)
    exact ((hε.mul_const _).sub ((measurable_const.add (hε.mul_const _)).log)).aestronglyMeasurable
  have hpos_int : 0 < ∫ u, g u ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg_nn) hg_int]
    refine lt_of_lt_of_le hA_pos (measure_mono fun u hu ↦ ?_)
    rw [Function.mem_support]
    have hmul_ne : ε u * (p.θ / p.η) ≠ 0 := mul_ne_zero (hA_nz u hu) (div_pos hθ hη).ne'
    have hne1 : 1 + ε u * (p.θ / p.η) ≠ 1 := fun h1 ↦ hmul_ne (by linarith)
    have hpos := (one_add_eps_mul_pos hB_nn hBM hε_bd hdfe_nn hM u).1
    have hlt := Real.log_lt_sub_one_of_pos hpos hne1
    dsimp only [g]
    linarith
  have hneg_eq : paperPhi p ν ε = -(∫ u, g u ∂ν) := by
    rw [paperPhi_def, jumpLogDrift_def, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [g]; ring
  linarith

/-- The corrected stochastic reproduction number satisfies `stochRepro p ν ε ≤ p.basicRepro`. -/
theorem stochRepro_le_basicRepro {p : SIRParams} (hθ : 0 ≤ p.θ) (hη : 0 < p.η) (hηγ : 0 < p.η + p.γ)
    {ν : Measure Z} {ε : Z → ℝ} {M : ℝ}
    (hbound : HasJumpPositivityBound ε M) (hM : p.θ / p.η ≤ M) :
    stochRepro p ν ε ≤ p.basicRepro := by
  rw [stochRepro_def]
  have hphi : paperPhi p ν ε ≤ 0 := paperPhi_nonpos hθ hη hbound hM
  have hdiv : paperPhi p ν ε / (p.η + p.γ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hphi hηγ.le
  linarith

/-- Strict inequality `stochRepro p ν ε < p.basicRepro` when `paperPhi p ν ε < 0`. -/
theorem stochRepro_lt_basicRepro {p : SIRParams} (hηγ : 0 < p.η + p.γ)
    {ν : Measure Z} {ε : Z → ℝ} (hphi : paperPhi p ν ε < 0) :
    stochRepro p ν ε < p.basicRepro := by
  rw [stochRepro_def]
  have hdiv : paperPhi p ν ε / (p.η + p.γ) < 0 := div_neg_of_neg_of_pos hphi hηγ
  linarith

private lemma integrable_logJumpDiff {ε : Z → ℝ} {B M s : ℝ}
    (hε : Measurable ε) (hB_nn : 0 ≤ B) (hBM : B * M < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    {ν : Measure Z} [IsFiniteMeasure ν] (hs0 : 0 ≤ s) (hsM : s ≤ M) :
    Integrable (fun u ↦ Real.log (1 + ε u * s) - ε u * s) ν := by
  refine Integrable.of_bound
    (((measurable_const.add (hε.mul_const s)).log.sub (hε.mul_const s)).aestronglyMeasurable)
    (2 * (B * M) + |Real.log (1 - B * M)|)
    (ae_of_all _ fun u ↦ ?_)
  have hpos := one_add_eps_mul_pos hB_nn hBM hε_bd hs0 hsM u
  have hεu := abs_le.mp (hε_bd u)
  have hmul_hi : ε u * s ≤ B * M := mul_le_mul hεu.2 hsM hs0 hB_nn
  have hmul_lo : -(B * M) ≤ ε u * s := by nlinarith
  have hlog_lo : Real.log (1 - B * M) ≤ Real.log (1 + ε u * s) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_hi : Real.log (1 + ε u * s) ≤ ε u * s := by linarith [Real.log_le_sub_one_of_pos hpos.1]
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith [neg_abs_le (Real.log (1 - B * M))]

/-- `jumpLogDrift ν ε` is antitone (monotone decreasing) on `[0, M]`. -/
theorem jumpLogDrift_antitoneOn {ν : Measure Z} [IsFiniteMeasure ν] {ε : Z → ℝ} {M : ℝ}
    (hbound : HasJumpPositivityBound ε M) :
    AntitoneOn (jumpLogDrift ν ε) (Icc 0 M) := by
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  intro s₁ hs₁ s₂ hs₂ hsle
  rw [jumpLogDrift_def, jumpLogDrift_def]
  refine integral_mono
    (integrable_logJumpDiff hε hB_nn hBM hε_bd hs₂.1 hs₂.2)
    (integrable_logJumpDiff hε hB_nn hBM hε_bd hs₁.1 hs₁.2) fun u ↦ ?_
  let f : ℝ → ℝ := fun s ↦ Real.log (1 + ε u * s) - ε u * s
  have hf_anti : AntitoneOn f (Icc 0 M) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 M) ?_ ?_ ?_
    · intro s hs
      have hc_arg : ContinuousOn (fun r : ℝ ↦ 1 + ε u * r) (Icc 0 M) :=
        continuousOn_const.add (continuousOn_const.mul continuousOn_id)
      exact ((hc_arg.log
        fun r hr ↦ (one_add_eps_mul_pos hB_nn hBM hε_bd hr.1 hr.2 u).1.ne').sub
        (continuousOn_const.mul continuousOn_id)) s hs
    · intro s hs
      rw [interior_Icc] at hs
      have hpos := (one_add_eps_mul_pos hB_nn hBM hε_bd hs.1.le hs.2.le u).1
      have hd : HasDerivAt f (ε u / (1 + ε u * s) - ε u) s := by
        have h1 : HasDerivAt (fun r ↦ 1 + ε u * r) (ε u) s := by
          simpa using ((hasDerivAt_id s).const_mul (ε u)).const_add (1 : ℝ)
        exact ((h1.log hpos.ne').sub ((hasDerivAt_id s).const_mul (ε u))).congr_deriv
          (by field_simp [hpos.ne'])
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hpos := (one_add_eps_mul_pos hB_nn hBM hε_bd hs.1.le hs.2.le u).1
      have hd : HasDerivAt f (ε u / (1 + ε u * s) - ε u) s := by
        have h1 : HasDerivAt (fun r ↦ 1 + ε u * r) (ε u) s := by
          simpa using ((hasDerivAt_id s).const_mul (ε u)).const_add (1 : ℝ)
        exact ((h1.log hpos.ne').sub ((hasDerivAt_id s).const_mul (ε u))).congr_deriv
          (by field_simp [hpos.ne'])
      rw [hd.deriv]
      have hrew : ε u / (1 + ε u * s) - ε u = -((ε u) ^ 2 * s) / (1 + ε u * s) := by
        field_simp [hpos.ne']; ring
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hs.1.le))
        hpos.le
  exact hf_anti hs₁ hs₂ hsle

/-- `jumpLogDrift ν ε` is concave on `[0, M]`. -/
theorem jumpLogDrift_concaveOn {ν : Measure Z} [IsFiniteMeasure ν] {ε : Z → ℝ} {M : ℝ}
    (hbound : HasJumpPositivityBound ε M) :
    ConcaveOn ℝ (Icc 0 M) (jumpLogDrift ν ε) := by
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  refine ⟨convex_Icc 0 M, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  let s₃ := a * s₁ + b * s₂
  have hs₃ : s₃ ∈ Icc 0 M := convex_Icc 0 M hs₁ hs₂ ha hb hab
  simp only [smul_eq_mul, jumpLogDrift_def]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add
      ((integrable_logJumpDiff hε hB_nn hBM hε_bd hs₁.1 hs₁.2).const_mul a)
      ((integrable_logJumpDiff hε hB_nn hBM hε_bd hs₂.1 hs₂.2).const_mul b)]
  refine integral_mono
    (((integrable_logJumpDiff hε hB_nn hBM hε_bd hs₁.1 hs₁.2).const_mul a).add
      ((integrable_logJumpDiff hε hB_nn hBM hε_bd hs₂.1 hs₂.2).const_mul b))
    (integrable_logJumpDiff hε hB_nn hBM hε_bd hs₃.1 hs₃.2) fun u ↦ ?_
  have h1 := (one_add_eps_mul_pos hB_nn hBM hε_bd hs₁.1 hs₁.2 u).1
  have h2 := (one_add_eps_mul_pos hB_nn hBM hε_bd hs₂.1 hs₂.2 u).1
  have hlog_conc :=
    _root_.strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr h1) (mem_Ioi.mpr h2) ha hb hab
  simp only [smul_eq_mul] at hlog_conc
  have hlin : a * (1 + ε u * s₁) + b * (1 + ε u * s₂) = 1 + ε u * s₃ := by
    dsimp only [s₃]
    calc
      a * (1 + ε u * s₁) + b * (1 + ε u * s₂) = (a + b) + ε u * (a * s₁ + b * s₂) := by ring
      _ = 1 + ε u * (a * s₁ + b * s₂) := by rw [hab]
  rw [hlin] at hlog_conc
  have hlin2 : a * (ε u * s₁) + b * (ε u * s₂) = ε u * s₃ := by dsimp only [s₃]; ring
  dsimp only [Pi.add_apply]
  linarith

/-- Continuity of `jumpLogDrift ν ε` on `[0, M]`. -/
theorem jumpLogDrift_continuousOn {ν : Measure Z} [IsFiniteMeasure ν] {ε : Z → ℝ} {M : ℝ}
    (hbound : HasJumpPositivityBound ε M) :
    ContinuousOn (jumpLogDrift ν ε) (Icc 0 M) := by
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  have heq : jumpLogDrift ν ε = fun s ↦ ∫ u, (Real.log (1 + ε u * s) - ε u * s) ∂ν := by
    funext s; rw [jumpLogDrift_def]
  rw [heq]
  refine continuousOn_of_dominated
    (bound := fun _ ↦ B * M - Real.log (1 - B * M))
    (fun s _ ↦ ((measurable_const.add (hε.mul_const s)).log.sub
      (hε.mul_const s)).aestronglyMeasurable)
    (fun s hs ↦ ae_of_all _ fun u ↦ ?_)
    (integrable_const (B * M - Real.log (1 - B * M)))
    (ae_of_all _ fun u ↦ ?_)
  · have hpos := one_add_eps_mul_pos hB_nn hBM hε_bd hs.1 hs.2 u
    have hεu := abs_le.mp (hε_bd u)
    have hmul_hi : ε u * s ≤ B * M := mul_le_mul hεu.2 hs.2 hs.1 hB_nn
    have hmul_lo : -(B * M) ≤ ε u * s := by nlinarith [hs.1, hs.2]
    have hlog_lo : Real.log (1 - B * M) ≤ Real.log (1 + ε u * s) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_hi : Real.log (1 + ε u * s) ≤ ε u * s := by
      linarith [Real.log_le_sub_one_of_pos hpos.1]
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  · have hc_arg : ContinuousOn (fun r : ℝ ↦ 1 + ε u * r) (Icc 0 M) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    exact (hc_arg.log
      fun r hr ↦ (one_add_eps_mul_pos hB_nn hBM hε_bd hr.1 hr.2 u).1.ne').sub
      (continuousOn_const.mul continuousOn_id)

end JumpDriftProperties

/-! ### 3. Itô Logarithmic Decomposition and Compensated SLLN Specializations -/

section ItoLogFormula

/-- Bounded logarithmic jump kernel `y u ↦ log (1 + ε u * max y 0)` used in Itô's formula for
`log I_t`. -/
def logJumpKernel {Z : Type*} (ε : Z → ℝ) (y : ℝ) (u : Z) : ℝ :=
  Real.log (1 + ε u * max y 0)

/-- Defining equation for `logJumpKernel`. -/
theorem logJumpKernel_def {Z : Type*} (ε : Z → ℝ) (y : ℝ) (u : Z) :
    logJumpKernel ε y u = Real.log (1 + ε u * max y 0) := rfl

private lemma log_sirFlowWith_one_sub {p : SIRParams} (hp : p.IsNonneg) (ξEff : ℝ)
    {y : Fin 3 → ℝ} (hy_pos : y ∈ posOrthant3) {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.log (sirFlowWith p ξEff y τ 1) - Real.log (y 1) =
      ∫ s in (0 : ℝ)..τ, (ξEff * sirFlowWith p ξEff y s 0 - (p.η + p.γ)) := by
  have hy_nn := posOrthant3_subset_nonnegOrthant3 hy_pos
  let f : ℝ → ℝ := fun s ↦ Real.log (sirFlowWith p ξEff y s 1)
  have hf_deriv : ∀ s ∈ uIcc 0 τ,
      HasDerivAt f (ξEff * sirFlowWith p ξEff y s 0 - (p.η + p.γ)) s := by
    intro s hs
    rw [uIcc_of_le hτ] at hs
    have hpos_s : 0 < sirFlowWith p ξEff y s 1 :=
      sirFlowWith_mem_posOrthant3 ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy_pos hs.1 1
    have hd_all := hasDerivAt_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy_nn hs.1
    have hd1 := (hasDerivAt_pi.mp hd_all) 1
    rw [sirFieldWith_one] at hd1
    exact (hd1.log hpos_s.ne').congr_deriv (by field_simp [hpos_s.ne'])
  have hf_int : IntervalIntegrable
      (fun s ↦ ξEff * sirFlowWith p ξEff y s 0 - (p.η + p.γ)) volume 0 τ := by
    have hcont : ContinuousOn
        (fun s ↦ ξEff * sirFlowWith p ξEff y s 0 - (p.η + p.γ)) (Icc 0 τ) := by
      have hc0 : ContinuousOn (fun s ↦ sirFlowWith p ξEff y s 0) (Icc 0 τ) :=
        ((continuous_apply 0).comp_continuousOn
          (continuousOn_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy_nn)).mono
          Icc_subset_Ici_self
      exact (continuousOn_const.mul hc0).sub continuousOn_const
    exact hcont.intervalIntegrable_of_Icc hτ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf_int
  have hf0 : f 0 = Real.log (y 1) := by simp [f]
  linarith

/-- Any function `g : (Fin 3 → ℝ) → ℝ` continuous on `nonnegOrthant3` is interval-integrable
along `sirJumpSol p ν ε μ x₀` on `[0, t]` for every `t ≥ 0`. -/
theorem intervalIntegrable_piecewise_sirJumpSol {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z}
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {g : (Fin 3 → ℝ) → ℝ} (hg : ContinuousOn g nonnegOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ g (sirJumpSol p ν ε μ x₀ s)) volume 0 t := by
  let X := sirJumpSol p ν ε μ x₀
  let ξEff := effRate p ν ε
  have hseq := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ
  have hpiece {j : ℕ} (hj_prev : j = 0 ∨ jumpTimeNN μ (j - 1) < ∞) {a b : ℝ}
      (ha : a = prevJumpTime μ j) (hab : a ≤ b)
      (hb_lt : jumpTimeNN μ j = ∞ ∨ b ≤ jumpTime μ j) :
      IntervalIntegrable (fun s ↦ g (X s)) volume a b := by
    subst ha
    have hcont_g : ContinuousOn (fun s ↦ g (sirFlowWith p ξEff
        (jumpStateSeq p ν ε x₀ μ j) (s - prevJumpTime μ j))) (Icc (prevJumpTime μ j) b) := by
      refine hg.comp ((continuousOn_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1
        hp.2.2.2.2 (hseq j).1).comp (continuousOn_id.sub continuousOn_const)
        fun s hs ↦ sub_nonneg.mpr hs.1)
        fun s hs ↦ sirFlowWith_mem_nonnegOrthant3 ξEff hp.1 hp.2.2.1 hp.2.2.2.1
          hp.2.2.2.2 (hseq j).1 (sub_nonneg.mpr hs.1)
    have hint_f := hcont_g.intervalIntegrable_of_Icc (μ := volume) hab
    have hae : ∀ᵐ s ∂volume, s ∈ Ioc (prevJumpTime μ j) b →
        g (sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ j) (s - prevJumpTime μ j)) = g (X s) := by
      have hne : ∀ᵐ s ∂volume, s ≠ b := compl_mem_ae_iff.mpr (measure_singleton b)
      filter_upwards [hne] with s hsb hs_mem
      have hs_lt : jumpTimeNN μ j = ∞ ∨ s < jumpTime μ j := by
        rcases hb_lt with hinf | hle
        · exact Or.inl hinf
        · exact Or.inr ((lt_of_le_of_ne hs_mem.2 hsb).trans_le hle)
      have hcnt := jumpCount_eq_on_interval' hμ hj_prev hs_mem.1.le hs_lt
      have hX_eq : X s = sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ j) (s - prevJumpTime μ j) := by
        dsimp only [X]
        rw [sirJumpSol_def]
        change safeFlow p ξEff (jumpStateSeq p ν ε x₀ μ (jumpCount μ s.toNNReal))
          (s - prevJumpTime μ (jumpCount μ s.toNNReal)) = _
        rw [hcnt, safeFlow_eq_of_mem (hseq j).1 (sub_nonneg.mpr hs_mem.1.le)]
      rw [hX_eq]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint_f ⊢
    exact hint_f.congr_fun_ae ((ae_restrict_iff' measurableSet_Ioc).mpr hae)
  have hleft_int : ∀ k : ℕ, jumpTimeNN μ k < ∞ →
      IntervalIntegrable (fun s ↦ g (X s)) volume 0 (jumpTime μ k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact hpiece (j := 0) (Or.inl rfl) (prevJumpTime_zero μ).symm ENNReal.toReal_nonneg
        (Or.inr le_rfl)
    | succ j ihj =>
      intro hj1
      have hj0 : jumpTimeNN μ j < ∞ := (hμ.jumpTimeNN_strictMono hj1).trans hj1
      have hlt := prevJumpTime_lt_jumpTime_of_fin hμ hj1
      exact (ihj hj0).trans (hpiece (j := j + 1) (Or.inr hj0) rfl hlt.le (Or.inr le_rfl))
  generalize hn : jumpCount μ t.toNNReal = n
  have hprev := prevJumpTime_le_of_jumpCount_eq' hμ ht hn
  cases n with
  | zero =>
    have hlt0 := hprev.2.2.1
    exact hpiece (j := 0) (Or.inl rfl) (prevJumpTime_zero μ).symm ht (hlt0.imp_right le_of_lt)
  | succ m =>
    have hm_fin : jumpTimeNN μ m < ∞ := by
      rcases hprev.2.2.2 with h0 | hfin
      · cases h0
      · simpa using hfin
    have hle_t := hprev.2.1
    have hlt_m1 := hprev.2.2.1
    rw [prevJumpTime_succ] at hle_t
    exact (hleft_int m hm_fin).trans
      (hpiece (j := m + 1) (Or.inr hm_fin) rfl hle_t (hlt_m1.imp_right le_of_lt))

/-- **Pathwise Itô logarithmic identity (`\label{I11}`)**: along `sirJumpSol p ν ε μ x₀` starting
in `posOrthant3`, `log (I_t) - log (I_0)` equals the time integral of
`ξ S_s - (η + γ) + jumpLogDrift ν ε (S_s)` plus the compensated Poisson jump integral of
`logJumpKernel ε (S_{s⁻})`. -/
theorem IsSimpleJumpMeasure.log_sirJumpSol_one_sub_log_zero {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {t : ℝ} (ht : 0 ≤ t) :
    let X := sirJumpSol p ν ε μ x₀
    let SProc : Measure (ℝ≥0 × Z) → ℝ → ℝ := fun μ' s ↦ sirJumpSol p ν ε μ' x₀ s 0
    Real.log (X t 1) - Real.log (x₀ 1) =
      (∫ s in (0 : ℝ)..t, (p.ξ * X s 0 - (p.η + p.γ) + jumpLogDrift ν ε (X s 0))) +
        compPoissonInt SProc (logJumpKernel ε) ν μ t := by
  intro X SProc
  let ξEff := effRate p ν ε
  let M := max (totalPop x₀) (p.θ / p.η)
  have hx₀_nn := posOrthant3_subset_nonnegOrthant3 hx₀
  have hM_nn : 0 ≤ M := le_trans (div_nonneg hp.1 hp.2.2.1.le) (le_max_right _ _)
  have hseq_nn := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀_nn hbound μ
  have hseq_pos := jumpStateSeq_mem_posOrthant3 hp ν hx₀ hbound μ
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  have hpiece_log : ∀ (j : ℕ), (j = 0 ∨ jumpTimeNN μ (j - 1) < ∞) →
      ∀ {b : ℝ}, prevJumpTime μ j ≤ b → (jumpTimeNN μ j = ∞ ∨ b ≤ jumpTime μ j) →
        let xMinus := sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ j) (b - prevJumpTime μ j)
        Real.log (xMinus 1) - Real.log (jumpStateSeq p ν ε x₀ μ j 1) =
          ∫ s in (prevJumpTime μ j)..b, (ξEff * X s 0 - (p.η + p.γ)) := by
    intro j hj_prev b hab hb_lt xMinus
    let a := prevJumpTime μ j
    let yj := jumpStateSeq p ν ε x₀ μ j
    have hshift := log_sirFlowWith_one_sub hp ξEff (hseq_pos j) (sub_nonneg.mpr hab)
    have hcomp : ∫ s in (0 : ℝ)..(b - a), (ξEff * sirFlowWith p ξEff yj s 0 - (p.η + p.γ)) =
        ∫ s in a..b, (ξEff * sirFlowWith p ξEff yj (s - a) 0 - (p.η + p.γ)) := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun s ↦ ξEff * sirFlowWith p ξEff yj s 0 - (p.η + p.γ)) a (a := a) (b := b)
      simpa only [sub_self] using h1.symm
    have hae : ∀ᵐ s ∂volume, s ∈ Ioc a b →
        ξEff * sirFlowWith p ξEff yj (s - a) 0 - (p.η + p.γ) = ξEff * X s 0 - (p.η + p.γ) := by
      have hne : ∀ᵐ s ∂volume, s ≠ b := compl_mem_ae_iff.mpr (measure_singleton b)
      filter_upwards [hne] with s hsb hs_mem
      have hs_lt : jumpTimeNN μ j = ∞ ∨ s < jumpTime μ j := by
        rcases hb_lt with hinf | hle
        · exact Or.inl hinf
        · exact Or.inr ((lt_of_le_of_ne hs_mem.2 hsb).trans_le hle)
      have hcnt := jumpCount_eq_on_interval' hμ hj_prev hs_mem.1.le hs_lt
      have hX_eq : X s = sirFlowWith p ξEff yj (s - a) := by
        dsimp only [X]
        rw [sirJumpSol_def]
        change safeFlow p ξEff (jumpStateSeq p ν ε x₀ μ (jumpCount μ s.toNNReal))
          (s - prevJumpTime μ (jumpCount μ s.toNNReal)) = _
        rw [hcnt, safeFlow_eq_of_mem (hseq_nn j).1 (sub_nonneg.mpr hs_mem.1.le)]
      rw [hX_eq]
    have hint_eq : ∫ s in a..b, (ξEff * sirFlowWith p ξEff yj (s - a) 0 - (p.η + p.γ)) =
        ∫ s in a..b, (ξEff * X s 0 - (p.η + p.γ)) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_ae measurableSet_Ioc hae
    dsimp only [xMinus, a, yj] at hshift hcomp hint_eq ⊢
    linarith
  have hsum_k : ∀ k : ℕ, jumpTimeNN μ k < ∞ →
      Real.log (jumpStateSeq p ν ε x₀ μ (k + 1) 1) - Real.log (x₀ 1) =
        (∫ s in (0 : ℝ)..(jumpTime μ k), (ξEff * X s 0 - (p.η + p.γ))) +
        ∑ j ∈ Finset.range (k + 1),
          Option.elim (jumpMark μ j) (0 : ℝ)
            (fun u ↦ logJumpKernel ε (Function.leftLim (SProc μ) (jumpTime μ j)) u) := by
    intro k
    induction k with
    | zero =>
      intro hk0
      have h0_lt := prevJumpTime_lt_jumpTime_of_fin hμ hk0
      have hp0 := hpiece_log 0 (Or.inl rfl) h0_lt.le (Or.inr le_rfl)
      dsimp only [ξEff] at hp0
      rw [prevJumpTime_zero, jumpStateSeq_zero] at hp0
      rw [jumpStateSeq_succ, safeFlow_eq_of_mem (hseq_nn 0).1 (sub_nonneg.mpr h0_lt.le),
        jumpStateSeq_zero, prevJumpTime_zero, Finset.sum_range_one]
      let xMinus := sirFlowWith p (effRate p ν ε) x₀ (jumpTime μ 0 - 0)
      have hxMinus_pos : xMinus ∈ posOrthant3 :=
        sirFlowWith_mem_posOrthant3 (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hx₀
          (sub_nonneg.mpr h0_lt.le)
      have hxMinus_M : totalPop xMinus ≤ M :=
        (totalPop_sirFlowWith_le (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hx₀_nn
          (sub_nonneg.mpr h0_lt.le)).trans le_rfl
      have hll_S : Function.leftLim (SProc μ) (jumpTime μ 0) = xMinus 0 := by
        have ht0 : Tendsto X (𝓝[<] (jumpTime μ 0)) (𝓝 xMinus) := by
          have hcont_f : ContinuousAt
              (fun r ↦ sirFlowWith p (effRate p ν ε) x₀ (r - 0)) (jumpTime μ 0) :=
            ((continuousOn_sirFlowWith (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
              hx₀_nn).comp (continuousOn_id.sub continuousOn_const)
              fun _ hr ↦ sub_nonneg.mpr hr).continuousAt (Ici_mem_nhds (by simpa using h0_lt))
          refine (hcont_f.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [Ioo_mem_nhdsLT h0_lt] with r hr
          have hcnt := jumpCount_eq_on_interval' hμ (Or.inl rfl) hr.1.le (Or.inr hr.2)
          dsimp only [X]
          rw [sirJumpSol_def]
          dsimp only
          rw [hcnt, jumpStateSeq_zero, prevJumpTime_zero,
            safeFlow_eq_of_mem hx₀_nn (sub_nonneg.mpr (by simpa using hr.1.le))]
        exact leftLim_eq_of_tendsto ((continuous_apply 0).continuousAt.tendsto.comp ht0)
      cases jumpMark μ 0 with
      | none =>
        simp only [Option.elim_none, add_zero]
        dsimp only [ξEff]
        exact hp0
      | some u =>
        simp only [Option.elim_some, jumpUpdate_one, logJumpKernel_def, hll_S]
        have h1pos : 0 < 1 + ε u * xMinus 0 :=
          (one_add_eps_mul_pos hB_nn hBM hε_bd (hxMinus_pos 0).le
            ((coord_le_totalPop_of_mem_nonnegOrthant3
              (posOrthant3_subset_nonnegOrthant3 hxMinus_pos) 0).trans hxMinus_M) u).1
        have hmul_eq : xMinus 1 + ε u * xMinus 0 * xMinus 1 =
            xMinus 1 * (1 + ε u * xMinus 0) := by ring
        dsimp only [xMinus] at hmul_eq hp0 ⊢
        dsimp only [ξEff]
        rw [hmul_eq, Real.log_mul (hxMinus_pos 1).ne' h1pos.ne',
          max_eq_left (hxMinus_pos 0).le]
        linarith
    | succ j ihj =>
      intro hj1
      have hj0 : jumpTimeNN μ j < ∞ := (hμ.jumpTimeNN_strictMono hj1).trans hj1
      have ih' := ihj hj0
      have hlt := prevJumpTime_lt_jumpTime_of_fin hμ hj1
      have hpj := hpiece_log (j + 1) (Or.inr hj0) hlt.le (Or.inr le_rfl)
      let xMinus := sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ (j + 1))
        (jumpTime μ (j + 1) - prevJumpTime μ (j + 1))
      have hxMinus_pos : xMinus ∈ posOrthant3 :=
        sirFlowWith_mem_posOrthant3 ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
          (hseq_pos (j + 1)) (sub_nonneg.mpr hlt.le)
      have hxMinus_M : totalPop xMinus ≤ M :=
        (totalPop_sirFlowWith_le ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
          (hseq_nn (j + 1)).1 (sub_nonneg.mpr hlt.le)).trans
          (max_le (hseq_nn (j + 1)).2 (le_max_right _ _))
      have hll_S : Function.leftLim (SProc μ) (jumpTime μ (j + 1)) = xMinus 0 := by
        have ht1 : Tendsto X (𝓝[<] (jumpTime μ (j + 1))) (𝓝 xMinus) := by
          have hcont_f : ContinuousAt
              (fun r ↦ sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ (j + 1))
                (r - prevJumpTime μ (j + 1))) (jumpTime μ (j + 1)) :=
            ((continuousOn_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
              (hseq_nn (j + 1)).1).comp (continuousOn_id.sub continuousOn_const)
              fun _ hr ↦ sub_nonneg.mpr hr).continuousAt (Ici_mem_nhds hlt)
          refine (hcont_f.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
          have hcnt := jumpCount_eq_on_interval' hμ (k := j + 1) (Or.inr hj0) hr.1.le (Or.inr hr.2)
          dsimp only [X]
          rw [sirJumpSol_def]
          dsimp only
          rw [hcnt, safeFlow_eq_of_mem (hseq_nn (j + 1)).1 (sub_nonneg.mpr hr.1.le)]
        exact leftLim_eq_of_tendsto ((continuous_apply 0).continuousAt.tendsto.comp ht1)
      have hint_0_j1 : IntervalIntegrable (fun s ↦ ξEff * X s 0 - (p.η + p.γ)) volume
          0 (jumpTime μ (j + 1)) := by
        have hcont : ContinuousOn (fun y : Fin 3 → ℝ ↦ ξEff * y 0 - (p.η + p.γ)) nonnegOrthant3 :=
          (continuousOn_const.mul ((continuous_apply 0).continuousOn)).sub continuousOn_const
        exact intervalIntegrable_piecewise_sirJumpSol hp hx₀_nn
          ⟨hε, B, hB_nn, hBM, hε_bd⟩ hμ hcont ENNReal.toReal_nonneg
      have hsplit_int : ∫ s in (0 : ℝ)..(jumpTime μ (j + 1)), (ξEff * X s 0 - (p.η + p.γ)) =
          (∫ s in (0 : ℝ)..(jumpTime μ j), (ξEff * X s 0 - (p.η + p.γ))) +
            ∫ s in (prevJumpTime μ (j + 1))..(jumpTime μ (j + 1)),
              (ξEff * X s 0 - (p.η + p.γ)) := by
        rw [prevJumpTime_succ]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint_0_j1.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc.mpr (Or.inl ⟨ENNReal.toReal_nonneg, hlt.le⟩))))
          (hint_0_j1.mono_set (Set.uIcc_subset_uIcc_right
            (Set.mem_uIcc.mpr (Or.inl ⟨ENNReal.toReal_nonneg, hlt.le⟩))))).symm
      rw [jumpStateSeq_succ, safeFlow_eq_of_mem (hseq_nn (j + 1)).1 (sub_nonneg.mpr hlt.le),
        Finset.sum_range_succ, hsplit_int]
      cases jumpMark μ (j + 1) with
      | none =>
        simp only [Option.elim_none, add_zero]
        dsimp only [xMinus, ξEff] at hpj hsplit_int ih' ⊢
        linarith
      | some u =>
        simp only [Option.elim_some, jumpUpdate_one, hll_S]
        have h1pos : 0 < 1 + ε u * xMinus 0 :=
          (one_add_eps_mul_pos hB_nn hBM hε_bd (hxMinus_pos 0).le
            ((coord_le_totalPop_of_mem_nonnegOrthant3
              (posOrthant3_subset_nonnegOrthant3 hxMinus_pos) 0).trans hxMinus_M) u).1
        have hmul_eq : xMinus 1 + ε u * xMinus 0 * xMinus 1 =
            xMinus 1 * (1 + ε u * xMinus 0) := by ring
        dsimp only [xMinus, ξEff] at hmul_eq hpj hsplit_int ih' ⊢
        rw [hmul_eq, Real.log_mul (hxMinus_pos 1).ne' h1pos.ne',
          logJumpKernel_def, max_eq_left (hxMinus_pos 0).le]
        linarith
  obtain ⟨n, hn⟩ : ∃ n, jumpCount μ t.toNNReal = n := ⟨_, rfl⟩
  have hprev := prevJumpTime_le_of_jumpCount_eq' hμ ht hn
  have hpn := hpiece_log n hprev.2.2.2 hprev.2.1 (hprev.2.2.1.imp_right le_of_lt)
  have hXn_eq : X t = sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ n) (t - prevJumpTime μ n) := by
    change sirJumpSol p ν ε μ x₀ t = _
    rw [sirJumpSol_def, hn]
    change safeFlow p ξEff (jumpStateSeq p ν ε x₀ μ n) (t - prevJumpTime μ n) = _
    rw [safeFlow_eq_of_mem (hseq_nn n).1 (sub_nonneg.mpr hprev.2.1)]
  rw [← hXn_eq] at hpn
  have hcont_det : ContinuousOn (fun y : Fin 3 → ℝ ↦ ξEff * y 0 - (p.η + p.γ)) nonnegOrthant3 :=
    (continuousOn_const.mul ((continuous_apply 0).continuousOn)).sub continuousOn_const
  have hint_0t : IntervalIntegrable (fun s ↦ ξEff * X s 0 - (p.η + p.γ)) volume 0 t :=
    intervalIntegrable_piecewise_sirJumpSol hp hx₀_nn ⟨hε, B, hB_nn, hBM, hε_bd⟩ hμ hcont_det ht
  have hlog_eff : Real.log (X t 1) - Real.log (x₀ 1) =
      (∫ s in (0 : ℝ)..t, (ξEff * X s 0 - (p.η + p.γ))) +
        ∑ j ∈ Finset.range n,
          Option.elim (jumpMark μ j) (0 : ℝ)
            (fun u ↦ logJumpKernel ε (Function.leftLim (SProc μ) (jumpTime μ j)) u) := by
    cases n with
    | zero =>
      rw [prevJumpTime_zero, jumpStateSeq_zero] at hpn
      simpa using hpn
    | succ m =>
      have hm_fin : jumpTimeNN μ m < ∞ := by
        rcases hprev.2.2.2 with h0 | hfin
        · cases h0
        · simpa using hfin
      have hsm := hsum_k m hm_fin
      have hle_t : jumpTime μ m ≤ t := by
        simpa [prevJumpTime_succ] using hprev.2.1
      rw [prevJumpTime_succ] at hpn
      dsimp only at hpn
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_0t.mono_set (Set.uIcc_subset_uIcc_left
          (Set.mem_uIcc.mpr (Or.inl ⟨ENNReal.toReal_nonneg, hle_t⟩))))
        (hint_0t.mono_set (Set.uIcc_subset_uIcc_right
          (Set.mem_uIcc.mpr (Or.inl ⟨ENNReal.toReal_nonneg, hle_t⟩))))
      simp_rw [← jumpTime_def] at hsplit
      linarith
  have hjump_int := (hμ.integral_Ioc_eq_finset_sum t.toNNReal
    (fun q : ℝ≥0 × Z ↦ logJumpKernel ε (Function.leftLim (SProc μ) (q.1 : ℝ)) q.2)).2
  have hjump_eq :
      (∑ j ∈ Finset.range n,
        Option.elim (jumpMark μ j) (0 : ℝ)
          (fun u ↦ logJumpKernel ε (Function.leftLim (SProc μ) (jumpTime μ j)) u)) =
      ∫ q in Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ,
        logJumpKernel ε (Function.leftLim (SProc μ) (q.1 : ℝ)) q.2 ∂μ := by
    rw [hjump_int, hn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases jumpMark μ j with
    | none => simp
    | some u => simp only [Option.elim_some, jumpTime_def, ENNReal.coe_toNNReal_eq_toReal]
  have hint_drift : IntervalIntegrable (fun s ↦ jumpLogDrift ν ε (X s 0)) volume 0 t := by
    let safeDrift : (Fin 3 → ℝ) → ℝ := fun y ↦ jumpLogDrift ν ε (min (max (y 0) 0) M)
    have hc_safe : ContinuousOn safeDrift nonnegOrthant3 :=
      (jumpLogDrift_continuousOn ⟨hε, B, hB_nn, hBM, hε_bd⟩).comp
        (((continuous_apply 0).max continuous_const).min continuous_const).continuousOn
        fun y _ ↦ ⟨le_min (le_max_right _ _) hM_nn, min_le_right _ _⟩
    have hint_safe := intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp hx₀_nn
      ⟨hε, B, hB_nn, hBM, hε_bd⟩ hμ hc_safe ht
    refine hint_safe.congr fun s hs ↦ ?_
    rw [uIoc_of_le ht] at hs
    have hXs := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hx₀_nn ⟨hε, B, hB_nn, hBM, hε_bd⟩ hs.1.le
    have hXs0_nn : 0 ≤ X s 0 := hXs.1 0
    have hXs0_M : X s 0 ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2
    dsimp only [X] at hXs0_nn hXs0_M
    simp only [safeDrift, max_eq_left hXs0_nn, min_eq_left hXs0_M]
    rfl
  have hint_eps_S : IntervalIntegrable (fun s ↦ (∫ u, ε u ∂ν) * X s 0) volume 0 t := by
    have hc_eS : ContinuousOn (fun y : Fin 3 → ℝ ↦ (∫ u, ε u ∂ν) * y 0) nonnegOrthant3 :=
      continuousOn_const.mul (continuous_apply 0).continuousOn
    exact intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp hx₀_nn
      ⟨hε, B, hB_nn, hBM, hε_bd⟩ hμ hc_eS ht
  have hint_nu : IntervalIntegrable (fun s ↦ ∫ u, logJumpKernel ε (SProc μ s) u ∂ν) volume 0 t := by
    refine (hint_drift.add hint_eps_S).congr fun s hs ↦ ?_
    rw [uIoc_of_le ht] at hs
    have hXs := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hx₀_nn ⟨hε, B, hB_nn, hBM, hε_bd⟩ hs.1.le
    have hXs0_nn : 0 ≤ X s 0 := hXs.1 0
    have hXs0_M : X s 0 ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2
    have hint1 := integrable_logJumpDiff (ν := ν) hε hB_nn hBM hε_bd hXs0_nn hXs0_M
    have hint2 : Integrable (fun u ↦ ε u * X s 0) ν :=
      (integrable_eps_of_bound ⟨hε, B, hB_nn, hBM, hε_bd⟩).mul_const _
    rw [jumpLogDrift_def, ← integral_mul_const, ← integral_add hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [X] at hXs0_nn ⊢
    simp only [SProc, logJumpKernel_def, max_eq_left hXs0_nn]
    ring
  rw [hlog_eff, hjump_eq, compPoissonInt_def]
  have hcombine :
      (∫ s in (0 : ℝ)..t, (ξEff * X s 0 - (p.η + p.γ))) +
        ∫ s in (0 : ℝ)..t, ∫ u, logJumpKernel ε (SProc μ s) u ∂ν =
      ∫ s in (0 : ℝ)..t, (p.ξ * X s 0 - (p.η + p.γ) + jumpLogDrift ν ε (X s 0)) := by
    rw [← intervalIntegral.integral_add hint_0t hint_nu]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    have hXs := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hx₀_nn ⟨hε, B, hB_nn, hBM, hε_bd⟩ hs.1
    have hXs0_nn : 0 ≤ X s 0 := hXs.1 0
    have hXs0_M : X s 0 ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2
    have hint1 := integrable_logJumpDiff (ν := ν) hε hB_nn hBM hε_bd hXs0_nn hXs0_M
    have hint2 : Integrable (fun u ↦ ε u * X s 0) ν :=
      (integrable_eps_of_bound ⟨hε, B, hB_nn, hBM, hε_bd⟩).mul_const _
    have hnu_eq : ∫ u, logJumpKernel ε (SProc μ s) u ∂ν =
        jumpLogDrift ν ε (X s 0) + (∫ u, ε u ∂ν) * X s 0 := by
      rw [jumpLogDrift_def, ← integral_mul_const, ← integral_add hint1 hint2]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [X] at hXs0_nn ⊢
      simp only [SProc, logJumpKernel_def, max_eq_left hXs0_nn]
      ring
    rw [hnu_eq]
    simp only [ξEff, effRate_def]
    ring
  linarith

/-- Strong law of large numbers for the compensated logarithmic jump integral in `\label{I11}`. -/
theorem ae_tendsto_logJumpCompensated_div_zero {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν)) :
    let SProc : Measure (ℝ≥0 × Z) → ℝ → ℝ := fun μ' s ↦ sirJumpSol p ν ε μ' x₀ s 0
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) t / t)
      atTop (𝓝 0) := by
  intro SProc
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  let M := max (totalPop x₀) (p.θ / p.η)
  let C := max |Real.log (1 - B * M)| |Real.log (1 + B * M)|
  have hM : 0 ≤ M := le_trans (div_nonneg hp.1 hp.2.2.1.le) (le_max_right _ _)
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ae_tendsto_causalCompensatedPoisson_div_zero hPrm hM hC
    (fun s _ ↦ (continuous_apply 0).measurable.comp (measurable_sirJumpSol hp ν hε x₀ s))
    (fun μ hμ T s hs ↦ congrFun (sirJumpSol_restrict_Ioc p ν ε x₀ hμ T hs) 0)
    (fun μ hμ s hs ↦ by
      have h := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hx₀ ⟨hε, B, hB_nn, hBM, hε_bd⟩ hs
      dsimp only [SProc]
      rw [abs_of_nonneg (h.1 0)]
      exact (coord_le_totalPop_of_mem_nonnegOrthant3 h.1 0).trans h.2)
    (fun μ hμ s hs ↦ by
      obtain ⟨l, hl⟩ := hμ.tendsto_sirJumpSol_nhdsLT hp ν hx₀ ⟨hε, B, hB_nn, hBM, hε_bd⟩ hs
      exact ⟨l 0, (continuous_apply 0).continuousAt.tendsto.comp hl⟩)
    (fun μ hμ ↦ (hμ.ae_continuousAt_sirJumpSol hp ν hx₀ ⟨hε, B, hB_nn, hBM, hε_bd⟩).mono
      fun _ hs ↦ (continuous_apply 0).continuousAt.comp hs)
    (fun y ↦ (measurable_const.add (hε.mul_const (max y 0))).log)
    (fun y hy u ↦ by
      have hy0 : 0 ≤ max y 0 := le_max_right y 0
      have hyM : max y 0 ≤ M := max_le (abs_le.mp hy).2 hM
      have hpos := one_add_eps_mul_pos hB_nn hBM hε_bd hy0 hyM u
      have hεu := abs_le.mp (hε_bd u)
      have hmul_lo : -(B * M) ≤ ε u * max y 0 := by nlinarith
      have hlog_lo : Real.log (1 - B * M) ≤ Real.log (1 + ε u * max y 0) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_hi : Real.log (1 + ε u * max y 0) ≤ Real.log (1 + B * M) :=
        Real.log_le_log hpos.1 hpos.2
      rw [logJumpKernel_def, abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -C ≤ -|Real.log (1 - B * M)| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le (Real.log (1 - B * M))]
      · have h2 : |Real.log (1 + B * M)| ≤ C := le_max_right _ _
        linarith [le_abs_self (Real.log (1 + B * M))])
    (fun u ↦ ((continuousOn_const.add
      (continuousOn_const.mul (continuous_id.max continuous_const).continuousOn)).log
      fun y hy ↦ (one_add_eps_mul_pos hB_nn hBM hε_bd (le_max_right y 0)
        (max_le (abs_le.mp (abs_le.mpr hy)).2 hM) u).1.ne'))

/-- Strong law of large numbers for the compensated linear jump integral
`∫_0^t ∫_Z ε(u) S_{s⁻} I_{s⁻} \bar{π}(ds, du)`. -/
theorem ae_tendsto_linearJumpCompensated_div_zero {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν)) :
    let SIProc : Measure (ℝ≥0 × Z) → ℝ → ℝ :=
      fun μ' s ↦ sirJumpSol p ν ε μ' x₀ s 0 * sirJumpSol p ν ε μ' x₀ s 1
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ compPoissonInt SIProc (fun y u ↦ ε u * y) ν (Prm ω) t / t)
      atTop (𝓝 0) := by
  intro SIProc
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  let M := max (totalPop x₀) (p.θ / p.η)
  have hM : 0 ≤ M := le_trans (div_nonneg hp.1 hp.2.2.1.le) (le_max_right _ _)
  refine ae_tendsto_causalCompensatedPoisson_div_zero hPrm (sq_nonneg M)
    (mul_nonneg hB_nn (sq_nonneg M))
    (fun s _ ↦ ((continuous_apply 0).measurable.comp (measurable_sirJumpSol hp ν hε x₀ s)).mul
      ((continuous_apply 1).measurable.comp (measurable_sirJumpSol hp ν hε x₀ s)))
    (fun μ hμ T s hs ↦ by
      dsimp only [SIProc]
      rw [sirJumpSol_restrict_Ioc p ν ε x₀ hμ T hs])
    (fun μ hμ s hs ↦ by
      have h := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hx₀ ⟨hε, B, hB_nn, hBM, hε_bd⟩ hs
      dsimp only [SIProc]
      rw [abs_of_nonneg (mul_nonneg (h.1 0) (h.1 1)), sq]
      exact mul_le_mul ((coord_le_totalPop_of_mem_nonnegOrthant3 h.1 0).trans h.2)
        ((coord_le_totalPop_of_mem_nonnegOrthant3 h.1 1).trans h.2) (h.1 1) hM)
    (fun μ hμ s hs ↦ by
      obtain ⟨l, hl⟩ := hμ.tendsto_sirJumpSol_nhdsLT hp ν hx₀ ⟨hε, B, hB_nn, hBM, hε_bd⟩ hs
      exact ⟨l 0 * l 1, ((continuous_apply 0).continuousAt.tendsto.comp hl).mul
        ((continuous_apply 1).continuousAt.tendsto.comp hl)⟩)
    (fun μ hμ ↦ (hμ.ae_continuousAt_sirJumpSol hp ν hx₀ ⟨hε, B, hB_nn, hBM, hε_bd⟩).mono
      fun _ hs ↦ ((continuous_apply 0).continuousAt.comp hs).mul
        ((continuous_apply 1).continuousAt.comp hs))
    (fun y ↦ hε.mul_const y)
    (fun y hy u ↦ by
      rw [abs_mul]
      exact mul_le_mul (hε_bd u) hy (abs_nonneg y) hB_nn)
    (fun _ ↦ (continuousOn_const.mul continuousOn_id))

end ItoLogFormula

end Papers.arxiv_2112_14876
