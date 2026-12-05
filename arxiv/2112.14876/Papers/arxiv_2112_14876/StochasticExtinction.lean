module

public import Papers.arxiv_2112_14876.StochasticBasin

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pathwise Asymptotics from Extinction and Local Disease-Free Basin Trap

This module establishes the pathwise asymptotic consequences of `I_t → 0` and the local basin-trap
estimate around the disease-free equilibrium used to prove unconditional almost-sure extinction
(`Theorem 6`, `\label{Exit-thr}`) of `arXiv:2112.14876` (Section 4):

1. **Deterministic consequences of `I_t → 0`**: `IsSimpleJumpMeasure.exp_mul_sirJumpSol_two_eq`,
   `IsSimpleJumpMeasure.tendsto_recovered_zero_of_tendsto_infected_zero`,
   `IsSimpleJumpMeasure.tendsto_susceptible_dfe_of_tendsto_infected_zero`, and
   `tendsto_log_infected_div_of_tendsto_zero`.
2. **Right-continuity and local extinction basin trap**:
   `IsSimpleJumpMeasure.continuousWithinAt_sirJumpSol_Ici` and `exists_extinction_basin_trap`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Deterministic Convergence of `R_t`, `S_t`, and `log(I_t) / t` from `I_t → 0` -/

section DeterministicFromExtinction

private lemma prevJumpTime_nonneg' {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (k : ℕ) : 0 ≤ prevJumpTime μ k := by
  cases k with
  | zero => exact le_rfl
  | succ m => exact ENNReal.toReal_nonneg

private lemma prevJumpTime_lt_jumpTime_of_fin' {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {k : ℕ} (hk : jumpTimeNN μ k < ∞) : prevJumpTime μ k < jumpTime μ k := by
  cases k with
  | zero =>
    rw [prevJumpTime_zero, jumpTime_def]
    exact ENNReal.toReal_pos (hμ.jumpTimeNN_pos 0).ne' hk.ne
  | succ m =>
    rw [prevJumpTime_succ, jumpTime_def, jumpTime_def]
    exact (ENNReal.toReal_lt_toReal ((hμ.jumpTimeNN_strictMono hk).trans hk).ne hk.ne).mpr
      (hμ.jumpTimeNN_strictMono hk)

private lemma jumpCount_toNNReal_eq_iff'' {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) (t : ℝ) (k : ℕ) :
    jumpCount μ t.toNNReal = k ↔
      match k with
      | 0 => (t.toNNReal : ℝ≥0∞) < jumpTimeNN μ 0
      | m + 1 => jumpTimeNN μ m ≤ t.toNNReal ∧ (t.toNNReal : ℝ≥0∞) < jumpTimeNN μ (m + 1) := by
  have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
  cases k with
  | zero =>
    constructor
    · intro hk0
      by_contra! hle
      have hpos : 1 ≤ jumpCount μ t.toNNReal := (hμ.jumpTimeNN_le_iff 0 t.toNNReal).mp hle
      omega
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

private lemma prevJumpTime_le_of_jumpCount_eq'' {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : jumpCount μ t.toNNReal = k) :
    0 ≤ prevJumpTime μ k ∧ prevJumpTime μ k ≤ t ∧
      (jumpTimeNN μ k = ∞ ∨ t < jumpTime μ k) ∧
      (k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) := by
  rw [jumpCount_toNNReal_eq_iff'' hμ t] at hk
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

private lemma jumpCount_eq_on_interval'' {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {k : ℕ} (hk_prev : k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) {r : ℝ}
    (hr_ge : prevJumpTime μ k ≤ r) (hr_lt : jumpTimeNN μ k = ∞ ∨ r < jumpTime μ k) :
    jumpCount μ r.toNNReal = k := by
  have hr_nn : 0 ≤ r := (prevJumpTime_nonneg' k).trans hr_ge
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
  rw [jumpCount_toNNReal_eq_iff'' hμ r]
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

private lemma safeFlow_eq' {p : SIRParams} {ξEff : ℝ} {x : Fin 3 → ℝ} {t : ℝ}
    (hx : x ∈ nonnegOrthant3) (ht : 0 ≤ t) :
    safeFlow p ξEff x t = sirFlowWith p ξEff x t := by
  classical
  change (if x ∈ nonnegOrthant3 then sirFlowWith p ξEff x (max t 0) else x) = _
  rw [ite_eq_left hx, max_eq_left ht]

private lemma exp_mul_sirFlowWith_two_sub {p : SIRParams} (hp : p.IsNonneg) (ξEff : ℝ)
    {y : Fin 3 → ℝ} (hy_nn : y ∈ nonnegOrthant3) {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.exp ((p.η + p.ρ) * τ) * sirFlowWith p ξEff y τ 2 - y 2 =
      ∫ s in (0 : ℝ)..τ, Real.exp ((p.η + p.ρ) * s) * p.γ * sirFlowWith p ξEff y s 1 := by
  let α : ℝ := p.η + p.ρ
  let f : ℝ → ℝ := fun s ↦ Real.exp (α * s) * sirFlowWith p ξEff y s 2
  let proj2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2
  have hf_deriv : ∀ s ∈ uIcc 0 τ,
      HasDerivAt f (Real.exp (α * s) * p.γ * sirFlowWith p ξEff y s 1) s := by
    intro s hs
    rw [uIcc_of_le hτ] at hs
    have hd2 := proj2.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_sirFlowWith (p := p) ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy_nn hs.1)
    dsimp only [proj2, ContinuousLinearMap.proj_apply] at hd2
    change HasDerivAt (fun r ↦ sirFlowWith p ξEff y r 2)
      (sirFieldWith p ξEff (sirFlowWith p ξEff y s) 2) s at hd2
    rw [sirFieldWith_two] at hd2
    have hexp : HasDerivAt (fun r ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s :=
      (((hasDerivAt_id s).const_mul α).congr_deriv (by ring)).exp
    refine (hexp.mul hd2).congr_deriv ?_
    dsimp only [α]
    ring
  have hf_int : IntervalIntegrable
      (fun s ↦ Real.exp (α * s) * p.γ * sirFlowWith p ξEff y s 1) volume 0 τ := by
    have hc1 : ContinuousOn (fun s ↦ sirFlowWith p ξEff y s 1) (Icc 0 τ) :=
      ((continuous_apply (ι := Fin 3) (A := fun _ : Fin 3 ↦ ℝ) 1).comp_continuousOn
        (continuousOn_sirFlowWith (p := p) ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy_nn)).mono
        Icc_subset_Ici_self
    have hcont :
        ContinuousOn (fun s ↦ Real.exp (α * s) * p.γ * sirFlowWith p ξEff y s 1) (Icc 0 τ) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        continuousOn_const).mul hc1
    exact hcont.intervalIntegrable_of_Icc hτ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf_int
  have hf0 : f 0 = y 2 := by simp [f]
  dsimp only [f, α] at hftc hf0
  linarith

/-- Integrating-factor identity for the recovered compartment `R_t` (which undergoes no jumps)
along `sirJumpSol p ν ε μ x₀`. -/
theorem IsSimpleJumpMeasure.exp_mul_sirJumpSol_two_eq {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z}
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {t : ℝ} (ht : 0 ≤ t) :
    let X := sirJumpSol p ν ε μ x₀
    Real.exp ((p.η + p.ρ) * t) * X t 2 =
      x₀ 2 + ∫ s in (0 : ℝ)..t, Real.exp ((p.η + p.ρ) * s) * p.γ * X s 1 := by
  intro X
  let α : ℝ := p.η + p.ρ
  let ξEff := effRate p ν ε
  have hseq_nn := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ
  have hpiece : ∀ (j : ℕ), (j = 0 ∨ jumpTimeNN μ (j - 1) < ∞) →
      ∀ {b : ℝ}, prevJumpTime μ j ≤ b → (jumpTimeNN μ j = ∞ ∨ b ≤ jumpTime μ j) →
        let xMinus := sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ j) (b - prevJumpTime μ j)
        Real.exp (α * b) * xMinus 2 -
            Real.exp (α * prevJumpTime μ j) * jumpStateSeq p ν ε x₀ μ j 2 =
          ∫ s in (prevJumpTime μ j)..b, Real.exp (α * s) * p.γ * X s 1 := by
    intro j hj_prev b hab hb_lt xMinus
    let a := prevJumpTime μ j
    let yj := jumpStateSeq p ν ε x₀ μ j
    have hshift := exp_mul_sirFlowWith_two_sub hp ξEff (hseq_nn j).1 (sub_nonneg.mpr hab)
    have hmul_shift := congrArg (fun z ↦ Real.exp (α * a) * z) hshift
    have hexp_b : Real.exp (α * a) * (Real.exp (α * (b - a)) * xMinus 2) =
        Real.exp (α * b) * xMinus 2 := by
      rw [← mul_assoc, ← Real.exp_add, show α * a + α * (b - a) = α * b by ring]
    have hcomp : Real.exp (α * a) *
        ∫ s in (0 : ℝ)..(b - a), Real.exp (α * s) * p.γ * sirFlowWith p ξEff yj s 1 =
        ∫ s in a..b, Real.exp (α * s) * p.γ * sirFlowWith p ξEff yj (s - a) 1 := by
      rw [← intervalIntegral.integral_const_mul]
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun s ↦ Real.exp (α * (a + s)) * p.γ * sirFlowWith p ξEff yj s 1) a (a := a) (b := b)
      have hsimp : (∫ s in (a - a)..(b - a),
          Real.exp (α * (a + s)) * p.γ * sirFlowWith p ξEff yj s 1) =
          ∫ s in (0 : ℝ)..(b - a), Real.exp (α * a) * (Real.exp (α * s) * p.γ *
            sirFlowWith p ξEff yj s 1) := by
        rw [sub_self]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [show α * (a + s) = α * a + α * s by ring, Real.exp_add]
        ring
      have hsimp2 : (∫ s in a..b,
          Real.exp (α * (a + (s - a))) * p.γ * sirFlowWith p ξEff yj (s - a) 1) =
          ∫ s in a..b, Real.exp (α * s) * p.γ * sirFlowWith p ξEff yj (s - a) 1 := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [add_sub_cancel]
      linarith
    have hae : ∀ᵐ s ∂volume, s ∈ Ioc a b →
        Real.exp (α * s) * p.γ * sirFlowWith p ξEff yj (s - a) 1 =
          Real.exp (α * s) * p.γ * X s 1 := by
      have hne : ∀ᵐ s ∂volume, s ≠ b := compl_mem_ae_iff.mpr (measure_singleton b)
      filter_upwards [hne] with s hsb hs_mem
      have hs_lt : jumpTimeNN μ j = ∞ ∨ s < jumpTime μ j := by
        rcases hb_lt with hinf | hle
        · exact Or.inl hinf
        · exact Or.inr ((lt_of_le_of_ne hs_mem.2 hsb).trans_le hle)
      have hcnt := jumpCount_eq_on_interval'' hμ hj_prev hs_mem.1.le hs_lt
      have hX_eq : X s = sirFlowWith p ξEff yj (s - a) := by
        dsimp only [X]
        rw [sirJumpSol_def]
        change safeFlow p ξEff (jumpStateSeq p ν ε x₀ μ (jumpCount μ s.toNNReal))
          (s - prevJumpTime μ (jumpCount μ s.toNNReal)) = _
        rw [hcnt, safeFlow_eq' (hseq_nn j).1 (sub_nonneg.mpr hs_mem.1.le)]
      rw [hX_eq]
    have hint_eq : ∫ s in a..b, Real.exp (α * s) * p.γ * sirFlowWith p ξEff yj (s - a) 1 =
        ∫ s in a..b, Real.exp (α * s) * p.γ * X s 1 := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_ae measurableSet_Ioc hae
    dsimp only [xMinus, a, yj, α] at hmul_shift hexp_b hcomp hint_eq ⊢
    linarith
  have hint_all : ∀ T ≥ (0 : ℝ),
      IntervalIntegrable (fun s ↦ Real.exp (α * s) * p.γ * X s 1) volume 0 T := by
    intro T hT
    have hint1 : IntervalIntegrable (fun s ↦ X s 1) volume 0 T :=
      intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp hx₀ hbound hμ
        (continuous_apply 1).continuousOn hT
    have hcont : ContinuousOn (fun s ↦ Real.exp (α * s) * p.γ) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        continuousOn_const
    exact (hint1.continuousOn_mul hcont).congr fun s _ ↦ by ring
  have hsum_k : ∀ k : ℕ, jumpTimeNN μ k < ∞ →
      Real.exp (α * jumpTime μ k) * jumpStateSeq p ν ε x₀ μ (k + 1) 2 =
        x₀ 2 + ∫ s in (0 : ℝ)..(jumpTime μ k), Real.exp (α * s) * p.γ * X s 1 := by
    intro k
    induction k with
    | zero =>
      intro hk0
      have h0_lt := prevJumpTime_lt_jumpTime_of_fin' hμ hk0
      have hp0 := hpiece 0 (Or.inl rfl) h0_lt.le (Or.inr le_rfl)
      rw [prevJumpTime_zero, jumpStateSeq_zero, mul_zero, Real.exp_zero, one_mul] at hp0
      rw [jumpStateSeq_succ, safeFlow_eq' (hseq_nn 0).1 (sub_nonneg.mpr h0_lt.le),
        jumpStateSeq_zero, prevJumpTime_zero]
      have h2_eq : ((jumpMark μ 0).elim
          (sirFlowWith p ξEff x₀ (jumpTime μ 0 - 0))
          (fun u ↦ jumpUpdate ε u (sirFlowWith p ξEff x₀ (jumpTime μ 0 - 0)))) 2 =
          sirFlowWith p ξEff x₀ (jumpTime μ 0 - 0) 2 := by
        cases jumpMark μ 0 <;> simp
      dsimp only [ξEff] at hp0 h2_eq ⊢
      rw [h2_eq]
      linarith
    | succ j ihj =>
      intro hj1
      have hj0 : jumpTimeNN μ j < ∞ := (hμ.jumpTimeNN_strictMono hj1).trans hj1
      have ih' := ihj hj0
      have hlt := prevJumpTime_lt_jumpTime_of_fin' hμ hj1
      have hpj := hpiece (j + 1) (Or.inr hj0) hlt.le (Or.inr le_rfl)
      have hsplit_int : ∫ s in (0 : ℝ)..(jumpTime μ (j + 1)), Real.exp (α * s) * p.γ * X s 1 =
          (∫ s in (0 : ℝ)..(jumpTime μ j), Real.exp (α * s) * p.γ * X s 1) +
            ∫ s in (prevJumpTime μ (j + 1))..(jumpTime μ (j + 1)),
              Real.exp (α * s) * p.γ * X s 1 := by
        rw [prevJumpTime_succ]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((hint_all _ ENNReal.toReal_nonneg).mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc.mpr (Or.inl ⟨ENNReal.toReal_nonneg, hlt.le⟩))))
          ((hint_all _ ENNReal.toReal_nonneg).mono_set (Set.uIcc_subset_uIcc_right
            (Set.mem_uIcc.mpr (Or.inl ⟨ENNReal.toReal_nonneg, hlt.le⟩))))).symm
      rw [jumpStateSeq_succ, safeFlow_eq' (hseq_nn (j + 1)).1 (sub_nonneg.mpr hlt.le)]
      have h2_eq : ((jumpMark μ (j + 1)).elim
          (sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ (j + 1))
            (jumpTime μ (j + 1) - prevJumpTime μ (j + 1)))
          (fun u ↦ jumpUpdate ε u (sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ (j + 1))
            (jumpTime μ (j + 1) - prevJumpTime μ (j + 1))))) 2 =
          sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ (j + 1))
            (jumpTime μ (j + 1) - prevJumpTime μ (j + 1)) 2 := by
        cases jumpMark μ (j + 1) <;> simp
      dsimp only [ξEff] at hpj h2_eq ⊢
      rw [h2_eq]
      rw [prevJumpTime_succ] at hpj hsplit_int ⊢
      linarith
  obtain ⟨n, hn⟩ : ∃ n, jumpCount μ t.toNNReal = n := ⟨_, rfl⟩
  have hprev := prevJumpTime_le_of_jumpCount_eq'' hμ ht hn
  have hpn := hpiece n hprev.2.2.2 hprev.2.1 (hprev.2.2.1.imp_right le_of_lt)
  have hXn_eq : X t = sirFlowWith p ξEff (jumpStateSeq p ν ε x₀ μ n) (t - prevJumpTime μ n) := by
    change sirJumpSol p ν ε μ x₀ t = _
    rw [sirJumpSol_def, hn]
    change safeFlow p ξEff (jumpStateSeq p ν ε x₀ μ n) (t - prevJumpTime μ n) = _
    rw [safeFlow_eq' (hseq_nn n).1 (sub_nonneg.mpr hprev.2.1)]
  rw [← hXn_eq] at hpn
  cases n with
  | zero =>
    rw [prevJumpTime_zero, jumpStateSeq_zero, mul_zero, Real.exp_zero, one_mul] at hpn
    dsimp only [α] at hpn ⊢
    linarith
  | succ m =>
    have hm_fin : jumpTimeNN μ m < ∞ := by
      rcases hprev.2.2.2 with h0 | hfin
      · cases h0
      · simpa using hfin
    have hsm := hsum_k m hm_fin
    have hle_t : jumpTime μ m ≤ t := by
      simpa [prevJumpTime_succ] using hprev.2.1
    rw [prevJumpTime_succ] at hpn
    have hsplit_int : ∫ s in (0 : ℝ)..t, Real.exp (α * s) * p.γ * X s 1 =
        (∫ s in (0 : ℝ)..(jumpTime μ m), Real.exp (α * s) * p.γ * X s 1) +
          ∫ s in (jumpTime μ m)..t, Real.exp (α * s) * p.γ * X s 1 :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hint_all t ht).mono_set (Set.uIcc_subset_uIcc_left
          (Set.mem_uIcc.mpr (Or.inl ⟨ENNReal.toReal_nonneg, hle_t⟩))))
        ((hint_all t ht).mono_set (Set.uIcc_subset_uIcc_right
          (Set.mem_uIcc.mpr (Or.inl ⟨ENNReal.toReal_nonneg, hle_t⟩))))).symm
    dsimp only [α] at hpn hsm hsplit_int ⊢
    linarith

/-- Pathwise extinction of the infected compartment `I_t → 0` implies `R_t → 0`. -/
theorem IsSimpleJumpMeasure.tendsto_recovered_zero_of_tendsto_infected_zero {Z : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos)
    {ν : Measure Z} {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    (hI : Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε μ x₀ t 1) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε μ x₀ t 2) atTop (𝓝 0) := by
  let X := sirJumpSol p ν ε μ x₀
  let α : ℝ := p.η + p.ρ
  have hα_pos : 0 < α := by dsimp only [α]; linarith [hp.η_pos, hp.ρ_pos]
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  let δ : ℝ := α * ε' / (2 * (p.γ + 1))
  have hδ_pos : 0 < δ := by
    have := hp.γ_pos
    positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hI.eventually (Iic_mem_nhds hδ_pos))
  let T := max T₁ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  let C₁ : ℝ := x₀ 2 + ∫ s in (0 : ℝ)..T, Real.exp (α * s) * p.γ * X s 1
  have hexp_lim : Tendsto (fun t : ℝ ↦ C₁ * Real.exp (-α * t)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := C₁)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos)))
    rw [mul_zero] at h1
    exact h1.congr fun t ↦ by dsimp only [Function.comp_def, id_eq]
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hexp_lim.eventually (Iio_mem_nhds (half_pos hε')))
  refine ⟨max T T₂, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht_nn : 0 ≤ t := hT_nn.trans htT
  have hint_all : IntervalIntegrable (fun s ↦ Real.exp (α * s) * p.γ * X s 1) volume 0 t := by
    have hint1 : IntervalIntegrable (fun s ↦ X s 1) volume 0 t :=
      intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hx₀ hbound hμ
        (continuous_apply 1).continuousOn ht_nn
    have hcont : ContinuousOn (fun s ↦ Real.exp (α * s) * p.γ) (uIcc 0 t) := by
      rw [uIcc_of_le ht_nn]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        continuousOn_const
    exact (hint1.continuousOn_mul hcont).congr fun s _ ↦ by ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hT_nn, htT⟩))))
    (hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hT_nn, htT⟩))))
  have htail_le : ∫ s in T..t, Real.exp (α * s) * p.γ * X s 1 ≤ (ε' / 2) * Real.exp (α * t) := by
    have hftc : ∫ s in T..t, Real.exp (α * s) * p.γ * δ =
        (p.γ * δ / α) * (Real.exp (α * t) - Real.exp (α * T)) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := T) (b := t) (f := fun s ↦ (p.γ * δ / α) * Real.exp (α * s))
        (f' := fun s ↦ Real.exp (α * s) * p.γ * δ)
        (fun s _ ↦ by
          have hexp : HasDerivAt (fun r ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s :=
            (((hasDerivAt_id s).const_mul α).congr_deriv (by ring)).exp
          refine (hexp.const_mul (p.γ * δ / α)).congr_deriv ?_
          field_simp [hα_pos.ne'])
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          continuousOn_const).mul continuousOn_const).intervalIntegrable
      rw [h1]
      ring
    have hmono : ∫ s in T..t, Real.exp (α * s) * p.γ * X s 1 ≤
        ∫ s in T..t, Real.exp (α * s) * p.γ * δ :=
      intervalIntegral.integral_mono_on htT
        (hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hT_nn, htT⟩))))
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          continuousOn_const).mul continuousOn_const).intervalIntegrable
        fun s hs ↦ by
          have hXs1 := hT₁ s ((le_max_left T₁ 0).trans hs.1)
          exact mul_le_mul_of_nonneg_left hXs1
            (mul_nonneg (Real.exp_pos _).le hp.γ_pos.le)
    have hratio : p.γ * δ / α ≤ ε' / 2 := by
      dsimp only [δ]
      have hγ := hp.γ_pos
      field_simp [hα_pos.ne']
      nlinarith
    have hdiff_le : Real.exp (α * t) - Real.exp (α * T) ≤ Real.exp (α * t) :=
      sub_le_self _ (Real.exp_pos _).le
    have hprod_le : (p.γ * δ / α) * (Real.exp (α * t) - Real.exp (α * T)) ≤
        (ε' / 2) * Real.exp (α * t) :=
      mul_le_mul hratio hdiff_le (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left htT hα_pos.le))) (half_pos hε').le
    linarith
  have hid := hμ.exp_mul_sirJumpSol_two_eq (ν := ν) (ε := ε) hp.isNonneg hx₀ hbound ht_nn
  dsimp only at hid
  have hmul_le : Real.exp (α * t) * X t 2 ≤ C₁ + (ε' / 2) * Real.exp (α * t) := by
    dsimp only [C₁, α] at hid ⊢
    linarith
  have hXt2_le : X t 2 ≤ C₁ * Real.exp (-α * t) + ε' / 2 := by
    have hmul_cancel : Real.exp (-α * t) * (Real.exp (α * t) * X t 2) = X t 2 := by
      rw [← mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, one_mul]
    have hmul_rhs : Real.exp (-α * t) * (C₁ + (ε' / 2) * Real.exp (α * t)) =
        C₁ * Real.exp (-α * t) + ε' / 2 := by
      rw [mul_add, mul_comm (Real.exp (-α * t)) C₁, ← mul_assoc,
        mul_comm (Real.exp (-α * t)) (ε' / 2), mul_assoc, ← Real.exp_add,
        show -α * t + α * t = 0 by ring, Real.exp_zero, mul_one]
    have hle' : Real.exp (-α * t) * (Real.exp (α * t) * X t 2) ≤
        Real.exp (-α * t) * (C₁ + (ε' / 2) * Real.exp (α * t)) :=
      mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos _).le
    linarith
  have hXt2_nn : 0 ≤ X t 2 :=
    (hμ.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀ hbound ht_nn).1 2
  have hC_bd : C₁ * Real.exp (-α * t) < ε' / 2 := hT₂ t ((le_max_right T T₂).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hXt2_nn]
  have hsum_eps : C₁ * Real.exp (-α * t) + ε' / 2 < ε' := by linarith
  exact hXt2_le.trans_lt hsum_eps

/-- Pathwise extinction `I_t → 0` implies `S_t → θ / η`. -/
theorem IsSimpleJumpMeasure.tendsto_susceptible_dfe_of_tendsto_infected_zero {Z : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos)
    {ν : Measure Z} {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    (hI : Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε μ x₀ t 1) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε μ x₀ t 0) atTop (𝓝 (p.θ / p.η)) := by
  let X := sirJumpSol p ν ε μ x₀
  have hR := hμ.tendsto_recovered_zero_of_tendsto_infected_zero (ν := ν) (ε := ε) hp hx₀ hbound hI
  have hN : Tendsto (fun t : ℝ ↦ totalPop (X t)) atTop (𝓝 (p.θ / p.η)) := by
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-p.η * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp.η_pos))
    have hlin : Tendsto (fun s : ℝ ↦ p.θ / p.η + (totalPop x₀ - p.θ / p.η) * Real.exp (-p.η * s))
        atTop (𝓝 (p.θ / p.η + (totalPop x₀ - p.θ / p.η) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
    rw [mul_zero, add_zero] at hlin
    refine hlin.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    exact (hμ.totalPop_sirJumpSol_eq hp.isNonneg ν hx₀ hbound hs).symm
  have hcomb := (hN.sub hI).sub hR
  rw [sub_zero, sub_zero] at hcomb
  refine hcomb.congr fun t ↦ ?_
  simp only [totalPop_def]
  ring

private lemma tendsto_integral_div_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hint : ∀ t ≥ (0 : ℝ), IntervalIntegrable f volume 0 t)
    (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, f s) / t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hf (ε / 2) (half_pos hε)
  let T : ℝ := max T₁ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ := ∫ s in (0 : ℝ)..T, |f s - L|
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hT_pos.le fun _ _ ↦ abs_nonneg _
  have hlimC : Tendsto (fun t : ℝ ↦ C * t⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hlimC.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max T T₂, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := hT_pos.trans_le htT
  have hint_sub : IntervalIntegrable (fun s ↦ f s - L) volume 0 t :=
    (hint t ht_pos.le).sub intervalIntegrable_const
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hT_pos.le, htT⟩))))
    (hint_sub.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hT_pos.le, htT⟩))))
  have hhead : |∫ s in (0 : ℝ)..T, (f s - L)| ≤ C := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ f s - L) hT_pos.le
  have htail : |∫ s in T..t, (f s - L)| ≤ (ε / 2) * (t - T) := by
    have h1 :=
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s ↦ f s - L) htT
    have h2 := intervalIntegral.integral_mono_on htT
      (hint_sub.mono_set (Set.uIcc_subset_uIcc_right
        (Set.mem_uIcc.mpr (Or.inl ⟨hT_pos.le, htT⟩)))).norm
      intervalIntegrable_const fun s hs ↦ (hT₁ s ((le_max_left T₁ 1).trans hs.1)).le
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2
    exact h1.trans h2
  have heq_sub : (∫ s in (0 : ℝ)..t, f s) / t - L =
      (∫ s in (0 : ℝ)..t, (f s - L)) / t := by
    rw [intervalIntegral.integral_sub (hint t ht_pos.le) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t L]
    field_simp [ht_pos.ne']
  rw [Real.dist_eq, heq_sub, abs_div, abs_of_pos ht_pos]
  have habs_tot : |∫ s in (0 : ℝ)..t, (f s - L)| ≤ C + (ε / 2) * t := by
    have htri := abs_add_le (∫ s in (0 : ℝ)..T, (f s - L)) (∫ s in T..t, (f s - L))
    rw [hsplit] at htri
    nlinarith
  have hC_lt : C / t < ε / 2 := by
    have h1 := hT₂ t ((le_max_right T T₂).trans ht)
    rwa [← div_eq_mul_inv] at h1
  calc
    |∫ s in (0 : ℝ)..t, (f s - L)| / t
      ≤ (C + (ε / 2) * t) / t := div_le_div_of_nonneg_right habs_tot ht_pos.le
    _ = C / t + ε / 2 := by field_simp [ht_pos.ne']
    _ < ε / 2 + ε / 2 := add_lt_add_left hC_lt _
    _ = ε := add_halves ε

/-- On any full-measure sample path where `I_t → 0`, `log (I_t) / t → r₀` (and hence
`log (I_t) / t ≤ c` eventually for every `c > r₀`). -/
theorem tendsto_log_infected_div_of_tendsto_zero {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν)) :
    let r₀ := (p.η + p.γ) * (stochRepro p ν ε - 1)
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε (Prm ω) x₀ t 1) atTop (𝓝 0) →
        Tendsto (fun t : ℝ ↦ Real.log (sirJumpSol p ν ε (Prm ω) x₀ t 1) / t) atTop (𝓝 r₀) := by
  intro r₀
  have hθ := hp.θ_pos; have hη := hp.η_pos; have hγ := hp.γ_pos
  have hηγ : 0 < p.η + p.γ := by linarith
  let M := max (totalPop x₀) (p.θ / p.η)
  have hx₀_nn := posOrthant3_subset_nonnegOrthant3 hx₀
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos hθ hη) (le_max_right _ _)
  let h : ℝ → ℝ := fun s ↦ p.ξ * s - (p.η + p.γ) + jumpLogDrift ν ε s
  have hh_dfe : h (p.θ / p.η) = r₀ := by
    dsimp only [h, r₀]
    rw [← paperPhi_def, stochRepro_def, SIRParams.basicRepro_def]
    field_simp [hη.ne', hηγ.ne']
    ring
  have hh_cont : ContinuousOn h (Icc 0 M) :=
    ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).add
      (jumpLogDrift_continuousOn (ν := ν) hbound)
  have hsimp_ae := IsPoissonRandomMeasure.ae_isSimpleJumpMeasure hPrm
  have hslln_ae := ae_tendsto_logJumpCompensated_div_zero hp.isNonneg hx₀_nn hbound hPrm
  filter_upwards [hsimp_ae, hslln_ae] with ω hω hslln hI_zero
  let X := sirJumpSol p ν ε (Prm ω) x₀
  let SProc : Measure (ℝ≥0 × Z) → ℝ → ℝ := fun μ' s ↦ sirJumpSol p ν ε μ' x₀ s 0
  have hS_tend := hω.tendsto_susceptible_dfe_of_tendsto_infected_zero (ν := ν) (ε := ε)
    hp hx₀_nn hbound hI_zero
  have hh_tend : Tendsto (fun s : ℝ ↦ h (X s 0)) atTop (𝓝 r₀) := by
    rw [← hh_dfe]
    have hmem_icc : ∀ᶠ s : ℝ in atTop, X s 0 ∈ Icc 0 M :=
      (eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by
        have hXs := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound hs
        exact ⟨hXs.1 0, (coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2⟩
    exact (hh_cont (p.θ / p.η) ⟨div_nonneg hθ.le hη.le, le_max_right _ _⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hS_tend hmem_icc)
  have hint_h_all : ∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ h (X s 0)) volume 0 t := by
    intro t ht
    have hint_1 : IntervalIntegrable (fun s ↦ p.ξ * X s 0 - (p.η + p.γ)) volume 0 t := by
      have hc_f : ContinuousOn (fun y : Fin 3 → ℝ ↦ p.ξ * y 0 - (p.η + p.γ)) nonnegOrthant3 :=
        (continuousOn_const.mul ((continuous_apply 0).continuousOn)).sub continuousOn_const
      exact intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hx₀_nn
        hbound hω hc_f ht
    have hint_2 : IntervalIntegrable (fun s ↦ jumpLogDrift ν ε (X s 0)) volume 0 t := by
      let safeDrift : (Fin 3 → ℝ) → ℝ := fun y ↦ jumpLogDrift ν ε (min (max (y 0) 0) M)
      have hc_s : ContinuousOn safeDrift nonnegOrthant3 :=
        (jumpLogDrift_continuousOn (ν := ν) hbound).comp
          (((continuous_apply 0).max continuous_const).min continuous_const).continuousOn
          fun y _ ↦ ⟨le_min (le_max_right _ _) hM_pos.le, min_le_right _ _⟩
      refine (intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hx₀_nn
        hbound hω hc_s ht).congr fun s hs ↦ ?_
      rw [uIoc_of_le ht] at hs
      have hXs := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound hs.1.le
      simp only [safeDrift, max_eq_left (hXs.1 0)]
      rw [min_eq_left ((coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2)]
    exact hint_1.add hint_2
  have hcesaro := tendsto_integral_div_of_tendsto hint_h_all hh_tend
  have hlog0_tend : Tendsto (fun t : ℝ ↦ Real.log (x₀ 1) / t) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := Real.log (x₀ 1))).mul
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [mul_zero] at h1
    exact h1.congr fun t ↦ by ring
  have hsum := (hlog0_tend.add hcesaro).add hslln
  rw [zero_add, add_zero] at hsum
  refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  have hlog_eq := hω.log_sirJumpSol_one_sub_log_zero (ν := ν) (ε := ε)
    hp.isNonneg hx₀ hbound ht.le
  dsimp only [Pi.add_apply] at hlog_eq ⊢
  have hlog_t : Real.log (X t 1) =
      Real.log (x₀ 1) + (∫ s in (0 : ℝ)..t, h (X s 0)) +
        compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) t := by
    dsimp only [h]
    linarith
  rw [hlog_t]
  ring

end DeterministicFromExtinction

/-! ### 2. Local Basin Trap Around the Disease-Free Equilibrium -/

section BasinTrap

/-- Right-continuity of `sirJumpSol` at every time `t ≥ 0` on any simple jump measure `μ`. -/
theorem IsSimpleJumpMeasure.continuousWithinAt_sirJumpSol_Ici {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {y : Fin 3 → ℝ} (hy : y ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop y) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (sirJumpSol p ν ε μ y) (Ici t) t := by
  let n := jumpCount μ t.toNNReal
  have hprev := prevJumpTime_le_of_jumpCount_eq'' hμ ht rfl
  have hseq_nn := (jumpStateSeq_mem_nonnegOrthant3 hp ν hy hbound μ n).1
  let tNext : ℝ := if jumpTimeNN μ n = ∞ then t + 1 else jumpTime μ n
  have ht_lt : t < tNext := by
    dsimp only [tNext]
    split_ifs with hinf
    · linarith
    · exact hprev.2.2.1.resolve_left hinf
  have hcont : ContinuousWithinAt
      (fun r : ℝ ↦ sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε y μ n) (r - prevJumpTime μ n))
      (Ici t) t :=
    ((continuousOn_sirFlowWith (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hseq_nn).comp
      (continuousOn_id.sub continuousOn_const)
      fun _ hr ↦ sub_nonneg.mpr (hprev.2.1.trans hr)).continuousWithinAt le_rfl
  refine hcont.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ico_mem_nhdsGE ht_lt] with r hr
    have hr_lt : jumpTimeNN μ n = ∞ ∨ r < jumpTime μ n := by
      dsimp only [tNext] at hr
      split_ifs at hr with hinf
      · exact Or.inl hinf
      · exact Or.inr hr.2
    have hcnt := jumpCount_eq_on_interval'' hμ hprev.2.2.2 (hprev.2.1.trans hr.1) hr_lt
    rw [sirJumpSol_def]
    change safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε y μ (jumpCount μ r.toNNReal))
      (r - prevJumpTime μ (jumpCount μ r.toNNReal)) = _
    rw [hcnt, safeFlow_eq' hseq_nn (sub_nonneg.mpr (hprev.2.1.trans hr.1))]
  · rw [sirJumpSol_def]
    change safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε y μ n) (t - prevJumpTime μ n) = _
    rw [safeFlow_eq' hseq_nn (sub_nonneg.mpr hprev.2.1)]

/-- **Local extinction basin trap**: whenever `stochRepro p ν ε < 1`, for every tolerance
`η_fail > 0` there exist deterministic positive thresholds `δ_S, δ_I, δ_R > 0` (independent of `y`)
such that any path starting at `y ∈ posOrthant3` with `totalPop y ≤ max (totalPop x₀) (p.θ / p.η)`,
`|totalPop y - p.θ / p.η| ≤ δ_S`, `y 1 ≤ δ_I`, and `y 2 ≤ δ_R` satisfies `I_t → 0` as `t → ∞`
except on an event of `P`-measure at most `ENNReal.ofReal η_fail`. -/
theorem exists_extinction_basin_trap {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} (x₀ : Fin 3 → ℝ)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    (hsub : stochRepro p ν ε < 1) {η_fail : ℝ} (hη : 0 < η_fail) :
    ∃ δ_S δ_I δ_R : ℝ, 0 < δ_S ∧ 0 < δ_I ∧ 0 < δ_R ∧ δ_S ≤ p.θ / (2 * p.η) ∧
      ∀ y ∈ posOrthant3, totalPop y ≤ max (totalPop x₀) (p.θ / p.η) →
        |totalPop y - p.θ / p.η| ≤ δ_S → y 1 ≤ δ_I → y 2 ≤ δ_R →
        P {ω | IsSimpleJumpMeasure (Prm ω) ∧
          ¬ Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε (Prm ω) y t 1) atTop (𝓝 0)} ≤
          ENNReal.ofReal η_fail := by
  have hθ := hp.θ_pos; have hη_p := hp.η_pos; have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  have hηγ : 0 < p.η + p.γ := by linarith
  let M₀ := max (totalPop x₀) (p.θ / p.η)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (div_pos hθ hη_p) (le_max_right _ _)
  let r₀ := (p.η + p.γ) * (stochRepro p ν ε - 1)
  have hr₀_neg : r₀ < 0 := mul_neg_of_pos_of_neg hηγ (sub_neg.mpr hsub)
  let h : ℝ → ℝ := fun s ↦ p.ξ * s - (p.η + p.γ) + jumpLogDrift ν ε s
  have hh_dfe : h (p.θ / p.η) = r₀ := by
    dsimp only [h, r₀]
    rw [← paperPhi_def, stochRepro_def, SIRParams.basicRepro_def]
    field_simp [hη_p.ne', hηγ.ne']
    ring
  have hh_cont : ContinuousOn h (Icc 0 M₀) :=
    ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).add
      (jumpLogDrift_continuousOn (ν := ν) hbound)
  have hca := hh_cont (p.θ / p.η) ⟨div_nonneg hθ.le hη_p.le, le_max_right _ _⟩
  rw [Metric.continuousWithinAt_iff] at hca
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hca ((-r₀) / 2) (by linarith)
  let δ_1 := min (δ₀ / 2) (p.θ / (2 * p.η))
  have hδ1_pos : 0 < δ_1 := lt_min (half_pos hδ₀_pos) (div_pos hθ (by positivity))
  let δ_S := δ_1 / 3
  let δ_R := δ_1 / 6
  let α := p.η + p.ρ
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let I_max := min (δ_1 / 6) (α * δ_1 / (6 * (p.γ + 1)))
  have hImax_pos : 0 < I_max := lt_min (by positivity) (by positivity)
  obtain ⟨B_stay, hB_pos, hstay_bd⟩ := exists_compPoissonInt_stay_bound hp.isNonneg
    (le_max_right (totalPop x₀) (p.θ / p.η)) hbound hPrm
    (slope := (-r₀) / 4) (by linarith) hη
  let δ_I := min (I_max / 2) (I_max * Real.exp (-B_stay - 1))
  have hδI_pos : 0 < δ_I := lt_min (half_pos hImax_pos) (mul_pos hImax_pos (Real.exp_pos _))
  refine ⟨δ_S, δ_I, δ_R, by positivity, hδI_pos, by positivity, ?_, ?_⟩
  · have hle1 : δ_1 ≤ p.θ / (2 * p.η) := min_le_right _ _
    dsimp only [δ_S]
    linarith [div_pos hθ (show 0 < 2 * p.η by positivity)]
  intro y hy hyM hyS hyI hyR
  have hy_nn := posOrthant3_subset_nonnegOrthant3 hy
  have hMy_le : max (totalPop y) (p.θ / p.η) ≤ M₀ := max_le hyM (le_max_right _ _)
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  have hbound_y : HasJumpPositivityBound ε (max (totalPop y) (p.θ / p.η)) :=
    ⟨hε, B, hB_nn, (mul_le_mul_of_nonneg_left hMy_le hB_nn).trans_lt hBM, hε_bd⟩
  refine (measure_mono ?_).trans (hstay_bd y hy_nn hyM)
  rintro ω ⟨hω, hnot_lim⟩
  refine ⟨hω, ?_⟩
  intro hstay
  let X := sirJumpSol p ν ε (Prm ω) y
  let SProc : Measure (ℝ≥0 × Z) → ℝ → ℝ := fun μ' s ↦ sirJumpSol p ν ε μ' y s 0
  have hstep_lt : ∀ t ≥ (0 : ℝ), (∀ s ∈ Ico 0 t, X s 1 < I_max) →
      Real.log (X t 1) ≤ Real.log (y 1) + B_stay + (r₀ / 4) * t ∧ X t 1 < I_max := by
    intro t ht hsub_ico
    have hR_le : ∀ s ∈ Ico 0 t, X s 2 ≤ δ_1 / 3 := by
      intro s hs
      have hid := hω.exp_mul_sirJumpSol_two_eq (ν := ν) (ε := ε) hp.isNonneg hy_nn hbound_y hs.1
      dsimp only at hid
      have hint_all : IntervalIntegrable (fun r ↦ Real.exp (α * r) * p.γ * X r 1) volume 0 s := by
        have hint1 : IntervalIntegrable (fun r ↦ X r 1) volume 0 s :=
          intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hy_nn
            hbound_y hω (continuous_apply 1).continuousOn hs.1
        have hcont : ContinuousOn (fun r ↦ Real.exp (α * r) * p.γ) (uIcc 0 s) := by
          rw [uIcc_of_le hs.1]
          exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            continuousOn_const
        exact (hint1.continuousOn_mul hcont).congr fun r _ ↦ by ring
      have hint_le : ∫ r in (0 : ℝ)..s, Real.exp (α * r) * p.γ * X r 1 ≤
          (p.γ * I_max / α) * Real.exp (α * s) := by
        have hftc : ∫ r in (0 : ℝ)..s, Real.exp (α * r) * p.γ * I_max =
            (p.γ * I_max / α) * (Real.exp (α * s) - 1) := by
          have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (a := 0) (b := s) (f := fun r ↦ (p.γ * I_max / α) * Real.exp (α * r))
            (f' := fun r ↦ Real.exp (α * r) * p.γ * I_max)
            (fun r _ ↦ by
              have hexp : HasDerivAt (fun u ↦ Real.exp (α * u)) (Real.exp (α * r) * α) r :=
                (((hasDerivAt_id r).const_mul α).congr_deriv (by ring)).exp
              refine (hexp.const_mul (p.γ * I_max / α)).congr_deriv ?_
              field_simp [hα_pos.ne'])
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
              continuousOn_const).mul continuousOn_const).intervalIntegrable
          rw [h1, mul_zero, Real.exp_zero]
          ring
        have hmono : ∫ r in (0 : ℝ)..s, Real.exp (α * r) * p.γ * X r 1 ≤
            ∫ r in (0 : ℝ)..s, Real.exp (α * r) * p.γ * I_max :=
          intervalIntegral.integral_mono_on hs.1 hint_all
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
              continuousOn_const).mul continuousOn_const).intervalIntegrable
            fun r hr ↦ mul_le_mul_of_nonneg_left (hsub_ico r ⟨hr.1, hr.2.trans_lt hs.2⟩).le
              (mul_nonneg (Real.exp_pos _).le hγ.le)
        have hdiff_le : Real.exp (α * s) - 1 ≤ Real.exp (α * s) := by linarith
        have hprod := mul_le_mul_of_nonneg_left hdiff_le
          (show 0 ≤ p.γ * I_max / α by positivity)
        linarith
      have hmul_le : Real.exp (α * s) * X s 2 ≤
          δ_R + (p.γ * I_max / α) * Real.exp (α * s) := by
        dsimp only [α] at hid ⊢
        linarith
      have hXs2_le : X s 2 ≤ δ_R * Real.exp (-α * s) + p.γ * I_max / α := by
        have hcancel : Real.exp (-α * s) * (Real.exp (α * s) * X s 2) = X s 2 := by
          rw [← mul_assoc, ← Real.exp_add, show -α * s + α * s = 0 by ring, Real.exp_zero, one_mul]
        have hrhs : Real.exp (-α * s) * (δ_R + (p.γ * I_max / α) * Real.exp (α * s)) =
            δ_R * Real.exp (-α * s) + p.γ * I_max / α := by
          rw [mul_add, mul_comm (Real.exp (-α * s)) δ_R, ← mul_assoc,
            mul_comm (Real.exp (-α * s)) (p.γ * I_max / α), mul_assoc, ← Real.exp_add,
            show -α * s + α * s = 0 by ring, Real.exp_zero, mul_one]
        have hle' := mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos (-α * s)).le
        linarith
      have hexp_le1 : Real.exp (-α * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hratio : p.γ * I_max / α ≤ δ_1 / 6 := by
        have hI_le : I_max ≤ α * δ_1 / (6 * (p.γ + 1)) := min_le_right _ _
        rw [div_le_iff₀ hα_pos]
        have h1 : p.γ * I_max ≤ p.γ * (α * δ_1 / (6 * (p.γ + 1))) :=
          mul_le_mul_of_nonneg_left hI_le hγ.le
        have h2 : p.γ * (α * δ_1 / (6 * (p.γ + 1))) ≤ (δ_1 / 6) * α := by
          rw [mul_div_assoc', div_mul_eq_mul_div, mul_comm δ_1 α,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hα_pos, hδ1_pos, hγ]
        linarith
      have hδR_le : δ_R * Real.exp (-α * s) ≤ δ_R :=
        mul_le_of_le_one_right (by positivity) hexp_le1
      dsimp only [δ_R] at hδR_le hXs2_le
      linarith
    have hh_ico : ∀ s ∈ Ico 0 t, h (X s 0) ≤ r₀ / 2 := by
      intro s hs
      have hXs := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hy_nn hbound_y hs.1
      have hXs0_M : X s 0 ≤ M₀ :=
        ((coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2).trans hMy_le
      have hN_eq := hω.totalPop_sirJumpSol_eq hp.isNonneg ν hy_nn hbound_y hs.1
      have hN_close : |totalPop (X s) - p.θ / p.η| ≤ δ_1 / 3 := by
        rw [hN_eq, show p.θ / p.η + (totalPop y - p.θ / p.η) * Real.exp (-p.η * s) - p.θ / p.η =
          (totalPop y - p.θ / p.η) * Real.exp (-p.η * s) by ring, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        have hexp1 : Real.exp (-p.η * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hη_p])
        exact (mul_le_of_le_one_right (abs_nonneg _) hexp1).trans hyS
      have hS_sub : X s 0 - p.θ / p.η =
          (totalPop (X s) - p.θ / p.η) - X s 1 - X s 2 := by
        simp only [totalPop_def]
        ring
      have hS_dist : dist (X s 0) (p.θ / p.η) < δ₀ := by
        rw [Real.dist_eq, hS_sub]
        have htri1 := abs_sub ((totalPop (X s) - p.θ / p.η) - X s 1) (X s 2)
        have htri2 := abs_sub (totalPop (X s) - p.θ / p.η) (X s 1)
        change |totalPop (X s) - p.θ / p.η - X s 1 - X s 2| ≤
          |totalPop (X s) - p.θ / p.η - X s 1| + |X s 2| at htri1
        change |totalPop (X s) - p.θ / p.η - X s 1| ≤
          |totalPop (X s) - p.θ / p.η| + |X s 1| at htri2
        have habs1 : |X s 1| = X s 1 := abs_of_nonneg (hXs.1 1)
        have habs2 : |X s 2| = X s 2 := abs_of_nonneg (hXs.1 2)
        rw [habs2] at htri1
        rw [habs1] at htri2
        have hI_le : X s 1 ≤ δ_1 / 6 := (hsub_ico s hs).le.trans (min_le_left _ _)
        have hR_s := hR_le s hs
        have hδ1_lt : δ_1 < δ₀ :=
          lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
        linarith
      have hnear := hδ₀ ⟨hXs.1 0, hXs0_M⟩ hS_dist
      rw [Real.dist_eq, abs_lt] at hnear
      linarith [hh_dfe, hnear.2]
    have hint_h_le : ∫ s in (0 : ℝ)..t, h (X s 0) ≤ (r₀ / 2) * t := by
      have hint_1 : IntervalIntegrable (fun s ↦ p.ξ * X s 0 - (p.η + p.γ)) volume 0 t := by
        have hc_f : ContinuousOn (fun z : Fin 3 → ℝ ↦ p.ξ * z 0 - (p.η + p.γ)) nonnegOrthant3 :=
          (continuousOn_const.mul ((continuous_apply 0).continuousOn)).sub continuousOn_const
        exact intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hy_nn
          hbound_y hω hc_f ht
      have hint_2 : IntervalIntegrable (fun s ↦ jumpLogDrift ν ε (X s 0)) volume 0 t := by
        let M_y := max (totalPop y) (p.θ / p.η)
        have hMy_pos : 0 < M_y := lt_of_lt_of_le (div_pos hθ hη_p) (le_max_right _ _)
        let safeDrift : (Fin 3 → ℝ) → ℝ := fun z ↦ jumpLogDrift ν ε (min (max (z 0) 0) M_y)
        have hc_s : ContinuousOn safeDrift nonnegOrthant3 :=
          (jumpLogDrift_continuousOn (ν := ν) hbound_y).comp
            (((continuous_apply 0).max continuous_const).min continuous_const).continuousOn
            fun z _ ↦ ⟨le_min (le_max_right _ _) hMy_pos.le, min_le_right _ _⟩
        refine (intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hy_nn
          hbound_y hω hc_s ht).congr fun s hs ↦ ?_
        rw [uIoc_of_le ht] at hs
        have hXs := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hy_nn hbound_y hs.1.le
        simp only [safeDrift, max_eq_left (hXs.1 0)]
        rw [min_eq_left ((coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2)]
      have hint_h : IntervalIntegrable (fun s ↦ h (X s 0)) volume 0 t := hint_1.add hint_2
      let g : ℝ → ℝ := fun s ↦ if s < t then h (X s 0) else r₀ / 2
      have hae_hg : ∀ᵐ s ∂volume, s ∈ uIoc 0 t → h (X s 0) = g s := by
        have hne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
        filter_upwards [hne] with s hst hs_mem
        rw [uIoc_of_le ht] at hs_mem
        simp only [g, ite_eq_left (lt_of_le_of_ne hs_mem.2 hst)]
      have heq_g : ∫ s in (0 : ℝ)..t, h (X s 0) = ∫ s in (0 : ℝ)..t, g s :=
        intervalIntegral.integral_congr_ae hae_hg
      have hint_g : IntervalIntegrable g volume 0 t :=
        hint_h.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_hg)
      have hmono_g : ∫ s in (0 : ℝ)..t, g s ≤ ∫ _ in (0 : ℝ)..t, (r₀ / 2) :=
        intervalIntegral.integral_mono_on ht hint_g intervalIntegrable_const fun s hs ↦ by
          dsimp only [g]
          split_ifs with hlt
          · exact hh_ico s ⟨hs.1, hlt⟩
          · exact le_rfl
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hmono_g
      linarith
    have hlog_eq := hω.log_sirJumpSol_one_sub_log_zero (ν := ν) (ε := ε)
      hp.isNonneg hy hbound_y ht
    dsimp only [Pi.add_apply] at hlog_eq ⊢
    have hstay_t := (abs_le.mp (hstay t ht)).2
    have hlog_bd : Real.log (X t 1) ≤ Real.log (y 1) + B_stay + (r₀ / 4) * t := by
      dsimp only [h] at hint_h_le
      linarith
    refine ⟨hlog_bd, ?_⟩
    have hXt1_pos : 0 < X t 1 := hω.sirJumpSol_mem_posOrthant3 hp.isNonneg ν hy hbound_y ht 1
    have hlog_y1 : Real.log (y 1) ≤ Real.log δ_I := Real.log_le_log (hy 1) hyI
    have hlog_δI : Real.log δ_I ≤ Real.log I_max - B_stay - 1 := by
      have h1 : Real.log δ_I ≤ Real.log (I_max * Real.exp (-B_stay - 1)) :=
        Real.log_le_log hδI_pos (min_le_right _ _)
      rw [Real.log_mul hImax_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hr_t_nonpos : (r₀ / 4) * t ≤ 0 := by nlinarith
    have hlog_lt : Real.log (X t 1) < Real.log I_max := by linarith
    exact (Real.log_lt_log_iff hXt1_pos hImax_pos).mp hlog_lt
  have hall_lt : ∀ t ≥ (0 : ℝ), X t 1 < I_max := by
    by_contra! hex
    let E : Set ℝ := {t : ℝ | 0 ≤ t ∧ I_max ≤ X t 1}
    have hE_ne : E.Nonempty := hex
    have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1⟩
    let tStar := sInf E
    have htStar_nn : 0 ≤ tStar := le_csInf hE_ne fun _ ht ↦ ht.1
    have hico_lt : ∀ s ∈ Ico 0 tStar, X s 1 < I_max := by
      intro s hs
      by_contra! hge
      exact (csInf_le hE_bdd ⟨hs.1, hge⟩).not_gt hs.2
    have htStar_lt : X tStar 1 < I_max := (hstep_lt tStar htStar_nn hico_lt).2
    have hrc : ContinuousWithinAt (fun r : ℝ ↦ X r 1) (Ici tStar) tStar :=
      (continuous_apply 1).continuousAt.comp_continuousWithinAt
        (hω.continuousWithinAt_sirJumpSol_Ici hp.isNonneg ν hy_nn hbound_y htStar_nn)
    have hev_lt : ∀ᶠ r in 𝓝[≥] tStar, X r 1 < I_max :=
      hrc.eventually (Iio_mem_nhds htStar_lt)
    rw [nhdsWithin, eventually_inf_principal] at hev_lt
    obtain ⟨η_rc, hη_rc_pos, hη_rc⟩ := Metric.eventually_nhds_iff.mp hev_lt
    have htStar_le : tStar + η_rc / 2 ≤ tStar := by
      refine le_csInf hE_ne fun r hr ↦ ?_
      by_contra! hlt_r
      have hr_ge : tStar ≤ r := csInf_le hE_bdd hr
      have hdist : dist r tStar < η_rc := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_ge)]
        linarith
      exact (hη_rc hdist hr_ge).not_ge hr.2
    linarith
  apply hnot_lim
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (Real.log (y 1) + B_stay + (r₀ / 4) * t))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (Real.log (y 1) + B_stay) * Real.exp ((r₀ / 4) * t))
        atTop (𝓝 (Real.exp (Real.log (y 1) + B_stay) * 0)) :=
      tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))
    rw [mul_zero] at h1
    exact h1.congr fun t ↦ (Real.exp_add _ _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hy_nn hbound_y ht).1 1
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      have hpos := hω.sirJumpSol_mem_posOrthant3 hp.isNonneg ν hy hbound_y ht 1
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (hstep_lt t ht fun s hs ↦ hall_lt s hs.1).1

end BasinTrap

end Papers.arxiv_2112_14876
