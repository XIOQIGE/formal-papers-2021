module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hannah Scanlon and John Gemmer, "Epidemic Conditions with Temporary Link Deactivation on a
Network SIR Disease Model", arXiv:2107.10940 (v1, 2021-07-22), https://arxiv.org/abs/2107.10940.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2107_10940.ODEDynamics

/-!
# Epidemic Severity Analysis, Critical Deactivation Rates, and Four-Region Partition

Formalization of the epidemic severity and initial-concavity threshold analysis from Section 1.3
and Section 3.3 of Scanlon and Gemmer (`arXiv:2107.10940v1`, 2021-07-22).

## Main declarations

- **Exact finite-$I_0$ derivatives**: `Papers.arxiv_2107_10940.init_deriv_I_eq`,
  `Papers.arxiv_2107_10940.init_deriv_I_div_eq`,
  `Papers.arxiv_2107_10940.init_deriv_SI_div_eq`,
  `Papers.arxiv_2107_10940.init_secondDeriv_S_eq`,
  `Papers.arxiv_2107_10940.init_secondDeriv_I_eq`.
- **Small-$I_0$ limits and threshold identities**:
  `Papers.arxiv_2107_10940.tendsto_initDerivI_div`,
  `Papers.arxiv_2107_10940.tendsto_initDerivSI_div`,
  `Papers.arxiv_2107_10940.tendsto_initSecondDerivS_div`,
  `Papers.arxiv_2107_10940.tendsto_initSecondDerivI_div`,
  `Papers.arxiv_2107_10940.criticalBeta_tableOneParams`,
  `Papers.arxiv_2107_10940.critDeactRate1_eq_in_terms_of_R0`,
  `Papers.arxiv_2107_10940.critDeactRate2_eq_in_terms_of_R0`,
  `Papers.arxiv_2107_10940.critDeactRate2_lt_critDeactRate1_iff`,
  `Papers.arxiv_2107_10940.critDeactRate2_eq_critDeactRate1_iff`,
  `Papers.arxiv_2107_10940.critDeactRate1_lt_critDeactRate2_iff`.
- **Positivity conditions for $p_1^*$ and $p_2^*$**:
  `Papers.arxiv_2107_10940.critDeactRate1_pos_iff`,
  `Papers.arxiv_2107_10940.two_lt_basicReproNumber_of_critDeactRate1_pos`,
  `Papers.arxiv_2107_10940.one_lt_basicReproNumber_of_critDeactRate1_pos`,
  `Papers.arxiv_2107_10940.critDeactRate2_pos_of_critDeactRate1_pos`,
  `Papers.arxiv_2107_10940.critDeactRate2_pos_iff_of_one_lt_R0`,
  `Papers.arxiv_2107_10940.counterexample_critDeactRate2_pos_with_critDeactRate1_neg`.
- **Four-region partition, small-$I_0$ ODE sign persistence, and Table 1 witnesses**:
  `Papers.arxiv_2107_10940.InRegionI`, `Papers.arxiv_2107_10940.InRegionII`,
  `Papers.arxiv_2107_10940.InRegionIII`, `Papers.arxiv_2107_10940.InRegionIV`,
  `Papers.arxiv_2107_10940.region_partition_of_ne_boundaries`,
  `Papers.arxiv_2107_10940.regionII_small_I0_signs`,
  `Papers.arxiv_2107_10940.regionIII_small_I0_signs`,
  `Papers.arxiv_2107_10940.regionIV_small_I0_signs`,
  `Papers.arxiv_2107_10940.regionI_small_I0_signs_of_gt_p2`,
  `Papers.arxiv_2107_10940.regionI_small_I0_signs_of_lt_p2`,
  `Papers.arxiv_2107_10940.regionI_printed_signs_counterexample`,
  `Papers.arxiv_2107_10940.tableOne_regionI_gt_p2_witness`,
  `Papers.arxiv_2107_10940.tableOne_regionI_lt_p2_witness`,
  `Papers.arxiv_2107_10940.tableOne_regionII_witness`,
  `Papers.arxiv_2107_10940.tableOne_regionIII_witness`,
  `Papers.arxiv_2107_10940.tableOne_regionIV_witness`.

## Source correspondence

- Section 1.3 (Equation (5), line 156) and Section 3.3 (Equations (13), (16), (17), and (19),
  lines 408–463).

## Formalization Notes

- **Section 3.3 (line 457, positivity of $p_2^*$)**: The source states that necessary and
  sufficient conditions for $p_2^* > 0$ are $p_1^* > 0$ (which implies $R_0 > 1$) and
  $\gamma < p_1^* R_0 / (R_0 - 1)$. Sufficiency holds unconditionally
  (`critDeactRate2_pos_of_critDeactRate1_pos`), and necessity holds under $R_0 > 1$
  (`critDeactRate2_pos_iff_of_one_lt_R0`), but when $R_0 < 1$ it is possible to have
  $p_2^* > 0$ with $p_1^* < 0$ (e.g. `tableOneParams (1 / 200) 0` in
  `counterexample_critDeactRate2_pos_with_critDeactRate1_neg`).
- **Section 3.3 (line 462, Region I and Region IV initial derivative signs)**:
  - For Region I ($R_0 < 1$), the text lists $\ddot{S}(0) < 0$ and $\ddot{I}(0) < 0$; however,
    for $0 < \beta, \gamma, \langle k \rangle$ and $p \ge 0$, `critDeactRate1 P < 0` forces
    $\ddot{S}(0) > 0$ for small $I_0$ (`regionI_small_I0_signs_of_gt_p2`,
    `regionI_small_I0_signs_of_lt_p2`), and when $p < p_2^*$ we also have $\ddot{I}(0) > 0$
    (`regionI_printed_signs_counterexample`).
  - For Region IV ($R_0 > 1, p < p_2^*$), the text lists $\dot{I}(0) > 0$, $\ddot{S}(0) > 0$, and
    $\ddot{I}(0) > 0$, whereas $\ddot{S} + \ddot{I} = -\gamma \dot{I}$ forces $\ddot{S}(0) < 0$
    (`regionIV_small_I0_signs`, `not_pos_secondDeriv_S_and_I`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2107_10940

/-! ### 1. Exact Finite-$I_0$ Initial Derivatives Along 14-ODE Solutions -/

section FiniteI0Derivatives

/-- Exact initial velocity of `I` along any solution starting at `initState N P.avgDeg I₀`. -/
theorem init_deriv_I_eq {P : Params} {N I₀ : ℝ} {γ : ℝ → State}
    (hγ0 : γ 0 = initState N P.avgDeg I₀)
    (hγ : HasDerivAt γ (vectorField P (γ 0)) 0) :
    deriv (fun s ↦ γ s .I) 0 = (P.β * P.avgDeg - P.γ) * I₀ := by
  rw [deriv_coord_of_solution hγ .I, hγ0, vectorField_I, initState_SI, initState_I]
  ring

/-- Normalized initial velocity `deriv I 0 / I₀ = β * \langle k \rangle - γ` for `I₀ ≠ 0`. -/
theorem init_deriv_I_div_eq {P : Params} {N I₀ : ℝ} {γ : ℝ → State}
    (hγ0 : γ 0 = initState N P.avgDeg I₀)
    (hγ : HasDerivAt γ (vectorField P (γ 0)) 0) (hI₀ : I₀ ≠ 0) :
    deriv (fun s ↦ γ s .I) 0 / I₀ = P.β * P.avgDeg - P.γ := by
  rw [init_deriv_I_eq hγ0 hγ]
  field_simp

/-- Exact finite-`I₀` normalized initial velocity of `[SI]` along any solution starting at
`initState N P.avgDeg I₀` (`P.avgDeg ≠ 0`, `N - I₀ ≠ 0`, `I₀ ≠ 0`). -/
theorem init_deriv_SI_div_eq {P : Params} (hk : P.avgDeg ≠ 0) {N I₀ : ℝ}
    (hNI : N - I₀ ≠ 0) {γ : ℝ → State}
    (hγ0 : γ 0 = initState N P.avgDeg I₀)
    (hγ : HasDerivAt γ (vectorField P (γ 0)) 0) (hI₀ : I₀ ≠ 0) :
    deriv (fun s ↦ γ s .SI) 0 / I₀ =
      P.β * (((P.avgDeg - 1) / P.avgDeg) *
          ((P.avgDeg ^ 2 * N / 2 - 2 * P.avgDeg ^ 2 * I₀) / (N - I₀)) - P.avgDeg) -
        (P.γ + P.p) * P.avgDeg := by
  rw [deriv_coord_of_solution hγ .SI, hγ0, vectorField_SI_momentClosure_form,
    initState_SS, initState_SI, initState_S]
  field_simp [hk, hNI, hI₀]
  ring

/-- Exact initial acceleration of `S`: `\ddot{S}(0) = -\beta \dot{[SI]}(0)`. -/
theorem init_secondDeriv_S_eq {P : Params} {J : Set ℝ} (hJ : IsOpen J) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t) (h0 : (0 : ℝ) ∈ J) :
    deriv (deriv (fun s ↦ γ s .S)) 0 = -P.β * deriv (fun s ↦ γ s .SI) 0 := by
  rw [deriv_deriv_S_of_solution hJ hγ h0, deriv_coord_of_solution (hγ 0 h0) .SI]

/-- Exact initial acceleration of `I`: `\ddot{I}(0) = \beta \dot{[SI]}(0) - \gamma \dot{I}(0)`. -/
theorem init_secondDeriv_I_eq {P : Params} {J : Set ℝ} (hJ : IsOpen J) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t) (h0 : (0 : ℝ) ∈ J) :
    deriv (deriv (fun s ↦ γ s .I)) 0 =
      P.β * deriv (fun s ↦ γ s .SI) 0 - P.γ * deriv (fun s ↦ γ s .I) 0 := by
  rw [deriv_deriv_I_of_solution hJ hγ h0, deriv_coord_of_solution (hγ 0 h0) .SI,
    deriv_coord_of_solution (hγ 0 h0) .I]

end FiniteI0Derivatives

/-! ### 2. Small-$I_0$ (`I₀ → 0`) Limits and Critical Threshold Identities -/

section SmallI0Limits

/-- Small-`I₀` limit of the normalized initial infected velocity:
`I₀⁻¹ (vectorField P (initState N P.avgDeg I₀) .I) → P.β * P.avgDeg - P.γ` as `I₀ → 0`. -/
theorem tendsto_initDerivI_div (P : Params) (N : ℝ) :
    Tendsto (fun I₀ ↦ vectorField P (initState N P.avgDeg I₀) .I / I₀)
      (𝓝[≠] 0) (𝓝 (P.β * P.avgDeg - P.γ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with I₀ hI₀
  have hne : I₀ ≠ 0 := hI₀
  simp only [vectorField_I, initState_SI, initState_I]
  field_simp

/-- Relation `P.β * P.avgDeg - P.γ = P.γ * (basicReproNumber P - 1)` when `P.γ ≠ 0`. -/
theorem beta_mul_avgDeg_sub_gamma_eq {P : Params} (hγ : P.γ ≠ 0) :
    P.β * P.avgDeg - P.γ = P.γ * (basicReproNumber P - 1) := by
  rw [basicReproNumber_def]
  field_simp

/-- For `P.γ > 0`, `0 < P.β * P.avgDeg - P.γ` iff `1 < basicReproNumber P`. -/
theorem zero_lt_beta_mul_avgDeg_sub_gamma_iff {P : Params} (hγ : 0 < P.γ) :
    0 < P.β * P.avgDeg - P.γ ↔ 1 < basicReproNumber P := by
  rw [beta_mul_avgDeg_sub_gamma_eq hγ.ne', mul_pos_iff_of_pos_left hγ, sub_pos]

/-- For `P.γ > 0`, `P.β * P.avgDeg - P.γ < 0` iff `basicReproNumber P < 1`. -/
theorem beta_mul_avgDeg_sub_gamma_lt_zero_iff {P : Params} (hγ : 0 < P.γ) :
    P.β * P.avgDeg - P.γ < 0 ↔ basicReproNumber P < 1 := by
  rw [beta_mul_avgDeg_sub_gamma_eq hγ.ne']
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hγ (sub_neg.mpr h)⟩

/-- For `P.γ > 0`, `P.β * P.avgDeg - P.γ = 0` iff `basicReproNumber P = 1`. -/
theorem beta_mul_avgDeg_sub_gamma_eq_zero_iff {P : Params} (hγ : 0 < P.γ) :
    P.β * P.avgDeg - P.γ = 0 ↔ basicReproNumber P = 1 := by
  rw [beta_mul_avgDeg_sub_gamma_eq hγ.ne', mul_eq_zero, sub_eq_zero,
    or_iff_right hγ.ne']

/-- For `P.γ > 0` and `P.avgDeg > 0`, `basicReproNumber P = 1` iff `P.β = criticalBeta P`. -/
theorem basicReproNumber_eq_one_iff {P : Params} (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) :
    basicReproNumber P = 1 ↔ P.β = criticalBeta P := by
  rw [basicReproNumber_def, criticalBeta_def, div_eq_one_iff_eq hγ.ne',
    eq_div_iff hk.ne']

/-- For `P.γ > 0` and `P.avgDeg > 0`, `1 < basicReproNumber P` iff `criticalBeta P < P.β`. -/
theorem one_lt_basicReproNumber_iff {P : Params} (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) :
    1 < basicReproNumber P ↔ criticalBeta P < P.β := by
  rw [basicReproNumber_def, criticalBeta_def, one_lt_div hγ, div_lt_iff₀ hk]

/-- For `P.γ > 0` and `P.avgDeg > 0`, `basicReproNumber P < 1` iff `P.β < criticalBeta P`. -/
theorem basicReproNumber_lt_one_iff {P : Params} (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) :
    basicReproNumber P < 1 ↔ P.β < criticalBeta P := by
  rw [basicReproNumber_def, criticalBeta_def, div_lt_one hγ, lt_div_iff₀ hk]

/-- Benchmark critical infection rate: `criticalBeta (tableOneParams β p) = 1 / 60`. -/
@[simp]
theorem criticalBeta_tableOneParams (β p : ℝ) :
    criticalBeta (tableOneParams β p) = 1 / 60 := by
  rw [criticalBeta_def, tableOneParams_γ, tableOneParams_avgDeg]
  norm_num

/-- Algebraic rewrite of the `[SI]` limit in terms of `critDeactRate1 P`. -/
theorem si_limit_eq_avgDeg_mul {P : Params} :
    P.β * (P.avgDeg ^ 2 / 2 - 3 / 2 * P.avgDeg) - (P.γ + P.p) * P.avgDeg =
      P.avgDeg * (critDeactRate1 P - P.p) := by
  rw [critDeactRate1_def]
  ring

/-- Small-`I₀` limit of the normalized initial `[SI]` velocity for `N ≠ 0` and `P.avgDeg ≠ 0`. -/
theorem tendsto_initDerivSI_div {P : Params} {N : ℝ} (hN : N ≠ 0) (hk : P.avgDeg ≠ 0) :
    Tendsto (fun I₀ ↦ vectorField P (initState N P.avgDeg I₀) .SI / I₀)
      (𝓝[≠] 0) (𝓝 (P.β * (P.avgDeg ^ 2 / 2 - 3 / 2 * P.avgDeg) - (P.γ + P.p) * P.avgDeg)) := by
  let g : ℝ → ℝ := fun I₀ ↦
    P.β * (((P.avgDeg - 1) / P.avgDeg) *
        ((P.avgDeg ^ 2 * N / 2 - 2 * P.avgDeg ^ 2 * I₀) / (N - I₀)) - P.avgDeg) -
      (P.γ + P.p) * P.avgDeg
  have hcont : ContinuousAt g 0 := by
    dsimp only [g]
    refine ContinuousAt.sub ?_ continuousAt_const
    refine continuousAt_const.mul (ContinuousAt.sub ?_ continuousAt_const)
    refine continuousAt_const.mul (ContinuousAt.div ?_ ?_ (by simpa using hN))
    · fun_prop
    · fun_prop
  have hg0 : g 0 = P.β * (P.avgDeg ^ 2 / 2 - 3 / 2 * P.avgDeg) - (P.γ + P.p) * P.avgDeg := by
    dsimp only [g]
    field_simp
    ring
  have htend : Tendsto g (𝓝[≠] 0)
      (𝓝 (P.β * (P.avgDeg ^ 2 / 2 - 3 / 2 * P.avgDeg) - (P.γ + P.p) * P.avgDeg)) := by
    rw [← hg0]
    exact tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ)) hcont.tendsto
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with I₀ hI₀
  have hne : I₀ ≠ 0 := hI₀
  rw [vectorField_SI_momentClosure_form, initState_SS, initState_SI, initState_S]
  dsimp only [g]
  by_cases hNI : N - I₀ = 0
  · simp only [hNI, div_zero, mul_zero, zero_sub]
    field_simp
  · field_simp
    ring

/-- The normalized initial `[SI]` limit vanishes iff `P.p = critDeactRate1 P`
(for `P.avgDeg ≠ 0`). -/
theorem si_limit_eq_zero_iff {P : Params} (hk : P.avgDeg ≠ 0) :
    P.β * (P.avgDeg ^ 2 / 2 - 3 / 2 * P.avgDeg) - (P.γ + P.p) * P.avgDeg = 0 ↔
      P.p = critDeactRate1 P := by
  rw [si_limit_eq_avgDeg_mul, mul_eq_zero, or_iff_right hk, sub_eq_zero, eq_comm]

/-- Expression of `critDeactRate1 P` in terms of `basicReproNumber P`. -/
theorem critDeactRate1_eq_in_terms_of_R0 {P : Params} (hγ : P.γ ≠ 0) (hk : P.avgDeg ≠ 0) :
    critDeactRate1 P =
      (P.γ / (2 * P.avgDeg)) * (basicReproNumber P * (P.avgDeg - 3) - 2 * P.avgDeg) := by
  rw [critDeactRate1_def, basicReproNumber_def]
  field_simp

/-- Small-`I₀` limit of the normalized initial `S` acceleration `I₀⁻¹ \ddot{S}(0)` for `N ≠ 0`
and `P.avgDeg ≠ 0`. -/
theorem tendsto_initSecondDerivS_div {P : Params} {N : ℝ} (hN : N ≠ 0) (hk : P.avgDeg ≠ 0) :
    Tendsto (fun I₀ ↦ (-P.β * vectorField P (initState N P.avgDeg I₀) .SI) / I₀)
      (𝓝[≠] 0) (𝓝 (P.β * P.avgDeg * (P.p - critDeactRate1 P))) := by
  have hlim := (tendsto_initDerivSI_div (P := P) hN hk).const_mul (-P.β)
  have heq : -P.β * (P.β * (P.avgDeg ^ 2 / 2 - 3 / 2 * P.avgDeg) - (P.γ + P.p) * P.avgDeg) =
      P.β * P.avgDeg * (P.p - critDeactRate1 P) := by
    rw [si_limit_eq_avgDeg_mul]
    ring
  rw [heq] at hlim
  refine hlim.congr ?_
  intro I₀
  ring

/-- For `0 < P.β` and `0 < P.avgDeg`, the normalized `S`-acceleration limit is positive iff
`critDeactRate1 P < P.p`. -/
theorem zero_lt_secondDerivS_limit_iff {P : Params} (hβ : 0 < P.β) (hk : 0 < P.avgDeg) :
    0 < P.β * P.avgDeg * (P.p - critDeactRate1 P) ↔ critDeactRate1 P < P.p := by
  rw [mul_pos_iff_of_pos_left (mul_pos hβ hk), sub_pos]

/-- Small-`I₀` limit of the normalized initial `I` acceleration `I₀⁻¹ \ddot{I}(0)` for `N ≠ 0`,
`P.β ≠ 0`, and `P.avgDeg ≠ 0`. -/
theorem tendsto_initSecondDerivI_div {P : Params} {N : ℝ}
    (hN : N ≠ 0) (hβ : P.β ≠ 0) (hk : P.avgDeg ≠ 0) :
    Tendsto
      (fun I₀ ↦ (P.β * vectorField P (initState N P.avgDeg I₀) .SI -
        P.γ * vectorField P (initState N P.avgDeg I₀) .I) / I₀)
      (𝓝[≠] 0) (𝓝 (P.β * P.avgDeg * (critDeactRate2 P - P.p))) := by
  have h1 := (tendsto_initDerivSI_div (P := P) hN hk).const_mul P.β
  have h2 := (tendsto_initDerivI_div P N).const_mul P.γ
  have hlim := h1.sub h2
  have heq :
      P.β * (P.β * (P.avgDeg ^ 2 / 2 - 3 / 2 * P.avgDeg) - (P.γ + P.p) * P.avgDeg) -
        P.γ * (P.β * P.avgDeg - P.γ) =
      P.β * P.avgDeg * (critDeactRate2 P - P.p) := by
    rw [si_limit_eq_avgDeg_mul, critDeactRate2_def]
    field_simp
    ring
  rw [heq] at hlim
  refine hlim.congr ?_
  intro I₀
  ring

/-- For `0 < P.β` and `0 < P.avgDeg`, the normalized `I`-acceleration limit is negative iff
`critDeactRate2 P < P.p`. -/
theorem secondDerivI_limit_lt_zero_iff {P : Params} (hβ : 0 < P.β) (hk : 0 < P.avgDeg) :
    P.β * P.avgDeg * (critDeactRate2 P - P.p) < 0 ↔ critDeactRate2 P < P.p := by
  have hbk : 0 < P.β * P.avgDeg := mul_pos hβ hk
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hbk (sub_neg.mpr h)⟩

/-- Expression of `critDeactRate2 P` in terms of `basicReproNumber P`. -/
theorem critDeactRate2_eq_in_terms_of_R0 {P : Params} (hβ : P.β ≠ 0) (hk : P.avgDeg ≠ 0) :
    critDeactRate2 P = critDeactRate1 P - P.γ * (1 - 1 / basicReproNumber P) := by
  rw [critDeactRate2_def, basicReproNumber_def]
  field_simp
  ring

private lemma critDeactRate2_sub_critDeactRate1 {P : Params} (hβ : P.β ≠ 0) (hk : P.avgDeg ≠ 0) :
    critDeactRate2 P - critDeactRate1 P = P.γ * (1 / basicReproNumber P - 1) := by
  rw [critDeactRate2_eq_in_terms_of_R0 hβ hk]
  ring

/-- For `0 < P.β`, `0 < P.γ`, `0 < P.avgDeg`, `critDeactRate2 P < critDeactRate1 P` iff
`1 < basicReproNumber P`. -/
theorem critDeactRate2_lt_critDeactRate1_iff {P : Params}
    (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) :
    critDeactRate2 P < critDeactRate1 P ↔ 1 < basicReproNumber P := by
  have hR0 : 0 < basicReproNumber P := by
    rw [basicReproNumber_def]
    positivity
  rw [← sub_neg, critDeactRate2_sub_critDeactRate1 hβ.ne' hk.ne']
  constructor
  · intro h
    have hlt : 1 / basicReproNumber P - 1 < 0 := by nlinarith
    exact (div_lt_one hR0).mp (sub_neg.mp hlt)
  · intro h
    exact mul_neg_of_pos_of_neg hγ (sub_neg.mpr ((div_lt_one hR0).mpr h))

/-- For `0 < P.β`, `0 < P.γ`, `0 < P.avgDeg`, `critDeactRate2 P = critDeactRate1 P` iff
`basicReproNumber P = 1`. -/
theorem critDeactRate2_eq_critDeactRate1_iff {P : Params}
    (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) :
    critDeactRate2 P = critDeactRate1 P ↔ basicReproNumber P = 1 := by
  rw [← sub_eq_zero, critDeactRate2_sub_critDeactRate1 hβ.ne' hk.ne',
    mul_eq_zero, or_iff_right hγ.ne', sub_eq_zero, one_div, inv_eq_one]

/-- For `0 < P.β`, `0 < P.γ`, `0 < P.avgDeg`, `critDeactRate1 P < critDeactRate2 P` iff
`basicReproNumber P < 1`. -/
theorem critDeactRate1_lt_critDeactRate2_iff {P : Params}
    (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) :
    critDeactRate1 P < critDeactRate2 P ↔ basicReproNumber P < 1 := by
  have hR0 : 0 < basicReproNumber P := by
    rw [basicReproNumber_def]
    positivity
  rw [← sub_pos, critDeactRate2_sub_critDeactRate1 hβ.ne' hk.ne',
    mul_pos_iff_of_pos_left hγ, sub_pos, lt_div_iff₀ hR0, one_mul]

end SmallI0Limits

/-! ### 3. Positivity Conditions for $p_1^*$ and $p_2^*$ and Erratum 1 Counterexample -/

section PositivityConditions

/-- Necessary and sufficient condition for `0 < critDeactRate1 P` when `0 < P.β, P.γ, P.avgDeg`:
`\langle k \rangle > 3` and `R₀ > 2 \langle k \rangle / (\langle k \rangle - 3)`. -/
theorem critDeactRate1_pos_iff {P : Params}
    (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) :
    0 < critDeactRate1 P ↔
      3 < P.avgDeg ∧ 2 * P.avgDeg / (P.avgDeg - 3) < basicReproNumber P := by
  constructor
  · intro hpos
    rw [critDeactRate1_def, sub_pos] at hpos
    have hk3 : 3 < P.avgDeg := by
      have hmul : 0 < P.β * (P.avgDeg / 2 - 3 / 2) := lt_trans hγ hpos
      have hsub : 0 < P.avgDeg / 2 - 3 / 2 := (mul_pos_iff_of_pos_left hβ).mp hmul
      linarith
    refine ⟨hk3, ?_⟩
    rw [div_lt_iff₀ (sub_pos.mpr hk3), basicReproNumber_def, div_mul_eq_mul_div, lt_div_iff₀ hγ]
    nlinarith
  · rintro ⟨hk3, hR0⟩
    rw [div_lt_iff₀ (sub_pos.mpr hk3), basicReproNumber_def, div_mul_eq_mul_div,
      lt_div_iff₀ hγ] at hR0
    rw [critDeactRate1_def, sub_pos]
    have hmul : 2 * P.γ * P.avgDeg < P.β * P.avgDeg * (P.avgDeg - 3) := by linarith
    have hdiv : 2 * P.γ < P.β * (P.avgDeg - 3) := by nlinarith
    linarith

/-- Whenever `0 < critDeactRate1 P` (with `0 < P.β, P.γ, P.avgDeg`), `2 < basicReproNumber P`. -/
theorem two_lt_basicReproNumber_of_critDeactRate1_pos {P : Params}
    (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) (hp1 : 0 < critDeactRate1 P) :
    2 < basicReproNumber P := by
  obtain ⟨hk3, hR0⟩ := (critDeactRate1_pos_iff hβ hγ hk).mp hp1
  have h2 : 2 < 2 * P.avgDeg / (P.avgDeg - 3) := by
    rw [lt_div_iff₀ (sub_pos.mpr hk3)]
    linarith
  exact lt_trans h2 hR0

/-- Whenever `0 < critDeactRate1 P` (with `0 < P.β, P.γ, P.avgDeg`), `1 < basicReproNumber P`. -/
theorem one_lt_basicReproNumber_of_critDeactRate1_pos {P : Params}
    (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) (hp1 : 0 < critDeactRate1 P) :
    1 < basicReproNumber P :=
  lt_trans one_lt_two (two_lt_basicReproNumber_of_critDeactRate1_pos hβ hγ hk hp1)

/-- Unconditional sufficiency for `0 < critDeactRate2 P`: if `0 < critDeactRate1 P` and
`P.γ < critDeactRate1 P * basicReproNumber P / (basicReproNumber P - 1)`, then
`0 < critDeactRate2 P`. -/
theorem critDeactRate2_pos_of_critDeactRate1_pos {P : Params}
    (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) (hp1 : 0 < critDeactRate1 P)
    (hgam : P.γ < critDeactRate1 P * basicReproNumber P / (basicReproNumber P - 1)) :
    0 < critDeactRate2 P := by
  have hR0 : 1 < basicReproNumber P := one_lt_basicReproNumber_of_critDeactRate1_pos hβ hγ hk hp1
  have hR0_pos : 0 < basicReproNumber P := lt_trans zero_lt_one hR0
  rw [lt_div_iff₀ (sub_pos.mpr hR0)] at hgam
  rw [critDeactRate2_eq_in_terms_of_R0 hβ.ne' hk.ne', sub_pos]
  rw [← mul_lt_mul_iff_left₀ hR0_pos]
  calc P.γ * (1 - 1 / basicReproNumber P) * basicReproNumber P
      = P.γ * (basicReproNumber P - 1) := by field_simp
    _ < critDeactRate1 P * basicReproNumber P := hgam

/-- Repaired sharp equivalence for `0 < critDeactRate2 P` under the epidemic hypothesis
`1 < basicReproNumber P`. -/
theorem critDeactRate2_pos_iff_of_one_lt_R0 {P : Params}
    (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) (hR0 : 1 < basicReproNumber P) :
    0 < critDeactRate2 P ↔
      0 < critDeactRate1 P ∧
        P.γ < critDeactRate1 P * basicReproNumber P / (basicReproNumber P - 1) := by
  constructor
  · intro hp2
    have hp1 : 0 < critDeactRate1 P :=
      lt_trans hp2 ((critDeactRate2_lt_critDeactRate1_iff hβ hγ hk).mpr hR0)
    have hR0_pos : 0 < basicReproNumber P := lt_trans zero_lt_one hR0
    rw [critDeactRate2_eq_in_terms_of_R0 hβ.ne' hk.ne', sub_pos] at hp2
    refine ⟨hp1, ?_⟩
    rw [lt_div_iff₀ (sub_pos.mpr hR0)]
    have hmul : P.γ * (1 - 1 / basicReproNumber P) * basicReproNumber P <
        critDeactRate1 P * basicReproNumber P :=
      (mul_lt_mul_iff_left₀ hR0_pos).mpr hp2
    have heq : P.γ * (1 - 1 / basicReproNumber P) * basicReproNumber P =
        P.γ * (basicReproNumber P - 1) := by
      field_simp
    linarith
  · rintro ⟨hp1, hgam⟩
    exact critDeactRate2_pos_of_critDeactRate1_pos hβ hγ hk hp1 hgam

/-- Counterexample on `tableOneParams (1 / 200) 0`: here
`0 < P.β, P.γ`, `3 < P.avgDeg`, `basicReproNumber P = 3 / 10 < 1`, and `critDeactRate1 P < 0`,
yet `critDeactRate2 P = 347 / 1200 > 0`. -/
theorem counterexample_critDeactRate2_pos_with_critDeactRate1_neg :
    let P := tableOneParams (1 / 200) 0
    0 < P.β ∧ 0 < P.γ ∧ 3 < P.avgDeg ∧
      basicReproNumber P = 3 / 10 ∧ critDeactRate1 P = -71 / 400 ∧
      critDeactRate2 P = 347 / 1200 ∧
      critDeactRate1 P < 0 ∧ 0 < critDeactRate2 P := by
  intro P
  have hR0 : basicReproNumber P = 3 / 10 := by
    rw [basicReproNumber_def]
    simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_avgDeg]
    norm_num
  have hp1 : critDeactRate1 P = -71 / 400 := by
    rw [critDeactRate1_def]
    simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_avgDeg]
    norm_num
  have hp2 : critDeactRate2 P = 347 / 1200 := by
    rw [critDeactRate2_def, hp1]
    simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_avgDeg]
    norm_num
  refine ⟨by simp only [P, tableOneParams_β]; norm_num,
    by simp only [P, tableOneParams_γ]; norm_num,
    by simp only [P, tableOneParams_avgDeg]; norm_num,
    hR0, hp1, hp2, ?_, ?_⟩ <;> linarith

end PositivityConditions

/-! ### 4. Four-Region Partition, Small-$I_0$ Sign Persistence, Erratum 2, and Witnesses -/

section FourRegions

/-- Region I of the `(β, p)` parameter plane: `R₀ < 1`. -/
def InRegionI (P : Params) : Prop :=
  basicReproNumber P < 1

theorem inRegionI_def (P : Params) : InRegionI P = (basicReproNumber P < 1) := rfl

/-- Region II of the `(β, p)` parameter plane: `R₀ > 1` and `p > p₁*`. -/
def InRegionII (P : Params) : Prop :=
  1 < basicReproNumber P ∧ critDeactRate1 P < P.p

theorem inRegionII_def (P : Params) :
    InRegionII P = (1 < basicReproNumber P ∧ critDeactRate1 P < P.p) :=
  rfl

/-- Region III of the `(β, p)` parameter plane: `R₀ > 1` and `p₂* < p < p₁*`. -/
def InRegionIII (P : Params) : Prop :=
  1 < basicReproNumber P ∧ critDeactRate2 P < P.p ∧ P.p < critDeactRate1 P

theorem inRegionIII_def (P : Params) :
    InRegionIII P = (1 < basicReproNumber P ∧ critDeactRate2 P < P.p ∧ P.p < critDeactRate1 P) :=
  rfl

/-- Region IV of the `(β, p)` parameter plane: `R₀ > 1` and `p < p₂*`. -/
def InRegionIV (P : Params) : Prop :=
  1 < basicReproNumber P ∧ P.p < critDeactRate2 P

theorem inRegionIV_def (P : Params) :
    InRegionIV P = (1 < basicReproNumber P ∧ P.p < critDeactRate2 P) :=
  rfl

/-- Regions I and II are disjoint. -/
theorem not_inRegionI_and_inRegionII (P : Params) : ¬ (InRegionI P ∧ InRegionII P) := by
  rw [inRegionI_def, inRegionII_def]; rintro ⟨h1, h2, -⟩; linarith

/-- Regions I and III are disjoint. -/
theorem not_inRegionI_and_inRegionIII (P : Params) : ¬ (InRegionI P ∧ InRegionIII P) := by
  rw [inRegionI_def, inRegionIII_def]; rintro ⟨h1, h2, -⟩; linarith

/-- Regions I and IV are disjoint. -/
theorem not_inRegionI_and_inRegionIV (P : Params) : ¬ (InRegionI P ∧ InRegionIV P) := by
  rw [inRegionI_def, inRegionIV_def]; rintro ⟨h1, h2, -⟩; linarith

/-- Regions II and III are disjoint. -/
theorem not_inRegionII_and_inRegionIII (P : Params) : ¬ (InRegionII P ∧ InRegionIII P) := by
  rw [inRegionII_def, inRegionIII_def]; rintro ⟨⟨-, hp1⟩, ⟨-, -, hp2⟩⟩; linarith

/-- Regions III and IV are disjoint. -/
theorem not_inRegionIII_and_inRegionIV (P : Params) : ¬ (InRegionIII P ∧ InRegionIV P) := by
  rw [inRegionIII_def, inRegionIV_def]; rintro ⟨⟨-, hp1, -⟩, ⟨-, hp2⟩⟩; linarith

/-- Regions II and IV are disjoint when `0 < P.β`, `0 < P.γ`, and `0 < P.avgDeg`. -/
theorem not_inRegionII_and_inRegionIV {P : Params}
    (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg) :
    ¬ (InRegionII P ∧ InRegionIV P) := by
  rw [inRegionII_def, inRegionIV_def]
  rintro ⟨⟨hR0, hp1⟩, ⟨-, hp2⟩⟩
  have hord := (critDeactRate2_lt_critDeactRate1_iff hβ hγ hk).mpr hR0
  linarith

/-- Away from the critical boundaries `R₀ = 1`, `p = p₁*`, and `p = p₂*`, every parameter
configuration belongs to one of the four regions. -/
theorem region_partition_of_ne_boundaries {P : Params}
    (hR0 : basicReproNumber P ≠ 1) (hp1 : P.p ≠ critDeactRate1 P)
    (hp2 : P.p ≠ critDeactRate2 P) :
    InRegionI P ∨ InRegionII P ∨ InRegionIII P ∨ InRegionIV P := by
  rcases lt_or_gt_of_ne hR0 with hlt | hgt
  · exact Or.inl ((inRegionI_def P).mpr hlt)
  · rcases lt_or_gt_of_ne hp1 with hlt1 | hgt1
    · rcases lt_or_gt_of_ne hp2 with hlt2 | hgt2
      · exact Or.inr (Or.inr (Or.inr ((inRegionIV_def P).mpr ⟨hgt, hlt2⟩)))
      · exact Or.inr (Or.inr (Or.inl ((inRegionIII_def P).mpr ⟨hgt, hgt2, hlt1⟩)))
    · exact Or.inr (Or.inl ((inRegionII_def P).mpr ⟨hgt, hgt1⟩))

private lemma eventually_pos_of_tendsto_div {f : ℝ → ℝ} {L : ℝ}
    (htend : Tendsto (fun I₀ ↦ f I₀ / I₀) (𝓝[≠] 0) (𝓝 L)) (hL : 0 < L) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, 0 < f I₀ := by
  have hev : ∀ᶠ I₀ in 𝓝[≠] 0, 0 < f I₀ / I₀ := htend.eventually (Ioi_mem_nhds hL)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun I₀ hI₀ ↦ ?_⟩
  have hdiv : 0 < f I₀ / I₀ :=
    hball (by simpa [Real.dist_eq, abs_of_pos hI₀.1] using hI₀.2) hI₀.1.ne'
  have hmul := mul_pos hI₀.1 hdiv
  rwa [mul_div_cancel₀ _ hI₀.1.ne'] at hmul

private lemma eventually_neg_of_tendsto_div {f : ℝ → ℝ} {L : ℝ}
    (htend : Tendsto (fun I₀ ↦ f I₀ / I₀) (𝓝[≠] 0) (𝓝 L)) (hL : L < 0) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, f I₀ < 0 := by
  have hneg : Tendsto (fun I₀ ↦ (-f I₀) / I₀) (𝓝[≠] 0) (𝓝 (-L)) := by
    simpa [neg_div] using htend.neg
  obtain ⟨δ, hδ, hpos⟩ := eventually_pos_of_tendsto_div hneg (neg_pos.mpr hL)
  exact ⟨δ, hδ, fun I₀ hI₀ ↦ neg_pos.mp (hpos I₀ hI₀)⟩

private lemma region_small_I0_signs_template {P : Params} {N : ℝ} (hN : 0 < N)
    (sI sSI sSS sII : Bool)
    (h1 : ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ,
      if sI then 0 < vectorField P (initState N P.avgDeg I₀) .I
      else vectorField P (initState N P.avgDeg I₀) .I < 0)
    (h2 : ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ,
      if sSI then 0 < vectorField P (initState N P.avgDeg I₀) .SI
      else vectorField P (initState N P.avgDeg I₀) .SI < 0)
    (h3 : ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ,
      if sSS then 0 < -P.β * vectorField P (initState N P.avgDeg I₀) .SI
      else -P.β * vectorField P (initState N P.avgDeg I₀) .SI < 0)
    (h4 : ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ,
      if sII then 0 < P.β * vectorField P (initState N P.avgDeg I₀) .SI -
        P.γ * vectorField P (initState N P.avgDeg I₀) .I
      else P.β * vectorField P (initState N P.avgDeg I₀) .SI -
        P.γ * vectorField P (initState N P.avgDeg I₀) .I < 0) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, I₀ < N ∧
      ∀ (J : Set ℝ) (γ : ℝ → State), IsOpen J → (0 : ℝ) ∈ J →
        γ 0 = initState N P.avgDeg I₀ → (∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t) →
        (if sI then 0 < deriv (fun s ↦ γ s .I) 0 else deriv (fun s ↦ γ s .I) 0 < 0) ∧
        (if sSI then 0 < deriv (fun s ↦ γ s .SI) 0 else deriv (fun s ↦ γ s .SI) 0 < 0) ∧
        (if sSS then 0 < deriv (deriv (fun s ↦ γ s .S)) 0
          else deriv (deriv (fun s ↦ γ s .S)) 0 < 0) ∧
        (if sII then 0 < deriv (deriv (fun s ↦ γ s .I)) 0
          else deriv (deriv (fun s ↦ γ s .I)) 0 < 0) := by
  obtain ⟨δ₁, hδ₁, hs1⟩ := h1
  obtain ⟨δ₂, hδ₂, hs2⟩ := h2
  obtain ⟨δ₃, hδ₃, hs3⟩ := h3
  obtain ⟨δ₄, hδ₄, hs4⟩ := h4
  refine ⟨min N (min δ₁ (min δ₂ (min δ₃ δ₄))), lt_min hN (lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄))),
    fun I₀ hI₀ ↦ ?_⟩
  rcases lt_min_iff.mp hI₀.2 with ⟨hI₀N, h1234⟩
  rcases lt_min_iff.mp h1234 with ⟨h1_lt, h234⟩
  rcases lt_min_iff.mp h234 with ⟨h2_lt, h34⟩
  rcases lt_min_iff.mp h34 with ⟨h3_lt, h4_lt⟩
  refine ⟨hI₀N, fun J γ hJ h0 hγ0 hγ ↦ ?_⟩
  have hdI : deriv (fun s ↦ γ s .I) 0 = vectorField P (initState N P.avgDeg I₀) .I := by
    rw [deriv_coord_of_solution (hγ 0 h0) .I, hγ0]
  have hdSI : deriv (fun s ↦ γ s .SI) 0 = vectorField P (initState N P.avgDeg I₀) .SI := by
    rw [deriv_coord_of_solution (hγ 0 h0) .SI, hγ0]
  have hddS : deriv (deriv (fun s ↦ γ s .S)) 0 =
      -P.β * vectorField P (initState N P.avgDeg I₀) .SI := by
    rw [init_secondDeriv_S_eq hJ hγ h0, hdSI]
  have hddI : deriv (deriv (fun s ↦ γ s .I)) 0 =
      P.β * vectorField P (initState N P.avgDeg I₀) .SI -
        P.γ * vectorField P (initState N P.avgDeg I₀) .I := by
    rw [init_secondDeriv_I_eq hJ hγ h0, hdSI, hdI]
  rw [hdI, hdSI, hddS, hddI]
  exact ⟨hs1 I₀ ⟨hI₀.1, h1_lt⟩, hs2 I₀ ⟨hI₀.1, h2_lt⟩,
    hs3 I₀ ⟨hI₀.1, h3_lt⟩, hs4 I₀ ⟨hI₀.1, h4_lt⟩⟩

private lemma small_I0_I_pos {P : Params} {N : ℝ} (hγ : 0 < P.γ) (hR0 : 1 < basicReproNumber P) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, 0 < vectorField P (initState N P.avgDeg I₀) .I :=
  eventually_pos_of_tendsto_div (tendsto_initDerivI_div P N)
    ((zero_lt_beta_mul_avgDeg_sub_gamma_iff hγ).mpr hR0)

private lemma small_I0_I_neg {P : Params} {N : ℝ} (hγ : 0 < P.γ) (hR0 : basicReproNumber P < 1) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, vectorField P (initState N P.avgDeg I₀) .I < 0 :=
  eventually_neg_of_tendsto_div (tendsto_initDerivI_div P N)
    ((beta_mul_avgDeg_sub_gamma_lt_zero_iff hγ).mpr hR0)

private lemma small_I0_SI_pos {P : Params} {N : ℝ}
    (hN : 0 < N) (hk : 0 < P.avgDeg) (hp1 : P.p < critDeactRate1 P) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, 0 < vectorField P (initState N P.avgDeg I₀) .SI :=
  eventually_pos_of_tendsto_div (tendsto_initDerivSI_div hN.ne' hk.ne') (by
    rw [si_limit_eq_avgDeg_mul]
    exact mul_pos hk (sub_pos.mpr hp1))

private lemma small_I0_SI_neg {P : Params} {N : ℝ}
    (hN : 0 < N) (hk : 0 < P.avgDeg) (hp1 : critDeactRate1 P < P.p) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, vectorField P (initState N P.avgDeg I₀) .SI < 0 :=
  eventually_neg_of_tendsto_div (tendsto_initDerivSI_div hN.ne' hk.ne') (by
    rw [si_limit_eq_avgDeg_mul]
    exact mul_neg_of_pos_of_neg hk (sub_neg.mpr hp1))

private lemma small_I0_SS_pos {P : Params} {N : ℝ}
    (hN : 0 < N) (hβ : 0 < P.β) (hk : 0 < P.avgDeg) (hp1 : critDeactRate1 P < P.p) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, 0 < -P.β * vectorField P (initState N P.avgDeg I₀) .SI :=
  eventually_pos_of_tendsto_div (tendsto_initSecondDerivS_div hN.ne' hk.ne')
    ((zero_lt_secondDerivS_limit_iff hβ hk).mpr hp1)

private lemma small_I0_SS_neg {P : Params} {N : ℝ}
    (hN : 0 < N) (hβ : 0 < P.β) (hk : 0 < P.avgDeg) (hp1 : P.p < critDeactRate1 P) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, -P.β * vectorField P (initState N P.avgDeg I₀) .SI < 0 :=
  eventually_neg_of_tendsto_div (tendsto_initSecondDerivS_div hN.ne' hk.ne')
    (mul_neg_of_pos_of_neg (mul_pos hβ hk) (sub_neg.mpr hp1))

private lemma small_I0_II_pos {P : Params} {N : ℝ}
    (hN : 0 < N) (hβ : 0 < P.β) (hk : 0 < P.avgDeg) (hp2 : P.p < critDeactRate2 P) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ,
      0 < P.β * vectorField P (initState N P.avgDeg I₀) .SI -
        P.γ * vectorField P (initState N P.avgDeg I₀) .I :=
  eventually_pos_of_tendsto_div (tendsto_initSecondDerivI_div hN.ne' hβ.ne' hk.ne')
    (mul_pos (mul_pos hβ hk) (sub_pos.mpr hp2))

private lemma small_I0_II_neg {P : Params} {N : ℝ}
    (hN : 0 < N) (hβ : 0 < P.β) (hk : 0 < P.avgDeg) (hp2 : critDeactRate2 P < P.p) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ,
      P.β * vectorField P (initState N P.avgDeg I₀) .SI -
        P.γ * vectorField P (initState N P.avgDeg I₀) .I < 0 :=
  eventually_neg_of_tendsto_div (tendsto_initSecondDerivI_div hN.ne' hβ.ne' hk.ne')
    ((secondDerivI_limit_lt_zero_iff hβ hk).mpr hp2)

/-- Small-`I₀` initial derivative sign persistence in Region II:
`\dot{I}(0) > 0`, `\dot{[SI]}(0) < 0`, `\ddot{S}(0) > 0`, and `\ddot{I}(0) < 0`. -/
theorem regionII_small_I0_signs {P : Params} {N : ℝ}
    (hN : 0 < N) (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg)
    (hreg : InRegionII P) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, I₀ < N ∧
      ∀ (J : Set ℝ) (γ : ℝ → State), IsOpen J → (0 : ℝ) ∈ J →
        γ 0 = initState N P.avgDeg I₀ → (∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t) →
        0 < deriv (fun s ↦ γ s .I) 0 ∧ deriv (fun s ↦ γ s .SI) 0 < 0 ∧
        0 < deriv (deriv (fun s ↦ γ s .S)) 0 ∧ deriv (deriv (fun s ↦ γ s .I)) 0 < 0 := by
  rcases (inRegionII_def P).mp hreg with ⟨hR0, hp1⟩
  have hp2 := lt_trans ((critDeactRate2_lt_critDeactRate1_iff hβ hγ hk).mpr hR0) hp1
  simpa using region_small_I0_signs_template hN true false true false
    (by simpa using small_I0_I_pos (N := N) hγ hR0) (by simpa using small_I0_SI_neg hN hk hp1)
    (by simpa using small_I0_SS_pos hN hβ hk hp1) (by simpa using small_I0_II_neg hN hβ hk hp2)

/-- Small-`I₀` initial derivative sign persistence in Region III:
`\dot{I}(0) > 0`, `\dot{[SI]}(0) > 0`, `\ddot{S}(0) < 0`, and `\ddot{I}(0) < 0`. -/
theorem regionIII_small_I0_signs {P : Params} {N : ℝ}
    (hN : 0 < N) (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg)
    (hreg : InRegionIII P) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, I₀ < N ∧
      ∀ (J : Set ℝ) (γ : ℝ → State), IsOpen J → (0 : ℝ) ∈ J →
        γ 0 = initState N P.avgDeg I₀ → (∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t) →
        0 < deriv (fun s ↦ γ s .I) 0 ∧ 0 < deriv (fun s ↦ γ s .SI) 0 ∧
        deriv (deriv (fun s ↦ γ s .S)) 0 < 0 ∧ deriv (deriv (fun s ↦ γ s .I)) 0 < 0 := by
  rcases (inRegionIII_def P).mp hreg with ⟨hR0, hp2, hp1⟩
  simpa using region_small_I0_signs_template hN true true false false
    (by simpa using small_I0_I_pos (N := N) hγ hR0) (by simpa using small_I0_SI_pos hN hk hp1)
    (by simpa using small_I0_SS_neg hN hβ hk hp1) (by simpa using small_I0_II_neg hN hβ hk hp2)

/-- Small-`I₀` initial derivative sign persistence in Region IV:
`\dot{I}(0) > 0`, `\dot{[SI]}(0) > 0`, `\ddot{S}(0) < 0`, and `\ddot{I}(0) > 0`. -/
theorem regionIV_small_I0_signs {P : Params} {N : ℝ}
    (hN : 0 < N) (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg)
    (hreg : InRegionIV P) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, I₀ < N ∧
      ∀ (J : Set ℝ) (γ : ℝ → State), IsOpen J → (0 : ℝ) ∈ J →
        γ 0 = initState N P.avgDeg I₀ → (∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t) →
        0 < deriv (fun s ↦ γ s .I) 0 ∧ 0 < deriv (fun s ↦ γ s .SI) 0 ∧
        deriv (deriv (fun s ↦ γ s .S)) 0 < 0 ∧ 0 < deriv (deriv (fun s ↦ γ s .I)) 0 := by
  rcases (inRegionIV_def P).mp hreg with ⟨hR0, hp2⟩
  have hp1 := lt_trans hp2 ((critDeactRate2_lt_critDeactRate1_iff hβ hγ hk).mpr hR0)
  simpa using region_small_I0_signs_template hN true true false true
    (by simpa using small_I0_I_pos (N := N) hγ hR0) (by simpa using small_I0_SI_pos hN hk hp1)
    (by simpa using small_I0_SS_neg hN hβ hk hp1) (by simpa using small_I0_II_pos hN hβ hk hp2)

private lemma critDeactRate1_neg_of_inRegionI {P : Params}
    (hβ : 0 < P.β) (hγ : 0 < P.γ) (hreg : InRegionI P) :
    critDeactRate1 P < 0 := by
  have hlt : P.β * P.avgDeg < P.γ :=
    (beta_mul_avgDeg_sub_gamma_lt_zero_iff hγ).mpr ((inRegionI_def P).mp hreg) |> sub_neg.mp
  rw [critDeactRate1_def]
  linarith

/-- Small-`I₀` initial derivative sign persistence in Region I when `0 ≤ P.p` and
`critDeactRate2 P < P.p`: `\dot{I}(0) < 0`, `\dot{[SI]}(0) < 0`, `\ddot{S}(0) > 0`, and
`\ddot{I}(0) < 0`. -/
theorem regionI_small_I0_signs_of_gt_p2 {P : Params} {N : ℝ}
    (hN : 0 < N) (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg)
    (hreg : InRegionI P) (hp : 0 ≤ P.p) (hp2 : critDeactRate2 P < P.p) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, I₀ < N ∧
      ∀ (J : Set ℝ) (γ : ℝ → State), IsOpen J → (0 : ℝ) ∈ J →
        γ 0 = initState N P.avgDeg I₀ → (∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t) →
        deriv (fun s ↦ γ s .I) 0 < 0 ∧ deriv (fun s ↦ γ s .SI) 0 < 0 ∧
        0 < deriv (deriv (fun s ↦ γ s .S)) 0 ∧ deriv (deriv (fun s ↦ γ s .I)) 0 < 0 := by
  have hR0 : basicReproNumber P < 1 := (inRegionI_def P).mp hreg
  have hp1 := lt_of_lt_of_le (critDeactRate1_neg_of_inRegionI hβ hγ hreg) hp
  simpa using region_small_I0_signs_template hN false false true false
    (by simpa using small_I0_I_neg (N := N) hγ hR0) (by simpa using small_I0_SI_neg hN hk hp1)
    (by simpa using small_I0_SS_pos hN hβ hk hp1) (by simpa using small_I0_II_neg hN hβ hk hp2)

/-- Small-`I₀` initial derivative sign persistence in Region I when `0 ≤ P.p` and
`P.p < critDeactRate2 P`: `\dot{I}(0) < 0`, `\dot{[SI]}(0) < 0`, `\ddot{S}(0) > 0`, and
`\ddot{I}(0) > 0`. -/
theorem regionI_small_I0_signs_of_lt_p2 {P : Params} {N : ℝ}
    (hN : 0 < N) (hβ : 0 < P.β) (hγ : 0 < P.γ) (hk : 0 < P.avgDeg)
    (hreg : InRegionI P) (hp : 0 ≤ P.p) (hp2 : P.p < critDeactRate2 P) :
    ∃ δ > 0, ∀ I₀ ∈ Ioo 0 δ, I₀ < N ∧
      ∀ (J : Set ℝ) (γ : ℝ → State), IsOpen J → (0 : ℝ) ∈ J →
        γ 0 = initState N P.avgDeg I₀ → (∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t) →
        deriv (fun s ↦ γ s .I) 0 < 0 ∧ deriv (fun s ↦ γ s .SI) 0 < 0 ∧
        0 < deriv (deriv (fun s ↦ γ s .S)) 0 ∧ 0 < deriv (deriv (fun s ↦ γ s .I)) 0 := by
  have hR0 : basicReproNumber P < 1 := (inRegionI_def P).mp hreg
  have hp1 := lt_of_lt_of_le (critDeactRate1_neg_of_inRegionI hβ hγ hreg) hp
  simpa using region_small_I0_signs_template hN false false true true
    (by simpa using small_I0_I_neg (N := N) hγ hR0) (by simpa using small_I0_SI_neg hN hk hp1)
    (by simpa using small_I0_SS_pos hN hβ hk hp1) (by simpa using small_I0_II_pos hN hβ hk hp2)

private lemma exists_tableOne_solution_with_derivs {β p : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 5 / 2) :
    let P := tableOneParams β p
    let I₀ : ℝ := 1 / 1000
    (0 ≤ P.β ∧ P.β ≤ 1 ∧ 0 ≤ P.p ∧ P.p ≤ 5 / 2) ∧
      ∃ (J : Set ℝ) (γ : ℝ → State),
        IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        γ 0 = initState 100 P.avgDeg I₀ ∧
        (∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t) ∧
        deriv (fun s ↦ γ s .I) 0 = (12 * β - 1 / 5) * I₀ ∧
        deriv (fun s ↦ γ s .SI) 0 =
          I₀ * (β * ((11 / 12) * ((7200 - 288 * I₀) / (100 - I₀)) - 12) - (1 / 5 + p) * 12) ∧
        deriv (deriv (fun s ↦ γ s .S)) 0 = -β * deriv (fun s ↦ γ s .SI) 0 ∧
        deriv (deriv (fun s ↦ γ s .I)) 0 =
          β * deriv (fun s ↦ γ s .SI) 0 - (1 / 5) * deriv (fun s ↦ γ s .I) 0 := by
  intro P I₀
  have hbnds : 0 ≤ P.β ∧ P.β ≤ 1 ∧ 0 ≤ P.p ∧ P.p ≤ 5 / 2 := by
    simp only [P, tableOneParams_β, tableOneParams_p]
    exact ⟨hβ, hβ1, hp, hp1⟩
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, -⟩ :=
    exists_maximalSolution_initState P (N := 100) (I₀ := I₀) (by norm_num [I₀])
  have hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t := fun t ht ↦ (hγ_sol t ht).2
  have hdI : deriv (fun s ↦ γ s .I) 0 = (12 * β - 1 / 5) * I₀ := by
    rw [init_deriv_I_eq hγ0 (hγ 0 h0J), tableOneParams_β, tableOneParams_γ, tableOneParams_avgDeg]
    ring
  have hdSI : deriv (fun s ↦ γ s .SI) 0 =
      I₀ * (β * ((11 / 12) * ((7200 - 288 * I₀) / (100 - I₀)) - 12) - (1 / 5 + p) * 12) := by
    have hI₀ : I₀ ≠ 0 := by norm_num [I₀]
    have hk : P.avgDeg ≠ 0 := by simp [P]
    have hNI : (100 : ℝ) - I₀ ≠ 0 := by norm_num [I₀]
    have hdiv := init_deriv_SI_div_eq hk hNI hγ0 (hγ 0 h0J) hI₀
    rw [tableOneParams_β, tableOneParams_γ, tableOneParams_p, tableOneParams_avgDeg] at hdiv
    calc deriv (fun s ↦ γ s .SI) 0
        = I₀ * (deriv (fun s ↦ γ s .SI) 0 / I₀) := (mul_div_cancel₀ _ hI₀).symm
      _ = I₀ * (β * ((11 / 12) * ((7200 - 288 * I₀) / (100 - I₀)) - 12) - (1 / 5 + p) * 12) := by
          rw [hdiv]
          ring
  have hddS : deriv (deriv (fun s ↦ γ s .S)) 0 = -β * deriv (fun s ↦ γ s .SI) 0 := by
    rw [init_secondDeriv_S_eq hJ_open hγ h0J, tableOneParams_β]
  have hddI : deriv (deriv (fun s ↦ γ s .I)) 0 =
      β * deriv (fun s ↦ γ s .SI) 0 - (1 / 5) * deriv (fun s ↦ γ s .I) 0 := by
    rw [init_secondDeriv_I_eq hJ_open hγ h0J, tableOneParams_β, tableOneParams_γ]
  exact ⟨hbnds, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, hdI, hdSI, hddS, hddI⟩

/-- Counterexample witness on `P = tableOneParams (1 / 200) 0` and `N = 100`:
`InRegionI P ∧ 0 ≤ P.p`, while the maximal ODE solution starting at `initState 100 12 (1 / 1000)`
satisfies `\dot{I}(0) < 0`, `0 < \ddot{S}(0)`, and `0 < \ddot{I}(0)`. -/
theorem regionI_printed_signs_counterexample :
    let P := tableOneParams (1 / 200) 0
    let I₀ : ℝ := 1 / 1000
    InRegionI P ∧ 0 ≤ P.p ∧ 0 < I₀ ∧ I₀ < 100 ∧
      ∃ (J : Set ℝ) (γ : ℝ → State),
        IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        γ 0 = initState 100 P.avgDeg I₀ ∧
        (∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t) ∧
        deriv (fun s ↦ γ s .I) 0 < 0 ∧
        0 < deriv (deriv (fun s ↦ γ s .S)) 0 ∧
        0 < deriv (deriv (fun s ↦ γ s .I)) 0 := by
  intro P I₀
  obtain ⟨hbnds, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, hdI, hdSI, hddS, hddI⟩ :=
    exists_tableOne_solution_with_derivs (β := 1 / 200) (p := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨?_, hbnds.2.2.1, by norm_num [I₀], by norm_num [I₀],
    J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, by rw [hdI]; norm_num [I₀],
    by rw [hddS, hdSI]; norm_num [I₀], by rw [hddI, hdSI, hdI]; norm_num [I₀]⟩
  rw [inRegionI_def, basicReproNumber_def]
  simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_avgDeg]
  norm_num

/-- Benchmark non-vacuity witness for `InRegionI` with `critDeactRate2 P < P.p`
(`tableOneParams (1 / 200) 1`). -/
theorem tableOne_regionI_gt_p2_witness :
    let P := tableOneParams (1 / 200) 1
    let I₀ : ℝ := 1 / 1000
    (0 ≤ P.β ∧ P.β ≤ 1 ∧ 0 ≤ P.p ∧ P.p ≤ 5 / 2) ∧
      InRegionI P ∧ critDeactRate2 P < P.p ∧
      ∃ (J : Set ℝ) (γ : ℝ → State), IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        γ 0 = initState 100 P.avgDeg I₀ ∧
        (∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t) ∧
        deriv (fun s ↦ γ s .I) 0 < 0 ∧ deriv (fun s ↦ γ s .SI) 0 < 0 ∧
        0 < deriv (deriv (fun s ↦ γ s .S)) 0 ∧ deriv (deriv (fun s ↦ γ s .I)) 0 < 0 := by
  intro P I₀
  obtain ⟨hbnds, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, hdI, hdSI, hddS, hddI⟩ :=
    exists_tableOne_solution_with_derivs (β := 1 / 200) (p := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hbnds, ?_, ?_, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol,
    by rw [hdI]; norm_num [I₀], by rw [hdSI]; norm_num [I₀],
    by rw [hddS, hdSI]; norm_num [I₀], by rw [hddI, hdSI, hdI]; norm_num [I₀]⟩
  · rw [inRegionI_def, basicReproNumber_def]
    simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_avgDeg]; norm_num
  · rw [critDeactRate2_def, critDeactRate1_def]
    simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_p, tableOneParams_avgDeg]
    norm_num

/-- Benchmark non-vacuity witness for `InRegionI` with `P.p < critDeactRate2 P`
(`tableOneParams (1 / 200) 0`). -/
theorem tableOne_regionI_lt_p2_witness :
    let P := tableOneParams (1 / 200) 0
    let I₀ : ℝ := 1 / 1000
    (0 ≤ P.β ∧ P.β ≤ 1 ∧ 0 ≤ P.p ∧ P.p ≤ 5 / 2) ∧
      InRegionI P ∧ P.p < critDeactRate2 P ∧
      ∃ (J : Set ℝ) (γ : ℝ → State), IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        γ 0 = initState 100 P.avgDeg I₀ ∧
        (∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t) ∧
        deriv (fun s ↦ γ s .I) 0 < 0 ∧ deriv (fun s ↦ γ s .SI) 0 < 0 ∧
        0 < deriv (deriv (fun s ↦ γ s .S)) 0 ∧ 0 < deriv (deriv (fun s ↦ γ s .I)) 0 := by
  intro P I₀
  obtain ⟨hbnds, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, hdI, hdSI, hddS, hddI⟩ :=
    exists_tableOne_solution_with_derivs (β := 1 / 200) (p := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hbnds, ?_, ?_, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol,
    by rw [hdI]; norm_num [I₀], by rw [hdSI]; norm_num [I₀],
    by rw [hddS, hdSI]; norm_num [I₀], by rw [hddI, hdSI, hdI]; norm_num [I₀]⟩
  · rw [inRegionI_def, basicReproNumber_def]
    simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_avgDeg]; norm_num
  · rw [critDeactRate2_def, critDeactRate1_def]
    simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_p, tableOneParams_avgDeg]
    norm_num

/-- Benchmark non-vacuity witness for `InRegionII`: `tableOneParams (1 / 5) 2`. -/
theorem tableOne_regionII_witness :
    let P := tableOneParams (1 / 5) 2
    let I₀ : ℝ := 1 / 1000
    (0 ≤ P.β ∧ P.β ≤ 1 ∧ 0 ≤ P.p ∧ P.p ≤ 5 / 2) ∧ InRegionII P ∧
      ∃ (J : Set ℝ) (γ : ℝ → State), IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        γ 0 = initState 100 P.avgDeg I₀ ∧
        (∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t) ∧
        0 < deriv (fun s ↦ γ s .I) 0 ∧ deriv (fun s ↦ γ s .SI) 0 < 0 ∧
        0 < deriv (deriv (fun s ↦ γ s .S)) 0 ∧ deriv (deriv (fun s ↦ γ s .I)) 0 < 0 := by
  intro P I₀
  obtain ⟨hbnds, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, hdI, hdSI, hddS, hddI⟩ :=
    exists_tableOne_solution_with_derivs (β := 1 / 5) (p := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hbnds, ?_, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol,
    by rw [hdI]; norm_num [I₀], by rw [hdSI]; norm_num [I₀],
    by rw [hddS, hdSI]; norm_num [I₀], by rw [hddI, hdSI, hdI]; norm_num [I₀]⟩
  rw [inRegionII_def, basicReproNumber_def, critDeactRate1_def]
  simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_p, tableOneParams_avgDeg]
  norm_num

/-- Benchmark non-vacuity witness for `InRegionIII`: `tableOneParams (1 / 5) (3 / 5)`. -/
theorem tableOne_regionIII_witness :
    let P := tableOneParams (1 / 5) (3 / 5)
    let I₀ : ℝ := 1 / 1000
    (0 ≤ P.β ∧ P.β ≤ 1 ∧ 0 ≤ P.p ∧ P.p ≤ 5 / 2) ∧ InRegionIII P ∧
      ∃ (J : Set ℝ) (γ : ℝ → State), IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        γ 0 = initState 100 P.avgDeg I₀ ∧
        (∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t) ∧
        0 < deriv (fun s ↦ γ s .I) 0 ∧ 0 < deriv (fun s ↦ γ s .SI) 0 ∧
        deriv (deriv (fun s ↦ γ s .S)) 0 < 0 ∧ deriv (deriv (fun s ↦ γ s .I)) 0 < 0 := by
  intro P I₀
  obtain ⟨hbnds, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, hdI, hdSI, hddS, hddI⟩ :=
    exists_tableOne_solution_with_derivs (β := 1 / 5) (p := 3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hbnds, ?_, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol,
    by rw [hdI]; norm_num [I₀], by rw [hdSI]; norm_num [I₀],
    by rw [hddS, hdSI]; norm_num [I₀], by rw [hddI, hdSI, hdI]; norm_num [I₀]⟩
  rw [inRegionIII_def, basicReproNumber_def, critDeactRate2_def, critDeactRate1_def]
  simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_p, tableOneParams_avgDeg]
  norm_num

/-- Benchmark non-vacuity witness for `InRegionIV`: `tableOneParams (1 / 5) (1 / 4)`. -/
theorem tableOne_regionIV_witness :
    let P := tableOneParams (1 / 5) (1 / 4)
    let I₀ : ℝ := 1 / 1000
    (0 ≤ P.β ∧ P.β ≤ 1 ∧ 0 ≤ P.p ∧ P.p ≤ 5 / 2) ∧ InRegionIV P ∧
      ∃ (J : Set ℝ) (γ : ℝ → State), IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
        γ 0 = initState 100 P.avgDeg I₀ ∧
        (∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t) ∧
        0 < deriv (fun s ↦ γ s .I) 0 ∧ 0 < deriv (fun s ↦ γ s .SI) 0 ∧
        deriv (deriv (fun s ↦ γ s .S)) 0 < 0 ∧ 0 < deriv (deriv (fun s ↦ γ s .I)) 0 := by
  intro P I₀
  obtain ⟨hbnds, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, hdI, hdSI, hddS, hddI⟩ :=
    exists_tableOne_solution_with_derivs (β := 1 / 5) (p := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hbnds, ?_, J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol,
    by rw [hdI]; norm_num [I₀], by rw [hdSI]; norm_num [I₀],
    by rw [hddS, hdSI]; norm_num [I₀], by rw [hddI, hdSI, hdI]; norm_num [I₀]⟩
  rw [inRegionIV_def, basicReproNumber_def, critDeactRate2_def, critDeactRate1_def]
  simp only [P, tableOneParams_β, tableOneParams_γ, tableOneParams_p, tableOneParams_avgDeg]
  norm_num

end FourRegions

end Papers.arxiv_2107_10940
