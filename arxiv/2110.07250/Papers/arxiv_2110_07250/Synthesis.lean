module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis A. Fernández, Cecilia Pola, and Judith Sáinz-Pardo, "A mathematical justification for
metronomic chemotherapy in oncology", arXiv:2110.07250 (2021-10-14),
https://arxiv.org/abs/2110.07250. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2110_07250.OptimalTreatment
public import Papers.arxiv_2110_07250.TumorGrowth

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# End-to-End Synthesis, Edge-Case Analysis, Asymptotics, and TMZ Benchmarks

This module connects the tumor growth ODE models (`TumorGrowth`), the distributional
pharmacokinetic and Emax integral framework (`Pharmacokinetics`), and the curative/palliative
mixed-integer optimization results (`OptimalTreatment`) from Luis A. Fernández, Cecilia Pola, and
Judith Sáinz-Pardo, *A mathematical justification for metronomic chemotherapy in oncology*
(`arXiv:2110.07250`).

Specifically, we establish:

1. **Exact end-to-end bridges for $(P_1)$ and $(P_2)$**:
   - The palliative threshold $\tilde{T}_R = (\lambda / k_1)(T + T_R)$
     (`Papers.arxiv_2110_07250.palliativeThreshold`).
   - Exact equivalence between comparing terminal Gompertz–Norton–Simon tumor volumes and
     comparing `exactObj` (`Papers.arxiv_2110_07250.curative_exact_equiv_exactObj` and
     `Papers.arxiv_2110_07250.curative_exact_lt_iff_exactObj_gt`).
   - Exact equivalence between the palliative terminal tumor constraint $L(T) \le L_*$ and
     $\exp(\tilde{T}_R) \le f_1(N, d)$ (`Papers.arxiv_2110_07250.palliative_exact_constraint_iff`),
     together with automatic feasibility for the short half-life relaxation $(\hat{P}_2)$
     (`Papers.arxiv_2110_07250.isPalliativeFeasible_of_exact_constraint`).

2. **Edge-case counterexample for the $N_{\min} = N_{\max}$ boundary**:
   - Concrete parameters (`Papers.arxiv_2110_07250.cor2_nMin_eq_nMax_counterexample`) with
     $N_{\min} = N_{\max} = 2$ where $(N_{\max} - 1) d^* < N_{\max} d_{\min}$ holds strictly,
     yet $d^* > d_{\max}$ violates the dose upper bound and $(2, (d_{\min}, d_{\min}))$ is the
     unique global optimal solution of $(\hat{P}_2)$.

3. **Curative $d_{\min}$ formula and palliative asymptotics**:
   - Continuous curative identity and floor upper bound in terms of $\varphi_1$
     (`Papers.arxiv_2110_07250.curative_continuous_approx_eq_phi1`).
   - Asymptotics as $L_* \to \theta^-$
     (`Papers.arxiv_2110_07250.tendsto_exp_palliativeThreshold_nhdsWithin_theta`),
     $d_{\min} \to 0^+$ (`Papers.arxiv_2110_07250.tendsto_palliativeMaxCount_nhdsWithin_zero`),
     and $x \to +\infty$ for $\varphi_2$ (`Papers.arxiv_2110_07250.one_lt_phi2`,
     `Papers.arxiv_2110_07250.tendsto_phi2_atTop`), together with the strict cumulative dose lower
     bound (`Papers.arxiv_2110_07250.palliative_totalDose_gt_limit`) and feasibility monotonicity
     in $d_{\min}$ (`Papers.arxiv_2110_07250.palliative_feasible_mono_dMin`).

4. **Temozolomide (TMZ) clinical parameter benchmarks**:
   - Parameter constants from Table 1 (`tmzLam`, `tmzXi`, `tmzK1`, `tmzK2`, `tmzSigma`,
     `tmzK2Tilde`, `tmzDMax`, `tmzT`, `tmzD`), verification of $\tilde{k}_2 = 90$ and the short
     half-life hypothesis $d_{\max} e^{-\lambda \cdot 1} < 1/50$, optimal curative dose counts for
     $d_{\min} \in \{150, 100, 75, 50\}$ (`tmz_curative_table3_counts`), instantiation of
     `curative_unique_optimal` (`tmz_curative_optimal_dMin100`), and joint instantiation of the
     full ODE–PK–Emax pipeline (`tmz_full_pipeline_nonvacuous`).

## Main declarations

- `Papers.arxiv_2110_07250.palliativeThreshold`: palliative threshold $\tilde{T}_R$.
- `Papers.arxiv_2110_07250.curative_exact_equiv_exactObj`,
  `Papers.arxiv_2110_07250.curative_exact_lt_iff_exactObj_gt`: exact curative bridges.
- `Papers.arxiv_2110_07250.palliative_exact_constraint_iff`,
  `Papers.arxiv_2110_07250.isPalliativeFeasible_of_exact_constraint`: exact palliative bridges.
- `Papers.arxiv_2110_07250.cor2_nMin_eq_nMax_counterexample`: boundary counterexample when
  $N_{\min} = N_{\max}$.
- `Papers.arxiv_2110_07250.curative_continuous_approx_eq_phi1`,
  `Papers.arxiv_2110_07250.tendsto_exp_palliativeThreshold_nhdsWithin_theta`,
  `Papers.arxiv_2110_07250.tendsto_palliativeMaxCount_nhdsWithin_zero`,
  `Papers.arxiv_2110_07250.one_lt_phi2`, `Papers.arxiv_2110_07250.tendsto_phi2_atTop`,
  `Papers.arxiv_2110_07250.palliative_totalDose_gt_limit`,
  `Papers.arxiv_2110_07250.palliative_feasible_mono_dMin`: curative and palliative asymptotics.
- `Papers.arxiv_2110_07250.tmz_k2_div_sigma`, `Papers.arxiv_2110_07250.tmz_main_hypothesis_bound`,
  `Papers.arxiv_2110_07250.tmz_curative_table3_counts`,
  `Papers.arxiv_2110_07250.tmz_curative_optimal_dMin100`,
  `Papers.arxiv_2110_07250.tmz_full_pipeline_nonvacuous`: TMZ clinical benchmarks.

## Source correspondence

Formalization of the end-to-end reformulations (`\eqref{P1E}`, `\eqref{cotaEmax}`), curative
$d_{\min}$ dependence, Remark 2(ii)–(iv), Corollary 2 (`\label{coroteoremaMaxP2ENbigLambda}`)
boundary analysis, and Temozolomide parameter verifications (Table 1 `\label{ParameterValues}`,
Table 3 `\label{1EdminTMZ}` optimal dose counts, and `\eqref{MH}`) of Luis A. Fernández,
Cecilia Pola, and Judith Sáinz-Pardo, *A mathematical justification for metronomic chemotherapy
in oncology*, `arXiv:2110.07250` (2021-10-14).

## Formalization Notes

- When $N_{\min} = N_{\max}$, the candidate $(N_{\max} - 1, d^*)$ in Corollary 2
  (`\label{coroteoremaMaxP2ENbigLambda}`) can satisfy the comparison inequality
  $(N_{\max} - 1) d^* < N_{\max} d_{\min}$ while failing feasibility ($d^* > d_{\max}$); see
  `Papers.arxiv_2110_07250.cor2_nMin_eq_nMax_counterexample`.
-/

@[expose] public section

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

namespace Papers.arxiv_2110_07250

/-! ### Exact End-to-End Bridges for $(P_1)$ and $(P_2)$ -/

section ExactBridges

/-- Palliative threshold $\tilde{T}_R = (\lambda / k_1) (T + T_R)$ entering the exponential
constraint $f_1(N, d) \ge e^{\tilde{T}_R}$. -/
noncomputable def palliativeThreshold (lam k₁ T TR : ℝ) : ℝ :=
  (lam / k₁) * (T + TR)

/-- Definitional unfolding of `Papers.arxiv_2110_07250.palliativeThreshold`. -/
theorem palliativeThreshold_def (lam k₁ T TR : ℝ) :
    palliativeThreshold lam k₁ T TR = (lam / k₁) * (T + TR) :=
  rfl

@[simp]
theorem palliativeThreshold_zero_lam (k₁ T TR : ℝ) :
    palliativeThreshold 0 k₁ T TR = 0 := by
  simp [palliativeThreshold_def]

@[simp]
theorem palliativeThreshold_zero_sum (lam k₁ T : ℝ) :
    palliativeThreshold lam k₁ T (-T) = 0 := by
  simp [palliativeThreshold_def]

/-- Exact curative equivalence: under the Gompertz–Norton–Simon model with Emax pharmacodynamics
and multi-dose pharmacokinetics, comparing terminal tumor volumes $L_1(T) \le L_2(T)$ is
equivalent to comparing exact objectives $f_1(N_2, d_2) \le f_1(N_1, d_1)$. -/
theorem curative_exact_equiv_exactObj {ξ θ L₀ k₁ k₂ σ lam T : ℝ}
    (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hσ : 0 < σ) (hlam : 0 < lam)
    {N₁ N₂ : ℕ} {t₁ : Fin N₁ → ℝ} {d₁ : Fin N₁ → ℝ}
    (ht₁_nonneg : ∀ i, 0 ≤ t₁ i) (ht₁_mono : StrictMono t₁) (ht₁_lt : ∀ i, t₁ i < T)
    (hd₁ : ∀ i, 0 ≤ d₁ i)
    {t₂ : Fin N₂ → ℝ} {d₂ : Fin N₂ → ℝ}
    (ht₂_nonneg : ∀ i, 0 ≤ t₂ i) (ht₂_mono : StrictMono t₂) (ht₂_lt : ∀ i, t₂ i < T)
    (hd₂ : ∀ i, 0 ≤ d₂ i) :
    gompertzNortonSimonSol ξ θ L₀
        (fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t₁ d₁ s)) T ≤
      gompertzNortonSimonSol ξ θ L₀
        (fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t₂ d₂ s)) T ↔
      exactObj lam (k₂ / σ) t₂ T d₂ ≤ exactObj lam (k₂ / σ) t₁ T d₁ := by
  have hint₁ := intervalIntegrable_emaxEffect_pkConcentration k₁ hk₂ hσ.le lam t₁ hd₁ 0 T
  have hint₂ := intervalIntegrable_emaxEffect_pkConcentration k₁ hk₂ hσ.le lam t₂ hd₂ 0 T
  rw [gompertzNortonSimonSol_le_iff_integral_ge hξ hθ hL₀_pos hL₀_lt hint₁ hint₂,
    integral_emaxEffect_pkConcentration k₁ ht₁_nonneg ht₁_mono ht₁_lt hlam.ne' hσ hk₂ hd₁,
    integral_emaxEffect_pkConcentration k₁ ht₂_nonneg ht₂_mono ht₂_lt hlam.ne' hσ hk₂ hd₂,
    mul_le_mul_iff_right₀ (div_pos hk₁ hlam),
    Real.log_le_log_iff (exactObj_pos lam (div_pos hk₂ hσ) t₂ T hd₂)
      (exactObj_pos lam (div_pos hk₂ hσ) t₁ T hd₁)]

/-- Strict curative equivalence: $L_1(T) < L_2(T)$ holds if and only if
$f_1(N_2, d_2) < f_1(N_1, d_1)$. -/
theorem curative_exact_lt_iff_exactObj_gt {ξ θ L₀ k₁ k₂ σ lam T : ℝ}
    (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hσ : 0 < σ) (hlam : 0 < lam)
    {N₁ N₂ : ℕ} {t₁ : Fin N₁ → ℝ} {d₁ : Fin N₁ → ℝ}
    (ht₁_nonneg : ∀ i, 0 ≤ t₁ i) (ht₁_mono : StrictMono t₁) (ht₁_lt : ∀ i, t₁ i < T)
    (hd₁ : ∀ i, 0 ≤ d₁ i)
    {t₂ : Fin N₂ → ℝ} {d₂ : Fin N₂ → ℝ}
    (ht₂_nonneg : ∀ i, 0 ≤ t₂ i) (ht₂_mono : StrictMono t₂) (ht₂_lt : ∀ i, t₂ i < T)
    (hd₂ : ∀ i, 0 ≤ d₂ i) :
    gompertzNortonSimonSol ξ θ L₀
        (fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t₁ d₁ s)) T <
      gompertzNortonSimonSol ξ θ L₀
        (fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t₂ d₂ s)) T ↔
      exactObj lam (k₂ / σ) t₂ T d₂ < exactObj lam (k₂ / σ) t₁ T d₁ := by
  have hint₁ := intervalIntegrable_emaxEffect_pkConcentration k₁ hk₂ hσ.le lam t₁ hd₁ 0 T
  have hint₂ := intervalIntegrable_emaxEffect_pkConcentration k₁ hk₂ hσ.le lam t₂ hd₂ 0 T
  rw [gompertzNortonSimonSol_lt_iff_integral_gt hξ hθ hL₀_pos hL₀_lt hint₁ hint₂,
    integral_emaxEffect_pkConcentration k₁ ht₁_nonneg ht₁_mono ht₁_lt hlam.ne' hσ hk₂ hd₁,
    integral_emaxEffect_pkConcentration k₁ ht₂_nonneg ht₂_mono ht₂_lt hlam.ne' hσ hk₂ hd₂,
    mul_lt_mul_iff_right₀ (div_pos hk₁ hlam),
    Real.log_lt_log_iff (exactObj_pos lam (div_pos hk₂ hσ) t₂ T hd₂)
      (exactObj_pos lam (div_pos hk₂ hσ) t₁ T hd₁)]

/-- Exact palliative constraint equivalence: the terminal tumor constraint $L(T) \le L_*$ holds if
and only if $\exp(\tilde{T}_R) \le f_1(N, d)$, where
$\tilde{T}_R = (\lambda / k_1) (T + T_R)$. -/
theorem palliative_exact_constraint_iff {ξ θ L₀ LStar k₁ k₂ σ lam T : ℝ}
    (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    (hLStar_pos : 0 < LStar) (hLStar_lt : LStar < θ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hσ : 0 < σ) (hlam : 0 < lam)
    {N : ℕ} {t d : Fin N → ℝ}
    (ht_nonneg : ∀ i, 0 ≤ t i) (ht_mono : StrictMono t) (ht_lt : ∀ i, t i < T)
    (hd : ∀ i, 0 ≤ d i) :
    gompertzNortonSimonSol ξ θ L₀
        (fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t d s)) T ≤ LStar ↔
      Real.exp (palliativeThreshold lam k₁ T (thresholdShift ξ θ L₀ LStar)) ≤
        exactObj lam (k₂ / σ) t T d := by
  have hint := intervalIntegrable_emaxEffect_pkConcentration k₁ hk₂ hσ.le lam t hd 0 T
  have hobj_pos := exactObj_pos lam (div_pos hk₂ hσ) t T hd
  rw [gompertzNortonSimonSol_le_threshold_iff hξ hθ hL₀_pos hL₀_lt hLStar_pos hLStar_lt hint,
    integral_emaxEffect_pkConcentration k₁ ht_nonneg ht_mono ht_lt hlam.ne' hσ hk₂ hd,
    palliativeThreshold_def]
  have h1 : T + thresholdShift ξ θ L₀ LStar ≤
      (k₁ / lam) * Real.log (exactObj lam (k₂ / σ) t T d) ↔
      (lam / k₁) * (T + thresholdShift ξ θ L₀ LStar) ≤
        Real.log (exactObj lam (k₂ / σ) t T d) := by
    constructor <;> intro h
    · have hm := mul_le_mul_of_nonneg_left h (div_pos hlam hk₁).le
      calc (lam / k₁) * (T + thresholdShift ξ θ L₀ LStar)
          ≤ (lam / k₁) * ((k₁ / lam) * Real.log (exactObj lam (k₂ / σ) t T d)) := hm
        _ = Real.log (exactObj lam (k₂ / σ) t T d) := by
          field_simp [hk₁.ne', hlam.ne']
    · have hm := mul_le_mul_of_nonneg_left h (div_pos hk₁ hlam).le
      calc T + thresholdShift ξ θ L₀ LStar
          = (k₁ / lam) * ((lam / k₁) * (T + thresholdShift ξ θ L₀ LStar)) := by
            field_simp [hk₁.ne', hlam.ne']
        _ ≤ (k₁ / lam) * Real.log (exactObj lam (k₂ / σ) t T d) := hm
  rw [h1, ← Real.exp_le_exp, Real.exp_log hobj_pos]

/-- Every dose schedule feasible for the exact palliative problem $(P_2)$ is automatically
feasible for the short half-life relaxation $(\hat{P}_2)$, because `exactObj ≤ approxObj`.
Consequently, the optimal cumulative dose of $(\hat{P}_2)$ lower-bounds that of $(P_2)$. -/
theorem isPalliativeFeasible_of_exact_constraint {ξ θ L₀ LStar k₁ k₂ σ lam T dMin dMax : ℝ}
    (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    (hLStar_pos : 0 < LStar) (hLStar_lt : LStar < θ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hσ : 0 < σ) (hlam : 0 < lam) (hdMin : 0 ≤ dMin)
    {N : ℕ} {t d : Fin N → ℝ}
    (ht_nonneg : ∀ i, 0 ≤ t i) (ht_mono : StrictMono t) (ht_lt : ∀ i, t i < T)
    (hbox : ∀ i, d i ∈ Icc dMin dMax)
    (htumor : gompertzNortonSimonSol ξ θ L₀
      (fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t d s)) T ≤ LStar) :
    IsPalliativeFeasible (k₂ / σ) dMin dMax
      (palliativeThreshold lam k₁ T (thresholdShift ξ θ L₀ LStar)) d := by
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hdMin.trans (hbox i).1
  have hexact := (palliative_exact_constraint_iff hξ hθ hL₀_pos hL₀_lt hLStar_pos hLStar_lt
    hk₁ hk₂ hσ hlam ht_nonneg ht_mono ht_lt hd_nonneg).1 htumor
  rw [isPalliativeFeasible_def]
  exact ⟨hexact.trans (exactObj_le_approxObj lam (div_pos hk₂ hσ) t T hd_nonneg), hbox⟩

end ExactBridges

/-! ### Boundary Counterexample When $N_{\min} = N_{\max}$ -/

section BoundaryCounterexample

private lemma log_five_halves_lt_one : Real.log (5 / 2 : ℝ) < 1 := by
  have hlt : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hlt

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log (2 : ℝ) := by
  have h1 : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt

private lemma one_half_lt_log_five_halves : (1 / 2 : ℝ) < Real.log (5 / 2 : ℝ) :=
  one_half_lt_log_two.trans (Real.log_lt_log (by norm_num) (by norm_num))

private lemma log_two_lt_one : Real.log (2 : ℝ) < 1 :=
  (Real.log_lt_log (by norm_num) (by norm_num)).trans log_five_halves_lt_one

/-- Concrete boundary counterexample for the $N_{\min} = N_{\max}$ case of the palliative
optimization problem $(\hat{P}_2)$: all standing parameter inequalities hold with
$\tilde{k}_2 = 100$, $T_R = 0$, $\tilde{T}_R = 1$, and $N_{\min} = N_{\max} = 2$. Although
$(N_{\max} - 1) d^* < N_{\max} d_{\min}$ holds strictly (with $N_{\max} - 1 = 1 \ge 1$), the dose
$d^*$ strictly exceeds $d_{\max} = 150$, so $(N_{\max} - 1, d^*)$ is infeasible, whereas
$(2, (100, 100))$ is feasible and is the unique global optimal solution of $(\hat{P}_2)$. -/
theorem cor2_nMin_eq_nMax_counterexample :
    let ξ : ℝ := 1 / 100
    let θ : ℝ := 1
    let L₀ : ℝ := 1 / 4
    let LStar : ℝ := 1 / 4
    let T : ℝ := 6
    let lam : ℝ := 10
    let k₁ : ℝ := 60
    let k₂ : ℝ := 2 / 5
    let σ : ℝ := 1 / 250
    let dMin : ℝ := 100
    let dMax : ℝ := 150
    let dStar : ℝ := 100 * (Real.exp (1 / ((2 - 1 : ℕ) : ℝ)) - 1)
    let optVec : Fin 2 → ℝ := fun _ ↦ 100
    (0 < ξ ∧ 0 < θ ∧ 0 < L₀ ∧ L₀ < θ ∧ 0 < LStar ∧ LStar < θ ∧
      0 < T ∧ 0 < lam ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < σ ∧ 0 < dMin ∧ dMin < dMax) ∧
    (k₂ / σ = 100 ∧
      thresholdShift ξ θ L₀ LStar = 0 ∧
      palliativeThreshold lam k₁ T (thresholdShift ξ θ L₀ LStar) = 1) ∧
    (palliativeMinCount 100 150 1 = 2 ∧ palliativeMaxCount 100 100 1 = 2) ∧
    (((2 - 1 : ℕ) : ℝ) * dStar < (2 : ℝ) * 100) ∧
    (150 < dStar) ∧
    (¬ IsPalliativeFeasible 100 100 150 1 (palliativeEqualDose 100 1 (2 - 1))) ∧
    IsPalliativeFeasible 100 100 150 1 optVec ∧
    (∀ (N : ℕ) (d : Fin N → ℝ), IsPalliativeFeasible 100 100 150 1 d →
      totalDose optVec ≤ totalDose d ∧
      (totalDose d = totalDose optVec → N = 2 ∧ HEq d optVec)) := by
  dsimp only
  have h52 : ((150 : ℝ) / 100 + 1) = 5 / 2 := by norm_num
  have h20 : ((100 : ℝ) / 100 + 1) = 2 := by norm_num
  have hlog52_pos : 0 < Real.log ((150 : ℝ) / 100 + 1) := by
    rw [h52]; linarith [one_half_lt_log_five_halves]
  have hlog2_pos : 0 < Real.log ((100 : ℝ) / 100 + 1) := by
    rw [h20]; linarith [one_half_lt_log_two]
  have hNmin_gt : 1 < palliativeMinCount 100 150 1 := by
    rw [palliativeMinCount_def, Nat.lt_ceil, Nat.cast_one, lt_div_iff₀ hlog52_pos, one_mul, h52]
    exact log_five_halves_lt_one
  have hNmin_le : palliativeMinCount 100 150 1 ≤ 2 := by
    rw [palliativeMinCount_def, Nat.ceil_le, Nat.cast_ofNat, div_le_iff₀ hlog52_pos, h52]
    linarith [one_half_lt_log_five_halves]
  have hNmin : palliativeMinCount 100 150 1 = 2 := by omega
  have hNmax_gt : 1 < palliativeMaxCount 100 100 1 := by
    rw [palliativeMaxCount_def, Nat.lt_ceil, Nat.cast_one, lt_div_iff₀ hlog2_pos, one_mul, h20]
    exact log_two_lt_one
  have hNmax_le : palliativeMaxCount 100 100 1 ≤ 2 := by
    rw [palliativeMaxCount_def, Nat.ceil_le, Nat.cast_ofNat, div_le_iff₀ hlog2_pos, h20]
    linarith [one_half_lt_log_two]
  have hNmax : palliativeMaxCount 100 100 1 = 2 := by omega
  have hcondA : ((2 - 1 : ℕ) : ℝ) * (100 * (Real.exp (1 / ((2 - 1 : ℕ) : ℝ)) - 1)) <
      (2 : ℝ) * 100 := by
    have hlt := Real.exp_one_lt_d9
    norm_num
    linarith
  have hdStar_gt : (150 : ℝ) < 100 * (Real.exp (1 / ((2 - 1 : ℕ) : ℝ)) - 1) := by
    have hgt := Real.exp_one_gt_d9
    norm_num
    linarith
  have hinfeas : ¬ IsPalliativeFeasible 100 100 150 1 (palliativeEqualDose 100 1 (2 - 1)) := by
    intro hfeas
    have hle : palliativeEqualDose 100 1 (2 - 1) ⟨0, by omega⟩ ≤ 150 :=
      (isPalliativeFeasible_def 100 100 150 1 _ |>.1 hfeas).2 ⟨0, by omega⟩ |>.2
    rw [palliativeEqualDose_def] at hle
    linarith
  have hmax_opt := palliativeMaxN_unique_optimal (k₂Tilde := 100) (dMin := 100) (dMax := 150)
    (TtildeR := 1) (by norm_num) (by norm_num) (by norm_num)
  have hmax_opt2 :
      IsPalliativeFeasible 100 100 150 1 (fun _ : Fin 2 ↦ (100 : ℝ)) ∧
        (∀ d : Fin 2 → ℝ, IsPalliativeFeasible 100 100 150 1 d →
          totalDose (fun _ : Fin 2 ↦ (100 : ℝ)) ≤ totalDose d ∧
          (totalDose d = totalDose (fun _ : Fin 2 ↦ (100 : ℝ)) →
            d = fun _ : Fin 2 ↦ (100 : ℝ))) := by
    dsimp only at hmax_opt
    generalize hM : palliativeMaxCount 100 100 1 = M at hmax_opt hNmax
    subst hNmax
    exact hmax_opt
  have hopt_feas : IsPalliativeFeasible 100 100 150 1 (fun _ : Fin 2 ↦ (100 : ℝ)) :=
    hmax_opt2.1
  have hopt_uniq : ∀ (N : ℕ) (d : Fin N → ℝ), IsPalliativeFeasible 100 100 150 1 d →
      totalDose (fun _ : Fin 2 ↦ (100 : ℝ)) ≤ totalDose d ∧
        (totalDose d = totalDose (fun _ : Fin 2 ↦ (100 : ℝ)) →
          N = 2 ∧ HEq d (fun _ : Fin 2 ↦ (100 : ℝ))) := by
    intro N d hd_feas
    have hN_ge : 2 ≤ N := hNmin ▸
      palliativeMinCount_le_of_feasible (by norm_num) (by norm_num) (by norm_num) hd_feas
    have hsum_ge : (N : ℝ) * 100 ≤ totalDose d := by
      rw [totalDose_def]
      calc (N : ℝ) * 100 = ∑ _i : Fin N, (100 : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ i : Fin N, d i :=
            Finset.sum_le_sum fun i _ ↦ ((isPalliativeFeasible_def ..).1 hd_feas).2 i |>.1
    have htot_opt : totalDose (fun _ : Fin 2 ↦ (100 : ℝ)) = 200 := by
      rw [totalDose_const]; norm_num
    have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hN_eq : N = 2 := by
      have hN_le_two : (N : ℝ) ≤ 2 := by linarith
      have hN_le_nat : N ≤ 2 := by exact_mod_cast hN_le_two
      omega
    subst hN_eq
    exact ⟨rfl, heq_of_eq ((hmax_opt2.2 d hd_feas).2 heq)⟩
  refine ⟨by norm_num, ⟨by norm_num, by simp [thresholdShift_self], by
    simp [thresholdShift_self, palliativeThreshold_def]; norm_num⟩,
    ⟨hNmin, hNmax⟩, hcondA, hdStar_gt, hinfeas, hopt_feas, hopt_uniq⟩

end BoundaryCounterexample

/-! ### Curative $d_{\min}$ Formula and Remark 2(ii)–(iv) Asymptotics -/

section Asymptotics

/-- Continuous curative $d_{\min}$ identity and floor upper bound:
$(d_{\min} / \tilde{k}_2 + 1)^{D / d_{\min}} = \varphi_1(\tilde{k}_2 / d_{\min})^{D / \tilde{k}_2}$,
and whenever $1 \le \lfloor D / d_{\min} \rfloor$, the discrete optimal curative objective
`approxObj k₂Tilde (curativeEqualDose D ⌊D / dMin⌋₊)` is bounded above by this continuous value. -/
theorem curative_continuous_approx_eq_phi1 {k₂Tilde dMin D : ℝ} (hk : 0 < k₂Tilde)
    (hdMin : 0 < dMin) (hD : 0 < D) :
    (dMin / k₂Tilde + 1) ^ (D / dMin) = (phi1 (k₂Tilde / dMin)) ^ (D / k₂Tilde) ∧
      (1 ≤ ⌊D / dMin⌋₊ →
        approxObj k₂Tilde (curativeEqualDose D ⌊D / dMin⌋₊) ≤
          (dMin / k₂Tilde + 1) ^ (D / dMin)) := by
  have hbase_eq : dMin / k₂Tilde + 1 = 1 / (k₂Tilde / dMin) + 1 := by
    field_simp [hk.ne', hdMin.ne']
  have hbase_pos : 0 < 1 / (k₂Tilde / dMin) + 1 := by positivity
  have hid : (dMin / k₂Tilde + 1) ^ (D / dMin) = (phi1 (k₂Tilde / dMin)) ^ (D / k₂Tilde) := by
    rw [phi1_def, hbase_eq, ← Real.rpow_mul hbase_pos.le]
    congr 1
    field_simp [hk.ne', hdMin.ne']
  refine ⟨hid, fun hfloor ↦ ?_⟩
  let Nhat := ⌊D / dMin⌋₊
  have hNhat_pos : (0 : ℝ) < (Nhat : ℝ) := Nat.cast_pos.2 hfloor
  have hobj_eq : approxObj k₂Tilde (curativeEqualDose D Nhat) =
      (phi1 ((Nhat : ℝ) * k₂Tilde / D)) ^ (D / k₂Tilde) := by
    rw [approxObj_def]
    have hterm : ∀ i : Fin Nhat, curativeEqualDose D Nhat i / k₂Tilde + 1 =
        D / ((Nhat : ℝ) * k₂Tilde) + 1 := fun i ↦ by
      rw [curativeEqualDose_def]; field_simp [hNhat_pos.ne', hk.ne']
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hb : D / ((Nhat : ℝ) * k₂Tilde) + 1 = 1 / ((Nhat : ℝ) * k₂Tilde / D) + 1 := by
      field_simp [hD.ne', hk.ne', hNhat_pos.ne']
    rw [phi1_def, hb, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp [hD.ne', hk.ne']
  rw [hobj_eq, hid]
  have hNhat_le : (Nhat : ℝ) ≤ D / dMin := Nat.floor_le (div_nonneg hD.le hdMin.le)
  have harg_le : (Nhat : ℝ) * k₂Tilde / D ≤ k₂Tilde / dMin := by
    have h1 : (Nhat : ℝ) * k₂Tilde ≤ (D / dMin) * k₂Tilde :=
      mul_le_mul_of_nonneg_right hNhat_le hk.le
    calc (Nhat : ℝ) * k₂Tilde / D ≤ ((D / dMin) * k₂Tilde) / D :=
          div_le_div_of_nonneg_right h1 hD.le
      _ = k₂Tilde / dMin := by field_simp [hD.ne', hdMin.ne']
  have harg₁_pos : 0 < (Nhat : ℝ) * k₂Tilde / D := by positivity
  have harg₂_pos : 0 < k₂Tilde / dMin := by positivity
  have hphi_le : phi1 ((Nhat : ℝ) * k₂Tilde / D) ≤ phi1 (k₂Tilde / dMin) :=
    strictMonoOn_phi1.monotoneOn harg₁_pos harg₂_pos harg_le
  have hphi_pos : 0 ≤ phi1 ((Nhat : ℝ) * k₂Tilde / D) := by
    rw [phi1_def]; exact (Real.rpow_pos_of_pos (by positivity) _).le
  exact Real.rpow_le_rpow hphi_pos hphi_le (div_pos hD hk).le

/-- As the palliative tumor threshold $L_* \to \theta^-$, the exponential palliative constraint
$\exp(\tilde{T}_R)$ tends to $0$. -/
theorem tendsto_exp_palliativeThreshold_nhdsWithin_theta {ξ θ L₀ lam k₁ : ℝ}
    (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    (hlam : 0 < lam) (hk₁ : 0 < k₁) (T : ℝ) :
    Tendsto
      (fun LStar ↦ Real.exp (palliativeThreshold lam k₁ T (thresholdShift ξ θ L₀ LStar)))
      (𝓝[<] θ) (𝓝 0) := by
  have hlog₀ : Real.log (L₀ / θ) < 0 :=
    Real.log_neg (div_pos hL₀_pos hθ) ((div_lt_one hθ).2 hL₀_lt)
  have hdiv_one : Tendsto (fun LStar : ℝ ↦ LStar / θ) (𝓝[<] θ) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun LStar : ℝ ↦ LStar / θ) θ :=
        continuousAt_id.div_const θ
      simpa [div_self hθ.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with LStar (hL : LStar < θ)
      exact (div_lt_one hθ).2 hL
  have hlog_neg_zero : Tendsto (fun LStar : ℝ ↦ Real.log (LStar / θ)) (𝓝[<] θ) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt Real.log (1 : ℝ) := Real.continuousAt_log one_ne_zero
      have h1 : Tendsto (fun LStar : ℝ ↦ Real.log (LStar / θ)) (𝓝[<] θ) (𝓝 (Real.log 1)) :=
        hcont.tendsto.comp (hdiv_one.mono_right nhdsWithin_le_nhds)
      simpa [Real.log_one] using h1
    · have hpos_ev : ∀ᶠ LStar in 𝓝[<] θ, 0 < LStar :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hθ)
      filter_upwards [self_mem_nhdsWithin, hpos_ev] with LStar (hL_lt : LStar < θ) hL_pos
      exact Real.log_neg (div_pos hL_pos hθ) ((div_lt_one hθ).2 hL_lt)
  have hratio_pos_zero :
      Tendsto (fun LStar : ℝ ↦ Real.log (LStar / θ) / Real.log (L₀ / θ))
        (𝓝[<] θ) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 := (hlog_neg_zero.mono_right nhdsWithin_le_nhds).div_const (Real.log (L₀ / θ))
      simpa [zero_div] using h1
    · filter_upwards [(tendsto_nhdsWithin_iff.1 hlog_neg_zero).2] with LStar hL
      exact div_pos_of_neg_of_neg hL hlog₀
  have hlog_bot :
      Tendsto (fun LStar : ℝ ↦ Real.log (Real.log (LStar / θ) / Real.log (L₀ / θ)))
        (𝓝[<] θ) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hratio_pos_zero
  have hTR_bot : Tendsto (fun LStar : ℝ ↦ thresholdShift ξ θ L₀ LStar) (𝓝[<] θ) atBot := by
    simp_rw [thresholdShift_def]
    exact Tendsto.const_mul_atBot (one_div_pos.2 hξ) hlog_bot
  have hthresh_bot :
      Tendsto (fun LStar : ℝ ↦ palliativeThreshold lam k₁ T (thresholdShift ξ θ L₀ LStar))
        (𝓝[<] θ) atBot := by
    simp_rw [palliativeThreshold_def]
    exact Tendsto.const_mul_atBot (div_pos hlam hk₁) (tendsto_atBot_add_const_left _ T hTR_bot)
  exact Real.tendsto_exp_atBot.comp hthresh_bot

/-- As $d_{\min} \to 0^+$, the palliative upper dose count
$N_{\max} = \lceil \tilde{T}_R / \log(d_{\min} / \tilde{k}_2 + 1) \rceil$ diverges to $+\infty$
for $\tilde{k}_2 > 0$ and $\tilde{T}_R > 0$. -/
theorem tendsto_palliativeMaxCount_nhdsWithin_zero {k₂Tilde TtildeR : ℝ}
    (hk : 0 < k₂Tilde) (hT : 0 < TtildeR) :
    Tendsto (fun dMin ↦ palliativeMaxCount k₂Tilde dMin TtildeR) (𝓝[>] 0) atTop := by
  have hlog_zero : Tendsto (fun dMin : ℝ ↦ Real.log (dMin / k₂Tilde + 1)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun dMin : ℝ ↦ Real.log (dMin / k₂Tilde + 1)) 0 :=
        ((continuousAt_id.div_const k₂Tilde).add continuousAt_const).log (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with dMin (hd : 0 < dMin)
      exact Real.log_pos (by linarith [div_pos hd hk])
  have hdiv_top :
      Tendsto (fun dMin : ℝ ↦ TtildeR / Real.log (dMin / k₂Tilde + 1)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun dMin : ℝ ↦ (Real.log (dMin / k₂Tilde + 1))⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hlog_zero
    simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop hT hinv
  rw [tendsto_atTop]
  intro n
  filter_upwards [tendsto_atTop.1 hdiv_top (n : ℝ)] with dMin hdMin
  rw [palliativeMaxCount_def]
  exact Nat.cast_le.1 (hdMin.trans (Nat.le_ceil _))

/-- For every $x > 0$, $\varphi_2(x) = x (e^{1 / x} - 1) > 1$. -/
theorem one_lt_phi2 {x : ℝ} (hx : 0 < x) : 1 < phi2 x := by
  rw [phi2_def]
  have hne : 1 / x ≠ 0 := (one_div_pos.2 hx).ne'
  have hlt := Real.add_one_lt_exp hne
  have h1 : 1 / x < Real.exp (1 / x) - 1 := by linarith
  have hmul := mul_lt_mul_of_pos_left h1 hx
  rwa [mul_one_div_cancel hx.ne'] at hmul

/-- As $x \to +\infty$, $\varphi_2(x) = x (e^{1 / x} - 1) \to 1$. -/
theorem tendsto_phi2_atTop : Tendsto phi2 atTop (𝓝 1) := by
  have hderiv : HasDerivAt Real.exp 1 0 := by simpa [Real.exp_zero] using Real.hasDerivAt_exp 0
  have hslope : Tendsto (fun h : ℝ ↦ (Real.exp h - 1) / h) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.1 hderiv).congr fun h ↦ by simp [slope_def_field]
  have hinv_nhds : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [one_div] using tendsto_inv_atTop_zero
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx : 0 < x)
      exact (one_div_pos.2 hx).ne'
  have hcomp := hslope.comp hinv_nhds
  refine hcomp.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx : 0 < x)
  rw [Function.comp_apply, phi2_def]
  field_simp [hx.ne']

/-- Every palliative-feasible dose vector with $\tilde{k}_2 > 0$, $0 < d_{\min} \le d_{\max}$,
and $\tilde{T}_R > 0$ satisfies the strict cumulative dose lower bound
$\tilde{T}_R \tilde{k}_2 < \sum_{i=1}^N d_i$. -/
theorem palliative_totalDose_gt_limit {k₂Tilde dMin dMax TtildeR : ℝ}
    (hk : 0 < k₂Tilde) (hdMin : 0 < dMin) (hdMax : dMin ≤ dMax) (hT : 0 < TtildeR)
    {N : ℕ} {d : Fin N → ℝ} (hd : IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d) :
    TtildeR * k₂Tilde < totalDose d := by
  have hN_pos : 0 < N := by
    have hNmin : palliativeMinCount k₂Tilde dMax TtildeR ≤ N :=
      palliativeMinCount_le_of_feasible hk hdMin hdMax hd
    have hlog_pos : 0 < Real.log (dMax / k₂Tilde + 1) :=
      Real.log_pos (by linarith [div_pos (hdMin.trans_le hdMax) hk])
    exact (Nat.ceil_pos.2 (div_pos hT hlog_pos)).trans_le hNmin
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  have hd_pos : ∀ i : Fin N, 0 < d i := fun i ↦
    hdMin.trans_le ((isPalliativeFeasible_def .. |>.1 hd).2 i).1
  have hlog_bound : ∀ i : Fin N, Real.log (d i / k₂Tilde + 1) < d i / k₂Tilde := fun i ↦ by
    have hpos : 0 < d i / k₂Tilde + 1 := by linarith [div_pos (hd_pos i) hk]
    have hne : d i / k₂Tilde + 1 ≠ 1 := by linarith [div_pos (hd_pos i) hk]
    have hlt := Real.log_lt_sub_one_of_pos hpos hne
    linarith
  have hlog_sum_lt : ∑ i : Fin N, Real.log (d i / k₂Tilde + 1) < totalDose d / k₂Tilde := by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hlog_bound i
    rwa [← Finset.sum_div, ← totalDose_def] at hlt
  have hobj_ge := (isPalliativeFeasible_def .. |>.1 hd).1
  have hlog_obj : TtildeR ≤ ∑ i : Fin N, Real.log (d i / k₂Tilde + 1) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hobj_ge
    rw [Real.log_exp, approxObj_def, Real.log_prod fun i _ ↦ by
      linarith [div_pos (hd_pos i) hk]] at hlog
    exact hlog
  have hlt_div : TtildeR < totalDose d / k₂Tilde := hlog_obj.trans_lt hlog_sum_lt
  exact (lt_div_iff₀ hk).1 hlt_div

/-- Decreasing the lower dose bound $d_{\min}$ monotonically enlarges the palliative feasible
set. -/
theorem palliative_feasible_mono_dMin {k₂Tilde dMin₁ dMin₂ dMax TtildeR : ℝ}
    (hd₁₂ : dMin₁ ≤ dMin₂) {N : ℕ} {d : Fin N → ℝ}
    (hd : IsPalliativeFeasible k₂Tilde dMin₂ dMax TtildeR d) :
    IsPalliativeFeasible k₂Tilde dMin₁ dMax TtildeR d := by
  rw [isPalliativeFeasible_def] at hd ⊢
  exact ⟨hd.1, fun i ↦ ⟨hd₁₂.trans (hd.2 i).1, (hd.2 i).2⟩⟩

end Asymptotics

/-! ### Temozolomide (TMZ) Intended-Domain Benchmarks -/

section TmzBenchmarks

/-- TMZ clearance rate $\lambda = 9.242\ \mathrm{days}^{-1}$. -/
noncomputable def tmzLam : ℝ := 9242 / 1000

/-- Definitional unfolding of `Papers.arxiv_2110_07250.tmzLam`. -/
theorem tmzLam_def : tmzLam = 9242 / 1000 := rfl

/-- TMZ tumor growth rate $\xi = 5.51 \times 10^{-3}\ \mathrm{days}^{-1}$. -/
noncomputable def tmzXi : ℝ := 551 / 100000

/-- Definitional unfolding of `Papers.arxiv_2110_07250.tmzXi`. -/
theorem tmzXi_def : tmzXi = 551 / 100000 := rfl

/-- TMZ Emax saturation parameter $k_1 = 60$. -/
def tmzK1 : ℝ := 60

/-- Definitional unfolding of `Papers.arxiv_2110_07250.tmzK1`. -/
theorem tmzK1_def : tmzK1 = 60 := rfl

/-- TMZ Emax effective concentration $k_2 = 0.36\ \mathrm{mg/l}$. -/
noncomputable def tmzK2 : ℝ := 36 / 100

/-- Definitional unfolding of `Papers.arxiv_2110_07250.tmzK2`. -/
theorem tmzK2_def : tmzK2 = 36 / 100 := rfl

/-- TMZ transport scaling parameter $\sigma = 4 \times 10^{-3}\ \mathrm{m^2/l}$. -/
noncomputable def tmzSigma : ℝ := 4 / 1000

/-- Definitional unfolding of `Papers.arxiv_2110_07250.tmzSigma`. -/
theorem tmzSigma_def : tmzSigma = 4 / 1000 := rfl

/-- TMZ scaled Emax parameter $\tilde{k}_2 = k_2 / \sigma = 90\ \mathrm{mg/m^2}$. -/
def tmzK2Tilde : ℝ := 90

/-- Definitional unfolding of `Papers.arxiv_2110_07250.tmzK2Tilde`. -/
theorem tmzK2Tilde_def : tmzK2Tilde = 90 := rfl

/-- TMZ maximum individual dose $d_{\max} = 200\ \mathrm{mg/m^2}$. -/
def tmzDMax : ℝ := 200

/-- Definitional unfolding of `Papers.arxiv_2110_07250.tmzDMax`. -/
theorem tmzDMax_def : tmzDMax = 200 := rfl

/-- TMZ treatment horizon $T = 210\ \mathrm{days}$. -/
def tmzT : ℝ := 210

/-- Definitional unfolding of `Papers.arxiv_2110_07250.tmzT`. -/
theorem tmzT_def : tmzT = 210 := rfl

/-- TMZ cumulative curative dose $D = 5750\ \mathrm{mg/m^2}$. -/
def tmzD : ℝ := 5750

/-- Definitional unfolding of `Papers.arxiv_2110_07250.tmzD`. -/
theorem tmzD_def : tmzD = 5750 := rfl

/-- Exact scaling identity $\tilde{k}_2 = k_2 / \sigma = 90$ for the TMZ parameters. -/
theorem tmz_k2_div_sigma : tmzK2 / tmzSigma = tmzK2Tilde := by
  rw [tmzK2_def, tmzSigma_def, tmzK2Tilde_def]
  norm_num

/-- Verification of the short half-life main hypothesis for TMZ with minimum spacing $s = 1$ day:
$d_{\max} e^{-\lambda \cdot 1} < 1 / 50 = 0.02 \ll 90 = \tilde{k}_2$. -/
theorem tmz_main_hypothesis_bound : tmzDMax * Real.exp (-tmzLam * 1) < 1 / 50 := by
  rw [tmzDMax_def, tmzLam_def]
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h9 : (10000 : ℝ) < Real.exp 9.242 := by
    have hpow9 : (2.7182818283 : ℝ) ^ 9 < Real.exp 9 := by
      have h := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 9 ≠ 0)
      simpa [← Real.exp_nat_mul] using h
    have hfrac : (1.242 : ℝ) < Real.exp 0.242 := by
      have h := Real.add_one_lt_exp (by norm_num : (0.242 : ℝ) ≠ 0)
      linarith
    have hsplit : Real.exp 9.242 = Real.exp 9 * Real.exp 0.242 := by
      rw [← Real.exp_add]
      norm_num
    have hnum : (10000 : ℝ) < (2.7182818283 : ℝ) ^ 9 * 1.242 := by norm_num
    have hmul : (2.7182818283 : ℝ) ^ 9 * 1.242 < Real.exp 9 * Real.exp 0.242 :=
      mul_lt_mul'' hpow9 hfrac (by positivity) (by norm_num)
    linarith
  have hexp_eq : Real.exp (-(9242 / 1000 : ℝ) * 1) = (Real.exp 9.242)⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    norm_num
  rw [hexp_eq, ← div_eq_mul_inv]
  rw [div_lt_iff₀ (Real.exp_pos _)]
  linarith

/-- Optimal curative dose counts $\hat{N} = \lfloor D / d_{\min} \rfloor$ for TMZ with
cumulative dose $D = 5750\ \mathrm{mg/m^2}$ and lower bounds $d_{\min} \in \{150, 100, 75, 50\}$.
-/
theorem tmz_curative_table3_counts :
    ⌊tmzD / 150⌋₊ = 38 ∧ ⌊tmzD / 100⌋₊ = 57 ∧ ⌊tmzD / 75⌋₊ = 76 ∧ ⌊tmzD / 50⌋₊ = 115 := by
  rw [tmzD_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num

/-- Non-vacuous instantiation of `curative_unique_optimal` on the TMZ parameters with
$d_{\min} = 100\ \mathrm{mg/m^2}$, $d_{\max} = 200\ \mathrm{mg/m^2}$, and
$D = 5750\ \mathrm{mg/m^2}$, yielding $\hat{N} = 57$. -/
theorem tmz_curative_optimal_dMin100 :
    IsCurativeFeasibleCount 100 tmzDMax tmzD 57 ∧
      IsCurativeFeasible 100 tmzDMax tmzD (curativeEqualDose tmzD 57) ∧
      (∀ (N : ℕ) (d : Fin N → ℝ), IsCurativeFeasible 100 tmzDMax tmzD d →
        approxObj tmzK2Tilde d ≤ approxObj tmzK2Tilde (curativeEqualDose tmzD 57) ∧
        (approxObj tmzK2Tilde d = approxObj tmzK2Tilde (curativeEqualDose tmzD 57) →
          N = 57 ∧ HEq d (curativeEqualDose tmzD 57))) := by
  have hH1 : ∃ N : ℕ, IsCurativeFeasibleCount 100 tmzDMax tmzD N := by
    refine ⟨57, ?_⟩
    rw [isCurativeFeasibleCount_def, tmzDMax_def, tmzD_def]
    norm_num
  have hopt := curative_unique_optimal (k₂Tilde := tmzK2Tilde) (dMin := 100) (dMax := tmzDMax)
    (D := tmzD) (by rw [tmzK2Tilde_def]; norm_num) (by rw [tmzD_def]; norm_num)
    (by norm_num) (by rw [tmzDMax_def]; norm_num) hH1
  have h57 : ⌊tmzD / 100⌋₊ = 57 := tmz_curative_table3_counts.2.1
  dsimp only at hopt
  generalize hM : ⌊tmzD / 100⌋₊ = M at hopt h57
  subst h57
  exact hopt

/-- Joint intended-domain instantiation of the full Gompertz–Norton–Simon ODE, distributional PK
Cauchy problem, and exact Emax integral formula on the clinical TMZ parameters with a concrete
two-dose schedule $t = (0, 1)$, $d = (100, 100)$. -/
theorem tmz_full_pipeline_nonvacuous :
    let t : Fin 2 → ℝ := ![0, 1]
    let d : Fin 2 → ℝ := ![100, 100]
    let ρ : ℝ → ℝ := fun s ↦ emaxEffect tmzK1 tmzK2 (pkConcentration tmzSigma tmzLam t d s)
    (∃! L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) tmzT, isOpen_Ioo⟩ ⊤,
      TauCeti.W1p.intervalRepresentativeL (by rw [tmzT_def]; norm_num : 0 < tmzT) L
        ⟨0, left_mem_Icc.2 (by rw [tmzT_def]; norm_num)⟩ = 1 / 4 ∧
      (∀ᵐ s ∂volume.restrict (Ioo 0 tmzT),
        TauCeti.W1p.gradient L s =
          gompertzRate tmzXi 1 (TauCeti.W1p.value L s) * (1 - ρ s))) ∧
    (∃! u : 𝓓'((⊤ : Opens ℝ), ℝ),
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ Iio 0 → u φ = 0) ∧
        ∂_{(1 : ℝ)} u = (-tmzLam) • u +
          ∑ i : Fin 2, (tmzSigma * d i) • (Distribution.delta (t i) : 𝓓'((⊤ : Opens ℝ), ℝ))) ∧
    (∫ s in (0 : ℝ)..tmzT, ρ s =
      (tmzK1 / tmzLam) * Real.log (exactObj tmzLam tmzK2Tilde t tmzT d)) := by
  dsimp only
  let t : Fin 2 → ℝ := ![0, 1]
  let d : Fin 2 → ℝ := ![100, 100]
  have hk₂ : 0 < tmzK2 := by rw [tmzK2_def]; norm_num
  have hσ : 0 < tmzSigma := by rw [tmzSigma_def]; norm_num
  have hlam : 0 < tmzLam := by rw [tmzLam_def]; norm_num
  have hT : 0 < tmzT := by rw [tmzT_def]; norm_num
  have ht_nonneg : ∀ i : Fin 2, 0 ≤ t i := fun i ↦ by
    fin_cases i <;> simp [t]
  have ht_mono : StrictMono t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
  have ht_lt : ∀ i : Fin 2, t i < tmzT := fun i ↦ by
    rw [tmzT_def]
    fin_cases i <;> norm_num [t]
  have hd_nonneg : ∀ i : Fin 2, 0 ≤ d i := fun i ↦ by
    fin_cases i <;> norm_num [d]
  have hρ_mem : MemLp (fun s ↦ emaxEffect tmzK1 tmzK2 (pkConcentration tmzSigma tmzLam t d s)) ⊤
      (volume.restrict (Ioo 0 tmzT)) :=
    memLp_emaxEffect_pkConcentration_top tmzK1 hk₂ hσ.le tmzLam t hd_nonneg tmzT
  refine ⟨?_, ?_, ?_⟩
  · exact existsUnique_w1infty_gompertzNortonSimon tmzXi (by norm_num) (by norm_num)
      (by norm_num) hT hρ_mem
  · exact existsUnique_distributional_pkCauchy tmzSigma tmzLam ht_nonneg d
  · rw [← tmz_k2_div_sigma]
    exact integral_emaxEffect_pkConcentration tmzK1 ht_nonneg ht_mono ht_lt hlam.ne' hσ hk₂
      hd_nonneg

end TmzBenchmarks

end Papers.arxiv_2110_07250
