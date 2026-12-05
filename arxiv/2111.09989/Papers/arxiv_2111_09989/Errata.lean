module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09989.Models
public import Papers.arxiv_2111_09989.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine-Carrier Counterexamples to Source Paper Errata

Formalizes counterexamples on genuine `AnomalyProblem` and `AnomalySpace` instances (`Models.lean`,
`Defs.lean`) under standard Lean axioms for all five verified errata in Aristomenis Tsopelakos and
Georgios Fellouris, *Sequential anomaly detection with sampling constraints* (`arXiv:2111.09989`):

1. **Theorem 5.1 equations `(35)`–`(36)` and `(38)`–`(39)`**: when the implicit
   slope condition fails (`\hat{K}_A > \theta_A \check{K}_A` for `|A| = l > 0, r > 1` or
   `\theta_A \check{K}_A > \hat{K}_A` for `|A| = u < M, r < 1`), we connect the four
   optimization-level counterexamples from `OptimizationSharp.lean` and construct policy-level
   counterexamples on three-source Gaussian location models (`slopeErratumLowerProblem`,
   `slopeErratumUpperProblem`) showing that `optimalExpectedTime` is asymptotically strictly
   smaller than the unconditioned paper lower bounds.
2. **Lemma C.1 and Lemma C.2(iii)**: when `l < u`
   and `α ≠ β`, the printed lower bound `\phi(\alpha \wedge \beta)` fails on a two-source
   Bernoulli model (`lemmaC1ErratumProblem`, `l = 0, u = 1, M = 2`) with a one-step deterministic
   policy satisfying `SatisfiesErrorConstraints` and `α + β < 1`.
3. **Lemma A.2(iii)**: with the printed typo `\pi_j^R(n) < \rho_i` instead of
   `\pi_i^R(n) < \rho_i`, a two-source Bernoulli model (`lemmaA2ErratumProblem`) with constant
   sampling of source `j` satisfies both printed summability hypotheses yet has probability `1`
   deviation at every step `n ≥ 1`.
4. **Section 5.8 equation `(53)`**: on `heteroErratumProblem` (`M = 4, l = 1,
   u = 3, r = 1, φ = 1/2, I = 1/2, A = {0}, K = 2`), a period-2 deterministic policy achieves the
   true asymptotic rate with denominator `I = 1/2`, refuting the printed denominator `I / φ = 1`.
5. **Section 6.2 Remark**: on `expRateProblem`, the printed fraction for `\theta = I / J` is the
   reciprocal `\theta⁻¹` and strictly differs from `klRatio` at `λ = 2`.

## Main declarations

* **Erratum 1**: `erratum_1_optimization_counterexamples`, `slopeErratumLowerProblem`,
  `erratum_1_policy_lower_eq_35`, `slopeErratumUpperProblem`, `erratum_1_policy_upper_eq_38`.
* **Erratum 2**: `lemmaC1ErratumProblem`, `erratum_2_lemma_C1_and_C2_iii`.
* **Erratum 3**: `lemmaA2ErratumProblem`, `erratum_3_lemma_A2_iii_typo`.
* **Erratum 4**: `erratum_4_heterogeneous_eq_53`.
* **Erratum 5**: `erratum_5_exp_remark_klRatio_inv`, `erratum_5_exp_remark_klRatio_ne`.
-/

public section

namespace Papers.arxiv_2111_09989

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Common Helpers for Deterministic Schedules and Asymptotic Separation -/

section Helpers

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma not_asympGe_of_asympEq_mul_lt {f g : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)}
    [F.NeBot] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlt : c₁ < c₂)
    (hg : ∀ᶠ p in F, 0 < g p) (heq : AsympEq f (fun p ↦ c₁ * g p) F) :
    ¬ AsympGe f (fun p ↦ c₂ * g p) F := by
  intro hge
  let ε : ℝ := (c₂ - c₁) / (2 * (c₁ + c₂))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
  have hsep : (1 + ε) * c₁ < (1 - ε) * c₂ := by
    have hsum_pos : 0 < c₁ + c₂ := by linarith
    have hε_eq : ε * (c₁ + c₂) = (c₂ - c₁) / 2 := by
      dsimp only [ε]; field_simp [hsum_pos.ne']
    nlinarith
  have hup : ∀ᶠ p in F, f p / (c₁ * g p) < 1 + ε :=
    (asympEq_def f (fun p ↦ c₁ * g p) F ▸ heq).eventually (Iio_mem_nhds (by linarith))
  have hlo : ∀ᶠ p in F, (1 - ε) * (c₂ * g p) ≤ f p :=
    (asympGe_def f (fun p ↦ c₂ * g p) F ▸ hge) ε hε_pos
  obtain ⟨p, hgp, hfp_lt, hfp_ge⟩ := (hg.and (hup.and hlo)).exists
  have hfp_ub : f p < (1 + ε) * (c₁ * g p) := (div_lt_iff₀ (mul_pos hc₁ hgp)).mp hfp_lt
  nlinarith

private lemma not_asympEq_of_asympEq_mul_ne {f g : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)}
    [F.NeBot] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hne : c₁ ≠ c₂)
    (hg : ∀ᶠ p in F, 0 < g p) (heq : AsympEq f (fun p ↦ c₁ * g p) F) :
    ¬ AsympEq f (fun p ↦ c₂ * g p) F := by
  intro heq₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_asympGe_of_asympEq_mul_lt hc₁ hlt hg heq
      (heq₂.asympGe (hg.mono fun _ hp ↦ (mul_pos hc₂ hp).le))
  · exact not_asympGe_of_asympEq_mul_lt hc₂ hgt hg heq₂
      (heq.asympGe (hg.mono fun _ hp ↦ (mul_pos hc₁ hp).le))

private lemma eventually_Ioo_asympFilter {r : ℝ} :
    ∀ᶠ p : ℝ × ℝ in asympFilter r, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
    eventually_nhdsWithin_iff.mpr <|
      Filter.Eventually.mono (Iio_mem_nhds one_pos) fun _ hx hpos ↦ ⟨hpos, hx⟩
  exact (h1.prod_mk h1).filter_mono (asympFilter_le_arbitraryAsympFilter r)

private lemma eventually_abs_log_snd_pos {r : ℝ} :
    ∀ᶠ p : ℝ × ℝ in asympFilter r, 0 < |Real.log p.2| :=
  eventually_Ioo_asympFilter.mono fun _ hp ↦ abs_pos.mpr (Real.log_neg hp.2.1 hp.2.2).ne

private lemma eventually_abs_log_fst_pos {r : ℝ} :
    ∀ᶠ p : ℝ × ℝ in asympFilter r, 0 < |Real.log p.1| :=
  eventually_Ioo_asympFilter.mono fun _ hp ↦ abs_pos.mpr (Real.log_neg hp.1.1 hp.1.2).ne

private lemma asympEq_abs_log_fst_mul_snd' {r : ℝ} (hr : 0 < r) :
    AsympEq (fun p : ℝ × ℝ ↦ |Real.log p.1|) (fun p : ℝ × ℝ ↦ r * |Real.log p.2|)
      (asympFilter r) := by
  rw [asympEq_def]
  have hratio : Tendsto (fun p : ℝ × ℝ ↦ |Real.log p.1| / |Real.log p.2|)
      (asympFilter r) (𝓝 r) := by
    rw [asympFilter_def]; exact tendsto_comap.mono_left inf_le_right
  have hdiv : Tendsto (fun p : ℝ × ℝ ↦ (|Real.log p.1| / |Real.log p.2|) / r)
      (asympFilter r) (𝓝 1) := by
    simpa [div_self hr.ne'] using hratio.div_const r
  refine hdiv.congr' (Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [div_div, mul_comm]

private lemma isSamplingRule_deterministic (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (B : ℕ → Finset (Fin prob.M)) : IsSamplingRule prob S (fun n _ ↦ B n) :=
  fun _ ↦ measurable_const

private lemma satisfiesSamplingConstraint_deterministic (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (B : ℕ → Finset (Fin prob.M)) {T : Ω → WithTop ℕ}
    (hT : IsStoppingRule prob S (fun n _ ↦ B n) (isSamplingRule_deterministic prob S B) T)
    {K : ℝ} (hB : ∀ n : ℕ, ((B (n + 1)).card : ℝ) ≤ K) :
    SatisfiesSamplingConstraint prob S (fun n _ ↦ B n) T K := by
  refine satisfiesSamplingConstraint_of_cond prob S
    (isSamplingRule_deterministic prob S B) hT fun A hA n ↦ ?_
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hle : samplingSigma prob S (fun n _ ↦ B n) n ≤ ‹MeasurableSpace Ω› :=
    samplingSigma_le prob S (isSamplingRule_deterministic prob S B) n
  have hce :
      (S.meas A)[fun _ ↦ ((B (n + 1)).card : ℝ) | samplingSigma prob S (fun n _ ↦ B n) n] =
        fun _ ↦ ((B (n + 1)).card : ℝ) :=
    condExp_const hle ((B (n + 1)).card : ℝ)
  exact Eventually.of_forall fun ω _ ↦ by rw [hce]; exact hB n

private lemma summable_sampleFreq_lt_of_eventually_ge (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)}
    {A : Finset (Fin prob.M)} {i : Fin prob.M} {ρ : ℝ}
    (hev : ∀ᶠ n : ℕ in atTop, ∀ ω, ρ ≤ sampleFreq R i n ω) :
    Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  have hge : N ≤ n := by simpa [Finset.mem_range] using hn
  have hemp : {ω | sampleFreq R i n ω < ρ} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hN n hge ω
  rw [hemp, measureReal_empty]

omit [MeasurableSpace Ω] in
private lemma sampleFreq_const_mem {M : ℕ} {B : Finset (Fin M)} {i : Fin M} (hi : i ∈ B)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    sampleFreq (fun _ (_ : Ω) ↦ B) i n ω = 1 := by
  rw [sampleFreq_def, sampleCount_def]
  have hcnt : ∑ _m ∈ Finset.Icc 1 n, (if i ∈ B then (1 : ℕ) else 0) = n := by simp [hi]
  rw [hcnt, div_self (by positivity)]

private lemma bernoulliProblem_llrFun_eq {M l u : ℕ} (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (p₀ p₁ : Fin M → unitInterval)
    (hp₀ : ∀ i, (p₀ i : ℝ) ∈ Set.Ioo 0 1) (hp₁ : ∀ i, (p₁ i : ℝ) ∈ Set.Ioo 0 1)
    (hne : ∀ i, p₁ i ≠ p₀ i) (i : Fin M) (b : Bool) :
    let prob := bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne
    prob.llrFun i b =
      if b then Real.log ((p₁ i : ℝ) / (p₀ i : ℝ))
      else Real.log ((1 - (p₁ i : ℝ)) / (1 - (p₀ i : ℝ))) := by
  intro prob
  let i' : Fin prob.M := i
  have : IsProbabilityMeasure (prob.anomMeasure i') := prob.isProb_anom i'
  have : IsProbabilityMeasure (prob.nullMeasure i') := prob.isProb_null i'
  have hlint := Measure.setLIntegral_rnDeriv (prob.anomMeasure_ac i') ({b} : Set Bool)
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac] at hlint
  have hnull_sing : prob.nullMeasure i' {b} =
      if b then (unitInterval.toNNReal (p₀ i) : ℝ≥0∞)
      else (unitInterval.toNNReal (unitInterval.symm (p₀ i)) : ℝ≥0∞) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false) (p₀ i)
        (measurableSet_singleton false) (by decide) (by decide)
    · simp only [↓reduceIte]
      exact bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) (p₀ i)
        (measurableSet_singleton true) (by decide) (by decide)
  have hanom_sing : prob.anomMeasure i' {b} =
      if b then (unitInterval.toNNReal (p₁ i) : ℝ≥0∞)
      else (unitInterval.toNNReal (unitInterval.symm (p₁ i)) : ℝ≥0∞) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false) (p₁ i)
        (measurableSet_singleton false) (by decide) (by decide)
    · simp only [↓reduceIte]
      exact bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) (p₁ i)
        (measurableSet_singleton true) (by decide) (by decide)
  have hnull_ne_zero : prob.nullMeasure i' {b} ≠ 0 := by
    rw [hnull_sing]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, ENNReal.coe_eq_zero]
      intro h0
      have hv : (1 - (p₀ i : ℝ)) = 0 := by
        simpa [unitInterval.coe_symm_eq] using congrArg NNReal.toReal h0
      linarith [(hp₀ i).2]
    · simp only [↓reduceIte, ne_eq, ENNReal.coe_eq_zero]
      intro h0
      have hv : (p₀ i : ℝ) = 0 := by simpa using congrArg NNReal.toReal h0
      linarith [(hp₀ i).1]
  have hnull_ne_top : prob.nullMeasure i' {b} ≠ ⊤ := measure_ne_top _ _
  have hrn : (prob.anomMeasure i').rnDeriv (prob.nullMeasure i') b =
      prob.anomMeasure i' {b} / prob.nullMeasure i' {b} := by
    rw [← hlint, smul_eq_mul, mul_comm, ENNReal.mul_div_cancel_right hnull_ne_zero hnull_ne_top]
  change prob.llrFun i' b = _
  rw [AnomalyProblem.llrFun_def, MeasureTheory.llr_def]
  dsimp only
  rw [hrn, ENNReal.toReal_div, hanom_sing, hnull_sing]
  cases b <;> simp [unitInterval.coe_symm_eq]

end Helpers

/-! ### Erratum 1: Missing Slope Conditions in Theorem 5.1 `(35)`–`(36)` and `(38)`–`(39)` -/

section Erratum1

/-- Bundle of the four optimization-level counterexamples from `OptimizationSharp.lean` refuting
the unconditioned paper formulas `(35)`, `(36)`,
`(38)`, and `(39)` when the implicit slope
condition fails. -/
theorem erratum_1_optimization_counterexamples :
    (let I : Fin 3 → ℝ := fun i ↦ if i = 1 then 10 else 1
      let J : Fin 3 → ℝ := fun _ ↦ 1
      let A : Finset (Fin 3) := {0, 1}
      lowerObj (minAnomKL I A) (minNullKL J A) 2
        (xOpt 2 3 I J A 2 1, yOpt 2 3 I J A 2 1) <
        lowerObj (minAnomKL I A) (minNullKL J A) 2 (0, 1)) ∧
    (let I : Fin 2 → ℝ := fun _ ↦ 1
      let J : Fin 2 → ℝ := fun _ ↦ 10
      let A : Finset (Fin 2) := {0}
      lowerObj (minAnomKL I A) (minNullKL J A) 2
        (xOpt 1 2 I J A 2 (3 / 2), yOpt 1 2 I J A 2 (3 / 2)) <
        lowerObj (minAnomKL I A) (minNullKL J A) 2 (1 / 2, 1)) ∧
    (let I : Fin 3 → ℝ := fun _ ↦ 1
      let J : Fin 3 → ℝ := fun i ↦ if i = 2 then 10 else 1
      let A : Finset (Fin 3) := {0}
      upperObj (minAnomKL I A) (minNullKL J A) (2 / 3)
        (xOpt 0 1 I J A (2 / 3) 1, yOpt 0 1 I J A (2 / 3) 1) <
        upperObj (minAnomKL I A) (minNullKL J A) (2 / 3) (1, 0)) ∧
    (let I : Fin 2 → ℝ := fun _ ↦ 10
      let J : Fin 2 → ℝ := fun _ ↦ 1
      let A : Finset (Fin 2) := {0}
      upperObj (minAnomKL I A) (minNullKL J A) (1 / 2)
        (xOpt 0 1 I J A (1 / 2) (3 / 2), yOpt 0 1 I J A (1 / 2) (3 / 2)) <
        upperObj (minAnomKL I A) (minNullKL J A) (1 / 2) (1, 1 / 2)) :=
  ⟨lowerMax_counterexample_case34.2.2.2.2.2.2.2.2.2,
   lowerMax_counterexample_case35.2.2.2.2.2.2.2.2.2,
   upperMax_counterexample_case37a.2.2.2.2.2.2.2.2.2.2,
   upperMax_counterexample_case37b.2.2.2.2.2.2.2.2.2.2⟩

/-- Three-source Gaussian location problem (`M = 3, l = 2, u = 3`, `μ = (2, 4, 2)` giving
`I = J = (2, 8, 2)`) for the policy-level counterexample to Theorem 5.1 equation `(35)`. -/
noncomputable def slopeErratumLowerProblem : AnomalyProblem ℝ :=
  gaussianLocationProblem (M := 3) (l := 2) (u := 3) (by omega) (by omega) (fun h ↦ by omega)
    (fun i ↦ if i = 1 then 4 else 2) (fun i ↦ by dsimp; split_ifs <;> norm_num)

/-- Definitional unfolding of `slopeErratumLowerProblem`. -/
theorem slopeErratumLowerProblem_def :
    slopeErratumLowerProblem =
      gaussianLocationProblem (M := 3) (l := 2) (u := 3) (by omega) (by omega) (fun h ↦ by omega)
        (fun i ↦ if i = 1 then 4 else 2) (fun i ↦ by dsimp; split_ifs <;> norm_num) := by rfl

@[simp] theorem slopeErratumLowerProblem_M : slopeErratumLowerProblem.M = 3 := by rfl
@[simp] theorem slopeErratumLowerProblem_l : slopeErratumLowerProblem.l = 2 := by rfl
@[simp] theorem slopeErratumLowerProblem_u : slopeErratumLowerProblem.u = 3 := by rfl

@[simp]
theorem slopeErratumLowerProblem_anomKL (i : Fin slopeErratumLowerProblem.M) :
    slopeErratumLowerProblem.anomKL i = if i = 1 then 8 else 2 := by
  have h := gaussianLocationProblem_anomKL (M := 3) (l := 2) (u := 3) (by omega) (by omega)
    (fun h ↦ by omega) (fun j ↦ if j = 1 then (4 : ℝ) else 2)
    (fun j ↦ by dsimp; split_ifs <;> norm_num) i
  change slopeErratumLowerProblem.anomKL i = (if i = 1 then (4 : ℝ) else 2) ^ 2 / 2 at h
  rw [h]; split_ifs <;> norm_num

@[simp]
theorem slopeErratumLowerProblem_nullKL (i : Fin slopeErratumLowerProblem.M) :
    slopeErratumLowerProblem.nullKL i = if i = 1 then 8 else 2 := by
  have h := gaussianLocationProblem_nullKL (M := 3) (l := 2) (u := 3) (by omega) (by omega)
    (fun h ↦ by omega) (fun j ↦ if j = 1 then (4 : ℝ) else 2)
    (fun j ↦ by dsimp; split_ifs <;> norm_num) i
  change slopeErratumLowerProblem.nullKL i = (if i = 1 then (4 : ℝ) else 2) ^ 2 / 2 at h
  rw [h]; split_ifs <;> norm_num

/-- **Erratum 1 (policy-level counterexample to Theorem 5.1 equation `(35)`)**: on
`slopeErratumLowerProblem` (`M = 3, l = 2, u = 3`,
`I = J = (2, 8, 2)`) with `A = {0, 1}`, `r = 2`, `K = 1`, all printed hypotheses of `(35)` hold
(`|A| = l > 0`, `r > 1`, `z_A = 1 ≥ 1`, `K ≤ \hat{K}_A + z_A \check{K}_A`), while the slope
condition fails (`\hat{K}_A = 5/4 > 1 = \theta_A \check{K}_A`). The constant feasible rule
`R n _ = {2}` achieves `\mathcal{J}_A \sim |\log \beta|`, refuting both printed lower bounds in
`(35)` (which equal `(9 / 8) |\log \beta|`). -/
theorem erratum_1_policy_lower_eq_35 :
    let prob := slopeErratumLowerProblem
    let S := canonicalSpace prob
    let A : Finset (Fin prob.M) := {0, 1}
    prob.l < prob.u ∧ A ∈ prob.admissibleSets ∧ A.card = prob.l ∧ 0 < prob.l ∧
      1 ≤ klRatio prob.anomKL prob.nullKL A / ((2 : ℝ) - 1) ∧
      (1 : ℝ) ≤ anomBudget prob.anomKL A +
        (klRatio prob.anomKL prob.nullKL A / ((2 : ℝ) - 1)) * nullBudget prob.nullKL A ∧
      klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A < anomBudget prob.anomKL A ∧
      (∀ᶠ p in asympFilter 2, optimalExpectedTimeENNReal prob S A p.1 p.2 1 < ⊤) ∧
      AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
        (fun p ↦ |Real.log p.2|) (asympFilter 2) ∧
      ¬ AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
        (fun p ↦ |Real.log p.2| /
          (yOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 * minNullKL prob.nullKL A))
        (asympFilter 2) ∧
      ¬ AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
        (fun p ↦ |Real.log p.1| /
          (xOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 * minAnomKL prob.anomKL A +
           yOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 * minNullKL prob.nullKL A))
        (asympFilter 2) := by
  intro prob S A
  have hM : prob.M = 3 := slopeErratumLowerProblem_M
  have hl : prob.l = 2 := slopeErratumLowerProblem_l
  have hu : prob.u = 3 := slopeErratumLowerProblem_u
  have hAcard : A.card = 2 := by decide
  have hA : A ∈ prob.admissibleSets := by
    rw [AnomalyProblem.mem_admissibleSets_iff, hl, hu, hAcard]; omega
  have hAc : Aᶜ = ({2} : Finset (Fin prob.M)) := by decide
  have hIa : minAnomKL prob.anomKL A = 2 := by
    rw [minAnomKL_of_nonempty _ _ (by decide)]
    refine le_antisymm ?_ (Finset.le_inf' (by decide) _ fun i _ ↦ by
      rw [slopeErratumLowerProblem_anomKL]; split_ifs <;> norm_num)
    exact (Finset.inf'_le prob.anomKL (by decide : (0 : Fin prob.M) ∈ A)).trans
      (by rw [slopeErratumLowerProblem_anomKL]; norm_num [hM])
  have hJa : minNullKL prob.nullKL A = 2 := by
    rw [minNullKL_def, minAnomKL_of_nonempty _ _ (by decide)]
    refine le_antisymm ?_ (Finset.le_inf' (by decide) _ fun i _ ↦ by
      rw [slopeErratumLowerProblem_nullKL]; split_ifs <;> norm_num)
    exact (Finset.inf'_le prob.nullKL (by decide : (2 : Fin prob.M) ∈ Aᶜ)).trans
      (by rw [slopeErratumLowerProblem_nullKL]; norm_num [hM])
  have hθ : klRatio prob.anomKL prob.nullKL A = 1 := by
    rw [klRatio_def, hIa, hJa, div_self (by norm_num)]
  have hKa : anomBudget prob.anomKL A = 5 / 4 := by
    rw [anomBudget_def, hIa, Finset.sum_pair (by decide : (0 : Fin prob.M) ≠ 1)]
    norm_num [prob]
  have hKc : nullBudget prob.nullKL A = 1 := by
    rw [nullBudget_def, anomBudget_def, ← minNullKL_def, hJa, hAc, Finset.sum_singleton]
    norm_num [prob]
  have hz : 1 ≤ klRatio prob.anomKL prob.nullKL A / ((2 : ℝ) - 1) := by rw [hθ]; norm_num
  have hKbd : (1 : ℝ) ≤ anomBudget prob.anomKL A +
      (klRatio prob.anomKL prob.nullKL A / ((2 : ℝ) - 1)) * nullBudget prob.nullKL A := by
    rw [hKa, hKc, hθ]; norm_num
  have hslope_fail :
      klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A < anomBudget prob.anomKL A := by
    rw [hKa, hKc, hθ]; norm_num
  have hx_paper : xOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 = 4 / 9 := by
    rw [hl, hu, xOpt_eq_of_card_eq_l_gt_le (by omega) hAcard (by omega) (by norm_num) (Or.inl hz),
      hKa, hKc, hθ]
    norm_num
  have hy_paper : yOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 = 4 / 9 := by
    rw [hl, hu, yOpt_eq_of_card_eq_l_gt_le (by omega) hAcard (by omega) (by norm_num) (Or.inl hz),
      hKa, hKc, hθ]
    norm_num
  have hx_sharp : xOptSharp prob.l prob.u prob.anomKL prob.nullKL A 2 1 = 0 := by
    rw [hl, hu, xOptSharp_def, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hAcard h),
      ite_eq_right_iff.mpr (by norm_num), lowerMaxPair_def, hKa, hKc, hIa, hJa]
    simp only [show ¬ ((2 : ℝ) ≤ 1) by norm_num, ↓reduceIte,
      show ¬ ((5 / 4 : ℝ) ≤ (2 / 2 : ℝ) * 1) by norm_num, upperSlopePair_def]
    norm_num
  have hy_sharp : yOptSharp prob.l prob.u prob.anomKL prob.nullKL A 2 1 = 1 := by
    rw [hl, hu, yOptSharp_def, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hAcard h),
      ite_eq_right_iff.mpr (by norm_num), lowerMaxPair_def, hKa, hKc, hIa, hJa]
    simp only [show ¬ ((2 : ℝ) ≤ 1) by norm_num, ↓reduceIte,
      show ¬ ((5 / 4 : ℝ) ≤ (2 / 2 : ℝ) * 1) by norm_num, upperSlopePair_def]
    norm_num
  have hden_sharp : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A 2 1 = 1 := by
    rw [asympDenomSharp_def, hx_sharp, hy_sharp, hl, hu, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hAcard h),
      ite_eq_right_iff.mpr (by norm_num), hIa, hJa]
    norm_num
  have hcStar : ∀ i : Fin prob.M,
      cStarSharp prob.l prob.u prob.anomKL prob.nullKL A 2 1 i = if i = 2 then 1 else 0 := by
    intro i
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp [Fin.ext_iff, hM]
    rcases hcases with rfl | rfl | rfl
    · rw [cStarSharp_of_mem _ _ _ _ (by decide : (0 : Fin prob.M) ∈ A), hx_sharp]; norm_num [hM]
    · rw [cStarSharp_of_mem _ _ _ _ (by decide : (1 : Fin prob.M) ∈ A), hx_sharp]; norm_num [hM]
    · rw [cStarSharp_of_notMem _ _ _ _ (by decide : (2 : Fin prob.M) ∉ A), hy_sharp, hJa]
      norm_num [prob]
  let B : ℕ → Finset (Fin prob.M) := fun _ ↦ ({2} : Finset (Fin prob.M))
  let R : ℕ → CanonicalOmega ℝ prob.M → Finset (Fin prob.M) := fun n _ ↦ B n
  have hR : IsSamplingRule prob S R := isSamplingRule_deterministic prob S B
  have hsamp : ∀ᶠ p in asympRateFilter prob.l prob.u 2,
      SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) 1 :=
    Eventually.of_forall fun p ↦
      satisfiesSamplingConstraint_deterministic prob S B
        (isStoppingRule_paperStoppingRule prob S hR p.1 p.2) (fun _ ↦ by simp [B])
  have hsum : ∀ i : Fin prob.M,
      0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A 2 1 i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A 2 1 i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) := by
    intro i hi ρ hρ
    rw [hcStar i] at hi hρ
    have hi2 : i = 2 := by by_contra hne; simp [hne] at hi
    subst hi2
    simp only [↓reduceIte] at hρ
    refine summable_sampleFreq_lt_of_eventually_ge prob S
      (eventually_atTop.mpr ⟨1, fun n hn ω ↦ ?_⟩)
    rw [sampleFreq_const_mem (by decide : (2 : Fin prob.M) ∈ ({2} : Finset (Fin prob.M))) hn ω]
    exact hρ.2.le
  have hne_lu : prob.l ≠ prob.u := by omega
  have hfin : ∀ᶠ p in asympFilter 2, optimalExpectedTimeENNReal prob S A p.1 p.2 1 < ⊤ := by
    simpa [asympRateFilter_of_ne hne_lu] using
      optimalExpectedTimeENNReal_finite_of_summable prob S hR hA (by norm_num) one_pos hsamp hsum
  have heq_opt : AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
      (fun p ↦ |Real.log p.2|) (asympFilter 2) := by
    have h0 := optimalExpectedTime_asympEq_of_summable prob S hR hA (by norm_num) one_pos hsamp hsum
    rw [asympRateFilter_of_ne hne_lu] at h0
    have hfun : (fun p : ℝ × ℝ ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A 2 1) =
        fun p ↦ |Real.log p.2| := by
      ext p
      rw [asympNumer_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_lu), hden_sharp, div_one]
    rwa [hfun] at h0
  have : (asympFilter 2).NeBot := neBot_asympFilter (by norm_num)
  have hnot_b : ¬ AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
      (fun p ↦ |Real.log p.2| /
        (yOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 * minNullKL prob.nullKL A))
      (asympFilter 2) := by
    have hrew : (fun p : ℝ × ℝ ↦ |Real.log p.2| /
        (yOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 * minNullKL prob.nullKL A)) =
        fun p ↦ (9 / 8 : ℝ) * |Real.log p.2| := by
      ext p; rw [hy_paper, hJa]; ring
    rw [hrew]
    exact not_asympGe_of_asympEq_mul_lt one_pos (by norm_num) eventually_abs_log_snd_pos
      (by simpa [one_mul] using heq_opt)
  have hnot_a : ¬ AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
      (fun p ↦ |Real.log p.1| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 * minAnomKL prob.anomKL A +
         yOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 * minNullKL prob.nullKL A))
      (asympFilter 2) := by
    intro hge
    have hpaper_eq : AsympEq
        (fun p : ℝ × ℝ ↦ |Real.log p.1| /
          (xOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 * minAnomKL prob.anomKL A +
           yOpt prob.l prob.u prob.anomKL prob.nullKL A 2 1 * minNullKL prob.nullKL A))
        (fun p : ℝ × ℝ ↦ (9 / 8 : ℝ) * |Real.log p.2|) (asympFilter 2) := by
      have h1 := asympEq_abs_log_fst_mul_snd' (r := 2) (by norm_num)
      rw [asympEq_def] at h1 ⊢
      refine h1.congr' (Eventually.of_forall fun p ↦ ?_)
      dsimp only; rw [hx_paper, hy_paper, hIa, hJa]; ring
    have hge_b : AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
        (fun p ↦ (9 / 8 : ℝ) * |Real.log p.2|) (asympFilter 2) :=
      hge.trans (hpaper_eq.asympGe (Eventually.of_forall fun p ↦ by positivity))
        (Eventually.of_forall fun p ↦ by positivity)
    exact not_asympGe_of_asympEq_mul_lt one_pos (by norm_num) eventually_abs_log_snd_pos
      (by simpa [one_mul] using heq_opt) hge_b
  exact ⟨by omega, hA, by omega, by omega, hz, hKbd, hslope_fail, hfin, heq_opt, hnot_b, hnot_a⟩

/-- Three-source Gaussian location problem (`M = 3, l = 0, u = 1`, `μ = (2, 2, 4)` giving
`I = J = (2, 2, 8)`) for the policy-level counterexample to Theorem 5.1 equation `(38)`. -/
noncomputable def slopeErratumUpperProblem : AnomalyProblem ℝ :=
  gaussianLocationProblem (M := 3) (l := 0) (u := 1) (by omega) (by omega) (fun h ↦ by omega)
    (fun i ↦ if i = 2 then 4 else 2) (fun i ↦ by dsimp; split_ifs <;> norm_num)

/-- Definitional unfolding of `slopeErratumUpperProblem`. -/
theorem slopeErratumUpperProblem_def :
    slopeErratumUpperProblem =
      gaussianLocationProblem (M := 3) (l := 0) (u := 1) (by omega) (by omega) (fun h ↦ by omega)
        (fun i ↦ if i = 2 then 4 else 2) (fun i ↦ by dsimp; split_ifs <;> norm_num) := by rfl

@[simp] theorem slopeErratumUpperProblem_M : slopeErratumUpperProblem.M = 3 := by rfl
@[simp] theorem slopeErratumUpperProblem_l : slopeErratumUpperProblem.l = 0 := by rfl
@[simp] theorem slopeErratumUpperProblem_u : slopeErratumUpperProblem.u = 1 := by rfl

@[simp]
theorem slopeErratumUpperProblem_anomKL (i : Fin slopeErratumUpperProblem.M) :
    slopeErratumUpperProblem.anomKL i = if i = 2 then 8 else 2 := by
  have h := gaussianLocationProblem_anomKL (M := 3) (l := 0) (u := 1) (by omega) (by omega)
    (fun h ↦ by omega) (fun j ↦ if j = 2 then (4 : ℝ) else 2)
    (fun j ↦ by dsimp; split_ifs <;> norm_num) i
  change slopeErratumUpperProblem.anomKL i = (if i = 2 then (4 : ℝ) else 2) ^ 2 / 2 at h
  rw [h]; split_ifs <;> norm_num

@[simp]
theorem slopeErratumUpperProblem_nullKL (i : Fin slopeErratumUpperProblem.M) :
    slopeErratumUpperProblem.nullKL i = if i = 2 then 8 else 2 := by
  have h := gaussianLocationProblem_nullKL (M := 3) (l := 0) (u := 1) (by omega) (by omega)
    (fun h ↦ by omega) (fun j ↦ if j = 2 then (4 : ℝ) else 2)
    (fun j ↦ by dsimp; split_ifs <;> norm_num) i
  change slopeErratumUpperProblem.nullKL i = (if i = 2 then (4 : ℝ) else 2) ^ 2 / 2 at h
  rw [h]; split_ifs <;> norm_num

/-- **Erratum 1 (policy-level counterexample to Theorem 5.1 equation `(38)`)**: on
`slopeErratumUpperProblem` (`M = 3, l = 0, u = 1`,
`I = J = (2, 2, 8)`) with `A = {0}`, `r = 2 / 3`, `K = 1`, all printed hypotheses of `(38)` hold
(`|A| = u < M`, `0 < r < 1`, `w_A = 2 ≥ 1`, `K ≤ \check{K}_A + w_A \hat{K}_A`), while the slope
condition fails (`\hat{K}_A = 1 < 5 / 4 = \theta_A \check{K}_A`). The constant feasible rule
`R n _ = {0}` achieves `\mathcal{J}_A \sim (1 / 2) |\log \beta|`, refuting both printed lower
bounds in `(38)` (which equal `(13 / 24) |\log \beta|`). -/
theorem erratum_1_policy_upper_eq_38 :
    let prob := slopeErratumUpperProblem
    let S := canonicalSpace prob
    let A : Finset (Fin prob.M) := {0}
    let r : ℝ := 2 / 3
    prob.l < prob.u ∧ A ∈ prob.admissibleSets ∧ A.card = prob.u ∧ prob.u < prob.M ∧
      1 ≤ (1 / klRatio prob.anomKL prob.nullKL A) / (1 / r - 1) ∧
      (1 : ℝ) ≤ nullBudget prob.nullKL A +
        ((1 / klRatio prob.anomKL prob.nullKL A) / (1 / r - 1)) * anomBudget prob.anomKL A ∧
      anomBudget prob.anomKL A < klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A ∧
      (∀ᶠ p in asympFilter r, optimalExpectedTimeENNReal prob S A p.1 p.2 1 < ⊤) ∧
      AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
        (fun p ↦ (1 / 2 : ℝ) * |Real.log p.2|) (asympFilter r) ∧
      ¬ AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
        (fun p ↦ |Real.log p.2| /
          (xOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 * minAnomKL prob.anomKL A +
           yOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 * minNullKL prob.nullKL A))
        (asympFilter r) ∧
      ¬ AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
        (fun p ↦ |Real.log p.1| /
          (xOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 * minAnomKL prob.anomKL A))
        (asympFilter r) := by
  intro prob S A r
  have hl : prob.l = 0 := slopeErratumUpperProblem_l
  have hu : prob.u = 1 := slopeErratumUpperProblem_u
  have hM : prob.M = 3 := slopeErratumUpperProblem_M
  have hAcard : A.card = 1 := by decide
  have hA : A ∈ prob.admissibleSets := by
    rw [AnomalyProblem.mem_admissibleSets_iff, hl, hu, hAcard]; omega
  have hAc : Aᶜ = ({1, 2} : Finset (Fin prob.M)) := by decide
  have hIa : minAnomKL prob.anomKL A = 2 := by
    rw [minAnomKL_of_nonempty _ _ (by decide), Finset.inf'_singleton]; norm_num [prob]
  have hJa : minNullKL prob.nullKL A = 2 := by
    rw [minNullKL_def, minAnomKL_of_nonempty _ _ (by decide)]
    refine le_antisymm ?_ (Finset.le_inf' (by decide) _ fun i _ ↦ by
      rw [slopeErratumUpperProblem_nullKL]; split_ifs <;> norm_num)
    exact (Finset.inf'_le prob.nullKL (by decide : (1 : Fin prob.M) ∈ Aᶜ)).trans
      (by rw [slopeErratumUpperProblem_nullKL]; norm_num [hM])
  have hθ : klRatio prob.anomKL prob.nullKL A = 1 := by
    rw [klRatio_def, hIa, hJa, div_self (by norm_num)]
  have hKa : anomBudget prob.anomKL A = 1 := by
    rw [anomBudget_def, hIa, Finset.sum_singleton]; norm_num [prob]
  have hKc : nullBudget prob.nullKL A = 5 / 4 := by
    rw [nullBudget_def, anomBudget_def, ← minNullKL_def, hJa, hAc,
      Finset.sum_pair (by decide : (1 : Fin prob.M) ≠ 2)]
    norm_num [prob]
  have hw : 1 ≤ (1 / klRatio prob.anomKL prob.nullKL A) / (1 / r - 1) := by
    rw [hθ]; norm_num [r]
  have hKbd : (1 : ℝ) ≤ nullBudget prob.nullKL A +
      ((1 / klRatio prob.anomKL prob.nullKL A) / (1 / r - 1)) * anomBudget prob.anomKL A := by
    rw [hKa, hKc, hθ]; norm_num [r]
  have hslope_fail :
      anomBudget prob.anomKL A < klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A := by
    rw [hKa, hKc, hθ]; norm_num
  have hx_paper : xOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 = 8 / 13 := by
    rw [hl, hu, xOpt_eq_of_card_eq_u_lt_ge (by omega) hAcard (by omega) (by norm_num [r])
      (Or.inl hw), hKa, hKc, hθ]
    norm_num [r]
  have hy_paper : yOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 = 4 / 13 := by
    rw [hl, hu, yOpt_eq_of_card_eq_u_lt_ge (by omega) hAcard (by omega) (by norm_num [r])
      (Or.inl hw), hKa, hKc, hθ]
    norm_num [r]
  have hnot_ur : ¬ (1 = prob.M ∨ 1 ≤ r) := by
    rintro (h | h)
    · omega
    · norm_num [r] at h
  have hx_sharp : xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r 1 = 1 := by
    rw [hl, hu, xOptSharp_def, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd hAcard h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_ur), upperMaxPair_def, lowerMaxPair_def,
      hKa, hKc, hIa, hJa]
    simp only [show ¬ ((1 : ℝ) / r ≤ 1) by norm_num [r], ↓reduceIte,
      show ¬ ((5 / 4 : ℝ) ≤ (2 / 2 : ℝ) * 1) by norm_num, upperSlopePair_def]
    norm_num [r]
  have hy_sharp : yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r 1 = 0 := by
    rw [hl, hu, yOptSharp_def, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd hAcard h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_ur), upperMaxPair_def, lowerMaxPair_def,
      hKa, hKc, hIa, hJa]
    simp only [show ¬ ((1 : ℝ) / r ≤ 1) by norm_num [r], ↓reduceIte,
      show ¬ ((5 / 4 : ℝ) ≤ (2 / 2 : ℝ) * 1) by norm_num, upperSlopePair_def]
    norm_num [r]
  have hden_sharp : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r 1 = 2 := by
    rw [asympDenomSharp_def, hx_sharp, hy_sharp, hl, hu, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd hAcard h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_ur), hIa, hJa]
    norm_num
  have hcStar : ∀ i : Fin prob.M,
      cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r 1 i = if i = 0 then 1 else 0 := by
    intro i
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp [Fin.ext_iff, hM]
    rcases hcases with rfl | rfl | rfl
    · rw [cStarSharp_of_mem _ _ _ _ (by decide : (0 : Fin prob.M) ∈ A), hx_sharp, hIa]
      norm_num [prob]
    · rw [cStarSharp_of_notMem _ _ _ _ (by decide : (1 : Fin prob.M) ∉ A), hy_sharp]; norm_num [hM]
    · rw [cStarSharp_of_notMem _ _ _ _ (by decide : (2 : Fin prob.M) ∉ A), hy_sharp]; norm_num [hM]
  let B : ℕ → Finset (Fin prob.M) := fun _ ↦ ({0} : Finset (Fin prob.M))
  let R : ℕ → CanonicalOmega ℝ prob.M → Finset (Fin prob.M) := fun n _ ↦ B n
  have hR : IsSamplingRule prob S R := isSamplingRule_deterministic prob S B
  have hsamp : ∀ᶠ p in asympRateFilter prob.l prob.u r,
      SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) 1 :=
    Eventually.of_forall fun p ↦
      satisfiesSamplingConstraint_deterministic prob S B
        (isStoppingRule_paperStoppingRule prob S hR p.1 p.2) (fun _ ↦ by simp [B])
  have hsum : ∀ i : Fin prob.M,
      0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r 1 i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r 1 i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) := by
    intro i hi ρ hρ
    rw [hcStar i] at hi hρ
    have hi0 : i = 0 := by by_contra hne; simp [hne] at hi
    subst hi0
    simp only [↓reduceIte] at hρ
    refine summable_sampleFreq_lt_of_eventually_ge prob S
      (eventually_atTop.mpr ⟨1, fun n hn ω ↦ ?_⟩)
    rw [sampleFreq_const_mem (by decide : (0 : Fin prob.M) ∈ ({0} : Finset (Fin prob.M))) hn ω]
    exact hρ.2.le
  have hne_lu : prob.l ≠ prob.u := by omega
  have hfin : ∀ᶠ p in asympFilter r, optimalExpectedTimeENNReal prob S A p.1 p.2 1 < ⊤ := by
    simpa [asympRateFilter_of_ne hne_lu] using
      optimalExpectedTimeENNReal_finite_of_summable prob S hR hA (by norm_num [r]) one_pos
        hsamp hsum
  have heq_opt : AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
      (fun p ↦ (1 / 2 : ℝ) * |Real.log p.2|) (asympFilter r) := by
    have h0 := optimalExpectedTime_asympEq_of_summable prob S hR hA (by norm_num [r]) one_pos
      hsamp hsum
    rw [asympRateFilter_of_ne hne_lu] at h0
    have hfun : (fun p : ℝ × ℝ ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r 1) =
        fun p ↦ (1 / 2 : ℝ) * |Real.log p.2| := by
      ext p; rw [asympNumer_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_lu), hden_sharp]; ring
    rwa [hfun] at h0
  have : (asympFilter r).NeBot := neBot_asympFilter (by norm_num [r])
  have hnot_b : ¬ AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
      (fun p ↦ |Real.log p.2| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 * minAnomKL prob.anomKL A +
         yOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 * minNullKL prob.nullKL A))
      (asympFilter r) := by
    have hrew : (fun p : ℝ × ℝ ↦ |Real.log p.2| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 * minAnomKL prob.anomKL A +
         yOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 * minNullKL prob.nullKL A)) =
        fun p ↦ (13 / 24 : ℝ) * |Real.log p.2| := by
      ext p; rw [hx_paper, hy_paper, hIa, hJa]; ring
    rw [hrew]
    exact not_asympGe_of_asympEq_mul_lt (by norm_num) (by norm_num)
      eventually_abs_log_snd_pos heq_opt
  have hnot_a : ¬ AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
      (fun p ↦ |Real.log p.1| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 * minAnomKL prob.anomKL A))
      (asympFilter r) := by
    intro hge
    have hpaper_eq : AsympEq
        (fun p : ℝ × ℝ ↦ |Real.log p.1| /
          (xOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 * minAnomKL prob.anomKL A))
        (fun p : ℝ × ℝ ↦ (13 / 24 : ℝ) * |Real.log p.2|) (asympFilter r) := by
      have h1 := asympEq_abs_log_fst_mul_snd' (r := r) (by norm_num [r])
      rw [asympEq_def] at h1 ⊢
      refine h1.congr' (Eventually.of_forall fun p ↦ ?_)
      dsimp only; rw [hx_paper, hIa]; dsimp only [r]; ring
    have hge_b : AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 1)
        (fun p ↦ (13 / 24 : ℝ) * |Real.log p.2|) (asympFilter r) :=
      hge.trans (hpaper_eq.asympGe (Eventually.of_forall fun p ↦ by positivity))
        (Eventually.of_forall fun p ↦ by positivity)
    exact not_asympGe_of_asympEq_mul_lt (by norm_num) (by norm_num) eventually_abs_log_snd_pos
      heq_opt hge_b
  exact ⟨by omega, hA, by omega, by omega, hw, hKbd, hslope_fail, hfin, heq_opt, hnot_b, hnot_a⟩

end Erratum1

/-! ### Erratum 2: Lemma C.1 and Lemma C.2(iii) -/

section Erratum2

/-- Two-source Bernoulli problem (`M = 2, l = 0, u = 1`, `p₀ = 1/100`, `p₁ = 1/2`) refuting the
printed `\phi(\alpha \wedge \beta)` lower bound in Lemma C.1 and
Lemma C.2(iii) when `l < u` and `α ≠ β`. -/
noncomputable def lemmaC1ErratumProblem : AnomalyProblem Bool :=
  bernoulliProblem (M := 2) (l := 0) (u := 1) (by omega) (by omega) (fun h ↦ by omega)
    (fun _ ↦ ⟨1 / 100, by norm_num, by norm_num⟩)
    (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)
    (fun _ ↦ by constructor <;> norm_num)
    (fun _ ↦ by constructor <;> norm_num)
    (fun _ h ↦ by have := congrArg Subtype.val h; norm_num at this)

/-- Definitional unfolding of `lemmaC1ErratumProblem`. -/
theorem lemmaC1ErratumProblem_def :
    lemmaC1ErratumProblem =
      bernoulliProblem (M := 2) (l := 0) (u := 1) (by omega) (by omega) (fun h ↦ by omega)
        (fun _ ↦ ⟨1 / 100, by norm_num, by norm_num⟩)
        (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)
        (fun _ ↦ by constructor <;> norm_num)
        (fun _ ↦ by constructor <;> norm_num)
        (fun _ h ↦ by have := congrArg Subtype.val h; norm_num at this) := by rfl

@[simp] theorem lemmaC1ErratumProblem_M : lemmaC1ErratumProblem.M = 2 := by rfl
@[simp] theorem lemmaC1ErratumProblem_l : lemmaC1ErratumProblem.l = 0 := by rfl
@[simp] theorem lemmaC1ErratumProblem_u : lemmaC1ErratumProblem.u = 1 := by rfl

private lemma err2_kl_sum_lt_binKLSym :
    lemmaC1ErratumProblem.anomKL 0 + lemmaC1ErratumProblem.nullKL 1 <
      binKLSym (min (1 / 50 : ℝ) (51 / 100)) := by
  have hI0 : lemmaC1ErratumProblem.anomKL 0 =
      (1 / 2 : ℝ) * Real.log 50 + (1 / 2 : ℝ) * Real.log (50 / 99) := by
    have h := bernoulliProblem_anomKL_eq (M := 2) (l := 0) (u := 1) (by omega) (by omega)
      (fun h ↦ by omega) (fun _ ↦ ⟨1 / 100, by norm_num, by norm_num⟩)
      (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)
      (fun _ ↦ by constructor <;> norm_num) (fun _ ↦ by constructor <;> norm_num)
      (fun _ h ↦ by have := congrArg Subtype.val h; norm_num at this) 0
    change lemmaC1ErratumProblem.anomKL 0 = _ at h
    rw [h]; norm_num
  have hJ1 : lemmaC1ErratumProblem.nullKL 1 =
      (1 / 100 : ℝ) * Real.log (1 / 50) + (99 / 100 : ℝ) * Real.log (99 / 50) := by
    have h := bernoulliProblem_nullKL_eq (M := 2) (l := 0) (u := 1) (by omega) (by omega)
      (fun h ↦ by omega) (fun _ ↦ ⟨1 / 100, by norm_num, by norm_num⟩)
      (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)
      (fun _ ↦ by constructor <;> norm_num) (fun _ ↦ by constructor <;> norm_num)
      (fun _ h ↦ by have := congrArg Subtype.val h; norm_num at this) 1
    change lemmaC1ErratumProblem.nullKL 1 = _ at h
    rw [h]; norm_num
  have hsum_eq : lemmaC1ErratumProblem.anomKL 0 + lemmaC1ErratumProblem.nullKL 1 =
      (49 / 100 : ℝ) * Real.log 99 := by
    rw [hI0, hJ1]
    have hlog1 : Real.log (1 / 50 : ℝ) = -Real.log 50 := by rw [one_div, Real.log_inv]
    have hlog2 : Real.log (50 / 99 : ℝ) = -Real.log (99 / 50 : ℝ) := by
      rw [← Real.log_inv, inv_div]
    have hlog3 : Real.log (99 / 50 : ℝ) = Real.log 99 - Real.log 50 :=
      Real.log_div (by norm_num) (by norm_num)
    rw [hlog1, hlog2, hlog3]; ring
  have hmin : min (1 / 50 : ℝ) (51 / 100) = 1 / 50 := min_eq_left (by norm_num)
  have hsym_eq : binKLSym (min (1 / 50 : ℝ) (51 / 100)) = (96 / 100 : ℝ) * Real.log 49 := by
    rw [hmin, binKLSym_def, binKL_def]
    have h1 : (1 - (1 / 50 : ℝ)) / (1 / 50 : ℝ) = 49 := by norm_num
    have h2 : (1 / 50 : ℝ) / (1 - (1 / 50 : ℝ)) = (49 : ℝ)⁻¹ := by norm_num
    rw [h1, h2, Real.log_inv]; ring
  have hlog49_pos : 0 < Real.log 49 := Real.log_pos (by norm_num)
  have hpow : 2 * Real.log 99 < 3 * Real.log 49 := by
    have h99 : (99 : ℝ) ^ (2 : ℕ) < (49 : ℝ) ^ (3 : ℕ) := by norm_num
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) h99
  rw [hsum_eq, hsym_eq]; linarith

/-- **Erratum 2 (counterexample to Lemma C.1 `\eqref{info_ineq}` and Lemma C.2(iii)
`\eqref{take_exp_both}`)**: on `lemmaC1ErratumProblem` (`M = 2, l = 0, u = 1`, `p₀ = 1/100`,
`p₁ = 1/2`), with `A = {0}`, `C = {1}`, `α = 1/50`, `β = 51/100` (`α + β = 53/100 < 1`,
`|A| = u < M`, `C \ A ≠ ∅`, `A \ C ≠ ∅`), there exists a valid one-step policy `(R, T, Δ)`
satisfying `SatisfiesErrorConstraints` and `E_A[T] < ∞` whose expected LLR and weighted sample
count sum both strictly fall below `\phi(\alpha \wedge \beta)`. -/
theorem erratum_2_lemma_C1_and_C2_iii :
    let prob := lemmaC1ErratumProblem
    let S := canonicalSpace prob
    let A : Finset (Fin prob.M) := {0}
    let C : Finset (Fin prob.M) := {1}
    let α : ℝ := 1 / 50
    let β : ℝ := 51 / 100
    0 < α ∧ 0 < β ∧ α + β < 1 ∧
      A ∈ prob.admissibleSets ∧ C ∈ prob.admissibleSets ∧ C ≠ A ∧
      (C \ A).Nonempty ∧ (A \ C).Nonempty ∧ A.card = prob.u ∧ prob.u < prob.M ∧
      ∃ (R : ℕ → CanonicalOmega Bool prob.M → Finset (Fin prob.M))
        (hR : IsSamplingRule prob S R)
        (T : CanonicalOmega Bool prob.M → WithTop ℕ)
        (Δ : ℕ → CanonicalOmega Bool prob.M → Finset (Fin prob.M)),
        IsStoppingRule prob S R hR T ∧ IsDecisionRule prob S R Δ ∧
          SatisfiesErrorConstraints prob S T Δ α β ∧
          (S.meas A) {ω | T ω = ⊤} = 0 ∧
          ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤ ∧
          ∫ ω, stoppedValue (globalLLR prob S R A C) T ω ∂(S.meas A) < binKLSym (min α β) ∧
          prob.anomKL 0 * (∫⁻ ω, stoppedSampleCount R 0 T ω ∂(S.meas A)).toReal +
            prob.nullKL 1 * (∫⁻ ω, stoppedSampleCount R 1 T ω ∂(S.meas A)).toReal <
            binKLSym (min α β) := by
  intro prob S A C α β
  have hM : prob.M = 2 := lemmaC1ErratumProblem_M
  have hl : prob.l = 0 := lemmaC1ErratumProblem_l
  have hu : prob.u = 1 := lemmaC1ErratumProblem_u
  have hA : A ∈ prob.admissibleSets := by rw [AnomalyProblem.mem_admissibleSets_iff, hl, hu]; decide
  have hC : C ∈ prob.admissibleSets := by rw [AnomalyProblem.mem_admissibleSets_iff, hl, hu]; decide
  let R : ℕ → CanonicalOmega Bool prob.M → Finset (Fin prob.M) := fun _ _ ↦ Finset.univ
  have hR : IsSamplingRule prob S R := isSamplingRule_deterministic prob S (fun _ ↦ Finset.univ)
  let T : CanonicalOmega Bool prob.M → WithTop ℕ := fun _ ↦ (1 : WithTop ℕ)
  have hT_st : IsStoppingTime (samplingFiltration prob S R hR) T :=
    isStoppingTime_const (samplingFiltration prob S R hR) (1 : ℕ)
  have hT : IsStoppingRule prob S R hR T := ⟨hT_st, fun _ ↦ le_rfl⟩
  let Δ : ℕ → CanonicalOmega Bool prob.M → Finset (Fin prob.M) := fun n ω ↦
    if n = 0 then ∅
    else if S.obs 0 1 ω then {0}
    else if S.obs 1 1 ω then {1}
    else ∅
  have hobs_m : ∀ (n : ℕ) (i : Fin prob.M),
      Measurable[samplingSigma prob S R (n + 1)] (S.obs i 1) := by
    intro n i
    have h1 := measurable_samplingSigma_ite_obs prob S R (m := 0) (n := n + 1)
      (Nat.succ_le_succ (Nat.zero_le n)) i measurable_id false
    simpa [R] using h1
  have hΔ : IsDecisionRule prob S R Δ := by
    refine ⟨fun n ↦ ?_, fun n ω ↦ ?_⟩
    · cases n with
      | zero =>
        change Measurable[samplingSigma prob S R 0] (fun _ ↦ (∅ : Finset (Fin prob.M)))
        exact measurable_const
      | succ n =>
        let f : Bool × Bool → Finset (Fin prob.M) := fun p ↦
          if p.1 then {0} else if p.2 then {1} else ∅
        have hcomp : Δ (n + 1) = f ∘ fun ω ↦ (S.obs 0 1 ω, S.obs 1 1 ω) := by
          ext ω; simp [Δ, f]
        rw [hcomp]
        exact Measurable.of_discrete.comp ((hobs_m n 0).prodMk (hobs_m n 1))
    · rw [AnomalyProblem.mem_admissibleSets_iff, hl, hu]
      dsimp only [Δ]; split_ifs <;> decide
  have hobs_true : ∀ (D : Finset (Fin prob.M)), D ∈ prob.admissibleSets → ∀ i : Fin prob.M,
      (S.meas D).real {ω | S.obs i 1 ω = true} = if i ∈ D then 1 / 2 else 1 / 100 := by
    intro D hD i
    have hmap : (S.meas D).real {ω | S.obs i 1 ω = true} =
        ((S.meas D).map (S.obs i 1)).real {true} := by
      rw [Measure.real_def, Measure.real_def,
        Measure.map_apply (S.measurable_obs i 1) (measurableSet_singleton true)]
      rfl
    rw [hmap, S.law_obs D hD i 1]
    split_ifs
    · change (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩).real {true} = 1 / 2
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) _
        (measurableSet_singleton true) (by decide) (by decide)]
    · change (bernoulliMeasure true false ⟨1 / 100, by norm_num, by norm_num⟩).real {true} =
        1 / 100
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) _
        (measurableSet_singleton true) (by decide) (by decide)]
  have hobs_false : ∀ (D : Finset (Fin prob.M)), D ∈ prob.admissibleSets → ∀ i : Fin prob.M,
      (S.meas D).real {ω | S.obs i 1 ω = false} = if i ∈ D then 1 / 2 else 99 / 100 := by
    intro D hD i
    have hmap : (S.meas D).real {ω | S.obs i 1 ω = false} =
        ((S.meas D).map (S.obs i 1)).real {false} := by
      rw [Measure.real_def, Measure.real_def,
        Measure.map_apply (S.measurable_obs i 1) (measurableSet_singleton false)]
      rfl
    rw [hmap, S.law_obs D hD i 1]
    split_ifs
    · change (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩).real {false} = 1 / 2
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) _
        (measurableSet_singleton false) (by decide) (by decide)]
      norm_num
    · change (bernoulliMeasure true false ⟨1 / 100, by norm_num, by norm_num⟩).real {false} =
        99 / 100
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) _
        (measurableSet_singleton false) (by decide) (by decide)]
      norm_num
  have hΔT : ∀ ω, stoppedValue Δ T ω =
      if S.obs 0 1 ω then {0} else if S.obs 1 1 ω then {1} else ∅ := fun ω ↦ by
    change Δ (WithTop.untopA (1 : WithTop ℕ)) ω = _
    simp [Δ]
  have herr : SatisfiesErrorConstraints prob S T Δ α β := by
    intro D hD
    have : IsProbabilityMeasure (S.meas D) := S.isProb D hD
    have hDcard : D.card ≤ 1 := by
      have := ((AnomalyProblem.mem_admissibleSets_iff prob D).mp hD).2; omega
    have hcases : D = ∅ ∨ D = {0} ∨ D = {1} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hDcard with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp [Fin.ext_iff, hM]
        rcases hk2 with rfl | rfl
        · exact Or.inr (Or.inl hk)
        · exact Or.inr (Or.inr hk)
    rcases hcases with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · have hsub : {ω | T ω < ⊤ ∧ (stoppedValue Δ T ω \ ∅).Nonempty} ⊆
            {ω | S.obs 0 1 ω = true} ∪ {ω | S.obs 1 1 ω = true} := by
          rintro ω ⟨_, hne⟩; rw [hΔT ω] at hne
          by_cases h0 : S.obs 0 1 ω = true
          · exact Or.inl h0
          · by_cases h1 : S.obs 1 1 ω = true
            · exact Or.inr h1
            · simp [h0, h1] at hne
        calc (S.meas ∅).real {ω | T ω < ⊤ ∧ (stoppedValue Δ T ω \ ∅).Nonempty}
            ≤ (S.meas ∅).real ({ω | S.obs 0 1 ω = true} ∪ {ω | S.obs 1 1 ω = true}) :=
              measureReal_mono hsub
          _ ≤ (S.meas ∅).real {ω | S.obs 0 1 ω = true} +
              (S.meas ∅).real {ω | S.obs 1 1 ω = true} := measureReal_union_le _ _
          _ = α := by rw [hobs_true ∅ hD 0, hobs_true ∅ hD 1]; norm_num [α]
      · have hemp : {ω | T ω < ⊤ ∧ ((∅ : Finset (Fin prob.M)) \ stoppedValue Δ T ω).Nonempty} =
            ∅ := by ext ω; simp
        rw [hemp, measureReal_empty]; norm_num [β]
    · refine ⟨?_, ?_⟩
      · have hsub : {ω | T ω < ⊤ ∧ (stoppedValue Δ T ω \ {0}).Nonempty} ⊆
            {ω | S.obs 1 1 ω = true} := by
          rintro ω ⟨_, hne⟩; rw [hΔT ω] at hne
          by_cases h0 : S.obs 0 1 ω = true
          · simp [h0] at hne
          · by_cases h1 : S.obs 1 1 ω = true
            · exact h1
            · simp [h0, h1] at hne
        calc (S.meas {0}).real {ω | T ω < ⊤ ∧ (stoppedValue Δ T ω \ {0}).Nonempty}
            ≤ (S.meas {0}).real {ω | S.obs 1 1 ω = true} := measureReal_mono hsub
          _ ≤ α := by rw [hobs_true {0} hD 1]; norm_num [α, hM]
      · have hsub : {ω | T ω < ⊤ ∧ ({0} \ stoppedValue Δ T ω).Nonempty} ⊆
            {ω | S.obs 0 1 ω = false} := by
          rintro ω ⟨_, hne⟩; rw [hΔT ω] at hne
          cases h0 : S.obs 0 1 ω
          · exact h0
          · simp [h0] at hne
        calc (S.meas {0}).real {ω | T ω < ⊤ ∧ ({0} \ stoppedValue Δ T ω).Nonempty}
            ≤ (S.meas {0}).real {ω | S.obs 0 1 ω = false} := measureReal_mono hsub
          _ ≤ β := by rw [hobs_false {0} hD 0]; norm_num [β]
    · refine ⟨?_, ?_⟩
      · have hsub : {ω | T ω < ⊤ ∧ (stoppedValue Δ T ω \ {1}).Nonempty} ⊆
            {ω | S.obs 0 1 ω = true} := by
          rintro ω ⟨_, hne⟩; rw [hΔT ω] at hne
          by_cases h0 : S.obs 0 1 ω = true
          · exact h0
          · by_cases h1 : S.obs 1 1 ω = true
            · simp [h0, h1] at hne
            · simp [h0, h1] at hne
        calc (S.meas {1}).real {ω | T ω < ⊤ ∧ (stoppedValue Δ T ω \ {1}).Nonempty}
            ≤ (S.meas {1}).real {ω | S.obs 0 1 ω = true} := measureReal_mono hsub
          _ ≤ α := by rw [hobs_true {1} hD 0]; norm_num [α, hM]
      · have hsub : {ω | T ω < ⊤ ∧ ({1} \ stoppedValue Δ T ω).Nonempty} ⊆
            {ω | S.obs 0 1 ω = true} ∪ {ω | S.obs 1 1 ω = false} := by
          rintro ω ⟨_, hne⟩; rw [hΔT ω] at hne
          cases h0 : S.obs 0 1 ω
          · cases h1 : S.obs 1 1 ω
            · exact Or.inr h1
            · simp [h0, h1] at hne
          · exact Or.inl h0
        calc (S.meas {1}).real {ω | T ω < ⊤ ∧ ({1} \ stoppedValue Δ T ω).Nonempty}
            ≤ (S.meas {1}).real ({ω | S.obs 0 1 ω = true} ∪ {ω | S.obs 1 1 ω = false}) :=
              measureReal_mono hsub
          _ ≤ (S.meas {1}).real {ω | S.obs 0 1 ω = true} +
              (S.meas {1}).real {ω | S.obs 1 1 ω = false} := measureReal_union_le _ _
          _ = β := by rw [hobs_true {1} hD 0, hobs_false {1} hD 1]; norm_num [β, hM]
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hT_top : (S.meas A) {ω | T ω = ⊤} = 0 := by
    have hemp : {ω | T ω = ⊤} = ∅ := by ext ω; simp [T]
    rw [hemp, measure_empty]
  have hT_fin : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤ := by
    have h1 : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) = 1 := by
      simp only [T, lintegral_const, measure_univ, mul_one]
      exact ENat.toENNReal_one
    rw [h1]
    exact ENNReal.one_lt_top
  have hcnt : ∀ i : Fin prob.M,
      (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal = 1 := fun i ↦ by
    have hpt : ∀ ω, stoppedSampleCount R i T ω = 1 := fun ω ↦ by
      rw [stoppedSampleCount_of_ne_top R i (T := T) (ω := ω) (by simp [T])]
      change (sampleCount R i 1 ω : ℝ≥0∞) = 1
      rw [sampleCount_def]; simp [R]
    simp [hpt]
  have hglob : ∫ ω, stoppedValue (globalLLR prob S R A C) T ω ∂(S.meas A) =
      prob.anomKL 0 + prob.nullKL 1 := by
    rw [integral_stoppedValue_globalLLR_eq prob S hR hA C hT.1 hT_fin.ne]
    have h1 : A \ C = ({0} : Finset (Fin prob.M)) := by decide
    have h2 : C \ A = ({1} : Finset (Fin prob.M)) := by decide
    rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton, hcnt 0, hcnt 1, mul_one, mul_one]
  have hlt := err2_kl_sum_lt_binKLSym
  refine ⟨by norm_num [α], by norm_num [β], by norm_num [α, β], hA, hC, by decide, by decide,
    by decide, by rw [hu]; decide, by omega, R, hR, T, Δ, hT, hΔ, herr, hT_top, hT_fin, ?_, ?_⟩
  · rw [hglob]; exact hlt
  · rw [hcnt 0, hcnt 1, mul_one, mul_one]; exact hlt

end Erratum2

/-! ### Erratum 3: Printed Index Typo in Lemma A.2(iii) -/

section Erratum3

/-- Two-source Bernoulli problem (`M = 2, l = 0, u = 2`, source `0`: `1/10` vs `9/10`, source `1`:
`1/2` vs `1/3`) refuting the printed statement of Lemma A.2(iii) where the first
hypothesis has `\pi_j^R(n) < \rho_i` instead of `\pi_i^R(n) < \rho_i`. -/
noncomputable def lemmaA2ErratumProblem : AnomalyProblem Bool :=
  bernoulliProblem (M := 2) (l := 0) (u := 2) (by omega) (by omega) (fun h ↦ by omega)
    (fun i ↦
      if i = 0 then ⟨1 / 10, by norm_num, by norm_num⟩ else ⟨1 / 2, by norm_num, by norm_num⟩)
    (fun i ↦
      if i = 0 then ⟨9 / 10, by norm_num, by norm_num⟩ else ⟨1 / 3, by norm_num, by norm_num⟩)
    (fun i ↦ by fin_cases i <;> constructor <;> norm_num)
    (fun i ↦ by fin_cases i <;> constructor <;> norm_num)
    (fun i h ↦ by
      have hv := congrArg Subtype.val h
      fin_cases i <;> norm_num at hv)

/-- Definitional unfolding of `lemmaA2ErratumProblem`. -/
theorem lemmaA2ErratumProblem_def :
    lemmaA2ErratumProblem =
      bernoulliProblem (M := 2) (l := 0) (u := 2) (by omega) (by omega) (fun h ↦ by omega)
        (fun i ↦
          if i = 0 then ⟨1 / 10, by norm_num, by norm_num⟩ else ⟨1 / 2, by norm_num, by norm_num⟩)
        (fun i ↦
          if i = 0 then ⟨9 / 10, by norm_num, by norm_num⟩ else ⟨1 / 3, by norm_num, by norm_num⟩)
        (fun i ↦ by fin_cases i <;> constructor <;> norm_num)
        (fun i ↦ by fin_cases i <;> constructor <;> norm_num)
        (fun i h ↦ by
          have hv := congrArg Subtype.val h
          fin_cases i <;> norm_num at hv) := by rfl

@[simp] theorem lemmaA2ErratumProblem_M : lemmaA2ErratumProblem.M = 2 := by rfl
@[simp] theorem lemmaA2ErratumProblem_l : lemmaA2ErratumProblem.l = 0 := by rfl
@[simp] theorem lemmaA2ErratumProblem_u : lemmaA2ErratumProblem.u = 2 := by rfl

/-- **Erratum 3 (counterexample to printed Lemma A.2(iii))**: on
`lemmaA2ErratumProblem` with `A = {0}`, `i = 0 ∈ A`, `j = 1 ∉ A`, `ρᵢ = 1`, `ρⱼ = 1`, `ζ = 1/4`,
and constant sampling rule `R n _ = {1}` (never sampling `i = 0`), both printed hypotheses
`Summable (P_A(π_j^R(n) < ρᵢ))` and `Summable (P_A(π_j^R(n) < ρⱼ))` hold, yet
`P_A(Λ_{ij}^R(n) / n < ρᵢ Iᵢ + ρⱼ Jⱼ - ζ) = 1` for every `n ≥ 1`, which is not summable. -/
theorem erratum_3_lemma_A2_iii_typo :
    let prob := lemmaA2ErratumProblem
    let S := canonicalSpace prob
    let A : Finset (Fin prob.M) := {0}
    let i : Fin prob.M := 0
    let j : Fin prob.M := 1
    let R : ℕ → CanonicalOmega Bool prob.M → Finset (Fin prob.M) := fun _ _ ↦ {1}
    let ρᵢ : ℝ := 1
    let ρⱼ : ℝ := 1
    let ζ : ℝ := 1 / 4
    IsSamplingRule prob S R ∧ A ∈ prob.admissibleSets ∧ i ∈ A ∧ j ∉ A ∧
      0 < ζ ∧ ρᵢ ∈ Set.Icc (0 : ℝ) 1 ∧ ρⱼ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < ρᵢ + ρⱼ ∧
      Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρᵢ}) ∧
      Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρⱼ}) ∧
      ¬ Summable (fun n ↦ (S.meas A).real
          {ω | pairLLR prob S R i j n ω / (n : ℝ) <
            ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ}) := by
  intro prob S A i j R ρᵢ ρⱼ ζ
  have hl : prob.l = 0 := lemmaA2ErratumProblem_l
  have hu : prob.u = 2 := lemmaA2ErratumProblem_u
  have hR : IsSamplingRule prob S R := isSamplingRule_deterministic prob S (fun _ ↦ {1})
  have hA : A ∈ prob.admissibleSets := by rw [AnomalyProblem.mem_admissibleSets_iff, hl, hu]; decide
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hsum_j : Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < (1 : ℝ)}) := by
    refine summable_sampleFreq_lt_of_eventually_ge prob S
      (eventually_atTop.mpr ⟨1, fun n hn ω ↦ ?_⟩)
    rw [sampleFreq_const_mem (by decide : j ∈ ({1} : Finset (Fin prob.M))) hn ω]
  have hI0 : prob.anomKL 0 = (4 / 5 : ℝ) * Real.log 9 := by
    have h := bernoulliProblem_anomKL_eq (M := 2) (l := 0) (u := 2) (by omega) (by omega)
      (fun h ↦ by omega)
      (fun k ↦
        if k = 0 then ⟨1 / 10, by norm_num, by norm_num⟩ else ⟨1 / 2, by norm_num, by norm_num⟩)
      (fun k ↦
        if k = 0 then ⟨9 / 10, by norm_num, by norm_num⟩ else ⟨1 / 3, by norm_num, by norm_num⟩)
      (fun k ↦ by fin_cases k <;> constructor <;> norm_num)
      (fun k ↦ by fin_cases k <;> constructor <;> norm_num)
      (fun k h ↦ by have hv := congrArg Subtype.val h; fin_cases k <;> norm_num at hv) 0
    change prob.anomKL 0 = _ at h
    rw [h]
    have h1 : (9 / 10 : ℝ) / (1 / 10 : ℝ) = 9 := by norm_num
    have h2 : (1 - (9 / 10 : ℝ)) / (1 - (1 / 10 : ℝ)) = (9 : ℝ)⁻¹ := by norm_num
    simp only [↓reduceIte]
    rw [h1, h2, Real.log_inv]; ring
  have hneg_llr1 : ∀ b : Bool, -prob.llrFun 1 b ≤ Real.log (3 / 2) := by
    intro b
    have h := bernoulliProblem_llrFun_eq (M := 2) (l := 0) (u := 2) (by omega) (by omega)
      (fun h ↦ by omega)
      (fun k ↦
        if k = 0 then ⟨1 / 10, by norm_num, by norm_num⟩ else ⟨1 / 2, by norm_num, by norm_num⟩)
      (fun k ↦
        if k = 0 then ⟨9 / 10, by norm_num, by norm_num⟩ else ⟨1 / 3, by norm_num, by norm_num⟩)
      (fun k ↦ by fin_cases k <;> constructor <;> norm_num)
      (fun k ↦ by fin_cases k <;> constructor <;> norm_num)
      (fun k h ↦ by have hv := congrArg Subtype.val h; fin_cases k <;> norm_num at hv) 1 b
    change prob.llrFun 1 b = _ at h
    rw [h]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, h10]
      have hv : (1 - (1 / 3 : ℝ)) / (1 - (1 / 2 : ℝ)) = 4 / 3 := by norm_num
      rw [hv, ← Real.log_inv, inv_div]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · simp only [↓reduceIte, h10]
      have hv : (1 / 3 : ℝ) / (1 / 2 : ℝ) = 2 / 3 := by norm_num
      rw [hv, ← Real.log_inv, inv_div]
  have hgap : Real.log (3 / 2) < ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ := by
    have hJ1_pos : 0 < prob.nullKL j := prob.nullKL_pos j
    have hexp : Real.exp (5 / 4 : ℝ) < (864 : ℝ) := by
      have h1 : Real.exp (5 / 4 : ℝ) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
      have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h4 : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      linarith
    have hlog864 : (5 / 4 : ℝ) < Real.log 864 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    have h4 : (4 : ℝ) * Real.log 9 = Real.log ((9 : ℝ) ^ (4 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    have h5 : (5 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ (5 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    have hlog_eq : 4 * Real.log 9 - 5 * Real.log (3 / 2) = Real.log 864 := by
      rw [h4, h5, ← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hI0' : prob.anomKL i = (4 / 5 : ℝ) * Real.log 9 := hI0
    dsimp only [ρᵢ, ρⱼ, ζ]; linarith
  have hnot_sum : ¬ Summable (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω / (n : ℝ) < ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ}) := by
    intro hsum
    have hev_lt : ∀ᶠ n : ℕ in atTop,
        (S.meas A).real {ω | pairLLR prob S R i j n ω / (n : ℝ) <
          ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ} < 1 / 2 :=
      hsum.tendsto_atTop_zero.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hlt⟩ := ((eventually_ge_atTop 1).and hev_lt).exists
    have h01 : i ∉ ({1} : Finset (Fin prob.M)) := by decide
    have h11 : j ∈ ({1} : Finset (Fin prob.M)) := by decide
    have huniv : {ω | pairLLR prob S R i j n ω / (n : ℝ) <
        ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hloc0 : localLLR prob S R i n ω = 0 := by
        rw [localLLR_def]
        exact Finset.sum_eq_zero fun m _ ↦ by simp [R, h01]
      have hpair : pairLLR prob S R i j n ω =
          ∑ m ∈ Finset.Icc 1 n, (-prob.llrFun 1 (S.obs 1 m ω)) := by
        rw [pairLLR_def, hloc0, zero_sub, localLLR_def, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by simp [R, h11, j]
      have hle_sum : pairLLR prob S R i j n ω ≤ (n : ℝ) * Real.log (3 / 2) := by
        rw [hpair]
        calc ∑ m ∈ Finset.Icc 1 n, (-prob.llrFun 1 (S.obs 1 m ω))
            ≤ ∑ _m ∈ Finset.Icc 1 n, Real.log (3 / 2) :=
              Finset.sum_le_sum fun m _ ↦ hneg_llr1 (S.obs 1 m ω)
          _ = (n : ℝ) * Real.log (3 / 2) := by simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hdiv_le : pairLLR prob S R i j n ω / (n : ℝ) ≤ Real.log (3 / 2) := by
        rw [div_le_iff₀ hn_pos]; linarith
      exact hdiv_le.trans_lt hgap
    rw [huniv, probReal_univ] at hlt
    linarith
  exact ⟨hR, hA, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    hsum_j, hsum_j, hnot_sum⟩

end Erratum3

/-! ### Erratum 4: Section 5.8 Equation `(53)` Denominator `I / φ` vs. `I` -/

section Erratum4

private lemma Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext m; simp [Finset.mem_Icc]; omega

private lemma count_odd_Icc_ge (n : ℕ) :
    n / 2 ≤ ((Finset.Icc 1 n).filter (fun m ↦ m % 2 = 1)).card := by
  have h : (n + 1) / 2 ≤ ((Finset.Icc 1 n).filter (fun m ↦ m % 2 = 1)).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Icc_one_succ, Finset.filter_insert]
      split_ifs with hodd
      · rw [Finset.card_insert_of_notMem (by simp)]; omega
      · omega
  omega

private lemma count_even_Icc_ge (n : ℕ) :
    n / 2 ≤ ((Finset.Icc 1 n).filter (fun m ↦ m % 2 = 0)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ, Finset.filter_insert]
    split_ifs with heven
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega

private lemma summable_sampleFreq_of_count_ge_half {𝕊 Ω : Type*} [MeasurableSpace 𝕊]
    [MeasurableSpace Ω] (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} {A : Finset (Fin prob.M)} {i : Fin prob.M}
    (hcnt : ∀ n ω, n / 2 ≤ sampleCount R i n ω) {ρ : ℝ} (hρ : ρ < 1 / 2) :
    Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 / 2 - ρ))
  refine summable_sampleFreq_lt_of_eventually_ge prob S
    (eventually_atTop.mpr ⟨max N 2, fun n hn ω ↦ ?_⟩)
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv_ge : ((n : ℝ) - 1) / (2 * (n : ℝ)) ≤ sampleFreq R i n ω := by
    rw [sampleFreq_def]
    have h1 : n ≤ 2 * (n / 2) + 1 := by omega
    have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    have hle : ((n / 2 : ℕ) : ℝ) ≤ (sampleCount R i n ω : ℝ) := by exact_mod_cast hcnt n ω
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  have hgap_pos : 0 < 1 / 2 - ρ := sub_pos.mpr hρ
  have hN_lt : 1 / (1 / 2 - ρ) < (n : ℝ) := hN.trans_le (by exact_mod_cast hnN)
  have h1 : 1 < (n : ℝ) * (1 / 2 - ρ) := (div_lt_iff₀ hgap_pos).mp hN_lt
  have hρ_le : ρ ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  exact hρ_le.trans hdiv_ge

/-- **Erratum 4 (counterexample to Section 5.8 equation `(53)`)**: on
`heteroErratumProblem` (`M = 4` even, `l = 1 < 2 = M / 2 < 3 = u`, `r = 1`, `I = 1 / 2`,
`φ = 1 / 2`, `I / φ = 1`, `A = {0}`, `K = 2`), a period-2 deterministic schedule alternating
between `{1, 2}` and `{1, 3}` achieves the true sharp asymptotic rate
`\mathcal{J}_A \sim (|\log \alpha| / I) \max\{((\phi + 1) M / 2 - \ell) / K, 1\} = 2 |\log \alpha|`,
refuting the printed `(53)` formula with denominator `I / φ` (which equals `|\log \alpha|`). -/
theorem erratum_4_heterogeneous_eq_53 :
    let prob := heteroErratumProblem
    let S := canonicalSpace prob
    let A := prefixSet prob.M 1
    let I : ℝ := 1 / 2
    let φ : ℝ := 1 / 2
    let K : ℝ := 2
    Even prob.M ∧ prob.l < prob.M / 2 ∧ prob.M / 2 < prob.u ∧
      0 < φ ∧ φ ≤ 1 ∧ A ∈ prob.admissibleSets ∧ A.card = prob.l ∧
      (∀ i : Fin prob.M, prob.anomKL i = if i.val < prob.M / 2 then I else I / φ) ∧
      (∀ i : Fin prob.M, prob.nullKL i = if i.val < prob.M / 2 then I else I / φ) ∧
      AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
        (fun p ↦ (|Real.log p.1| / I) * max (((φ + 1) * (prob.M : ℝ) / 2 - (prob.l : ℝ)) / K) 1)
        (asympFilter 1) ∧
      ¬ AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
        (fun p ↦ (|Real.log p.1| / (I / φ)) *
          max (((φ + 1) * (prob.M : ℝ) / 2 - (prob.l : ℝ)) / K) 1)
        (asympFilter 1) := by
  intro prob S A I φ K
  have hM : prob.M = 4 := heteroErratumProblem_M
  have hl : prob.l = 1 := heteroErratumProblem_l
  have hu : prob.u = 3 := heteroErratumProblem_u
  obtain ⟨hA, _, hJa, _, _, _, hxS, hyS, _, _, _, _, hdenS, _⟩ :=
    heteroErratumProblem_prefix_card_one K
  have hyS1 : yOptSharp 1 3 prob.anomKL prob.nullKL A 1 K = 1 := by rw [hyS]; norm_num [K]
  have hdenS_eq : asympDenomSharp 1 3 prob.anomKL prob.nullKL A 1 K = 1 / 2 := by
    rw [hdenS]; norm_num [K]
  have hcStar : ∀ i : Fin prob.M,
      cStarSharp prob.l prob.u prob.anomKL prob.nullKL A 1 K i =
        if i = 0 then 0 else if i = 1 then 1 else 1 / 2 := by
    intro i
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp [Fin.ext_iff, hM]
    rw [hl, hu]
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [cStarSharp_of_mem _ _ _ _ (by simp [A, mem_prefixSet_iff]), hxS]; norm_num
    · rw [cStarSharp_of_notMem _ _ _ _ (by simp [A, mem_prefixSet_iff, hM]), hyS1, hJa]
      norm_num [prob, hM]
    · rw [cStarSharp_of_notMem _ _ _ _ (by simp [A, mem_prefixSet_iff, hM]), hyS1, hJa]
      norm_num [prob, hM]
    · rw [cStarSharp_of_notMem _ _ _ _ (by simp [A, mem_prefixSet_iff, hM]), hyS1, hJa]
      norm_num [prob, hM]
  let B : ℕ → Finset (Fin prob.M) := fun m ↦ if m % 2 = 1 then {1, 2} else {1, 3}
  let R : ℕ → CanonicalOmega ℝ prob.M → Finset (Fin prob.M) := fun n _ ↦ B n
  have hR : IsSamplingRule prob S R := isSamplingRule_deterministic prob S B
  have hBcard : ∀ n : ℕ, ((B (n + 1)).card : ℝ) ≤ K := fun n ↦ by
    dsimp only [B, K]
    split_ifs
    · have hc : ({1, 2} : Finset (Fin prob.M)).card = 2 := by decide
      rw [hc]; norm_num
    · have hc : ({1, 3} : Finset (Fin prob.M)).card = 2 := by decide
      rw [hc]; norm_num
  have hsamp : ∀ᶠ p in asympRateFilter prob.l prob.u 1,
      SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K :=
    Eventually.of_forall fun p ↦
      satisfiesSamplingConstraint_deterministic prob S B
        (isStoppingRule_paperStoppingRule prob S hR p.1 p.2) hBcard
  have hsum : ∀ i : Fin prob.M,
      0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A 1 K i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A 1 K i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) := by
    intro i hi ρ hρ
    rw [hcStar i] at hi hρ
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp [Fin.ext_iff, hM]
    rcases hcases with rfl | rfl | rfl | rfl
    · simp at hi
    · simp only [show (1 : Fin prob.M) ≠ 0 by decide, ↓reduceIte] at hρ
      refine summable_sampleFreq_lt_of_eventually_ge prob S
        (eventually_atTop.mpr ⟨1, fun n hn ω ↦ ?_⟩)
      have hcnt : sampleCount R 1 n ω = n := by
        rw [sampleCount_def]
        have h1 : ∀ m ∈ Finset.Icc 1 n, (if (1 : Fin prob.M) ∈ R m ω then (1 : ℕ) else 0) = 1 :=
          fun m _ ↦ by
            have hmem : (1 : Fin prob.M) ∈ B m := by dsimp only [B]; split_ifs <;> decide
            simp [R, hmem]
        rw [Finset.sum_congr rfl h1]; simp
      rw [sampleFreq_def, hcnt, div_self (by positivity)]
      exact hρ.2.le
    · simp only [show (2 : Fin prob.M) ≠ 0 by decide, show (2 : Fin prob.M) ≠ 1 by decide,
        ↓reduceIte] at hρ
      refine summable_sampleFreq_of_count_ge_half prob S (fun n ω ↦ ?_) hρ.2
      rw [sampleCount_def]
      have hcongr : ∑ m ∈ Finset.Icc 1 n, (if (2 : Fin prob.M) ∈ R m ω then (1 : ℕ) else 0) =
          ((Finset.Icc 1 n).filter (fun m ↦ m % 2 = 1)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [R, B]
        by_cases hm : m % 2 = 1
        · simp [hm]
        · simp [hm]
      rw [hcongr]; exact count_odd_Icc_ge n
    · simp only [show (3 : Fin prob.M) ≠ 0 by decide, show (3 : Fin prob.M) ≠ 1 by decide,
        ↓reduceIte] at hρ
      refine summable_sampleFreq_of_count_ge_half prob S (fun n ω ↦ ?_) hρ.2
      rw [sampleCount_def]
      have hcongr : ∑ m ∈ Finset.Icc 1 n, (if (3 : Fin prob.M) ∈ R m ω then (1 : ℕ) else 0) =
          ((Finset.Icc 1 n).filter (fun m ↦ m % 2 = 0)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [R, B]
        by_cases hm : m % 2 = 1
        · simp [hm]
        · have hm0 : m % 2 = 0 := by omega
          simp [hm0]
      rw [hcongr]; exact count_even_Icc_ge n
  have hne_lu : prob.l ≠ prob.u := by omega
  have heq_snd : AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ (2 : ℝ) * |Real.log p.2|) (asympFilter 1) := by
    have h0 := optimalExpectedTime_asympEq_of_summable prob S hR hA one_pos (by norm_num [K])
      hsamp hsum
    rw [asympRateFilter_of_ne hne_lu] at h0
    have hfun : (fun p : ℝ × ℝ ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A 1 K) =
        fun p ↦ (2 : ℝ) * |Real.log p.2| := by
      ext p
      rw [asympNumer_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_lu), hl, hu, hdenS_eq]
      ring
    rwa [hfun] at h0
  have hlog_eq : AsympEq (fun p : ℝ × ℝ ↦ |Real.log p.1|) (fun p : ℝ × ℝ ↦ |Real.log p.2|)
      (asympFilter 1) := by
    simpa [one_mul] using asympEq_abs_log_fst_mul_snd' (r := 1) one_pos
  have heq_fst : AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ (2 : ℝ) * |Real.log p.1|) (asympFilter 1) := by
    have hmul : AsympEq (fun p : ℝ × ℝ ↦ (2 : ℝ) * |Real.log p.2|)
        (fun p : ℝ × ℝ ↦ (2 : ℝ) * |Real.log p.1|) (asympFilter 1) := by
      have hsym := hlog_eq.symm
      rw [asympEq_def] at hsym ⊢
      refine hsym.congr' (Eventually.of_forall fun p ↦ ?_)
      dsimp only; rw [mul_div_mul_left _ _ (by norm_num)]
    exact heq_snd.trans hmul
  have htrue_fun : (fun p : ℝ × ℝ ↦
      (|Real.log p.1| / I) * max (((φ + 1) * (prob.M : ℝ) / 2 - (prob.l : ℝ)) / K) 1) =
      fun p ↦ (2 : ℝ) * |Real.log p.1| := by
    ext p; norm_num [prob, I, φ, K]; ring
  have hprinted_fun : (fun p : ℝ × ℝ ↦
      (|Real.log p.1| / (I / φ)) * max (((φ + 1) * (prob.M : ℝ) / 2 - (prob.l : ℝ)) / K) 1) =
      fun p ↦ (1 : ℝ) * |Real.log p.1| := by
    ext p; norm_num [prob, I, φ, K]
  have : (asympFilter 1).NeBot := neBot_asympFilter one_pos
  have hnot_printed : ¬ AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ (|Real.log p.1| / (I / φ)) *
        max (((φ + 1) * (prob.M : ℝ) / 2 - (prob.l : ℝ)) / K) 1)
      (asympFilter 1) := by
    rw [hprinted_fun]
    exact not_asympEq_of_asympEq_mul_ne (by norm_num) one_pos (by norm_num)
      eventually_abs_log_fst_pos heq_fst
  refine ⟨⟨2, hM⟩, by omega, by omega, by norm_num [φ], by norm_num [φ], hA,
    (card_prefixSet (by omega)).trans hl.symm, fun i ↦ ?_, fun i ↦ ?_, ?_, hnot_printed⟩
  · rw [heteroErratumProblem_anomKL]; norm_num [prob, I, φ]
  · rw [heteroErratumProblem_nullKL]; norm_num [prob, I, φ]
  · rw [htrue_fun]; exact heq_fst

end Erratum4

/-! ### Erratum 5: Section 6.2 Remark Reciprocal Formula for `\theta = I / J` -/

section Erratum5

/-- **Erratum 5 (general reciprocal identity)**: for every `M > 1`, `lam > 0, lam ≠ 1`, and
singleton `A` in `expRateProblem`, the formula printed in the Section 6.2 Remark
(`(-log lam + lam - 1) / (log lam + lam⁻¹ - 1)`) equals the reciprocal `(klRatio)⁻¹`. -/
theorem erratum_5_exp_remark_klRatio_inv {M : ℕ} (hM : 1 < M) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_ne : lam ≠ 1)
    {A : Finset (Fin (expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam
      hlam_pos hlam_ne).M)} (hcard : A.card = 1) :
    let prob := expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne
    (-Real.log lam + lam - 1) / (Real.log lam + lam⁻¹ - 1) =
      (klRatio prob.anomKL prob.nullKL A)⁻¹ := by
  intro prob
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin, hcard, expRateProblem_M]; omega)
  rw [expRateProblem_klRatio (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne
    hAne hAc, inv_div]

/-- **Erratum 5 (concrete strict inequality at `λ = 2`, `M = 3`)**: on `expRateProblem` with
`M = 3, l = 0, u = 3, lam = 2` and `A = {0}`, the true KL ratio `θ = I / J` satisfies `θ < 1`,
whereas the printed Section 6.2 Remark fraction equals `θ⁻¹ > 1`, so the two are strictly
unequal. -/
theorem erratum_5_exp_remark_klRatio_ne :
    let prob := expRateProblem (M := 3) (l := 0) (u := 3) (Nat.zero_le 3) le_rfl
      (fun h ↦ by omega) 2 (by norm_num) (by norm_num)
    let A : Finset (Fin prob.M) := {0}
    let θ_true := klRatio prob.anomKL prob.nullKL A
    let θ_printed := (-Real.log 2 + 2 - 1) / (Real.log 2 + (2 : ℝ)⁻¹ - 1)
    A ∈ prob.admissibleSets ∧
      θ_true = (Real.log 2 + (2 : ℝ)⁻¹ - 1) / (-Real.log 2 + 2 - 1) ∧
      θ_printed = θ_true⁻¹ ∧ θ_true < 1 ∧ 1 < θ_printed ∧ θ_true ≠ θ_printed := by
  intro prob A θ_true θ_printed
  have hA : A ∈ prob.admissibleSets := by rw [AnomalyProblem.mem_admissibleSets_iff]; decide
  have hAne : A.Nonempty := by decide
  have hAc : Aᶜ.Nonempty := by decide
  have htrue : θ_true = (Real.log 2 + (2 : ℝ)⁻¹ - 1) / (-Real.log 2 + 2 - 1) :=
    expRateProblem_klRatio (Nat.zero_le 3) le_rfl (fun h ↦ by omega) 2 (by norm_num) (by norm_num)
      hAne hAc
  have hinv : θ_printed = θ_true⁻¹ :=
    erratum_5_exp_remark_klRatio_inv (M := 3) (by omega) (by norm_num) (by norm_num)
      (Finset.card_singleton 0)
  have hIpos : 0 < Real.log 2 + (2 : ℝ)⁻¹ - 1 := by
    have h0 := prob.anomKL_pos 0
    rwa [expRateProblem_anomKL] at h0
  have hJpos : 0 < -Real.log 2 + 2 - 1 := by
    have h0 := prob.nullKL_pos 0
    rwa [expRateProblem_nullKL] at h0
  have hI_lt_J : Real.log 2 + (2 : ℝ)⁻¹ - 1 < -Real.log 2 + 2 - 1 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    have hpow : (16 : ℝ) < (Real.exp 1) ^ 3 := by nlinarith
    have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog16 : Real.log 16 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hlt1 : θ_true < 1 := by rw [htrue, div_lt_one hJpos]; exact hI_lt_J
  have hgt1 : 1 < θ_printed := by
    rw [hinv, one_lt_inv₀ (by rw [htrue]; exact div_pos hIpos hJpos)]
    exact hlt1
  exact ⟨hA, htrue, hinv, hlt1, hgt1, (hlt1.trans hgt1).ne⟩

end Erratum5

end Papers.arxiv_2111_09989
