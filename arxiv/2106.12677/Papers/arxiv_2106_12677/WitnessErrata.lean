module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12677.WitnessApplications

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Concrete Counterexamples and Repairs for Web-Appendix Errata (`arXiv:2106.12677`)

Formal counterexamples on the non-rank-preserving `128`-point process `sysW` and its
end-of-study restriction `sysW.toEndOfStudy`, together with general repaired identities, for the
three compiled discrepancies in `Webapp_opt_arxiv.tex` (lines 23–1096; `\end{document}` at L1096)
of Judith J. Lok (*Optimal estimation of coarse structural nested mean models with application to
initiating ART in HIV infected patients*, `arXiv:2106.12677`), under standard Lean axioms:

1. `erratum_webapp_mix_sign_longitudinal` (`Webapp_opt_arxiv.tex` L342–350, following
   Eq. `(\ref{mix})`): repairs the spurious leading minus sign in L346 and exhibits `q = qOpt` on
   `sysW`, where `E[G^* G^{*\top}]_{0,0} = 21/64 > 0` (`PosDef`) while the L346 formula gives
   `-21/64 < 0`.
2. `erratum_webapp_mix_sign_endOfStudy` (`Webapp_opt_arxiv.tex` L611–619, following
   Eq. `(\ref{mixYend})`): repairs the spurious leading minus sign in L615 and exhibits `q = qOpt`
   on `sysW.toEndOfStudy`, where `E[G^* G^{*\top}]_{0,0} = 39/128 > 0` (`PosDef`) while the
   L615 formula gives `-39/128 < 0`.
3. `erratum_webapp_3or1e_posDef_counterexample` (`Webapp_opt_arxiv.tex` L157–158, proof of
   Theorem `\ref{m-3or1e}`): instantiates all hypotheses of `theorem_3or1e_sandwich_posSemidef`
   with `G ≠ G^*`, `A := projMatrixG PW G lDot I_θ = !![0, 1; 0, 1] ≠ 0`, and `G₀ = G^*`,
   showing that both `E[G^0 G^{0\top}] - E[G^* G^{*\top}]` and the nuisance-derivative term in
   `(\ref{esttheta1})` vanish identically (`.PosSemidef` holds, `Matrix.PosDef` fails).

## Formalization Notes

See `README.md#formalization-notes` for line-by-line documentation.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

section ErratumSignRepairs

private lemma matrix_fin2_posDef_of_entries {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (hm0 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [hsym]) fun v hv ↦ ?_
  have hquad : v ⬝ᵥ M *ᵥ v = M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hsym]; ring
  have hsq : v ⬝ᵥ M *ᵥ v =
      (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 / M 0 0 +
        (M 0 0 * M 1 1 - M 0 1 * M 1 0) * v 1 ^ 2 / M 0 0 := by
    rw [hquad, hsym]; field_simp [hm0.ne']; ring
  rw [star_trivial, hsq]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hv1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
    positivity
  · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hm0.le)
      (div_pos (mul_pos hdet (sq_pos_iff.mpr hv1)) hm0)

private lemma not_posDef_zero_matrix {p : ℕ} [NeZero p] :
    ¬ (0 : Matrix (Fin p) (Fin p) ℝ).PosDef := by
  intro hpd
  have hne : (fun _ : Fin p ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    simpa using congrFun h (0 : Fin p)
  have hpos := hpd.dotProduct_mulVec_pos hne
  simp at hpos

/-- Repaired cross second-moment identity for longitudinal coarse SNMMs (`Webapp_opt_arxiv.tex`
L342–350): without the spurious leading `-` in L346,
`E[G^*(\psi_*, q) G^*(\psi_*, q^{opt})^\top] = -E[\partial_\psi G^*(\psi_*, q)]`. -/
theorem qoptHH2_crossMatrix_eq_neg_deriv {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Cov] [StandardBorelSpace Ω] (sys : CoarseSNMMProcess K Ω Cov)
    {P : Measure Ω} [IsFiniteMeasure P] {ϕ q : WeightFn p Cov} {pMod : PropensityFn Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P (linearGamma ϕ) ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (linearGamma ϕ) ψStar))
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hgamma_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ∀ v : Fin (K + 1 - m) → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sys P
        (mimickingHParam sys (linearGamma ϕ) ψStar) m (sys.histL m ω) *ᵥ v)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (linearGamma ϕ) ψStar k) 2 P) :
    let H := mimickingHParam sys (linearGamma ϕ) ψStar
    estGStarCrossMatrix sys P (linearGamma ϕ) pMod q (qOptLinear sys P H ϕ) ψStar =
      -estGStarDerivMatrix sys P ϕ q := by
  intro H
  dsimp only [H]
  have hopt := qoptHH2_optimality_eq sys hcons hnuc hmod hpMod hHH hϕ_meas hϕ_bdd hq_meas hq_bdd
    hp_lt_one hgamma_pos hY0_int hYm_int hH_lp
  dsimp only at hopt
  rw [← hopt]
  ext i j
  have hneg : ∀ ω, estFnGStar sys P (linearGamma ϕ) pMod
      (fun m k hl ↦ -qOptLinear sys P (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ m k hl)
        ψStar ω =
      -estFnGStar sys P (linearGamma ϕ) pMod
        (qOptLinear sys P (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ) ψStar ω :=
    fun ω ↦ by
      simpa only [neg_one_smul] using estFnGStar_smul sys P (linearGamma ϕ) pMod
        (qOptLinear sys P (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ) (-1) ψStar ω
  simp only [Matrix.neg_apply, estGStarCrossMatrix_apply, hneg, PiLp.neg_apply, mul_neg,
    integral_neg, neg_neg]

/-- Repaired cross second-moment identity for end-of-study coarse SNMMs (`Webapp_opt_arxiv.tex`
L611–619): without the spurious leading `-` in L615,
`E[G^*(\psi_*, q) G^*(\psi_*, q^{opt})^\top] = -E[\partial_\psi G^*(\psi_*, q)]`. -/
theorem qoptHH2Yend_crossMatrix_eq_neg_deriv {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Cov] [StandardBorelSpace Ω] (esys : EndOfStudySNMMProcess K Ω Cov)
    {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P (linearGammaYend ϕ) ψStar)
    (hpMod : IsCorrectPropensityModelYend esys P pMod)
    (hHH : IsHomoscedasticYend esys P (mimickingHYendParam esys (linearGammaYend ϕ) ψStar))
    (hϕ_meas : ∀ m ≤ K, Measurable (ϕ m))
    (hϕ_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖ϕ m (esys.histL m ω)‖ ≤ C)
    (hq_meas : ∀ m ≤ K, Measurable (q m))
    (hq_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖q m (esys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      endPropensityCondExp esys P m ω < 1)
    (hvar_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ε ≤ varCondExpYend esys P (mimickingHYendParam esys (linearGammaYend ϕ) ψStar) m ω)
    (hY0_int : Integrable esys.Y0 P) (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hY_lp : MemLp esys.Y 2 P) :
    let H := mimickingHYendParam esys (linearGammaYend ϕ) ψStar
    estGStarYendCrossMatrix esys P (linearGammaYend ϕ) pMod q (qOptLinearYend esys P H ϕ)
        ψStar =
      -estGStarYendDerivMatrix esys P ϕ q := by
  intro H
  dsimp only [H]
  have hopt := qoptHH2Yend_optimality_eq esys hcons hnuc hmod hpMod hHH hϕ_meas hϕ_bdd hq_meas
    hq_bdd hp_lt_one hvar_pos hY0_int hYm_int hY_lp
  dsimp only at hopt
  rw [← hopt]
  ext i j
  have hneg : ∀ ω, estFnGStarYend esys P (linearGammaYend ϕ) pMod
      (fun m hl ↦
        -qOptLinearYend esys P (mimickingHYendParam esys (linearGammaYend ϕ) ψStar) ϕ m hl)
      ψStar ω j =
      -estFnGStarYend esys P (linearGammaYend ϕ) pMod
        (qOptLinearYend esys P (mimickingHYendParam esys (linearGammaYend ϕ) ψStar) ϕ)
        ψStar ω j :=
    fun ω ↦ by
      simp only [estFnGStarYend_def, estFnGStarModelYend_def, WithLp.ofLp_sum, Finset.sum_apply,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmem : ω ∈ esys.overlineAZero m <;> simp [hmem, smul_neg]
  simp only [Matrix.neg_apply, estGStarYendCrossMatrix_apply, hneg, mul_neg, integral_neg,
    neg_neg]

/-- Concrete longitudinal sign counterexample (`Webapp_opt_arxiv.tex` L342–350) on the
non-rank-preserving model `sysW`: at `q = qOpt`, `E[G^* G^{*\top}] = [[21/64, 3/64], [3/64, 9/64]]`
is strictly positive definite (`(0, 0)` entry `21/64 > 0`), whereas the negated sum printed at L346
evaluates to `-E[G^* G^{*\top}]` with `(0, 0)` entry `-21/64 < 0`. -/
theorem erratum_webapp_mix_sign_longitudinal :
    let H := mimickingHParam sysW (linearGamma ϕW) ψWStar
    let qOpt := qOptLinear sysW PW H ϕW
    let trueCross := estGStarCrossMatrix sysW PW (linearGamma ϕW) pModW qOpt qOpt ψWStar
    let negatedSumFormula : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
      -∑ m ∈ Finset.range 2, ∑ k ∈ Finset.Icc (m + 1) 2, ∑ s ∈ Finset.Icc (m + 1) 2,
        ∫ ω in sysW.overlineAZero m, qOpt m k (sysW.histL m ω) i *
          qOpt m s (sysW.histL m ω) j * propensityCondExp sysW PW m ω *
          (1 - propensityCondExp sysW PW m ω) * condCovH sysW PW H m k s ω ∂PW
    trueCross = !![21 / 64, 3 / 64; 3 / 64, 9 / 64] ∧
    trueCross.PosDef ∧
    0 < trueCross 0 0 ∧
    negatedSumFormula = -trueCross ∧
    negatedSumFormula 0 0 < 0 ∧
    estGStarCrossMatrix sysW PW (linearGamma ϕW) pModW ϕW qOpt ψWStar =
      !![27 / 32, -3 / 32; 3 / 32, 3 / 32] := by
  intro H qOpt trueCross negatedSumFormula
  have hϕ_m : ∀ m ≤ 1, ∀ k, Measurable (ϕW m k) := fun _ _ _ ↦ measurable_const
  have hϕ_b : ∀ m ≤ 1, ∀ k, m < k → k ≤ 2 →
      ∃ C : ℝ, ∀ᵐ ω ∂(PW.restrict (sysW.overlineAZero m)), ‖ϕW m k (sysW.histL m ω)‖ ≤ C :=
    fun m _ k _ _ ↦ ⟨‖ϕW m k (fun _ ↦ 0)‖, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hqOpt_m : ∀ m ≤ 1, ∀ k, m < k → k ≤ 2 → Measurable (qOpt m k) :=
    measurable_qOptLinear sysW PW H hϕ_m
  have hqOpt_b : ∀ m ≤ 1, ∀ k, m < k → k ≤ 2 →
      ∃ C : ℝ, ∀ᵐ ω ∂(PW.restrict (sysW.overlineAZero m)), ‖qOpt m k (sysW.histL m ω)‖ ≤ C :=
    qOptLinear_bdd sysW H hϕ_b sysW_propensity_lt_one sysW_gammaCovMatrix_posDef
  have htrue : trueCross = !![21 / 64, 3 / 64; 3 / 64, 9 / 64] := by
    have hcr := qoptHH2_crossMatrix_eq_neg_deriv sysW sysW_consistent sysW_nuc sysW_correctSNMM
      sysW_correctPropensity sysW_homoscedastic_and_condCov.1 hϕ_m hϕ_b hqOpt_m hqOpt_b
      sysW_propensity_lt_one sysW_gammaCovMatrix_posDef (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ MemLp.of_discrete)
    change trueCross = -estGStarDerivMatrix sysW PW ϕW qOpt at hcr
    rw [hcr, sysW_estGStarDerivMatrix_qOpt, neg_neg]
  have hpd : trueCross.PosDef := by
    rw [htrue]
    exact matrix_fin2_posDef_of_entries (by norm_num) (by norm_num) (by norm_num)
  have hneg_sum : negatedSumFormula = -trueCross := by
    ext i j
    simp only [negatedSumFormula, Matrix.neg_apply, trueCross]
    rw [estGStarCrossMatrix_eq sysW sysW_consistent sysW_nuc sysW_correctSNMM
      sysW_correctPropensity sysW_homoscedastic_and_condCov.1
      (measurable_linearGamma hϕ_m ψWStar) hqOpt_m hqOpt_b hqOpt_m hqOpt_b
      (fun _ _ ↦ Integrable.of_finite) (fun _ _ _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ MemLp.of_discrete) i j]
  have h00_pos : 0 < trueCross 0 0 := by rw [htrue]; norm_num
  have h00_neg : negatedSumFormula 0 0 < 0 := by
    rw [hneg_sum]; simp only [Matrix.neg_apply]; linarith
  have hϕ_cross : estGStarCrossMatrix sysW PW (linearGamma ϕW) pModW ϕW qOpt ψWStar =
      !![27 / 32, -3 / 32; 3 / 32, 3 / 32] := by
    have hcr := qoptHH2_crossMatrix_eq_neg_deriv sysW sysW_consistent sysW_nuc sysW_correctSNMM
      sysW_correctPropensity sysW_homoscedastic_and_condCov.1 hϕ_m hϕ_b
      (fun m hm k _ _ ↦ hϕ_m m hm k) hϕ_b sysW_propensity_lt_one sysW_gammaCovMatrix_posDef
      (fun _ _ ↦ Integrable.of_finite) (fun _ _ _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ MemLp.of_discrete)
    change estGStarCrossMatrix sysW PW (linearGamma ϕW) pModW ϕW qOpt ψWStar =
      -estGStarDerivMatrix sysW PW ϕW ϕW at hcr
    rw [hcr, sysW_estGStarDerivMatrix_ϕW, neg_neg]
  exact ⟨htrue, hpd, h00_pos, hneg_sum, h00_neg, hϕ_cross⟩

end ErratumSignRepairs

section EndOfStudySignErratum

/-- End-of-study feature restriction `ϕEndW m := ϕW m 2` on `sysW.toEndOfStudy`. -/
def ϕEndW (m : ℕ) (hl : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin 2) := ϕW m 2 hl

/-- Simple non-optimal weight `qEndW m = (1, m)` on `sysW.toEndOfStudy`. -/
def qEndW (m : ℕ) (_hl : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, (m : ℝ)]

lemma sysW_deltaVecLinearYendFn_eval :
    (∀ ω : ΩW, deltaVecLinearYendFn sysW.toEndOfStudy PW ϕEndW 0 (sysW.toEndOfStudy.histL 0 ω) =
      toLp 2 ![3 / 2, -1 / 2]) ∧
    (∀ ω ∈ sysW.toEndOfStudy.overlineAZero 1,
      deltaVecLinearYendFn sysW.toEndOfStudy PW ϕEndW 1 (sysW.toEndOfStudy.histL 1 ω) =
        toLp 2 ![1, 1]) := by
  have hreal : realizedLinearFeatureYend sysW.toEndOfStudy ϕEndW =
      realizedLinearFeature sysW ϕW 2 := by
    ext ω i
    rw [realizedLinearFeatureYend_def, realizedLinearFeature_def]
    rfl
  have hd := sysW_deltaVecLinearFn_eval
  refine ⟨fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · rw [← hd.2.1 ω]
    apply PiLp.ext fun i ↦ ?_
    rw [deltaVecLinearYendFn_apply, deltaVecLinearFn_apply, hreal]; rfl
  · rw [← hd.2.2 ω hω]
    apply PiLp.ext fun i ↦ ?_
    rw [deltaVecLinearYendFn_apply, deltaVecLinearFn_apply, hreal]; rfl

lemma sysW_varCondExpYend_eval :
    let HEndW := mimickingHYendParam sysW.toEndOfStudy (linearGammaYend ϕEndW) ψWStar
    (∀ ω : ΩW, varCondExpYend sysW.toEndOfStudy PW HEndW 0 ω = 2) ∧
    (∀ ω ∈ sysW.toEndOfStudy.overlineAZero 1,
      varCondExpYend sysW.toEndOfStudy PW HEndW 1 ω = 1) := by
  intro HEndW
  have hc := sysW_homoscedastic_and_condCov
  have heq : HEndW = mimickingHParam sysW (linearGamma ϕW) ψWStar 2 := rfl
  refine ⟨fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · have hv : varCondExpYend sysW.toEndOfStudy PW HEndW 0 ω =
        condCovH sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) 0 2 2 ω := by
      rw [varCondExpYend_def, condCovH_def, heq,
        condCov_self (sysW.sigmaL 0) (mimickingHParam sysW (linearGamma ϕW) ψWStar 2)
          (PW.restrict (sysW.overlineAZero 0))]
      rfl
    rw [hv, hc.2.2.2.2.1 ω]
  · have hv : varCondExpYend sysW.toEndOfStudy PW HEndW 1 ω =
        condCovH sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) 1 2 2 ω := by
      rw [varCondExpYend_def, condCovH_def, heq,
        condCov_self (sysW.sigmaL 1) (mimickingHParam sysW (linearGamma ϕW) ψWStar 2)
          (PW.restrict (sysW.overlineAZero 1))]
      rfl
    rw [hv, hc.2.2.2.2.2 ω hω]

lemma sysW_qOptLinearYend_eval :
    let HEndW := mimickingHYendParam sysW.toEndOfStudy (linearGammaYend ϕEndW) ψWStar
    let qOptEndW := qOptLinearYend sysW.toEndOfStudy PW HEndW ϕEndW
    (∀ ω : ΩW, qOptEndW 0 (sysW.toEndOfStudy.histL 0 ω) = toLp 2 ![3 / 4, -1 / 4]) ∧
    (∀ ω ∈ sysW.toEndOfStudy.overlineAZero 1,
      qOptEndW 1 (sysW.toEndOfStudy.histL 1 ω) = toLp 2 ![1, 1]) := by
  intro HEndW qOptEndW
  have hv := sysW_varCondExpYend_eval
  have hd := sysW_deltaVecLinearYendFn_eval
  refine ⟨fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · have hvfn : varCondExpYendFn sysW.toEndOfStudy PW HEndW 0 (sysW.toEndOfStudy.histL 0 ω) =
        2 := by
      have hcomp := congrFun (varCondExpYend_eq_comp sysW.toEndOfStudy PW HEndW 0).symm ω
      exact hcomp.trans (hv.1 ω)
    apply PiLp.ext fun i ↦ ?_
    dsimp only [qOptEndW]
    rw [qOptLinearYend_apply, PiLp.smul_apply, smul_eq_mul, hvfn, hd.1 ω]
    fin_cases i <;> simp <;> norm_num
  · have hvfn : varCondExpYendFn sysW.toEndOfStudy PW HEndW 1 (sysW.toEndOfStudy.histL 1 ω) =
        1 := by
      have hcomp := congrFun (varCondExpYend_eq_comp sysW.toEndOfStudy PW HEndW 1).symm ω
      exact hcomp.trans (hv.2 ω hω)
    apply PiLp.ext fun i ↦ ?_
    dsimp only [qOptEndW]
    rw [qOptLinearYend_apply, PiLp.smul_apply, smul_eq_mul, hvfn, hd.2 ω hω]
    fin_cases i <;> simp

lemma sysW_estGStarYendDerivMatrix_eval :
    let HEndW := mimickingHYendParam sysW.toEndOfStudy (linearGammaYend ϕEndW) ψWStar
    let qOptEndW := qOptLinearYend sysW.toEndOfStudy PW HEndW ϕEndW
    estGStarYendDerivMatrix sysW.toEndOfStudy PW ϕEndW qEndW =
        -!![3 / 8, 0; 3 / 32, 3 / 32] ∧
      estGStarYendDerivMatrix sysW.toEndOfStudy PW ϕEndW qOptEndW =
        -!![39 / 128, 3 / 128; 3 / 128, 15 / 128] := by
  intro HEndW qOptEndW
  have hd := sysW_deltaVecLinearYendFn_eval
  have hq := sysW_qOptLinearYend_eval
  dsimp only at hq
  have hpp := sysW_p_one_sub_p_eval
  have hm := sysW_measure_overlineAZero
  have hp_eq : ∀ m, endPropensityCondExp sysW.toEndOfStudy PW m = propensityCondExp sysW PW m :=
    fun m ↦ toEndOfStudy_endPropensityCondExp sysW PW m
  have hm0 : PW.real (sysW.toEndOfStudy.overlineAZero 0) = 1 := hm.1
  have hm1 : PW.real (sysW.toEndOfStudy.overlineAZero 1) = 1 / 2 := hm.2
  refine ⟨?_, ?_⟩
  · ext i j
    rw [estGStarYendDerivMatrix_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ∫ ω in sysW.toEndOfStudy.overlineAZero 0,
        qEndW 0 (sysW.toEndOfStudy.histL 0 ω) i * endPropensityCondExp sysW.toEndOfStudy PW 0 ω *
          (1 - endPropensityCondExp sysW.toEndOfStudy PW 0 ω) *
          deltaVecLinearYendFn sysW.toEndOfStudy PW ϕEndW 0 (sysW.toEndOfStudy.histL 0 ω) j ∂PW =
        (3 / 16 : ℝ) * ((![1, 0] : Fin 2 → ℝ) i * (![3 / 2, -1 / 2] : Fin 2 → ℝ) j) := by
      have hcongr : Set.EqOn (fun ω ↦ qEndW 0 (sysW.toEndOfStudy.histL 0 ω) i *
            endPropensityCondExp sysW.toEndOfStudy PW 0 ω *
            (1 - endPropensityCondExp sysW.toEndOfStudy PW 0 ω) *
            deltaVecLinearYendFn sysW.toEndOfStudy PW ϕEndW 0 (sysW.toEndOfStudy.histL 0 ω) j)
          (fun _ ↦ (3 / 16 : ℝ) * ((![1, 0] : Fin 2 → ℝ) i * (![3 / 2, -1 / 2] : Fin 2 → ℝ) j))
          (sysW.toEndOfStudy.overlineAZero 0) := fun ω _ ↦ by
        dsimp only
        rw [hd.1 ω, hp_eq 0]
        dsimp only [qEndW]
        rw [Nat.cast_zero]
        change (![(1 : ℝ), 0] : Fin 2 → ℝ) i * propensityCondExp sysW PW 0 ω *
            (1 - propensityCondExp sysW PW 0 ω) * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j = _
        linear_combination
          ((![(1 : ℝ), 0] : Fin 2 → ℝ) i * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j) * hpp.1 ω
      rw [setIntegral_congr_fun (sysW.toEndOfStudy.mAZ 0) hcongr, setIntegral_const, smul_eq_mul,
        hm0, one_mul]
    have h1 : ∫ ω in sysW.toEndOfStudy.overlineAZero 1,
        qEndW 1 (sysW.toEndOfStudy.histL 1 ω) i * endPropensityCondExp sysW.toEndOfStudy PW 1 ω *
          (1 - endPropensityCondExp sysW.toEndOfStudy PW 1 ω) *
          deltaVecLinearYendFn sysW.toEndOfStudy PW ϕEndW 1 (sysW.toEndOfStudy.histL 1 ω) j ∂PW =
        (3 / 32 : ℝ) * ((![1, 1] : Fin 2 → ℝ) i * (![1, 1] : Fin 2 → ℝ) j) := by
      have hcongr : Set.EqOn (fun ω ↦ qEndW 1 (sysW.toEndOfStudy.histL 1 ω) i *
            endPropensityCondExp sysW.toEndOfStudy PW 1 ω *
            (1 - endPropensityCondExp sysW.toEndOfStudy PW 1 ω) *
            deltaVecLinearYendFn sysW.toEndOfStudy PW ϕEndW 1 (sysW.toEndOfStudy.histL 1 ω) j)
          (fun _ ↦ (3 / 16 : ℝ) * ((![1, 1] : Fin 2 → ℝ) i * (![1, 1] : Fin 2 → ℝ) j))
          (sysW.toEndOfStudy.overlineAZero 1) := fun ω hω ↦ by
        dsimp only
        rw [hd.2 ω hω, hp_eq 1]
        dsimp only [qEndW]
        rw [Nat.cast_one]
        change (![(1 : ℝ), 1] : Fin 2 → ℝ) i * propensityCondExp sysW PW 1 ω *
            (1 - propensityCondExp sysW PW 1 ω) * (![(1 : ℝ), 1] : Fin 2 → ℝ) j = _
        linear_combination
          ((![(1 : ℝ), 1] : Fin 2 → ℝ) i * (![(1 : ℝ), 1] : Fin 2 → ℝ) j) * hpp.2 ω hω
      rw [setIntegral_congr_fun (sysW.toEndOfStudy.mAZ 1) hcongr, setIntegral_const, smul_eq_mul,
        hm1]; ring
    rw [h0, h1]; fin_cases i <;> fin_cases j <;> norm_num
  · ext i j
    rw [estGStarYendDerivMatrix_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ∫ ω in sysW.toEndOfStudy.overlineAZero 0,
        qOptEndW 0 (sysW.toEndOfStudy.histL 0 ω) i *
          endPropensityCondExp sysW.toEndOfStudy PW 0 ω *
          (1 - endPropensityCondExp sysW.toEndOfStudy PW 0 ω) *
          deltaVecLinearYendFn sysW.toEndOfStudy PW ϕEndW 0 (sysW.toEndOfStudy.histL 0 ω) j ∂PW =
        (3 / 16 : ℝ) *
          ((![3 / 4, -1 / 4] : Fin 2 → ℝ) i * (![3 / 2, -1 / 2] : Fin 2 → ℝ) j) := by
      have hcongr : Set.EqOn (fun ω ↦ qOptEndW 0 (sysW.toEndOfStudy.histL 0 ω) i *
            endPropensityCondExp sysW.toEndOfStudy PW 0 ω *
            (1 - endPropensityCondExp sysW.toEndOfStudy PW 0 ω) *
            deltaVecLinearYendFn sysW.toEndOfStudy PW ϕEndW 0 (sysW.toEndOfStudy.histL 0 ω) j)
          (fun _ ↦ (3 / 16 : ℝ) *
            ((![3 / 4, -1 / 4] : Fin 2 → ℝ) i * (![3 / 2, -1 / 2] : Fin 2 → ℝ) j))
          (sysW.toEndOfStudy.overlineAZero 0) := fun ω _ ↦ by
        dsimp only [qOptEndW, HEndW]
        rw [hq.1 ω, hd.1 ω, hp_eq 0]
        change (![(3 : ℝ) / 4, -1 / 4] : Fin 2 → ℝ) i * propensityCondExp sysW PW 0 ω *
            (1 - propensityCondExp sysW PW 0 ω) * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j = _
        linear_combination
          ((![(3 : ℝ) / 4, -1 / 4] : Fin 2 → ℝ) i *
            (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j) * hpp.1 ω
      rw [setIntegral_congr_fun (sysW.toEndOfStudy.mAZ 0) hcongr, setIntegral_const, smul_eq_mul,
        hm0, one_mul]
    have h1 : ∫ ω in sysW.toEndOfStudy.overlineAZero 1,
        qOptEndW 1 (sysW.toEndOfStudy.histL 1 ω) i *
          endPropensityCondExp sysW.toEndOfStudy PW 1 ω *
          (1 - endPropensityCondExp sysW.toEndOfStudy PW 1 ω) *
          deltaVecLinearYendFn sysW.toEndOfStudy PW ϕEndW 1 (sysW.toEndOfStudy.histL 1 ω) j ∂PW =
        (3 / 32 : ℝ) * ((![1, 1] : Fin 2 → ℝ) i * (![1, 1] : Fin 2 → ℝ) j) := by
      have hcongr : Set.EqOn (fun ω ↦ qOptEndW 1 (sysW.toEndOfStudy.histL 1 ω) i *
            endPropensityCondExp sysW.toEndOfStudy PW 1 ω *
            (1 - endPropensityCondExp sysW.toEndOfStudy PW 1 ω) *
            deltaVecLinearYendFn sysW.toEndOfStudy PW ϕEndW 1 (sysW.toEndOfStudy.histL 1 ω) j)
          (fun _ ↦ (3 / 16 : ℝ) * ((![1, 1] : Fin 2 → ℝ) i * (![1, 1] : Fin 2 → ℝ) j))
          (sysW.toEndOfStudy.overlineAZero 1) := fun ω hω ↦ by
        dsimp only [qOptEndW, HEndW]
        rw [hq.2 ω hω, hd.2 ω hω, hp_eq 1]
        change (![(1 : ℝ), 1] : Fin 2 → ℝ) i * propensityCondExp sysW PW 1 ω *
            (1 - propensityCondExp sysW PW 1 ω) * (![(1 : ℝ), 1] : Fin 2 → ℝ) j = _
        linear_combination
          ((![(1 : ℝ), 1] : Fin 2 → ℝ) i * (![(1 : ℝ), 1] : Fin 2 → ℝ) j) * hpp.2 ω hω
      rw [setIntegral_congr_fun (sysW.toEndOfStudy.mAZ 1) hcongr, setIntegral_const, smul_eq_mul,
        hm1]; ring
    rw [h0, h1]; fin_cases i <;> fin_cases j <;> norm_num

/-- Concrete end-of-study sign counterexample (`Webapp_opt_arxiv.tex` L611–619) on
`sysW.toEndOfStudy`: at `q = qOptEndW`, `E[G^* G^{*\top}] = [[39/128, 3/128], [3/128, 15/128]]`
is strictly positive definite (`(0, 0)` entry `39/128 > 0`), whereas the negated sum printed at
L615 evaluates to `-E[G^* G^{*\top}]` with `(0, 0)` entry `-39/128 < 0`. -/
theorem erratum_webapp_mix_sign_endOfStudy :
    let HEndW := mimickingHYendParam sysW.toEndOfStudy (linearGammaYend ϕEndW) ψWStar
    let qOptEndW := qOptLinearYend sysW.toEndOfStudy PW HEndW ϕEndW
    let trueCross :=
      estGStarYendCrossMatrix sysW.toEndOfStudy PW (linearGammaYend ϕEndW) pModW qOptEndW qOptEndW
        ψWStar
    let negatedSumFormula : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
      -∑ m ∈ Finset.range 2, ∫ ω in sysW.toEndOfStudy.overlineAZero m,
        qOptEndW m (sysW.toEndOfStudy.histL m ω) i *
          endPropensityCondExp sysW.toEndOfStudy PW m ω *
          (1 - endPropensityCondExp sysW.toEndOfStudy PW m ω) *
          qOptEndW m (sysW.toEndOfStudy.histL m ω) j *
          varCondExpYend sysW.toEndOfStudy PW HEndW m ω ∂PW
    trueCross = !![39 / 128, 3 / 128; 3 / 128, 15 / 128] ∧
    trueCross.PosDef ∧
    0 < trueCross 0 0 ∧
    negatedSumFormula = -trueCross ∧
    negatedSumFormula 0 0 < 0 ∧
    estGStarYendCrossMatrix sysW.toEndOfStudy PW (linearGammaYend ϕEndW) pModW qEndW qOptEndW
        ψWStar =
      !![3 / 8, 0; 3 / 32, 3 / 32] := by
  intro HEndW qOptEndW trueCross negatedSumFormula
  have hhyp := sysW_toEndOfStudy_hypotheses
  have hcons : IsConsistentYend sysW.toEndOfStudy := hhyp.1
  have hnuc : IsNoUnmeasuredConfoundingYend sysW.toEndOfStudy PW := hhyp.2.1
  have hmod : IsCorrectSNMMModelYend sysW.toEndOfStudy PW (linearGammaYend ϕEndW) ψWStar :=
    hhyp.2.2.1
  have hpMod : IsCorrectPropensityModelYend sysW.toEndOfStudy PW pModW := hhyp.2.2.2.1
  have hHH : IsHomoscedasticYend sysW.toEndOfStudy PW HEndW := hhyp.2.2.2.2
  have hϕ_m : ∀ m ≤ 1, Measurable (ϕEndW m) := fun _ _ ↦ measurable_const
  have hϕ_b : ∀ m ≤ 1, ∃ C : ℝ, ∀ᵐ ω ∂(PW.restrict (sysW.toEndOfStudy.overlineAZero m)),
      ‖ϕEndW m (sysW.toEndOfStudy.histL m ω)‖ ≤ C :=
    fun m _ ↦ ⟨‖ϕEndW m (fun _ ↦ 0)‖, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hq_m : ∀ m ≤ 1, Measurable (qEndW m) := fun _ _ ↦ measurable_const
  have hq_b : ∀ m ≤ 1, ∃ C : ℝ, ∀ᵐ ω ∂(PW.restrict (sysW.toEndOfStudy.overlineAZero m)),
      ‖qEndW m (sysW.toEndOfStudy.histL m ω)‖ ≤ C :=
    fun m _ ↦ ⟨‖qEndW m (fun _ ↦ 0)‖, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hp_lt_one : ∀ m ≤ 1, ∀ᵐ ω ∂(PW.restrict (sysW.toEndOfStudy.overlineAZero m)),
      endPropensityCondExp sysW.toEndOfStudy PW m ω < 1 :=
    fun m hm ↦ sysW_propensity_lt_one m hm
  have hv := sysW_varCondExpYend_eval
  have hvar_pos : ∀ m ≤ 1, ∃ ε > 0, ∀ᵐ ω ∂(PW.restrict (sysW.toEndOfStudy.overlineAZero m)),
      ε ≤ varCondExpYend sysW.toEndOfStudy PW HEndW m ω := by
    intro m hm
    interval_cases m
    · exact ⟨1, zero_lt_one, Eventually.of_forall fun ω ↦ by rw [hv.1 ω]; norm_num⟩
    · exact ⟨1, zero_lt_one,
        ae_restrict_of_forall_mem (sysW.toEndOfStudy.mAZ 1) fun ω hω ↦ by rw [hv.2 ω hω]⟩
  have hqOpt_m : ∀ m ≤ 1, Measurable (qOptEndW m) :=
    fun m hm ↦ measurable_qOptLinearYend sysW.toEndOfStudy PW HEndW hϕ_m hm
  have hqOpt_b : ∀ m ≤ 1, ∃ C : ℝ, ∀ᵐ ω ∂(PW.restrict (sysW.toEndOfStudy.overlineAZero m)),
      ‖qOptEndW m (sysW.toEndOfStudy.histL m ω)‖ ≤ C :=
    qOptLinearYend_bdd sysW.toEndOfStudy HEndW hϕ_b hp_lt_one hvar_pos
  have hd_eval := sysW_estGStarYendDerivMatrix_eval
  have htrue : trueCross = !![39 / 128, 3 / 128; 3 / 128, 15 / 128] := by
    have hcr := qoptHH2Yend_crossMatrix_eq_neg_deriv sysW.toEndOfStudy hcons hnuc hmod hpMod hHH
      hϕ_m hϕ_b hqOpt_m hqOpt_b hp_lt_one hvar_pos Integrable.of_finite
      (fun _ _ ↦ Integrable.of_finite) MemLp.of_discrete
    change trueCross = -estGStarYendDerivMatrix sysW.toEndOfStudy PW ϕEndW qOptEndW at hcr
    rw [hcr, hd_eval.2, neg_neg]
  have hpd : trueCross.PosDef := by
    rw [htrue]
    exact matrix_fin2_posDef_of_entries (by norm_num) (by norm_num) (by norm_num)
  have hneg_sum : negatedSumFormula = -trueCross := by
    ext i j
    simp only [negatedSumFormula, Matrix.neg_apply, trueCross]
    rw [estGStarYendCrossMatrix_eq sysW.toEndOfStudy hcons hnuc hmod hpMod hHH
      (measurable_linearGammaYend hϕ_m ψWStar) hqOpt_m hqOpt_b hqOpt_m hqOpt_b
      Integrable.of_finite (fun _ _ ↦ Integrable.of_finite) MemLp.of_discrete i j]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ setIntegral_congr_fun (sysW.toEndOfStudy.mAZ m)
      fun ω _ ↦ ?_
    ring
  have h00_pos : 0 < trueCross 0 0 := by rw [htrue]; norm_num
  have h00_neg : negatedSumFormula 0 0 < 0 := by
    rw [hneg_sum]; simp only [Matrix.neg_apply]; linarith
  have hq_cross :
      estGStarYendCrossMatrix sysW.toEndOfStudy PW (linearGammaYend ϕEndW) pModW qEndW qOptEndW
          ψWStar =
        !![3 / 8, 0; 3 / 32, 3 / 32] := by
    have hcr := qoptHH2Yend_crossMatrix_eq_neg_deriv sysW.toEndOfStudy hcons hnuc hmod hpMod hHH
      hϕ_m hϕ_b hq_m hq_b hp_lt_one hvar_pos Integrable.of_finite
      (fun _ _ ↦ Integrable.of_finite) MemLp.of_discrete
    change estGStarYendCrossMatrix sysW.toEndOfStudy PW (linearGammaYend ϕEndW) pModW qEndW
        qOptEndW ψWStar = -estGStarYendDerivMatrix sysW.toEndOfStudy PW ϕEndW qEndW at hcr
    rw [hcr, hd_eval.1, neg_neg]
  exact ⟨htrue, hpd, h00_pos, hneg_sum, h00_neg, hq_cross⟩

end EndOfStudySignErratum

section Theorem3or1eErratum

/-- Constant-history optimal weight matching `qOptLinear sysW PW H ϕW` everywhere on
`sysW.overlineAZero m`. -/
private def qOptConstW : WeightFn 2 ℝ
  | 0, 1, _ => toLp 2 ![1 / 2, 1 / 2]
  | 0, 2, _ => toLp 2 ![1 / 2, -1 / 2]
  | 1, 2, _ => toLp 2 ![1, 1]
  | _, _, _ => 0

private lemma qOptConstW_eq_qOptLinear_on {m k : ℕ} (hmk : m < k) (hk : k ≤ 2) {ω : ΩW}
    (hω : ω ∈ sysW.overlineAZero m) :
    qOptConstW m k (sysW.histL m ω) =
      qOptLinear sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) ϕW m k
        (sysW.histL m ω) := by
  have hq := sysW_qOptLinear_eval
  have hm : m ≤ 1 := by omega
  interval_cases m <;> interval_cases k
  · exact (hq.1 ω).symm
  · exact (hq.2.1 ω).symm
  · exact (hq.2.2 ω hω).symm

private lemma estFnG_qOptConstW_eq (pMod : PropensityFn ℝ) :
    estFnG sysW (linearGamma ϕW) pMod qOptConstW ψWStar =
      estFnG sysW (linearGamma ϕW) pMod
        (qOptLinear sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) ϕW) ψWStar := by
  classical
  ext ω i
  simp only [estFnG_def, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_i := Finset.mem_Icc.mp hk
  by_cases hmem : ω ∈ sysW.overlineAZero m
  · simp only [hmem, ↓reduceIte, qOptConstW_eq_qOptLinear_on hk_i.1 hk_i.2 hmem]
  · simp [hmem]

private lemma estFnGStar_qOptConstW_eq (pMod : PropensityFn ℝ) :
    estFnGStar sysW PW (linearGamma ϕW) pMod qOptConstW ψWStar =
      estFnGStar sysW PW (linearGamma ϕW) pMod
        (qOptLinear sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) ϕW) ψWStar := by
  classical
  ext ω i
  simp only [estFnGStar_def, estFnGStarModel_def, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_i := Finset.mem_Icc.mp hk
  by_cases hmem : ω ∈ sysW.overlineAZero m
  · simp only [hmem, ↓reduceIte, qOptConstW_eq_qOptLinear_on hk_i.1 hk_i.2 hmem]
  · simp [hmem]

private lemma sysW_Y_one_eq (ω : ΩW) :
    sysW.Y 1 ω = if a0Fn ω.1 ω.2.1 then rademacher ω.2.2.2.1 + 2 else rademacher ω.2.2.2.1 :=
  rfl

private lemma sysW_Y_two_eq (ω : ΩW) :
    sysW.Y 2 ω =
      if a0Fn ω.1 ω.2.1 then rademacher ω.2.2.2.1 - rademacher ω.2.2.2.2 + 4
      else if a1Step ω.2.2.2.1 ω.2.2.1 then rademacher ω.2.2.2.1 - rademacher ω.2.2.2.2 + 3
      else rademacher ω.2.2.2.1 + rademacher ω.2.2.2.2 :=
  rfl

private lemma sysW_H_eval :
    (∀ ω : ΩW, mimickingHParam sysW (linearGamma ϕW) ψWStar 1 ω = rademacher ω.2.2.2.1) ∧
    (∀ ω : ΩW, mimickingHParam sysW (linearGamma ϕW) ψWStar 2 ω =
      rademacher ω.2.2.2.1 +
        (if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then (-1 : ℝ) else 1) * rademacher ω.2.2.2.2) := by
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_⟩
  · rw [mimickingHParam_def, mimickingH_eq_sum sysW _ (by omega),
      Finset.sum_range_succ, Finset.sum_range_one]
    by_cases ha0 : a0Fn ω.1 ω.2.1 = true
    · have hT0 := (sysW_initTime_eq_zero_iff ω).mpr ha0
      rw [ite_eq_left ⟨hT0, by omega⟩, ite_eq_right (by omega), add_zero]
      rw [show sysW.Y 1 ω = rademacher ω.2.2.2.1 + 2 by
        simp [sysW_Y_one_eq, ha0], sysW_gamma_eval]
      norm_num
    · have ha0f := Bool.eq_false_iff.mpr ha0
      have h1T : 1 ≤ sysW.initTime ω :=
        (sysW.mem_overlineAZero_iff_le_initTime (m := 1) (by omega)).mp
          ((sysW_overlineAZero_one_iff ω).mpr ha0f)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, sub_zero]
      simp [sysW_Y_one_eq, ha0f]
  · rw [mimickingHParam_def, mimickingH_eq_sum sysW _ (by omega),
      Finset.sum_range_succ, Finset.sum_range_one]
    by_cases ha0 : a0Fn ω.1 ω.2.1 = true
    · have hT0 := (sysW_initTime_eq_zero_iff ω).mpr ha0
      rw [ite_eq_left ⟨hT0, by omega⟩, ite_eq_right (by omega), add_zero]
      rw [show sysW.Y 2 ω = rademacher ω.2.2.2.1 - rademacher ω.2.2.2.2 + 4 by
        simp [sysW_Y_two_eq, ha0], sysW_gamma_eval]
      have ha1t : a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = true := by simp [a1Fn_def, ha0]
      rw [ite_eq_left ha1t]; norm_num; ring
    · have ha0f := Bool.eq_false_iff.mpr ha0
      by_cases ha1 : a1Step ω.2.2.2.1 ω.2.2.1 = true
      · have hT1 := (sysW_initTime_eq_one_iff ω).mpr ⟨ha0f, ha1⟩
        rw [ite_eq_right (by omega), ite_eq_left ⟨hT1, by omega⟩, zero_add]
        rw [show sysW.Y 2 ω = rademacher ω.2.2.2.1 - rademacher ω.2.2.2.2 + 3 by
          simp [sysW_Y_two_eq, ha0f, ha1], sysW_gamma_eval]
        have ha1t : a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = true := by simp [a1Fn_def, ha0f, ha1]
        rw [ite_eq_left ha1t]; norm_num; ring
      · have ha1f := Bool.eq_false_iff.mpr ha1
        have hT2 := (sysW_initTime_ge_two_iff ω).mpr ⟨ha0f, ha1f⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, sub_zero]
        have ha1fn : a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = false := by simp [a1Fn_def, ha0f, ha1f]
        rw [show sysW.Y 2 ω = rademacher ω.2.2.2.1 + rademacher ω.2.2.2.2 by
          simp [sysW_Y_two_eq, ha0f, ha1f],
          ite_eq_right (fun hy ↦ absurd (hy ▸ ha1fn) (by decide))]
        ring

private lemma sysW_outcomeCondExp_eval :
    (∀ ω : ΩW, outcomeCondExp sysW PW (linearGamma ϕW) ψWStar 0 1 ω = 0) ∧
    (∀ ω : ΩW, outcomeCondExp sysW PW (linearGamma ϕW) ψWStar 0 2 ω = 0) ∧
    (∀ ω ∈ sysW.overlineAZero 1,
      outcomeCondExp sysW PW (linearGamma ϕW) ψWStar 1 2 ω = rademacher ω.2.2.2.1) := by
  classical
  have hH := sysW_H_eval
  have huniv0 : ∀ ω' : ΩW, ω' ∈ sysW.overlineAZero 0 := fun _ j hj ↦ absurd hj (Nat.not_lt_zero j)
  have hhl0_e12 : ∀ l₀ r₀ r₁ e₁ e₂,
      sysW.histL 0 (l₀, r₀, r₁, e₁, e₂) = sysW.histL 0 (l₀, r₀, r₁, true, true) := by
    intro l₀ r₀ r₁ e₁ e₂; ext j; fin_cases j; rfl
  have hhl1_e2 : ∀ l₀ r₀ r₁ e₁ e₂,
      sysW.histL 1 (l₀, r₀, r₁, e₁, e₂) = sysW.histL 1 (l₀, r₀, r₁, e₁, true) := by
    intro l₀ r₀ r₁ e₁ e₂; ext j; fin_cases j <;> rfl
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · have hae := ae_iff_forall_uniformFinMeasure.mp
      (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero 0) (sysW.histL 0)
        (mimickingHParam sysW (linearGamma ϕW) ψWStar 1)) ω (huniv0 ω)
    change outcomeCondExp sysW PW (linearGamma ϕW) ψWStar 0 1 ω = _ at hae
    rw [hae, fiberAvgOn_eq_sum_filter]
    have hnum : (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 0 ∧ sysW.histL 0 ω' = sysW.histL 0 ω
        then mimickingHParam sysW (linearGamma ϕW) ψWStar 1 ω' else 0) = 0 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun r₀ _ ↦
        Finset.sum_eq_zero fun r₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e₂ _ ↦ ?_
      rw [Fintype.sum_bool]
      have hT : ((l₀, r₀, r₁, true, e₂) ∈ sysW.overlineAZero 0 ∧
          sysW.histL 0 (l₀, r₀, r₁, true, e₂) = sysW.histL 0 ω) ↔
          sysW.histL 0 (l₀, r₀, r₁, true, true) = sysW.histL 0 ω := by
        simp [huniv0, hhl0_e12 l₀ r₀ r₁ true e₂]
      have hF : ((l₀, r₀, r₁, false, e₂) ∈ sysW.overlineAZero 0 ∧
          sysW.histL 0 (l₀, r₀, r₁, false, e₂) = sysW.histL 0 ω) ↔
          sysW.histL 0 (l₀, r₀, r₁, true, true) = sysW.histL 0 ω := by
        simp [huniv0, hhl0_e12 l₀ r₀ r₁ false e₂]
      rw [hH.1 _, hH.1 _]
      simp_rw [hT, hF]
      split_ifs <;> simp [rademacher_def]
    rw [hnum, zero_div]
  · have hae := ae_iff_forall_uniformFinMeasure.mp
      (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero 0) (sysW.histL 0)
        (mimickingHParam sysW (linearGamma ϕW) ψWStar 2)) ω (huniv0 ω)
    change outcomeCondExp sysW PW (linearGamma ϕW) ψWStar 0 2 ω = _ at hae
    rw [hae, fiberAvgOn_eq_sum_filter]
    have hnum : (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 0 ∧ sysW.histL 0 ω' = sysW.histL 0 ω
        then mimickingHParam sysW (linearGamma ϕW) ψWStar 2 ω' else 0) = 0 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun r₀ _ ↦
        Finset.sum_eq_zero fun r₁ _ ↦ ?_
      have he2 : ∀ e₁ : Bool, (∑ e₂ : Bool,
          if (l₀, r₀, r₁, e₁, e₂) ∈ sysW.overlineAZero 0 ∧
            sysW.histL 0 (l₀, r₀, r₁, e₁, e₂) = sysW.histL 0 ω
          then mimickingHParam sysW (linearGamma ϕW) ψWStar 2 (l₀, r₀, r₁, e₁, e₂) else 0) =
          if sysW.histL 0 (l₀, r₀, r₁, true, true) = sysW.histL 0 ω then
            2 * rademacher e₁ else 0 := fun e₁ ↦ by
        rw [Fintype.sum_bool]
        have hT : ((l₀, r₀, r₁, e₁, true) ∈ sysW.overlineAZero 0 ∧
            sysW.histL 0 (l₀, r₀, r₁, e₁, true) = sysW.histL 0 ω) ↔
            sysW.histL 0 (l₀, r₀, r₁, true, true) = sysW.histL 0 ω := by
          simp [huniv0, hhl0_e12 l₀ r₀ r₁ e₁ true]
        have hF : ((l₀, r₀, r₁, e₁, false) ∈ sysW.overlineAZero 0 ∧
            sysW.histL 0 (l₀, r₀, r₁, e₁, false) = sysW.histL 0 ω) ↔
            sysW.histL 0 (l₀, r₀, r₁, true, true) = sysW.histL 0 ω := by
          simp [huniv0, hhl0_e12 l₀ r₀ r₁ e₁ false]
        rw [hH.2 _, hH.2 _]
        simp_rw [hT, hF]
        split_ifs <;> cases e₁ <;> simp [rademacher_def] <;> norm_num
      simp_rw [he2, Fintype.sum_bool]
      split_ifs <;> simp [rademacher_def]
    rw [hnum, zero_div]
  · have hae := ae_iff_forall_uniformFinMeasure.mp
      (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero 1) (sysW.histL 1)
        (mimickingHParam sysW (linearGamma ϕW) ψWStar 2)) ω hω
    change outcomeCondExp sysW PW (linearGamma ϕW) ψWStar 1 2 ω = _ at hae
    rw [hae, fiberAvgOn_eq_sum_filter]
    have hsplit : (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
        then mimickingHParam sysW (linearGamma ϕW) ψWStar 2 ω' else 0) =
        (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
          then rademacher ω'.2.2.2.1 else 0) +
        (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
          then (if a1Fn ω'.1 ω'.2.1 ω'.2.2.1 ω'.2.2.2.1 then (-1 : ℝ) else 1) *
            rademacher ω'.2.2.2.2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      rw [hH.2 ω']
      split_ifs <;> ring
    have he2_z : (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
        then (if a1Fn ω'.1 ω'.2.1 ω'.2.2.1 ω'.2.2.2.1 then (-1 : ℝ) else 1) *
          rademacher ω'.2.2.2.2 else 0) = 0 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun r₀ _ ↦
        Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun e₁ _ ↦ ?_
      rw [Fintype.sum_bool]
      have hF : ((l₀, r₀, r₁, e₁, false) ∈ sysW.overlineAZero 1 ∧
          sysW.histL 1 (l₀, r₀, r₁, e₁, false) = sysW.histL 1 ω) ↔
          ((l₀, r₀, r₁, e₁, true) ∈ sysW.overlineAZero 1 ∧
          sysW.histL 1 (l₀, r₀, r₁, e₁, true) = sysW.histL 1 ω) := by
        simp only [sysW_overlineAZero_one_iff, hhl1_e2 l₀ r₀ r₁ e₁ false]
      simp_rw [hF]
      split_ifs <;> simp [rademacher_def]
    have ha0_ω := (sysW_overlineAZero_one_iff ω).mp hω
    have hnum_eq : (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
        then rademacher ω'.2.2.2.1 else 0) =
        rademacher ω.2.2.2.1 *
          ∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
            then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      split_ifs with h
      · have ha0' := (sysW_overlineAZero_one_iff ω').mp h.1
        have h1 := congrFun h.2 ⟨1, by omega⟩
        change sysW.L 1 ω' = sysW.L 1 ω at h1
        change (if a0Fn ω'.1 ω'.2.1 then rademacher ω'.2.2.2.1 + 2 else rademacher ω'.2.2.2.1) =
          if a0Fn ω.1 ω.2.1 then rademacher ω.2.2.2.1 + 2 else rademacher ω.2.2.2.1 at h1
        rw [ha0', ha0_ω] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [h1, mul_one]
      · rw [mul_zero]
    have hden0 : (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
        then (1 : ℝ) else 0) ≠ 0 := by
      have hpos : 0 < ∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
          then (1 : ℝ) else 0 :=
        Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
          ⟨ω, Finset.mem_univ _, by simp [hω]⟩
      exact hpos.ne'
    rw [hsplit, he2_z, add_zero, hnum_eq, mul_div_cancel_right₀ _ hden0]

private lemma sysW_estFnG_sub_estFnGStar_eq (ω : ΩW) :
    let H := mimickingHParam sysW (linearGamma ϕW) ψWStar
    let qOpt := qOptLinear sysW PW H ϕW
    let AProj : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]
    estFnG sysW (linearGamma ϕW) pModW qOpt ψWStar ω -
        estFnGStar sysW PW (linearGamma ϕW) pModW qOpt ψWStar ω =
      AProj.toEuclideanLin (pooledLogisticScore sysW xPW θWStar ω) := by
  classical
  intro H qOpt AProj
  have he := sysW_outcomeCondExp_eval
  have hq := sysW_qOptLinear_eval
  dsimp only at hq
  have hl := (pooledLogisticScore_sysW_eval ω).2
  have hce : ∀ m k (ω' : ΩW),
      outcomeCondExpFn sysW PW (linearGamma ϕW) ψWStar m k (sysW.histL m ω') =
        outcomeCondExp sysW PW (linearGamma ϕW) ψWStar m k ω' :=
    fun m k ω' ↦ congrFun (outcomeCondExp_eq_comp sysW PW (linearGamma ϕW) ψWStar m k).symm ω'
  apply PiLp.ext fun i ↦ ?_
  have hA_app : AProj.toEuclideanLin (pooledLogisticScore sysW xPW θWStar ω) i =
      pooledLogisticScore sysW xPW θWStar ω 1 := by
    change ∑ j : Fin 2, AProj i j * pooledLogisticScore sysW xPW θWStar ω j = _
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [AProj]
  rw [PiLp.sub_apply]
  simp only [estFnG_def, estFnGStar_def, estFnGStarModel_def, WithLp.ofLp_sum, Finset.sum_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_one]
  have hm0 : (∑ k ∈ Finset.Icc (0 + 1) (1 + 1),
      ((@ite _ (ω ∈ sysW.overlineAZero 0) (Classical.propDecidable _)
          (H k ω * (boolInd (sysW.A 0 ω) - pModW 0 (sysW.histL 0 ω))) 0) •
          qOpt 0 k (sysW.histL 0 ω)) i -
      ∑ k ∈ Finset.Icc (0 + 1) (1 + 1),
        ((@ite _ (ω ∈ sysW.overlineAZero 0) (Classical.propDecidable _)
          ((H k ω - outcomeCondExpFn sysW PW (linearGamma ϕW) ψWStar 0 k (sysW.histL 0 ω)) *
            (boolInd (sysW.A 0 ω) - pModW 0 (sysW.histL 0 ω))) 0) •
          qOpt 0 k (sysW.histL 0 ω)) i) = 0 := by
    have hI0 : Finset.Icc (0 + 1) (1 + 1) = {1, 2} := by decide
    rw [hI0, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      hce 0 1 ω, hce 0 2 ω, he.1 ω, he.2.1 ω]
    simp
  have hI1 : Finset.Icc (1 + 1) (1 + 1) = {2} := by decide
  dsimp only [H] at hm0
  rw [hm0, zero_add, hI1, Finset.sum_singleton, Finset.sum_singleton, hA_app, hl]
  by_cases ha0 : a0Fn ω.1 ω.2.1 = false
  · have hm1 : ω ∈ sysW.overlineAZero 1 := (sysW_overlineAZero_one_iff ω).mpr ha0
    have hA1 : sysW.A 1 ω = a1Step ω.2.2.2.1 ω.2.2.1 := by
      rw [sysW_A_succ]; simp [a1Fn_def, ha0]
    have hp1 : pModW 1 (sysW.histL 1 ω) = if ω.2.2.2.1 then (3 : ℝ) / 4 else 1 / 4 := by
      cases he1 : ω.2.2.2.1 <;>
        simp [pModW_one, sysW_histL_apply, sysW_L_one, ha0, he1, rademacher_def]
    have hq1 : qOpt 1 2 (sysW.histL 1 ω) i = 1 := by
      dsimp only [qOpt, H]
      rw [hq.2.2 ω hm1]; fin_cases i <;> simp
    rw [ite_eq_left hm1, ite_eq_left hm1, ite_eq_left ha0, hce 1 2 ω, he.2.2 ω hm1, hA1, hp1,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hq1]
    ring
  · have hm1 : ω ∉ sysW.overlineAZero 1 := fun h ↦ ha0 ((sysW_overlineAZero_one_iff ω).mp h)
    rw [ite_eq_right hm1, ite_eq_right hm1, ite_eq_right ha0]
    simp

private lemma sysW_integral_estFnGZero_theta_eq_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    let H := mimickingHParam sysW (linearGamma ϕW) ψWStar
    let qOpt := qOptLinear sysW PW H ϕW
    let AProj : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]
    ∫ ω, (estFnG sysW (linearGamma ϕW) (logisticPropensity xPW θ) qOpt ψWStar ω -
      AProj.toEuclideanLin (pooledLogisticScore sysW xPW θ ω)) ∂PW = 0 := by
  classical
  intro H qOpt AProj
  have hH := sysW_H_eval
  have hq := sysW_qOptLinear_eval
  dsimp only at hq
  have huniv0 : ∀ ω : ΩW, ω ∈ sysW.overlineAZero 0 := fun _ j hj ↦ absurd hj (Nat.not_lt_zero j)
  apply PiLp.ext fun i ↦ ?_
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (Integrable.of_finite : Integrable (fun ω ↦
      estFnG sysW (linearGamma ϕW) (logisticPropensity xPW θ) qOpt ψWStar ω -
        AProj.toEuclideanLin (pooledLogisticScore sysW xPW θ ω)) PW)
  simp only [EuclideanSpace.coe_proj, PiLp.zero_apply] at hproj ⊢
  rw [← hproj, PW_def, integral_uniformFinMeasure]
  suffices hsum : ∑ ω : ΩW, (estFnG sysW (linearGamma ϕW) (logisticPropensity xPW θ) qOpt ψWStar ω -
      AProj.toEuclideanLin (pooledLogisticScore sysW xPW θ ω)) i = 0 by
    rw [hsum, mul_zero]
  have hterm : ∀ ω : ΩW, (estFnG sysW (linearGamma ϕW) (logisticPropensity xPW θ) qOpt ψWStar ω -
      AProj.toEuclideanLin (pooledLogisticScore sysW xPW θ ω)) i =
      ((H 1 ω * (boolInd (sysW.A 0 ω) - logisticPropensity xPW θ 0 (sysW.histL 0 ω))) *
          (toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) i) +
      ((H 2 ω * (boolInd (sysW.A 0 ω) - logisticPropensity xPW θ 0 (sysW.histL 0 ω))) *
          (toLp 2 ![1 / 2, -1 / 2] : EuclideanSpace ℝ (Fin 2)) i) +
      (if ω ∈ sysW.overlineAZero 1 then
        (H 2 ω - rademacher ω.2.2.2.1) *
          (boolInd (sysW.A 1 ω) - logisticPropensity xPW θ 1 (sysW.histL 1 ω))
       else 0) := fun ω ↦ by
    have hA_app : AProj.toEuclideanLin (pooledLogisticScore sysW xPW θ ω) i =
        pooledLogisticScore sysW xPW θ ω 1 := by
      change ∑ j : Fin 2, AProj i j * pooledLogisticScore sysW xPW θ ω j = _
      rw [Fin.sum_univ_two]
      fin_cases i <;> simp [AProj]
    have hscore1 : pooledLogisticScore sysW xPW θ ω 1 =
        if ω ∈ sysW.overlineAZero 1 then
          (boolInd (sysW.A 1 ω) - logisticPropensity xPW θ 1 (sysW.histL 1 ω)) *
            rademacher ω.2.2.2.1
        else 0 := by
      rw [pooledLogisticScore_def, nuisanceScoreSum_def, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [nuisanceTerm_def, Set.indicator_apply, PiLp.add_apply]
      rw [ite_eq_left (huniv0 ω), PiLp.smul_apply, smul_eq_mul, show xPW 0 (sysW.histL 0 ω) 1 = 0
        from rfl, mul_zero, zero_add]
      by_cases hm1 : ω ∈ sysW.overlineAZero 1
      · have ha0 := (sysW_overlineAZero_one_iff ω).mp hm1
        have hx11 : xPW 1 (sysW.histL 1 ω) 1 = rademacher ω.2.2.2.1 := by
          cases he1 : ω.2.2.2.1 <;>
            simp [xPW_def, sysW_histL_apply, sysW_L_one, ha0, he1, rademacher_def]
        rw [ite_eq_left hm1, PiLp.smul_apply, smul_eq_mul, hx11, ite_eq_left hm1]
      · rw [ite_eq_right hm1, PiLp.zero_apply, ite_eq_right hm1]
    have hI0 : Finset.Icc (0 + 1) (1 + 1) = {1, 2} := by decide
    have hI1 : Finset.Icc (1 + 1) (1 + 1) = {2} := by decide
    rw [PiLp.sub_apply, hA_app, hscore1]
    simp only [estFnG_def, WithLp.ofLp_sum, Finset.sum_apply]
    dsimp only [qOpt, H]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hI0, hI1, Finset.sum_pair (by decide),
      Finset.sum_singleton, ite_eq_left (huniv0 ω), ite_eq_left (huniv0 ω), PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hq.1 ω, hq.2.1 ω]
    by_cases hm1 : ω ∈ sysW.overlineAZero 1
    · have hq1 : qOpt 1 2 (sysW.histL 1 ω) i = 1 := by
        dsimp only [qOpt, H]
        rw [hq.2.2 ω hm1]; fin_cases i <;> simp
      rw [ite_eq_left hm1, ite_eq_left hm1, PiLp.smul_apply, smul_eq_mul, hq1]
      simp [hm1]; ring
    · rw [ite_eq_right hm1, ite_eq_right hm1, zero_smul, PiLp.zero_apply, sub_zero]
      simp [hm1]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ ω : ΩW, (H 1 ω * (boolInd (sysW.A 0 ω) -
      logisticPropensity xPW θ 0 (sysW.histL 0 ω))) *
      (toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) i) = 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun r₀ _ ↦
      Finset.sum_eq_zero fun r₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e₂ _ ↦ ?_
    rw [Fintype.sum_bool]
    have h0 : ∀ e₁ : Bool, (boolInd (sysW.A 0 (l₀, r₀, r₁, e₁, e₂)) -
        logisticPropensity xPW θ 0 (sysW.histL 0 (l₀, r₀, r₁, e₁, e₂))) =
        boolInd (a0Fn l₀ r₀) - logisticPropensity xPW θ 0 (sysW.histL 0 (l₀, r₀, r₁, true, true)) :=
      fun e₁ ↦ by congr 2; ext j; fin_cases j; rfl
    dsimp only [H]
    rw [hH.1 _, hH.1 _, h0 true, h0 false]
    simp [rademacher_def]; ring
  have hs2 : (∑ ω : ΩW, (H 2 ω * (boolInd (sysW.A 0 ω) -
      logisticPropensity xPW θ 0 (sysW.histL 0 ω))) *
      (toLp 2 ![1 / 2, -1 / 2] : EuclideanSpace ℝ (Fin 2)) i) = 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun r₀ _ ↦
      Finset.sum_eq_zero fun r₁ _ ↦ ?_
    have he2 : ∀ e₁ : Bool, (∑ e₂ : Bool,
        (H 2 (l₀, r₀, r₁, e₁, e₂) * (boolInd (sysW.A 0 (l₀, r₀, r₁, e₁, e₂)) -
          logisticPropensity xPW θ 0 (sysW.histL 0 (l₀, r₀, r₁, e₁, e₂)))) *
          (toLp 2 ![1 / 2, -1 / 2] : EuclideanSpace ℝ (Fin 2)) i) =
        2 * (rademacher e₁ * (boolInd (a0Fn l₀ r₀) -
          logisticPropensity xPW θ 0 (sysW.histL 0 (l₀, r₀, r₁, true, true))) *
          (toLp 2 ![1 / 2, -1 / 2] : EuclideanSpace ℝ (Fin 2)) i) := fun e₁ ↦ by
      rw [Fintype.sum_bool]
      have h0 : ∀ e₂ : Bool, (boolInd (sysW.A 0 (l₀, r₀, r₁, e₁, e₂)) -
          logisticPropensity xPW θ 0 (sysW.histL 0 (l₀, r₀, r₁, e₁, e₂))) =
          boolInd (a0Fn l₀ r₀) -
            logisticPropensity xPW θ 0 (sysW.histL 0 (l₀, r₀, r₁, true, true)) :=
        fun e₂ ↦ by congr 2; ext j; fin_cases j; rfl
      dsimp only [H]
      rw [hH.2 _, hH.2 _, h0 true, h0 false]
      cases e₁ <;> simp [rademacher_def] <;> ring
    simp_rw [he2, Fintype.sum_bool]
    simp [rademacher_def]; ring
  have hs3 : (∑ ω : ΩW, if ω ∈ sysW.overlineAZero 1 then
      (H 2 ω - rademacher ω.2.2.2.1) *
        (boolInd (sysW.A 1 ω) - logisticPropensity xPW θ 1 (sysW.histL 1 ω)) else 0) = 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun r₀ _ ↦
      Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun e₁ _ ↦ ?_
    rw [Fintype.sum_bool]
    have hm1 : (l₀, r₀, r₁, e₁, false) ∈ sysW.overlineAZero 1 ↔
        (l₀, r₀, r₁, e₁, true) ∈ sysW.overlineAZero 1 := by simp [sysW_overlineAZero_one_iff]
    have hl1 : sysW.histL 1 (l₀, r₀, r₁, e₁, false) = sysW.histL 1 (l₀, r₀, r₁, e₁, true) := by
      ext j; fin_cases j <;> rfl
    have hA1 : sysW.A 1 (l₀, r₀, r₁, e₁, false) = sysW.A 1 (l₀, r₀, r₁, e₁, true) := rfl
    dsimp only [H]
    rw [hH.2 _, hH.2 _, hm1, hl1, hA1]
    split_ifs <;> simp [rademacher_def]
  rw [hs1, hs2, hs3, add_zero, add_zero]

/-- Counterexample to the strict positive-definiteness claims in the proof of
Theorem `\ref{m-3or1e}` (`Webapp_opt_arxiv.tex` L157–158): on `sysW` with un-centered
`G = estFnG sysW (linearGamma ϕW) pModW qOpt ψWStar` and pooled-logistic score
`lDot = pooledLogisticScore sysW xPW θWStar`, ALL hypotheses of `theorem_3or1e_sandwich_posSemidef`
are satisfied with `G ≠ G^*`, non-zero projection `A = !![0, 1; 0, 1]`, and strict improvement
`Cov(G) - Cov(G₀) = !![3/32, 3/32; 3/32, 3/32] ≠ 0`, yet `G₀ = G^*` everywhere so BOTH
`Cov(G₀) - Cov(G^*)` (and its sandwich difference) AND the second term in `(\ref{esttheta1})`
equal `0` (positive semidefinite, NOT positive definite). -/
theorem erratum_webapp_3or1e_posDef_counterexample :
    let H := mimickingHParam sysW (linearGamma ϕW) ψWStar
    let qOpt := qOptLinear sysW PW H ϕW
    let G := estFnG sysW (linearGamma ϕW) pModW qOpt ψWStar
    let GStar := estFnGStar sysW PW (linearGamma ϕW) pModW qOpt ψWStar
    let lDot := pooledLogisticScore sysW xPW θWStar
    let Iθ := secondMomentMatrix PW lDot
    let Dψψ := estGStarDerivMatrix sysW PW ϕW qOpt
    let A := projMatrixG PW G lDot Iθ
    let G₀ := estFnGZero A G lDot
    let G0Family : EuclideanSpace ℝ (Fin 2) → ΩW → EuclideanSpace ℝ (Fin 2) :=
      fun θ ω ↦ estFnG sysW (linearGamma ϕW) (logisticPropensity xPW θ) qOpt ψWStar ω -
        A.toEuclideanLin (pooledLogisticScore sysW xPW θ ω)
    G ≠ GStar ∧
    IsUnit Iθ ∧
    IsUnit Dψψ.det ∧
    A = !![0, 1; 0, 1] ∧
    A ≠ 0 ∧
    G₀ = GStar ∧
    crossSecondMomentMatrix PW G₀ lDot = 0 ∧
    (estFnCovMatrix PW G - estFnCovMatrix PW G₀) = !![3 / 32, 3 / 32; 3 / 32, 3 / 32] ∧
    (estFnCovMatrix PW G - estFnCovMatrix PW G₀).PosSemidef ∧
    (estFnCovMatrix PW G₀ - estFnCovMatrix PW GStar) = 0 ∧
    (estFnCovMatrix PW G₀ - estFnCovMatrix PW GStar).PosSemidef ∧
    ¬ (estFnCovMatrix PW G₀ - estFnCovMatrix PW GStar).PosDef ∧
    (sandwichVar Dψψ (estFnCovMatrix PW G₀) - sandwichVar Dψψ (estFnCovMatrix PW GStar)) = 0 ∧
    (sandwichVar Dψψ (estFnCovMatrix PW G₀) -
      sandwichVar Dψψ (estFnCovMatrix PW GStar)).PosSemidef ∧
    ¬ (sandwichVar Dψψ (estFnCovMatrix PW G₀) -
      sandwichVar Dψψ (estFnCovMatrix PW GStar)).PosDef ∧
    HasFDerivAt (fun θ ↦ ∫ ω, G0Family θ ω ∂PW)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)) θWStar ∧
    (Dψψ⁻¹ * ((0 : Matrix (Fin 2) (Fin 2) ℝ) * Iθ⁻¹ *
      (0 : Matrix (Fin 2) (Fin 2) ℝ).transpose) * Dψψ⁻¹.transpose) = 0 ∧
    (Dψψ⁻¹ * ((0 : Matrix (Fin 2) (Fin 2) ℝ) * Iθ⁻¹ *
      (0 : Matrix (Fin 2) (Fin 2) ℝ).transpose) * Dψψ⁻¹.transpose).PosSemidef ∧
    ¬ (Dψψ⁻¹ * ((0 : Matrix (Fin 2) (Fin 2) ℝ) * Iθ⁻¹ *
      (0 : Matrix (Fin 2) (Fin 2) ℝ).transpose) * Dψψ⁻¹.transpose).PosDef := by
  intro H qOpt G GStar lDot Iθ Dψψ A G₀ G0Family
  have hAProj_eq : ∀ ω, G ω - GStar ω =
      (!![(0 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (lDot ω) :=
    sysW_estFnG_sub_estFnGStar_eq
  have hne : G ≠ GStar := by
    intro h
    let ω₀ : ΩW := (true, 3, 0, true, true)
    have hdiff := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hAProj_eq ω₀)
    have hA_val : (!![(0 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (lDot ω₀) 0 =
        lDot ω₀ 1 := by
      change ∑ j : Fin 2, (!![(0 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 j * lDot ω₀ j = _
      rw [Fin.sum_univ_two]; simp
    have hl1 : lDot ω₀ 1 = 1 / 4 := by
      rw [(pooledLogisticScore_sysW_eval ω₀).2]
      have ha0 : a0Fn true 3 = false := by decide
      have ha1 : a1Step true 0 = true := by decide
      rw [ite_eq_left ha0, ha1]
      dsimp only [ω₀]
      norm_num [boolInd_def, rademacher_def]
    rw [PiLp.sub_apply, h, sub_self, hA_val, hl1] at hdiff
    norm_num at hdiff
  have hIθ_eq : Iθ = !![3 / 16, 0; 0, 3 / 32] := sysW_pooledLogisticScore_secondMomentMatrix
  have hIθ_unit : IsUnit Iθ := sysW_pooledLogisticScore_isUnit
  have hDψψ_unit : IsUnit Dψψ.det := by
    rw [show Dψψ = estGStarDerivMatrix sysW PW ϕW qOpt from rfl, sysW_estGStarDerivMatrix_qOpt,
      Matrix.det_neg, Fintype.card_fin, Matrix.det_fin_two_of]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hqC_m : ∀ m ≤ 1, ∀ k, m < k → k ≤ 2 → Measurable (qOptConstW m k) := by
    intro m hm k _ hk
    interval_cases m <;> interval_cases k <;> exact measurable_const
  have hqC_b : ∀ m ≤ 1, ∀ k, m < k → k ≤ 2 → ∃ C : ℝ, ∀ u, ‖qOptConstW m k u‖ ≤ C := by
    intro m hm k _ hk
    refine ⟨‖qOptConstW m k (fun _ ↦ 0)‖, fun _ ↦ ?_⟩
    interval_cases m <;> interval_cases k <;> exact le_rfl
  have hγ_m : ∀ m ≤ 1, ∀ k, Measurable (linearGamma ϕW ψWStar m k) :=
    measurable_linearGamma (fun _ _ _ ↦ measurable_const) ψWStar
  have hx_m : ∀ m ≤ 1, Measurable (xPW m) := xPW_meas
  have hx_lp : ∀ m ≤ 1, MemLp (fun ω ↦ xPW m (sysW.histL m ω)) 2
      (PW.restrict (sysW.overlineAZero m)) := fun _ _ ↦ MemLp.of_discrete
  have hlDot_nuis : lDot ∈ nuisanceScoreSpace sysW PW pModW := by
    rw [show lDot = pooledLogisticScore sysW xPW θWStar from rfl,
      ← logisticPropensity_xPW_eq_pModW]
    exact pooledLogisticScore_mem_nuisanceScoreSpace sysW xPW θWStar hx_m hx_lp
  have hG_nuis : (fun ω ↦ G ω - GStar ω) ∈ nuisanceScoreSpace sysW PW pModW := by
    let A01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]
    rw [show (fun ω ↦ G ω - GStar ω) =
        fun ω ↦ A01.toEuclideanLin.toContinuousLinearMap (lDot ω) from funext hAProj_eq]
    exact continuousLinearMap_comp_mem_nuisanceScoreSpace sysW _ hlDot_nuis
  have hlDot_mean : ∫ ω, lDot ω ∂PW = 0 := by
    rw [show lDot = pooledLogisticScore sysW xPW θWStar from rfl]
    exact integral_pooledLogisticScore_eq_zero sysW xPW sysW_correctPropensity_logistic hx_m xPW_bdd
  have hG_mean : ∫ ω, G ω ∂PW = 0 := by
    rw [show G = estFnG sysW (linearGamma ϕW) pModW qOptConstW ψWStar from
      (estFnG_qOptConstW_eq pModW).symm]
    exact integral_estFnG_eq_zero sysW sysW_consistent sysW_nuc sysW_correctSNMM
      sysW_correctPropensity hγ_m hqC_m hqC_b (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
  have h3or1e := theorem_3or1e_sandwich_posSemidef sysW Dψψ sysW_consistent sysW_nuc
    sysW_correctSNMM sysW_correctPropensity hγ_m hqC_m hqC_b (fun _ _ ↦ MemLp.of_discrete)
    (fun _ _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ MemLp.of_discrete)
    MemLp.of_discrete hG_mean MemLp.of_discrete hlDot_mean hIθ_unit
    (by simpa only [estFnGStar_qOptConstW_eq] using hG_nuis) hlDot_nuis
  have hcross_star : crossSecondMomentMatrix PW GStar lDot = 0 := by
    rw [show GStar = estFnGStar sysW PW (linearGamma ϕW) pModW qOptConstW ψWStar from
      (estFnGStar_qOptConstW_eq pModW).symm]
    ext i j
    exact integral_estFnGStar_mul_nuisance_eq_zero sysW sysW_consistent sysW_nuc sysW_correctSNMM
      sysW_correctPropensity hγ_m hqC_m hqC_b (fun _ _ ↦ MemLp.of_discrete)
      (fun _ _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ MemLp.of_discrete) hlDot_nuis i j
  have hcross_G : crossSecondMomentMatrix PW G lDot =
      (!![(0 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * Iθ := by
    have hsplit : (fun ω ↦ G ω) = fun ω ↦
        GStar ω + (!![(0 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (lDot ω) :=
      funext fun ω ↦ by rw [← hAProj_eq ω]; abel
    have hlin := crossSecondMomentMatrix_toEuclideanLin_left (P := PW)
      (!![(0 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) lDot lDot MemLp.of_discrete
      MemLp.of_discrete
    ext i j
    simp only [crossSecondMomentMatrix_apply] at hlin ⊢
    have hG_eq : ∀ ω, G ω i * lDot ω j = GStar ω i * lDot ω j +
        (!![(0 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (lDot ω) i *
          lDot ω j := fun ω ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (congrFun hsplit ω)
      simp only [PiLp.add_apply] at hi
      rw [hi, add_mul]
    simp_rw [hG_eq]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    have hcz := congrFun (congrFun hcross_star i) j
    simp only [crossSecondMomentMatrix_apply, Matrix.zero_apply] at hcz
    have hlij := congrFun (congrFun hlin i) j
    change ∫ ω, _ * _ ∂PW = _ at hlij
    rw [hcz, zero_add, hlij]; rfl
  have hA_eq : A = !![0, 1; 0, 1] := by
    dsimp only [A]
    rw [projMatrixG_def, hcross_G, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hIθ_unit), Matrix.mul_one]
  have hA_ne : A ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [hA_eq] at h01
    norm_num at h01
  have hG₀_eq : G₀ = GStar := by
    ext ω i
    simp only [G₀, estFnGZero_def, hA_eq]
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hAProj_eq ω)
    simp only [PiLp.sub_apply] at hi
    change G ω i - (!![(0 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (lDot ω) i =
      GStar ω i
    linarith
  have hGStar_mean : ∫ ω, GStar ω ∂PW = 0 := by
    rw [show GStar = estFnGStar sysW PW (linearGamma ϕW) pModW qOptConstW ψWStar from
      (estFnGStar_qOptConstW_eq pModW).symm]
    exact integral_estFnGStar_eq_zero sysW sysW_consistent sysW_nuc sysW_correctSNMM
      sysW_correctPropensity hγ_m hqC_m hqC_b (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
  have hG_sub_G₀ :
      estFnCovMatrix PW G - estFnCovMatrix PW G₀ = !![3 / 32, 3 / 32; 3 / 32, 3 / 32] := by
    rw [estFnCovMatrix_eq_secondMomentMatrix MemLp.of_discrete hG_mean,
      estFnCovMatrix_eq_secondMomentMatrix MemLp.of_discrete (by rw [hG₀_eq]; exact hGStar_mean)]
    have horth : ∀ i j : Fin 2, ∫ ω, G₀ ω i * (G ω j - G₀ ω j) ∂PW = 0 := fun i j ↦ by
      have hdiff : ∀ ω, G ω j - G₀ ω j = A.toEuclideanLin (lDot ω) j := fun ω ↦ by
        simp only [G₀, estFnGZero_def, PiLp.sub_apply, sub_sub_cancel]; rfl
      simp_rw [hdiff]
      have hlin := congrFun (congrFun (crossSecondMomentMatrix_toEuclideanLin_left (P := PW) A
        lDot G₀ MemLp.of_discrete MemLp.of_discrete) j) i
      simp only [crossSecondMomentMatrix_apply] at hlin
      have hcomm : ∫ ω, G₀ ω i * A.toEuclideanLin (lDot ω) j ∂PW =
          ∫ ω, A.toEuclideanLin (lDot ω) j * G₀ ω i ∂PW :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
      rw [hcomm, hlin, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : crossSecondMomentMatrix PW lDot G₀ k i = 0 := by
        have h0 := congrFun (congrFun h3or1e.1 i) k
        simp only [crossSecondMomentMatrix_apply, Matrix.zero_apply] at h0 ⊢
        dsimp only [G₀, A, Iθ] at h0 ⊢
        rw [← h0]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
      rw [hk0, mul_zero]
    rw [secondMomentMatrix_sub_eq_of_orthogonal MemLp.of_discrete MemLp.of_discrete horth,
      show (fun ω ↦ G ω - G₀ ω) = fun ω ↦ A.toEuclideanLin (lDot ω) from
        funext fun ω ↦ by simp only [G₀, estFnGZero_def]; exact sub_sub_cancel _ _,
      secondMomentMatrix_toEuclideanLin (P := PW) A lDot MemLp.of_discrete, hA_eq,
      show secondMomentMatrix PW lDot = Iθ from rfl, hIθ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hcov_diff : estFnCovMatrix PW G₀ - estFnCovMatrix PW GStar = 0 := by rw [hG₀_eq, sub_self]
  have hsw_diff : sandwichVar Dψψ (estFnCovMatrix PW G₀) -
      sandwichVar Dψψ (estFnCovMatrix PW GStar) = 0 := by rw [hG₀_eq, sub_self]
  have hfderiv : HasFDerivAt (fun θ ↦ ∫ ω, G0Family θ ω ∂PW)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)) θWStar := by
    have hzero : (fun θ ↦ ∫ ω, G0Family θ ω ∂PW) = fun _ ↦ 0 := funext fun θ ↦ by
      change ∫ ω, (estFnG sysW (linearGamma ϕW) (logisticPropensity xPW θ) qOpt ψWStar ω -
        A.toEuclideanLin (pooledLogisticScore sysW xPW θ ω)) ∂PW = 0
      rw [hA_eq]
      exact sysW_integral_estFnGZero_theta_eq_zero θ
    rw [hzero, show Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 from by
      ext v i; simp]
    exact hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) θWStar
  have h2term : Dψψ⁻¹ * ((0 : Matrix (Fin 2) (Fin 2) ℝ) * Iθ⁻¹ *
      (0 : Matrix (Fin 2) (Fin 2) ℝ).transpose) * Dψψ⁻¹.transpose = 0 := by simp
  refine ⟨hne, hIθ_unit, hDψψ_unit, hA_eq, hA_ne, hG₀_eq, h3or1e.1, hG_sub_G₀, h3or1e.2.1,
    hcov_diff, (by rw [hcov_diff]; exact Matrix.PosSemidef.zero),
    (by rw [hcov_diff]; exact not_posDef_zero_matrix),
    hsw_diff, (by rw [hsw_diff]; exact Matrix.PosSemidef.zero),
    (by rw [hsw_diff]; exact not_posDef_zero_matrix),
    hfderiv, h2term, (by rw [h2term]; exact Matrix.PosSemidef.zero),
    (by rw [h2term]; exact not_posDef_zero_matrix)⟩

end Theorem3or1eErratum

end Papers.arxiv_2106_12677

end
