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

public import Papers.arxiv_2106_12677.EndOfStudyOptimal

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Optimality Theorems for End-of-Study Coarse SNMMs

Formalization under standard Lean axioms of the optimal estimating-equation orthogonality and
asymptotic sandwich-variance Loewner optimality theorems of Web-Appendix B (``)
of Judith J. Lok, *Optimal estimation of coarse structural nested mean models with application to
initiating ART in HIV infected patients* (`arXiv:2106.12677`).

## Main declarations

- `ae_restrict_overlineAZero_of_ae_restrict_succ`, `qOptLinearYend_bdd`.
- `qoptHH2Yend_optimality_eq`, `qoptHH2Yend_sandwichVariance_le`,
  `deltaVecLinearYendFn_submodel`, `qOptLinearYend_submodel`, `qoptHH2Yend_submodel`.
- `qoptHHYend_optimality_eq`, `qoptHHYend_sandwichVariance_le`, `qoptHHYend_exART3_submodel`.

## Source correspondence

- Web-Appendix B (``): Eq. `(\ref{qoptYend})`, Theorem `B\ref{qoptHH2Yend}`, and
  Theorem `B\ref{qoptHHYend}`, proved under standard Lean axioms.

## Formalization Notes

See `Webapp_opt_arxiv.tex` L611–619 (spurious leading minus sign in cross-moment derivation
following Eq. `(\ref{mixYend})`) recorded in `README.md#formalization-notes` and demonstrated
on `sysW.toEndOfStudy` in `WitnessErrata.lean` (`erratum_webapp_mix_sign_endOfStudy`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

section OptimalEstimatingEquationsYend
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (esys : EndOfStudySNMMProcess K Ω Cov)

/-- Transfer a `σ(\overline{L}_m)`-measurable a.e. property from `\overline{A}_m = \overline{0}`
to `\overline{A}_{m-1} = \overline{0}` when `p(m) < 1` a.e. -/
theorem ae_restrict_overlineAZero_of_ae_restrict_succ {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (hm : m ≤ K)
    (hp_lt_one : ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), endPropensityCondExp esys P m ω < 1)
    {S : Set Ω} (hS : MeasurableSet[esys.sigmaL m] S)
    (h_succ : ∀ᵐ ω ∂(P.restrict (esys.overlineAZero (m + 1))), ω ∈ S) :
    ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), ω ∈ S := by
  let μ := P.restrict (esys.overlineAZero m)
  have hm1_s := esys.sigmaG_le (m + 1) _ (esys.measurableSet_overlineAZero_sigmaG (m + 1))
  have hT_mL : MeasurableSet[esys.sigmaL m] Sᶜ := hS.compl
  have hT_s : MeasurableSet Sᶜ := esys.sigmaL_le m _ hT_mL
  have hμ1 :
      P.restrict (esys.overlineAZero (m + 1)) = μ.restrict (esys.overlineAZero (m + 1)) := by
    rw [Measure.restrict_restrict hm1_s,
      Set.inter_eq_left.mpr (esys.overlineAZero_antitone (Nat.le_succ m))]
  have hind0 :
      ((esys.overlineAZero (m + 1)).indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ.restrict Sᶜ] 0 := by
    have h_ae : ∀ᵐ ω ∂μ, ω ∈ esys.overlineAZero (m + 1) → ω ∈ S :=
      (ae_restrict_iff' hm1_s).mp (hμ1 ▸ h_succ)
    refine (ae_restrict_iff' hT_s).mpr (h_ae.mono fun ω hω hωT ↦ ?_)
    by_cases hmem : ω ∈ esys.overlineAZero (m + 1)
    · exact absurd (hω hmem) hωT
    · simp [hmem]
  have h_int_zero : ∫ ω in Sᶜ, (1 - endPropensityCondExp esys P m ω) ∂μ = 0 := by
    have hce := (condExpOn_overlineAZero_one_events esys (P := P) hm).2
    rw [← setIntegral_congr_ae hT_s (hce.mono fun _ h _ ↦ h), condExpOn_def,
      setIntegral_condExp (esys.sigmaL_le m) ((integrable_const (1 : ℝ)).indicator hm1_s)
        hT_mL,
      integral_congr_ae hind0]
    simp
  have hp_int : IntegrableOn (fun ω ↦ 1 - endPropensityCondExp esys P m ω) Sᶜ μ :=
    ((integrable_const (1 : ℝ)).sub integrable_condExp).integrableOn
  have hp_nn : 0 ≤ᵐ[μ.restrict Sᶜ] fun ω ↦ 1 - endPropensityCondExp esys P m ω :=
    ae_restrict_of_ae (hp_lt_one.mono fun ω hω ↦ sub_nonneg.mpr hω.le)
  have h_ae_zero : (fun ω ↦ 1 - endPropensityCondExp esys P m ω) =ᵐ[μ.restrict Sᶜ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hp_nn hp_int).mp h_int_zero
  filter_upwards [hp_lt_one, (ae_restrict_iff' hT_s).mp h_ae_zero] with ω hlt hz
  by_contra hnotS
  have hzero := hz hnotS
  simp only [Pi.zero_apply] at hzero
  linarith

/-- Almost-everywhere boundedness of the optimal weight `qOptLinearYend` under bounded features,
propensity strictly below `1`, and uniformly positive conditional variance. -/
theorem qOptLinearYend_bdd {P : Measure Ω} [IsFiniteMeasure P] (H : Ω → ℝ)
    {ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖ϕ m (esys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      endPropensityCondExp esys P m ω < 1)
    (hvar_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ε ≤ varCondExpYend esys P H m ω) :
    ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖qOptLinearYend esys P H ϕ m (esys.histL m ω)‖ ≤ C := fun m hm ↦ by
  obtain ⟨Cϕ, hCϕ⟩ := hϕ_bdd m hm
  obtain ⟨CΦ, hCΦ⟩ := bdd_realizedLinearFeatureYend_of_bdd esys hϕ_bdd
  obtain ⟨ε, hε, hV⟩ := hvar_pos m hm
  have hce_bdd : ∀ j : Fin p, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      |condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
        (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j) ω| ≤ max CΦ 0 := fun j ↦ by
    let g := condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
      (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j)
    have hS : MeasurableSet[esys.sigmaL m] {ω | |g ω| ≤ max CΦ 0} :=
      (continuous_abs.measurable.comp (stronglyMeasurable_condExpOn _ _ _ _).measurable)
        measurableSet_Iic
    have h_succ : ∀ᵐ ω ∂(P.restrict (esys.overlineAZero (m + 1))), |g ω| ≤ max CΦ 0 := by
      dsimp only [g]; rw [condExpOn_def]
      exact ae_bdd_abs_condExp_of_ae_bdd_abs (m := esys.sigmaL m) (ae_restrict_of_ae
        (hCΦ.mono fun ω hω ↦ (PiLp.norm_apply_le _ j).trans (hω.trans (le_max_left _ _))))
    exact ae_restrict_overlineAZero_of_ae_restrict_succ esys hm (hp_lt_one m hm) hS h_succ
  refine ⟨ε⁻¹ * √((p : ℝ) * (max Cϕ 0 + max CΦ 0) ^ 2), ?_⟩
  filter_upwards [hCϕ, hV, Filter.eventually_all.mpr hce_bdd] with ω hϕω hVω hceω
  have hdelta_le : ‖deltaVecLinearYendFn esys P ϕ m (esys.histL m ω)‖ ≤
      √((p : ℝ) * (max Cϕ 0 + max CΦ 0) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hcoord : ∀ j : Fin p,
        ‖deltaVecLinearYendFn esys P ϕ m (esys.histL m ω) j‖ ^ 2 ≤
          (max Cϕ 0 + max CΦ 0) ^ 2 :=
      fun j ↦ by
        rw [Real.norm_eq_abs, sq_abs, deltaVecLinearYendFn_apply]
        have hsum : |ϕ m (esys.histL m ω) j - condExpOn (esys.overlineAZero (m + 1))
            (esys.sigmaL m) P (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j) ω| ≤
            max Cϕ 0 + max CΦ 0 := (abs_sub _ _).trans (add_le_add
          ((PiLp.norm_apply_le _ j).trans (hϕω.trans (le_max_left _ _))) (hceω j))
        have h_ab := abs_le.mp hsum; nlinarith
    calc ∑ j : Fin p, ‖deltaVecLinearYendFn esys P ϕ m (esys.histL m ω) j‖ ^ 2
        ≤ ∑ _j : Fin p, (max Cϕ 0 + max CΦ 0) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (p : ℝ) * (max Cϕ 0 + max CΦ 0) ^ 2 := by simp
  have hv_comp : varCondExpYendFn esys P H m (esys.histL m ω) = varCondExpYend esys P H m ω :=
    congrFun (varCondExpYend_eq_comp esys P H m).symm ω
  rw [qOptLinearYend_apply, norm_smul, Real.norm_eq_abs, hv_comp,
    abs_of_nonneg (inv_nonneg.mpr (hε.le.trans hVω))]
  exact mul_le_mul ((inv_anti₀ hε) hVω) hdelta_le (norm_nonneg _) (inv_nonneg.mpr hε.le)

private lemma memLp_mimickingHYendParam_linear {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_meas : ∀ m ≤ K, Measurable (ϕ m))
    (hϕ_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖ϕ m (esys.histL m ω)‖ ≤ C)
    (hY_lp : MemLp esys.Y 2 P) (ψ : EuclideanSpace ℝ (Fin p)) :
    MemLp (mimickingHYendParam esys (linearGammaYend ϕ) ψ) 2 P := by
  obtain ⟨CΦ, hCΦ⟩ := bdd_realizedLinearFeatureYend_of_bdd esys hϕ_bdd
  have hinner_lp : MemLp (fun ω ↦ ⟪ψ, realizedLinearFeatureYend esys ϕ ω⟫_ℝ) 2 P :=
    MemLp.of_bound (((innerSL ℝ ψ).continuous.measurable.comp
      (measurable_realizedLinearFeatureYend esys hϕ_meas)).aestronglyMeasurable)
      (‖ψ‖ * max CΦ 0) (hCΦ.mono fun ω hω ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hω.trans (le_max_left _ _)) (norm_nonneg _)))
  exact (hY_lp.sub hinner_lp).ae_eq (Eventually.of_forall fun ω ↦
    (mimickingHYendParam_linear_eq esys ϕ ψ ω).symm)

/-- Orthogonality / optimality equation for a general linear model
`\gamma_\psi = \langle \psi, \phi \rangle`. -/
theorem qoptHH2Yend_optimality_eq [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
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
    estGStarYendCrossMatrix esys P (linearGammaYend ϕ) pMod q
        (fun m hl ↦ -qOptLinearYend esys P H ϕ m hl) ψStar =
      estGStarYendDerivMatrix esys P ϕ q := by
  intro H; ext i j
  have hH_lp := memLp_mimickingHYendParam_linear esys hϕ_meas hϕ_bdd hY_lp ψStar
  have hopt_bdd := qOptLinearYend_bdd esys H hϕ_bdd hp_lt_one hvar_pos
  have hneg_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖-qOptLinearYend esys P H ϕ m (esys.histL m ω)‖ ≤ C := fun m hm ↦ by
    obtain ⟨C, hC⟩ := hopt_bdd m hm
    exact ⟨C, hC.mono fun ω hω ↦ (norm_neg _).trans_le hω⟩
  have hq₂_m : ∀ m ≤ K, Measurable (fun hl ↦ -qOptLinearYend esys P H ϕ m hl) :=
    fun m hm ↦ (measurable_qOptLinearYend esys P H hϕ_meas hm).neg
  have hcross := estGStarYendCrossMatrix_eq
    (q₂ := fun m hl ↦ -qOptLinearYend esys P H ϕ m hl) esys hcons hnuc hmod hpMod hHH
    (fun m hm ↦ measurable_linearGammaYend hϕ_meas ψStar m hm)
    hq_meas hq_bdd hq₂_m hneg_bdd hY0_int hYm_int hH_lp i j
  rw [hcross, estGStarYendDerivMatrix_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm_s := esys.sigmaG_le m _ (esys.measurableSet_overlineAZero_sigmaG m)
  obtain ⟨ε, hε, hV⟩ := hvar_pos m hmK
  rw [← integral_neg]
  refine setIntegral_congr_ae hm_s (((ae_restrict_iff' hm_s).mp hV).mono fun ω hV_imp hmem ↦ ?_)
  have hVω := hV_imp hmem
  have hv_comp : varCondExpYendFn esys P H m (esys.histL m ω) = varCondExpYend esys P H m ω :=
    congrFun (varCondExpYend_eq_comp esys P H m).symm ω
  have hne : varCondExpYend esys P H m ω ≠ 0 := (hε.trans_le hVω).ne'
  simp only [PiLp.neg_apply, qOptLinearYend_apply, PiLp.smul_apply, smul_eq_mul, hv_comp]
  rw [show q m (esys.histL m ω) i *
        -((varCondExpYend esys P H m ω)⁻¹ *
          deltaVecLinearYendFn esys P ϕ m (esys.histL m ω) j) *
        endPropensityCondExp esys P m ω * (1 - endPropensityCondExp esys P m ω) *
        varCondExpYend esys P H m ω =
      -(q m (esys.histL m ω) i * endPropensityCondExp esys P m ω *
        (1 - endPropensityCondExp esys P m ω) *
        deltaVecLinearYendFn esys P ϕ m (esys.histL m ω) j *
        ((varCondExpYend esys P H m ω)⁻¹ * varCondExpYend esys P H m ω)) from by ring,
    inv_mul_cancel₀ hne, mul_one]

private lemma dotProduct_crossMatrix_mulVec {P : Measure Ω}
    {G₁ G₂ : Ω → EuclideanSpace ℝ (Fin p)} (hG₁ : MemLp G₁ 2 P) (hG₂ : MemLp G₂ 2 P)
    (u₁ u₂ : Fin p → ℝ) :
    u₁ ⬝ᵥ (fun i j ↦ ∫ ω, G₁ ω i * G₂ ω j ∂P) *ᵥ u₂ =
      ∫ ω, (∑ i : Fin p, u₁ i * G₁ ω i) * (∑ j : Fin p, u₂ j * G₂ ω j) ∂P := by
  have hprod_int : ∀ i j : Fin p, Integrable (fun ω ↦ u₁ i * u₂ j * (G₁ ω i * G₂ ω j)) P :=
    fun i j ↦ (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG₁).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hG₂)).const_mul _
  simp only [dotProduct, Matrix.mulVec]
  have hsum_j : ∀ i : Fin p, u₁ i * ∑ j : Fin p, (∫ ω, G₁ ω i * G₂ ω j ∂P) * u₂ j =
      ∫ ω, ∑ j : Fin p, u₁ i * u₂ j * (G₁ ω i * G₂ ω j) ∂P := fun i ↦ by
    rw [Finset.mul_sum, integral_finsetSum _ fun j _ ↦ hprod_int i j]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show u₁ i * ((∫ ω, G₁ ω i * G₂ ω j ∂P) * u₂ j) =
          (u₁ i * u₂ j) * ∫ ω, G₁ ω i * G₂ ω j ∂P from by ring,
        ← MeasureTheory.integral_const_mul]
  simp_rw [hsum_j]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sandwichVariance_optimal_sub_posSemidef {P : Measure Ω}
    {G G_opt : Ω → EuclideanSpace ℝ (Fin p)} (hG : MemLp G 2 P) (hG_opt : MemLp G_opt 2 P)
    {D D_opt : Matrix (Fin p) (Fin p) ℝ} (hD : IsUnit D.det) (hD_opt : IsUnit D_opt.det)
    (hCross : (fun i j ↦ ∫ ω, G ω i * (-G_opt ω j) ∂P) = D)
    (hCross_opt : (fun i j ↦ ∫ ω, G_opt ω i * (-G_opt ω j) ∂P) = D_opt) :
    let S : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ ∫ ω, G ω i * G ω j ∂P
    let S_opt : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ ∫ ω, G_opt ω i * G_opt ω j ∂P
    (sandwichVariance D S - sandwichVariance D_opt S_opt).PosSemidef := by
  intro S S_opt
  have hS_symm : S.transpose = S := by
    ext i j; simp only [S]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hSopt_symm : S_opt.transpose = S_opt := by
    ext i j; simp only [S_opt]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hDopt_eq : D_opt = -S_opt := by
    rw [← hCross_opt]; ext i j; simp only [S_opt, mul_neg, integral_neg]; rfl
  have hDopt_symm : D_opt.transpose = D_opt := by rw [hDopt_eq, Matrix.transpose_neg, hSopt_symm]
  have hHerm : (sandwichVariance D S - sandwichVariance D_opt S_opt).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      sandwichVariance_def, sandwichVariance_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS_symm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSopt_symm]
    simp_rw [Matrix.mul_assoc]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v ↦ ?_⟩
  let u₁ := D⁻¹.transpose *ᵥ v
  let u₂ := D_opt⁻¹.transpose *ᵥ v
  have hquad_sw : ∀ (A M : Matrix (Fin p) (Fin p) ℝ), v ⬝ᵥ (sandwichVariance A M) *ᵥ v =
      (A⁻¹.transpose *ᵥ v) ⬝ᵥ M *ᵥ (A⁻¹.transpose *ᵥ v) := fun A M ↦ by
    rw [sandwichVariance_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hDu₁ : D.transpose *ᵥ u₁ = v := by
    rw [show u₁ = D⁻¹.transpose *ᵥ v from rfl, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul D hD, Matrix.transpose_one, Matrix.one_mulVec]
  have hSopt_neg : S_opt = -D_opt.transpose := by rw [hDopt_symm, hDopt_eq, neg_neg]
  have hSopt_u₂ : S_opt *ᵥ u₂ = -v := by
    rw [hSopt_neg, Matrix.neg_mulVec, show u₂ = D_opt⁻¹.transpose *ᵥ v from rfl,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul D_opt hD_opt,
      Matrix.transpose_one, Matrix.one_mulVec]
  have hCross_mat : (fun i j ↦ ∫ ω, G ω i * G_opt ω j ∂P) = -D := by
    rw [← hCross]; ext i j
    change ∫ ω, G ω i * G_opt ω j ∂P = -∫ ω, G ω i * (-G_opt ω j) ∂P
    simp only [mul_neg, integral_neg, neg_neg]
  have hcross_val : u₁ ⬝ᵥ (fun i j ↦ ∫ ω, G ω i * G_opt ω j ∂P) *ᵥ u₂ = -(v ⬝ᵥ u₂) := by
    rw [hCross_mat, Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hDu₁]
  have hopt_val : u₂ ⬝ᵥ S_opt *ᵥ u₂ = -(v ⬝ᵥ u₂) := by
    rw [hSopt_u₂, dotProduct_neg, dotProduct_comm]
  let f₁ : Ω → ℝ := fun ω ↦ ∑ i : Fin p, u₁ i * G ω i
  let f₂ : Ω → ℝ := fun ω ↦ ∑ j : Fin p, u₂ j * G_opt ω j
  have hf₁_lp : MemLp f₁ 2 P :=
    memLp_finsetSum _ fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG).const_mul _
  have hf₂_lp : MemLp f₂ 2 P :=
    memLp_finsetSum _ fun j _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hG_opt).const_mul _
  have h11 : u₁ ⬝ᵥ S *ᵥ u₁ = ∫ ω, f₁ ω * f₁ ω ∂P := dotProduct_crossMatrix_mulVec hG hG u₁ u₁
  have h22 : u₂ ⬝ᵥ S_opt *ᵥ u₂ = ∫ ω, f₂ ω * f₂ ω ∂P :=
    dotProduct_crossMatrix_mulVec hG_opt hG_opt u₂ u₂
  have h12 : u₁ ⬝ᵥ (fun i j ↦ ∫ ω, G ω i * G_opt ω j ∂P) *ᵥ u₂ = ∫ ω, f₁ ω * f₂ ω ∂P :=
    dotProduct_crossMatrix_mulVec hG hG_opt u₁ u₂
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hquad_sw D S, hquad_sw D_opt S_opt]
  change 0 ≤ u₁ ⬝ᵥ S *ᵥ u₁ - u₂ ⬝ᵥ S_opt *ᵥ u₂
  rw [show u₁ ⬝ᵥ S *ᵥ u₁ - u₂ ⬝ᵥ S_opt *ᵥ u₂ =
      (u₁ ⬝ᵥ S *ᵥ u₁ - 2 * (u₁ ⬝ᵥ (fun i j ↦ ∫ ω, G ω i * G_opt ω j ∂P) *ᵥ u₂)) +
        u₂ ⬝ᵥ S_opt *ᵥ u₂ by linarith [hcross_val, hopt_val]]
  have hint1 : Integrable (fun ω ↦ f₁ ω * f₁ ω) P := hf₁_lp.integrable_mul hf₁_lp
  have hint2 : Integrable (fun ω ↦ 2 * (f₁ ω * f₂ ω)) P :=
    (hf₁_lp.integrable_mul hf₂_lp).const_mul 2
  have hint3 : Integrable (fun ω ↦ f₂ ω * f₂ ω) P := hf₂_lp.integrable_mul hf₂_lp
  have hcomb : (∫ ω, f₁ ω * f₁ ω ∂P - 2 * ∫ ω, f₁ ω * f₂ ω ∂P) + ∫ ω, f₂ ω * f₂ ω ∂P =
      ∫ ω, (f₁ ω - f₂ ω) ^ 2 ∂P := by
    have h_add := integral_add (hint1.sub hint2) hint3
    have h_sub := integral_sub hint1 hint2
    simp only [Pi.sub_apply] at h_add h_sub
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ show (f₁ ω - f₂ ω) ^ 2 =
        (f₁ ω * f₁ ω - 2 * (f₁ ω * f₂ ω)) + f₂ ω * f₂ ω by ring),
      h_add, h_sub, integral_const_mul 2]
  rw [h11, h12, h22, hcomb]; exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Asymptotic sandwich-variance Loewner optimality for `qOptLinearYend` under
homoscedasticity. -/
theorem qoptHH2Yend_sandwichVariance_le [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ϕ q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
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
    (hY_lp : MemLp esys.Y 2 P)
    (hDq : IsUnit (estGStarYendDerivMatrix esys P ϕ q).det)
    (hDopt : IsUnit (estGStarYendDerivMatrix esys P ϕ
      (qOptLinearYend esys P (mimickingHYendParam esys (linearGammaYend ϕ) ψStar) ϕ)).det) :
    let H := mimickingHYendParam esys (linearGammaYend ϕ) ψStar
    let qOpt := qOptLinearYend esys P H ϕ
    (sandwichVariance (estGStarYendDerivMatrix esys P ϕ q)
        (estGStarYendVarMatrix esys P (linearGammaYend ϕ) pMod q ψStar) -
      sandwichVariance (estGStarYendDerivMatrix esys P ϕ qOpt)
        (estGStarYendVarMatrix esys P (linearGammaYend ϕ) pMod qOpt ψStar)).PosSemidef := by
  intro H qOpt
  have hH_lp := memLp_mimickingHYendParam_linear esys hϕ_meas hϕ_bdd hY_lp ψStar
  have hγ_m : ∀ m ≤ K, Measurable (linearGammaYend ϕ ψStar m) :=
    measurable_linearGammaYend hϕ_meas ψStar
  have hqOpt_m : ∀ m ≤ K, Measurable (qOpt m) :=
    fun m hm ↦ measurable_qOptLinearYend esys P H hϕ_meas hm
  have hqOpt_b := qOptLinearYend_bdd esys H hϕ_bdd hp_lt_one hvar_pos
  have hG_lp := memLp_estFnGStarYend esys hpMod hγ_m hq_meas hq_bdd hH_lp
  have hGopt_lp := memLp_estFnGStarYend esys hpMod hγ_m hqOpt_m hqOpt_b hH_lp
  have hneg_eq : ∀ q' : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p),
      ∀ ω j, estFnGStarYend esys P (linearGammaYend ϕ) pMod (fun m hl ↦ -q' m hl) ψStar ω j =
        -estFnGStarYend esys P (linearGammaYend ϕ) pMod q' ψStar ω j := fun q' ω j ↦ by
    simp only [estFnGStarYend_def, estFnGStarModelYend_def, WithLp.ofLp_sum, Finset.sum_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmem : ω ∈ esys.overlineAZero m <;> simp [hmem, smul_neg]
  have hCross :
      (fun i j ↦ ∫ ω, estFnGStarYend esys P (linearGammaYend ϕ) pMod q ψStar ω i *
        (-estFnGStarYend esys P (linearGammaYend ϕ) pMod qOpt ψStar ω j) ∂P) =
      estGStarYendDerivMatrix esys P ϕ q := by
    have hopt := qoptHH2Yend_optimality_eq esys hcons hnuc hmod hpMod hHH hϕ_meas hϕ_bdd hq_meas
      hq_bdd hp_lt_one hvar_pos hY0_int hYm_int hY_lp
    rw [← hopt]; ext i j; simp only [estGStarYendCrossMatrix_apply]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [← hneg_eq qOpt ω j]
  have hCross_opt :
      (fun i j ↦ ∫ ω, estFnGStarYend esys P (linearGammaYend ϕ) pMod qOpt ψStar ω i *
        (-estFnGStarYend esys P (linearGammaYend ϕ) pMod qOpt ψStar ω j) ∂P) =
      estGStarYendDerivMatrix esys P ϕ qOpt := by
    have hopt := qoptHH2Yend_optimality_eq esys hcons hnuc hmod hpMod hHH hϕ_meas hϕ_bdd hqOpt_m
      hqOpt_b hp_lt_one hvar_pos hY0_int hYm_int hY_lp
    rw [← hopt]; ext i j; simp only [estGStarYendCrossMatrix_apply]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [← hneg_eq qOpt ω j]
  exact sandwichVariance_optimal_sub_posSemidef hG_lp hGopt_lp hDq hDopt hCross hCross_opt

/-- Coordinate selection commutes with the optimal score contrast `deltaVecLinearYendFn`. -/
lemma deltaVecLinearYendFn_submodel {r : ℕ} (P : Measure Ω)
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (ι : Fin r → Fin p)
    (m : ℕ) (ω : Ω) (i : Fin r) :
    deltaVecLinearYendFn esys P
        (fun m' hl ↦ toLp 2 fun j : Fin r ↦ ϕ m' hl (ι j)) m (esys.histL m ω) i =
      deltaVecLinearYendFn esys P ϕ m (esys.histL m ω) (ι i) := by
  have hreal : (fun ω' ↦ realizedLinearFeatureYend esys
      (fun m' hl ↦ toLp 2 fun j : Fin r ↦ ϕ m' hl (ι j)) ω' i) =
      fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' (ι i) := by
    ext ω'; rw [realizedLinearFeatureYend_def, realizedLinearFeatureYend_def]
    split_ifs <;> simp
  simp only [deltaVecLinearYendFn_apply, hreal]

/-- Coordinate selection commutes with the optimal estimating weight `qOptLinearYend`. -/
lemma qOptLinearYend_submodel {r : ℕ} (P : Measure Ω) (H : Ω → ℝ)
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (ι : Fin r → Fin p)
    (m : ℕ) (ω : Ω) (i : Fin r) :
    qOptLinearYend esys P H
        (fun m' hl ↦ toLp 2 fun j : Fin r ↦ ϕ m' hl (ι j)) m (esys.histL m ω) i =
      qOptLinearYend esys P H ϕ m (esys.histL m ω) (ι i) := by
  simp only [qOptLinearYend_apply, PiLp.smul_apply, smul_eq_mul, deltaVecLinearYendFn_submodel]

/-- Submodel optimality by selecting or deleting rows of `\vec{\Delta}_m`. -/
theorem qoptHH2Yend_submodel [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {r : ℕ}
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (ι : Fin r → Fin p)
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {ψSubStar : EuclideanSpace ℝ (Fin r)}
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P
      (linearGammaYend (fun m hl ↦ toLp 2 fun j : Fin r ↦ ϕ m hl (ι j))) ψSubStar)
    (hpMod : IsCorrectPropensityModelYend esys P pMod)
    (hHH : IsHomoscedasticYend esys P (mimickingHYendParam esys
      (linearGammaYend (fun m hl ↦ toLp 2 fun j : Fin r ↦ ϕ m hl (ι j))) ψSubStar))
    (hϕ_meas : ∀ m ≤ K, Measurable (ϕ m))
    (hϕ_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖ϕ m (esys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      endPropensityCondExp esys P m ω < 1)
    (hvar_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ε ≤ varCondExpYend esys P (mimickingHYendParam esys (linearGammaYend
        (fun m hl ↦ toLp 2 fun j : Fin r ↦ ϕ m hl (ι j))) ψSubStar) m ω)
    (hY0_int : Integrable esys.Y0 P) (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hY_lp : MemLp esys.Y 2 P) :
    let ϕSub : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin r) :=
      fun m hl ↦ toLp 2 fun j : Fin r ↦ ϕ m hl (ι j)
    let H := mimickingHYendParam esys (linearGammaYend ϕSub) ψSubStar
    let qOptSub : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin r) :=
      fun m hl ↦ toLp 2 fun j : Fin r ↦ qOptLinearYend esys P H ϕ m hl (ι j)
    (∀ m ω, qOptSub m (esys.histL m ω) = qOptLinearYend esys P H ϕSub m (esys.histL m ω)) ∧
    (∀ q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin r),
      (∀ m ≤ K, Measurable (q m)) →
      (∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
        ‖q m (esys.histL m ω)‖ ≤ C) →
      estGStarYendCrossMatrix esys P (linearGammaYend ϕSub) pMod q
          (fun m hl ↦ -qOptSub m hl) ψSubStar = estGStarYendDerivMatrix esys P ϕSub q ∧
      (IsUnit (estGStarYendDerivMatrix esys P ϕSub q).det →
        IsUnit (estGStarYendDerivMatrix esys P ϕSub qOptSub).det →
        (sandwichVariance (estGStarYendDerivMatrix esys P ϕSub q)
            (estGStarYendVarMatrix esys P (linearGammaYend ϕSub) pMod q ψSubStar) -
          sandwichVariance (estGStarYendDerivMatrix esys P ϕSub qOptSub)
            (estGStarYendVarMatrix esys P (linearGammaYend ϕSub)
              pMod qOptSub ψSubStar)).PosSemidef)) := by
  intro ϕSub H qOptSub
  have hsub_eq : ∀ m ω, qOptSub m (esys.histL m ω) =
      qOptLinearYend esys P H ϕSub m (esys.histL m ω) := fun m ω ↦ by
    apply PiLp.ext fun i ↦ ?_; exact (qOptLinearYend_submodel esys P H ϕ ι m ω i).symm
  have hϕSub_m : ∀ m ≤ K, Measurable (ϕSub m) := fun m hm ↦
    (WithLp.measurable_toLp 2 (Fin r → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι j)).continuous.measurable.comp (hϕ_meas m hm))
  have hϕSub_b : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖ϕSub m (esys.histL m ω)‖ ≤ C := fun m hm ↦ by
    obtain ⟨C, hC⟩ := hϕ_bdd m hm
    refine ⟨√((r : ℝ) * (max C 0) ^ 2), hC.mono fun ω hω ↦ ?_⟩
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin r, ‖ϕSub m (esys.histL m ω) j‖ ^ 2
        ≤ ∑ _j : Fin r, (max C 0) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          simp only [ϕSub, Real.norm_eq_abs, sq_abs]
          have hle := (PiLp.norm_apply_le (ϕ m (esys.histL m ω)) (ι j)).trans
            (hω.trans (le_max_left C 0))
          rw [Real.norm_eq_abs] at hle; have h_ab := abs_le.mp hle; nlinarith
      _ = (r : ℝ) * (max C 0) ^ 2 := by simp
  refine ⟨hsub_eq, fun q hq_m hq_b ↦ ⟨?_, fun hDq hDopt ↦ ?_⟩⟩
  · rw [show estGStarYendCrossMatrix esys P (linearGammaYend ϕSub) pMod q
          (fun m hl ↦ -qOptSub m hl) ψSubStar =
        estGStarYendCrossMatrix esys P (linearGammaYend ϕSub) pMod q
          (fun m hl ↦ -qOptLinearYend esys P H ϕSub m hl) ψSubStar from by
      ext i j; simp only [estGStarYendCrossMatrix_apply, estFnGStarYend_def,
        estFnGStarModelYend_def, hsub_eq]]
    exact qoptHH2Yend_optimality_eq esys hcons hnuc hmod hpMod hHH hϕSub_m hϕSub_b hq_m hq_b
      hp_lt_one hvar_pos hY0_int hYm_int hY_lp
  · have hD_eq : estGStarYendDerivMatrix esys P ϕSub qOptSub =
        estGStarYendDerivMatrix esys P ϕSub (qOptLinearYend esys P H ϕSub) := by
      ext i j; simp only [estGStarYendDerivMatrix_apply, hsub_eq]
    have hV_eq : estGStarYendVarMatrix esys P (linearGammaYend ϕSub) pMod qOptSub ψSubStar =
        estGStarYendVarMatrix esys P (linearGammaYend ϕSub) pMod
          (qOptLinearYend esys P H ϕSub) ψSubStar := by
      ext i j; simp only [estGStarYendVarMatrix_apply, estFnGStarYend_def,
        estFnGStarModelYend_def, hsub_eq]
    rw [hD_eq, hV_eq]
    exact qoptHH2Yend_sandwichVariance_le esys hcons hnuc hmod hpMod hHH hϕSub_m hϕSub_b hq_m hq_b
      hp_lt_one hvar_pos hY0_int hYm_int hY_lp hDq (hD_eq ▸ hDopt)

private lemma exARTYend5Features_bdd {P : Measure Ω} {lvl : Cov → ℝ}
    (hlvl_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      |lvl (esys.L m ω)| ≤ C) :
    ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖exARTYend5Features K lvl m (esys.histL m ω)‖ ≤ C := fun m hm ↦ by
  obtain ⟨C, hC⟩ := hlvl_bdd m hm
  let d : ℝ := ((K + 1 - m : ℕ) : ℝ)
  let M : ℝ := max d (max ((m : ℝ) * d) (max ((m : ℝ) ^ 2 * d)
    (max (max C 0 * d) (max C 0))))
  refine ⟨√(5 * M ^ 2), hC.mono fun ω hω ↦ ?_⟩
  rw [exARTYend5Features_def,
    ite_eq_left_iff.mpr (fun hc ↦ absurd (Nat.lt_succ_of_le hm) hc), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hlv : |lvl (esys.histL m ω ⟨m, Nat.lt_succ_self m⟩)| ≤ max C 0 :=
    hω.trans (le_max_left C 0)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hle0 : d ≤ M := le_max_left _ _
  have hle1 : (m : ℝ) * d ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hle2 : (m : ℝ) ^ 2 * d ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hle3 : max C 0 * d ≤ M := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hle4 : max C 0 ≤ M := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  have hs0 : d ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith) hle0
  have hs1 : ((m : ℝ) * d) ^ 2 ≤ M ^ 2 := sq_le_sq' (by nlinarith) hle1
  have hs2 : ((m : ℝ) ^ 2 * d) ^ 2 ≤ M ^ 2 := sq_le_sq' (by nlinarith [sq_nonneg (m : ℝ)]) hle2
  have hs3 : (lvl (esys.histL m ω ⟨m, Nat.lt_succ_self m⟩) * d) ^ 2 ≤ M ^ 2 := by
    have hab : |lvl (esys.histL m ω ⟨m, Nat.lt_succ_self m⟩) * d| ≤ M := by
      rw [abs_mul, abs_of_nonneg hd0]; exact (mul_le_mul_of_nonneg_right hlv hd0).trans hle3
    have h_ab := abs_le.mp hab; nlinarith
  have hs4 : (lvl (esys.histL m ω ⟨m, Nat.lt_succ_self m⟩)) ^ 2 ≤ M ^ 2 := by
    have hab : |lvl (esys.histL m ω ⟨m, Nat.lt_succ_self m⟩)| ≤ M := hlv.trans hle4
    have h_ab := abs_le.mp hab; nlinarith
  linarith

/-- Optimal estimating-equation orthogonality for the 5-parameter end-of-study ART model. -/
theorem qoptHHYend_optimality_eq [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {lvl : Cov → ℝ} {q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin 5)}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {ψStar : EuclideanSpace ℝ (Fin 5)}
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P (exARTYend5Gamma K lvl) ψStar)
    (hpMod : IsCorrectPropensityModelYend esys P pMod)
    (hHH : IsHomoscedasticYend esys P (mimickingHYendParam esys (exARTYend5Gamma K lvl) ψStar))
    (hlvl_meas : Measurable lvl)
    (hlvl_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      |lvl (esys.L m ω)| ≤ C)
    (hq_meas : ∀ m ≤ K, Measurable (q m))
    (hq_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖q m (esys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      endPropensityCondExp esys P m ω < 1)
    (hvar_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ε ≤ varCondExpYend esys P (mimickingHYendParam esys (exARTYend5Gamma K lvl) ψStar) m ω)
    (hY0_int : Integrable esys.Y0 P) (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hY_lp : MemLp esys.Y 2 P) :
    let H := mimickingHYendParam esys (exARTYend5Gamma K lvl) ψStar
    estGStarYendCrossMatrix esys P (exARTYend5Gamma K lvl) pMod q
        (fun m hl ↦ -qOptYend5 esys P H lvl m hl) ψStar =
      estGStarYendDerivMatrix esys P (exARTYend5Features K lvl) q := by
  intro H
  have h5_eq : (fun m ω ↦ qOptYend5 esys P H lvl m (esys.histL m ω)) =
      fun m ω ↦ qOptLinearYend esys P H (exARTYend5Features K lvl) m (esys.histL m ω) := by
    ext m ω i; exact congrArg (fun v ↦ v i) (qOptYend5_eq_linear esys P H lvl m ω)
  rw [show estGStarYendCrossMatrix esys P (exARTYend5Gamma K lvl) pMod q
          (fun m hl ↦ -qOptYend5 esys P H lvl m hl) ψStar =
        estGStarYendCrossMatrix esys P (linearGammaYend (exARTYend5Features K lvl)) pMod q
          (fun m hl ↦ -qOptLinearYend esys P H (exARTYend5Features K lvl) m hl) ψStar from by
      ext i j; simp only [estGStarYendCrossMatrix_apply, estFnGStarYend_def,
        estFnGStarModelYend_def, congrFun (congrFun h5_eq _)]; rfl]
  exact qoptHH2Yend_optimality_eq esys hcons hnuc hmod hpMod hHH
    (fun m _ ↦ measurable_exARTYend5Features K hlvl_meas m)
    (exARTYend5Features_bdd esys hlvl_bdd) hq_meas hq_bdd hp_lt_one hvar_pos hY0_int hYm_int
    hY_lp

/-- Asymptotic sandwich-variance Loewner optimality of `qOptYend5` for the 5-parameter ART
model. -/
theorem qoptHHYend_sandwichVariance_le [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P]
    {lvl : Cov → ℝ} {q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin 5)}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {ψStar : EuclideanSpace ℝ (Fin 5)}
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P (exARTYend5Gamma K lvl) ψStar)
    (hpMod : IsCorrectPropensityModelYend esys P pMod)
    (hHH : IsHomoscedasticYend esys P (mimickingHYendParam esys (exARTYend5Gamma K lvl) ψStar))
    (hlvl_meas : Measurable lvl)
    (hlvl_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      |lvl (esys.L m ω)| ≤ C)
    (hq_meas : ∀ m ≤ K, Measurable (q m))
    (hq_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖q m (esys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      endPropensityCondExp esys P m ω < 1)
    (hvar_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ε ≤ varCondExpYend esys P (mimickingHYendParam esys (exARTYend5Gamma K lvl) ψStar) m ω)
    (hY0_int : Integrable esys.Y0 P) (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hY_lp : MemLp esys.Y 2 P)
    (hDq : IsUnit (estGStarYendDerivMatrix esys P (exARTYend5Features K lvl) q).det)
    (hDopt : IsUnit (estGStarYendDerivMatrix esys P (exARTYend5Features K lvl)
      (qOptYend5 esys P (mimickingHYendParam esys (exARTYend5Gamma K lvl) ψStar) lvl)).det) :
    let H := mimickingHYendParam esys (exARTYend5Gamma K lvl) ψStar
    let qOpt := qOptYend5 esys P H lvl
    (sandwichVariance (estGStarYendDerivMatrix esys P (exARTYend5Features K lvl) q)
        (estGStarYendVarMatrix esys P (exARTYend5Gamma K lvl) pMod q ψStar) -
      sandwichVariance (estGStarYendDerivMatrix esys P (exARTYend5Features K lvl) qOpt)
        (estGStarYendVarMatrix esys P (exARTYend5Gamma K lvl) pMod qOpt ψStar)).PosSemidef := by
  intro H qOpt
  have h5_eq : ∀ m ω, qOpt m (esys.histL m ω) =
      qOptLinearYend esys P H (exARTYend5Features K lvl) m (esys.histL m ω) :=
    qOptYend5_eq_linear esys P H lvl
  have hD_eq : estGStarYendDerivMatrix esys P (exARTYend5Features K lvl) qOpt =
      estGStarYendDerivMatrix esys P (exARTYend5Features K lvl)
        (qOptLinearYend esys P H (exARTYend5Features K lvl)) := by
    ext i j; simp only [estGStarYendDerivMatrix_apply, h5_eq]
  have hV_eq : estGStarYendVarMatrix esys P (exARTYend5Gamma K lvl) pMod qOpt ψStar =
      estGStarYendVarMatrix esys P (linearGammaYend (exARTYend5Features K lvl)) pMod
        (qOptLinearYend esys P H (exARTYend5Features K lvl)) ψStar := by
    ext i j; simp only [estGStarYendVarMatrix_apply, estFnGStarYend_def,
      estFnGStarModelYend_def, h5_eq]; rfl
  rw [hD_eq, hV_eq]
  exact qoptHH2Yend_sandwichVariance_le esys hcons hnuc hmod hpMod hHH
    (fun m _ ↦ measurable_exARTYend5Features K hlvl_meas m)
    (exARTYend5Features_bdd esys hlvl_bdd) hq_meas hq_bdd hp_lt_one hvar_pos hY0_int hYm_int
    hY_lp hDq (hD_eq ▸ hDopt)

/-- Deleting rows 4–5 of `deltaVecYend5Fn` / `qOptYend5` yields the optimal estimator for the
3-parameter ART model `exARTYend3Gamma`. -/
theorem qoptHHYend_exART3_submodel [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P]
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {ψ3Star : EuclideanSpace ℝ (Fin 3)}
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P (exARTYend3Gamma K) ψ3Star)
    (hpMod : IsCorrectPropensityModelYend esys P pMod)
    (hHH : IsHomoscedasticYend esys P (mimickingHYendParam esys (exARTYend3Gamma K) ψ3Star))
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      endPropensityCondExp esys P m ω < 1)
    (hvar_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ε ≤ varCondExpYend esys P (mimickingHYendParam esys (exARTYend3Gamma K) ψ3Star) m ω)
    (hY0_int : Integrable esys.Y0 P) (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hY_lp : MemLp esys.Y 2 P) :
    let ϕ3 : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin 3) :=
      fun m _ ↦ exARTYend3Features K m
    let H := mimickingHYendParam esys (exARTYend3Gamma K) ψ3Star
    let qOpt3 : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin 3) :=
      fun m hl ↦ toLp 2 fun i : Fin 3 ↦ qOptYend5 esys P H (fun _ ↦ 0) m hl (i.castAdd 2)
    (∀ lvl m ω (i : Fin 3), deltaVecLinearYendFn esys P ϕ3 m (esys.histL m ω) i =
      deltaVecYend5Fn esys P lvl m (esys.histL m ω) (i.castAdd 2)) ∧
    (∀ lvl m ω (i : Fin 3), qOptLinearYend esys P H ϕ3 m (esys.histL m ω) i =
      qOptYend5 esys P H lvl m (esys.histL m ω) (i.castAdd 2)) ∧
    (∀ q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin 3),
      (∀ m ≤ K, Measurable (q m)) →
      (∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
        ‖q m (esys.histL m ω)‖ ≤ C) →
      estGStarYendCrossMatrix esys P (exARTYend3Gamma K) pMod q
          (fun m hl ↦ -qOpt3 m hl) ψ3Star = estGStarYendDerivMatrix esys P ϕ3 q ∧
      (IsUnit (estGStarYendDerivMatrix esys P ϕ3 q).det →
        IsUnit (estGStarYendDerivMatrix esys P ϕ3 qOpt3).det →
        (sandwichVariance (estGStarYendDerivMatrix esys P ϕ3 q)
            (estGStarYendVarMatrix esys P (exARTYend3Gamma K) pMod q ψ3Star) -
          sandwichVariance (estGStarYendDerivMatrix esys P ϕ3 qOpt3)
            (estGStarYendVarMatrix esys P (exARTYend3Gamma K)
              pMod qOpt3 ψ3Star)).PosSemidef)) := by
  intro ϕ3 H qOpt3
  have hsub_feat : ∀ (lvl : Cov → ℝ) m hl,
      (toLp 2 fun j : Fin 3 ↦ exARTYend5Features K lvl m hl (j.castAdd 2)) = ϕ3 m hl :=
    fun lvl m hl ↦ by
      apply PiLp.ext fun i ↦ ?_
      by_cases hm : m < K + 1
      · simp only [ϕ3, exARTYend3Features_def, exART3Features_def, exARTYend5Features_def,
          ite_eq_left_iff.mpr (fun hc ↦ absurd hm hc), WithLp.ofLp_toLp]
        fin_cases i <;> simp
      · have hm' : ¬ m ≤ K := fun h ↦ hm (Nat.lt_succ_of_le h)
        simp [ϕ3, exARTYend3Features_def, exART3Features_def, exARTYend5Features_def, hm, hm']
  have hdelta_eq : ∀ lvl m ω (i : Fin 3),
      deltaVecLinearYendFn esys P ϕ3 m (esys.histL m ω) i =
        deltaVecYend5Fn esys P lvl m (esys.histL m ω) (i.castAdd 2) := fun lvl m ω i ↦ by
    rw [deltaVecYend5Fn_eq_linear,
      ← deltaVecLinearYendFn_submodel esys P (exARTYend5Features K lvl) (Fin.castAdd 2) m ω i]
    simp only [hsub_feat lvl]
  have hqopt_eq : ∀ lvl m ω (i : Fin 3),
      qOptLinearYend esys P H ϕ3 m (esys.histL m ω) i =
        qOptYend5 esys P H lvl m (esys.histL m ω) (i.castAdd 2) := fun lvl m ω i ↦ by
    rw [qOptYend5_eq_linear,
      ← qOptLinearYend_submodel esys P H (exARTYend5Features K lvl) (Fin.castAdd 2) m ω i]
    simp only [hsub_feat lvl]
  have h3_eq : ∀ m ω, qOpt3 m (esys.histL m ω) =
      qOptLinearYend esys P H ϕ3 m (esys.histL m ω) := fun m ω ↦ by
    apply PiLp.ext fun i ↦ ?_
    simp only [qOpt3, ← hqopt_eq (fun _ ↦ 0) m ω i]
  have hϕ3_m : ∀ m ≤ K, Measurable (ϕ3 m) := fun _ _ ↦ measurable_const
  have hϕ3_b : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖ϕ3 m (esys.histL m ω)‖ ≤ C := fun m _ ↦ ⟨‖exARTYend3Features K m‖, Eventually.of_forall
    fun _ ↦ le_rfl⟩
  refine ⟨hdelta_eq, hqopt_eq, fun q hq_m hq_b ↦ ⟨?_, fun hDq hDopt ↦ ?_⟩⟩
  · rw [show estGStarYendCrossMatrix esys P (exARTYend3Gamma K) pMod q
          (fun m hl ↦ -qOpt3 m hl) ψ3Star =
        estGStarYendCrossMatrix esys P (linearGammaYend ϕ3) pMod q
          (fun m hl ↦ -qOptLinearYend esys P H ϕ3 m hl) ψ3Star from by
      ext i j; simp only [estGStarYendCrossMatrix_apply, estFnGStarYend_def,
        estFnGStarModelYend_def, h3_eq]; rfl]
    exact qoptHH2Yend_optimality_eq esys hcons hnuc hmod hpMod hHH hϕ3_m hϕ3_b hq_m hq_b
      hp_lt_one hvar_pos hY0_int hYm_int hY_lp
  · have hD_eq : estGStarYendDerivMatrix esys P ϕ3 qOpt3 =
        estGStarYendDerivMatrix esys P ϕ3 (qOptLinearYend esys P H ϕ3) := by
      ext i j; simp only [estGStarYendDerivMatrix_apply, h3_eq]
    have hV_eq : estGStarYendVarMatrix esys P (exARTYend3Gamma K) pMod qOpt3 ψ3Star =
        estGStarYendVarMatrix esys P (linearGammaYend ϕ3) pMod (qOptLinearYend esys P H ϕ3)
          ψ3Star := by
      ext i j; simp only [estGStarYendVarMatrix_apply, estFnGStarYend_def,
        estFnGStarModelYend_def, h3_eq]; rfl
    rw [hD_eq, hV_eq]
    exact qoptHH2Yend_sandwichVariance_le esys hcons hnuc hmod hpMod hHH hϕ3_m hϕ3_b hq_m hq_b
      hp_lt_one hvar_pos hY0_int hYm_int hY_lp hDq (hD_eq ▸ hDopt)

end OptimalEstimatingEquationsYend

end Papers.arxiv_2106_12677

end
