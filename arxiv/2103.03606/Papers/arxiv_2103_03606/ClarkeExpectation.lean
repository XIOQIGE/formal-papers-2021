module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.Aumann
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2103_03606.ClarkeRegularity

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Clarke Expectation Calculus and Aumann Subdifferential Integral (`arXiv:2103.03606v1`)

This module formalizes Clarke's integral-expectation calculus (Clarke [1990], Theorem 2.7.2 and
Remark 2.3.5) used to prove Theorem 2 / Custom Theorem 2 in Fatras, Séjourné, Courty, and Flamary,
*Unbalanced minibatch Optimal Transport; applications to Domain Adaptation* (`arXiv:2103.03606v1`,
Section 3.3 and Appendix B.2.2), under standard Lean axioms.

## Main declarations

- `aumannSubdiffIntegral`, `aumannSubdiffIntegral_def`, `mem_aumannSubdiffIntegral_iff`,
  `aumannSubdiffIntegral_neg`, `mem_aumannSubdiffIntegral_iff_bochner`,
  `aumannIntegral_clarkeSubdiff_subset_aumannSubdiffIntegral`,
  `aumannSubdiffIntegral_eq_aumannIntegral`: Aumann–Gelfand–Pettis set-valued expectation of the
  Clarke subdifferential, its finite-dimensional Bochner characterization, and its exact bridge to
  the canonical `MeasureTheory.aumannIntegral`.
- `isLocallyLipschitzWithAt_integral_of_dominated`,
  `integrable_and_tendsto_integral_div_toReal_clarkeDirDeriv`,
  `isClarkeRegularAt_integral_and_toReal_clarkeDirDeriv_eq`: dominated local Lipschitz continuity,
  Clarke regularity of expectations, and directional derivative interchange.
- `aumannSubdiffIntegral_subset_clarkeSubdiff_integral`,
  `integral_clarkeSubdiff_mem_clarkeSubdiff_integral`,
  `clarkeSubdiff_integral_eq_singleton_of_eq_singleton`,
  `clarkeSubdiff_integral_line_eq_Icc_integral`: general inclusion, singleton collapse, and 1D
  directional slice equality in arbitrary real normed spaces.
- `clarkeSubdiff_integral_eq_aumannSubdiffIntegral`,
  `clarkeSubdiff_integral_eq_aumannSubdiffIntegral_of_neg_clarkeRegular`,
  `clarkeSubdiff_integral_eq_aumannIntegral`,
  `clarkeSubdiff_integral_eq_aumannIntegral_of_neg_clarkeRegular`: exact finite-dimensional
  Clarke subdifferential–expectation interchange $\partial_C \mathbb{E}[f] = \mathbb{E}[\partial_C
  f]$ directly on canonical `MeasureTheory.aumannIntegral` (and `aumannSubdiffIntegral`) under
  pointwise Clarke regularity of $f$ or $-f$ (Clarke [1990], Theorem 2.7.2 & Remark 2.3.5).
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Real Set VariationalAnalysis
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2103_03606

/-! ### 1. Aumann–Gelfand–Pettis Subdifferential Integral -/

section AumannIntegral

/-- The Aumann–Gelfand–Pettis set-valued expectation of the Clarke subdifferential
$\mathbb{E}[\partial_C (f(\cdot, \omega))(\theta_0)]$ (Clarke [1990], Theorem 2.7.2): all
continuous linear functionals $\Xi \in E \to_L[\mathbb{R}] \mathbb{R}$ represented weakly as
$\Xi(v) = \int_\Omega \xi(\omega)(v)\,\mathrm{d}\mu$ for a measurable selector $\xi$ satisfying
$\xi(\omega) \in \partial_C (f(\cdot, \omega))(\theta_0)$ for $\mu$-a.e. $\omega$. -/
def aumannSubdiffIntegral {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] (f : E → Ω → ℝ) (θ₀ : E) (μ : Measure Ω) : Set (E →L[ℝ] ℝ) :=
  {Ξ | ∃ ξ : Ω → E →L[ℝ] ℝ,
    (∀ᵐ ω ∂μ, ξ ω ∈ clarkeSubdiff (fun θ ↦ f θ ω) θ₀) ∧
    (∀ v : E, Integrable (fun ω ↦ ξ ω v) μ) ∧
    (∀ v : E, Ξ v = ∫ ω, ξ ω v ∂μ)}

/-- Definitional unfolding of `aumannSubdiffIntegral`. -/
theorem aumannSubdiffIntegral_def {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] (f : E → Ω → ℝ) (θ₀ : E) (μ : Measure Ω) :
    aumannSubdiffIntegral f θ₀ μ =
      {Ξ | ∃ ξ : Ω → E →L[ℝ] ℝ,
        (∀ᵐ ω ∂μ, ξ ω ∈ clarkeSubdiff (fun θ ↦ f θ ω) θ₀) ∧
        (∀ v : E, Integrable (fun ω ↦ ξ ω v) μ) ∧
        (∀ v : E, Ξ v = ∫ ω, ξ ω v ∂μ)} := rfl

/-- Membership characterization for `aumannSubdiffIntegral`. -/
@[simp, grind =]
theorem mem_aumannSubdiffIntegral_iff {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {f : E → Ω → ℝ} {θ₀ : E} {μ : Measure Ω} {Ξ : E →L[ℝ] ℝ} :
    Ξ ∈ aumannSubdiffIntegral f θ₀ μ ↔
      ∃ ξ : Ω → E →L[ℝ] ℝ,
        (∀ᵐ ω ∂μ, ξ ω ∈ clarkeSubdiff (fun θ ↦ f θ ω) θ₀) ∧
        (∀ v : E, Integrable (fun ω ↦ ξ ω v) μ) ∧
        (∀ v : E, Ξ v = ∫ ω, ξ ω v ∂μ) := Iff.rfl

/-- Negation symmetry of `aumannSubdiffIntegral` (Clarke [1990], Remark 2.3.5). -/
theorem aumannSubdiffIntegral_neg {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] (f : E → Ω → ℝ) (θ₀ : E) (μ : Measure Ω) :
    aumannSubdiffIntegral (fun θ ω ↦ -f θ ω) θ₀ μ = -aumannSubdiffIntegral f θ₀ μ := by
  ext Ξ
  simp only [Set.mem_neg, mem_aumannSubdiffIntegral_iff]
  constructor
  · rintro ⟨ξ, hmem, hint, happ⟩
    refine ⟨fun ω ↦ -ξ ω, hmem.mono fun ω hω ↦ ?_, fun v ↦ (hint v).neg, fun v ↦ ?_⟩
    · have h := hω
      change ξ ω ∈ clarkeSubdiff (-(fun θ ↦ f θ ω)) θ₀ at h
      rwa [clarkeSubdiff_neg, Set.mem_neg] at h
    · simp only [neg_apply, integral_neg, ← happ v]
  · rintro ⟨ξ, hmem, hint, happ⟩
    refine ⟨fun ω ↦ -ξ ω, hmem.mono fun ω hω ↦ ?_, fun v ↦ (hint v).neg, fun v ↦ ?_⟩
    · change -ξ ω ∈ clarkeSubdiff (-(fun θ ↦ f θ ω)) θ₀
      rwa [clarkeSubdiff_neg, Set.mem_neg, neg_neg]
    · have hv := happ v
      simp only [neg_apply] at hv ⊢
      rw [integral_neg, ← hv, neg_neg]

private noncomputable def dualCoordEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (E →L[ℝ] ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := by
  let b := Module.finBasis ℝ E
  let φ : (E →L[ℝ] ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    { toFun := fun ξ i ↦ ξ (b i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective φ := by
    refine ⟨fun ξ₁ ξ₂ h ↦ ?_, fun y ↦ ?_⟩
    · ext v
      have hlin : ξ₁.toLinearMap = ξ₂.toLinearMap := b.ext fun i ↦ congrFun h i
      exact LinearMap.congr_fun hlin v
    · refine ⟨(b.constr ℝ y).toContinuousLinearMap, funext fun i ↦ ?_⟩
      change (b.constr ℝ y) (b i) = y i
      exact b.constr_basis ℝ y i
  exact (LinearEquiv.ofBijective φ hbij).toContinuousLinearEquiv

private lemma dualCoordEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ξ : E →L[ℝ] ℝ) (i : Fin (Module.finrank ℝ E)) :
    dualCoordEquiv ξ i = ξ (Module.finBasis ℝ E i) := rfl

/-- Finite-dimensional Bochner-integral characterization of `aumannSubdiffIntegral`. -/
theorem mem_aumannSubdiffIntegral_iff_bochner {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω] {f : E → Ω → ℝ} {θ₀ : E} {μ : Measure Ω}
    {Ξ : E →L[ℝ] ℝ} :
    Ξ ∈ aumannSubdiffIntegral f θ₀ μ ↔
      ∃ ξ : Ω → E →L[ℝ] ℝ,
        (∀ᵐ ω ∂μ, ξ ω ∈ clarkeSubdiff (fun θ ↦ f θ ω) θ₀) ∧
        Integrable ξ μ ∧
        Ξ = ∫ ω, ξ ω ∂μ := by
  rw [mem_aumannSubdiffIntegral_iff]
  constructor
  · rintro ⟨ξ, hmem, hint, happ⟩
    have hcoord : Integrable (fun ω ↦ dualCoordEquiv (ξ ω)) μ :=
      integrable_pi_iff.mpr fun i ↦ hint (Module.finBasis ℝ E i)
    have hξ_int : Integrable ξ μ := by
      have h := (dualCoordEquiv (E := E)).symm.toContinuousLinearMap.integrable_comp hcoord
      simpa using h
    refine ⟨ξ, hmem, hξ_int, ?_⟩
    ext v
    rw [happ v]
    exact (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hξ_int
  · rintro ⟨ξ, hmem, hξ_int, rfl⟩
    refine ⟨ξ, hmem, fun v ↦ (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hξ_int, fun v ↦ ?_⟩
    exact ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hξ_int).symm

/-- Every Bochner-integrable everywhere selector in the canonical `MeasureTheory.aumannIntegral` of
$\omega \mapsto \partial_C (f(\cdot, \omega))(\theta_0)$ defines a weak Gelfand–Pettis element of
`aumannSubdiffIntegral f θ₀ μ`. -/
theorem aumannIntegral_clarkeSubdiff_subset_aumannSubdiffIntegral
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    (f : E → Ω → ℝ) (θ₀ : E) (μ : Measure Ω) :
    MeasureTheory.aumannIntegral μ (fun ω ↦ clarkeSubdiff (fun θ ↦ f θ ω) θ₀) ⊆
      aumannSubdiffIntegral f θ₀ μ := by
  intro Ξ hΞ
  rw [MeasureTheory.mem_aumannIntegral_iff] at hΞ
  rcases hΞ with ⟨ξ, hsel, rfl⟩
  rw [MeasureTheory.isIntegrableSelection_iff] at hsel
  rcases hsel with ⟨hξ_int, hξ_mem⟩
  refine ⟨ξ, Filter.Eventually.of_forall hξ_mem,
    fun v ↦ (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hξ_int, fun v ↦ ?_⟩
  exact ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hξ_int).symm

/-- In finite dimensions, under pointwise nonemptiness of $\partial_C (f(\cdot, \omega))(\theta_0)$,
`aumannSubdiffIntegral` coincides with the canonical Bochner `MeasureTheory.aumannIntegral`. -/
theorem aumannSubdiffIntegral_eq_aumannIntegral
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] {f : E → Ω → ℝ} {θ₀ : E} {μ : Measure Ω}
    (hne : ∀ ω, (clarkeSubdiff (fun θ ↦ f θ ω) θ₀).Nonempty) :
    aumannSubdiffIntegral f θ₀ μ =
      MeasureTheory.aumannIntegral μ (fun ω ↦ clarkeSubdiff (fun θ ↦ f θ ω) θ₀) := by
  refine Subset.antisymm (fun Ξ hΞ ↦ ?_)
    (aumannIntegral_clarkeSubdiff_subset_aumannSubdiffIntegral f θ₀ μ)
  classical
  rw [mem_aumannSubdiffIntegral_iff_bochner] at hΞ
  rcases hΞ with ⟨ξ, hξ_ae, hξ_int, rfl⟩
  let ξ' : Ω → E →L[ℝ] ℝ := fun ω ↦
    if ξ ω ∈ clarkeSubdiff (fun θ ↦ f θ ω) θ₀ then ξ ω else (hne ω).some
  have hξ'_ae : ξ' =ᵐ[μ] ξ := hξ_ae.mono fun ω hω ↦
    ite_eq_left_iff.mpr fun hnot ↦ (hnot hω).elim
  rw [MeasureTheory.mem_aumannIntegral_iff]
  refine ⟨ξ', MeasureTheory.isIntegrableSelection_iff.mpr ⟨hξ_int.congr hξ'_ae.symm, fun ω ↦ ?_⟩,
    integral_congr_ae hξ'_ae⟩
  dsimp only [ξ']
  split_ifs with hω
  · exact hω
  · exact (hne ω).some_mem

end AumannIntegral

/-! ### 2. Dominated Lipschitzness, Expectation Regularity, and Directional Interchange -/

section ExpectationRegularity

/-- Under an integrable local Lipschitz envelope $K : \Omega \to \mathbb{R}$ on
$U \in \mathcal{N}(\theta_0)$, the expectation $F(\theta) = \int \omega, f(\theta, \omega)
\,\mathrm{d}\mu$ satisfies `IsLocallyLipschitzWithAt (∫ ω, K ω ∂μ) F θ₀`. -/
theorem isLocallyLipschitzWithAt_integral_of_dominated
    {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖) :
    IsLocallyLipschitzWithAt (∫ ω, K ω ∂μ) (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ := by
  refine ⟨integral_nonneg hK_nonneg, U, hU, fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  rw [← integral_sub (hf_int θ₁ hθ₁) (hf_int θ₂ hθ₂), ← Real.norm_eq_abs]
  calc ‖∫ ω, (f θ₁ ω - f θ₂ ω) ∂μ‖
      ≤ ∫ ω, ‖f θ₁ ω - f θ₂ ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, K ω * ‖θ₁ - θ₂‖ ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hK_int.mul_const ‖θ₁ - θ₂‖) (Eventually.of_forall fun ω ↦ ?_)
        simpa [Real.norm_eq_abs] using hlip θ₁ hθ₁ θ₂ hθ₂ ω
    _ = (∫ ω, K ω ∂μ) * ‖θ₁ - θ₂‖ := integral_mul_const _ _

/-- Under an integrable local Lipschitz envelope $K$ on $U \in \mathcal{N}(\theta_0)$ and pointwise
Clarke regularity of $\theta \mapsto f(\theta, \omega)$ at $\theta_0$, for every direction
$v \in E$, the pointwise directional derivative is $\mu$-integrable, bounded by $K(\omega)\|v\|$,
and equals the limit of the expectation difference quotients as $t \to 0^+$. -/
theorem integrable_and_tendsto_integral_div_toReal_clarkeDirDeriv
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖)
    (hreg : ∀ ω, IsClarkeRegularAt (fun θ ↦ f θ ω) θ₀) (v : E) :
    Integrable (fun ω ↦ (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal) μ ∧
      (∀ ω, |(clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal| ≤ K ω * ‖v‖) ∧
      Tendsto (fun t : ℝ ↦ ((∫ ω, f (θ₀ + t • v) ω ∂μ) - (∫ ω, f θ₀ ω ∂μ)) / t)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ ω, (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal ∂μ)) := by
  have hθ₀_U : θ₀ ∈ U := mem_of_mem_nhds hU
  have hlip_ω : ∀ ω, IsLocallyLipschitzWithAt (K ω) (fun θ ↦ f θ ω) θ₀ :=
    fun ω ↦ ⟨hK_nonneg ω, U, hU, fun θ₁ hθ₁ θ₂ hθ₂ ↦ hlip θ₁ hθ₁ θ₂ hθ₂ ω⟩
  have hbd_dir : ∀ ω, |(clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal| ≤ K ω * ‖v‖ :=
    fun ω ↦ (hlip_ω ω).abs_toReal_clarkeDirDeriv_le v
  have hev_U : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), θ₀ + t • v ∈ U ∧ 0 < t :=
    ((tendsto_line_nhdsGT_zero θ₀ v).eventually hU).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
  have hF_meas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ω ↦ (f (θ₀ + t • v) ω - f θ₀ ω) / t) μ := by
    filter_upwards [hev_U] with t ⟨htU, _⟩
    exact (((hf_int (θ₀ + t • v) htU).sub (hf_int θ₀ hθ₀_U)).div_const t).aestronglyMeasurable
  have hF_bound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ ω ∂μ, ‖(f (θ₀ + t • v) ω - f θ₀ ω) / t‖ ≤ K ω * ‖v‖ := by
    filter_upwards [hev_U] with t ⟨htU, ht_pos⟩
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
    calc |f (θ₀ + t • v) ω - f θ₀ ω|
        ≤ K ω * ‖θ₀ + t • v - θ₀‖ := hlip (θ₀ + t • v) htU θ₀ hθ₀_U ω
      _ = K ω * ‖v‖ * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]; ring
  have hlim_ω : ∀ᵐ ω ∂μ,
      Tendsto (fun t : ℝ ↦ (f (θ₀ + t • v) ω - f θ₀ ω) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal) :=
    Eventually.of_forall fun ω ↦ (hreg ω).tendsto_div v
  obtain ⟨tseq, htseq_tendsto, htseq_meas⟩ :=
    Filter.exists_seq_forall_of_frequently hF_meas.frequently
  have hdir_meas : AEStronglyMeasurable
      (fun ω ↦ (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop htseq_meas
      (hlim_ω.mono fun ω hω ↦ hω.comp htseq_tendsto)
  have hdir_int : Integrable (fun ω ↦ (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal) μ :=
    (hK_int.mul_const ‖v‖).mono' hdir_meas (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hbd_dir ω)
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun ω ↦ K ω * ‖v‖)
    hF_meas hF_bound (hK_int.mul_const ‖v‖) hlim_ω
  have hquot_eq :
      (fun t : ℝ ↦ ((∫ ω, f (θ₀ + t • v) ω ∂μ) - (∫ ω, f θ₀ ω ∂μ)) / t) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ ∫ ω, (f (θ₀ + t • v) ω - f θ₀ ω) / t ∂μ := by
    filter_upwards [hev_U] with t ⟨htU, _⟩
    rw [← integral_sub (hf_int (θ₀ + t • v) htU) (hf_int θ₀ hθ₀_U), integral_div]
  exact ⟨hdir_int, hbd_dir, hdct.congr' hquot_eq.symm⟩

private lemma le_integral_of_forall_le_integral_of_eventually_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {g B : Ω → ℝ} {c : ℝ}
    (hF_int : ∀ n, Integrable (F n) μ) (hg_int : Integrable g μ) (hB_int : Integrable B μ)
    (hF_bd : ∀ n ω, |F n ω| ≤ B ω) (hg_bd : ∀ ω, |g ω| ≤ B ω)
    (hlim : ∀ ω, ∀ δ > 0, ∀ᶠ n in atTop, F n ω ≤ g ω + δ)
    (hc : ∀ n, c ≤ ∫ ω, F n ω ∂μ) :
    c ≤ ∫ ω, g ω ∂μ := by
  have : (atTop : Filter ℕ).NeBot := Filter.atTop_neBot
  have hB_nonneg : ∀ ω, 0 ≤ B ω := fun ω ↦ (abs_nonneg _).trans (hg_bd ω)
  have hFB_nonneg : ∀ n ω, 0 ≤ (F n + B) ω := fun n ω ↦ by
    change 0 ≤ F n ω + B ω; linarith [(abs_le.1 (hF_bd n ω)).1]
  have hgB_nonneg : ∀ ω, 0 ≤ (g + B) ω := fun ω ↦ by
    change 0 ≤ g ω + B ω; linarith [(abs_le.1 (hg_bd ω)).1]
  let f_enn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (((hF_int n).add hB_int).1.mk (F n + B) ω)
  let bound_enn : Ω → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal ((hB_int.const_mul 2).1.mk (fun ω' ↦ 2 * B ω') ω)
  have hf_meas : ∀ n, Measurable (f_enn n) := fun n ↦
    (((hF_int n).add hB_int).1.measurable_mk).ennreal_ofReal
  have hmk_F : ∀ᵐ ω ∂μ, ∀ n,
      ((hF_int n).add hB_int).1.mk (F n + B) ω = F n ω + B ω :=
    ae_all_iff.2 fun n ↦ ((hF_int n).add hB_int).1.ae_eq_mk.symm
  have hmk_B : ∀ᵐ ω ∂μ,
      (hB_int.const_mul 2).1.mk (fun ω' ↦ 2 * B ω') ω = 2 * B ω :=
    (hB_int.const_mul 2).1.ae_eq_mk.symm
  have hf_bound : ∀ n, f_enn n ≤ᵐ[μ] bound_enn := fun n ↦ by
    filter_upwards [hmk_F, hmk_B] with ω hFω hBω
    dsimp only [f_enn, bound_enn]; rw [hFω n, hBω]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hF_bd n ω)).2])
  have hbound_fin : ∫⁻ ω, bound_enn ω ∂μ ≠ ∞ := by
    have hlint : ∫⁻ ω, bound_enn ω ∂μ = ∫⁻ ω, ENNReal.ofReal (2 * B ω) ∂μ :=
      lintegral_congr_ae (hmk_B.mono fun ω hBω ↦ by simp [bound_enn, hBω])
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal (hB_int.const_mul 2)
      (Eventually.of_forall fun ω ↦ mul_nonneg zero_le_two (hB_nonneg ω))]
    exact ENNReal.ofReal_ne_top
  have hfatou := limsup_lintegral_le bound_enn hf_meas hf_bound hbound_fin
  have hlint_fn : ∀ n,
      ENNReal.ofReal (c + ∫ ω, B ω ∂μ) ≤ ∫⁻ ω, f_enn n ω ∂μ := fun n ↦ by
    have heq : ∫⁻ ω, f_enn n ω ∂μ = ∫⁻ ω, ENNReal.ofReal ((F n + B) ω) ∂μ :=
      lintegral_congr_ae (hmk_F.mono fun ω hFω ↦ by dsimp only [f_enn, Pi.add_apply]; rw [hFω n])
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal ((hF_int n).add hB_int)
      (Eventually.of_forall (hFB_nonneg n))]
    change ENNReal.ofReal (c + ∫ ω, B ω ∂μ) ≤ ENNReal.ofReal (∫ ω, (F n ω + B ω) ∂μ)
    rw [integral_add (hF_int n) hB_int]
    exact ENNReal.ofReal_le_ofReal (by linarith [hc n])
  have hle_limsup : ENNReal.ofReal (c + ∫ ω, B ω ∂μ) ≤
      Filter.limsup (fun n ↦ ∫⁻ ω, f_enn n ω ∂μ) atTop := by
    refine le_of_eq_of_le
      (Filter.limsup_const (f := (atTop : Filter ℕ)) (ENNReal.ofReal (c + ∫ ω, B ω ∂μ))).symm ?_
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun a ha ↦ ha.mono fun n hn ↦ (hlint_fn n).trans hn
  have hlimsup_ω : ∀ᵐ ω ∂μ,
      Filter.limsup (fun n ↦ f_enn n ω) atTop ≤ ENNReal.ofReal ((g + B) ω) := by
    filter_upwards [hmk_F] with ω hFω
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hev : ∀ᶠ n in atTop,
        f_enn n ω ≤ ENNReal.ofReal ((g + B) ω) + (δ : ℝ≥0∞) := by
      filter_upwards [hlim ω (δ : ℝ) (NNReal.coe_pos.2 hδ)] with n hn
      dsimp only [f_enn, Pi.add_apply]
      rw [hFω n, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    calc Filter.limsup (fun n ↦ f_enn n ω) atTop
        ≤ Filter.limsup (fun _ : ℕ ↦ ENNReal.ofReal ((g + B) ω) + (δ : ℝ≥0∞)) atTop := by
          rw [Filter.limsup_eq, Filter.limsup_eq]
          exact sInf_le_sInf fun a ha ↦ (hev.and ha).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
      _ = ENNReal.ofReal ((g + B) ω) + (δ : ℝ≥0∞) := Filter.limsup_const _
  have hChain : ENNReal.ofReal (c + ∫ ω, B ω ∂μ) ≤
      ENNReal.ofReal ((∫ ω, g ω ∂μ) + (∫ ω, B ω ∂μ)) := by
    calc ENNReal.ofReal (c + ∫ ω, B ω ∂μ)
        ≤ Filter.limsup (fun n ↦ ∫⁻ ω, f_enn n ω ∂μ) atTop := hle_limsup
      _ ≤ ∫⁻ ω, Filter.limsup (fun n ↦ f_enn n ω) atTop ∂μ := hfatou
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((g + B) ω) ∂μ := lintegral_mono_ae hlimsup_ω
      _ = ENNReal.ofReal (∫ ω, (g + B) ω ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (hg_int.add hB_int)
            (Eventually.of_forall hgB_nonneg)).symm
      _ = ENNReal.ofReal ((∫ ω, g ω ∂μ) + (∫ ω, B ω ∂μ)) := by
          change ENNReal.ofReal (∫ ω, (g ω + B ω) ∂μ) = _; rw [integral_add hg_int hB_int]
  have hsum_nonneg : 0 ≤ (∫ ω, g ω ∂μ) + (∫ ω, B ω ∂μ) := by
    rw [← integral_add hg_int hB_int]; exact integral_nonneg hgB_nonneg
  linarith [(ENNReal.ofReal_le_ofReal_iff hsum_nonneg).1 hChain]

/-- **Clarke's Expectation Regularity and Directional Derivative Interchange Theorem**
(Clarke [1990], Theorem 2.7.2 & Remark 2.3.5; `optimization.tex:25-36`, `appendix.tex:507-521`). -/
theorem isClarkeRegularAt_integral_and_toReal_clarkeDirDeriv_eq
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖)
    (hreg : ∀ ω, IsClarkeRegularAt (fun θ ↦ f θ ω) θ₀) :
    IsClarkeRegularAt (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ ∧
      ∀ v : E,
        (clarkeDirDeriv (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ v).toReal =
          ∫ ω, (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal ∂μ := by
  let F : E → ℝ := fun θ ↦ ∫ ω, f θ ω ∂μ
  have hF_lip : IsLocallyLipschitzWithAt (∫ ω, K ω ∂μ) F θ₀ :=
    isLocallyLipschitzWithAt_integral_of_dominated hU hK_int hK_nonneg hf_int hlip
  refine isClarkeRegularAt_and_toReal_clarkeDirDeriv_eq_of_le_of_eventually_gt
    hF_lip.isLocallyLipschitzAt (fun v ↦ ?_) (fun v ε hε ↦ ?_)
  · obtain ⟨hdir_int, hdir_bd, _⟩ :=
      integrable_and_tendsto_integral_div_toReal_clarkeDirDeriv hU hK_int hK_nonneg hf_int hlip
        hreg v
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let L_F : ℝ := (clarkeDirDeriv F θ₀ v).toReal
    have hnot_ev : ¬ ∀ᶠ p : E × ℝ in 𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ),
        (((F (p.1 + p.2 • v) - F p.1) / p.2 : ℝ) : EReal) ≤
          ((L_F - ε : ℝ) : EReal) := by
      intro hev
      have hle : clarkeDirDeriv F θ₀ v ≤ ((L_F - ε : ℝ) : EReal) := by
        rw [clarkeDirDeriv_def]
        refine le_of_le_of_eq ?_
          (Filter.limsup_const (f := 𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ)) ((L_F - ε : ℝ) : EReal))
        rw [Filter.limsup_eq, Filter.limsup_eq]
        exact sInf_le_sInf fun a ha ↦ (hev.and ha).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
      rw [← hF_lip.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] at hle
      change L_F ≤ L_F - ε at hle; linarith
    rw [Filter.not_eventually] at hnot_ev
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    let W : Set (E × ℝ) := Metric.ball θ₀ (r / 2) ×ˢ Ioo 0 (r / (2 * (‖v‖ + 1)))
    have hW_mem : W ∈ 𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ) :=
      prod_mem_prod (Metric.ball_mem_nhds θ₀ (half_pos hr))
        (Ioo_mem_nhdsGT (div_pos hr (by positivity)))
    have hfreq : ∃ᶠ p : E × ℝ in 𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ),
        p ∈ W ∧ L_F - ε ≤ (F (p.1 + p.2 • v) - F p.1) / p.2 := by
      refine hnot_ev.mp ?_
      filter_upwards [hW_mem] with p hpW hnot_le
      rw [not_le, EReal.coe_lt_coe_iff] at hnot_le; exact ⟨hpW, hnot_le.le⟩
    obtain ⟨p, hp_tendsto, hp_prop⟩ := Filter.exists_seq_forall_of_frequently hfreq
    have hp_U : ∀ n, (p n).1 ∈ U ∧ (p n).1 + (p n).2 • v ∈ U ∧ 0 < (p n).2 := fun n ↦ by
      rcases (hp_prop n).1 with ⟨hy, ht₀, ht₁⟩
      have hyU : (p n).1 ∈ U := hball (Metric.ball_subset_ball (half_le_self hr.le) hy)
      have hytU : (p n).1 + (p n).2 • v ∈ U := hball <| Metric.mem_ball.2 <| by
        rw [dist_eq_norm, show (p n).1 + (p n).2 • v - θ₀ = (p n).2 • v + ((p n).1 - θ₀) by abel]
        have hy' : ‖(p n).1 - θ₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have htv : ‖(p n).2 • v‖ < r / 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht₀.le]
          calc (p n).2 * ‖v‖
              ≤ (p n).2 * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
            _ < (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
                mul_lt_mul_of_pos_right ht₁ (by positivity)
            _ = r / 2 := by field_simp
        exact (norm_add_le _ _).trans_lt ((add_lt_add htv hy').trans_eq (add_halves r))
      exact ⟨hyU, hytU, ht₀⟩
    let Δ : ℕ → Ω → ℝ := fun n ω ↦ (f ((p n).1 + (p n).2 • v) ω - f (p n).1 ω) / (p n).2
    have hΔ_int : ∀ n, Integrable (Δ n) μ := fun n ↦
      ((hf_int _ (hp_U n).2.1).sub (hf_int _ (hp_U n).1)).div_const (p n).2
    have hΔ_bd : ∀ n ω, |Δ n ω| ≤ K ω * ‖v‖ := fun n ω ↦ by
      dsimp only [Δ]
      have ht_pos := (hp_U n).2.2
      rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
      calc |f ((p n).1 + (p n).2 • v) ω - f (p n).1 ω|
          ≤ K ω * ‖(p n).1 + (p n).2 • v - (p n).1‖ :=
            hlip _ (hp_U n).2.1 _ (hp_U n).1 ω
        _ = K ω * ‖v‖ * (p n).2 := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]; ring
    have hΔ_lim : ∀ ω, ∀ δ > 0, ∀ᶠ n in atTop,
        Δ n ω ≤ (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal + δ := fun ω δ hδ ↦ by
      have hlip_ω : IsLocallyLipschitzWithAt (K ω) (fun θ ↦ f θ ω) θ₀ :=
        ⟨hK_nonneg ω, U, hU, fun θ₁ hθ₁ θ₂ hθ₂ ↦ hlip θ₁ hθ₁ θ₂ hθ₂ ω⟩
      have hlt : clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v <
          (((clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal + δ : ℝ) : EReal) := by
        conv_lhs => rw [← hlip_ω.coe_toReal_clarkeDirDeriv v]
        rw [EReal.coe_lt_coe_iff]; linarith
      filter_upwards [hp_tendsto.eventually (Filter.eventually_lt_of_limsup_lt hlt)] with n hn
      exact (EReal.coe_lt_coe_iff.1 hn).le
    have hc_le : ∀ n, L_F - ε ≤ ∫ ω, Δ n ω ∂μ := fun n ↦ by
      have hint_eq : (F ((p n).1 + (p n).2 • v) - F (p n).1) / (p n).2 = ∫ ω, Δ n ω ∂μ := by
        dsimp only [F, Δ]
        rw [← integral_sub (hf_int _ (hp_U n).2.1) (hf_int _ (hp_U n).1), integral_div]
      rw [← hint_eq]; exact (hp_prop n).2
    have hfatou := le_integral_of_forall_le_integral_of_eventually_le hΔ_int hdir_int
      (hK_int.mul_const ‖v‖) hΔ_bd hdir_bd hΔ_lim hc_le
    dsimp only [L_F] at hfatou; linarith
  · obtain ⟨_, _, htendsto⟩ :=
      integrable_and_tendsto_integral_div_toReal_clarkeDirDeriv hU hK_int hK_nonneg hf_int hlip
        hreg v
    filter_upwards [Metric.tendsto_nhds.1 htendsto ε hε] with t ht
    rw [Real.dist_eq, abs_lt] at ht; linarith

/-- **General Inclusion (`aumannSubdiffIntegral ⊆ clarkeSubdiff`)** (Clarke [1990], Theorem 2.7.2):
In any real normed space $E$, every Aumann expectation of a $\mu$-a.e. Clarke subgradient selector
belongs to the Clarke subdifferential of the expectation. -/
theorem aumannSubdiffIntegral_subset_clarkeSubdiff_integral
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖)
    (hreg : ∀ ω, IsClarkeRegularAt (fun θ ↦ f θ ω) θ₀) :
    aumannSubdiffIntegral f θ₀ μ ⊆ clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ := by
  rintro Ξ ⟨ξ, hξ_mem, hξ_int, hΞ_app⟩ v
  have hlip_ω : ∀ ω, IsLocallyLipschitzWithAt (K ω) (fun θ ↦ f θ ω) θ₀ :=
    fun ω ↦ ⟨hK_nonneg ω, U, hU, fun θ₁ hθ₁ θ₂ hθ₂ ↦ hlip θ₁ hθ₁ θ₂ hθ₂ ω⟩
  have hF_lip := isLocallyLipschitzWithAt_integral_of_dominated hU hK_int hK_nonneg hf_int hlip
  have hF_reg := isClarkeRegularAt_integral_and_toReal_clarkeDirDeriv_eq
    hU hK_int hK_nonneg hf_int hlip hreg
  obtain ⟨hdir_int, _, _⟩ :=
    integrable_and_tendsto_integral_div_toReal_clarkeDirDeriv hU hK_int hK_nonneg hf_int hlip
      hreg v
  rw [← hF_lip.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff, hF_reg.2 v, hΞ_app v]
  refine integral_mono_ae (hξ_int v) hdir_int (hξ_mem.mono fun ω hω ↦ ?_)
  have hle := hω v
  rwa [← (hlip_ω ω).coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] at hle

/-- **Measurable-selector inclusion into `clarkeSubdiff`** (Clarke [1990], Theorem 2.7.2):
Any weakly AE-measurable selector $\xi(\omega) \in \partial_C (f(\cdot, \omega))(\theta_0)$
($\mu$-a.e.) is weakly integrable and defines an element of `aumannSubdiffIntegral f θ₀ μ` and hence
of `clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀`. -/
theorem integral_clarkeSubdiff_mem_clarkeSubdiff_integral
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖)
    (hreg : ∀ ω, IsClarkeRegularAt (fun θ ↦ f θ ω) θ₀)
    {ξ : Ω → E →L[ℝ] ℝ}
    (hξ_mem : ∀ᵐ ω ∂μ, ξ ω ∈ clarkeSubdiff (fun θ ↦ f θ ω) θ₀)
    (hξ_meas : ∀ v : E, AEStronglyMeasurable (fun ω ↦ ξ ω v) μ) :
    (∀ v : E, Integrable (fun ω ↦ ξ ω v) μ) ∧
      ∃ Ξ ∈ clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀,
        Ξ ∈ aumannSubdiffIntegral f θ₀ μ ∧ ∀ v : E, Ξ v = ∫ ω, ξ ω v ∂μ := by
  have hlip_ω : ∀ ω, IsLocallyLipschitzWithAt (K ω) (fun θ ↦ f θ ω) θ₀ :=
    fun ω ↦ ⟨hK_nonneg ω, U, hU, fun θ₁ hθ₁ θ₂ hθ₂ ↦ hlip θ₁ hθ₁ θ₂ hθ₂ ω⟩
  have hξ_norm : ∀ v : E, ∀ᵐ ω ∂μ, ‖ξ ω v‖ ≤ K ω * ‖v‖ := fun v ↦
    hξ_mem.mono fun ω hω ↦
      ((ξ ω).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hlip_ω ω).norm_le_of_mem_clarkeSubdiff hω) (norm_nonneg v))
  have hξ_int : ∀ v : E, Integrable (fun ω ↦ ξ ω v) μ := fun v ↦
    (hK_int.mul_const ‖v‖).mono' (hξ_meas v) (hξ_norm v)
  let Ξ : E →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ ω, ξ ω v ∂μ
      map_add' := fun v₁ v₂ ↦ by simp_rw [(ξ _).map_add]; exact integral_add (hξ_int v₁) (hξ_int v₂)
      map_smul' := fun c v ↦ by
        simp_rw [(ξ _).map_smul, smul_eq_mul, RingHom.id_apply]; exact integral_const_mul c _ }
    (∫ ω, K ω ∂μ)
    (fun v ↦ by
      rw [← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hK_int.mul_const ‖v‖) (hξ_norm v))
  have hΞ_aum : Ξ ∈ aumannSubdiffIntegral f θ₀ μ := ⟨ξ, hξ_mem, hξ_int, fun _ ↦ rfl⟩
  exact ⟨hξ_int, Ξ,
    aumannSubdiffIntegral_subset_clarkeSubdiff_integral hU hK_int hK_nonneg hf_int hlip hreg hΞ_aum,
    hΞ_aum, fun _ ↦ rfl⟩

/-- **Singleton Expectation–Subdifferential Interchange** (Clarke [1990], Theorem 2.7.2;
`optimization.tex:32-35`, `appendix.tex:501-521`): in any real normed space $E$, when
$\partial_C (f(\cdot, \omega))(\theta_0) = \{\xi(\omega)\}$ is a singleton for every $\omega$, the
Clarke subdifferential of the expectation equals the singleton expected gradient. -/
theorem clarkeSubdiff_integral_eq_singleton_of_eq_singleton
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖)
    (hreg : ∀ ω, IsClarkeRegularAt (fun θ ↦ f θ ω) θ₀)
    {ξ : Ω → E →L[ℝ] ℝ}
    (hξ_eq : ∀ ω, clarkeSubdiff (fun θ ↦ f θ ω) θ₀ = {ξ ω}) :
    (∀ v : E, Integrable (fun ω ↦ ξ ω v) μ) ∧
      ∃ Ξ : E →L[ℝ] ℝ,
        (∀ v : E, Ξ v = ∫ ω, ξ ω v ∂μ) ∧
        clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ = {Ξ} ∧
        clarkeSubdiff (fun θ ↦ ∫ ω, -f θ ω ∂μ) θ₀ = {-Ξ} := by
  have hlip_ω : ∀ ω, IsLocallyLipschitzWithAt (K ω) (fun θ ↦ f θ ω) θ₀ :=
    fun ω ↦ ⟨hK_nonneg ω, U, hU, fun θ₁ hθ₁ θ₂ hθ₂ ↦ hlip θ₁ hθ₁ θ₂ hθ₂ ω⟩
  have hdir_ξ : ∀ ω v, (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal = ξ ω v := fun ω v ↦ by
    obtain ⟨η, hη, hη_eq⟩ := (hlip_ω ω).exists_mem_clarkeSubdiff_apply_eq v
    rw [hξ_eq ω, mem_singleton_iff] at hη
    subst hη; rw [← hη_eq, EReal.toReal_coe]
  have hξ_meas : ∀ v : E, AEStronglyMeasurable (fun ω ↦ ξ ω v) μ := fun v ↦ by
    obtain ⟨hdir_int, _, _⟩ :=
      integrable_and_tendsto_integral_div_toReal_clarkeDirDeriv hU hK_int hK_nonneg hf_int hlip
        hreg v
    simpa [hdir_ξ _ v] using hdir_int.aestronglyMeasurable
  obtain ⟨hξ_int, Ξ, _, _, hΞ_apply⟩ :=
    integral_clarkeSubdiff_mem_clarkeSubdiff_integral hU hK_int hK_nonneg hf_int hlip hreg
      (Eventually.of_forall fun ω ↦ by rw [hξ_eq ω]; exact rfl) hξ_meas
  have hF_reg := isClarkeRegularAt_integral_and_toReal_clarkeDirDeriv_eq
    hU hK_int hK_nonneg hf_int hlip hreg
  have hF_dir : ∀ v : E,
      (clarkeDirDeriv (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ v).toReal = Ξ v := fun v ↦ by
    rw [hF_reg.2 v, hΞ_apply v]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ hdir_ξ ω v)
  have hsub_F : clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ = {Ξ} :=
    clarkeSubdiff_eq_singleton_of_toReal_clarkeDirDeriv_eq hF_reg.1.isLocallyLipschitzAt hF_dir
  have hsub_negF : clarkeSubdiff (fun θ ↦ ∫ ω, -f θ ω ∂μ) θ₀ = {-Ξ} := by
    have hfun : (fun θ ↦ ∫ ω, -f θ ω ∂μ) = -(fun θ ↦ ∫ ω, f θ ω ∂μ) := by
      ext θ; exact integral_neg (f θ)
    rw [hfun, clarkeSubdiff_neg, hsub_F, Set.neg_singleton]
  exact ⟨hξ_int, Ξ, hΞ_apply, hsub_F, hsub_negF⟩

/-- **1D / Coordinate Expectation–Subdifferential Equality** (Clarke [1990], Theorem 2.7.2):
For any direction $v \in E$, the Clarke subdifferential of the 1D slice
$t \mapsto \int \omega, f(\theta_0 + t v, \omega)\,\mathrm{d}\mu$ at $t = 0$ equals the interval of
expected directional derivatives. -/
theorem clarkeSubdiff_integral_line_eq_Icc_integral
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖)
    (hreg : ∀ ω, IsClarkeRegularAt (fun θ ↦ f θ ω) θ₀) (v : E) :
    clarkeSubdiff (fun t : ℝ ↦ ∫ ω, f (θ₀ + t • v) ω ∂μ) 0 =
      {η : ℝ →L[ℝ] ℝ |
        η 1 ∈ Set.Icc
          (-(∫ ω, (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ (-v)).toReal ∂μ))
          (∫ ω, (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal ∂μ)} := by
  have hline_tendsto : Tendsto (fun t : ℝ ↦ θ₀ + t • v) (𝓝 (0 : ℝ)) (𝓝 θ₀) := by
    have hcont : Continuous (fun t : ℝ ↦ θ₀ + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hcont.tendsto (0 : ℝ)
  let V : Set ℝ := (fun t : ℝ ↦ θ₀ + t • v) ⁻¹' U
  have hV : V ∈ 𝓝 (0 : ℝ) := hline_tendsto.eventually hU
  have hg_int : ∀ t ∈ V, Integrable (fun ω ↦ f (θ₀ + t • v) ω) μ :=
    fun t ht ↦ hf_int (θ₀ + t • v) ht
  have hg_lip : ∀ t₁ ∈ V, ∀ t₂ ∈ V, ∀ ω,
      |f (θ₀ + t₁ • v) ω - f (θ₀ + t₂ • v) ω| ≤ (K ω * ‖v‖) * ‖t₁ - t₂‖ := by
    intro t₁ ht₁ t₂ ht₂ ω
    calc |f (θ₀ + t₁ • v) ω - f (θ₀ + t₂ • v) ω|
        ≤ K ω * ‖(θ₀ + t₁ • v) - (θ₀ + t₂ • v)‖ := hlip _ ht₁ _ ht₂ ω
      _ = (K ω * ‖v‖) * ‖t₁ - t₂‖ := by rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul]; ring
  have hlip_ω : ∀ ω, IsLocallyLipschitzWithAt (K ω) (fun θ ↦ f θ ω) θ₀ :=
    fun ω ↦ ⟨hK_nonneg ω, U, hU, fun θ₁ hθ₁ θ₂ hθ₂ ↦ hlip θ₁ hθ₁ θ₂ hθ₂ ω⟩
  have hg_reg_and_dir : ∀ ω,
      IsClarkeRegularAt (fun t : ℝ ↦ f (θ₀ + t • v) ω) 0 ∧
        ∀ s : ℝ, (clarkeDirDeriv (fun t : ℝ ↦ f (θ₀ + t • v) ω) 0 s).toReal =
          (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ (s • v)).toReal := by
    intro ω
    have hg_lip_ω : IsLocallyLipschitzWithAt (K ω * ‖v‖) (fun t : ℝ ↦ f (θ₀ + t • v) ω) 0 :=
      ⟨mul_nonneg (hK_nonneg ω) (norm_nonneg v), V, hV,
        fun t₁ ht₁ t₂ ht₂ ↦ hg_lip t₁ ht₁ t₂ ht₂ ω⟩
    refine isClarkeRegularAt_and_toReal_clarkeDirDeriv_eq_of_le_of_eventually_gt
      hg_lip_ω.isLocallyLipschitzAt (fun s ↦ ?_) (fun s ε hε ↦ ?_)
    · rcases eq_or_ne s 0 with rfl | _
      · simp
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have hlt : clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ (s • v) <
            (((clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ (s • v)).toReal + δ : ℝ) : EReal) := by
          conv_lhs => rw [← (hlip_ω ω).coe_toReal_clarkeDirDeriv (s • v)]
          rw [EReal.coe_lt_coe_iff]; linarith
        have hev := Filter.eventually_lt_of_limsup_lt hlt
        have hmap : Tendsto (fun p : ℝ × ℝ ↦ (θ₀ + p.1 • v, p.2))
            (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 θ₀ ×ˢ 𝓝[>] (0 : ℝ)) := by
          refine Tendsto.prodMk ?_ tendsto_snd
          have hcont : Continuous (fun p : ℝ × ℝ ↦ θ₀ + p.1 • v) :=
            continuous_const.add (continuous_fst.smul continuous_const)
          have h0 : Tendsto (fun p : ℝ × ℝ ↦ θ₀ + p.1 • v) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 θ₀) := by
            simpa using hcont.tendsto ((0 : ℝ), (0 : ℝ))
          exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
        have hev' : ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
            (((f (θ₀ + (p.1 + p.2 • s) • v) ω - f (θ₀ + p.1 • v) ω) / p.2 : ℝ) : EReal) ≤
              (((clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ (s • v)).toReal + δ : ℝ) : EReal) := by
          filter_upwards [hmap.eventually hev] with p hp
          have hrew : θ₀ + (p.1 + p.2 • s) • v = (θ₀ + p.1 • v) + p.2 • (s • v) := by
            rw [add_smul, smul_eq_mul, mul_smul, add_assoc]
          rw [hrew]; exact hp.le
        rw [← EReal.coe_le_coe_iff, hg_lip_ω.coe_toReal_clarkeDirDeriv s, clarkeDirDeriv_def]
        refine le_of_le_of_eq ?_
          (Filter.limsup_const (f := 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
            (((clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ (s • v)).toReal + δ : ℝ) : EReal))
        rw [Filter.limsup_eq, Filter.limsup_eq]
        exact sInf_le_sInf fun a ha ↦ (hev'.and ha).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
    · filter_upwards [Metric.tendsto_nhds.1 ((hreg ω).tendsto_div (s • v)) ε hε] with t ht
      have hrew : θ₀ + (0 + t • s) • v = θ₀ + t • (s • v) := by
        rw [zero_add, smul_eq_mul, mul_smul]
      rw [hrew, zero_smul, add_zero]; rw [Real.dist_eq, abs_lt] at ht; linarith
  have h1D_int := isClarkeRegularAt_integral_and_toReal_clarkeDirDeriv_eq
    hV (hK_int.mul_const ‖v‖) (fun ω ↦ mul_nonneg (hK_nonneg ω) (norm_nonneg v))
    hg_int hg_lip (fun ω ↦ (hg_reg_and_dir ω).1)
  rcases h1D_int.1.isLocallyLipschitzAt with ⟨K₁, hK₁⟩
  ext η
  rw [mem_clarkeSubdiff_iff, Set.mem_ofPred_eq, mem_Icc]
  have hdir1 : (clarkeDirDeriv (fun t : ℝ ↦ ∫ ω, f (θ₀ + t • v) ω ∂μ) 0 1).toReal =
      ∫ ω, (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ v).toReal ∂μ := by
    rw [h1D_int.2 1]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      have hω := (hg_reg_and_dir ω).2 1; rwa [one_smul] at hω)
  have hdir_m1 : (clarkeDirDeriv (fun t : ℝ ↦ ∫ ω, f (θ₀ + t • v) ω ∂μ) 0 (-1)).toReal =
      ∫ ω, (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ (-v)).toReal ∂μ := by
    rw [h1D_int.2 (-1)]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      have hω := (hg_reg_and_dir ω).2 (-1); rwa [neg_one_smul] at hω)
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ s ↦ ?_⟩
  · have h1 := h 1
    rw [← hK₁.coe_toReal_clarkeDirDeriv 1, EReal.coe_le_coe_iff, hdir1] at h1
    have hm1 := h (-1)
    rw [← hK₁.coe_toReal_clarkeDirDeriv (-1), EReal.coe_le_coe_iff, hdir_m1, η.map_neg] at hm1
    exact ⟨by linarith, h1⟩
  · rw [← hK₁.coe_toReal_clarkeDirDeriv s, EReal.coe_le_coe_iff]
    have hηs : η s = s * η 1 := by simpa [smul_eq_mul] using η.map_smul s (1 : ℝ)
    rw [hηs]
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hpos : 0 < -s := neg_pos.2 hs
      have hscale : (clarkeDirDeriv (fun t : ℝ ↦ ∫ ω, f (θ₀ + t • v) ω ∂μ) 0 s).toReal =
          (-s) * (clarkeDirDeriv (fun t : ℝ ↦ ∫ ω, f (θ₀ + t • v) ω ∂μ) 0 (-1)).toReal := by
        conv_lhs =>
          rw [show s = (-s) • (-1 : ℝ) by simp, clarkeDirDeriv_smul_right_of_pos _ 0 (-1) hpos,
            ← hK₁.coe_toReal_clarkeDirDeriv (-1), ← EReal.coe_mul, EReal.toReal_coe]
      rw [hscale, hdir_m1]; nlinarith
    · simp
    · have hscale : (clarkeDirDeriv (fun t : ℝ ↦ ∫ ω, f (θ₀ + t • v) ω ∂μ) 0 s).toReal =
          s * (clarkeDirDeriv (fun t : ℝ ↦ ∫ ω, f (θ₀ + t • v) ω ∂μ) 0 1).toReal := by
        conv_lhs =>
          rw [show s = s • (1 : ℝ) by simp, clarkeDirDeriv_smul_right_of_pos _ 0 1 hs,
            ← hK₁.coe_toReal_clarkeDirDeriv 1, ← EReal.coe_mul, EReal.toReal_coe]
      rw [hscale, hdir1]; nlinarith

end ExpectationRegularity

/-! ### 3. Finite-Dimensional Aumann–Clarke Interchange Equality (Clarke [1990], Theorem 2.7.2) -/

section FiniteDimAumannEquality

private def dotProd {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i * y i
private lemma dotProd_add_left {d : ℕ} (x₁ x₂ y : Fin d → ℝ) :
    dotProd (x₁ + x₂) y = dotProd x₁ y + dotProd x₂ y := by
  simp [dotProd, add_mul, Finset.sum_add_distrib]
private lemma dotProd_add_right {d : ℕ} (x y₁ y₂ : Fin d → ℝ) :
    dotProd x (y₁ + y₂) = dotProd x y₁ + dotProd x y₂ := by
  simp [dotProd, mul_add, Finset.sum_add_distrib]
private lemma dotProd_sub_left {d : ℕ} (x₁ x₂ y : Fin d → ℝ) :
    dotProd (x₁ - x₂) y = dotProd x₁ y - dotProd x₂ y := by
  simp [dotProd, sub_mul, Finset.sum_sub_distrib]
private lemma dotProd_sub_right {d : ℕ} (x y₁ y₂ : Fin d → ℝ) :
    dotProd x (y₁ - y₂) = dotProd x y₁ - dotProd x y₂ := by
  simp [dotProd, mul_sub, Finset.sum_sub_distrib]
private lemma dotProd_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    dotProd (c • x) y = c * dotProd x y := by simp [dotProd, mul_assoc, Finset.mul_sum]
private lemma dotProd_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    dotProd x (c • y) = c * dotProd x y := by simp [dotProd, mul_left_comm, Finset.mul_sum]
private lemma dotProd_neg_right {d : ℕ} (x y : Fin d → ℝ) :
    dotProd x (-y) = -dotProd x y := by simp [dotProd]
private lemma dotProd_single_right {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    dotProd x (Pi.single j 1) = x j := by classical simp [dotProd, Pi.single_apply]

private lemma abs_dotProd_le {d : ℕ} (x y : Fin d → ℝ) :
    |dotProd x y| ≤ (d : ℝ) * ‖x‖ * ‖y‖ := by
  calc |dotProd x y| ≤ ∑ i : Fin d, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, ‖x‖ * ‖y‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖x‖ * ‖y‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private noncomputable def dotProdCLM {d : ℕ} (w : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ dotProd x w
      map_add' := fun x₁ x₂ ↦ dotProd_add_left x₁ x₂ w
      map_smul' := fun c x ↦ by simp [dotProd_smul_left] }
    ((d : ℝ) * ‖w‖)
    (fun x ↦ by rw [Real.norm_eq_abs]; exact (abs_dotProd_le x w).trans_eq (by ring))

private lemma continuous_dotProd_left {d : ℕ} (w : Fin d → ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ dotProd x w) := (dotProdCLM w).continuous

private noncomputable def suppFn {d : ℕ} (S : Set (Fin d → ℝ)) (w : Fin d → ℝ) : ℝ :=
  sSup ((fun η ↦ dotProd η w) '' S)

private def supportFace {d : ℕ} (S : Set (Fin d → ℝ)) (w₀ : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {η ∈ S | dotProd η w₀ = suppFn S w₀}

private lemma exists_mem_supportFace {d : ℕ} {S : Set (Fin d → ℝ)}
    (hne : S.Nonempty) (hcomp : IsCompact S) (w₀ : Fin d → ℝ) :
    ∃ η ∈ S, dotProd η w₀ = suppFn S w₀ := by
  obtain ⟨η, hηS, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_dotProd_left w₀).continuousOn
  have hgr : IsGreatest ((fun η ↦ dotProd η w₀) '' S) (dotProd η w₀) :=
    ⟨⟨η, hηS, rfl⟩, by rintro _ ⟨η', hη', rfl⟩; exact hmax hη'⟩
  exact ⟨η, hηS, hgr.csSup_eq.symm⟩

private lemma dotProd_le_suppFn {d : ℕ} {S : Set (Fin d → ℝ)} (hcomp : IsCompact S)
    {η : Fin d → ℝ} (hη : η ∈ S) (w : Fin d → ℝ) :
    dotProd η w ≤ suppFn S w :=
  le_csSup ((hcomp.image (continuous_dotProd_left w)).bddAbove) ⟨η, hη, rfl⟩

private lemma abs_suppFn_le {d : ℕ} {S : Set (Fin d → ℝ)} {b : ℝ}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hb : ∀ η ∈ S, ‖η‖ ≤ b) (w : Fin d → ℝ) :
    |suppFn S w| ≤ (d : ℝ) * b * ‖w‖ := by
  obtain ⟨η, hηS, hη_eq⟩ := exists_mem_supportFace hne hcomp w
  rw [← hη_eq]
  have hb0 : 0 ≤ b := (norm_nonneg η).trans (hb η hηS)
  exact (abs_dotProd_le η w).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hb η hηS) (Nat.cast_nonneg d)) (norm_nonneg w))

private lemma abs_suppFn_sub_le {d : ℕ} {S : Set (Fin d → ℝ)} {b : ℝ}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hb : ∀ η ∈ S, ‖η‖ ≤ b) (w₁ w₂ : Fin d → ℝ) :
    |suppFn S w₁ - suppFn S w₂| ≤ (d : ℝ) * b * ‖w₁ - w₂‖ := by
  have hone : ∀ u v : Fin d → ℝ, suppFn S u - suppFn S v ≤ (d : ℝ) * b * ‖u - v‖ := fun u v ↦ by
    obtain ⟨η, hηS, hη_eq⟩ := exists_mem_supportFace hne hcomp u
    have hle := dotProd_le_suppFn hcomp hηS v
    have hdiff : dotProd η u - dotProd η v = dotProd η (u - v) := (dotProd_sub_right η u v).symm
    have hbd : dotProd η (u - v) ≤ (d : ℝ) * b * ‖u - v‖ :=
      ((le_abs_self _).trans (abs_dotProd_le η (u - v))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb η hηS) (Nat.cast_nonneg d)) (norm_nonneg _))
    linarith
  exact abs_sub_le_iff.mpr ⟨hone w₁ w₂, norm_sub_rev w₁ w₂ ▸ hone w₂ w₁⟩

private lemma supportFace_nonempty_compact_convex {d : ℕ} {S : Set (Fin d → ℝ)}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S) (w₀ : Fin d → ℝ) :
    (supportFace S w₀).Nonempty ∧ IsCompact (supportFace S w₀) ∧ Convex ℝ (supportFace S w₀) := by
  obtain ⟨η₀, hη₀S, hη₀_eq⟩ := exists_mem_supportFace hne hcomp w₀
  refine ⟨⟨η₀, hη₀S, hη₀_eq⟩, ?_, ?_⟩
  · exact hcomp.of_isClosed_subset
      (hcomp.isClosed.inter (isClosed_eq (continuous_dotProd_left w₀) continuous_const))
      fun _ h ↦ h.1
  · intro η₁ h₁ η₂ h₂ a b ha hb hab
    refine ⟨hconv h₁.1 h₂.1 ha hb hab, ?_⟩
    rw [dotProd_add_left, dotProd_smul_left, dotProd_smul_left, h₁.2, h₂.2, ← add_mul, hab,
      one_mul]

private lemma tendsto_suppFn_div_supportFace {d : ℕ} {S : Set (Fin d → ℝ)} {b : ℝ}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S) (hb : ∀ η ∈ S, ‖η‖ ≤ b)
    (w₀ w : Fin d → ℝ) :
    Tendsto
      (fun n : ℕ ↦ (suppFn S (w₀ + ((n : ℝ) + 1)⁻¹ • w) - suppFn S w₀) / ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (suppFn (supportFace S w₀) w)) := by
  have ⟨hF_ne, hF_comp, _⟩ := supportFace_nonempty_compact_convex hne hcomp hconv w₀
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let q : ℕ → ℝ := fun n ↦ (suppFn S (w₀ + t n • w) - suppFn S w₀) / t n
  have hge : ∀ n, suppFn (supportFace S w₀) w ≤ q n := fun n ↦ by
    obtain ⟨η, hηF, hη_eq⟩ := exists_mem_supportFace hF_ne hF_comp w
    have hle := dotProd_le_suppFn hcomp hηF.1 (w₀ + t n • w)
    rw [dotProd_add_right, dotProd_smul_right, hηF.2, hη_eq] at hle
    dsimp only [q]; rw [le_div_iff₀ (ht_pos n)]; linarith
  have hq_bd : ∀ n, |q n| ≤ (d : ℝ) * b * ‖w‖ := fun n ↦ by
    dsimp only [q]
    rw [abs_div, abs_of_pos (ht_pos n), div_le_iff₀ (ht_pos n)]
    have hsub := abs_suppFn_sub_le hne hcomp hb (w₀ + t n • w) w₀
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos n).le] at hsub
    exact hsub.trans_eq (by ring)
  rw [Metric.tendsto_atTop]
  intro ε hε
  suffices hev : ∀ᶠ n in atTop, q n < suppFn (supportFace S w₀) w + ε by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hge n], by linarith [hN n hn]⟩
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ n in atTop, suppFn (supportFace S w₀) w + ε ≤ q n :=
    hnot.mono fun n hn ↦ not_lt.mp hn
  obtain ⟨u, hu_tendsto, hu_ge⟩ := Filter.exists_seq_forall_of_frequently hfreq
  choose ηseq hηS hη_eq using fun k ↦ exists_mem_supportFace hne hcomp (w₀ + t (u k) • w)
  obtain ⟨ηbar, hηbarS, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq hηS
  have huψ : Tendsto (fun k ↦ t (u (ψ k))) atTop (𝓝 0) :=
    ht_lim.comp (hu_tendsto.comp hψ_mono.tendsto_atTop)
  have hq_le_dot : ∀ k, q (u k) ≤ dotProd (ηseq k) w := fun k ↦ by
    have hle0 := dotProd_le_suppFn hcomp (hηS k) w₀
    dsimp only [q]
    rw [← hη_eq k, dotProd_add_right, dotProd_smul_right, div_le_iff₀ (ht_pos (u k))]
    linarith
  have hdot_w0_ge : ∀ k, suppFn S w₀ - t (u k) * (2 * ((d : ℝ) * b * ‖w‖)) ≤
      dotProd (ηseq k) w₀ := fun k ↦ by
    have h1 : dotProd (ηseq k) w₀ + t (u k) * dotProd (ηseq k) w =
        suppFn S w₀ + t (u k) * q (u k) := by
      dsimp only [q]
      rw [mul_div_cancel₀ _ (ht_pos (u k)).ne', ← hη_eq k, dotProd_add_right, dotProd_smul_right]
      ring
    have hbd1 : |(q (u k))| ≤ (d : ℝ) * b * ‖w‖ := hq_bd (u k)
    have hbd2 : |dotProd (ηseq k) w| ≤ (d : ℝ) * b * ‖w‖ :=
      (abs_dotProd_le (ηseq k) w).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb _ (hηS k)) (Nat.cast_nonneg d)) (norm_nonneg w))
    have hq_lo := (abs_le.mp hbd1).1
    have hd_hi := (abs_le.mp hbd2).2
    nlinarith [ht_pos (u k)]
  have hlim_w0 : Tendsto (fun k ↦ dotProd (ηseq (ψ k)) w₀) atTop (𝓝 (dotProd ηbar w₀)) :=
    ((continuous_dotProd_left w₀).tendsto ηbar).comp hψ_lim
  have hlim_lb : Tendsto
      (fun k ↦ suppFn S w₀ - t (u (ψ k)) * (2 * ((d : ℝ) * b * ‖w‖))) atTop (𝓝 (suppFn S w₀)) := by
    simpa using tendsto_const_nhds.sub (huψ.mul tendsto_const_nhds)
  have hbar_ge : suppFn S w₀ ≤ dotProd ηbar w₀ :=
    le_of_tendsto_of_tendsto hlim_lb hlim_w0 (Eventually.of_forall fun k ↦ hdot_w0_ge (ψ k))
  have hbar_mem : ηbar ∈ supportFace S w₀ :=
    ⟨hηbarS, le_antisymm (dotProd_le_suppFn hcomp hηbarS w₀) hbar_ge⟩
  have hlim_w : Tendsto (fun k ↦ dotProd (ηseq (ψ k)) w) atTop (𝓝 (dotProd ηbar w)) :=
    ((continuous_dotProd_left w).tendsto ηbar).comp hψ_lim
  have hbar_w : suppFn (supportFace S w₀) w + ε ≤ dotProd ηbar w :=
    ge_of_tendsto hlim_w (Eventually.of_forall fun k ↦ (hu_ge (ψ k)).trans (hq_le_dot (ψ k)))
  linarith [dotProd_le_suppFn hF_comp hbar_mem w]

private structure IsMeasurableCompactConvex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (C : Ω → Set (Fin d → ℝ)) (B : Ω → ℝ) : Prop where
  intB : Integrable B μ
  nonnegB : ∀ ω, 0 ≤ B ω
  nonempty : ∀ ω, (C ω).Nonempty
  convex : ∀ ω, Convex ℝ (C ω)
  compact : ∀ ω, IsCompact (C ω)
  bound : ∀ ω, ∀ η ∈ C ω, ‖η‖ ≤ B ω
  meas : ∀ w : Fin d → ℝ, AEStronglyMeasurable (fun ω ↦ suppFn (C ω) w) μ

private lemma IsMeasurableCompactConvex.integrable_suppFn {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {C : Ω → Set (Fin d → ℝ)} {B : Ω → ℝ}
    (hC : IsMeasurableCompactConvex μ C B) (w : Fin d → ℝ) :
    Integrable (fun ω ↦ suppFn (C ω) w) μ :=
  ((hC.intB.const_mul (d : ℝ)).mul_const ‖w‖).mono' (hC.meas w) (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_suppFn_le (hC.nonempty ω) (hC.compact ω) (hC.bound ω) w).trans_eq (by ring))

private lemma IsMeasurableCompactConvex.supportFace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {C : Ω → Set (Fin d → ℝ)} {B : Ω → ℝ}
    (hC : IsMeasurableCompactConvex μ C B) (w₀ : Fin d → ℝ) :
    IsMeasurableCompactConvex μ (fun ω ↦ supportFace (C ω) w₀) B := by
  refine ⟨hC.intB, hC.nonnegB,
    fun ω ↦ (supportFace_nonempty_compact_convex (hC.nonempty ω) (hC.compact ω) (hC.convex ω) w₀).1,
    fun ω ↦ (supportFace_nonempty_compact_convex (hC.nonempty ω) (hC.compact ω) (hC.convex ω)
      w₀).2.2,
    fun ω ↦ (supportFace_nonempty_compact_convex (hC.nonempty ω) (hC.compact ω) (hC.convex ω)
      w₀).2.1,
    fun ω η hη ↦ hC.bound ω η hη.1,
    fun w ↦ ?_⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (Eventually.of_forall fun ω ↦
    tendsto_suppFn_div_supportFace (hC.nonempty ω) (hC.compact ω) (hC.convex ω) (hC.bound ω) w₀ w)
  exact (((hC.integrable_suppFn (w₀ + ((n : ℝ) + 1)⁻¹ • w)).sub
    (hC.integrable_suppFn w₀)).div_const _).aestronglyMeasurable

private noncomputable def lexFace {Ω : Type*} {d : ℕ} (C : Ω → Set (Fin d → ℝ))
    (w₀ : Fin d → ℝ) : ℕ → Ω → Set (Fin d → ℝ)
  | 0, ω => supportFace (C ω) w₀
  | k + 1, ω =>
      if hk : k < d then supportFace (lexFace C w₀ k ω) (Pi.single ⟨k, hk⟩ 1)
      else lexFace C w₀ k ω

private lemma lexFace_isMCC {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {C : Ω → Set (Fin d → ℝ)} {B : Ω → ℝ} (hC : IsMeasurableCompactConvex μ C B)
    (w₀ : Fin d → ℝ) : ∀ k : ℕ, IsMeasurableCompactConvex μ (lexFace C w₀ k) B
  | 0 => hC.supportFace w₀
  | k + 1 => by
      dsimp only [lexFace]
      split_ifs with hk
      · exact (lexFace_isMCC hC w₀ k).supportFace (Pi.single ⟨k, hk⟩ 1)
      · exact lexFace_isMCC hC w₀ k

private lemma lexFace_subset_mono {Ω : Type*} {d : ℕ} (C : Ω → Set (Fin d → ℝ))
    (w₀ : Fin d → ℝ) (ω : Ω) : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → lexFace C w₀ k₂ ω ⊆ lexFace C w₀ k₁ ω := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    have hstep : lexFace C w₀ (m + 1) ω ⊆ lexFace C w₀ m ω := by
      dsimp only [lexFace]
      split_ifs
      · exact fun _ h ↦ h.1
      · exact Subset.rfl
    exact hstep.trans ih

private lemma exists_measurable_supportFace_selector {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {C : Ω → Set (Fin d → ℝ)} {B : Ω → ℝ}
    (hC : IsMeasurableCompactConvex μ C B) (w₀ : Fin d → ℝ) :
    ∃ ξ : Ω → Fin d → ℝ,
      (∀ ω, ξ ω ∈ supportFace (C ω) w₀) ∧
      Integrable ξ μ ∧
      dotProd (∫ ω, ξ ω ∂μ) w₀ = ∫ ω, suppFn (C ω) w₀ ∂μ := by
  let ξ : Ω → Fin d → ℝ := fun ω j ↦ suppFn (lexFace C w₀ j.1 ω) (Pi.single j 1)
  have hξ_mem : ∀ ω, ξ ω ∈ supportFace (C ω) w₀ := fun ω ↦ by
    obtain ⟨η, hη⟩ := (lexFace_isMCC hC w₀ d).nonempty ω
    have heq : ξ ω = η := funext fun j ↦ by
      have hsub := lexFace_subset_mono C w₀ ω (Nat.succ_le_of_lt j.2) hη
      dsimp only [lexFace] at hsub
      rw [dite_eq_left j.2] at hsub
      have hval := hsub.2
      rw [dotProd_single_right] at hval
      exact hval.symm
    rw [heq]
    exact lexFace_subset_mono C w₀ ω (Nat.zero_le d) hη
  have hξ_int : Integrable ξ μ := by
    refine integrable_pi_iff.mpr fun j ↦ ?_
    exact (lexFace_isMCC hC w₀ j.1).integrable_suppFn (Pi.single j 1)
  refine ⟨ξ, hξ_mem, hξ_int, ?_⟩
  have hcomm := (dotProdCLM w₀).integral_comp_comm hξ_int
  change (dotProdCLM w₀) (∫ ω, ξ ω ∂μ) = ∫ ω, suppFn (C ω) w₀ ∂μ
  rw [← hcomm]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ (hξ_mem ω).2)

private def suppSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (C : Ω → Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {Ξ | ∀ w : Fin d → ℝ, dotProd Ξ w ≤ ∫ ω, suppFn (C ω) w ∂μ}

private def aumannSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (C : Ω → Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {Ξ | ∃ ξ : Ω → Fin d → ℝ, (∀ ω, ξ ω ∈ C ω) ∧ Integrable ξ μ ∧ Ξ = ∫ ω, ξ ω ∂μ}

private lemma aumannSet_subset_suppSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {C : Ω → Set (Fin d → ℝ)} {B : Ω → ℝ} (hC : IsMeasurableCompactConvex μ C B) :
    aumannSet μ C ⊆ suppSet μ C := by
  rintro Ξ ⟨ξ, hξC, hξ_int, rfl⟩ w
  have hcomm := (dotProdCLM w).integral_comp_comm hξ_int
  change (dotProdCLM w) (∫ ω, ξ ω ∂μ) ≤ _
  rw [← hcomm]
  exact integral_mono ((dotProdCLM w).integrable_comp hξ_int) (hC.integrable_suppFn w) fun ω ↦
    dotProd_le_suppFn (hC.compact ω) (hξC ω) w

private lemma convex_aumannSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {C : Ω → Set (Fin d → ℝ)} {B : Ω → ℝ} (hC : IsMeasurableCompactConvex μ C B) :
    Convex ℝ (aumannSet μ C) := by
  rintro _ ⟨ξ₁, h₁, hi₁, rfl⟩ _ ⟨ξ₂, h₂, hi₂, rfl⟩ a b ha hb hab
  refine ⟨fun ω ↦ a • ξ₁ ω + b • ξ₂ ω, fun ω ↦ hC.convex ω (h₁ ω) (h₂ ω) ha hb hab,
    (hi₁.smul a).add (hi₂.smul b), ?_⟩
  change _ = ∫ ω, ((a • ξ₁) ω + (b • ξ₂) ω) ∂μ
  rw [integral_add (hi₁.smul a) (hi₂.smul b)]
  change _ = (∫ ω, a • ξ₁ ω ∂μ) + (∫ ω, b • ξ₂ ω ∂μ)
  rw [integral_smul, integral_smul]

private lemma convex_suppSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (C : Ω → Set (Fin d → ℝ)) : Convex ℝ (suppSet μ C) := by
  intro Ξ₁ h₁ Ξ₂ h₂ a b ha hb hab w
  rw [dotProd_add_left, dotProd_smul_left, dotProd_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (h₁ w) ha
  have h2 := mul_le_mul_of_nonneg_left (h₂ w) hb
  linarith [show (a + b) * (∫ ω, suppFn (C ω) w ∂μ) = ∫ ω, suppFn (C ω) w ∂μ by rw [hab, one_mul]]

private lemma isCompact_suppSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {C : Ω → Set (Fin d → ℝ)} {B : Ω → ℝ} (hC : IsMeasurableCompactConvex μ C B) :
    IsCompact (suppSet μ C) := by
  have hclosed : IsClosed (suppSet μ C) := by
    rw [show suppSet μ C = ⋂ w : Fin d → ℝ, {Ξ | dotProd Ξ w ≤ ∫ ω, suppFn (C ω) w ∂μ} by
      ext Ξ; simp [suppSet]]
    exact isClosed_iInter fun w ↦ isClosed_le (continuous_dotProd_left w) continuous_const
  refine (isCompact_closedBall (0 : Fin d → ℝ) (∫ ω, B ω ∂μ)).of_isClosed_subset hclosed ?_
  intro Ξ hΞ
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (integral_nonneg hC.nonnegB)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hpos : Ξ i ≤ ∫ ω, B ω ∂μ := by
    calc Ξ i = dotProd Ξ (Pi.single i 1) := (dotProd_single_right Ξ i).symm
      _ ≤ ∫ ω, suppFn (C ω) (Pi.single i 1) ∂μ := hΞ (Pi.single i 1)
      _ ≤ ∫ ω, B ω ∂μ := integral_mono (hC.integrable_suppFn _) hC.intB fun ω ↦ by
          obtain ⟨η, hηC, hη_eq⟩ := exists_mem_supportFace (hC.nonempty ω) (hC.compact ω)
            (Pi.single i 1)
          rw [← hη_eq, dotProd_single_right]
          have hni : |η i| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm η i
          exact ((le_abs_self _).trans hni).trans (hC.bound ω η hηC)
  have hneg : -Ξ i ≤ ∫ ω, B ω ∂μ := by
    calc -Ξ i = dotProd Ξ (-Pi.single i 1) := by rw [dotProd_neg_right, dotProd_single_right]
      _ ≤ ∫ ω, suppFn (C ω) (-Pi.single i 1) ∂μ := hΞ (-Pi.single i 1)
      _ ≤ ∫ ω, B ω ∂μ := integral_mono (hC.integrable_suppFn _) hC.intB fun ω ↦ by
          obtain ⟨η, hηC, hη_eq⟩ := exists_mem_supportFace (hC.nonempty ω) (hC.compact ω)
            (-Pi.single i 1)
          rw [← hη_eq, dotProd_neg_right, dotProd_single_right]
          have hni : |η i| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm η i
          exact ((neg_le_abs _).trans hni).trans (hC.bound ω η hηC)
  exact ⟨by linarith, hpos⟩

private lemma mem_suppSet_supportFace_of_dotProd_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {C : Ω → Set (Fin d → ℝ)} {B : Ω → ℝ}
    (hC : IsMeasurableCompactConvex μ C B) {Ξ w₀ : Fin d → ℝ}
    (hΞ : Ξ ∈ suppSet μ C) (hmax : dotProd Ξ w₀ = ∫ ω, suppFn (C ω) w₀ ∂μ) :
    Ξ ∈ suppSet μ (fun ω ↦ supportFace (C ω) w₀) := by
  intro w
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
  let q : ℕ → Ω → ℝ := fun n ω ↦ (suppFn (C ω) (w₀ + t n • w) - suppFn (C ω) w₀) / t n
  have hq_meas : ∀ n, AEStronglyMeasurable (q n) μ := fun n ↦
    (((hC.integrable_suppFn (w₀ + t n • w)).sub
      (hC.integrable_suppFn w₀)).div_const (t n)).aestronglyMeasurable
  have hq_bd : ∀ n, ∀ᵐ ω ∂μ, ‖q n ω‖ ≤ (d : ℝ) * B ω * ‖w‖ := fun n ↦
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [q]
      rw [abs_div, abs_of_pos (ht_pos n), div_le_iff₀ (ht_pos n)]
      have hsub := abs_suppFn_sub_le (hC.nonempty ω) (hC.compact ω) (hC.bound ω)
        (w₀ + t n • w) w₀
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos n).le] at hsub
      exact hsub.trans_eq (by ring)
  have hq_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ q n ω) atTop (𝓝 (suppFn (supportFace (C ω) w₀) w)) :=
    Eventually.of_forall fun ω ↦
      tendsto_suppFn_div_supportFace (hC.nonempty ω) (hC.compact ω) (hC.convex ω)
        (hC.bound ω) w₀ w
  have hdct := tendsto_integral_of_dominated_convergence (fun ω ↦ (d : ℝ) * B ω * ‖w‖)
    hq_meas ((hC.intB.const_mul (d : ℝ)).mul_const ‖w‖) hq_bd hq_lim
  refine ge_of_tendsto hdct (Eventually.of_forall fun n ↦ ?_)
  have hstep : dotProd Ξ (w₀ + t n • w) ≤ ∫ ω, suppFn (C ω) (w₀ + t n • w) ∂μ := hΞ (w₀ + t n • w)
  rw [dotProd_add_right, dotProd_smul_right, hmax] at hstep
  have hint_q : ∫ ω, q n ω ∂μ =
      ((∫ ω, suppFn (C ω) (w₀ + t n • w) ∂μ) - (∫ ω, suppFn (C ω) w₀ ∂μ)) / t n := by
    dsimp only [q]
    rw [integral_div, integral_sub (hC.integrable_suppFn _) (hC.integrable_suppFn _)]
  rw [hint_q, le_div_iff₀ (ht_pos n)]
  linarith

private lemma suppSet_subset_aumannSet_by_dim {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {B : Ω → ℝ} :
    ∀ k : ℕ, ∀ (C : Ω → Set (Fin d → ℝ)), IsMeasurableCompactConvex μ C B →
      ∀ Ξ₀ ∈ suppSet μ C,
        Module.finrank ℝ
          (Submodule.span ℝ {x : Fin d → ℝ | ∃ Ξ ∈ suppSet μ C, x = Ξ - Ξ₀}) ≤ k →
        suppSet μ C ⊆ aumannSet μ C := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro C hC Ξ₀ hΞ₀ hdim Ξ hΞ
    let S₀ : Set (Fin d → ℝ) := {x | ∃ Ξ' ∈ suppSet μ C, x = Ξ' - Ξ₀}
    let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ S₀
    by_cases hW_bot : W = ⊥
    · have hEq : ∀ Ξ' ∈ suppSet μ C, Ξ' = Ξ₀ := fun Ξ' hΞ' ↦ by
        have hmem : Ξ' - Ξ₀ ∈ W := Submodule.subset_span ⟨Ξ', hΞ', rfl⟩
        rw [hW_bot, Submodule.mem_bot] at hmem
        exact sub_eq_zero.mp hmem
      obtain ⟨ξ, hξF, hξ_int, _⟩ := exists_measurable_supportFace_selector hC 0
      have hstar_aum : (∫ ω, ξ ω ∂μ) ∈ aumannSet μ C :=
        ⟨ξ, fun ω ↦ (hξF ω).1, hξ_int, rfl⟩
      have hstar_eq : (∫ ω, ξ ω ∂μ) = Ξ₀ := hEq _ (aumannSet_subset_suppSet hC hstar_aum)
      rw [hEq Ξ hΞ, ← hstar_eq]
      exact hstar_aum
    · let K_W : Set W := {y : W | Ξ₀ + y.1 ∈ suppSet μ C}
      have hK_conv : Convex ℝ K_W := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
        change Ξ₀ + (a • y₁.1 + b • y₂.1) ∈ suppSet μ C
        have heq : Ξ₀ + (a • y₁.1 + b • y₂.1) = a • (Ξ₀ + y₁.1) + b • (Ξ₀ + y₂.1) := by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
        rw [heq]
        exact convex_suppSet μ C hy₁ hy₂ ha hb hab
      have hK_closed : IsClosed K_W :=
        (isCompact_suppSet hC).isClosed.preimage
          (continuous_const.add continuous_subtype_val)
      have h0_KW : (0 : W) ∈ K_W := by simpa [K_W] using hΞ₀
      have hspan_KW : Submodule.span ℝ K_W = ⊤ := by
        have hmap : Submodule.map W.subtype (Submodule.span ℝ K_W) = Submodule.map W.subtype ⊤ := by
          refine le_antisymm (Submodule.map_mono le_top) ?_
          rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
          refine Submodule.span_le.mpr ?_
          rintro x ⟨Ξ', hΞ', rfl⟩
          exact Submodule.subset_span
            ⟨⟨Ξ' - Ξ₀, Submodule.subset_span ⟨Ξ', hΞ', rfl⟩⟩, by simpa [K_W], rfl⟩
        exact Submodule.map_injective_of_injective W.injective_subtype hmap
      have haff_top : affineSpan ℝ K_W = ⊤ := by
        have hdir : (affineSpan ℝ K_W).direction = ⊤ := by
          rw [direction_affineSpan, eq_top_iff, ← hspan_KW]
          refine Submodule.span_le.mpr fun y hy ↦ ?_
          have hsub : y -ᵥ (0 : W) ∈ vectorSpan ℝ K_W := vsub_mem_vectorSpan ℝ hy h0_KW
          simpa using hsub
        rw [eq_top_iff]
        intro y _
        have hmem : y -ᵥ (0 : W) ∈ (affineSpan ℝ K_W).direction := by rw [hdir]; trivial
        simpa using AffineSubspace.vadd_mem_of_mem_direction hmem
          (subset_affineSpan ℝ K_W h0_KW)
      obtain ⟨p_int, hp_int⟩ :=
        (hK_conv.interior_nonempty_iff_affineSpan_eq_top).mpr haff_top
      have hbdry : ∀ y_b ∈ K_W, y_b ∉ interior K_W → Ξ₀ + y_b.1 ∈ aumannSet μ C := by
        intro y_b hy_b hy_b_not
        obtain ⟨φ, hφ_lt⟩ :=
          geometric_hahn_banach_open_point hK_conv.interior isOpen_interior hy_b_not
        have hφ_le : ∀ y ∈ K_W, φ y ≤ φ y_b := fun y hy ↦ by
          have hseg : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → φ ((1 - t) • y + t • p_int) < φ y_b :=
            fun t ht ↦ hφ_lt _ (hK_conv.openSegment_self_interior_subset_interior hy hp_int
              ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩)
          have hlim : Tendsto (fun t : ℝ ↦ φ ((1 - t) • y + t • p_int)) (𝓝[>] (0 : ℝ))
              (𝓝 (φ y)) := by
            have hc : Continuous (fun t : ℝ ↦ φ ((1 - t) • y + t • p_int)) := by fun_prop
            have h0 : Tendsto (fun t : ℝ ↦ φ ((1 - t) • y + t • p_int)) (𝓝 (0 : ℝ)) (𝓝 (φ y)) := by
              simpa using hc.tendsto (0 : ℝ)
            exact h0.mono_left nhdsWithin_le_nhds
          exact le_of_tendsto hlim (by
            filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact (hseg t ht).le)
        obtain ⟨ψ, hψ_ext⟩ := LinearMap.exists_extend φ.toLinearMap
        let w_b : Fin d → ℝ := fun i ↦ ψ (Pi.single i 1)
        have hdot_ψ : ∀ z : Fin d → ℝ, dotProd z w_b = ψ z := fun z ↦ by
          have hz : z = ∑ i : Fin d, z i • Pi.single i (1 : ℝ) := by
            ext j; simp [Pi.single_apply]
          conv_rhs => rw [hz, map_sum]
          simp [dotProd, w_b, map_smul]
        have hdot_φ : ∀ y : W, dotProd y.1 w_b = φ y := fun y ↦ by
          rw [hdot_ψ y.1]
          exact LinearMap.congr_fun hψ_ext y
        let Ξ_b : Fin d → ℝ := Ξ₀ + y_b.1
        have hΞ_b_mem : Ξ_b ∈ suppSet μ C := hy_b
        have hΞ_b_max_all : ∀ Ξ' ∈ suppSet μ C, dotProd Ξ' w_b ≤ dotProd Ξ_b w_b := fun Ξ' hΞ' ↦ by
          let y' : W := ⟨Ξ' - Ξ₀, Submodule.subset_span ⟨Ξ', hΞ', rfl⟩⟩
          have hy'K : y' ∈ K_W := by simpa [K_W, y'] using hΞ'
          have h1 := hφ_le y' hy'K
          rw [← hdot_φ y', ← hdot_φ y_b] at h1
          have hrew : dotProd Ξ' w_b - dotProd Ξ₀ w_b = dotProd y'.1 w_b := by
            rw [← dotProd_sub_left]
          have hrew_b : dotProd Ξ_b w_b - dotProd Ξ₀ w_b = dotProd y_b.1 w_b := by
            rw [← dotProd_sub_left]; simp [Ξ_b]
          linarith
        obtain ⟨ξ_star, hξ_star_F, hξ_star_int, hξ_star_dot⟩ :=
          exists_measurable_supportFace_selector hC w_b
        have hstar_mem : (∫ ω, ξ_star ω ∂μ) ∈ suppSet μ C :=
          aumannSet_subset_suppSet hC ⟨ξ_star, fun ω ↦ (hξ_star_F ω).1, hξ_star_int, rfl⟩
        have hΞ_b_eq : dotProd Ξ_b w_b = ∫ ω, suppFn (C ω) w_b ∂μ :=
          le_antisymm (hΞ_b_mem w_b) (hξ_star_dot ▸ hΞ_b_max_all _ hstar_mem)
        let C' : Ω → Set (Fin d → ℝ) := fun ω ↦ supportFace (C ω) w_b
        have hC' : IsMeasurableCompactConvex μ C' B := hC.supportFace w_b
        have hΞ_b_C' : Ξ_b ∈ suppSet μ C' :=
          mem_suppSet_supportFace_of_dotProd_eq hC hΞ_b_mem hΞ_b_eq
        let S' : Set (Fin d → ℝ) := {x | ∃ Ξ' ∈ suppSet μ C', x = Ξ' - Ξ_b}
        let W' : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ S'
        have hC'_sub : suppSet μ C' ⊆ suppSet μ C := fun Ξ' hΞ' w ↦
          (hΞ' w).trans (integral_mono (hC'.integrable_suppFn w) (hC.integrable_suppFn w) fun ω ↦
            by
              obtain ⟨η, hηF, hη_eq⟩ := exists_mem_supportFace (hC'.nonempty ω) (hC'.compact ω) w
              rw [← hη_eq]; exact dotProd_le_suppFn (hC.compact ω) hηF.1 w)
        have hW'_le : W' ≤ W := by
          refine Submodule.span_le.mpr ?_
          rintro x ⟨Ξ', hΞ', rfl⟩
          have h1 : Ξ' - Ξ₀ ∈ W := Submodule.subset_span ⟨Ξ', hC'_sub hΞ', rfl⟩
          have h2 : Ξ_b - Ξ₀ ∈ W := Submodule.subset_span ⟨Ξ_b, hΞ_b_mem, rfl⟩
          have hsub : Ξ' - Ξ_b = (Ξ' - Ξ₀) - (Ξ_b - Ξ₀) := by abel
          rw [hsub]; exact W.sub_mem h1 h2
        have hW'_ker : ∀ x ∈ W', dotProd x w_b = 0 := by
          have hle_ker : W' ≤ LinearMap.ker ψ := by
            refine Submodule.span_le.mpr ?_
            rintro x ⟨Ξ', hΞ', rfl⟩
            change ψ (Ξ' - Ξ_b) = 0
            rw [← hdot_ψ, dotProd_sub_left]
            have hup : dotProd Ξ' w_b ≤ ∫ ω, suppFn (C ω) w_b ∂μ := (hC'_sub hΞ') w_b
            have hlo : -(dotProd Ξ' w_b) ≤ -(∫ ω, suppFn (C ω) w_b ∂μ) := by
              have hm := hΞ' (-w_b)
              rw [dotProd_neg_right] at hm
              have hneg_eq : ∫ ω, suppFn (C' ω) (-w_b) ∂μ = -(∫ ω, suppFn (C ω) w_b ∂μ) := by
                rw [← integral_neg]
                refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
                dsimp only
                obtain ⟨η, hηF, hη_eq⟩ := exists_mem_supportFace (hC'.nonempty ω)
                  (hC'.compact ω) (-w_b)
                rw [← hη_eq, dotProd_neg_right, hηF.2]
              linarith
            linarith
          intro x hx; rw [hdot_ψ]; exact hle_ker hx
        have hW'_lt : W' < W := by
          refine lt_of_le_of_ne hW'_le fun heq ↦ ?_
          have hmem : y_b.1 - p_int.1 ∈ W' := by rw [heq]; exact W.sub_mem y_b.2 p_int.2
          have h0 := hW'_ker _ hmem
          rw [dotProd_sub_left, hdot_φ y_b, hdot_φ p_int] at h0
          linarith [hφ_lt p_int hp_int]
        have hdim' : Module.finrank ℝ W' < k :=
          (Submodule.finrank_lt_finrank_of_lt hW'_lt).trans_le hdim
        have hmem_aum' : Ξ_b ∈ aumannSet μ C' :=
          ih (Module.finrank ℝ W') hdim' C' hC' Ξ_b hΞ_b_C' le_rfl hΞ_b_C'
        rcases hmem_aum' with ⟨ξ, hξC', hξ_int, hξ_eq⟩
        exact ⟨ξ, fun ω ↦ (hξC' ω).1, hξ_int, hξ_eq⟩
      obtain ⟨u, hu_ne⟩ : ∃ u : W, u ≠ 0 := by
        by_contra hall; push Not at hall
        apply hW_bot; rw [eq_bot_iff]; intro x hx; exact congrArg Subtype.val (hall ⟨x, hx⟩)
      let y_Ξ : W := ⟨Ξ - Ξ₀, Submodule.subset_span ⟨Ξ, hΞ, rfl⟩⟩
      have hy_Ξ_K : y_Ξ ∈ K_W := by simpa [K_W, y_Ξ] using hΞ
      have hK_bdd : ∃ R : ℝ, ∀ y ∈ K_W, ‖y‖ ≤ R := by
        obtain ⟨R, hR⟩ := (isCompact_suppSet hC).isBounded.subset_closedBall Ξ₀
        refine ⟨R, fun y hy ↦ ?_⟩
        have hmem := hR hy
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hmem
        exact hmem
      obtain ⟨R, hR⟩ := hK_bdd
      have hray : ∀ v : W, v ≠ 0 → ∃ t : ℝ, 0 ≤ t ∧
          y_Ξ + t • v ∈ K_W ∧ y_Ξ + t • v ∉ interior K_W := fun v hv ↦ by
        let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ y_Ξ + t • v ∈ K_W}
        have hT0 : (0 : ℝ) ∈ T := ⟨le_rfl, by simpa using hy_Ξ_K⟩
        have hT_closed : IsClosed T :=
          isClosed_Ici.inter (hK_closed.preimage (continuous_const.add (continuous_id.smul
            continuous_const)))
        have hT_bdd : BddAbove T := by
          refine ⟨(R + ‖y_Ξ‖) / ‖v‖, fun t ht ↦ ?_⟩
          have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          rw [le_div_iff₀ hv_pos]
          have h1 : ‖t • v‖ = ‖(y_Ξ + t • v) - y_Ξ‖ := by rw [add_sub_cancel_left]
          have h2 : ‖t • v‖ ≤ R + ‖y_Ξ‖ := by
            have htri := norm_sub_le (y_Ξ + t • v) y_Ξ
            have hbd := hR _ ht.2
            linarith
          rwa [norm_smul, Real.norm_of_nonneg ht.1] at h2
        have hts_mem : sSup T ∈ T := hT_closed.csSup_mem ⟨0, hT0⟩ hT_bdd
        refine ⟨sSup T, hts_mem.1, hts_mem.2, fun hint ↦ ?_⟩
        have hcont : Continuous (fun δ : ℝ ↦ (y_Ξ + sSup T • v) + δ • v) := by fun_prop
        have h0 : Tendsto (fun δ : ℝ ↦ (y_Ξ + sSup T • v) + δ • v) (𝓝 (0 : ℝ))
            (𝓝 (y_Ξ + sSup T • v)) := by simpa using hcont.tendsto 0
        have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
            (y_Ξ + sSup T • v) + δ • v ∈ interior K_W :=
          (h0.mono_left nhdsWithin_le_nhds).eventually (isOpen_interior.mem_nhds hint)
        have hpos_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ :=
          self_mem_nhdsWithin (s := Ioi (0 : ℝ))
        obtain ⟨δ, hδ_pos, hδ_int⟩ := (hpos_ev.and hev).exists
        have hmemT : sSup T + δ ∈ T := by
          refine ⟨add_nonneg hts_mem.1 hδ_pos.le, ?_⟩
          have heq : y_Ξ + (sSup T + δ) • v = (y_Ξ + sSup T • v) + δ • v := by
            rw [add_smul, add_assoc]
          rw [heq]; exact interior_subset hδ_int
        linarith [le_csSup hT_bdd hmemT]
      obtain ⟨t_pos, ht_pos0, hy_posK, hy_pos_not⟩ := hray u hu_ne
      obtain ⟨t_neg, ht_neg0, hy_negK, hy_neg_not⟩ := hray (-u) (neg_ne_zero.mpr hu_ne)
      have hpos_aum : Ξ₀ + (y_Ξ + t_pos • u).1 ∈ aumannSet μ C :=
        hbdry _ hy_posK hy_pos_not
      have hneg_aum : Ξ₀ + (y_Ξ + t_neg • (-u)).1 ∈ aumannSet μ C :=
        hbdry _ hy_negK hy_neg_not
      rcases eq_or_lt_of_le (add_nonneg ht_pos0 ht_neg0) with hsum0 | hsum_pos
      · have ht0 : t_pos = 0 := by linarith
        simpa [ht0, y_Ξ] using hpos_aum
      · let α : ℝ := t_neg / (t_pos + t_neg)
        let β : ℝ := t_pos / (t_pos + t_neg)
        have hα0 : 0 ≤ α := div_nonneg ht_neg0 hsum_pos.le
        have hβ0 : 0 ≤ β := div_nonneg ht_pos0 hsum_pos.le
        have hαβ : α + β = 1 := by
          dsimp only [α, β]; rw [← add_div, add_comm t_neg t_pos, div_self hsum_pos.ne']
        have hcomb : Ξ = α • (Ξ₀ + (y_Ξ + t_pos • u).1) + β • (Ξ₀ + (y_Ξ + t_neg • (-u)).1) := by
          have h1 : (y_Ξ + t_pos • u).1 = (Ξ - Ξ₀) + t_pos • u.1 := rfl
          have h2 : (y_Ξ + t_neg • (-u)).1 = (Ξ - Ξ₀) + t_neg • (-u.1) := rfl
          rw [h1, h2]
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          dsimp only [α, β]
          field_simp [hsum_pos.ne']
          ring
        rw [hcomb]
        exact convex_aumannSet hC hpos_aum hneg_aum hα0 hβ0 hαβ

/-- **Clarke's Finite-Dimensional Expectation–Subdifferential Interchange Theorem**
(Clarke [1990], Theorem 2.7.2; `optimization.tex:32-36`, `appendix.tex:513-521`):
In a finite-dimensional real normed space $E$, under an integrable local Lipschitz envelope $K$ on
$U \in \mathcal{N}(\theta_0)$ and pointwise Clarke regularity of $\theta \mapsto f(\theta, \omega)$
at $\theta_0$, the Clarke subdifferential of the expectation equals the Aumann expectation of the
pointwise Clarke subdifferentials:
$$\partial_C \left(\theta \mapsto \int_\Omega f(\theta, \omega)\,\mathrm{d}\mu\right)(\theta_0)
  = \mathrm{aumannSubdiffIntegral}\;f\;\theta_0\;\mu.$$ -/
theorem clarkeSubdiff_integral_eq_aumannSubdiffIntegral
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖)
    (hreg : ∀ ω, IsClarkeRegularAt (fun θ ↦ f θ ω) θ₀) :
    clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ = aumannSubdiffIntegral f θ₀ μ := by
  refine Subset.antisymm ?_
    (aumannSubdiffIntegral_subset_clarkeSubdiff_integral hU hK_int hK_nonneg hf_int hlip hreg)
  let d : ℕ := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let e : (E →L[ℝ] ℝ) ≃L[ℝ] (Fin d → ℝ) := dualCoordEquiv
  let eE : (Fin d → ℝ) ≃L[ℝ] E := b.equivFun.symm.toContinuousLinearEquiv
  have he_dot : ∀ (ξ : E →L[ℝ] ℝ) (w : Fin d → ℝ), dotProd (e ξ) w = ξ (eE w) := fun ξ w ↦ by
    have hw : eE w = ∑ i : Fin d, w i • b i := by
      change b.equivFun.symm w = ∑ i : Fin d, w i • b i
      exact b.equivFun_symm_apply w
    rw [hw, map_sum]
    simp only [dotProd, map_smul, smul_eq_mul, mul_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show e ξ i = ξ (b i) from dualCoordEquiv_apply ξ i]
  have hlip_ω : ∀ ω, IsLocallyLipschitzWithAt (K ω) (fun θ ↦ f θ ω) θ₀ :=
    fun ω ↦ ⟨hK_nonneg ω, U, hU, fun θ₁ hθ₁ θ₂ hθ₂ ↦ hlip θ₁ hθ₁ θ₂ hθ₂ ω⟩
  let C : Ω → Set (Fin d → ℝ) := fun ω ↦ e '' clarkeSubdiff (fun θ ↦ f θ ω) θ₀
  let B : Ω → ℝ := fun ω ↦ ‖e.toContinuousLinearMap‖ * K ω
  have hsupp_eq : ∀ ω w, suppFn (C ω) w = (clarkeDirDeriv (fun θ ↦ f θ ω) θ₀ (eE w)).toReal := by
    intro ω w
    rw [(hlip_ω ω).toReal_clarkeDirDeriv_eq_sSup (eE w)]
    dsimp only [suppFn, C]
    rw [Set.image_image]
    congr 1; ext r
    simp only [Set.mem_image, he_dot]
  have hC : IsMeasurableCompactConvex μ C B := by
    refine ⟨hK_int.const_mul _, fun ω ↦ mul_nonneg (norm_nonneg _) (hK_nonneg ω),
      fun ω ↦ ((hlip_ω ω).nonempty_clarkeSubdiff).image e,
      fun ω ↦ (convex_clarkeSubdiff _ _).linear_image e.toLinearMap,
      fun ω ↦ ?_, fun ω η hη ↦ ?_, fun w ↦ ?_⟩
    · have hsub_comp : IsCompact (clarkeSubdiff (fun θ ↦ f θ ω) θ₀) :=
        (isCompact_closedBall (0 : E →L[ℝ] ℝ) (K ω)).of_isClosed_subset
          (isClosed_clarkeSubdiff _ _) fun ξ hξ ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (hlip_ω ω).norm_le_of_mem_clarkeSubdiff hξ
      exact hsub_comp.image e.continuous
    · rcases hη with ⟨ξ, hξ, rfl⟩
      exact (e.toContinuousLinearMap.le_opNorm ξ).trans
        (mul_le_mul_of_nonneg_left ((hlip_ω ω).norm_le_of_mem_clarkeSubdiff hξ) (norm_nonneg _))
    · simp_rw [hsupp_eq]
      exact (integrable_and_tendsto_integral_div_toReal_clarkeDirDeriv hU hK_int hK_nonneg
        hf_int hlip hreg (eE w)).1.aestronglyMeasurable
  have hF_lip := isLocallyLipschitzWithAt_integral_of_dominated hU hK_int hK_nonneg hf_int hlip
  have hF_reg := isClarkeRegularAt_integral_and_toReal_clarkeDirDeriv_eq
    hU hK_int hK_nonneg hf_int hlip hreg
  intro Ξ hΞ
  have heΞ : e Ξ ∈ suppSet μ C := fun w ↦ by
    rw [he_dot Ξ w]
    simp_rw [hsupp_eq]
    rw [← hF_reg.2 (eE w)]
    have hle := hΞ (eE w)
    rwa [← hF_lip.coe_toReal_clarkeDirDeriv (eE w), EReal.coe_le_coe_iff] at hle
  have hdim_le : Module.finrank ℝ
      (Submodule.span ℝ {x : Fin d → ℝ | ∃ Ξ' ∈ suppSet μ C, x = Ξ' - e Ξ}) ≤ d := by
    have hle := Submodule.finrank_le
      (Submodule.span ℝ {x : Fin d → ℝ | ∃ Ξ' ∈ suppSet μ C, x = Ξ' - e Ξ})
    simpa [Module.finrank_fin_fun] using hle
  have hmem_aum : e Ξ ∈ aumannSet μ C :=
    suppSet_subset_aumannSet_by_dim d C hC (e Ξ) heΞ hdim_le heΞ
  rcases hmem_aum with ⟨η_sel, hηC, hη_int, hη_eq⟩
  rw [mem_aumannSubdiffIntegral_iff_bochner]
  refine ⟨fun ω ↦ e.symm (η_sel ω), Eventually.of_forall fun ω ↦ ?_,
    e.symm.toContinuousLinearMap.integrable_comp hη_int, ?_⟩
  · dsimp only
    rcases hηC ω with ⟨ξ, hξ, hξ_eq⟩
    rw [← hξ_eq, e.symm_apply_apply]; exact hξ
  · have hcomm := e.symm.integral_comp_comm (μ := μ) η_sel
    rw [hcomm, ← hη_eq, e.symm_apply_apply]

/-- **Clarke's Finite-Dimensional Expectation–Subdifferential Interchange Theorem for
Negatively Regular Integrands** (Clarke [1990], Theorem 2.7.2 & Remark 2.3.5;
`optimization.tex:32-36`, `appendix.tex:513-521`):
If $\theta \mapsto -f(\theta, \omega)$ is Clarke regular at $\theta_0$ for every $\omega$, then
$\theta \mapsto -\int_\Omega f(\theta, \omega)\,\mathrm{d}\mu$ is Clarke regular at $\theta_0$ and
$$\partial_C \left(\theta \mapsto \int_\Omega f(\theta, \omega)\,\mathrm{d}\mu\right)(\theta_0)
  = \mathrm{aumannSubdiffIntegral}\;f\;\theta_0\;\mu.$$ -/
theorem clarkeSubdiff_integral_eq_aumannSubdiffIntegral_of_neg_clarkeRegular
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖)
    (hreg_neg : ∀ ω, IsClarkeRegularAt (fun θ ↦ -f θ ω) θ₀) :
    IsClarkeRegularAt (fun θ ↦ -∫ ω, f θ ω ∂μ) θ₀ ∧
      clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ = aumannSubdiffIntegral f θ₀ μ := by
  have hlip_neg : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |-f θ₁ ω - -f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖ :=
    fun θ₁ hθ₁ θ₂ hθ₂ ω ↦ by
      rw [show |-f θ₁ ω - -f θ₂ ω| = |f θ₁ ω - f θ₂ ω| by rw [← abs_neg]; ring_nf]
      exact hlip θ₁ hθ₁ θ₂ hθ₂ ω
  have hf_neg_int : ∀ θ ∈ U, Integrable (fun ω ↦ -f θ ω) μ :=
    fun θ hθ ↦ (hf_int θ hθ).neg
  have hfun_neg : (fun θ ↦ -∫ ω, f θ ω ∂μ) = fun θ ↦ ∫ ω, -f θ ω ∂μ := by
    ext θ; exact (integral_neg (f θ)).symm
  have hreg_int := (isClarkeRegularAt_integral_and_toReal_clarkeDirDeriv_eq
    (f := fun θ ω ↦ -f θ ω) hU hK_int hK_nonneg hf_neg_int hlip_neg hreg_neg).1
  have hsub_neg := clarkeSubdiff_integral_eq_aumannSubdiffIntegral
    (f := fun θ ω ↦ -f θ ω) hU hK_int hK_nonneg hf_neg_int hlip_neg hreg_neg
  refine ⟨hfun_neg ▸ hreg_int, ?_⟩
  rw [← hfun_neg, aumannSubdiffIntegral_neg] at hsub_neg
  have hsub_neg' : -clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ = -aumannSubdiffIntegral f θ₀ μ := by
    rwa [show (fun θ ↦ -∫ ω, f θ ω ∂μ) = -(fun θ ↦ ∫ ω, f θ ω ∂μ) from rfl,
      clarkeSubdiff_neg] at hsub_neg
  calc clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀
      = -(-clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀) := (neg_neg _).symm
    _ = -(-aumannSubdiffIntegral f θ₀ μ) := congrArg Neg.neg hsub_neg'
    _ = aumannSubdiffIntegral f θ₀ μ := neg_neg _

/-- **Clarke's Finite-Dimensional Expectation–Subdifferential Interchange Theorem** on the canonical
`MeasureTheory.aumannIntegral` (Clarke [1990], Theorem 2.7.2; `optimization.tex:32-36`,
`appendix.tex:513-521`). -/
theorem clarkeSubdiff_integral_eq_aumannIntegral
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖)
    (hreg : ∀ ω, IsClarkeRegularAt (fun θ ↦ f θ ω) θ₀) :
    clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ =
      MeasureTheory.aumannIntegral μ (fun ω ↦ clarkeSubdiff (fun θ ↦ f θ ω) θ₀) := by
  rw [clarkeSubdiff_integral_eq_aumannSubdiffIntegral hU hK_int hK_nonneg hf_int hlip hreg]
  exact aumannSubdiffIntegral_eq_aumannIntegral fun ω ↦
    IsLocallyLipschitzWithAt.nonempty_clarkeSubdiff
      ⟨hK_nonneg ω, U, hU, fun θ₁ hθ₁ θ₂ hθ₂ ↦ hlip θ₁ hθ₁ θ₂ hθ₂ ω⟩

/-- **Clarke's Finite-Dimensional Expectation–Subdifferential Interchange Theorem for Negatively
Regular Integrands** on the canonical `MeasureTheory.aumannIntegral` (Clarke [1990], Theorem 2.7.2
& Remark 2.3.5; `optimization.tex:32-36`, `appendix.tex:513-521`). -/
theorem clarkeSubdiff_integral_eq_aumannIntegral_of_neg_clarkeRegular
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → Ω → ℝ} {θ₀ : E} {U : Set E} {K : Ω → ℝ}
    (hU : U ∈ 𝓝 θ₀) (hK_int : Integrable K μ) (hK_nonneg : ∀ ω, 0 ≤ K ω)
    (hf_int : ∀ θ ∈ U, Integrable (f θ) μ)
    (hlip : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, ∀ ω, |f θ₁ ω - f θ₂ ω| ≤ K ω * ‖θ₁ - θ₂‖)
    (hreg_neg : ∀ ω, IsClarkeRegularAt (fun θ ↦ -f θ ω) θ₀) :
    IsClarkeRegularAt (fun θ ↦ -∫ ω, f θ ω ∂μ) θ₀ ∧
      clarkeSubdiff (fun θ ↦ ∫ ω, f θ ω ∂μ) θ₀ =
        MeasureTheory.aumannIntegral μ (fun ω ↦ clarkeSubdiff (fun θ ↦ f θ ω) θ₀) := by
  have h := clarkeSubdiff_integral_eq_aumannSubdiffIntegral_of_neg_clarkeRegular
    hU hK_int hK_nonneg hf_int hlip hreg_neg
  refine ⟨h.1, h.2.trans (aumannSubdiffIntegral_eq_aumannIntegral fun ω ↦ ?_)⟩
  exact IsLocallyLipschitzWithAt.nonempty_clarkeSubdiff
    ⟨hK_nonneg ω, U, hU, fun θ₁ hθ₁ θ₂ hθ₂ ↦ hlip θ₁ hθ₁ θ₂ hθ₂ ω⟩

end FiniteDimAumannEquality

end Papers.arxiv_2103_03606
