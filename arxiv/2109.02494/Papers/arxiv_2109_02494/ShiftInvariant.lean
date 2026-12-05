module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.Defs
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame

import PaperLib.Analysis.Gabor.GaussianWindow
import PaperLib.Analysis.InnerProductSpace.ShiftInvariantSpace
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# General Theory of Shift-Invariant Spaces

Formalization of Section 2.1 of Grohs–Liehr (*Constr. Approx.* 59 (2024), 61–111,
`arXiv:2109.02494v4`):

- Periodicity, scaling, a.e. summability, and $L^1 \cap L^2$ agreement of the spectral
  periodizations `phiPeriodizationLp` ($\Phi_\beta$) and `psiPeriodizationLp` ($\Psi_\beta$).
- **Theorem 2.1** (`thm_riesz_basis_characterization`): characterization of $(T_{\beta n} \phi)_n$
  forming a Riesz basis for $V_\beta^2(\phi)$ with bounds $(A, B)$ via the condition
  $\beta A \le \Phi_\beta(t) \le \beta B$ a.e. on $[0, 1]$, obtained by rescaling to
  `PaperLib.Analysis.InnerProductSpace.ShiftInvariantSpace`.
- Closedness of $V_\beta^2(\phi)$ and unique $\ell^2(\mathbb{Z})$ expansion characterization.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate Real

namespace Papers.arxiv_2109_02494

/-! ### 1. Periodization Identities for $\Phi_\beta$ and $\Psi_\beta$ -/

/-- The spectral sum $\Phi_\beta(t) = \sum_{n \in \mathbb{Z}} |\hat{\phi}((t+n)/\beta)|^2$ is
$1$-periodic. -/
theorem phiPeriodizationLp_periodic (β : ℝ) (φhat : Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ)
    (k : ℤ) : phiPeriodizationLp β φhat (t + k) = phiPeriodizationLp β φhat t := by
  simp only [phiPeriodizationLp_def]
  rw [← (Equiv.addRight k).tsum_eq (fun n : ℤ ↦ ‖φhat ((t + (n : ℝ)) / β)‖ ^ 2)]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add]
  ring_nf

/-- Spectral sum $\Psi_\beta(\omega) = \sum_{n \in \mathbb{Z}} |\hat{\phi}(\omega + n/\beta)|^2$
is $(1/\beta)$-periodic for $\beta \neq 0$. -/
theorem psiPeriodizationLp_periodic {β : ℝ} (hβ : β ≠ 0)
    (φhat : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) (k : ℤ) :
    psiPeriodizationLp β φhat (ω + (k : ℝ) / β) = psiPeriodizationLp β φhat ω := by
  simp only [psiPeriodizationLp_def]
  rw [← (Equiv.addRight k).tsum_eq (fun n : ℤ ↦ ‖φhat (ω + (n : ℝ) / β)‖ ^ 2)]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add]
  have heq : ω + (k : ℝ) / β + (n : ℝ) / β = ω + ((n : ℝ) + (k : ℝ)) / β := by
    field_simp [hβ]
    ring
  rw [heq]

/-- Scaling relation $\Phi_\beta(t) = \Psi_\beta(t / \beta)$. -/
theorem phiPeriodizationLp_eq_psiPeriodizationLp (β : ℝ)
    (φhat : Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ) :
    phiPeriodizationLp β φhat t = psiPeriodizationLp β φhat (t / β) := by
  simp only [phiPeriodizationLp_def, psiPeriodizationLp_def]
  refine tsum_congr fun n ↦ ?_
  rw [add_div]

private theorem quasiMeasurePreserving_div_add {β : ℝ} (hβ : β ≠ 0) (n : ℤ) :
    QuasiMeasurePreserving (fun t : ℝ ↦ (t + (n : ℝ)) / β) volume volume := by
  have heq : (fun t : ℝ ↦ (t + (n : ℝ)) / β) =
      (fun u : ℝ ↦ β⁻¹ • u) ∘ (fun t : ℝ ↦ t + (n : ℝ)) := by
    ext t
    simp [div_eq_inv_mul]
  rw [heq]
  exact (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hβ)).comp
    (measurePreserving_add_right volume (n : ℝ)).quasiMeasurePreserving

/-- For $\phi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, `phiPeriodization β φ` agrees a.e. with
`phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ₂.toLp φ))`. -/
theorem phiPeriodization_ae_eq_phiPeriodizationLp {β : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ}
    (hφ₁ : Integrable φ volume) (hφ₂ : MemLp φ 2 volume) :
    (fun t ↦ phiPeriodization β φ t) =ᵐ[volume]
      phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ₂.toLp φ)) := by
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n : ℤ,
      (Lp.fourierTransformₗᵢ ℝ ℂ (hφ₂.toLp φ)) ((t + (n : ℝ)) / β) =
        𝓕 φ ((t + (n : ℝ)) / β) :=
    ae_all_iff.2 fun n ↦
      (quasiMeasurePreserving_div_add hβ.ne' n).ae_eq_comp (hφ₁.coeFn_fourier_toLp hφ₂)
  filter_upwards [hae] with t ht
  simp only [phiPeriodization_def, phiPeriodizationLp_def]
  exact tsum_congr fun n ↦ by rw [ht n]

/-- For $\phi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, `psiPeriodization β φ` agrees a.e. with
`psiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ₂.toLp φ))`. -/
theorem psiPeriodization_ae_eq_psiPeriodizationLp (β : ℝ) {φ : ℝ → ℂ}
    (hφ₁ : Integrable φ volume) (hφ₂ : MemLp φ 2 volume) :
    (fun ω ↦ psiPeriodization β φ ω) =ᵐ[volume]
      psiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ₂.toLp φ)) := by
  have hae : ∀ᵐ ω ∂(volume : Measure ℝ), ∀ n : ℤ,
      (Lp.fourierTransformₗᵢ ℝ ℂ (hφ₂.toLp φ)) (ω + (n : ℝ) / β) =
        𝓕 φ (ω + (n : ℝ) / β) :=
    ae_all_iff.2 fun n ↦
      (measurePreserving_add_right volume ((n : ℝ) / β)).quasiMeasurePreserving.ae_eq_comp
        (hφ₁.coeFn_fourier_toLp hφ₂)
  filter_upwards [hae] with ω hω
  simp only [psiPeriodization_def, psiPeriodizationLp_def]
  exact tsum_congr fun n ↦ by rw [hω n]

private def shiftCell (β : ℝ) (n : ℤ) : Set ℝ :=
  Set.Ioc ((n : ℝ) / β) (((n : ℝ) + 1) / β)

private theorem measurableSet_shiftCell (β : ℝ) (n : ℤ) : MeasurableSet (shiftCell β n) :=
  measurableSet_Ioc

private theorem pairwise_disjoint_shiftCell {β : ℝ} (hβ : 0 < β) :
    Pairwise fun m n ↦ Disjoint (shiftCell β m) (shiftCell β n) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro x hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
    have hm2 : x ≤ ((m : ℝ) + 1) / β := hm.2
    have hn1 : (n : ℝ) / β < x := hn.1
    have hdiv : ((m : ℝ) + 1) / β ≤ (n : ℝ) / β := div_le_div_of_nonneg_right hle hβ.le
    linarith
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
    have hn2 : x ≤ ((n : ℝ) + 1) / β := hn.2
    have hm1 : (m : ℝ) / β < x := hm.1
    have hdiv : ((n : ℝ) + 1) / β ≤ (m : ℝ) / β := div_le_div_of_nonneg_right hle hβ.le
    linarith

private theorem iUnion_shiftCell {β : ℝ} (hβ : 0 < β) :
    (⋃ n : ℤ, shiftCell β n) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true, shiftCell, mem_Ioc]
  refine ⟨⌈β * x⌉ - 1, ?_, ?_⟩
  · rw [div_lt_iff₀ hβ]
    have h1 : ((⌈β * x⌉ - 1 : ℤ) : ℝ) < β * x := by
      rw [Int.cast_sub, Int.cast_one, sub_lt_iff_lt_add]
      exact Int.ceil_lt_add_one (β * x)
    linarith
  · rw [le_div_iff₀ hβ]
    have h2 : β * x ≤ ((⌈β * x⌉ : ℤ) : ℝ) := Int.le_ceil (β * x)
    push_cast
    linarith

private theorem preimage_add_shiftCell {β : ℝ} (n : ℤ) :
    (· + (n : ℝ) / β) ⁻¹' shiftCell β n = Set.Ioc (0 : ℝ) (1 / β) := by
  ext ω
  simp only [mem_preimage, shiftCell, mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · linarith
    · have : (1 / β : ℝ) = ((n : ℝ) + 1) / β - (n : ℝ) / β := by rw [add_div, add_sub_cancel_left]
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · linarith
    · have : ((n : ℝ) + 1) / β = 1 / β + (n : ℝ) / β := by rw [add_div]; ring
      linarith

private theorem lintegral_tsum_shift_Ioc {β : ℝ} (hβ : 0 < β) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω in Set.Ioc (0 : ℝ) (1 / β), (∑' n : ℤ, F (ω + (n : ℝ) / β)) = ∫⁻ ξ : ℝ, F ξ := by
  have hmeas (n : ℤ) : AEMeasurable (fun ω : ℝ ↦ F (ω + (n : ℝ) / β))
      (volume.restrict (Set.Ioc (0 : ℝ) (1 / β))) :=
    (hF.comp (measurable_id.add_const _)).aemeasurable
  rw [lintegral_tsum hmeas, ← setLIntegral_univ, ← iUnion_shiftCell hβ,
    lintegral_iUnion (measurableSet_shiftCell β) (pairwise_disjoint_shiftCell hβ)]
  refine tsum_congr fun n ↦ ?_
  have hpres := measurePreserving_add_right (volume : Measure ℝ) ((n : ℝ) / β)
  have hlt := hpres.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight ((n : ℝ) / β)).measurableEmbedding F (shiftCell β n)
  rw [preimage_add_shiftCell] at hlt
  exact hlt

private theorem integral_tsum_shift_Ioc {β : ℝ} (hβ : 0 < β) {F : ℝ → ℂ}
    (hF : Integrable F volume) :
    (HasSum (fun n : ℤ ↦ ∫ ω in Set.Ioc (0 : ℝ) (1 / β), F (ω + (n : ℝ) / β))
      (∫ ξ : ℝ, F ξ)) ∧
    (∀ᵐ ω ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / β))),
      Summable (fun n : ℤ ↦ F (ω + (n : ℝ) / β))) ∧
    (∫ ω in Set.Ioc (0 : ℝ) (1 / β), ∑' n : ℤ, F (ω + (n : ℝ) / β)) = ∫ ξ : ℝ, F ξ := by
  have hshift_norm (n : ℤ) :
      ∫ ω in Set.Ioc (0 : ℝ) (1 / β), ‖F (ω + (n : ℝ) / β)‖ = ∫ ξ in shiftCell β n, ‖F ξ‖ := by
    have hpres := measurePreserving_add_right (volume : Measure ℝ) ((n : ℝ) / β)
    have hst := hpres.setIntegral_preimage_emb
      (MeasurableEquiv.addRight ((n : ℝ) / β)).measurableEmbedding (fun ω ↦ ‖F ω‖)
      (shiftCell β n)
    rw [preimage_add_shiftCell] at hst
    exact hst
  have hshift (n : ℤ) :
      ∫ ω in Set.Ioc (0 : ℝ) (1 / β), F (ω + (n : ℝ) / β) = ∫ ξ in shiftCell β n, F ξ := by
    have hpres := measurePreserving_add_right (volume : Measure ℝ) ((n : ℝ) / β)
    have hst := hpres.setIntegral_preimage_emb
      (MeasurableEquiv.addRight ((n : ℝ) / β)).measurableEmbedding F (shiftCell β n)
    rw [preimage_add_shiftCell] at hst
    exact hst
  have hnorm_sum : HasSum (fun n : ℤ ↦ ∫ ξ in shiftCell β n, ‖F ξ‖) (∫ ξ : ℝ, ‖F ξ‖) := by
    have hs := hasSum_integral_iUnion (μ := volume) (f := fun ω ↦ ‖F ω‖)
      (measurableSet_shiftCell β) (pairwise_disjoint_shiftCell hβ)
      (by simpa only [iUnion_shiftCell hβ] using hF.norm.integrableOn)
    simpa only [iUnion_shiftCell hβ, setIntegral_univ] using hs
  have hhas : HasSum (fun n : ℤ ↦ ∫ ω in Set.Ioc (0 : ℝ) (1 / β), F (ω + (n : ℝ) / β))
      (∫ ξ : ℝ, F ξ) := by
    have hs := hasSum_integral_iUnion (μ := volume) (f := F) (measurableSet_shiftCell β)
      (pairwise_disjoint_shiftCell hβ) (by simpa only [iUnion_shiftCell hβ] using hF.integrableOn)
    simp only [iUnion_shiftCell hβ, setIntegral_univ] at hs
    exact hs.congr_fun fun n ↦ hshift n
  have hmem (n : ℤ) : Integrable (fun ω ↦ F (ω + (n : ℝ) / β))
      (volume.restrict (Set.Ioc (0 : ℝ) (1 / β))) := by
    have hpres := measurePreserving_add_right (volume : Measure ℝ) ((n : ℝ) / β)
    rw [← preimage_add_shiftCell (β := β) n]
    exact (hpres.integrableOn_comp_preimage (MeasurableEquiv.addRight _).measurableEmbedding).2
      hF.integrableOn
  have hsum_int : Summable fun n : ℤ ↦ ∫ ω in Set.Ioc (0 : ℝ) (1 / β),
      ‖F (ω + (n : ℝ) / β)‖ := by
    simpa only [hshift_norm] using hnorm_sum.summable
  have hfin : (∫⁻ ω in Set.Ioc (0 : ℝ) (1 / β), ∑' n : ℤ, ‖F (ω + (n : ℝ) / β)‖ₑ) ≠ ⊤ := by
    have hlt : (∫⁻ ω in Set.Ioc (0 : ℝ) (1 / β), ∑' n : ℤ, ‖F (ω + (n : ℝ) / β)‖ₑ) < ⊤ := by
      have hfm : AEStronglyMeasurable F volume := hF.aestronglyMeasurable
      let F₀ := hfm.mk F
      have hF₀m : Measurable (fun ω ↦ ‖F₀ ω‖ₑ) := hfm.stronglyMeasurable_mk.measurable.eNorm
      have hae_shift : ∀ᵐ ω ∂(volume : Measure ℝ), ∀ n : ℤ,
          ‖F (ω + (n : ℝ) / β)‖ₑ = ‖F₀ (ω + (n : ℝ) / β)‖ₑ :=
        ae_all_iff.2 fun n ↦ ((measurePreserving_add_right volume ((n : ℝ) / β)
          ).quasiMeasurePreserving.ae_eq_comp hfm.ae_eq_mk).mono fun ω hω ↦ by
            dsimp only [Function.comp_apply] at hω ⊢
            rw [hω]
      calc ∫⁻ ω in Set.Ioc (0 : ℝ) (1 / β), ∑' n : ℤ, ‖F (ω + (n : ℝ) / β)‖ₑ
          = ∫⁻ ω in Set.Ioc (0 : ℝ) (1 / β), ∑' n : ℤ, ‖F₀ (ω + (n : ℝ) / β)‖ₑ :=
            lintegral_congr_ae (ae_restrict_of_ae (hae_shift.mono fun ω hω ↦ by simp_rw [hω]))
        _ = ∫⁻ ξ : ℝ, ‖F₀ ξ‖ₑ := lintegral_tsum_shift_Ioc hβ hF₀m
        _ = ∫⁻ ξ : ℝ, ‖F ξ‖ₑ :=
            lintegral_congr_ae (hfm.ae_eq_mk.symm.mono fun ξ hξ ↦ congrArg (‖·‖ₑ) hξ)
        _ < ⊤ := hF.hasFiniteIntegral
    exact hlt.ne
  have hae_sum : ∀ᵐ ω ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / β))),
      Summable (fun n : ℤ ↦ F (ω + (n : ℝ) / β)) := by
    have hmeas_sum : AEMeasurable (fun ω ↦ ∑' n : ℤ, ‖F (ω + (n : ℝ) / β)‖ₑ)
        (volume.restrict (Set.Ioc (0 : ℝ) (1 / β))) :=
      AEMeasurable.tsum fun n ↦ (hmem n).aestronglyMeasurable.eNorm
    filter_upwards [ae_lt_top' hmeas_sum hfin] with ω hω
    exact (tsum_eNorm_ne_top_iff_summable_norm.1 hω.ne).of_norm
  have hint_eq : (∫ ω in Set.Ioc (0 : ℝ) (1 / β), ∑' n : ℤ, F (ω + (n : ℝ) / β)) =
      ∫ ξ : ℝ, F ξ := by
    rw [← integral_tsum_of_summable_integral_norm hmem hsum_int]
    exact hhas.tsum_eq
  exact ⟨hhas, hae_sum, hint_eq⟩

private theorem ae_of_shiftPeriodic_Ioc {β : ℝ} (hβ : 0 < β) {P : ℝ → Prop}
    (hper : ∀ (k : ℤ) (ω : ℝ), P (ω + (k : ℝ) / β) ↔ P ω)
    (hIoc : ∀ᵐ ω ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / β))), P ω) :
    ∀ᵐ ω ∂(volume : Measure ℝ), P ω := by
  have hfull : ∀ᵐ ω ∂(volume : Measure ℝ), ∀ k : ℤ,
      ω + (k : ℝ) / β ∈ Set.Ioc (0 : ℝ) (1 / β) → P (ω + (k : ℝ) / β) :=
    ae_all_iff.2 fun k ↦ (measurePreserving_add_right volume ((k : ℝ) / β)
      ).quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Ioc).1 hIoc)
  have h_k : ∀ k : ℤ, ∀ᵐ ω ∂(volume.restrict (shiftCell β k)), P ω := by
    intro k
    rw [ae_restrict_iff' (measurableSet_shiftCell β k)]
    filter_upwards [hfull] with ω hω hmem
    have hmem0 : ω + (-k : ℤ) / β ∈ Set.Ioc (0 : ℝ) (1 / β) := by
      have : ω + ((-k : ℤ) : ℝ) / β = ω - (k : ℝ) / β := by simp [sub_eq_add_neg, neg_div]
      rw [this]
      simp only [shiftCell, mem_Ioc] at hmem ⊢
      refine ⟨by linarith [hmem.1], ?_⟩
      have : ((k : ℝ) + 1) / β - (k : ℝ) / β = 1 / β := by rw [add_div, add_sub_cancel_left]
      linarith [hmem.2]
    exact (hper (-k) ω).1 (hω (-k) hmem0)
  have h_univ : ∀ᵐ ω ∂(volume.restrict (⋃ n : ℤ, shiftCell β n)), P ω :=
    (ae_restrict_iUnion_iff (shiftCell β) P).2 h_k
  rwa [iUnion_shiftCell hβ, Measure.restrict_univ] at h_univ

/-- For any $g \in L^2(\mathbb{R})$, $\sum_{n \in \mathbb{Z}} |g(\omega + n/\beta)|^2$ converges
almost everywhere. -/
theorem ae_summable_psiPeriodizationLp {β : ℝ} (hβ : 0 < β) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ ω ∂(volume : Measure ℝ), Summable fun n : ℤ ↦ ‖g (ω + (n : ℝ) / β)‖ ^ 2 := by
  have hint : Integrable (fun ξ : ℝ ↦ ((‖g ξ‖ ^ 2 : ℝ) : ℂ)) volume := by
    have hg : Integrable (fun ξ : ℝ ↦ ‖g ξ‖ ^ 2) volume := (Lp.memLp g).norm.integrable_sq
    exact hg.ofReal
  have hIoc := (integral_tsum_shift_Ioc hβ hint).2.1
  have hIoc_real : ∀ᵐ ω ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / β))),
      Summable fun n : ℤ ↦ ‖g (ω + (n : ℝ) / β)‖ ^ 2 := by
    filter_upwards [hIoc] with ω hω
    have hre : Summable fun n : ℤ ↦ (((‖g (ω + (n : ℝ) / β)‖ ^ 2 : ℝ) : ℂ)).re :=
      Complex.reCLM.summable hω
    simp only [Complex.ofReal_re] at hre
    exact hre
  refine ae_of_shiftPeriodic_Ioc hβ (fun k ω ↦ ?_) hIoc_real
  have heq : (fun n : ℤ ↦ ‖g (ω + (k : ℝ) / β + (n : ℝ) / β)‖ ^ 2) =
      (fun n : ℤ ↦ ‖g (ω + ((n + k : ℤ) : ℝ) / β)‖ ^ 2) := by
    ext n
    have : ω + (k : ℝ) / β + (n : ℝ) / β = ω + ((n + k : ℤ) : ℝ) / β := by
      push_cast; field_simp [hβ.ne']; ring
    rw [this]
  rw [heq]
  exact Equiv.summable_iff (Equiv.addRight k) (f := fun n : ℤ ↦ ‖g (ω + (n : ℝ) / β)‖ ^ 2)

/-- For any $g \in L^2(\mathbb{R})$, $\sum_{n \in \mathbb{Z}} |g((t + n)/\beta)|^2$ converges
almost everywhere. -/
theorem ae_summable_phiPeriodizationLp {β : ℝ} (hβ : 0 < β) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ), Summable fun n : ℤ ↦ ‖g ((t + (n : ℝ)) / β)‖ ^ 2 := by
  have heq : (fun t : ℝ ↦ t / β) = fun t : ℝ ↦ β⁻¹ • t := by
    ext t; simp [div_eq_inv_mul]
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ t / β) volume volume :=
    heq ▸ Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hβ.ne')
  filter_upwards [hqmp.ae (ae_summable_psiPeriodizationLp hβ g)] with t ht
  simpa only [add_div] using ht

/-! ### 2. Bridge to `ShiftInvariantSpace` and Theorem 2.1 -/

/-- The $\beta\mathbb{Z}$-shift family $n \mapsto T_{\beta n}\phi$ viewed inside
`shiftInvariantSubspaceLp β hφ`. -/
@[expose]
def shiftBasisLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) (n : ℤ) :
    shiftInvariantSubspaceLp β hφ :=
  ⟨Gabor.translateLp (β * n) (hφ.toLp φ),
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩

@[simp, grind =]
theorem coe_shiftBasisLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) (n : ℤ) :
    (shiftBasisLp β hφ n : Lp ℂ 2 (volume : Measure ℝ)) =
      Gabor.translateLp (β * n) (hφ.toLp φ) := rfl

private def e1MeasEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private theorem measurePreserving_e1 : MeasurePreserving e1MeasEquiv volume volume :=
  ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _).trans
    (PiLp.volume_preserving_toLp (Fin 1))

private theorem measurePreserving_e1_symm :
    MeasurePreserving e1MeasEquiv.symm volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 1))

private def lpRealToEuclidean :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_e1_symm measurePreserving_e1
    (Eventually.of_forall e1MeasEquiv.left_inv)

private theorem coeFn_lpRealToEuclidean (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(lpRealToEuclidean g) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
      fun x ↦ g (x 0) := by
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_e1_symm
    measurePreserving_e1 (Eventually.of_forall e1MeasEquiv.left_inv) g] with x hx
  exact hx

private theorem coeFn_lpRealToEuclidean_symm
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (⇑(lpRealToEuclidean.symm g) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ g (e1MeasEquiv t) := by
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ measurePreserving_e1_symm
    measurePreserving_e1 (Eventually.of_forall e1MeasEquiv.left_inv) g] with t ht
  exact ht

private theorem bochnerPlancherelEquiv_lpRealToEuclidean (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (lpRealToEuclidean g) =
      lpRealToEuclidean (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ (by positivity)
        (Lp.fourierTransformₗᵢ ℝ ℂ g)) := by
  refine DenseRange.induction_on (p := fun f ↦
      Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (lpRealToEuclidean f) =
        lpRealToEuclidean (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ (by positivity)
          (Lp.fourierTransformₗᵢ ℝ ℂ f)))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g
    (isClosed_eq
      ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ).continuous.comp
        lpRealToEuclidean.continuous)
      (lpRealToEuclidean.continuous.comp
        ((Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ (by positivity)).continuous.comp
          (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)))
    fun s ↦ ?_
  have hs1 : Integrable (s : ℝ → ℂ) volume := s.integrable
  have hs2 : MemLp (s : ℝ → ℂ) 2 volume := s.memLp 2 volume
  have hsto : SchwartzMap.toLpCLM ℝ ℂ 2 volume s = hs2.toLp (s : ℝ → ℂ) :=
    Lp.ext_iff.mpr ((s.coeFn_toLp 2 volume).trans hs2.coeFn_toLp.symm)
  let u : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ s (x 0)
  have hu1 : Integrable u volume :=
    (measurePreserving_e1_symm.integrable_comp_emb e1MeasEquiv.symm.measurableEmbedding).2 hs1
  have hu2 : MemLp u 2 volume := hs2.comp_measurePreserving measurePreserving_e1_symm
  have hE1 : lpRealToEuclidean (hs2.toLp (s : ℝ → ℂ)) = hu2.toLp u := Lp.ext_iff.mpr <| by
    have hq := measurePreserving_e1_symm.quasiMeasurePreserving
    filter_upwards [coeFn_lpRealToEuclidean (hs2.toLp (s : ℝ → ℂ)),
      hq.ae_eq_comp hs2.coeFn_toLp, hu2.coeFn_toLp] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  rw [hsto, hE1]
  apply Lp.ext_iff.mpr
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hq_dil : QuasiMeasurePreserving (fun ξ : ℝ ↦ (2 * Real.pi)⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hpi.ne')
  have h_e1_q : QuasiMeasurePreserving e1MeasEquiv.symm volume volume :=
    measurePreserving_e1_symm.quasiMeasurePreserving
  filter_upwards [hu1.coeFn_bochnerPlancherelEquiv_toLp hu2,
    coeFn_lpRealToEuclidean (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ (by positivity)
      (Lp.fourierTransformₗᵢ ℝ ℂ (hs2.toLp s))),
    h_e1_q.ae_eq_comp (Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ (by positivity)
      (Lp.fourierTransformₗᵢ ℝ ℂ (hs2.toLp s))),
    h_e1_q.ae_eq_comp (hq_dil.ae_eq_comp (hs1.coeFn_fourier_toLp hs2))] with ξ hL hR1 hR2 hR3
  dsimp only [Function.comp_apply, smul_eq_mul] at hR2 hR3 ⊢
  have he1s : e1MeasEquiv.symm ξ = ξ 0 := rfl
  rw [he1s] at hR2 hR3
  have hR3' : (Lp.fourierTransformₗᵢ ℝ ℂ (hs2.toLp (s : ℝ → ℂ))) ((2 * Real.pi)⁻¹ * ξ 0) =
      𝓕 (s : ℝ → ℂ) ((2 * Real.pi)⁻¹ * ξ 0) := hR3
  rw [hL, hR1, hR2, hR3', bochnerFourier_eq_smul_fourier, Real.fourier_eq', Real.fourier_eq']
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, Module.finrank_self, abs_of_pos
    (inv_pos.mpr hpi), Complex.real_smul, smul_eq_mul]
  rw [Real.inv_rpow hpi.le, ← Real.rpow_neg hpi.le, ← neg_div]
  congr 1
  rw [← measurePreserving_e1.integral_comp e1MeasEquiv.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have he1 : (e1MeasEquiv t) 0 = t := rfl
  have hin : ⟪e1MeasEquiv t, (2 * Real.pi)⁻¹ • ξ⟫_ℝ = t * ((2 * Real.pi)⁻¹ * ξ 0) := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [he1, mul_comm]
  dsimp only [u]
  rw [he1, hin, RCLike.inner_apply, conj_trivial, mul_comm t]

private theorem dilateLp_translateLp {β : ℝ} (hβ : 0 < β) (g : Lp ℂ 2 (volume : Measure ℝ))
    (k : ℤ) :
    Gabor.dilateLp β hβ (Gabor.translateLp (k : ℝ) (Gabor.dilateLp β⁻¹ (inv_pos.mpr hβ) g)) =
      Gabor.translateLp (β * (k : ℝ)) g := by
  apply Lp.ext_iff.mpr
  have hq1 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hβ.ne')
  have hq2 := (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving
  have h1 := Gabor.coeFn_dilateLp hβ
    (Gabor.translateLp (k : ℝ) (Gabor.dilateLp β⁻¹ (inv_pos.mpr hβ) g))
  have h2 := hq1.ae_eq_comp (Gabor.coeFn_translateLp (k : ℝ)
    (Gabor.dilateLp β⁻¹ (inv_pos.mpr hβ) g))
  have h3 := hq1.ae_eq_comp (hq2.ae_eq_comp (Gabor.coeFn_dilateLp (inv_pos.mpr hβ) g))
  have h4 := Gabor.coeFn_translateLp (β * (k : ℝ)) g
  filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
  simp only [Function.comp_apply, Gabor.dilateFun_apply, Gabor.translateFun_apply,
    smul_eq_mul, inv_mul_eq_div] at ht1 ht2 ht3 ht4 ⊢
  have harg : (t / β - (k : ℝ)) / β⁻¹ = t - β * (k : ℝ) := by
    field_simp [hβ.ne']
  rw [ht1, ht2, ht3, ht4, Real.sqrt_inv, Complex.ofReal_inv, harg, div_div,
    mul_comm ((Real.sqrt β : ℂ)⁻¹),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hβ)), div_one]

private theorem lpRealToEuclidean_symm_integerShiftLp {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume)
    {ψ₁ : EuclideanSpace ℝ (Fin 1) → ℂ} (hψ₁ : MemLp ψ₁ 2 volume)
    (hψeq : hψ₁.toLp ψ₁ = lpRealToEuclidean (hψ.toLp ψ)) (k : ℤ) :
    lpRealToEuclidean.symm (ShiftInvariant.integerShiftLp hψ₁ (fun _ ↦ k)) =
      Gabor.translateLp (k : ℝ) (hψ.toLp ψ) := by
  apply Lp.ext_iff.mpr
  have hq1 : QuasiMeasurePreserving e1MeasEquiv volume volume :=
    measurePreserving_e1.quasiMeasurePreserving
  have hq2 := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin 1)))
    (DiscreteConvolution.intVec (fun _ : Fin 1 ↦ k))).quasiMeasurePreserving
  have h1 := coeFn_lpRealToEuclidean_symm (ShiftInvariant.integerShiftLp hψ₁ (fun _ ↦ k))
  have h2 := hq1.ae_eq_comp (ShiftInvariant.coeFn_integerShiftLp hψ₁ (fun _ ↦ k))
  have h3 := Gabor.coeFn_translateLp (k : ℝ) (hψ.toLp ψ)
  have h4 := hq1.ae_eq_comp (hq2.ae_eq_comp (coeFn_lpRealToEuclidean (hψ.toLp ψ)))
  have h5 := hq1.ae_eq_comp (hq2.ae_eq_comp (hψeq ▸ hψ₁.coeFn_toLp))
  have hae_diff : ∀ᵐ t ∂(volume : Measure ℝ),
      ψ₁ (e1MeasEquiv t - DiscreteConvolution.intVec (fun _ : Fin 1 ↦ k)) =
        (hψ.toLp ψ) (t - (k : ℝ)) := by
    filter_upwards [h4, h5] with t ht4 ht5
    simp only [Function.comp_apply] at ht4 ht5
    have hcoord : (e1MeasEquiv t - DiscreteConvolution.intVec (fun _ : Fin 1 ↦ k)) 0 =
        t - (k : ℝ) := by
      simp only [PiLp.sub_apply, DiscreteConvolution.intVec_apply]
      rfl
    rw [← ht5, ht4, hcoord]
  filter_upwards [h1, h2, h3, hae_diff] with t ht1 ht2 ht3 ht4
  simp only [Function.comp_apply] at ht2
  rw [ht1, ht2, ht3, Gabor.translateFun_apply]
  exact ht4

private theorem hasShiftRieszBounds_rescaled {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    (hbound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      β * A ≤ phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) t ∧
      phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) t ≤ β * B) :
    let ψ := Gabor.dilateFun β⁻¹ φ
    ShiftInvariant.HasShiftRieszBounds (fun x : EuclideanSpace ℝ (Fin 1) ↦ ψ (x 0)) A B := by
  intro ψ
  have hψ : MemLp ψ 2 volume :=
    (Lp.memLp (Gabor.dilateLp β⁻¹ (inv_pos.mpr hβ) (hφ.toLp φ))).ae_eq
      (Gabor.coeFn_dilateLp_toLp (inv_pos.mpr hβ) hφ)
  let φhat := Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)
  let ψ₁ : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ ψ (x 0)
  have hψ₁ : MemLp ψ₁ 2 volume := hψ.comp_measurePreserving measurePreserving_e1_symm
  have hψ_eq : hψ.toLp ψ = Gabor.dilateLp β⁻¹ (inv_pos.mpr hβ) (hφ.toLp φ) :=
    Lp.ext_iff.mpr (hψ.coeFn_toLp.trans (Gabor.coeFn_dilateLp_toLp (inv_pos.mpr hβ) hφ).symm)
  have hψ₁_eq : hψ₁.toLp ψ₁ = lpRealToEuclidean (hψ.toLp ψ) := Lp.ext_iff.mpr <| by
    have hq := measurePreserving_e1_symm.quasiMeasurePreserving
    filter_upwards [hψ₁.coeFn_toLp, coeFn_lpRealToEuclidean (hψ.toLp ψ),
      hq.ae_eq_comp hψ.coeFn_toLp] with x h1 h2 h3
    exact h1.trans (h3.symm.trans h2.symm)
  have hft : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (hψ₁.toLp ψ₁) =
      lpRealToEuclidean (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ (by positivity)
        (Gabor.dilateLp β hβ φhat)) := by
    rw [hψ₁_eq, bochnerPlancherelEquiv_lpRealToEuclidean, hψ_eq,
      Gabor.fourierTransform_dilateLp (inv_pos.mpr hβ)]
    simp only [inv_inv]
    rfl
  have hae_ft : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      ∀ j : Fin 1 → ℤ,
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (hψ₁.toLp ψ₁))
          (ξ + (2 * Real.pi) • DiscreteConvolution.intVec j) =
        (((Real.sqrt (2 * Real.pi * β))⁻¹ : ℝ) : ℂ) *
          φhat (((ξ 0 / (2 * Real.pi)) + (j 0 : ℝ)) / β) := by
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hae0 : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (hψ₁.toLp ψ₁)) ξ =
          (((Real.sqrt (2 * Real.pi * β))⁻¹ : ℝ) : ℂ) *
            φhat ((ξ 0 / (2 * Real.pi)) / β) := by
      have hq1 := measurePreserving_e1_symm.quasiMeasurePreserving
      have hq2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hpi.ne')
      rw [hft]
      filter_upwards [coeFn_lpRealToEuclidean _,
        hq1.ae_eq_comp (Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ (by positivity)
          (Gabor.dilateLp β hβ φhat)),
        hq1.ae_eq_comp (hq2.ae_eq_comp (Gabor.coeFn_dilateLp hβ φhat))] with ξ h1 h2 h3
      simp only [Function.comp_apply, smul_eq_mul, Gabor.dilateFun_apply] at h2 h3
      have he1s : e1MeasEquiv.symm ξ = ξ 0 := rfl
      rw [he1s] at h2 h3
      rw [h1, h2, h3, Complex.real_smul, Module.finrank_self, Nat.cast_one,
        abs_of_pos (inv_pos.mpr hpi), ← Real.sqrt_eq_rpow, Real.sqrt_inv, Complex.ofReal_inv,
        Complex.ofReal_inv, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
        ← Real.sqrt_mul hpi.le, inv_mul_eq_div (2 * Real.pi) (ξ 0)]
    refine ae_all_iff.2 fun j ↦ ?_
    have hqm := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      ((2 * Real.pi) • DiscreteConvolution.intVec j)).quasiMeasurePreserving
    filter_upwards [hqm.ae_eq_comp hae0] with ξ hξ
    simp only [Function.comp_apply] at hξ
    rw [hξ]
    congr 2
    have h0 : (ξ + (2 * Real.pi) • DiscreteConvolution.intVec j) 0 =
        ξ 0 + 2 * Real.pi * (j 0 : ℝ) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, DiscreteConvolution.intVec_apply]
    rw [h0, add_div, mul_div_cancel_left₀ _ (by positivity)]
  have h1per : ∀ᵐ t ∂(volume : Measure ℝ),
      β * A ≤ phiPeriodizationLp β φhat t ∧ phiPeriodizationLp β φhat t ≤ β * B := by
    have hIoc1 : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 1))),
        β * A ≤ phiPeriodizationLp β φhat t ∧ phiPeriodizationLp β φhat t ≤ β * B := by
      rw [div_one]
      exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hbound
    exact ae_of_shiftPeriodic_Ioc one_pos
      (fun k t ↦ by simp [phiPeriodizationLp_periodic β φhat t k]) hIoc1
  have hqmp_freq : QuasiMeasurePreserving
      (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ξ 0 / (2 * Real.pi)) volume volume := by
    have h1 : (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ξ 0 / (2 * Real.pi)) =
        (fun u : ℝ ↦ (2 * Real.pi)⁻¹ • u) ∘ e1MeasEquiv.symm := by
      ext ξ
      simp [div_eq_inv_mul, e1MeasEquiv]
    rw [h1]
    exact (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (by positivity)).comp measurePreserving_e1_symm.quasiMeasurePreserving
  rw [ShiftInvariant.hasShiftRieszBounds_iff]
  refine ⟨hA, hAB, hψ₁, ?_⟩
  filter_upwards [hae_ft, hqmp_freq.ae h1per] with ξ hftξ hperξ
  have heq_tsum : (fun j : Fin 1 → ℤ ↦
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (hψ₁.toLp ψ₁))
          (ξ + (2 * Real.pi) • DiscreteConvolution.intVec j)‖ ^ 2) =
      fun j : Fin 1 → ℤ ↦
        (2 * Real.pi * β)⁻¹ * ‖φhat (((ξ 0 / (2 * Real.pi)) + (j 0 : ℝ)) / β)‖ ^ 2 := by
    ext j
    rw [hftξ j, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by positivity)]
  let equiv1 : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have htsum_eq : (2 * Real.pi) ^ 1 * (∑' j : Fin 1 → ℤ,
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (hψ₁.toLp ψ₁))
          (ξ + (2 * Real.pi) • DiscreteConvolution.intVec j)‖ ^ 2) =
      β⁻¹ * phiPeriodizationLp β φhat (ξ 0 / (2 * Real.pi)) := by
    rw [heq_tsum, tsum_mul_left, ← equiv1.tsum_eq, pow_one, phiPeriodizationLp_def]
    have hsimp : (fun n : ℤ ↦ ‖φhat (((ξ 0 / (2 * Real.pi)) + ((equiv1 n) 0 : ℝ)) / β)‖ ^ 2) =
        fun n : ℤ ↦ ‖φhat (((ξ 0 / (2 * Real.pi)) + (n : ℝ)) / β)‖ ^ 2 := by
      ext n; rfl
    rw [hsimp]
    field_simp [hβ.ne']
  have hpos_sum : Summable (fun j : Fin 1 → ℤ ↦
      ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (hψ₁.toLp ψ₁))
        (ξ + (2 * Real.pi) • DiscreteConvolution.intVec j)‖ ^ 2) := by
    by_contra hns
    have hzero : (2 * Real.pi) ^ 1 * (∑' j : Fin 1 → ℤ,
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (hψ₁.toLp ψ₁))
          (ξ + (2 * Real.pi) • DiscreteConvolution.intVec j)‖ ^ 2) = 0 := by
      rw [tsum_eq_zero_of_not_summable hns, mul_zero]
    rw [hzero] at htsum_eq
    have hlt : 0 < β⁻¹ * phiPeriodizationLp β φhat (ξ 0 / (2 * Real.pi)) := by
      have h1 : 0 < β * A := mul_pos hβ hA
      have h2 : 0 < phiPeriodizationLp β φhat (ξ 0 / (2 * Real.pi)) := h1.trans_le hperξ.1
      exact mul_pos (inv_pos.mpr hβ) h2
    linarith
  have hlow : A ≤ β⁻¹ * phiPeriodizationLp β φhat (ξ 0 / (2 * Real.pi)) := by
    rw [inv_mul_eq_div, le_div_iff₀' hβ]; exact hperξ.1
  have hup : β⁻¹ * phiPeriodizationLp β φhat (ξ 0 / (2 * Real.pi)) ≤ B := by
    rw [inv_mul_eq_div, div_le_iff₀' hβ]; exact hperξ.2
  rw [← htsum_eq] at hlow hup
  exact ⟨hpos_sum, hlow, hup⟩

/-- If $\phi \in L^2(\mathbb{R})$, $\beta > 0$, and $\beta A \le \Phi_\beta(t) \le \beta B$ a.e.
on $[0, 1]$ with $0 < A \le B$, then $(T_{\beta n}\phi)_{n \in \mathbb{Z}}$ is an $(A, B)$-Riesz
sequence in $L^2(\mathbb{R})$. -/
theorem isRieszSequence_translateLp_of_phiPeriodizationLp {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A)
    (hAB : A ≤ B) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    (hbound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      β * A ≤ phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) t ∧
      phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) t ≤ β * B) :
    IsRieszSequence ℂ (fun n : ℤ ↦ Gabor.translateLp (β * n) (hφ.toLp φ)) A B := by
  let ψ := Gabor.dilateFun β⁻¹ φ
  have hψ : MemLp ψ 2 volume :=
    (Lp.memLp (Gabor.dilateLp β⁻¹ (inv_pos.mpr hβ) (hφ.toLp φ))).ae_eq
      (Gabor.coeFn_dilateLp_toLp (inv_pos.mpr hβ) hφ)
  let ψ₁ : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ ψ (x 0)
  have hR := hasShiftRieszBounds_rescaled hβ hA hAB hφ hbound
  have hseq := ShiftInvariant.isRieszSequence_integerShiftLp hR
  let equiv1 : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have hseq_int : IsRieszSequence ℂ
      (fun n : ℤ ↦ ShiftInvariant.integerShiftLp hR.memLp_two (equiv1 n)) A B :=
    (isRieszSequence_comp_equiv_iff equiv1).2 hseq
  let U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure ℝ) :=
    lpRealToEuclidean.symm.trans (Gabor.dilateLp β hβ)
  have hmap := (isRieszSequence_map_linearIsometryEquiv_iff U).2 hseq_int
  have hψ_eq : hψ.toLp ψ = Gabor.dilateLp β⁻¹ (inv_pos.mpr hβ) (hφ.toLp φ) :=
    Lp.ext_iff.mpr (hψ.coeFn_toLp.trans (Gabor.coeFn_dilateLp_toLp (inv_pos.mpr hβ) hφ).symm)
  have hψ₁_eq : hR.memLp_two.toLp ψ₁ = lpRealToEuclidean (hψ.toLp ψ) := Lp.ext_iff.mpr <| by
    have hq := measurePreserving_e1_symm.quasiMeasurePreserving
    filter_upwards [hR.memLp_two.coeFn_toLp, coeFn_lpRealToEuclidean (hψ.toLp ψ),
      hq.ae_eq_comp hψ.coeFn_toLp] with x h1 h2 h3
    exact h1.trans (h3.symm.trans h2.symm)
  have heq : (fun n : ℤ ↦ U (ShiftInvariant.integerShiftLp hR.memLp_two (equiv1 n))) =
      fun n : ℤ ↦ Gabor.translateLp (β * n) (hφ.toLp φ) := by
    ext1 n
    dsimp only [U, LinearIsometryEquiv.trans_apply]
    rw [show equiv1 n = (fun _ : Fin 1 ↦ n) from funext fun _ ↦ rfl]
    rw [lpRealToEuclidean_symm_integerShiftLp hψ hR.memLp_two hψ₁_eq n, hψ_eq,
      dilateLp_translateLp hβ]
  rwa [heq] at hmap

/-- If $\phi \in L^2(\mathbb{R})$, $\beta > 0$, and $\beta A \le \Phi_\beta(t) \le \beta B$ a.e.
on $[0, 1]$ with $0 < A \le B$, then $(T_{\beta n}\phi)_{n \in \mathbb{Z}}$ is an $(A, B)$-Riesz
basis for the closed subspace $V_\beta^2(\phi) \subseteq L^2(\mathbb{R})$. -/
theorem thm_riesz_basis_characterization {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    (hbound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      β * A ≤ phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) t ∧
      phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) t ≤ β * B) :
    IsRieszBasis ℂ (shiftBasisLp β hφ) A B := by
  have hseq := isRieszSequence_translateLp_of_phiPeriodizationLp hβ hA hAB hφ hbound
  refine isRieszBasis_iff.2 ⟨isRieszSequence_iff_finset.2 ⟨hA, hAB, fun s c ↦ ?_⟩, ?_⟩
  · have hval : ((∑ k ∈ s, c k • shiftBasisLp β hφ k : shiftInvariantSubspaceLp β hφ) :
        Lp ℂ 2 (volume : Measure ℝ)) =
        ∑ k ∈ s, c k • Gabor.translateLp (β * k) (hφ.toLp φ) := by
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rfl
    have h := (isRieszSequence_iff_finset.1 hseq).2.2 s c
    rw [← hval] at h
    exact h
  · rw [Metric.dense_iff]
    intro f ε hε
    have hf : (f : Lp ℂ 2 (volume : Measure ℝ)) ∈ closure (Submodule.span ℂ
        (Set.range fun n : ℤ ↦ Gabor.translateLp (β * n) (hφ.toLp φ)) :
        Set (Lp ℂ 2 (volume : Measure ℝ))) := by
      have hmem : (f : Lp ℂ 2 (volume : Measure ℝ)) ∈
          ((Submodule.span ℂ
            (Set.range fun n : ℤ ↦ Gabor.translateLp (β * n) (hφ.toLp φ))).topologicalClosure :
            Set (Lp ℂ 2 (volume : Measure ℝ))) := f.2
      rwa [Submodule.topologicalClosure_coe] at hmem
    obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.1 hf ε hε
    have hgV : g ∈ shiftInvariantSubspaceLp β hφ := Submodule.le_topologicalClosure _ hg
    refine ⟨⟨g, hgV⟩, by rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]; exact hdist, ?_⟩
    have hmap : Submodule.map (shiftInvariantSubspaceLp β hφ).subtype
        (Submodule.span ℂ (Set.range (shiftBasisLp β hφ))) =
        Submodule.span ℂ (Set.range fun n : ℤ ↦ Gabor.translateLp (β * n) (hφ.toLp φ)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    obtain ⟨g', hg', hval⟩ := Submodule.mem_map.1 (hmap ▸ SetLike.mem_coe.1 hg)
    exact (show (⟨g, hgV⟩ : shiftInvariantSubspaceLp β hφ) = g' from Subtype.ext hval.symm) ▸ hg'

/-- Closedness of $V_\beta^2(\phi)$ in $L^2(\mathbb{R})$. -/
theorem isClosed_shiftInvariantSubspaceLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) :
    IsClosed (shiftInvariantSubspaceLp β hφ : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  Submodule.isClosed_topologicalClosure _

/-- Exact $\ell^2(\mathbb{Z})$ expansion characterization of $V_\beta^2(\phi)$ whenever
$(T_{\beta n} \phi)_n$ is a Riesz basis. -/
theorem mem_shiftInvariantSubspaceLp_iff_hasSum {β A B : ℝ} {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ shiftInvariantSubspaceLp β hφ ↔
      ∃! c : lp (fun _ : ℤ ↦ ℂ) 2,
        HasSum (fun n : ℤ ↦ c n • Gabor.translateLp (β * n) (hφ.toLp φ)) f := by
  constructor
  · intro hf
    let fV : shiftInvariantSubspaceLp β hφ := ⟨f, hf⟩
    let hframe := hBasis.isHilbertFrame
    let c : lp (fun _ : ℤ ↦ ℂ) 2 := hframe.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM fV
    refine ⟨c, ?_, ?_⟩
    · have hsum : HasSum (fun n : ℤ ↦ c n • shiftBasisLp β hφ n) fV := by
        simpa only [IsBesselFamily.analysisCLM_apply, c] using hframe.hasSum_dualFamily_inner fV
      exact (hsum.mapL (shiftInvariantSubspaceLp β hφ).subtypeL).congr_fun fun n ↦ rfl
    · intro d hd
      ext n
      have hinner := (innerSL ℂ
        ((hframe.dualFamily n : shiftInvariantSubspaceLp β hφ) :
          Lp ℂ 2 (volume : Measure ℝ))).hasSum hd
      dsimp only [innerSL_apply_apply] at hinner
      have hterm : (fun k : ℤ ↦
          ⟪((hframe.dualFamily n : shiftInvariantSubspaceLp β hφ) :
              Lp ℂ 2 (volume : Measure ℝ)),
            d k • Gabor.translateLp (β * k) (hφ.toLp φ)⟫_ℂ) =
          fun k : ℤ ↦ if k = n then d n else 0 := by
        ext k
        have hsub : ⟪((hframe.dualFamily n : shiftInvariantSubspaceLp β hφ) :
              Lp ℂ 2 (volume : Measure ℝ)),
            d k • Gabor.translateLp (β * k) (hφ.toLp φ)⟫_ℂ =
            ⟪hframe.dualFamily n, (d k : ℂ) • shiftBasisLp β hφ k⟫_ℂ := rfl
        rw [hsub, inner_smul_right, hBasis.dualFamily_inner_eq_ite n k]
        by_cases hkn : k = n
        · subst hkn; simp
        · have hnk : n ≠ k := Ne.symm hkn
          simp [hkn, hnk]
      rw [hterm] at hinner
      have hd_eq : d n = ⟪hframe.dualFamily n, fV⟫_ℂ := (hasSum_ite_eq n (d n)).unique hinner
      simpa only [IsBesselFamily.analysisCLM_apply, c] using hd_eq
  · rintro ⟨c, hc, -⟩
    exact (isClosed_shiftInvariantSubspaceLp β hφ).mem_of_tendsto hc
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦
        Submodule.smul_mem _ _
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)))

/-- For $\phi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, $\beta > 0$, and $0 < A \le B$, if
$\beta A \le \Phi_\beta(t) \le \beta B$ for almost every $t \in [0, 1]$, then
$(T_{\beta n}\phi)_{n \in \mathbb{Z}}$ is an $(A, B)$-Riesz basis for $V_\beta^2(\phi)$. -/
theorem thm_riesz_basis_characterization_of_integrable {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A)
    (hAB : A ≤ B) {φ : ℝ → ℂ} (hφ₁ : Integrable φ volume) (hφ₂ : MemLp φ 2 volume)
    (hbound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      β * A ≤ phiPeriodization β φ t ∧ phiPeriodization β φ t ≤ β * B) :
    IsRieszBasis ℂ (shiftBasisLp β hφ₂) A B := by
  refine thm_riesz_basis_characterization hβ hA hAB hφ₂ ?_
  have hae : (fun t ↦ phiPeriodization β φ t) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ₂.toLp φ)) :=
    ae_restrict_of_ae (phiPeriodization_ae_eq_phiPeriodizationLp hβ hφ₁ hφ₂)
  filter_upwards [hbound, hae] with t ht heq
  rwa [← heq]

/-- Periodization folding identity for integrable functions on $\mathbb{R}$:
$\int_0^{1/\beta} \sum_{n \in \mathbb{Z}} F(\omega + n/\beta) \, d\omega = \int_{\mathbb{R}} F$. -/
theorem integral_tsum_shift_Ioc_eq {β : ℝ} (hβ : 0 < β) {F : ℝ → ℂ}
    (hF : Integrable F volume) :
    (∀ᵐ ω ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / β))),
      Summable (fun n : ℤ ↦ F (ω + (n : ℝ) / β))) ∧
    (∫ ω in Set.Ioc (0 : ℝ) (1 / β), ∑' n : ℤ, F (ω + (n : ℝ) / β)) = ∫ ξ : ℝ, F ξ :=
  ⟨(integral_tsum_shift_Ioc hβ hF).2.1, (integral_tsum_shift_Ioc hβ hF).2.2⟩

/-- Almost-everywhere validity of a $(1/\beta)$-periodic predicate from validity on $(0, 1/\beta]$.
-/
theorem ae_of_shiftPeriodic_Ioc_mem {β : ℝ} (hβ : 0 < β) {P : ℝ → Prop}
    (hper : ∀ (k : ℤ) (ω : ℝ), P (ω + (k : ℝ) / β) ↔ P ω)
    (hIoc : ∀ᵐ ω ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / β))), P ω) :
    ∀ᵐ ω ∂(volume : Measure ℝ), P ω :=
  ae_of_shiftPeriodic_Ioc hβ hper hIoc

end Papers.arxiv_2109_02494
