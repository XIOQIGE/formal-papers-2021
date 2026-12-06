module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Younus Bhat, "Characterization of
   Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields
   of Prime Characteristics", arXiv:2110.11243, https://arxiv.org/abs/2110.11243. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11243.SobolevBiframeCharacterization

/-!
# Wavelet Frame Energy and Bi-frame Correlation Identities in Sobolev Spaces

This module formalizes the coarse- and fine-scale Parseval correlation identities and the
canonical Riesz multiplier used to prove Lemma 3.1 (`l 3.1`, eq. `3.1`) and Lemma 3.2
(`l 3.2`, eq. `3.5`) from Section 3 of M. Y. Bhat, *Characterization of Nonhomogeneous Wavelet
Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields of Prime Characteristics*
(`arXiv:2110.11243`).

## Main declarations

* `Papers.«arxiv-2110.11243».coarseScale_pairing_hasSum`,
  `Papers.«arxiv-2110.11243».fineScale_pairing_hasSum`: coarse- and fine-scale correlation
  summation identities under the expansive frequency-domain dilation $\mathfrak{p}^j \omega$,
  with exact finite scale cap $j \le \kappa(r)$ for $r \ge 1$.
* `Papers.«arxiv-2110.11243».coarseScale_energy_hasSum`,
  `Papers.«arxiv-2110.11243».fineScale_energy_hasSum`: coarse- and fine-scale $(H^{-s}, H^s)$
  duality energy summation identities for Lemma 3.1 (`l 3.1`, eq. `3.1`).
* `Papers.arxiv_2110_11243.sobolevWeightDual`: canonical isometric isomorphism
  $H^s(K) \simeqₗᵢ[\mathbb{C}] H^{-s}(K)$ given by $\widehat{g}(\omega) \mapsto
  (1 + |\omega|^2)^s \widehat{g}(\omega)$.
* `Papers.arxiv_2110_11243.OffResidueCrossTermsVanish`,
  `Papers.arxiv_2110_11243.offResidueCrossTermsVanish_of_subset_integer`: vanishing criterion
  and $\mathcal{O}_K$-support sufficient condition for the off-residue cross-terms
  $k = q^j r + s$ ($1 \le s < q^j$) arising under the literal contractive frequency dilation
  $\mathfrak{p}^{-j}\omega$ written in `main.tex`.

## Source correspondence

* `main.tex` (Section 3, lines 215–350):
  - Lemma 3.1 (`l 3.1`, eq. `3.1`, lines 215–291): scalewise components via
    `coarseScale_energy_hasSum` and `fineScale_energy_hasSum` (assembled into the full
    interchanged identity `nonhomogWavelet_frame_energy_identity` in `SobolevBiframeKernel`).
  - Lemma 3.2 (`l 3.2`, eq. `3.5`, lines 292–349): scalewise components via
    `coarseScale_pairing_hasSum` and `fineScale_pairing_hasSum` (assembled into the full
    interchanged identities `nonhomogWavelet_biframe_pairing_identity_ae` and
    `nonhomogWavelet_biframe_pairing_identity` in `SobolevBiframeKernel`).

## Formalization notes

* Equations `(3.1)` and `(3.5)` of `main.tex` write $\mathfrak{p}^{-j}\omega$ instead of the
  expansive frequency-domain dilation $\mathfrak{p}^j \omega$ (with
  $\widehat{\psi_{\ell,j,k}^s}(\omega) = q^{-j(1/2 + s)}\widehat{\psi_\ell}(\mathfrak{p}^j\omega)
  \overline{\chi_{u(k)}(\mathfrak{p}^j\omega)}$); with $\mathfrak{p}^j \omega$,
  $\mathfrak{p}^{-j} u(k) = u(q^j k) \in \mathcal{Z}$ holds for all $j, k \in \mathbb{N}_0$,
  yielding the exact finite upper limit $\kappa(r)$ for $r \ge 1$. Under the literal contractive
  dilation $\mathfrak{p}^{-j}\omega$, Euclidean division $k = q^j r + s$ ($1 \le s < q^j$)
  produces off-residue cross-terms captured by `OffResidueCrossTermsVanish` (which vanish when
  generators are supported in $\mathcal{O}_K$ by `offResidueCrossTermsVanish_of_subset_integer`).
-/

public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section WaveletIdentities

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- Vanishing of the off-residue dilation cross-terms $k = q^j r + s$ ($1 \le s < q^j$, $j \ge 1$)
arising under the literal contractive frequency dilation $\mathfrak{p}^{-j}\omega$ written in
`main.tex` eqs. `(3.1)`, `(3.5)`, and `(3.12)`. (Under the expansive dilation $\mathfrak{p}^j\omega$
used in `nonhomogFineAtomFreq`, these off-residue cross-terms do not arise.) -/
@[expose] def OffResidueCrossTermsVanish {hc : 0 < c} {ζ : Fin c → K}
    (_hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π)
    {L : ℕ} (Ψ : Fin L → K → ℂ) (Ψtilde : Fin L → K → ℂ) : Prop :=
  ∀ (l : Fin L) (j : ℕ), 1 ≤ j → ∀ (r s : ℕ), 1 ≤ s → s < (p ^ c) ^ j →
    ∀ᵐ ω ∂(localAddHaar K),
      Ψ l (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        star (Ψtilde l (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r) +
          cosetRep p c ζ π s)) = 0

/-- Whenever $\widehat{\psi_\ell}$ and $\widehat{\tilde{\psi}_\ell}$ are supported in
$\mathcal{O}_K$ a.e., all off-residue cross-terms $1 \le s < q^j$ under the literal contractive
frequency dilation $\mathfrak{p}^{-j}\omega$ vanish identically. -/
theorem offResidueCrossTermsVanish_of_subset_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {L : ℕ} {s : ℝ} (Ψ : Fin L → SobolevFreqSpace K s)
    (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (hΨ : ∀ l : Fin L, ∀ᵐ ω ∂(localAddHaar K), ω ∉ (𝒪[K] : Set K) → (Ψ l : K → ℂ) ω = 0)
    (hΨtilde : ∀ l : Fin L, ∀ᵐ ω ∂(localAddHaar K),
      ω ∉ (𝒪[K] : Set K) → (Ψtilde l : K → ℂ) ω = 0) :
    OffResidueCrossTermsVanish hζ hπ (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)) := by
  intro l j _ r s hs1 hs2
  let u_neg : Kˣ := π ^ (-(j : ℤ))
  have hae1 : ∀ᵐ ω ∂(localAddHaar K),
      (u_neg : K) * ω ∉ (𝒪[K] : Set K) → (Ψ l : K → ℂ) ((u_neg : K) * ω) = 0 := by
    have hemb : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_neg : K) (Units.ne_zero u_neg)).measurableEmbedding
    have hac : Measure.map (fun ω : K ↦ (u_neg : K) * ω) (localAddHaar K) ≪ localAddHaar K := by
      rw [map_mulLeft_units_zpow_haar hζ hπ j]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact (hemb.ae_map_iff (p := fun y ↦ y ∉ (𝒪[K] : Set K) → (Ψ l : K → ℂ) y = 0)).mp
      (hac (hΨ l))
  have hae2 : ∀ᵐ ω ∂(localAddHaar K),
      (u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s ∉ (𝒪[K] : Set K) →
        (Ψtilde l : K → ℂ) ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s) = 0 := by
    let φ : K → K := fun ω ↦ (u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s
    have hφ_eq : φ = (fun y ↦ y + ((u_neg : K) * cosetRep p c ζ π r + cosetRep p c ζ π s)) ∘
        (fun ω ↦ (u_neg : K) * ω) := by
      ext ω; simp [φ, mul_add, add_assoc]
    have hemb1 : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_neg : K) (Units.ne_zero u_neg)).measurableEmbedding
    have hemb2 : MeasurableEmbedding
        (fun y : K ↦ y + ((u_neg : K) * cosetRep p c ζ π r + cosetRep p c ζ π s)) :=
      (Homeomorph.addRight _).measurableEmbedding
    have hemb : MeasurableEmbedding φ := hφ_eq ▸ hemb2.comp hemb1
    have hac : Measure.map φ (localAddHaar K) ≪ localAddHaar K := by
      have hmap_eq : Measure.map φ (localAddHaar K) =
          ((((p ^ c : ℝ≥0)⁻¹) ^ j : ℝ≥0) : ℝ≥0∞) • localAddHaar K := by
        calc Measure.map φ (localAddHaar K)
          _ = Measure.map (fun y ↦ y + ((u_neg : K) * cosetRep p c ζ π r + cosetRep p c ζ π s))
                (Measure.map (fun ω : K ↦ (u_neg : K) * ω) (localAddHaar K)) := by
              rw [hφ_eq, Measure.map_map hemb2.measurable hemb1.measurable]
          _ = Measure.map (fun y ↦ y + ((u_neg : K) * cosetRep p c ζ π r + cosetRep p c ζ π s))
                (((((p ^ c : ℝ≥0)⁻¹) ^ j : ℝ≥0) : ℝ≥0∞) • localAddHaar K) := by
              rw [map_mulLeft_units_zpow_haar hζ hπ j]
          _ = ((((p ^ c : ℝ≥0)⁻¹) ^ j : ℝ≥0) : ℝ≥0∞) • localAddHaar K := by
              rw [Measure.map_smul, localAddHaar_def,
                (MeasureTheory.measurePreserving_add_right _ _).map_eq, ← localAddHaar_def]
              exact hemb2.measurable.aemeasurable
      rw [hmap_eq]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact (hemb.ae_map_iff
      (p := fun y ↦ y ∉ (𝒪[K] : Set K) → (Ψtilde l : K → ℂ) y = 0)).mp
      (hac (hΨtilde l))
  filter_upwards [hae1, hae2] with ω h1 h2
  by_cases hmem1 : (u_neg : K) * ω ∈ (𝒪[K] : Set K)
  · have hnot2 : (u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s ∉ (𝒪[K] : Set K) := by
      intro hmem2
      have hdiff : ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s) -
          ((u_neg : K) * ω) ∈ (𝒪[K] : Set K) := sub_mem hmem2 hmem1
      have heq : ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s) -
          ((u_neg : K) * ω) = cosetRep p c ζ π ((p ^ c) ^ j * r + s) := by
        rw [mul_comm ((p ^ c) ^ j) r, cosetRep_mul_pow_add p c hc ζ π r j s hs2]
        dsimp [u_neg]; ring
      rw [heq] at hdiff
      have hzero := (cosetRep_mem_integer_iff hζ hπ ((p ^ c) ^ j * r + s)).mp hdiff
      omega
    rw [h2 hnot2, star_zero, mul_zero]
  · rw [h1 hmem1, zero_mul]

omit [CharP K p] in
/-- Every Sobolev function $\psi \in H^s(K)$ has $L^2(\mathcal{O}_K)$-integrable coset
translates $\eta \mapsto \widehat{\psi}(\eta + u(m))$. -/
lemma memLp_translate_integer_of_sobolev {hc : 0 < c} {ζ : Fin c → K}
    (_hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π)
    {s : ℝ} (ψ : SobolevFreqSpace K s) (m : ℕ) :
    MemLp (fun η : K ↦ (ψ : K → ℂ) (η + cosetRep p c ζ π m)) 2 (integerAddHaar K) := by
  have hO_meas : MeasurableSet (𝒪[K] : Set K) := Valuation.isOpen_integer.measurableSet
  have hO_comp : IsCompact (𝒪[K] : Set K) := by
    have hrange : (𝒪[K] : Set K) = Set.range ((↑) : 𝒪[K] → K) := by ext x; simp
    rw [hrange]
    exact isCompact_range continuous_subtype_val
  have hcomp : IsCompact (cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)) := hO_comp.vadd _
  have habs_cont : Continuous (fun ω : K ↦ (normalizedAbsoluteValue K ω : ℝ)) := by
    have hcont_norm : @Continuous K ℝ (normalizedNormedFieldTopology K) _
        (fun ω : K ↦ (normalizedAbsoluteValue K ω : ℝ)) := by
      let _ : NormedField K := normalizedNormedField K
      have hnorm : (fun ω : K ↦ (normalizedAbsoluteValue K ω : ℝ)) = fun ω : K ↦ ‖ω‖ := by
        ext ω; exact (normalizedNormedField_norm_def ω).symm
      rw [hnorm]; exact continuous_norm
    convert hcont_norm using 1
    exact (normalizedNormedField_topology_eq (K := K)).symm
  have hbdd : ∃ B : ℝ, ∀ ω ∈ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K),
      (normalizedAbsoluteValue K ω : ℝ) ≤ B := by
    by_cases hne : (cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)).Nonempty
    · obtain ⟨x₀, _, hmax⟩ := hcomp.exists_isMaxOn hne habs_cont.continuousOn
      exact ⟨(normalizedAbsoluteValue K x₀ : ℝ), fun ω hω ↦ hmax hω⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun ω hω ↦ by simp [hne] at hω⟩
  rcases hbdd with ⟨B, hB⟩
  let B₀ : ℝ := max 0 B
  let c₀ : ℝ := min 1 ((1 + B₀ ^ 2) ^ s)
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) s)
  have hw_lower : ∀ ω ∈ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K), c₀ ≤ sobolevWeight K s ω := by
    intro ω hω
    have h1 : 1 ≤ 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (normalizedAbsoluteValue K ω : ℝ)]
    have h2 : 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 ≤ 1 + B₀ ^ 2 := by
      have habs_le : (normalizedAbsoluteValue K ω : ℝ) ≤ B₀ :=
        (hB ω hω).trans (le_max_right 0 B)
      have ha0 : 0 ≤ (normalizedAbsoluteValue K ω : ℝ) := Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)
      have hB0 : 0 ≤ B₀ := le_max_left 0 B
      nlinarith [mul_nonneg (sub_nonneg.mpr habs_le) (add_nonneg hB0 ha0)]
    rw [sobolevWeight_def]
    by_cases hs : 0 ≤ s
    · exact (min_le_left 1 _).trans (Real.one_le_rpow h1 hs)
    · push Not at hs
      exact (min_le_right 1 _).trans
        (Real.rpow_le_rpow_of_nonpos (by positivity) h2 hs.le)
  have hψ_w : Integrable (fun ω ↦ ‖(ψ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω)
      (localAddHaar K) :=
    integrable_sq_mul_sobolevWeight ψ
  have hψ_ae : AEStronglyMeasurable (ψ : K → ℂ) (localAddHaar K) :=
    (Lp.aestronglyMeasurable ψ).mono_ac (haar_absolutelyContinuous_sobolevFreqMeasure s)
  have hemb : MeasurableEmbedding (fun η : K ↦ η + cosetRep p c ζ π m) :=
    (Homeomorph.addRight (cosetRep p c ζ π m)).measurableEmbedding
  have hmap : Measure.map (fun η : K ↦ η + cosetRep p c ζ π m) (localAddHaar K) =
      localAddHaar K := by
    rw [localAddHaar_def]
    exact (MeasureTheory.measurePreserving_add_right _ (cosetRep p c ζ π m)).map_eq
  have haesm_shift : AEStronglyMeasurable
      (fun η : K ↦ (ψ : K → ℂ) (η + cosetRep p c ζ π m)) (integerAddHaar K) := by
    have h1 : AEStronglyMeasurable (ψ : K → ℂ)
        (Measure.map (fun η : K ↦ η + cosetRep p c ζ π m) (localAddHaar K)) := by
      rw [hmap]; exact hψ_ae
    rw [integerAddHaar_def]
    exact (h1.comp_measurable hemb.measurable).mono_ac Measure.restrict_le_self.absolutelyContinuous
  rw [memLp_two_iff_integrable_sq_norm haesm_shift]
  rw [integerAddHaar_def]
  change IntegrableOn (fun x ↦ ‖(ψ : K → ℂ) (x + cosetRep p c ζ π m)‖ ^ 2)
    (𝒪[K] : Set K) (localAddHaar K)
  rw [← integrable_indicator_iff hO_meas]
  have hind_eq (η : K) :
      (𝒪[K] : Set K).indicator (fun x ↦ ‖(ψ : K → ℂ) (x + cosetRep p c ζ π m)‖ ^ 2) η =
      ((cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)).indicator
        (fun ω ↦ ‖(ψ : K → ℂ) ω‖ ^ 2)) (η + cosetRep p c ζ π m) := by
    have hmem_iff : η ∈ (𝒪[K] : Set K) ↔
        η + cosetRep p c ζ π m ∈ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K) := by
      simp only [Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun hη ↦ ⟨η, hη, add_comm _ _⟩,
        fun ⟨y, hy, hy_eq⟩ ↦ by
          have : y = η := add_left_cancel (hy_eq.trans (add_comm _ _))
          rwa [← this]⟩
    by_cases hη : η ∈ (𝒪[K] : Set K) <;> simp [hη, hmem_iff.mp, mt hmem_iff.mpr]
  have hdom : Integrable
      ((cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)).indicator (fun ω ↦ ‖(ψ : K → ℂ) ω‖ ^ 2))
      (localAddHaar K) := by
    refine (hψ_w.div_const c₀).mono'
      (hψ_ae.norm.pow 2 |>.indicator (hO_meas.const_vadd _))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)
    · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ hc₀_pos]
      exact mul_le_mul_of_nonneg_left (hw_lower ω hω) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hω, norm_zero]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sobolevWeight_pos s ω).le) hc₀_pos.le
  have hdom_shift : Integrable
      (((cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)).indicator (fun ω ↦ ‖(ψ : K → ℂ) ω‖ ^ 2)) ∘
        fun η : K ↦ η + cosetRep p c ζ π m) (localAddHaar K) := by
    rw [← hemb.integrable_map_iff, hmap]; exact hdom
  exact hdom_shift.congr (Filter.Eventually.of_forall fun η ↦ (hind_eq η).symm)

omit [CharP K p] in
/-- Product of a Sobolev function $\psi \in H^s(K)$ and a bounded function supported in
$B_K(-R)$ is $L^2(\mathcal{O}_K)$-integrable on every coset translate. -/
lemma memLp_mul_bounded_translate_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ : SobolevFreqSpace K s) {h : K → ℂ} (hh_meas : Measurable h)
    {C : ℝ} (hh_bdd : ∀ ω : K, ‖h ω‖ ≤ C) (m : ℕ) :
    MemLp (fun η : K ↦
      (ψ : K → ℂ) (η + cosetRep p c ζ π m) * star (h (η + cosetRep p c ζ π m)))
      2 (integerAddHaar K) := by
  have hψ := memLp_translate_integer_of_sobolev hζ hπ ψ m
  let C₀ : ℝ := max 0 C
  have hC₀ : ∀ ω : K, ‖h ω‖ ≤ C₀ := fun ω ↦ (hh_bdd ω).trans (le_max_right 0 C)
  have haesm : AEStronglyMeasurable
      (fun η : K ↦ (ψ : K → ℂ) (η + cosetRep p c ζ π m) * star (h (η + cosetRep p c ζ π m)))
      (integerAddHaar K) :=
    hψ.aestronglyMeasurable.mul
      ((continuous_star.measurable.comp hh_meas).comp
        (measurable_id.add measurable_const)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hψ_int := hψ.integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hψ_int
  refine (hψ_int.mul_const (C₀ ^ 2)).mono' (haesm.norm.pow 2)
    (Filter.Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_star, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hC₀ _) 2) (sq_nonneg _)

/-- Coarse-scale correlation sum in Lemma 3.2 (`l 3.2`) for bounded compactly supported a.e.
representatives $f_{\mathrm{fn}}, g_{\mathrm{fn}}$ of $f \in H^s(K)$ and $g \in H^{-s}(K)$. -/
theorem coarseScale_pairing_hasSum_ae {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    (R : ℕ) {f : SobolevFreqSpace K s} {g : SobolevFreqSpace K (-s)}
    {f_fn g_fn : K → ℂ}
    (hf_ae : (f : K → ℂ) =ᵐ[localAddHaar K] f_fn)
    (hg_ae : (g : K → ℂ) =ᵐ[localAddHaar K] g_fn)
    (hf_meas : Measurable f_fn) (hg_meas : Measurable g_fn)
    (hf_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → f_fn ω = 0)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → g_fn ω = 0)
    {Cf Cg : ℝ} (hf_bdd : ∀ ω : K, ‖f_fn ω‖ ≤ Cf)
    (hg_bdd : ∀ ω : K, ‖g_fn ω‖ ≤ Cg) :
    HasSum (fun k : ℕ ↦
        sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
        sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g)
      (∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) := by
  let h₁ : K → ℂ := fun ω ↦ (ψ₀ : K → ℂ) ω * star (g_fn ω)
  let h₂ : K → ℂ := fun ω ↦ (ψtilde₀ : K → ℂ) ω * star (f_fn ω)
  have hh₁_supp : ∀ ω, ω ∉ valuationBall K (-(R : ℤ)) → h₁ ω = 0 := fun ω hω ↦ by
    simp [h₁, hg_supp ω hω]
  have hh₂_supp : ∀ ω, ω ∉ valuationBall K (-(R : ℤ)) → h₂ ω = 0 := fun ω hω ↦ by
    simp [h₂, hf_supp ω hω]
  have hh₁_memLp : ∀ m : ℕ, MemLp (fun ω ↦ h₁ (ω + cosetRep p c ζ π m)) 2 (integerAddHaar K) :=
    memLp_mul_bounded_translate_integer hζ hπ ψ₀ hg_meas hg_bdd
  have hh₂_memLp : ∀ m : ℕ, MemLp (fun ω ↦ h₂ (ω + cosetRep p c ζ π m)) 2 (integerAddHaar K) :=
    memLp_mul_bounded_translate_integer hζ hπ ψtilde₀ hf_meas hf_bdd
  have hcorr := periodized_correlation_identity hζ hπ R hh₁_supp hh₂_supp hh₁_memLp hh₂_memLp
  have hterm : (fun k : ℕ ↦
      (∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) *
      star (∫ ω, h₂ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K))) =
      fun k : ℕ ↦
        sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
        sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g := by
    ext k
    rw [sobolevDualityPairing_nonhomogCoarseAtomFreq_right,
      sobolevDualityPairing_nonhomogCoarseAtomFreq_left, mul_comm]
    have hI1 :
        (∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) =
        ∫ ω, (ψ₀ : K → ℂ) ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) *
          star ((g : K → ℂ) ω) ∂(localAddHaar K) := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae] with ω hω
      rw [hω]; dsimp only [h₁]; ring
    have hI2 :
        star (∫ ω, h₂ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) =
        ∫ ω, (f : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω ∂(localAddHaar K) := by
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with ω hω
      rw [hω]; dsimp only [h₂]; simp only [map_mul, Complex.star_def, starRingEnd_self_apply]; ring
    rw [hI1, hI2]
  rw [hterm] at hcorr
  suffices hsum_eq :
      (∑ k ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, h₁ ω * star (h₂ (ω + cosetRep p c ζ π k)) ∂(localAddHaar K)) =
      (∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) by
    rwa [← hsum_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
  dsimp only [h₁, h₂]
  rw [star_mul, star_star]; ring

/-- Coarse-scale correlation sum in Lemma 3.2 (`l 3.2`):
$\sum_{k=0}^\infty \langle f, \tilde{\psi}_{0,0,k}\rangle\langle \psi_{0,0,k}, g\rangle =
\sum_{r < q^R} \int_K \overline{\widehat{g}(\omega)}\widehat{f}(\omega + u(r))
\widehat{\psi_0}(\omega)\overline{\widehat{\tilde{\psi}_0}(\omega + u(r))}\,d\omega$. -/
theorem coarseScale_pairing_hasSum {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    (R : ℕ) {f : SobolevFreqSpace K s} {g : SobolevFreqSpace K (-s)}
    (hf_meas : Measurable (f : K → ℂ)) (hg_meas : Measurable (g : K → ℂ))
    (hf_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → (f : K → ℂ) ω = 0)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → (g : K → ℂ) ω = 0)
    {Cf Cg : ℝ} (hf_bdd : ∀ ω : K, ‖(f : K → ℂ) ω‖ ≤ Cf)
    (hg_bdd : ∀ ω : K, ‖(g : K → ℂ) ω‖ ≤ Cg) :
    HasSum (fun k : ℕ ↦
        sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
        sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g)
      (∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star ((g : K → ℂ) ω) * (f : K → ℂ) (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) :=
  coarseScale_pairing_hasSum_ae hζ hπ ψ₀ ψtilde₀ R
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    hf_meas hg_meas hf_supp hg_supp hf_bdd hg_bdd

/-- Fine-scale correlation sum at fixed $(\ell, j)$ for bounded compactly supported a.e.
representatives $f_{\mathrm{fn}}, g_{\mathrm{fn}}$ under expansive frequency dilation
$\mathfrak{p}^j \omega$, with exact finite scale condition $j \le \kappa(r)$ for $r \ge 1$. -/
theorem fineScale_pairing_hasSum_ae {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (R : ℕ) {f : SobolevFreqSpace K s} {g : SobolevFreqSpace K (-s)}
    {f_fn g_fn : K → ℂ}
    (hf_ae : (f : K → ℂ) =ᵐ[localAddHaar K] f_fn)
    (hg_ae : (g : K → ℂ) =ᵐ[localAddHaar K] g_fn)
    (hf_meas : Measurable f_fn) (hg_meas : Measurable g_fn)
    (hf_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → f_fn ω = 0)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → g_fn ω = 0)
    {Cf Cg : ℝ} (hf_bdd : ∀ ω : K, ‖f_fn ω‖ ≤ Cf)
    (hg_bdd : ∀ ω : K, ‖g_fn ω‖ ≤ Cg) (l : Fin L) (j : ℕ) :
    HasSum (fun k : ℕ ↦
        sobolevDualityPairing f (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
        sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g)
      ((∫ ω, star (g_fn ω) * f_fn ω *
          ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          if j ≤ cosetOrder p c r then
            ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
              ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ)
                  (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
              ∂(localAddHaar K)
          else 0) := by
  let u_pos : Kˣ := π ^ (j : ℤ)
  let u_neg : Kˣ := π ^ (-(j : ℤ))
  have hu_cancel1 : ∀ ω : K, (u_neg : K) * ((u_pos : K) * ω) = ω := fun ω ↦ by
    dsimp [u_neg, u_pos]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
  have hu_cancel2 : ∀ ω : K, (u_pos : K) * ((u_neg : K) * ω) = ω := fun ω ↦ by
    dsimp [u_neg, u_pos]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  let h₁ : K → ℂ := fun η ↦ (Ψ l : K → ℂ) η * star (g_fn ((u_neg : K) * η))
  let h₂ : K → ℂ := fun η ↦ (Ψtilde l : K → ℂ) η * star (f_fn ((u_neg : K) * η))
  have hball_scale : ∀ η : K, η ∉ valuationBall K (-(R : ℤ)) →
      (u_neg : K) * η ∉ valuationBall K (-(R : ℤ)) := by
    intro η hη hmem
    apply hη
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
      mem_smul_set] at hmem ⊢
    rcases hmem with ⟨z, hz, hzeq⟩
    have hpi_j_mem : ((u_pos : Kˣ) : K) ∈ (𝒪[K] : Set K) := by
      change ((π ^ (j : ℤ) : Kˣ) : K) ∈ 𝒪[K]
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
      rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
      have hu_eq : ((π ^ (j : ℤ) : Kˣ) : K) = (ϖ : K) ^ j := by simp [zpow_natCast, hϖ_eq]
      rw [hu_eq, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
      have hq_ge1 : (1 : ℚ≥0) ≤ ((p ^ c : ℕ) : ℚ≥0) := by
        exact_mod_cast Nat.one_le_pow c p (Fact.out : p.Prime).pos
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq_ge1)
    refine ⟨((u_pos : Kˣ) : K) * z, mul_mem hpi_j_mem hz, ?_⟩
    have hmul := congrArg ((u_pos : K) * ·) hzeq
    rw [hu_cancel2] at hmul
    rw [← hmul]
    change ((π ^ (-(R : ℤ)) : Kˣ) : K) * ((u_pos : K) * z) =
      (u_pos : K) * (((π ^ (-(R : ℤ)) : Kˣ) : K) * z)
    ring
  have hh₁_supp : ∀ η, η ∉ valuationBall K (-(R : ℤ)) → h₁ η = 0 := fun η hη ↦ by
    simp [h₁, hg_supp _ (hball_scale η hη)]
  have hh₂_supp : ∀ η, η ∉ valuationBall K (-(R : ℤ)) → h₂ η = 0 := fun η hη ↦ by
    simp [h₂, hf_supp _ (hball_scale η hη)]
  have hh₁_memLp : ∀ m : ℕ, MemLp (fun η ↦ h₁ (η + cosetRep p c ζ π m)) 2 (integerAddHaar K) :=
    memLp_mul_bounded_translate_integer hζ hπ (Ψ l)
      (hg_meas.comp (measurable_const.mul measurable_id)) (fun η ↦ hg_bdd _)
  have hh₂_memLp : ∀ m : ℕ, MemLp (fun η ↦ h₂ (η + cosetRep p c ζ π m)) 2 (integerAddHaar K) :=
    memLp_mul_bounded_translate_integer hζ hπ (Ψtilde l)
      (hf_meas.comp (measurable_const.mul measurable_id)) (fun η ↦ hf_bdd _)
  have hcorr := periodized_correlation_identity hζ hπ R hh₁_supp hh₂_supp hh₁_memLp hh₂_memLp
  have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
  have hcov (F : K → ℂ) :
      (∫ ω, F ((u_pos : K) * ω) ∂(localAddHaar K)) =
        ((p ^ c : ℝ) ^ j : ℂ) * ∫ η, F η ∂(localAddHaar K) := by
    have hemb : MeasurableEmbedding (fun ω : K ↦ (u_pos : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_pos : K) (Units.ne_zero u_pos)).measurableEmbedding
    rw [← hemb.integral_map, map_mulLeft_units_zpow_pos_haar hζ hπ j, integral_smul_measure]
    simp [ENNReal.toReal_pow, Complex.real_smul]
  have hterm : (fun k : ℕ ↦
      sobolevDualityPairing f (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
      sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g) =
      fun k : ℕ ↦
        ((p ^ c : ℝ) ^ j : ℂ) *
          ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
           star (∫ η, h₂ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
             ∂(localAddHaar K))) := by
    ext k
    rw [sobolevDualityPairing_nonhomogFineAtomFreq_right,
      sobolevDualityPairing_nonhomogFineAtomFreq_left]
    have hI1 :
        (∫ ω, (f : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 - s)))) : ℝ) : ℂ) *
          star ((Ψtilde l : K → ℂ) ((u_pos : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) ((u_pos : K) * ω) ∂(localAddHaar K)) =
        ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 - s)))) : ℝ) : ℂ) *
          (((p ^ c : ℝ) ^ j : ℂ) *
            star (∫ η, h₂ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
              ∂(localAddHaar K))) := by
      have hae1 :
          (∫ ω, (f : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 - s)))) : ℝ) : ℂ) *
            star ((Ψtilde l : K → ℂ) ((u_pos : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) ((u_pos : K) * ω) ∂(localAddHaar K)) =
          ∫ ω, ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 - s)))) : ℝ) : ℂ) *
            ((fun η ↦ f_fn ((u_neg : K) * η) * star ((Ψtilde l : K → ℂ) η) *
              charPairing hζ hπ (cosetRep p c ζ π k) η) ((u_pos : K) * ω)) ∂(localAddHaar K) := by
        refine integral_congr_ae ?_
        filter_upwards [hf_ae] with ω hω
        rw [hω, hu_cancel1]; ring
      rw [hae1, integral_const_mul]
      congr 1
      rw [hcov (fun η ↦ f_fn ((u_neg : K) * η) * star ((Ψtilde l : K → ℂ) η) *
        charPairing hζ hπ (cosetRep p c ζ π k) η)]
      congr 2
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun η ↦ ?_)
      simp only [h₂, map_mul, Complex.star_def, starRingEnd_self_apply]; ring
    have hI2 :
        (∫ ω, ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          (Ψ l : K → ℂ) ((u_pos : K) * ω) *
          star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_pos : K) * ω)) *
          star ((g : K → ℂ) ω) ∂(localAddHaar K)) =
        ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          (((p ^ c : ℝ) ^ j : ℂ) *
            ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) := by
      have hae2 :
          (∫ ω, ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            (Ψ l : K → ℂ) ((u_pos : K) * ω) *
            star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_pos : K) * ω)) *
            star ((g : K → ℂ) ω) ∂(localAddHaar K)) =
          ∫ ω, ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            ((fun η ↦ h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η))
              ((u_pos : K) * ω)) ∂(localAddHaar K) := by
        refine integral_congr_ae ?_
        filter_upwards [hg_ae] with ω hω
        dsimp only [h₁]; rw [hω, hu_cancel1]; ring
      rw [hae2, integral_const_mul]
      congr 1
      exact hcov (fun η ↦ h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η))
    rw [hI1, hI2]
    have hsc_cancel :
        ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 - s)))) : ℝ) : ℂ) *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          ((p ^ c : ℝ) ^ j : ℂ) = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Real.rpow_natCast (p ^ c : ℝ) j, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      have hexp : -((j : ℝ) * ((1 : ℝ) / 2 - s)) + -((j : ℝ) * ((1 : ℝ) / 2 + s)) + (j : ℝ) =
          0 := by ring
      rw [hexp, Real.rpow_zero, Complex.ofReal_one]
    calc ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 - s)))) : ℝ) : ℂ) *
          (((p ^ c : ℝ) ^ j : ℂ) *
            star (∫ η, h₂ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K))) *
          (((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            (((p ^ c : ℝ) ^ j : ℂ) *
              ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)))
      _ = (((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 - s)))) : ℝ) : ℂ) *
            ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            ((p ^ c : ℝ) ^ j : ℂ)) *
          (((p ^ c : ℝ) ^ j : ℂ) *
          ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
           star (∫ η, h₂ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
             ∂(localAddHaar K)))) := by ring
      _ = _ := by rw [hsc_cancel, one_mul]
  rw [hterm]
  have hscaled := hcorr.mul_left ((p ^ c : ℝ) ^ j : ℂ)
  have hterm_k (k : ℕ) :
      ((p ^ c : ℝ) ^ j : ℂ) *
        ∫ η, h₁ η * star (h₂ (η + cosetRep p c ζ π k)) ∂(localAddHaar K) =
      ∫ ω, star (g_fn ω) * f_fn (ω + (u_neg : K) * cosetRep p c ζ π k) *
        ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k))) ∂(localAddHaar K) := by
    rw [← hcov (fun η ↦ h₁ η * star (h₂ (η + cosetRep p c ζ π k)))]
    refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
    dsimp only [h₁, h₂]
    rw [star_mul, star_star, mul_add, hu_cancel1]; ring
  suffices hsum_eq :
      ((p ^ c : ℝ) ^ j : ℂ) *
        ∑ k ∈ Finset.range ((p ^ c) ^ R),
          ∫ η, h₁ η * star (h₂ (η + cosetRep p c ζ π k)) ∂(localAddHaar K) =
      (∫ ω, star (g_fn ω) * f_fn ω *
          ((Ψ l : K → ℂ) ((u_pos : K) * ω) * star ((Ψtilde l : K → ℂ) ((u_pos : K) * ω)))
          ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          if j ≤ cosetOrder p c r then
            ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
              ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
                star ((Ψtilde l : K → ℂ) ((u_pos : K) * (ω + cosetRep p c ζ π r))))
              ∂(localAddHaar K)
          else 0 by
    exact hsum_eq ▸ hscaled
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm_k k]
  have hpos_qR : 0 < (p ^ c) ^ R := pow_pos (pow_pos (Fact.out : p.Prime).pos c) R
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hpos_qR]
  simp only [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, cosetRep_zero,
    mul_zero, add_zero]
  congr 1
  have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
  have hcoset_neg (k : ℕ) :
      (u_neg : K) * cosetRep p c ζ π k = cosetRep p c ζ π ((p ^ c) ^ j * k) := by
    have hmul := congrArg ((u_neg : K) * ·) (cosetRep_mul_pow_eq (p := p) (hc := hc) ζ π j k)
    change (u_neg : K) * ((u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * k)) =
      (u_neg : K) * cosetRep p c ζ π k at hmul
    rw [hu_cancel1] at hmul
    exact hmul.symm
  have hvanish_ge (k : ℕ) (hk : (p ^ c) ^ R ≤ (p ^ c) ^ j * k) :
      (∫ ω, star (g_fn ω) * f_fn (ω + (u_neg : K) * cosetRep p c ζ π k) *
        ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k))) ∂(localAddHaar K)) =
        0 := by
    rw [hcoset_neg k]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ valuationBall K (-(R : ℤ))
    · have hnot : ω + cosetRep p c ζ π ((p ^ c) ^ j * k) ∉ valuationBall K (-(R : ℤ)) := by
        intro hmem
        have hdiff : cosetRep p c ζ π ((p ^ c) ^ j * k) ∈ valuationBall K (-(R : ℤ)) := by
          have heq : cosetRep p c ζ π ((p ^ c) ^ j * k) =
              (ω + cosetRep p c ζ π ((p ^ c) ^ j * k)) + (-ω) := by ring
          rw [heq]
          exact add_mem_valuationBall hmem (neg_mem_valuationBall hω)
        exact cosetRep_notMem_valuationBall_of_ge hζ hπ R ((p ^ c) ^ j * k) hk hdiff
      simp [hf_supp _ hnot]
    · simp [hg_supp _ hω]
  let S_k := (Finset.Ico 1 ((p ^ c) ^ R)).filter (fun k ↦ (p ^ c) ^ j * k < (p ^ c) ^ R)
  let S_r := (Finset.Ico 1 ((p ^ c) ^ R)).filter (fun r ↦ j ≤ cosetOrder p c r)
  have hsplit_k :
      (∑ k ∈ Finset.Ico 1 ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * f_fn (ω + (u_neg : K) * cosetRep p c ζ π k) *
          ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
            star ((Ψtilde l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k)))
          ∂(localAddHaar K)) =
      ∑ k ∈ S_k,
        ∫ ω, star (g_fn ω) * f_fn (ω + (u_neg : K) * cosetRep p c ζ π k) *
          ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
            star ((Ψtilde l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k)))
          ∂(localAddHaar K) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 ((p ^ c) ^ R))
      (fun k ↦ (p ^ c) ^ j * k < (p ^ c) ^ R)]
    have hrest :
        (∑ k ∈ (Finset.Ico 1 ((p ^ c) ^ R)).filter (fun k ↦ ¬ (p ^ c) ^ j * k < (p ^ c) ^ R),
          ∫ ω, star (g_fn ω) * f_fn (ω + (u_neg : K) * cosetRep p c ζ π k) *
            ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
              star ((Ψtilde l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k)))
            ∂(localAddHaar K)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        hvanish_ge k (not_lt.mp (Finset.mem_filter.mp hk).2)
    rw [hrest, add_zero]
  have hsplit_r :
      (∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
        if j ≤ cosetOrder p c r then
          ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
            ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
              star ((Ψtilde l : K → ℂ) ((u_pos : K) * (ω + cosetRep p c ζ π r))))
            ∂(localAddHaar K)
        else 0) =
      ∑ r ∈ S_r,
        ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
          ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
            star ((Ψtilde l : K → ℂ) ((u_pos : K) * (ω + cosetRep p c ζ π r))))
          ∂(localAddHaar K) := by
    rw [← Finset.sum_filter]
  rw [hsplit_k, hsplit_r]
  refine Finset.sum_bij' (fun k _ ↦ (p ^ c) ^ j * k) (fun r _ ↦ r / (p ^ c) ^ j)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk_ico, hk_lt⟩
    rw [Finset.mem_Ico] at hk_ico
    have hr_ne : (p ^ c) ^ j * k ≠ 0 := Nat.mul_ne_zero hqj_pos.ne' (by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, hk_lt⟩, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr hr_ne
    · exact (pow_dvd_iff_le_cosetOrder (hc := hc) hr_ne j).mp ⟨k, rfl⟩
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_ico, hr_ord⟩
    rw [Finset.mem_Ico] at hr_ico
    have hdvd : (p ^ c) ^ j ∣ r :=
      (pow_dvd_iff_le_cosetOrder (hc := hc) (by omega) j).mpr hr_ord
    have hdiv_pos : 1 ≤ r / (p ^ c) ^ j := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hqj_pos
    have hdiv_lt : r / (p ^ c) ^ j < (p ^ c) ^ R :=
      (Nat.div_le_self r ((p ^ c) ^ j)).trans_lt hr_ico.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hdiv_pos, hdiv_lt⟩, ?_⟩
    rw [Nat.mul_div_cancel' hdvd]
    exact hr_ico.2
  · intro k _
    exact Nat.mul_div_cancel_left k hqj_pos
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_ico, hr_ord⟩
    rw [Finset.mem_Ico] at hr_ico
    exact Nat.mul_div_cancel' ((pow_dvd_iff_le_cosetOrder (hc := hc) (by omega) j).mpr hr_ord)
  · intro k _
    refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
    dsimp only
    rw [hcoset_neg k, mul_add, cosetRep_mul_pow_eq (p := p) (hc := hc) ζ π j k]

/-- Fine-scale correlation sum at fixed $(\ell, j)$ under the expansive frequency-domain dilation
$\mathfrak{p}^j \omega$, with exact finite scale condition $j \le \kappa(r)$ for $r \ge 1$. -/
theorem fineScale_pairing_hasSum {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (R : ℕ) {f : SobolevFreqSpace K s} {g : SobolevFreqSpace K (-s)}
    (hf_meas : Measurable (f : K → ℂ)) (hg_meas : Measurable (g : K → ℂ))
    (hf_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → (f : K → ℂ) ω = 0)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → (g : K → ℂ) ω = 0)
    {Cf Cg : ℝ} (hf_bdd : ∀ ω : K, ‖(f : K → ℂ) ω‖ ≤ Cf)
    (hg_bdd : ∀ ω : K, ‖(g : K → ℂ) ω‖ ≤ Cg) (l : Fin L) (j : ℕ) :
    HasSum (fun k : ℕ ↦
        sobolevDualityPairing f (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
        sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g)
      ((∫ ω, star ((g : K → ℂ) ω) * (f : K → ℂ) ω *
          ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          if j ≤ cosetOrder p c r then
            ∫ ω, star ((g : K → ℂ) ω) * (f : K → ℂ) (ω + cosetRep p c ζ π r) *
              ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ)
                  (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
              ∂(localAddHaar K)
          else 0) :=
  fineScale_pairing_hasSum_ae hζ hπ Ψ Ψtilde R
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    hf_meas hg_meas hf_supp hg_supp hf_bdd hg_bdd l j

/-- Canonical Riesz multiplier $g \mapsto (1 + |\omega|^2)^s g$ mapping $H^s(K)$ to $H^{-s}(K)$
with equal norm $\|M_s g\|_{H^{-s}(K)} = \|g\|_{H^s(K)}$. -/
def sobolevWeightDual (s : ℝ) (g : SobolevFreqSpace K s) : SobolevFreqSpace K (-s) := by
  refine MemLp.toLp (fun ω : K ↦ ((sobolevWeight K s ω : ℝ) : ℂ) * (g : K → ℂ) ω) ?_
  have haesm : AEStronglyMeasurable
      (fun ω : K ↦ ((sobolevWeight K s ω : ℝ) : ℂ) * (g : K → ℂ) ω)
      (sobolevFreqMeasure K (-s)) :=
    (Complex.continuous_ofReal.measurable.comp
      (sobolevWeight_measurable s)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable g).mono_ac
        ((sobolevFreqMeasure_absolutelyContinuous_haar (-s)).trans
          (haar_absolutelyContinuous_sobolevFreqMeasure s)))
  rw [memLp_sobolevFreqSpace_iff_integrable_sq_mul_weight haesm]
  refine (integrable_sq_mul_sobolevWeight g).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos s ω).le]
  calc ‖(g : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω
    _ = ‖(g : K → ℂ) ω‖ ^ 2 * (sobolevWeight K s ω * 1) := by rw [mul_one]
    _ = ‖(g : K → ℂ) ω‖ ^ 2 *
          (sobolevWeight K s ω * (sobolevWeight K s ω * sobolevWeight K (-s) ω)) := by
          rw [sobolevWeight_mul_neg]
    _ = (sobolevWeight K s ω * ‖(g : K → ℂ) ω‖) ^ 2 * sobolevWeight K (-s) ω := by ring

theorem sobolevWeightDual_coeFn (s : ℝ) (g : SobolevFreqSpace K s) :
    (sobolevWeightDual s g : K → ℂ) =ᵐ[localAddHaar K]
      fun ω ↦ ((sobolevWeight K s ω : ℝ) : ℂ) * (g : K → ℂ) ω :=
  (haar_absolutelyContinuous_sobolevFreqMeasure (-s)).ae_eq (MemLp.coeFn_toLp _)

/-- Coarse-scale $(H^{-s}, H^s)$ duality energy sum in Lemma 3.1 (`l 3.1`). -/
theorem coarseScale_energy_hasSum {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s)
    (R : ℕ) {g : SobolevFreqSpace K (-s)} {g_fn : K → ℂ}
    (hg_ae : (g : K → ℂ) =ᵐ[localAddHaar K] g_fn)
    (hg_meas : Measurable g_fn)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → g_fn ω = 0)
    {Cg : ℝ} (hg_bdd : ∀ ω : K, ‖g_fn ω‖ ≤ Cg) :
    HasSum (fun k : ℕ ↦
        ((‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g‖ ^ 2 : ℝ) : ℂ))
      ((∫ ω, ((‖g_fn ω‖ ^ 2 : ℝ) : ℂ) * ((‖(ψ₀ : K → ℂ) ω‖ ^ 2 : ℝ) : ℂ) ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
            ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
            ∂(localAddHaar K)) := by
  let h₁ : K → ℂ := fun ω ↦ (ψ₀ : K → ℂ) ω * star (g_fn ω)
  have hh₁_supp : ∀ ω, ω ∉ valuationBall K (-(R : ℤ)) → h₁ ω = 0 := fun ω hω ↦ by
    simp [h₁, hg_supp ω hω]
  have hh₁_memLp : ∀ m : ℕ, MemLp (fun ω ↦ h₁ (ω + cosetRep p c ζ π m)) 2 (integerAddHaar K) :=
    memLp_mul_bounded_translate_integer hζ hπ ψ₀ hg_meas hg_bdd
  have hcorr := periodized_correlation_identity hζ hπ R hh₁_supp hh₁_supp hh₁_memLp hh₁_memLp
  have hterm : (fun k : ℕ ↦
      (∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) *
      star (∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K))) =
      fun k : ℕ ↦
        ((‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g‖ ^ 2 : ℝ) : ℂ) := by
    ext k
    have hpair : sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g =
        ∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K) := by
      rw [sobolevDualityPairing_nonhomogCoarseAtomFreq_left]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae] with ω hgω
      rw [hgω]
      simp only [h₁]; ring
    rw [← hpair, Complex.star_def, RCLike.mul_conj]
    push_cast; rfl
  rw [hterm] at hcorr
  have hpos_qR : 0 < (p ^ c) ^ R := pow_pos (pow_pos (Fact.out : p.Prime).pos c) R
  suffices hsum_eq :
      (∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, h₁ ω * star (h₁ (ω + cosetRep p c ζ π r)) ∂(localAddHaar K)) =
      (∫ ω, ((‖g_fn ω‖ ^ 2 : ℝ) : ℂ) * ((‖(ψ₀ : K → ℂ) ω‖ ^ 2 : ℝ) : ℂ) ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
            ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
            ∂(localAddHaar K) by
    exact hsum_eq ▸ hcorr
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hpos_qR]
  simp only [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, cosetRep_zero, add_zero]
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
    dsimp only [h₁]
    rw [star_mul, star_star]
    have hg_sq : star (g_fn ω) * g_fn ω = ((‖g_fn ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, RCLike.mul_conj]; push_cast; rfl
    have hψ_sq : (ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) ω) = ((‖(ψ₀ : K → ℂ) ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, RCLike.mul_conj]; push_cast; rfl
    calc ((ψ₀ : K → ℂ) ω * star (g_fn ω)) * (g_fn ω * star ((ψ₀ : K → ℂ) ω))
      _ = (star (g_fn ω) * g_fn ω) * ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) ω)) := by ring
      _ = _ := by rw [hg_sq, hψ_sq]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
    dsimp only [h₁]
    rw [star_mul, star_star]; ring

/-- Fine-scale $(H^{-s}, H^s)$ duality energy sum at fixed $(\ell, j)$ in Lemma 3.1 (`l 3.1`),
with exact prefactor $q^{-2js}$ and exact finite scale condition $j \le \kappa(r)$ for $r \ge 1$. -/
theorem fineScale_energy_hasSum {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (R : ℕ) {g : SobolevFreqSpace K (-s)} {g_fn : K → ℂ}
    (hg_ae : (g : K → ℂ) =ᵐ[localAddHaar K] g_fn)
    (hg_meas : Measurable g_fn)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → g_fn ω = 0)
    {Cg : ℝ} (hg_bdd : ∀ ω : K, ‖g_fn ω‖ ≤ Cg) (l : Fin L) (j : ℕ) :
    HasSum (fun k : ℕ ↦
        ((‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g‖ ^ 2 : ℝ) : ℂ))
      ((∫ ω, ((‖g_fn ω‖ ^ 2 : ℝ) : ℂ) *
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 : ℝ) : ℂ) ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          if j ≤ cosetOrder p c r then
            ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
              ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
                ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                  star ((Ψ l : K → ℂ)
                    (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
                ∂(localAddHaar K)
          else 0) := by
  let u_pos : Kˣ := π ^ (j : ℤ)
  let u_neg : Kˣ := π ^ (-(j : ℤ))
  have hu_cancel1 : ∀ ω : K, (u_neg : K) * ((u_pos : K) * ω) = ω := fun ω ↦ by
    dsimp [u_neg, u_pos]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
  have hu_cancel2 : ∀ ω : K, (u_pos : K) * ((u_neg : K) * ω) = ω := fun ω ↦ by
    dsimp [u_neg, u_pos]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  let h₁ : K → ℂ := fun η ↦ (Ψ l : K → ℂ) η * star (g_fn ((u_neg : K) * η))
  have hball_scale : ∀ η : K, η ∉ valuationBall K (-(R : ℤ)) →
      (u_neg : K) * η ∉ valuationBall K (-(R : ℤ)) := by
    intro η hη hmem
    apply hη
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
      mem_smul_set] at hmem ⊢
    rcases hmem with ⟨z, hz, hzeq⟩
    have hpi_j_mem : ((u_pos : Kˣ) : K) ∈ (𝒪[K] : Set K) := by
      change ((π ^ (j : ℤ) : Kˣ) : K) ∈ 𝒪[K]
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
      rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
      have hu_eq : ((π ^ (j : ℤ) : Kˣ) : K) = (ϖ : K) ^ j := by simp [zpow_natCast, hϖ_eq]
      rw [hu_eq, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
      have hq_ge1 : (1 : ℚ≥0) ≤ ((p ^ c : ℕ) : ℚ≥0) := by
        exact_mod_cast Nat.one_le_pow c p (Fact.out : p.Prime).pos
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq_ge1)
    refine ⟨((u_pos : Kˣ) : K) * z, mul_mem hpi_j_mem hz, ?_⟩
    have hmul := congrArg ((u_pos : K) * ·) hzeq
    rw [hu_cancel2] at hmul
    rw [← hmul]
    change ((π ^ (-(R : ℤ)) : Kˣ) : K) * ((u_pos : K) * z) =
      (u_pos : K) * (((π ^ (-(R : ℤ)) : Kˣ) : K) * z)
    ring
  have hh₁_supp : ∀ η, η ∉ valuationBall K (-(R : ℤ)) → h₁ η = 0 := fun η hη ↦ by
    simp [h₁, hg_supp _ (hball_scale η hη)]
  have hh₁_memLp : ∀ m : ℕ, MemLp (fun η ↦ h₁ (η + cosetRep p c ζ π m)) 2 (integerAddHaar K) :=
    memLp_mul_bounded_translate_integer hζ hπ (Ψ l)
      (hg_meas.comp (measurable_const.mul measurable_id)) (fun η ↦ hg_bdd _)
  have hcorr := periodized_correlation_identity hζ hπ R hh₁_supp hh₁_supp hh₁_memLp hh₁_memLp
  have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
  have hcov (F : K → ℂ) :
      (∫ ω, F ((u_pos : K) * ω) ∂(localAddHaar K)) =
        ((p ^ c : ℝ) ^ j : ℂ) * ∫ η, F η ∂(localAddHaar K) := by
    have hemb : MeasurableEmbedding (fun ω : K ↦ (u_pos : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_pos : K) (Units.ne_zero u_pos)).measurableEmbedding
    rw [← hemb.integral_map, map_mulLeft_units_zpow_pos_haar hζ hπ j, integral_smul_measure]
    simp [ENNReal.toReal_pow, Complex.real_smul]
  have hterm : (fun k : ℕ ↦
      ((‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g‖ ^ 2 : ℝ) : ℂ)) =
      fun k : ℕ ↦
        (((p ^ c : ℝ) ^ j : ℂ) * ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ)) *
          ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
           star (∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
             ∂(localAddHaar K))) := by
    ext k
    have h1 : sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g =
        ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          (((p ^ c : ℝ) ^ j : ℂ) *
            ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) := by
      rw [sobolevDualityPairing_nonhomogFineAtomFreq_left]
      have hae : (fun ω : K ↦
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star (charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
            star ((g : K → ℂ) ω)) =ᵐ[localAddHaar K]
          fun ω ↦ ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            ((fun η ↦ h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η))
              ((u_pos : K) * ω)) := by
        filter_upwards [hg_ae] with ω hgω
        rw [hgω]
        simp only [h₁, hu_cancel1]
        dsimp only [u_pos]; ring
      rw [integral_congr_ae hae, integral_const_mul,
        hcov (fun η ↦ h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η))]
    have hsc2 :
        ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          ((p ^ c : ℝ) ^ j : ℂ) =
        ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Real.rpow_natCast (p ^ c : ℝ) j, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 2; ring
    have hreal_star : star ((p ^ c : ℝ) ^ j : ℂ) = ((p ^ c : ℝ) ^ j : ℂ) := by
      norm_cast; simp
    calc ((‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g‖ ^ 2 : ℝ) : ℂ)
      _ = sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g *
            star (sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g) := by
          rw [Complex.star_def, RCLike.mul_conj]; push_cast; rfl
      _ = ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            (((p ^ c : ℝ) ^ j : ℂ) *
              ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
            star (((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
              (((p ^ c : ℝ) ^ j : ℂ) *
                ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
                  ∂(localAddHaar K))) := by rw [h1]
      _ = (((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            ((p ^ c : ℝ) ^ j : ℂ)) *
          (star ((p ^ c : ℝ) ^ j : ℂ) *
          ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
           star (∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
             ∂(localAddHaar K)))) := by
          rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      _ = _ := by rw [hsc2, hreal_star]; ring
  rw [hterm]
  have hscaled := hcorr.mul_left
    (((p ^ c : ℝ) ^ j : ℂ) * ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ))
  have hterm_k (k : ℕ) :
      ((p ^ c : ℝ) ^ j : ℂ) *
        ∫ η, h₁ η * star (h₁ (η + cosetRep p c ζ π k)) ∂(localAddHaar K) =
      ∫ ω, star (g_fn ω) * g_fn (ω + (u_neg : K) * cosetRep p c ζ π k) *
        ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
          star ((Ψ l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k))) ∂(localAddHaar K) := by
    rw [← hcov (fun η ↦ h₁ η * star (h₁ (η + cosetRep p c ζ π k)))]
    refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
    dsimp only [h₁]
    rw [star_mul, star_star, mul_add, hu_cancel1]; ring
  suffices hsum_eq :
      (((p ^ c : ℝ) ^ j : ℂ) * ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ)) *
        ∑ k ∈ Finset.range ((p ^ c) ^ R),
          ∫ η, h₁ η * star (h₁ (η + cosetRep p c ζ π k)) ∂(localAddHaar K) =
      (∫ ω, ((‖g_fn ω‖ ^ 2 : ℝ) : ℂ) *
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) ((u_pos : K) * ω)‖ ^ 2 : ℝ) : ℂ) ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          if j ≤ cosetOrder p c r then
            ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
              ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
                ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
                  star ((Ψ l : K → ℂ) ((u_pos : K) * (ω + cosetRep p c ζ π r))))
                ∂(localAddHaar K)
          else 0 by
    exact hsum_eq ▸ hscaled
  have hreassoc :
      (((p ^ c : ℝ) ^ j : ℂ) * ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ)) *
        ∑ k ∈ Finset.range ((p ^ c) ^ R),
          ∫ η, h₁ η * star (h₁ (η + cosetRep p c ζ π k)) ∂(localAddHaar K) =
      ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
        (((p ^ c : ℝ) ^ j : ℂ) *
          ∑ k ∈ Finset.range ((p ^ c) ^ R),
            ∫ η, h₁ η * star (h₁ (η + cosetRep p c ζ π k)) ∂(localAddHaar K)) := by ring
  rw [hreassoc, Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm_k k]
  have hpos_qR : 0 < (p ^ c) ^ R := pow_pos (pow_pos (Fact.out : p.Prime).pos c) R
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hpos_qR]
  simp only [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, cosetRep_zero,
    mul_zero, add_zero]
  rw [mul_add]
  congr 1
  · rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
    have hg_sq : star (g_fn ω) * g_fn ω = ((‖g_fn ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, RCLike.mul_conj]; push_cast; rfl
    have hψ_sq : (Ψ l : K → ℂ) ((u_pos : K) * ω) * star ((Ψ l : K → ℂ) ((u_pos : K) * ω)) =
        ((‖(Ψ l : K → ℂ) ((u_pos : K) * ω)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, RCLike.mul_conj]; push_cast; rfl
    dsimp only
    rw [hψ_sq, hg_sq]
    push_cast; ring
  · rw [Finset.mul_sum]
    have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
    have hcoset_neg (k : ℕ) :
        (u_neg : K) * cosetRep p c ζ π k = cosetRep p c ζ π ((p ^ c) ^ j * k) := by
      have hmul := congrArg ((u_neg : K) * ·) (cosetRep_mul_pow_eq (p := p) (hc := hc) ζ π j k)
      change (u_neg : K) * ((u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * k)) =
        (u_neg : K) * cosetRep p c ζ π k at hmul
      rw [hu_cancel1] at hmul
      exact hmul.symm
    have hvanish_ge (k : ℕ) (hk : (p ^ c) ^ R ≤ (p ^ c) ^ j * k) :
        ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
          (∫ ω, star (g_fn ω) * g_fn (ω + (u_neg : K) * cosetRep p c ζ π k) *
            ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
              star ((Ψ l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k))) ∂(localAddHaar K)) =
          0 := by
      rw [hcoset_neg k]
      have hint0 :
          (∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π ((p ^ c) ^ j * k)) *
            ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
              star ((Ψ l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k))) ∂(localAddHaar K)) =
            0 := by
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ valuationBall K (-(R : ℤ))
        · have hnot : ω + cosetRep p c ζ π ((p ^ c) ^ j * k) ∉ valuationBall K (-(R : ℤ)) := by
            intro hmem
            have hdiff : cosetRep p c ζ π ((p ^ c) ^ j * k) ∈ valuationBall K (-(R : ℤ)) := by
              have heq : cosetRep p c ζ π ((p ^ c) ^ j * k) =
                  (ω + cosetRep p c ζ π ((p ^ c) ^ j * k)) + (-ω) := by ring
              rw [heq]
              exact add_mem_valuationBall hmem (neg_mem_valuationBall hω)
            exact cosetRep_notMem_valuationBall_of_ge hζ hπ R ((p ^ c) ^ j * k) hk hdiff
          simp [hg_supp _ hnot]
        · simp [hg_supp _ hω]
      rw [hint0, mul_zero]
    let S_k := (Finset.Ico 1 ((p ^ c) ^ R)).filter (fun k ↦ (p ^ c) ^ j * k < (p ^ c) ^ R)
    let S_r := (Finset.Ico 1 ((p ^ c) ^ R)).filter (fun r ↦ j ≤ cosetOrder p c r)
    have hsplit_k :
        (∑ k ∈ Finset.Ico 1 ((p ^ c) ^ R),
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
            ∫ ω, star (g_fn ω) * g_fn (ω + (u_neg : K) * cosetRep p c ζ π k) *
              ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
                star ((Ψ l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k)))
              ∂(localAddHaar K)) =
        ∑ k ∈ S_k,
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
            ∫ ω, star (g_fn ω) * g_fn (ω + (u_neg : K) * cosetRep p c ζ π k) *
              ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
                star ((Ψ l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k)))
              ∂(localAddHaar K) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 ((p ^ c) ^ R))
        (fun k ↦ (p ^ c) ^ j * k < (p ^ c) ^ R)]
      have hrest :
          (∑ k ∈ (Finset.Ico 1 ((p ^ c) ^ R)).filter (fun k ↦ ¬ (p ^ c) ^ j * k < (p ^ c) ^ R),
            ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
              ∫ ω, star (g_fn ω) * g_fn (ω + (u_neg : K) * cosetRep p c ζ π k) *
                ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
                  star ((Ψ l : K → ℂ) ((u_pos : K) * ω + cosetRep p c ζ π k)))
                ∂(localAddHaar K)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          hvanish_ge k (not_lt.mp (Finset.mem_filter.mp hk).2)
      rw [hrest, add_zero]
    have hsplit_r :
        (∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          if j ≤ cosetOrder p c r then
            ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
              ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
                ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
                  star ((Ψ l : K → ℂ) ((u_pos : K) * (ω + cosetRep p c ζ π r))))
                ∂(localAddHaar K)
          else 0) =
        ∑ r ∈ S_r,
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
            ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
              ((Ψ l : K → ℂ) ((u_pos : K) * ω) *
                star ((Ψ l : K → ℂ) ((u_pos : K) * (ω + cosetRep p c ζ π r))))
              ∂(localAddHaar K) := by
      rw [← Finset.sum_filter]
    rw [hsplit_k, hsplit_r]
    refine Finset.sum_bij' (fun k _ ↦ (p ^ c) ^ j * k) (fun r _ ↦ r / (p ^ c) ^ j)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hk_ico, hk_lt⟩
      rw [Finset.mem_Ico] at hk_ico
      have hr_ne : (p ^ c) ^ j * k ≠ 0 := Nat.mul_ne_zero hqj_pos.ne' (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, hk_lt⟩, ?_⟩
      · exact Nat.one_le_iff_ne_zero.mpr hr_ne
      · exact (pow_dvd_iff_le_cosetOrder (hc := hc) hr_ne j).mp ⟨k, rfl⟩
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_ico, hr_ord⟩
      rw [Finset.mem_Ico] at hr_ico
      have hdvd : (p ^ c) ^ j ∣ r :=
        (pow_dvd_iff_le_cosetOrder (hc := hc) (by omega) j).mpr hr_ord
      have hdiv_pos : 1 ≤ r / (p ^ c) ^ j := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hqj_pos
      have hdiv_lt : r / (p ^ c) ^ j < (p ^ c) ^ R :=
        (Nat.div_le_self r ((p ^ c) ^ j)).trans_lt hr_ico.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hdiv_pos, hdiv_lt⟩, ?_⟩
      rw [Nat.mul_div_cancel' hdvd]
      exact hr_ico.2
    · intro k _
      exact Nat.mul_div_cancel_left k hqj_pos
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_ico, hr_ord⟩
      rw [Finset.mem_Ico] at hr_ico
      exact Nat.mul_div_cancel' ((pow_dvd_iff_le_cosetOrder (hc := hc) (by omega) j).mpr hr_ord)
    · intro k _
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
      dsimp only
      rw [hcoset_neg k, mul_add, cosetRep_mul_pow_eq (p := p) (hc := hc) ζ π j k]

end WaveletIdentities

end Papers.arxiv_2110_11243
