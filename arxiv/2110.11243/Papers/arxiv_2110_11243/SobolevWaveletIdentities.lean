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

This module formalizes Lemma 3.1 (`l 3.1`, eq. `3.1`) and Lemma 3.2 (`l 3.2`, eq. `3.5`) from
Section 3 of M. Y. Bhat, *Characterization of Nonhomogeneous Wavelet Bi-frames for Reducing
Subspaces of Sobolev Spaces over Local Fields of Prime Characteristics* (`arXiv:2110.11243`).

## Main declarations

* `Papers.«arxiv-2110.11243».OffResidueCrossTermsVanish`,
  `Papers.«arxiv-2110.11243».offResidueCrossTermsVanish_of_subset_integer`: vanishing of the
  off-residue dilation cross-terms $k = q^j r + s$ ($1 \le s < q^j$), satisfied automatically
  whenever $\mathrm{supp}(\widehat{\psi_\ell}),
  \mathrm{supp}(\widehat{\tilde{\psi}_\ell}) \subseteq \mathcal{O}_K$.
* `Papers.«arxiv-2110.11243».sobolevWeightDual`: canonical isometric isomorphism
  $H^s(K) \simeqₗᵢ[\mathbb{C}] H^{-s}(K)$ given by $\widehat{g}(\omega) \mapsto
  (1 + |\omega|^2)^s \widehat{g}(\omega)$.
* `Papers.«arxiv-2110.11243».nonhomogWavelet_biframe_pairing_identity`: Lemma 3.2 (`l 3.2`,
  eq. `3.5`), expressing
  $\sum_k \langle f, \tilde{\psi}_{0,0,k}\rangle\langle \psi_{0,0,k}, g\rangle +
  \sum_{\ell, j, k} \langle f, \tilde{\psi}_{\ell,j,k}^{-s}\rangle
  \langle \psi_{\ell,j,k}^s, g\rangle$
  for bounded compactly supported $f \in H^s(K)$ and $g \in H^{-s}(K)$.
* `Papers.«arxiv-2110.11243».nonhomogWavelet_frame_energy_identity`: Lemma 3.1 (`l 3.1`,
  eq. `3.1`), expressing $\sum_k |\langle g, \psi_{0,0,k}\rangle|^2 + \sum_{\ell, j, k}
  |\langle g, \psi_{\ell,j,k}^s\rangle|^2$ for bounded compactly supported $g \in H^s(K)$.

## Source correspondence

* `main.tex` (Section 3, lines 215–350):
  - Lemma 3.1 (`l 3.1`, eq. `3.1`, lines 215–291): `nonhomogWavelet_frame_energy_identity`.
  - Lemma 3.2 (`l 3.2`, eq. `3.5`, lines 292–349): `nonhomogWavelet_biframe_pairing_identity`.

## Formalization notes

* Line 220 of `main.tex` (eq. `3.1`) writes
  $\sum_{j=0}^k m^{-2js} \widehat{\psi_\ell}(\mathfrak{p}^{-j}\omega)
  \overline{\widehat{\psi_\ell}(\omega+u(k))}$ instead of
  $\sum_{j=0}^{\kappa(k)} m^{-2js} \widehat{\psi_\ell}(\mathfrak{p}^{-j}\omega)
  \overline{\widehat{\psi_\ell}(\mathfrak{p}^{-j}(\omega+u(k)))}$ (cf. line 289, eq. `3.4`).
  Under the $L^2$-unitary dilation normalization
  $\widehat{\psi_{\ell,j,k}^s}(\omega) = (p^c)^{j(1/2 - s)}
  \widehat{\psi_\ell}(\mathfrak{p}^{-j}\omega)\overline{\chi_{u(k)}(\mathfrak{p}^{-j}\omega)}$,
  equations `(3.1)` and `(3.5)` hold with exact prefactors $m^{-2js} = (p^c)^{-2js}$ and $1$
  (intermediate proof lines 230 and 305 write $m^{jd} = q^j$ instead of $q^{-j}$ and cancel it at
  lines 286 and 345).
* Equations `(3.1)` and `(3.5)` omit the off-residue cross-terms $k = q^j r + s$ with
  $1 \le s < q^j$ arising in the Euclidean division of $k$ by $q^j$; these vanish when
  `OffResidueCrossTermsVanish` holds (in particular, when
  $\mathrm{supp}(\widehat{\psi_\ell}), \mathrm{supp}(\widehat{\tilde{\psi}_\ell})
  \subseteq \mathcal{O}_K$).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section WaveletIdentities

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- Vanishing of the off-residue dilation cross-terms $k = q^j r + s$ ($1 \le s < q^j$, $j \ge 1$)
in Lemma 3.2 and Theorem 3.3. -/
def OffResidueCrossTermsVanish {hc : 0 < c} {ζ : Fin c → K}
    (_hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π)
    {L : ℕ} (Ψ : Fin L → K → ℂ) (Ψtilde : Fin L → K → ℂ) : Prop :=
  ∀ (l : Fin L) (j : ℕ), 1 ≤ j → ∀ (r s : ℕ), 1 ≤ s → s < (p ^ c) ^ j →
    ∀ᵐ ω ∂(localAddHaar K),
      Ψ l (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        star (Ψtilde l (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r) +
          cosetRep p c ζ π s)) = 0

/-- Whenever $\widehat{\psi_\ell}$ and $\widehat{\tilde{\psi}_\ell}$ are supported in
$\mathcal{O}_K$ a.e., all off-residue cross-terms $1 \le s < q^j$ vanish identically. -/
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
          ∂(localAddHaar K)) := by
  let h₁ : K → ℂ := fun ω ↦ (ψ₀ : K → ℂ) ω * star ((g : K → ℂ) ω)
  let h₂ : K → ℂ := fun ω ↦ (ψtilde₀ : K → ℂ) ω * star ((f : K → ℂ) ω)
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
      refine congrArg (fun F : K → ℂ ↦ ∫ ω, F ω ∂(localAddHaar K)) (funext fun ω ↦ ?_)
      dsimp only [h₁]; ring
    have hI2 :
        star (∫ ω, h₂ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) =
        ∫ ω, (f : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω ∂(localAddHaar K) := by
      rw [Complex.star_def, ← integral_conj]
      refine congrArg (fun F : K → ℂ ↦ ∫ ω, F ω ∂(localAddHaar K)) (funext fun ω ↦ ?_)
      dsimp only [h₂]; simp only [map_mul, Complex.star_def, starRingEnd_self_apply]; ring
    rw [hI1, hI2]
  rw [hterm] at hcorr
  suffices hsum_eq :
      (∑ k ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, h₁ ω * star (h₂ (ω + cosetRep p c ζ π k)) ∂(localAddHaar K)) =
      (∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star ((g : K → ℂ) ω) * (f : K → ℂ) (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) by
    rwa [← hsum_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
  dsimp only [h₁, h₂]
  rw [star_mul, star_star]; ring

/-- Fine-scale correlation sum at fixed $(\ell, j)$ when off-residue cross-terms vanish. -/
theorem fineScale_pairing_hasSum {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (hoff : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
    (R : ℕ) {f : SobolevFreqSpace K s} {g : SobolevFreqSpace K (-s)}
    (hf_meas : Measurable (f : K → ℂ)) (hg_meas : Measurable (g : K → ℂ))
    (hf_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → (f : K → ℂ) ω = 0)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → (g : K → ℂ) ω = 0)
    {Cf Cg : ℝ} (hf_bdd : ∀ ω : K, ‖(f : K → ℂ) ω‖ ≤ Cf)
    (hg_bdd : ∀ ω : K, ‖(g : K → ℂ) ω‖ ≤ Cg) (l : Fin L) (j : ℕ) :
    HasSum (fun k : ℕ ↦
        sobolevDualityPairing f (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
        sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g)
      (∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star ((g : K → ℂ) ω) * (f : K → ℂ) (ω + cosetRep p c ζ π r) *
          (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) := by
  let u_pos : Kˣ := π ^ (j : ℤ)
  let u_neg : Kˣ := π ^ (-(j : ℤ))
  have hu_cancel1 : ∀ ω : K, (u_neg : K) * ((u_pos : K) * ω) = ω := fun ω ↦ by
    dsimp [u_neg, u_pos]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
  have hu_cancel2 : ∀ ω : K, (u_pos : K) * ((u_neg : K) * ω) = ω := fun ω ↦ by
    dsimp [u_neg, u_pos]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  let h₁ : K → ℂ := fun η ↦ (Ψ l : K → ℂ) η * star ((g : K → ℂ) ((u_pos : K) * η))
  let h₂ : K → ℂ := fun η ↦ (Ψtilde l : K → ℂ) η * star ((f : K → ℂ) ((u_pos : K) * η))
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  have hcard : Nat.card 𝓀[K] = p ^ c := hζ.1
  have habs_pos : (normalizedAbsoluteValue K (u_pos : K) : ℝ) = ((p ^ c : ℝ)⁻¹) ^ j := by
    have hu_eq : (u_pos : K) = (ϖ : K) ^ j := by simp [u_pos, zpow_natCast, hϖ_eq]
    rw [hu_eq, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hcard]
    push_cast; rfl
  have hball_scale : ∀ η : K, η ∉ valuationBall K (-((R + j : ℕ) : ℤ)) →
      (u_pos : K) * η ∉ valuationBall K (-(R : ℤ)) := by
    intro η hη hmem
    apply hη
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
      mem_smul_set] at hmem
    rcases hmem with ⟨z, hz, hzeq⟩
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-((R + j : ℕ) : ℤ)),
      mem_smul_set]
    refine ⟨z, hz, ?_⟩
    change ((π ^ (-(R : ℤ)) : Kˣ) : K) * z = (u_pos : K) * η at hzeq
    have hmul := congrArg ((u_neg : K) * ·) hzeq
    rw [← mul_assoc (u_neg : K) (u_pos : K), show (u_neg : K) * (u_pos : K) = 1 by
      dsimp [u_neg, u_pos]
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one],
      one_mul] at hmul
    change ((π ^ (-((R + j : ℕ) : ℤ)) : Kˣ) : K) * z = η
    rw [← hmul, ← mul_assoc]
    dsimp [u_neg]
    rw [← Units.val_mul, ← zpow_add]
    have hexp : (-((R : ℤ) + (j : ℤ))) = -(j : ℤ) + -(R : ℤ) := by ring
    rw [hexp]
  have hh₁_supp : ∀ η, η ∉ valuationBall K (-((R + j : ℕ) : ℤ)) → h₁ η = 0 := fun η hη ↦ by
    simp [h₁, hg_supp _ (hball_scale η hη)]
  have hh₂_supp : ∀ η, η ∉ valuationBall K (-((R + j : ℕ) : ℤ)) → h₂ η = 0 := fun η hη ↦ by
    simp [h₂, hf_supp _ (hball_scale η hη)]
  have hh₁_memLp : ∀ m : ℕ, MemLp (fun η ↦ h₁ (η + cosetRep p c ζ π m)) 2 (integerAddHaar K) :=
    memLp_mul_bounded_translate_integer hζ hπ (Ψ l)
      (hg_meas.comp (measurable_const.mul measurable_id)) (fun η ↦ hg_bdd _)
  have hh₂_memLp : ∀ m : ℕ, MemLp (fun η ↦ h₂ (η + cosetRep p c ζ π m)) 2 (integerAddHaar K) :=
    memLp_mul_bounded_translate_integer hζ hπ (Ψtilde l)
      (hf_meas.comp (measurable_const.mul measurable_id)) (fun η ↦ hf_bdd _)
  have hcorr := periodized_correlation_identity hζ hπ (R + j) hh₁_supp hh₂_supp hh₁_memLp hh₂_memLp
  let q_real : ℝ := (p ^ c : ℝ)
  have hq_pos : 0 < q_real := by dsimp [q_real]; exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
  have hcov (F : K → ℂ) :
      (∫ ω, F ((u_neg : K) * ω) ∂(localAddHaar K)) =
        (((p ^ c : ℝ)⁻¹) ^ j : ℂ) * ∫ η, F η ∂(localAddHaar K) := by
    have hemb : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_neg : K) (Units.ne_zero u_neg)).measurableEmbedding
    rw [← hemb.integral_map, map_mulLeft_units_zpow_haar hζ hπ j, integral_smul_measure]
    simp [ENNReal.toReal_pow, ENNReal.toReal_inv, Complex.real_smul]
  have hterm : (fun k : ℕ ↦
      sobolevDualityPairing f (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
      sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g) =
      fun k : ℕ ↦
        (((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
           star (∫ η, h₂ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
             ∂(localAddHaar K))) := by
    ext k
    rw [sobolevDualityPairing_nonhomogFineAtomFreq_right,
      sobolevDualityPairing_nonhomogFineAtomFreq_left]
    have hI1 :
        (∫ ω, (f : K → ℂ) ω * ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 + s))) : ℝ) : ℂ) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω) ∂(localAddHaar K)) =
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 + s))) : ℝ) : ℂ) * ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          star (∫ η, h₂ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
            ∂(localAddHaar K))) := by
      have heq1 : (fun ω : K ↦ (f : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 + s))) : ℝ) : ℂ) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)) =
          fun ω ↦ ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 + s))) : ℝ) : ℂ) *
            ((fun η ↦ (f : K → ℂ) ((u_pos : K) * η) * star ((Ψtilde l : K → ℂ) η) *
              charPairing hζ hπ (cosetRep p c ζ π k) η) ((u_neg : K) * ω)) := by
        ext ω; dsimp only; rw [hu_cancel2]; ring
      rw [heq1, integral_const_mul]
      congr 1
      rw [hcov (fun η ↦ (f : K → ℂ) ((u_pos : K) * η) * star ((Ψtilde l : K → ℂ) η) *
        charPairing hζ hπ (cosetRep p c ζ π k) η)]
      congr 2
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun η ↦ ?_)
      simp only [h₂, map_mul, Complex.star_def, starRingEnd_self_apply]; ring
    have hI2 :
        (∫ ω, ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)) *
          star ((g : K → ℂ) ω) ∂(localAddHaar K)) =
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) * ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) := by
      have heq2 : (fun ω : K ↦ ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)) *
          star ((g : K → ℂ) ω)) =
          fun ω ↦ ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            ((fun η ↦ h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η))
              ((u_neg : K) * ω)) := by
        ext ω; dsimp only [h₁]; rw [hu_cancel2]; ring
      rw [heq2, integral_const_mul]
      congr 1
      exact hcov (fun η ↦ h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η))
    rw [hI1, hI2]
    have hsc_cancel :
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 + s))) : ℝ) : ℂ) *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
          (((p ^ c : ℝ)⁻¹) ^ j : ℂ) = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hq_pos]
      have hexp : (j : ℝ) * ((1 : ℝ) / 2 + s) + (j : ℝ) * ((1 : ℝ) / 2 - s) = (j : ℝ) := by ring
      rw [hexp, Real.rpow_natCast, ← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow,
        Complex.ofReal_one]
    calc ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 + s))) : ℝ) : ℂ) * ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          star (∫ η, h₂ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K))) *
          (((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) * ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)))
      _ = (((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 + s))) : ℝ) : ℂ) *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            (((p ^ c : ℝ)⁻¹) ^ j : ℂ)) *
          ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
           star (∫ η, h₂ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
             ∂(localAddHaar K)))) := by
            ring
      _ = _ := by rw [hsc_cancel, one_mul]
  rw [hterm]
  have hscaled := hcorr.mul_left ((((p ^ c : ℝ)⁻¹) ^ j : ℂ))
  have hterm_k (k : ℕ) :
      ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
        ∫ η, h₁ η * star (h₂ (η + cosetRep p c ζ π k)) ∂(localAddHaar K)) =
      ∫ ω, star ((g : K → ℂ) ω) * (f : K → ℂ) (ω + (u_pos : K) * cosetRep p c ζ π k) *
        (Ψ l : K → ℂ) ((u_neg : K) * ω) *
        star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π k)) ∂(localAddHaar K) := by
    rw [← hcov (fun η ↦ h₁ η * star (h₂ (η + cosetRep p c ζ π k)))]
    refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
    dsimp only [h₁, h₂]
    rw [star_mul, star_star, mul_add, hu_cancel2]; ring
  suffices hsum_eq :
      ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
        ∑ k ∈ Finset.range ((p ^ c) ^ (R + j)),
          ∫ η, h₁ η * star (h₂ (η + cosetRep p c ζ π k)) ∂(localAddHaar K)) =
      ∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star ((g : K → ℂ) ω) * (f : K → ℂ) (ω + cosetRep p c ζ π r) *
          (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K) by
    exact hsum_eq ▸ hscaled
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm_k k]
  have hpow_split : (p ^ c) ^ (R + j) = (p ^ c) ^ R * (p ^ c) ^ j := pow_add _ R j
  rw [hpow_split]
  have hbij :
      (∑ x ∈ Finset.range ((p ^ c) ^ R) ×ˢ Finset.range ((p ^ c) ^ j),
        ∫ ω, star ((g : K → ℂ) ω) *
          (f : K → ℂ) (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * x.1 + x.2)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * x.1 + x.2)))
          ∂(localAddHaar K)) =
      ∑ k ∈ Finset.range ((p ^ c) ^ R * (p ^ c) ^ j),
        ∫ ω, star ((g : K → ℂ) ω) * (f : K → ℂ) (ω + (u_pos : K) * cosetRep p c ζ π k) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π k)) ∂(localAddHaar K) := by
    have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
    refine Finset.sum_bij (fun x _ ↦ (p ^ c) ^ j * x.1 + x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      rw [Finset.mem_range]
      nlinarith
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
      ext
      · have h1 := congrArg (· / (p ^ c) ^ j) heq
        simp only [Nat.mul_add_div hqj_pos, Nat.div_eq_of_lt hx₁.2, Nat.div_eq_of_lt hx₂.2,
          add_zero] at h1
        exact h1
      · have h2 := congrArg (· % (p ^ c) ^ j) heq
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hx₁.2, Nat.mod_eq_of_lt hx₂.2] at h2
        exact h2
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(k / (p ^ c) ^ j, k % (p ^ c) ^ j), ?_, Nat.div_add_mod k ((p ^ c) ^ j)⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨(Nat.div_lt_iff_lt_mul hqj_pos).mpr hk, Nat.mod_lt k hqj_pos⟩
    · intro _ _; rfl
  rw [← hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsplit_s :
      (∑ s ∈ Finset.range ((p ^ c) ^ j),
        ∫ ω, star ((g : K → ℂ) ω) *
          (f : K → ℂ) (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s)))
          ∂(localAddHaar K)) =
      (∫ ω, star ((g : K → ℂ) ω) *
        (f : K → ℂ) (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + 0)) *
        (Ψ l : K → ℂ) ((u_neg : K) * ω) *
        star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + 0)))
        ∂(localAddHaar K)) +
      ∑ s ∈ Finset.Ico 1 ((p ^ c) ^ j),
        ∫ ω, star ((g : K → ℂ) ω) *
          (f : K → ℂ) (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s)))
          ∂(localAddHaar K) := by
    have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hqj_pos]
    simp
  rw [hsplit_s]
  have hoff_zero :
      (∑ s ∈ Finset.Ico 1 ((p ^ c) ^ j),
        ∫ ω, star ((g : K → ℂ) ω) *
          (f : K → ℂ) (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s)))
          ∂(localAddHaar K)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      push Not at hj0
      have hj_eq : j = 0 := by omega
      subst hj_eq; simp at hs; omega
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hoff l j hj_pos r s hs.1 hs.2] with ω hω
    have harg : (u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s) =
        (u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s := by
      rw [mul_comm ((p ^ c) ^ j) r, cosetRep_mul_pow_add p c hc ζ π r j s hs.2]
      dsimp [u_neg]; ring
    rw [harg]
    calc star ((g : K → ℂ) ω) *
          (f : K → ℂ) (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s))
      _ = star ((g : K → ℂ) ω) *
            (f : K → ℂ) (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s)) *
            ((Ψ l : K → ℂ) ((u_neg : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s))) := by ring
      _ = 0 := by rw [hω, mul_zero]
  rw [hoff_zero, add_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall (α := K) fun ω ↦ ?_)
  dsimp only
  rw [add_zero]
  have h1 : (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r) = cosetRep p c ζ π r :=
    cosetRep_mul_pow_eq (hc := hc) ζ π j r
  have h2 : (u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r) =
      (u_neg : K) * (ω + cosetRep p c ζ π r) := by
    have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
    have hmul := cosetRep_mul_pow_add p c hc ζ π r j 0 hqj_pos
    rw [add_zero, cosetRep_zero, add_zero] at hmul
    rw [mul_comm ((p ^ c) ^ j) r, hmul]; dsimp [u_neg]; ring
  rw [h1, h2]

/-- Bi-frame correlation identity (Lemma 3.2, `l 3.2`, eq. `3.5`) for bounded compactly
supported Sobolev functions $f \in H^s(K)$ and $g \in H^{-s}(K)$ when off-residue cross-terms
vanish. -/
theorem nonhomogWavelet_biframe_pairing_identity {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (ψtilde₀ : SobolevFreqSpace K (-s)) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (hoff : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
    (R : ℕ) {f : SobolevFreqSpace K s} {g : SobolevFreqSpace K (-s)}
    (hf_meas : Measurable (f : K → ℂ)) (hg_meas : Measurable (g : K → ℂ))
    (hf_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → (f : K → ℂ) ω = 0)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → (g : K → ℂ) ω = 0)
    {Cf Cg : ℝ} (hf_bdd : ∀ ω : K, ‖(f : K → ℂ) ω‖ ≤ Cf)
    (hg_bdd : ∀ ω : K, ‖(g : K → ℂ) ω‖ ≤ Cg) :
    (∑' k : ℕ,
        sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
        sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g) +
      (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
        sobolevDualityPairing f (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
        sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g) =
      (∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star ((g : K → ℂ) ω) * (f : K → ℂ) (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) +
      (∑ l : Fin L, ∑' j : ℕ,
        ∑ r ∈ Finset.range ((p ^ c) ^ R),
          ∫ ω, star ((g : K → ℂ) ω) * (f : K → ℂ) (ω + cosetRep p c ζ π r) *
            (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
            ∂(localAddHaar K)) := by
  rw [(coarseScale_pairing_hasSum hζ hπ ψ₀ ψtilde₀ R hf_meas hg_meas
    hf_supp hg_supp hf_bdd hg_bdd).tsum_eq]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  ext j
  exact (fineScale_pairing_hasSum hζ hπ Ψ Ψtilde hoff R hf_meas hg_meas
    hf_supp hg_supp hf_bdd hg_bdd l j).tsum_eq

/-- Canonical Riesz multiplier $g \mapsto (1 + |\omega|^2)^s g$ mapping $H^s(K)$ to $H^{-s}(K)$
with equal norm $\|M_s g\|_{H^{-s}(K)} = \|g\|_{H^s(K)}$ (used to deduce Lemma 3.1 from
Lemma 3.2). -/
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

/-- Wavelet frame energy identity (Lemma 3.1, `l 3.1`, eq. `3.1`) deduced from Lemma 2.3 via
the canonical Riesz multiplier $M_s : H^s(K) \to H^{-s}(K)$: for any bounded $g \in H^s(K)$
supported in $B_K(-R)$,
$$\sum_{k=0}^\infty |\langle g, \psi_{0,0,k}\rangle_{H^s}|^2 +
\sum_{\ell=1}^L \sum_{j=0}^\infty \sum_{k=0}^\infty |\langle g, \psi_{\ell,j,k}^s\rangle_{H^s}|^2$$
equals the frequency-correlation expansion in terms of $\widehat{g}$, $\widehat{\psi_0}$, and
$\widehat{\psi_\ell}$ when off-residue cross-terms vanish. -/
theorem nonhomogWavelet_frame_energy_identity {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (hoff : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψ l : K → ℂ)))
    (R : ℕ) {g : SobolevFreqSpace K s} {g_fn : K → ℂ}
    (hg_ae : (g : K → ℂ) =ᵐ[localAddHaar K] g_fn)
    (hg_meas : Measurable g_fn)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → g_fn ω = 0)
    {Cg : ℝ} (hg_bdd : ∀ ω : K, ‖g_fn ω‖ ≤ Cg) :
    (∑' k : ℕ, ((‖inner ℂ g (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)‖ ^ 2 : ℝ) : ℂ)) +
      (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
        ((‖inner ℂ g (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)‖ ^ 2 : ℝ) : ℂ)) =
      (∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
          (((sobolevWeight K s ω * sobolevWeight K s (ω + cosetRep p c ζ π r) : ℝ) : ℂ)) *
          ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) +
      (∑ l : Fin L, ∑' j : ℕ,
        ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
          ∑ r ∈ Finset.range ((p ^ c) ^ R),
            ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
              (((sobolevWeight K s ω * sobolevWeight K s (ω + cosetRep p c ζ π r) : ℝ) : ℂ)) *
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
              ∂(localAddHaar K)) := by
  let g_dual_fn : K → ℂ := fun ω ↦ ((sobolevWeight K s ω : ℝ) : ℂ) * g_fn ω
  have hg_dual_fn_meas : Measurable g_dual_fn :=
    (Complex.continuous_ofReal.measurable.comp (sobolevWeight_measurable s)).mul hg_meas
  have hg_dual_fn_supp : ∀ ω, ω ∉ valuationBall K (-(R : ℤ)) → g_dual_fn ω = 0 := fun ω hω ↦ by
    simp [g_dual_fn, hg_supp ω hω]
  let W : ℝ := max 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ s)
  have hg_dual_fn_bdd : ∀ ω, ‖g_dual_fn ω‖ ≤ W * max 0 Cg := by
    intro ω
    by_cases hball : ω ∈ valuationBall K (-(R : ℤ))
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos s ω).le]
      rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
      have habs_le : (normalizedAbsoluteValue K ω : ℝ) ≤ (p ^ c : ℝ) ^ R := by
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
          mem_smul_set] at hball
        rcases hball with ⟨z, hz, rfl⟩
        have hpi_neg : ((π ^ (-(R : ℤ)) : Kˣ) : K) = ((ϖ : K) ^ R)⁻¹ := by
          rw [zpow_neg, Units.val_inv_eq_inv_val, zpow_natCast, Units.val_pow_eq_pow_val, hϖ_eq]
        change (normalizedAbsoluteValue K (((π ^ (-(R : ℤ)) : Kˣ) : K) * z) : ℝ) ≤
          (p ^ c : ℝ) ^ R
        rw [hpi_neg, map_mul, map_inv₀, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
        have hz_le : (normalizedAbsoluteValue K z : ℝ) ≤ 1 := by
          exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one z).mp hz
        push_cast; rw [inv_pow, inv_inv]
        exact (mul_le_mul_of_nonneg_left hz_le (by positivity)).trans_eq (mul_one _)
      have hw_le : sobolevWeight K s ω ≤ W := by
        have h1 : 1 ≤ 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (normalizedAbsoluteValue K ω : ℝ)]
        have h2 : 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 ≤ 1 + ((p ^ c : ℝ) ^ R) ^ 2 := by
          have ha0 : 0 ≤ (normalizedAbsoluteValue K ω : ℝ) :=
            Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)
          have hqR0 : 0 ≤ (p ^ c : ℝ) ^ R := by positivity
          nlinarith [mul_nonneg (sub_nonneg.mpr habs_le) (add_nonneg hqR0 ha0)]
        by_cases hs : 0 ≤ s
        · exact (Real.rpow_le_rpow (by positivity) h2 hs).trans (le_max_right 1 _)
        · push Not at hs
          exact (Real.rpow_le_rpow_of_nonpos (by positivity) h1 hs.le).trans
            (by rw [Real.one_rpow]; exact le_max_left 1 _)
      exact mul_le_mul hw_le ((hg_bdd ω).trans (le_max_right 0 Cg))
        (norm_nonneg _) (le_trans zero_le_one (le_max_left 1 _))
    · rw [hg_dual_fn_supp ω hball, norm_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_left 1 _)) (le_max_left 0 Cg)
  have hcoarse_sum :
      (∑' k : ℕ, ((‖inner ℂ g (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
          (((sobolevWeight K s ω * sobolevWeight K s (ω + cosetRep p c ζ π r) : ℝ) : ℂ)) *
          ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K) := by
    let h₁ : K → ℂ := fun ω ↦ (ψ₀ : K → ℂ) ω * star (g_dual_fn ω)
    have hh₁_supp : ∀ ω, ω ∉ valuationBall K (-(R : ℤ)) → h₁ ω = 0 := fun ω hω ↦ by
      simp [h₁, hg_dual_fn_supp ω hω]
    have hcorr := periodized_correlation_identity hζ hπ R hh₁_supp hh₁_supp
      (memLp_mul_bounded_translate_integer hζ hπ ψ₀ hg_dual_fn_meas hg_dual_fn_bdd)
      (memLp_mul_bounded_translate_integer hζ hπ ψ₀ hg_dual_fn_meas hg_dual_fn_bdd)
    have hterm : (fun k : ℕ ↦
        (∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) *
        star (∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K))) =
        fun k : ℕ ↦ ((‖inner ℂ g (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)‖ ^ 2 : ℝ) : ℂ) := by
      ext k
      have h1 : star (inner ℂ (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g) =
          ∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K) := by
        rw [inner_sobolevFreqSpace_eq, Complex.star_def, ← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [nonhomogCoarseAtomFreq_coeFn hζ hπ s ψ₀ k, hg_ae] with ω hψ hgω
        rw [hψ, hgω]
        simp only [h₁, g_dual_fn, map_mul, Complex.star_def, starRingEnd_self_apply,
          Complex.conj_ofReal]
        ring
      rw [← h1, mul_comm, Complex.star_def, starRingEnd_self_apply, RCLike.mul_conj,
        norm_inner_symm]
      push_cast; rfl
    rw [hterm] at hcorr
    rw [hcorr.tsum_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [h₁, g_dual_fn]
    rw [star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [hcoarse_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  ext j
  let u_pos : Kˣ := π ^ (j : ℤ)
  let u_neg : Kˣ := π ^ (-(j : ℤ))
  have hu_cancel2 : ∀ ω : K, (u_pos : K) * ((u_neg : K) * ω) = ω := fun ω ↦ by
    dsimp [u_neg, u_pos]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  let h₁ : K → ℂ := fun η ↦ (Ψ l : K → ℂ) η * star (g_dual_fn ((u_pos : K) * η))
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  have hcard : Nat.card 𝓀[K] = p ^ c := hζ.1
  have habs_pos : (normalizedAbsoluteValue K (u_pos : K) : ℝ) = ((p ^ c : ℝ)⁻¹) ^ j := by
    have hu_eq : (u_pos : K) = (ϖ : K) ^ j := by simp [u_pos, zpow_natCast, hϖ_eq]
    rw [hu_eq, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hcard]
    push_cast; rfl
  have hball_scale : ∀ η : K, η ∉ valuationBall K (-((R + j : ℕ) : ℤ)) →
      (u_pos : K) * η ∉ valuationBall K (-(R : ℤ)) := by
    intro η hη hmem
    apply hη
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
      mem_smul_set] at hmem
    rcases hmem with ⟨z, hz, hzeq⟩
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-((R + j : ℕ) : ℤ)),
      mem_smul_set]
    refine ⟨z, hz, ?_⟩
    change ((π ^ (-(R : ℤ)) : Kˣ) : K) * z = (u_pos : K) * η at hzeq
    have hmul := congrArg ((u_neg : K) * ·) hzeq
    rw [← mul_assoc (u_neg : K) (u_pos : K), show (u_neg : K) * (u_pos : K) = 1 by
      dsimp [u_neg, u_pos]
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one],
      one_mul] at hmul
    change ((π ^ (-((R + j : ℕ) : ℤ)) : Kˣ) : K) * z = η
    rw [← hmul, ← mul_assoc]
    dsimp [u_neg]
    rw [← Units.val_mul, ← zpow_add]
    have hexp : (-((R : ℤ) + (j : ℤ))) = -(j : ℤ) + -(R : ℤ) := by ring
    rw [hexp]
  have hh₁_supp : ∀ η, η ∉ valuationBall K (-((R + j : ℕ) : ℤ)) → h₁ η = 0 := fun η hη ↦ by
    simp [h₁, hg_dual_fn_supp _ (hball_scale η hη)]
  have hh₁_memLp : ∀ m : ℕ, MemLp (fun η ↦ h₁ (η + cosetRep p c ζ π m)) 2 (integerAddHaar K) :=
    memLp_mul_bounded_translate_integer hζ hπ (Ψ l)
      (hg_dual_fn_meas.comp (measurable_const.mul measurable_id)) (fun η ↦ hg_dual_fn_bdd _)
  have hcorr := periodized_correlation_identity hζ hπ (R + j) hh₁_supp hh₁_supp hh₁_memLp hh₁_memLp
  have hcov (F : K → ℂ) :
      (∫ ω, F ((u_neg : K) * ω) ∂(localAddHaar K)) =
        (((p ^ c : ℝ)⁻¹) ^ j : ℂ) * ∫ η, F η ∂(localAddHaar K) := by
    have hemb : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_neg : K) (Units.ne_zero u_neg)).measurableEmbedding
    rw [← hemb.integral_map, map_mulLeft_units_zpow_haar hζ hπ j, integral_smul_measure]
    simp [ENNReal.toReal_pow, ENNReal.toReal_inv, Complex.real_smul]
  have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
  have hterm : (fun k : ℕ ↦
      ((‖inner ℂ g (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)‖ ^ 2 : ℝ) : ℂ)) =
      fun k : ℕ ↦
        ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ)) *
          ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
           star (∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
             ∂(localAddHaar K))) := by
    ext k
    have h1 : star (inner ℂ (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g) =
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) * ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) := by
      rw [inner_sobolevFreqSpace_eq, Complex.star_def, ← integral_conj]
      have hae : (fun ω : K ↦ (starRingEnd ℂ) ((g : K → ℂ) ω *
          (starRingEnd ℂ) ((nonhomogFineAtomFreq hζ hπ s (Ψ l) j k : K → ℂ) ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ))) =ᵐ[localAddHaar K]
          fun ω ↦ ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            ((fun η ↦ h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η))
              ((u_neg : K) * ω)) := by
        filter_upwards [nonhomogFineAtomFreq_coeFn hζ hπ s (Ψ l) j k, hg_ae] with ω hψ hgω
        rw [hψ, hgω]
        simp only [h₁, g_dual_fn, map_mul, Complex.star_def, starRingEnd_self_apply,
          Complex.conj_ofReal, hu_cancel2]
        dsimp only [u_neg]; ring
      rw [integral_congr_ae hae, integral_const_mul,
        hcov (fun η ↦ h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η))]
      rfl
    have hsc2 : ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
        (((p ^ c : ℝ)⁻¹) ^ j : ℂ) =
        ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hqinv : (((p ^ c : ℝ)⁻¹) ^ j) = (p ^ c : ℝ) ^ (-(j : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq_pos.le]
      rw [hqinv, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 1; ring
    have hreal_star : star ((((p ^ c : ℝ)⁻¹) ^ j : ℂ)) = (((p ^ c : ℝ)⁻¹) ^ j : ℂ) := by
      norm_cast; simp
    calc ((‖inner ℂ g (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)‖ ^ 2 : ℝ) : ℂ)
      _ = ((‖inner ℂ (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g‖ ^ 2 : ℝ) : ℂ) := by
          rw [norm_inner_symm]
      _ = star (inner ℂ (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g) *
            star (star (inner ℂ (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g)) := by
          rw [mul_comm, Complex.star_def, starRingEnd_self_apply, RCLike.mul_conj]
          push_cast; rfl
      _ = ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
              ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
            star (((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
              ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
                ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
                  ∂(localAddHaar K))) := by rw [h1]
      _ = (((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            (((p ^ c : ℝ)⁻¹) ^ j : ℂ)) *
          (star ((((p ^ c : ℝ)⁻¹) ^ j : ℂ)) *
          ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
           star (∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
             ∂(localAddHaar K)))) := by
          rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      _ = _ := by rw [hsc2, hreal_star]; ring
  rw [hterm]
  have hscaled := hcorr.mul_left
    ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
      ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ))
  rw [hscaled.tsum_eq]
  have hterm_k (k : ℕ) :
      ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
        ∫ η, h₁ η * star (h₁ (η + cosetRep p c ζ π k)) ∂(localAddHaar K)) =
      ∫ ω, star (g_fn ω) * g_fn (ω + (u_pos : K) * cosetRep p c ζ π k) *
        (((sobolevWeight K s ω * sobolevWeight K s (ω + (u_pos : K) * cosetRep p c ζ π k) : ℝ) :
          ℂ)) *
        (Ψ l : K → ℂ) ((u_neg : K) * ω) *
        star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π k)) ∂(localAddHaar K) := by
    rw [← hcov]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [h₁, g_dual_fn]
    simp only [star_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      mul_add, hu_cancel2]
    push_cast; ring
  have hmul_assoc :
      ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
        ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ)) *
      (∑ k ∈ Finset.range ((p ^ c) ^ (R + j)),
        ∫ η, h₁ η * star (h₁ (η + cosetRep p c ζ π k)) ∂(localAddHaar K)) =
      ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
      (∑ k ∈ Finset.range ((p ^ c) ^ (R + j)),
        ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          ∫ η, h₁ η * star (h₁ (η + cosetRep p c ζ π k)) ∂(localAddHaar K))) := by
    rw [← Finset.mul_sum]; ring
  rw [hmul_assoc]
  congr 1
  refine (Finset.sum_congr rfl fun k _ ↦ hterm_k k).trans ?_
  have hpow_split : (p ^ c) ^ (R + j) = (p ^ c) ^ R * (p ^ c) ^ j := pow_add _ R j
  have hbij :
      (∑ x ∈ Finset.range ((p ^ c) ^ R) ×ˢ Finset.range ((p ^ c) ^ j),
        ∫ ω, star (g_fn ω) *
          g_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * x.1 + x.2)) *
          (((sobolevWeight K s ω *
            sobolevWeight K s (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * x.1 + x.2)) :
              ℝ) : ℂ)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * x.1 + x.2)))
          ∂(localAddHaar K)) =
      ∑ k ∈ Finset.range ((p ^ c) ^ R * (p ^ c) ^ j),
        ∫ ω, star (g_fn ω) * g_fn (ω + (u_pos : K) * cosetRep p c ζ π k) *
          (((sobolevWeight K s ω *
            sobolevWeight K s (ω + (u_pos : K) * cosetRep p c ζ π k) : ℝ) : ℂ)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π k)) ∂(localAddHaar K) := by
    have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
    refine Finset.sum_bij (fun x _ ↦ (p ^ c) ^ j * x.1 + x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      rw [Finset.mem_range]; nlinarith
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
      ext
      · have h1 := congrArg (· / (p ^ c) ^ j) heq
        simp only [Nat.mul_add_div hqj_pos, Nat.div_eq_of_lt hx₁.2, Nat.div_eq_of_lt hx₂.2,
          add_zero] at h1
        exact h1
      · have h2 := congrArg (· % (p ^ c) ^ j) heq
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hx₁.2, Nat.mod_eq_of_lt hx₂.2] at h2
        exact h2
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(k / (p ^ c) ^ j, k % (p ^ c) ^ j), ?_, Nat.div_add_mod k ((p ^ c) ^ j)⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨(Nat.div_lt_iff_lt_mul hqj_pos).mpr hk, Nat.mod_lt k hqj_pos⟩
    · intro _ _; rfl
  rw [hpow_split, ← hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsplit_s :
      (∑ s_idx ∈ Finset.range ((p ^ c) ^ j),
        ∫ ω, star (g_fn ω) *
          g_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) *
          (((sobolevWeight K s ω *
            sobolevWeight K s (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) :
              ℝ) : ℂ)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)))
          ∂(localAddHaar K)) =
      (∫ ω, star (g_fn ω) *
        g_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + 0)) *
        (((sobolevWeight K s ω *
          sobolevWeight K s (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + 0)) :
            ℝ) : ℂ)) *
        (Ψ l : K → ℂ) ((u_neg : K) * ω) *
        star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + 0)))
        ∂(localAddHaar K)) +
      ∑ s_idx ∈ Finset.Ico 1 ((p ^ c) ^ j),
        ∫ ω, star (g_fn ω) *
          g_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) *
          (((sobolevWeight K s ω *
            sobolevWeight K s (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) :
              ℝ) : ℂ)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)))
          ∂(localAddHaar K) := by
    have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hqj_pos]
    simp
  rw [hsplit_s]
  have hoff_zero :
      (∑ s_idx ∈ Finset.Ico 1 ((p ^ c) ^ j),
        ∫ ω, star (g_fn ω) *
          g_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) *
          (((sobolevWeight K s ω *
            sobolevWeight K s (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) :
              ℝ) : ℂ)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)))
          ∂(localAddHaar K)) = 0 := by
    refine Finset.sum_eq_zero fun s_idx hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      push Not at hj0
      have hj_eq : j = 0 := by omega
      subst hj_eq; simp at hs; omega
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hoff l j hj_pos r s_idx hs.1 hs.2] with ω hω
    have harg : (u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx) =
        (u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s_idx := by
      rw [mul_comm ((p ^ c) ^ j) r, cosetRep_mul_pow_add p c hc ζ π r j s_idx hs.2]
      dsimp [u_neg]; ring
    rw [harg]
    calc star (g_fn ω) *
          g_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) *
          (((sobolevWeight K s ω *
            sobolevWeight K s (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) :
              ℝ) : ℂ)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψ l : K → ℂ) ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s_idx))
      _ = star (g_fn ω) *
            g_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) *
            (((sobolevWeight K s ω *
              sobolevWeight K s (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) :
                ℝ) : ℂ)) *
            ((Ψ l : K → ℂ) ((u_neg : K) * ω) *
              star ((Ψ l : K → ℂ)
                ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s_idx))) := by ring
      _ = 0 := by rw [hω, mul_zero]
  rw [hoff_zero, add_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [add_zero]
  have h1 : (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r) = cosetRep p c ζ π r :=
    cosetRep_mul_pow_eq (hc := hc) ζ π j r
  have h2 : (u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r) =
      (u_neg : K) * (ω + cosetRep p c ζ π r) := by
    have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
    have hmul := cosetRep_mul_pow_add p c hc ζ π r j 0 hqj_pos
    rw [add_zero, cosetRep_zero, add_zero] at hmul
    rw [mul_comm ((p ^ c) ^ j) r, hmul]; dsimp [u_neg]; ring
  rw [h1, h2]

end WaveletIdentities

end Papers.arxiv_2110_11243
