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

public import Papers.arxiv_2110_11243.SobolevBiframeKernel

/-!
# Characterization of Nonhomogeneous Wavelet Bi-frames in Reducing Subspaces

This module formalizes the main characterization theorem (Theorem 3.3, `t 3.1`, eq. `3.12`) from
Section 3 of M. Y. Bhat, *Characterization of Nonhomogeneous Wavelet Bi-frames for Reducing
Subspaces of Sobolev Spaces over Local Fields of Prime Characteristics* (`arXiv:2110.11243`):

* `Papers.arxiv_2110_11243.nonhomogWaveletBiframe_necessity`: necessity of the frequency-domain
  kernel identity `(3.12)` for any nonhomogeneous wavelet bi-frame
  $(X^s(\psi_0; \Psi), X^{-s}(\tilde{\psi}_0; \tilde{\Psi}))$ on
  $(FH^s(\Omega), FH^{-s}(\Omega))$.
* `Papers.arxiv_2110_11243.nonhomogWaveletBiframe_of_kernel`: sufficiency of `(3.12)` for Bessel
  sequences.
* `Papers.arxiv_2110_11243.nonhomogWaveletBiframe_iff_on_reducingSubspace`: full two-sided
  characterization on $(FH^s(\Omega), FH^{-s}(\Omega))$.
* `Papers.arxiv_2110_11243.nonhomogWaveletBiframe_full_space_iff`: specialization to the full
  Sobolev pair $(H^s(K), H^{-s}(K))$ ($\Omega = K$).

## Source correspondence

* `main.tex` (Section 3, lines 351–401):
  - Theorem 3.3 (`t 3.1`, eq. `3.12`, lines 352–401): `nonhomogWaveletBiframe_necessity`,
    `nonhomogWaveletBiframe_of_kernel`, `nonhomogWaveletBiframe_iff_on_reducingSubspace`,
    `nonhomogWaveletBiframe_full_space_iff`.

## Formalization notes

* `main.tex` writes $\widehat{\psi_\ell}(\mathfrak{p}^{-j}\omega)$ (contractive dilation), which is
  a sign typo for the expansive frequency-domain dilation
  $\widehat{\psi_\ell}(\mathfrak{p}^j\omega)$ matching the spatial dilation
  $\mathfrak{p}^{-j}x$ (see `SobolevWaveletBiframe`); here the expansive dilation
  $\mathfrak{p}^j\omega$ is used throughout, yielding full validity for arbitrary
  $s \in \mathbb{R}$ without artificial cross-term hypotheses.
* Line 355 of `main.tex` omits the `+` sign between
  $\widehat{\psi_0}(\cdot)\overline{\widehat{\tilde{\psi}_0}(\cdot+u(k))}$ and $\sum_{\ell=1}^L$,
  writes a single upper limit $\kappa(k)$ (explicitly `cosetOrder p c k` for $k \ge 1$) without
  separating $k = 0$ ($\sum_{j=0}^\infty$) from $k \ge 1$, and states necessity for $k \ge 1$ a.e.
  on $\Omega$ rather than a.e. on $\Omega \cap (\Omega - u(k))$.
-/

public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section BiframeTheorem

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

private lemma measurableSet_valuationBall_neg
    {π : Kˣ} (hπ : IsUniformizer K π) (R : ℕ) :
    MeasurableSet (valuationBall K (-(R : ℤ))) := by
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
  exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
private lemma cosetCell_sub_mem_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (M m : ℕ) {ω₁ ω₂ : K} (hω₁ : ω₁ ∈ cosetCell hζ hπ M m)
    (hω₂ : ω₂ ∈ cosetCell hζ hπ M m) :
    ω₂ - ω₁ ∈ (𝒪[K] : Set K) := by
  rw [cosetCell_def, Set.mem_vadd_set] at hω₁ hω₂
  rcases hω₁ with ⟨y₁, hy₁, hy₁_eq⟩
  rcases hω₂ with ⟨y₂, hy₂, hy₂_eq⟩
  rw [Set.mem_smul_set] at hy₁ hy₂
  rcases hy₁ with ⟨z₁, hz₁, rfl⟩
  rcases hy₂ with ⟨z₂, hz₂, rfl⟩
  rw [vadd_eq_add, smul_eq_mul] at hy₁_eq hy₂_eq
  have hpiM_mem : ((π ^ (M : ℤ) : Kˣ) : K) ∈ (𝒪[K] : Set K) := by
    change ((π ^ (M : ℤ) : Kˣ) : K) ∈ 𝒪[K]
    rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
    rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
    have hval_eq : ((π ^ (M : ℤ) : Kˣ) : K) = (ϖ : K) ^ M := by simp [zpow_natCast, hϖ_eq]
    rw [hval_eq, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
    have hq_ge1 : (1 : ℚ≥0) ≤ ((p ^ c : ℕ) : ℚ≥0) := by
      exact_mod_cast Nat.one_le_pow c p (Fact.out : p.Prime).pos
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq_ge1)
  have hdiff : ω₂ - ω₁ = ((π ^ (M : ℤ) : Kˣ) : K) * (z₂ - z₁) := by
    rw [← hy₂_eq, ← hy₁_eq]; ring
  rw [hdiff]
  exact mul_mem hpiM_mem (sub_mem hz₂ hz₁)

omit [CharP K p] in
private lemma integrableOn_coarse_prod {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {R r : ℕ} (hr : r < (p ^ c) ^ R) {S : Set K} (hS_meas : MeasurableSet S)
    (hS_ball : S ⊆ valuationBall K (-(R : ℤ))) :
    IntegrableOn (fun ω : K ↦ (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
      S (localAddHaar K) := by
  let W_neg : ℝ := max 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ (-s))
  let W_pos : ℝ := max 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ s)
  have h1 : Integrable (fun ω : K ↦ ‖(ψ₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω)
      (localAddHaar K) := integrable_sq_mul_sobolevWeight ψ₀
  have h2_base : Integrable (fun η : K ↦ ‖(ψtilde₀ : K → ℂ) η‖ ^ 2 * sobolevWeight K (-s) η)
      (localAddHaar K) := integrable_sq_mul_sobolevWeight ψtilde₀
  have h2 : Integrable (fun ω : K ↦ ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2 *
      sobolevWeight K (-s) (ω + cosetRep p c ζ π r)) (localAddHaar K) := by
    have hemb : MeasurableEmbedding (fun ω : K ↦ ω + cosetRep p c ζ π r) :=
      (Homeomorph.addRight (cosetRep p c ζ π r)).measurableEmbedding
    change Integrable ((fun η : K ↦ ‖(ψtilde₀ : K → ℂ) η‖ ^ 2 * sobolevWeight K (-s) η) ∘
      fun ω : K ↦ ω + cosetRep p c ζ π r) (localAddHaar K)
    rw [← hemb.integrable_map_iff, map_add_right_eq_self]
    exact h2_base
  have hdom := ((h1.mul_const W_neg).add (h2.mul_const W_pos)).div_const 2
  refine hdom.integrableOn.mono'
    (((Lp.stronglyMeasurable ψ₀).measurable.mul
      (continuous_star.measurable.comp ((Lp.stronglyMeasurable ψtilde₀).measurable.comp
        (measurable_id.add measurable_const)))).aestronglyMeasurable.restrict)
    ((ae_restrict_mem hS_meas).mono fun ω hω ↦ ?_)
  rw [norm_mul, norm_star]
  have hw1 : 1 ≤ sobolevWeight K s ω * W_neg := by
    have hinv : sobolevWeight K s ω * sobolevWeight K (-s) ω = 1 := sobolevWeight_mul_neg s ω
    have hle : sobolevWeight K (-s) ω ≤ W_neg :=
      sobolevWeight_le_on_valuationBall hζ hπ (-s) R (hS_ball hω)
    nlinarith [sobolevWeight_pos s ω]
  have hw2 : 1 ≤ sobolevWeight K (-s) (ω + cosetRep p c ζ π r) * W_pos := by
    have hinv : sobolevWeight K (-s) (ω + cosetRep p c ζ π r) *
        sobolevWeight K s (ω + cosetRep p c ζ π r) = 1 := by
      rw [mul_comm]; exact sobolevWeight_mul_neg s (ω + cosetRep p c ζ π r)
    have hle : sobolevWeight K s (ω + cosetRep p c ζ π r) ≤ W_pos :=
      sobolevWeight_le_on_valuationBall hζ hπ s R
        (add_cosetRep_mem_valuationBall hζ hπ hr (hS_ball hω))
    nlinarith [sobolevWeight_pos (-s) (ω + cosetRep p c ζ π r)]
  have hsq1 : ‖(ψ₀ : K → ℂ) ω‖ ^ 2 ≤ ‖(ψ₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω * W_neg := by
    nlinarith [sq_nonneg ‖(ψ₀ : K → ℂ) ω‖]
  have hsq2 : ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2 ≤
      ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2 *
        sobolevWeight K (-s) (ω + cosetRep p c ζ π r) * W_pos := by
    nlinarith [sq_nonneg ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖]
  have hab : ‖(ψ₀ : K → ℂ) ω‖ * ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ≤
      (‖(ψ₀ : K → ℂ) ω‖ ^ 2 + ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2) / 2 := by
    linarith [two_mul_le_add_sq ‖(ψ₀ : K → ℂ) ω‖ ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖]
  dsimp only [Pi.add_apply]
  linarith

/-- Necessity of the frequency-domain bi-frame kernel identity `(3.12)` (Theorem 3.3, `t 3.1`,
lines 352–401) for any nonhomogeneous wavelet bi-frame
$(X^s(\psi_0; \Psi), X^{-s}(\tilde{\psi}_0; \tilde{\Psi}))$ on
$(FH^s(\Omega), FH^{-s}(\Omega))$. -/
theorem nonhomogWaveletBiframe_necessity {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B₁ B₂ : ℝ}
    (hbiframe : IsNonhomogWaveletBiframe hζ hπ s ψ₀ ψtilde₀ Ψ Ψtilde Ω B₁ B₂) :
    IsNonhomogWaveletBiframeKernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde Ω := by
  rcases hbiframe with ⟨hbess₁, hbess₂, hreconst⟩
  have hq_gt : (1 : ℝ) < (p ^ c : ℝ) := by
    exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hs_zero :
      ∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω →
        (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
          (∑ l : Fin L, ∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) = 1 := by
    have hball_R (R : ℕ) :
        ∀ᵐ ω ∂(localAddHaar K),
          ω ∈ valuationBall K (-(R : ℤ)) →
          ω ∈ Ω →
          (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
            (∑ l : Fin L, ∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) = 1 := by
      have hpos_qR : 0 < (p ^ c) ^ R := pow_pos (pow_pos (Fact.out : p.Prime).pos c) R
      have hball_meas := measurableSet_valuationBall_neg hπ R
      let S₀ : Set K := Ω ∩ valuationBall K (-(R : ℤ))
      have hS0_meas : MeasurableSet S₀ := hΩ.inter hball_meas
      have hS0_eq :
          S₀ = Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π 0) ⁻¹' Ω) ∩ valuationBall K (-(R : ℤ)) := by
        ext ω; simp [S₀, cosetRep_zero]
      let ker : K → ℂ := fun ω ↦
        (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
          (∑ l : Fin L, ∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) - 1
      let Φ : K → ℂ := S₀.indicator ker
      have hcoarse_int :
          IntegrableOn (fun ω : K ↦ (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω))
            S₀ (localAddHaar K) := by
        simpa [cosetRep_zero, add_zero] using
          integrableOn_coarse_prod hζ hπ ψ₀ ψtilde₀ hpos_qR hS0_meas (fun _ hω ↦ hω.2)
      have hfine_int :
          IntegrableOn (fun ω : K ↦ ∑ l : Fin L, ∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
            S₀ (localAddHaar K) := by
        refine Finset.induction_on (Finset.univ : Finset (Fin L)) (by simp) fun a s ha ih ↦ ?_
        have h1 := (fineKernel_hasSum_setIntegral hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
          hΩ hbess₁ hbess₂ hpos_qR a).1
        rw [← hS0_eq] at h1
        refine (h1.add ih).congr_fun (fun ω _ ↦ ?_) hS0_meas
        simp only [Finset.sum_insert ha, Pi.add_apply, cosetRep_zero, add_zero]
      have hconst_int : IntegrableOn (fun _ : K ↦ (1 : ℂ)) S₀ (localAddHaar K) :=
        integrableOn_const (hs := ((measure_mono (fun (_ : K) (hω : _ ∈ S₀) ↦ hω.2)).trans_lt
          (isCompact_valuationBall_neg hπ R).measure_lt_top).ne)
      have hker_int : IntegrableOn ker S₀ (localAddHaar K) :=
        (hcoarse_int.add hfine_int).sub hconst_int
      have hΦ_int : IntegrableOn Φ (valuationBall K (-(R : ℤ))) (localAddHaar K) :=
        (hker_int.integrable_indicator hS0_meas).integrableOn
      have hΦ_cell (M m : ℕ) (_hm : m < (p ^ c) ^ (R + M)) :
          ∫ ω in cosetCell hζ hπ M m, Φ ω ∂(localAddHaar K) = 0 := by
        let E : Set K := S₀ ∩ cosetCell hζ hπ M m
        have hE_meas : MeasurableSet E := hS0_meas.inter (measurableSet_cosetCell hζ hπ M m)
        have hE_sub_S0 : E ⊆ S₀ := inter_subset_left
        have hE_sub_cell : E ⊆ cosetCell hζ hπ M m := inter_subset_right
        have hE_ball : E ⊆ valuationBall K (-(R : ℤ)) := fun _ hω ↦ hω.1.2
        have hE_Omega : E ⊆ Ω := fun _ hω ↦ hω.1.1
        let fn : K → ℂ := E.indicator (fun _ : K ↦ (1 : ℂ))
        have hg_memLp := memLp_indicator_reducingSubspace hζ hπ (s := -s) hE_meas R hE_ball
        have hf_memLp := memLp_indicator_reducingSubspace hζ hπ (s := s) hE_meas R hE_ball
        let g_el : SobolevFreqSpace K (-s) := hg_memLp.toLp fn
        let f_el : SobolevFreqSpace K s := hf_memLp.toLp fn
        have hg_ae : (g_el : K → ℂ) =ᵐ[localAddHaar K] fn :=
          (haar_absolutelyContinuous_sobolevFreqMeasure (-s)).ae_eq (MemLp.coeFn_toLp hg_memLp)
        have hf_ae : (f_el : K → ℂ) =ᵐ[localAddHaar K] fn :=
          (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq (MemLp.coeFn_toLp hf_memLp)
        have hg_sub : g_el ∈ reducingSubspace K (-s) Ω := mem_reducingSubspace_iff.mpr
          (hg_ae.mono fun ω hω hnot ↦ by
            rw [hω]; exact Set.indicator_of_notMem (fun hmem ↦ hnot (hE_Omega hmem)) _)
        have hf_sub : f_el ∈ reducingSubspace K s Ω := mem_reducingSubspace_iff.mpr
          (hf_ae.mono fun ω hω hnot ↦ by
            rw [hω]; exact Set.indicator_of_notMem (fun hmem ↦ hnot (hE_Omega hmem)) _)
        have hpair_id := nonhomogWavelet_biframe_pairing_identity_reducingSubspace hζ hπ ψ₀ Ψ
          ψtilde₀ Ψtilde hΩ hbess₁ hbess₂ R hf_ae hg_ae
          (measurable_const.indicator hE_meas) (measurable_const.indicator hE_meas)
          (fun ω hnot ↦ Set.indicator_of_notMem (fun hmem ↦ hnot (hE_Omega hmem)) _)
          (fun ω hnot ↦ Set.indicator_of_notMem (fun hmem ↦ hnot (hE_Omega hmem)) _)
          (fun ω hnot ↦ Set.indicator_of_notMem (fun hmem ↦ hnot (hE_ball hmem)) _)
          (fun ω hnot ↦ Set.indicator_of_notMem (fun hmem ↦ hnot (hE_ball hmem)) _)
          (fun ω ↦ (norm_indicator_le_norm_self (fun _ : K ↦ (1 : ℂ)) ω).trans_eq norm_one)
          (fun ω ↦ (norm_indicator_le_norm_self (fun _ : K ↦ (1 : ℂ)) ω).trans_eq norm_one)
        have hreconst_el := hreconst ⟨f_el, hf_sub⟩ ⟨g_el, hg_sub⟩
        have hprod_zero {r' : ℕ} (hr' : r' ≠ 0) (ω : K) :
            star (fn ω) * fn (ω + cosetRep p c ζ π r') = 0 := by
          by_cases hωE : ω ∈ E
          · have hnot : ω + cosetRep p c ζ π r' ∉ E := by
              intro hω'E
              have hdiff : cosetRep p c ζ π r' = (ω + cosetRep p c ζ π r') - ω := by ring
              have hint : cosetRep p c ζ π r' ∈ (𝒪[K] : Set K) := by
                rw [hdiff]
                exact cosetCell_sub_mem_integer hζ hπ M m (hE_sub_cell hωE) (hE_sub_cell hω'E)
              exact hr' ((cosetRep_mem_integer_iff hζ hπ r').mp hint)
            simp [fn, Set.indicator_of_notMem hnot]
          · simp [fn, Set.indicator_of_notMem hωE]
        have hrhs_eval :
            (∫ ω, star (fn ω) * fn ω *
                ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
                  ∑ l : Fin L, ∑' j : ℕ,
                    (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
                ∂(localAddHaar K)) +
              ∑ r' ∈ Finset.Ico 1 ((p ^ c) ^ R),
                ∫ ω, star (fn ω) * fn (ω + cosetRep p c ζ π r') *
                  ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r')) +
                    ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r' + 1),
                      (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                        star ((Ψtilde l : K → ℂ)
                          (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r'))))
                  ∂(localAddHaar K) =
            ∫ ω in E,
              ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
                ∑ l : Fin L, ∑' j : ℕ,
                  (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                    star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
              ∂(localAddHaar K) := by
          have hsum0 :
              (∑ r' ∈ Finset.Ico 1 ((p ^ c) ^ R),
                ∫ ω, star (fn ω) * fn (ω + cosetRep p c ζ π r') *
                  ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r')) +
                    ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r' + 1),
                      (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                        star ((Ψtilde l : K → ℂ)
                          (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r'))))
                  ∂(localAddHaar K)) = 0 := by
            refine Finset.sum_eq_zero fun r' hr' ↦ ?_
            have hr'_ne : r' ≠ 0 := by have := (Finset.mem_Ico.mp hr').1; omega
            simp_rw [hprod_zero hr'_ne, zero_mul, integral_zero]
          have hind0 :
              (fun ω : K ↦ star (fn ω) * fn ω *
                ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
                  ∑ l : Fin L, ∑' j : ℕ,
                    (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))) =
              E.indicator (fun ω : K ↦
                (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
                  ∑ l : Fin L, ∑' j : ℕ,
                    (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) := by
            ext ω
            by_cases hωE : ω ∈ E <;> simp [fn, hωE]
          rw [hsum0, add_zero, hind0, integral_indicator hE_meas]
        have hlhs_eval : sobolevDualityPairing f_el g_el = ∫ ω in E, (1 : ℂ) ∂(localAddHaar K) := by
          simp only [sobolevDualityPairing_apply]
          have hae_fg :
              (fun ω : K ↦ (f_el : K → ℂ) ω * star ((g_el : K → ℂ) ω)) =ᵐ[localAddHaar K]
              E.indicator (fun _ : K ↦ (1 : ℂ)) := by
            filter_upwards [hf_ae, hg_ae] with ω hfω hgω
            rw [hfω, hgω]
            by_cases hωE : ω ∈ E <;> simp [fn, hωE]
          rw [integral_congr_ae hae_fg, integral_indicator hE_meas]
        have heq_E :
            ∫ ω in E,
              ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
                ∑ l : Fin L, ∑' j : ℕ,
                  (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                    star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
              ∂(localAddHaar K) =
            ∫ ω in E, (1 : ℂ) ∂(localAddHaar K) := by
          rw [← hrhs_eval, ← hpair_id, hreconst_el, hlhs_eval]
        have hker_E_zero : ∫ ω in E, ker ω ∂(localAddHaar K) = 0 := by
          have hsub :
              (∫ ω in E, ker ω ∂(localAddHaar K)) =
              (∫ ω in E,
                ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
                  ∑ l : Fin L, ∑' j : ℕ,
                    (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
                ∂(localAddHaar K)) - ∫ _ in E, (1 : ℂ) ∂(localAddHaar K) :=
            integral_sub ((hcoarse_int.add hfine_int).mono_set hE_sub_S0)
              (hconst_int.mono_set hE_sub_S0)
          rw [hsub, heq_E, sub_self]
        dsimp only [Φ, E]
        rw [setIntegral_indicator hS0_meas, inter_comm]
        exact hker_E_zero
      have hae_Φ := ae_eq_zero_of_setIntegral_cosetCell_eq_zero hζ hπ R hΦ_int hΦ_cell
      filter_upwards [hae_Φ] with ω hω hω_ball hωΩ
      have hωS0 : ω ∈ S₀ := ⟨hωΩ, hω_ball⟩
      have hzero : Φ ω = 0 := hω hω_ball
      simp only [Φ, Set.indicator_of_mem hωS0, ker, sub_eq_zero] at hzero
      exact hzero
    filter_upwards [ae_all_iff.mpr hball_R] with ω hall hωΩ
    obtain ⟨R, hR⟩ := exists_valuationBall_neg_of_mem hζ hπ ω
    exact hall R hR hωΩ
  have hs_ge1 (r : ℕ) (hr : 1 ≤ r) :
      ∀ᵐ ω ∂(localAddHaar K),
        ω ∈ Ω ∧ ω + cosetRep p c ζ π r ∈ Ω →
        (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
          (∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) = 0 := by
    obtain ⟨R_r, hR_r⟩ := pow_unbounded_of_one_lt (r : ℝ) hq_gt
    have hball_R (R : ℕ) :
        ∀ᵐ ω ∂(localAddHaar K),
          ω ∈ valuationBall K (-((R + R_r : ℕ) : ℤ)) →
          ω ∈ Ω ∧ ω + cosetRep p c ζ π r ∈ Ω →
          (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
            (∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
              (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ)
                  (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) = 0 := by
      let R₀ := R + R_r
      have hr_lt : r < (p ^ c) ^ R₀ := by
        have hlt1 : r < (p ^ c) ^ R_r := by exact_mod_cast hR_r
        have hle2 : (p ^ c) ^ R_r ≤ (p ^ c) ^ R₀ :=
          Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos c) (Nat.le_add_left R_r R)
        exact hlt1.trans_le hle2
      have hball_meas := measurableSet_valuationBall_neg hπ R₀
      let S_r : Set K :=
        Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π r) ⁻¹' Ω) ∩ valuationBall K (-(R₀ : ℤ))
      have hSr_meas : MeasurableSet S_r :=
        (hΩ.inter ((measurable_id.add measurable_const) hΩ)).inter hball_meas
      let ker : K → ℂ := fun ω ↦
        (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
          (∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
      let Φ : K → ℂ := S_r.indicator ker
      have hcoarse_int :
          IntegrableOn
            (fun ω : K ↦ (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
            S_r (localAddHaar K) :=
        integrableOn_coarse_prod hζ hπ ψ₀ ψtilde₀ hr_lt hSr_meas (fun _ hω ↦ hω.2)
      have hfine_int :
          IntegrableOn (fun ω : K ↦
            ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
              (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ)
                  (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
            S_r (localAddHaar K) := by
        rw [← integrable_indicator_iff hSr_meas]
        have hsingle (l : Fin L) (j : ℕ) :
            Integrable (fun ω : K ↦ S_r.indicator (fun _ : K ↦ (1 : ℂ)) ω *
              ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ)
                  (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
              (localAddHaar K) :=
          integrable_weighted_dilated_prod hζ hπ (Ψ l) (Ψtilde l) hr_lt j
            (measurable_const.indicator hSr_meas)
            (fun ω hnot ↦ Set.indicator_of_notMem (s := S_r)
              (fun hmem ↦ hnot hmem.2) (fun _ : K ↦ (1 : ℂ)))
            (Cw := 1) (fun ω ↦ (norm_indicator_le_norm_self _ ω).trans_eq norm_one)
        refine (integrable_finsetSum (Finset.univ : Finset (Fin L)) fun l _ ↦
          integrable_finsetSum (Finset.range (cosetOrder p c r + 1)) fun j _ ↦
            hsingle l j).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hmem : ω ∈ S_r
        · simp [Set.indicator_of_mem hmem]
        · simp [Set.indicator_of_notMem hmem]
      have hker_int : IntegrableOn ker S_r (localAddHaar K) := hcoarse_int.add hfine_int
      have hΦ_int : IntegrableOn Φ (valuationBall K (-(R₀ : ℤ))) (localAddHaar K) :=
        (hker_int.integrable_indicator hSr_meas).integrableOn
      have hΦ_cell (M m : ℕ) (_hm : m < (p ^ c) ^ (R₀ + M)) :
          ∫ ω in cosetCell hζ hπ M m, Φ ω ∂(localAddHaar K) = 0 := by
        let E : Set K := S_r ∩ cosetCell hζ hπ M m
        have hE_meas : MeasurableSet E := hSr_meas.inter (measurableSet_cosetCell hζ hπ M m)
        have hE_sub_cell : E ⊆ cosetCell hζ hπ M m := inter_subset_right
        have hE_ball : E ⊆ valuationBall K (-(R₀ : ℤ)) := fun _ hω ↦ hω.1.2
        have hE_Omega : E ⊆ Ω := fun _ hω ↦ hω.1.1.1
        have hE_shift_meas : MeasurableSet ((fun ω : K ↦ ω + cosetRep p c ζ π r) '' E) :=
          (Homeomorph.addRight (cosetRep p c ζ π r)).measurableEmbedding.measurableSet_image.mpr
            hE_meas
        have hE_shift_ball :
            ((fun ω : K ↦ ω + cosetRep p c ζ π r) '' E) ⊆ valuationBall K (-(R₀ : ℤ)) := by
          rintro _ ⟨ω, hω, rfl⟩
          exact add_cosetRep_mem_valuationBall hζ hπ hr_lt hω.1.2
        have hE_shift_Omega : ((fun ω : K ↦ ω + cosetRep p c ζ π r) '' E) ⊆ Ω := by
          rintro _ ⟨ω, hω, rfl⟩
          exact hω.1.1.2
        let g_fn : K → ℂ := E.indicator (fun _ : K ↦ (1 : ℂ))
        let f_fn : K → ℂ := ((fun ω : K ↦ ω + cosetRep p c ζ π r) '' E).indicator
          (fun _ : K ↦ (1 : ℂ))
        have hg_memLp := memLp_indicator_reducingSubspace hζ hπ (s := -s) hE_meas R₀ hE_ball
        have hf_memLp := memLp_indicator_reducingSubspace hζ hπ (s := s)
          hE_shift_meas R₀ hE_shift_ball
        let g_el : SobolevFreqSpace K (-s) := hg_memLp.toLp g_fn
        let f_el : SobolevFreqSpace K s := hf_memLp.toLp f_fn
        have hg_ae : (g_el : K → ℂ) =ᵐ[localAddHaar K] g_fn :=
          (haar_absolutelyContinuous_sobolevFreqMeasure (-s)).ae_eq (MemLp.coeFn_toLp hg_memLp)
        have hf_ae : (f_el : K → ℂ) =ᵐ[localAddHaar K] f_fn :=
          (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq (MemLp.coeFn_toLp hf_memLp)
        have hg_sub : g_el ∈ reducingSubspace K (-s) Ω := mem_reducingSubspace_iff.mpr
          (hg_ae.mono fun ω hω hnot ↦ by
            rw [hω]; exact Set.indicator_of_notMem (fun hmem ↦ hnot (hE_Omega hmem)) _)
        have hf_sub : f_el ∈ reducingSubspace K s Ω := mem_reducingSubspace_iff.mpr
          (hf_ae.mono fun ω hω hnot ↦ by
            rw [hω]; exact Set.indicator_of_notMem (fun hmem ↦ hnot (hE_shift_Omega hmem)) _)
        have hpair_id := nonhomogWavelet_biframe_pairing_identity_reducingSubspace hζ hπ ψ₀ Ψ
          ψtilde₀ Ψtilde hΩ hbess₁ hbess₂ R₀ hf_ae hg_ae
          (measurable_const.indicator hE_shift_meas) (measurable_const.indicator hE_meas)
          (fun ω hnot ↦ Set.indicator_of_notMem (fun hmem ↦ hnot (hE_shift_Omega hmem)) _)
          (fun ω hnot ↦ Set.indicator_of_notMem (fun hmem ↦ hnot (hE_Omega hmem)) _)
          (fun ω hnot ↦ Set.indicator_of_notMem (fun hmem ↦ hnot (hE_shift_ball hmem)) _)
          (fun ω hnot ↦ Set.indicator_of_notMem (fun hmem ↦ hnot (hE_ball hmem)) _)
          (fun ω ↦ (norm_indicator_le_norm_self (fun _ : K ↦ (1 : ℂ)) ω).trans_eq norm_one)
          (fun ω ↦ (norm_indicator_le_norm_self (fun _ : K ↦ (1 : ℂ)) ω).trans_eq norm_one)
        have hreconst_el := hreconst ⟨f_el, hf_sub⟩ ⟨g_el, hg_sub⟩
        have hprod_eq (r' : ℕ) (ω : K) :
            star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r') =
              if r' = r then E.indicator (fun _ : K ↦ (1 : ℂ)) ω else 0 := by
          split_ifs with hr'
          · subst r'
            by_cases hωE : ω ∈ E
            · have hshift_mem : ω + cosetRep p c ζ π r ∈
                  (fun x : K ↦ x + cosetRep p c ζ π r) '' E := ⟨ω, hωE, rfl⟩
              dsimp only [g_fn, f_fn]
              rw [Set.indicator_of_mem hωE, Set.indicator_of_mem hshift_mem]
              simp
            · simp [g_fn, Set.indicator_of_notMem hωE]
          · by_cases hωE : ω ∈ E
            · have hnot_shift : ω + cosetRep p c ζ π r' ∉
                  (fun x : K ↦ x + cosetRep p c ζ π r) '' E := by
                rintro ⟨ω', hω'E, heq⟩
                have hdiff_coset :
                    cosetRep p c ζ π r' - cosetRep p c ζ π r = ω' - ω := by
                  calc cosetRep p c ζ π r' - cosetRep p c ζ π r
                    _ = (ω + cosetRep p c ζ π r') - (ω' + cosetRep p c ζ π r) + (ω' - ω) := by
                          ring
                    _ = ω' - ω := by dsimp only at heq; rw [heq, sub_self, zero_add]
                exact hr' ((cosetRep_sub_mem_integer_iff hζ hπ r' r).mp
                  (hdiff_coset ▸ cosetCell_sub_mem_integer hζ hπ M m
                    (hE_sub_cell hωE) (hE_sub_cell hω'E)))
              dsimp only [f_fn]
              rw [Set.indicator_of_notMem hnot_shift]
              simp
            · simp [g_fn, Set.indicator_of_notMem hωE]
        have hr0_vanish :
            (∫ ω, star (g_fn ω) * f_fn ω *
                ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
                  ∑ l : Fin L, ∑' j : ℕ,
                    (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
                ∂(localAddHaar K)) = 0 := by
          have hr_ne0 : (0 : ℕ) ≠ r := by omega
          have h0 : ∀ ω : K, star (g_fn ω) * f_fn ω = 0 := fun ω ↦ by
            simpa [cosetRep_zero, hr_ne0] using hprod_eq 0 ω
          simp_rw [h0, zero_mul, integral_zero]
        have hrhs_eval :
            (∫ ω, star (g_fn ω) * f_fn ω *
                ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
                  ∑ l : Fin L, ∑' j : ℕ,
                    (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
                ∂(localAddHaar K)) +
              ∑ r' ∈ Finset.Ico 1 ((p ^ c) ^ R₀),
                ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r') *
                  ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r')) +
                    ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r' + 1),
                      (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                        star ((Ψtilde l : K → ℂ)
                          (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r'))))
                  ∂(localAddHaar K) =
            ∫ ω in E, ker ω ∂(localAddHaar K) := by
          rw [hr0_vanish, zero_add, Finset.sum_eq_single r]
          · have hind :
                (fun ω : K ↦ star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) * ker ω) =
                E.indicator ker := by
              ext ω
              simp only [hprod_eq r, ↓reduceIte]
              by_cases hωE : ω ∈ E <;> simp [hωE]
            dsimp only [ker] at hind ⊢
            rw [hind, integral_indicator hE_meas]
          · intro r' _ hr'
            simp_rw [hprod_eq r', hr', ite_false, zero_mul, integral_zero]
          · intro hnot
            exact absurd (Finset.mem_Ico.mpr ⟨hr, hr_lt⟩) hnot
        have hlhs_eval : sobolevDualityPairing f_el g_el = 0 := by
          simp only [sobolevDualityPairing_apply]
          have hae_fg :
              (fun ω : K ↦ (f_el : K → ℂ) ω * star ((g_el : K → ℂ) ω)) =ᵐ[localAddHaar K]
              (fun _ : K ↦ (0 : ℂ)) := by
            filter_upwards [hf_ae, hg_ae] with ω hfω hgω
            rw [hfω, hgω]
            have hr0_ne : r ≠ 0 := by omega
            have h0 : star (g_fn ω) * f_fn ω = 0 := by
              simpa [cosetRep_zero, hr0_ne.symm] using hprod_eq 0 ω
            change f_fn ω * star (g_fn ω) = 0
            rw [mul_comm, h0]
          rw [integral_congr_ae hae_fg, integral_zero]
        have hker_E_zero : ∫ ω in E, ker ω ∂(localAddHaar K) = 0 := by
          rw [← hrhs_eval, ← hpair_id, hreconst_el, hlhs_eval]
        dsimp only [Φ, E]
        rw [setIntegral_indicator hSr_meas, inter_comm]
        exact hker_E_zero
      have hae_Φ := ae_eq_zero_of_setIntegral_cosetCell_eq_zero hζ hπ R₀ hΦ_int hΦ_cell
      filter_upwards [hae_Φ] with ω hω hω_ball ⟨hωΩ, hωΩ_shift⟩
      have hωSr : ω ∈ S_r := ⟨⟨hωΩ, hωΩ_shift⟩, hω_ball⟩
      have hzero : Φ ω = 0 := hω hω_ball
      simp only [Φ, Set.indicator_of_mem hωSr, ker] at hzero
      exact hzero
    filter_upwards [ae_all_iff.mpr hball_R] with ω hall hωΩ
    obtain ⟨R, hR⟩ := exists_valuationBall_neg_of_mem hζ hπ ω
    have hmem_ball : ω ∈ valuationBall K (-((R + R_r : ℕ) : ℤ)) := by
      rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg] at hR ⊢
      have hcard1 : (1 : ℚ≥0) ≤ Nat.card 𝓀[K] := by
        rw [hζ.1]; exact_mod_cast one_le_pow₀ (Fact.out : p.Prime).one_lt.le
      have hexp : (R : ℤ) ≤ ((R + R_r : ℕ) : ℤ) := by omega
      exact hR.trans (zpow_le_zpow_right₀ hcard1 hexp)
    exact hall R hmem_ball hωΩ
  exact ⟨fun l ↦ fineKernel_ae_summable_zero hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde hΩ hbess₁ hbess₂ l,
    hs_zero, hs_ge1⟩

/-- Sufficiency of the frequency-domain bi-frame kernel identity `(3.12)` (Theorem 3.3, `t 3.1`,
lines 352–375): if $X^s(\psi_0; \Psi)$ and $X^{-s}(\tilde{\psi}_0; \tilde{\Psi})$ are Bessel
sequences on $FH^s(\Omega)$ and $FH^{-s}(\Omega)$ satisfying `(3.12)`, then they form a
nonhomogeneous wavelet bi-frame on $(FH^s(\Omega), FH^{-s}(\Omega))$. -/
theorem nonhomogWaveletBiframe_of_kernel {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂)
    (hker : IsNonhomogWaveletBiframeKernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde Ω) :
    IsNonhomogWaveletBiframe hζ hπ s ψ₀ ψtilde₀ Ψ Ψtilde Ω B₁ B₂ := by
  refine ⟨hbess₁, hbess₂, fun f g ↦ ?_⟩
  obtain ⟨f_seq, φ_seq, hf_tendsto, hf_ae, hf_meas, hf_omega, hf_supp, hf_bdd⟩ :=
    exists_tendsto_bdd_truncation_reducingSubspace hζ hπ hΩ f
  obtain ⟨g_seq, ψ_seq, hg_tendsto, hg_ae, hg_meas, hg_omega, hg_supp, hg_bdd⟩ :=
    exists_tendsto_bdd_truncation_reducingSubspace hζ hπ hΩ g
  have hseq_eq (R : ℕ) :
      biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (f_seq R) (g_seq R) =
        sobolevDualityPairing (f_seq R : SobolevFreqSpace K s)
          (g_seq R : SobolevFreqSpace K (-s)) := by
    have hpair_id := nonhomogWavelet_biframe_pairing_identity_reducingSubspace hζ hπ ψ₀ Ψ
      ψtilde₀ Ψtilde hΩ hbess₁ hbess₂ R (hf_ae R) (hg_ae R) (hf_meas R) (hg_meas R)
      (hf_omega R) (hg_omega R) (hf_supp R) (hg_supp R) (hf_bdd R) (hg_bdd R)
    change biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (f_seq R) (g_seq R) = _ at hpair_id
    rw [hpair_id]
    have hr0_eval :
        (∫ ω, star (ψ_seq R ω) * φ_seq R ω *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
              ∑ l : Fin L, ∑' j : ℕ,
                (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
            ∂(localAddHaar K)) =
          sobolevDualityPairing (f_seq R : SobolevFreqSpace K s)
            (g_seq R : SobolevFreqSpace K (-s)) := by
      have hae0 :
          (fun ω : K ↦ star (ψ_seq R ω) * φ_seq R ω *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
              ∑ l : Fin L, ∑' j : ℕ,
                (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))) =ᵐ[
            localAddHaar K]
          fun ω : K ↦ ((f_seq R : SobolevFreqSpace K s) : K → ℂ) ω *
            star (((g_seq R : SobolevFreqSpace K (-s)) : K → ℂ) ω) := by
        filter_upwards [hker.2.1, hf_ae R, hg_ae R] with ω hω_ker hfω hgω
        rw [hfω, hgω]
        by_cases hωΩ : ω ∈ Ω
        · rw [hω_ker hωΩ, mul_one, mul_comm]
        · simp [hg_omega R ω hωΩ]
      rw [integral_congr_ae hae0, sobolevDualityPairing_apply]
    have hr_ge1_zero (r : ℕ) (hr : r ∈ Finset.Ico 1 ((p ^ c) ^ R)) :
        (∫ ω, star (ψ_seq R ω) * φ_seq R (ω + cosetRep p c ζ π r) *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
              ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
                (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ)
                    (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
            ∂(localAddHaar K)) = 0 := by
      have hr_ge1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hker.2.2 r hr_ge1] with ω hω_ker
      by_cases hωΩ : ω ∈ Ω
      · by_cases hω_shift : ω + cosetRep p c ζ π r ∈ Ω
        · rw [hω_ker ⟨hωΩ, hω_shift⟩, mul_zero]; rfl
        · simp [hf_omega R _ hω_shift]
      · simp [hg_omega R ω hωΩ]
    rw [hr0_eval, Finset.sum_eq_zero hr_ge1_zero, add_zero]
  have hlim_lhs :
      Tendsto (fun R : ℕ ↦ biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (f_seq R) (g_seq R))
        atTop (𝓝 (biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_tendsto :
        Tendsto (fun R : ℕ ↦
          ((B₁ + B₂) / 2) *
            (‖(f_seq R : SobolevFreqSpace K s) - (f : SobolevFreqSpace K s)‖ *
                ‖(g_seq R : SobolevFreqSpace K (-s))‖ +
              ‖(f : SobolevFreqSpace K s)‖ *
                ‖(g_seq R : SobolevFreqSpace K (-s)) - (g : SobolevFreqSpace K (-s))‖))
          atTop (𝓝 0) := by
      have hf_diff :
          Tendsto (fun R : ℕ ↦ ‖(f_seq R : SobolevFreqSpace K s) - (f : SobolevFreqSpace K s)‖)
            atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hf_tendsto
      have hg_diff :
          Tendsto (fun R : ℕ ↦
              ‖(g_seq R : SobolevFreqSpace K (-s)) - (g : SobolevFreqSpace K (-s))‖)
            atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hg_tendsto
      simpa using ((hf_diff.mul hg_tendsto.norm).add
        (hg_diff.const_mul ‖(f : SobolevFreqSpace K s)‖)).const_mul ((B₁ + B₂) / 2)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hbound_tendsto
    exact biframeSynthesisSum_sub_norm_le hζ hπ hbess₁ hbess₂ (f_seq R) f (g_seq R) g
  have hlim_rhs :
      Tendsto (fun R : ℕ ↦
          sobolevDualityPairing (f_seq R : SobolevFreqSpace K s)
            (g_seq R : SobolevFreqSpace K (-s)))
        atTop
        (𝓝 (sobolevDualityPairing (f : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_tendsto :
        Tendsto (fun R : ℕ ↦
          ‖(f_seq R : SobolevFreqSpace K s) - (f : SobolevFreqSpace K s)‖ *
              ‖(g_seq R : SobolevFreqSpace K (-s))‖ +
            ‖(f : SobolevFreqSpace K s)‖ *
              ‖(g_seq R : SobolevFreqSpace K (-s)) - (g : SobolevFreqSpace K (-s))‖)
          atTop (𝓝 0) := by
      have hf_diff :
          Tendsto (fun R : ℕ ↦ ‖(f_seq R : SobolevFreqSpace K s) - (f : SobolevFreqSpace K s)‖)
            atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hf_tendsto
      have hg_diff :
          Tendsto (fun R : ℕ ↦
              ‖(g_seq R : SobolevFreqSpace K (-s)) - (g : SobolevFreqSpace K (-s))‖)
            atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hg_tendsto
      simpa using (hf_diff.mul hg_tendsto.norm).add
        (hg_diff.const_mul ‖(f : SobolevFreqSpace K s)‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hbound_tendsto
    exact sobolevDualityPairing_sub_norm_le
      (f_seq R : SobolevFreqSpace K s) (f : SobolevFreqSpace K s)
      (g_seq R : SobolevFreqSpace K (-s)) (g : SobolevFreqSpace K (-s))
  simp_rw [hseq_eq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Complete two-sided characterization of nonhomogeneous wavelet bi-frames in reducing
subspaces $(FH^s(\Omega), FH^{-s}(\Omega))$ (Theorem 3.3, `t 3.1`, eq. `3.12`, lines 352–401). -/
theorem nonhomogWaveletBiframe_iff_on_reducingSubspace {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂) :
    IsNonhomogWaveletBiframe hζ hπ s ψ₀ ψtilde₀ Ψ Ψtilde Ω B₁ B₂ ↔
      IsNonhomogWaveletBiframeKernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde Ω :=
  ⟨fun hbiframe ↦ nonhomogWaveletBiframe_necessity hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde hΩ hbiframe,
   fun hker ↦ nonhomogWaveletBiframe_of_kernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
    hΩ hbess₁ hbess₂ hker⟩

/-- Full-space specialization ($\Omega = K$, where $FH^s(K) = H^s(K)$) of Theorem 3.3 (`t 3.1`,
eq. `3.12`) characterizing nonhomogeneous wavelet bi-frames in $(H^s(K), H^{-s}(K))$. -/
theorem nonhomogWaveletBiframe_full_space_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ ⊤ B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde ⊤ B₂) :
    IsNonhomogWaveletBiframe hζ hπ s ψ₀ ψtilde₀ Ψ Ψtilde Set.univ B₁ B₂ ↔
      IsNonhomogWaveletBiframeKernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde Set.univ := by
  have hbess₁' : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Set.univ) B₁ := by
    simpa [reducingSubspace_univ] using hbess₁
  have hbess₂' :
      IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Set.univ) B₂ := by
    simpa [reducingSubspace_univ] using hbess₂
  exact nonhomogWaveletBiframe_iff_on_reducingSubspace hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
    MeasurableSet.univ hbess₁' hbess₂'

end BiframeTheorem

end Papers.arxiv_2110_11243
