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

* `Papers.«arxiv-2110.11243».nonhomogWaveletBiframe_necessity`: necessity of the frequency-domain
  kernel identity `(3.12)` for any nonhomogeneous wavelet bi-frame
  $(X^s(\psi_0; \Psi), X^{-s}(\tilde{\psi}_0; \tilde{\Psi}))$ on
  $(FH^s(\Omega), FH^{-s}(\Omega))$.
* `Papers.«arxiv-2110.11243».nonhomogWaveletBiframe_of_kernel`: sufficiency of `(3.12)` for
  Bessel sequences with vanishing off-residue cross-terms.
* `Papers.«arxiv-2110.11243».nonhomogWaveletBiframe_iff_on_reducingSubspace`: full two-sided
  characterization on $(FH^s(\Omega), FH^{-s}(\Omega))$.
* `Papers.«arxiv-2110.11243».nonhomogWaveletBiframe_full_space_iff`: specialization to the full
  Sobolev pair $(H^s(K), H^{-s}(K))$ ($\Omega = K$).

## Source correspondence

* `main.tex` (Section 3, lines 351–401):
  - Theorem 3.3 (`t 3.1`, eq. `3.12`, lines 352–401): `nonhomogWaveletBiframe_necessity`,
    `nonhomogWaveletBiframe_of_kernel`, `nonhomogWaveletBiframe_iff_on_reducingSubspace`,
    `nonhomogWaveletBiframe_full_space_iff`.

## Formalization notes

* Line 355 of `main.tex` omits the `+` sign between
  $\widehat{\psi_0}(\cdot)\overline{\widehat{\tilde{\psi}_0}(\cdot+u(k))}$ and $\sum_{\ell=1}^L$,
  writes a single upper limit $\kappa(k)$
  without separating $k = 0$ ($\sum_{j=0}^\infty$) from $k \ge 1$ (and on $K$,
  $\mathfrak{p}^j u((p^c)^j k) = u(k)$ holds for all $j \ge 0$), and states necessity for
  $k \ge 1$ a.e. on $\Omega$ rather than a.e. on $\Omega \cap (\Omega - u(k))$.
* Sufficiency of `(3.12)` requires vanishing of the off-residue dilation cross-terms
  $k = q^j r + s$ ($1 \le s < q^j$), captured by `OffResidueCrossTermsVanish` (which holds
  automatically whenever
  $\mathrm{supp}(\widehat{\psi_\ell}), \mathrm{supp}(\widehat{\tilde{\psi}_\ell})
  \subseteq \mathcal{O}_K$).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section BiframeTheorem

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- Necessity of the frequency-domain bi-frame kernel identity `(3.12)` (Theorem 3.3, `t 3.1`,
lines 352–401) for any nonhomogeneous wavelet bi-frame
$(X^s(\psi_0; \Psi), X^{-s}(\tilde{\psi}_0; \tilde{\Psi}))$ on
$(FH^s(\Omega), FH^{-s}(\Omega))$ whose self-correlation and cross-correlation off-residue
terms vanish. -/
theorem nonhomogWaveletBiframe_necessity {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (hoff_self₁ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψ l : K → ℂ)))
    (hoff_self₂ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψtilde l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
    (hoff_cross : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B₁ B₂ : ℝ}
    (hbiframe : IsNonhomogWaveletBiframe hζ hπ s ψ₀ ψtilde₀ Ψ Ψtilde Ω B₁ B₂) :
    IsNonhomogWaveletBiframeKernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde Ω := by
  rcases hbiframe with ⟨hbess₁, hbess₂, hreconst⟩
  have hall_r (r : ℕ) :
      ∀ᵐ ω ∂(localAddHaar K),
        ω ∈ Ω ∧ ω + cosetRep p c ζ π r ∈ Ω →
        (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
          (∑ l : Fin L, ∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) =
          if r = 0 then (1 : ℂ) else 0 := by
    have hq_gt : (1 : ℝ) < (p ^ c : ℝ) := by
      exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
    obtain ⟨R_r, hR_r⟩ := pow_unbounded_of_one_lt (r : ℝ) hq_gt
    have hball_R (R : ℕ) :
        ∀ᵐ ω ∂(localAddHaar K),
          ω ∈ valuationBall K (-((R + R_r : ℕ) : ℤ)) →
          ω ∈ Ω ∧ ω + cosetRep p c ζ π r ∈ Ω →
          (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
            (∑ l : Fin L, ∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ)
                  (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) =
            if r = 0 then (1 : ℂ) else 0 := by
      let R₀ := R + R_r
      have hr_lt : r < (p ^ c) ^ R₀ := by
        have hlt1 : r < (p ^ c) ^ R_r := by exact_mod_cast hR_r
        have hle2 : (p ^ c) ^ R_r ≤ (p ^ c) ^ R₀ :=
          Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos c) (Nat.le_add_left R_r R)
        exact hlt1.trans_le hle2
      have hball_meas : MeasurableSet (valuationBall K (-(R₀ : ℤ))) := by
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R₀ : ℤ))]
        exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R₀ : ℤ))).ne_zero).measurableSet
      let S_r : Set K :=
        Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π r) ⁻¹' Ω) ∩ valuationBall K (-(R₀ : ℤ))
      have hSr_meas : MeasurableSet S_r :=
        (hΩ.inter ((measurable_id.add measurable_const) hΩ)).inter hball_meas
      let ker : K → ℂ := fun ω ↦
        (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
          (∑ l : Fin L, ∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) -
          if r = 0 then (1 : ℂ) else 0
      let Φ : K → ℂ := S_r.indicator ker
      have hcoarse_int : IntegrableOn
          (fun ω : K ↦ (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          S_r (localAddHaar K) := by
        let W_neg : ℝ := max 1 ((1 + ((p ^ c : ℝ) ^ R₀) ^ 2) ^ (-s))
        let W_pos : ℝ := max 1 ((1 + ((p ^ c : ℝ) ^ R₀) ^ 2) ^ s)
        have h1 : Integrable (fun ω : K ↦ ‖(ψ₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω)
            (localAddHaar K) := integrable_sq_mul_sobolevWeight ψ₀
        have h2_base : Integrable
            (fun η : K ↦ ‖(ψtilde₀ : K → ℂ) η‖ ^ 2 * sobolevWeight K (-s) η)
            (localAddHaar K) := integrable_sq_mul_sobolevWeight ψtilde₀
        have h2 : Integrable
            (fun ω : K ↦ ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2 *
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
          ((ae_restrict_mem hSr_meas).mono fun ω hω ↦ ?_)
        rw [norm_mul, norm_star]
        have hw1 : 1 ≤ sobolevWeight K s ω * W_neg := by
          have hinv : sobolevWeight K s ω * sobolevWeight K (-s) ω = 1 := sobolevWeight_mul_neg s ω
          have hle : sobolevWeight K (-s) ω ≤ W_neg :=
            sobolevWeight_le_on_valuationBall hζ hπ (-s) R₀ hω.2
          nlinarith [sobolevWeight_pos s ω]
        have hw2 : 1 ≤ sobolevWeight K (-s) (ω + cosetRep p c ζ π r) * W_pos := by
          have hinv : sobolevWeight K (-s) (ω + cosetRep p c ζ π r) *
              sobolevWeight K s (ω + cosetRep p c ζ π r) = 1 := by
            rw [mul_comm]; exact sobolevWeight_mul_neg s (ω + cosetRep p c ζ π r)
          have hle : sobolevWeight K s (ω + cosetRep p c ζ π r) ≤ W_pos :=
            sobolevWeight_le_on_valuationBall hζ hπ s R₀
              (add_cosetRep_mem_valuationBall hζ hπ hr_lt hω.2)
          nlinarith [sobolevWeight_pos (-s) (ω + cosetRep p c ζ π r)]
        have hsq1 : ‖(ψ₀ : K → ℂ) ω‖ ^ 2 ≤
            ‖(ψ₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω * W_neg := by
          nlinarith [sq_nonneg ‖(ψ₀ : K → ℂ) ω‖]
        have hsq2 : ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2 ≤
            ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2 *
              sobolevWeight K (-s) (ω + cosetRep p c ζ π r) * W_pos := by
          nlinarith [sq_nonneg ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖]
        have hab : ‖(ψ₀ : K → ℂ) ω‖ * ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ≤
            (‖(ψ₀ : K → ℂ) ω‖ ^ 2 + ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2) / 2 := by
          linarith [two_mul_le_add_sq ‖(ψ₀ : K → ℂ) ω‖
            ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖]
        dsimp only [Pi.add_apply]
        linarith
      have hfine_int : IntegrableOn
          (fun ω : K ↦ ∑ l : Fin L, ∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
          S_r (localAddHaar K) := by
        refine Finset.induction_on (Finset.univ : Finset (Fin L)) (by simp) fun a s ha ih ↦ ?_
        have hadd := (fineKernel_hasSum_setIntegral hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
          hoff_self₁ hoff_self₂ hΩ hbess₁ hbess₂ hr_lt a).1.add ih
        convert hadd using 1
        ext ω; simp only [Finset.sum_insert ha, Pi.add_apply]
      have hconst_int : IntegrableOn (fun _ : K ↦ if r = 0 then (1 : ℂ) else 0)
          S_r (localAddHaar K) :=
        integrableOn_const (hs := ((measure_mono (fun (_ : K) (hω : _ ∈ S_r) ↦ hω.2)).trans_lt
          (isCompact_valuationBall_neg hπ R₀).measure_lt_top).ne)
      have hker_int : IntegrableOn ker S_r (localAddHaar K) :=
        (hcoarse_int.add hfine_int).sub hconst_int
      have hΦ_int : IntegrableOn Φ (valuationBall K (-(R₀ : ℤ))) (localAddHaar K) :=
        (hker_int.integrable_indicator hSr_meas).integrableOn
      have hΦ_cell (M m : ℕ) (hm : m < (p ^ c) ^ (R₀ + M)) :
          ∫ ω in cosetCell hζ hπ M m, Φ ω ∂(localAddHaar K) = 0 := by
        let E : Set K := S_r ∩ cosetCell hζ hπ M m
        have hE_meas : MeasurableSet E := hSr_meas.inter (measurableSet_cosetCell hζ hπ M m)
        have hE_sub_Sr : E ⊆ S_r := inter_subset_left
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
        have hE_shift_Omega :
            ((fun ω : K ↦ ω + cosetRep p c ζ π r) '' E) ⊆ Ω := by
          rintro _ ⟨ω, hω, rfl⟩
          exact hω.1.1.2
        have hcell_diff_int {ω₁ ω₂ : K} (hω₁ : ω₁ ∈ E) (hω₂ : ω₂ ∈ E) :
            ω₂ - ω₁ ∈ (𝒪[K] : Set K) := by
          have hc₁ := hE_sub_cell hω₁
          have hc₂ := hE_sub_cell hω₂
          rw [cosetCell_def, Set.mem_vadd_set] at hc₁ hc₂
          rcases hc₁ with ⟨y₁, hy₁, hy₁_eq⟩
          rcases hc₂ with ⟨y₂, hy₂, hy₂_eq⟩
          rw [Set.mem_smul_set] at hy₁ hy₂
          rcases hy₁ with ⟨z₁, hz₁, rfl⟩
          rcases hy₂ with ⟨z₂, hz₂, rfl⟩
          rw [vadd_eq_add, smul_eq_mul] at hy₁_eq hy₂_eq
          have hpiM_mem : ((π ^ (M : ℤ) : Kˣ) : K) ∈ (𝒪[K] : Set K) := by
            change ((π ^ (M : ℤ) : Kˣ) : K) ∈ 𝒪[K]
            rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
            rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
            have hval_eq : ((π ^ (M : ℤ) : Kˣ) : K) = (ϖ : K) ^ M := by
              simp [zpow_natCast, hϖ_eq]
            rw [hval_eq, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
            have hq_ge1 : (1 : ℚ≥0) ≤ ((p ^ c : ℕ) : ℚ≥0) := by
              exact_mod_cast Nat.one_le_pow c p (Fact.out : p.Prime).pos
            exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq_ge1)
          have hdiff : ω₂ - ω₁ = ((π ^ (M : ℤ) : Kˣ) : K) * (z₂ - z₁) := by
            rw [← hy₂_eq, ← hy₁_eq]; ring
          rw [hdiff]
          exact mul_mem hpiM_mem (sub_mem hz₂ hz₁)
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
        have hpair_id := nonhomogWavelet_biframe_pairing_identity_ae hζ hπ ψ₀ Ψ ψtilde₀ Ψtilde
          hoff_cross R₀ hf_ae hg_ae
          (measurable_const.indicator hE_shift_meas)
          (measurable_const.indicator hE_meas)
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
                  (hdiff_coset ▸ hcell_diff_int hωE hω'E))
              dsimp only [f_fn]
              rw [Set.indicator_of_notMem hnot_shift]
              simp
            · simp [g_fn, Set.indicator_of_notMem hωE]
        have hrhs_eval :
            (∑ r' ∈ Finset.range ((p ^ c) ^ R₀),
              ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r') *
                ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r')))
                ∂(localAddHaar K)) +
            (∑ l : Fin L, ∑' j : ℕ,
              ∑ r' ∈ Finset.range ((p ^ c) ^ R₀),
                ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r') *
                  (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ)
                    (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r')))
                  ∂(localAddHaar K)) =
            ∫ ω in E,
              ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
                (∑ l : Fin L, ∑' j : ℕ,
                  (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                    star ((Ψtilde l : K → ℂ)
                      (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
              ∂(localAddHaar K) := by
          have hcoarse_r :
              (∑ r' ∈ Finset.range ((p ^ c) ^ R₀),
                ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r') *
                  ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r')))
                  ∂(localAddHaar K)) =
              ∫ ω in E, (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r))
                ∂(localAddHaar K) := by
            rw [Finset.sum_eq_single r]
            · have heq_coarse :
                  (fun ω : K ↦ star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
                    ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))) =
                  E.indicator (fun ω : K ↦
                    (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r))) := by
                ext ω
                simp only [hprod_eq r, ↓reduceIte]
                by_cases hωE : ω ∈ E
                · simp [Set.indicator_of_mem hωE]
                · simp [Set.indicator_of_notMem hωE]
              rw [heq_coarse, integral_indicator hE_meas]
            · intro r' _ hr'
              simp_rw [hprod_eq r', hr', ite_false, zero_mul, integral_zero]
            · intro hnot
              exact absurd (Finset.mem_range.mpr hr_lt) hnot
          have hfine_r (l : Fin L) :
              (∑' j : ℕ,
                ∑ r' ∈ Finset.range ((p ^ c) ^ R₀),
                  ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r') *
                    (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                    star ((Ψtilde l : K → ℂ)
                      (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r')))
                    ∂(localAddHaar K)) =
              ∫ ω in E, ∑' j : ℕ,
                (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ)
                    (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
                ∂(localAddHaar K) := by
            have hterm_j (j : ℕ) :
                (∑ r' ∈ Finset.range ((p ^ c) ^ R₀),
                  ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r') *
                    (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                    star ((Ψtilde l : K → ℂ)
                      (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r')))
                    ∂(localAddHaar K)) =
                ∫ ω in E, (1 : ℂ) *
                  ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                    star ((Ψtilde l : K → ℂ)
                      (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
                  ∂(localAddHaar K) := by
              rw [Finset.sum_eq_single r]
              · have heq_fn :
                    (fun ω : K ↦ star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
                      (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ)
                        (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) =
                    E.indicator (fun ω : K ↦
                      (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ)
                        (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) := by
                  ext ω
                  simp only [hprod_eq r, ↓reduceIte]
                  by_cases hωE : ω ∈ E
                  · simp [Set.indicator_of_mem hωE]
                  · simp [Set.indicator_of_notMem hωE]
                rw [heq_fn, integral_indicator hE_meas]
                refine setIntegral_congr_fun hE_meas fun ω _ ↦ by ring
              · intro r' _ hr'
                simp_rw [hprod_eq r', hr', ite_false, zero_mul, integral_zero]
              · intro hnot
                exact absurd (Finset.mem_range.mpr hr_lt) hnot
            simp_rw [hterm_j]
            have hhas := (fineKernel_hasSum_setIntegral hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
              hoff_self₁ hoff_self₂ hΩ hbess₁ hbess₂ hr_lt l).2 hE_meas hE_sub_Sr
              (w := fun _ : K ↦ (1 : ℂ)) measurable_const (Cw := 1) (fun _ ↦ by norm_num)
            rw [hhas.tsum_eq]
            refine setIntegral_congr_fun hE_meas fun ω _ ↦ one_mul _
          rw [hcoarse_r]
          simp_rw [hfine_r]
          have hfine_E_int (s : Finset (Fin L)) :
              IntegrableOn (fun ω : K ↦ ∑ l ∈ s, ∑' j : ℕ,
                (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ)
                    (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
                E (localAddHaar K) := by
            refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
            have hadd := ((fineKernel_hasSum_setIntegral hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
              hoff_self₁ hoff_self₂ hΩ hbess₁ hbess₂ hr_lt a).1.mono_set hE_sub_Sr).add ih
            convert hadd using 1
            ext ω; simp only [Finset.sum_insert ha, Pi.add_apply]
          have hfine_E_sum :
              (∑ l : Fin L, ∫ ω in E, ∑' j : ℕ,
                (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ)
                    (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
                ∂(localAddHaar K)) =
              ∫ ω in E, ∑ l : Fin L, ∑' j : ℕ,
                (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ)
                    (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
                ∂(localAddHaar K) := by
            refine Finset.induction_on (Finset.univ : Finset (Fin L)) (by simp) fun a s ha ih ↦ ?_
            calc (∑ l ∈ insert a s, (∫ ω in E, ∑' j : ℕ,
                  (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                    star ((Ψtilde l : K → ℂ)
                      (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
                  ∂(localAddHaar K)))
              _ = (∫ ω in E, ∑' j : ℕ,
                    (Ψ a : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                      star ((Ψtilde a : K → ℂ)
                        (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
                    ∂(localAddHaar K)) +
                  ∫ ω in E, ∑ l ∈ s, ∑' j : ℕ,
                    (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ)
                        (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
                    ∂(localAddHaar K) := by
                  rw [Finset.sum_insert ha, ih]
              _ = ∫ ω in E, ∑ l ∈ insert a s, ∑' j : ℕ,
                    (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ)
                        (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
                    ∂(localAddHaar K) := by
                  rw [← integral_add ((fineKernel_hasSum_setIntegral hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
                    hoff_self₁ hoff_self₂ hΩ hbess₁ hbess₂ hr_lt a).1.mono_set hE_sub_Sr)
                    (hfine_E_int s)]
                  refine setIntegral_congr_fun hE_meas fun ω _ ↦ ?_
                  simp only [Finset.sum_insert ha]
          rw [hfine_E_sum]
          exact (integral_add (hcoarse_int.mono_set hE_sub_Sr) (hfine_E_int Finset.univ)).symm
        have hlhs_eval :
            sobolevDualityPairing f_el g_el =
              ∫ ω in E, (if r = 0 then (1 : ℂ) else 0) ∂(localAddHaar K) := by
          simp only [sobolevDualityPairing_apply]
          have hae_fg :
              (fun ω : K ↦ (f_el : K → ℂ) ω * star ((g_el : K → ℂ) ω)) =ᵐ[localAddHaar K]
              E.indicator (fun _ : K ↦ if r = 0 then (1 : ℂ) else 0) := by
            filter_upwards [hf_ae, hg_ae] with ω hfω hgω
            rw [hfω, hgω]
            by_cases hr0 : r = 0
            · subst hr0
              have himg_eq : ((fun x : K ↦ x + cosetRep p c ζ π 0) '' E) = E := by
                ext x; simp [cosetRep_zero]
              by_cases hωE : ω ∈ E
              · simp [f_fn, g_fn, hωE]
              · simp [f_fn, g_fn, hωE]
            · simp only [hr0, ↓reduceIte]
              by_cases hωE : ω ∈ E
              · have hnot_shift : ω ∉ (fun x : K ↦ x + cosetRep p c ζ π r) '' E := by
                  rintro ⟨ω', hω'E, heq⟩
                  have hdiff_coset :
                      cosetRep p c ζ π r - cosetRep p c ζ π 0 = ω - ω' := by
                    rw [cosetRep_zero, sub_zero]
                    calc cosetRep p c ζ π r
                      _ = (ω' + cosetRep p c ζ π r) - ω' := by ring
                      _ = ω - ω' := by dsimp only at heq; rw [heq]
                  exact hr0 ((cosetRep_sub_mem_integer_iff hζ hπ r 0).mp
                    (hdiff_coset ▸ hcell_diff_int hω'E hωE))
                dsimp only [f_fn]
                rw [Set.indicator_of_notMem hnot_shift]
                simp
              · simp [g_fn, Set.indicator_of_notMem hωE]
          rw [integral_congr_ae hae_fg, integral_indicator hE_meas]
        have hker_E_zero : ∫ ω in E, ker ω ∂(localAddHaar K) = 0 := by
          have heq_E :
              ∫ ω in E,
                ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
                  (∑ l : Fin L, ∑' j : ℕ,
                    (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                      star ((Ψtilde l : K → ℂ)
                        (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
                ∂(localAddHaar K) =
              ∫ ω in E, (if r = 0 then (1 : ℂ) else 0) ∂(localAddHaar K) := by
            rw [← hrhs_eval, ← hpair_id, hreconst_el, hlhs_eval]
          change ∫ ω in E,
            (((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
              (∑ l : Fin L, ∑' j : ℕ,
                (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ)
                    (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))) -
              if r = 0 then (1 : ℂ) else 0) ∂(localAddHaar K) = 0
          have hsum_cf : IntegrableOn
              (fun ω : K ↦ (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
                (∑ l : Fin L, ∑' j : ℕ,
                  (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                    star ((Ψtilde l : K → ℂ)
                      (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
              S_r (localAddHaar K) := hcoarse_int.add hfine_int
          rw [integral_sub (hsum_cf.mono_set hE_sub_Sr)
            (hconst_int.mono_set hE_sub_Sr), heq_E, sub_self]
        have hΦ_cell_eq :
            ∫ ω in cosetCell hζ hπ M m, Φ ω ∂(localAddHaar K) =
              ∫ ω in E, ker ω ∂(localAddHaar K) := by
          dsimp only [Φ, E]
          rw [setIntegral_indicator hSr_meas, inter_comm]
        exact hΦ_cell_eq.trans hker_E_zero
      have hae_Φ := ae_eq_zero_of_setIntegral_cosetCell_eq_zero hζ hπ R₀ hΦ_int hΦ_cell
      filter_upwards [hae_Φ] with ω hω hω_ball ⟨hωΩ, hωΩ_shift⟩
      have hωSr : ω ∈ S_r := ⟨⟨hωΩ, hωΩ_shift⟩, hω_ball⟩
      have hzero : Φ ω = 0 := hω hω_ball
      simp only [Φ, Set.indicator_of_mem hωSr, ker, sub_eq_zero] at hzero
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
  refine ⟨?_, ?_⟩
  · filter_upwards [hall_r 0] with ω hω hωΩ
    have h0 := hω ⟨hωΩ, by simpa [cosetRep_zero] using hωΩ⟩
    simpa [cosetRep_zero] using h0
  · intro r hr
    filter_upwards [hall_r r] with ω hω hωΩ
    have hr0 : r ≠ 0 := by omega
    have h1 := hω hωΩ
    simpa [hr0] using h1

/-- Sufficiency of the frequency-domain bi-frame kernel identity `(3.12)` (Theorem 3.3, `t 3.1`,
lines 352–375): if $X^s(\psi_0; \Psi)$ and $X^{-s}(\tilde{\psi}_0; \tilde{\Psi})$ are Bessel
sequences on $FH^s(\Omega)$ and $FH^{-s}(\Omega)$ with vanishing self-correlation and
cross-correlation off-residue terms and satisfy `(3.12)`, then they form a nonhomogeneous
wavelet bi-frame on $(FH^s(\Omega), FH^{-s}(\Omega))$. -/
theorem nonhomogWaveletBiframe_of_kernel {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (hoff_self₁ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψ l : K → ℂ)))
    (hoff_self₂ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψtilde l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
    (hoff_cross : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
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
    have hball_meas : MeasurableSet (valuationBall K (-(R : ℤ))) := by
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
      exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet
    have hpair_id := nonhomogWavelet_biframe_pairing_identity_ae hζ hπ ψ₀ Ψ ψtilde₀ Ψtilde
      hoff_cross R (hf_ae R) (hg_ae R) (hf_meas R) (hg_meas R)
      (hf_supp R) (hg_supp R) (hf_bdd R) (hg_bdd R)
    change biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (f_seq R) (g_seq R) = _ at hpair_id
    rw [hpair_id]
    let S_r (r : ℕ) : Set K :=
      Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π r) ⁻¹' Ω) ∩ valuationBall K (-(R : ℤ))
    have hSr_meas (r : ℕ) : MeasurableSet (S_r r) :=
      (hΩ.inter ((measurable_id.add measurable_const) hΩ)).inter hball_meas
    let w_r (r : ℕ) (ω : K) : ℂ := star (ψ_seq R ω) * φ_seq R (ω + cosetRep p c ζ π r)
    have hw_meas (r : ℕ) : Measurable (w_r r) :=
      (continuous_star.measurable.comp (hg_meas R)).mul
        ((hf_meas R).comp (measurable_id.add measurable_const))
    have hw_supp (r : ℕ) {ω : K} (hnot : ω ∉ S_r r) : w_r r ω = 0 := by
      dsimp only [w_r, S_r] at hnot ⊢
      by_cases hωΩ : ω ∈ Ω
      · by_cases hω_shift : ω + cosetRep p c ζ π r ∈ Ω
        · have hnot_ball : ω ∉ valuationBall K (-(R : ℤ)) := fun hb ↦
            hnot ⟨⟨hωΩ, hω_shift⟩, hb⟩
          simp [hg_supp R ω hnot_ball]
        · simp [hf_omega R (ω + cosetRep p c ζ π r) hω_shift]
      · simp [hg_omega R ω hωΩ]
    have hw_bdd (r : ℕ) (ω : K) : ‖w_r r ω‖ ≤ (R : ℝ) * (R : ℝ) := by
      dsimp only [w_r]
      rw [norm_mul, norm_star]
      exact mul_le_mul (hg_bdd R ω) (hf_bdd R _) (norm_nonneg _) (Nat.cast_nonneg R)
    have hcoarse_sum :
        (∑ r ∈ Finset.range ((p ^ c) ^ R),
          ∫ ω, w_r r ω *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
            ∂(localAddHaar K)) =
        ∑ r ∈ Finset.range ((p ^ c) ^ R),
          ∫ ω in S_r r, w_r r ω *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
            ∂(localAddHaar K) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← integral_indicator (hSr_meas r)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hmem : ω ∈ S_r r
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem, hw_supp r hmem]
    have hfine_sum (l : Fin L) :
        (∑' j : ℕ,
          ∑ r ∈ Finset.range ((p ^ c) ^ R),
            ∫ ω, w_r r ω *
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
              ∂(localAddHaar K)) =
        ∑ r ∈ Finset.range ((p ^ c) ^ R),
          ∫ ω in S_r r, w_r r ω *
            (∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
            ∂(localAddHaar K) := by
      have hterm_j (j : ℕ) :
          (∑ r ∈ Finset.range ((p ^ c) ^ R),
            ∫ ω, w_r r ω *
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
              ∂(localAddHaar K)) =
          ∑ r ∈ Finset.range ((p ^ c) ^ R),
            ∫ ω in S_r r, w_r r ω *
              ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ)
                  (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
              ∂(localAddHaar K) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← integral_indicator (hSr_meas r)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hmem : ω ∈ S_r r
        · simp only [Set.indicator_of_mem hmem]; ring
        · simp [Set.indicator_of_notMem hmem, hw_supp r hmem]
      simp_rw [hterm_j]
      have hhas_sum := hasSum_sum fun r hr ↦
        (fineKernel_hasSum_setIntegral hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
          hoff_self₁ hoff_self₂ hΩ hbess₁ hbess₂ (Finset.mem_range.mp hr) l).2
          (hSr_meas r) (Subset.rfl) (hw_meas r) (hw_bdd r)
      exact hhas_sum.tsum_eq
    have hcoarse_int_r {r : ℕ} (hr : r < (p ^ c) ^ R) :
        IntegrableOn
          (fun ω : K ↦ w_r r ω *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r))))
          (S_r r) (localAddHaar K) := by
      let W_neg : ℝ := max 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ (-s))
      let W_pos : ℝ := max 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ s)
      have h1 : Integrable (fun ω : K ↦ ‖(ψ₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω)
          (localAddHaar K) := integrable_sq_mul_sobolevWeight ψ₀
      have h2_base : Integrable
          (fun η : K ↦ ‖(ψtilde₀ : K → ℂ) η‖ ^ 2 * sobolevWeight K (-s) η)
          (localAddHaar K) := integrable_sq_mul_sobolevWeight ψtilde₀
      have h2 : Integrable
          (fun ω : K ↦ ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2 *
            sobolevWeight K (-s) (ω + cosetRep p c ζ π r)) (localAddHaar K) := by
        have hemb : MeasurableEmbedding (fun ω : K ↦ ω + cosetRep p c ζ π r) :=
          (Homeomorph.addRight (cosetRep p c ζ π r)).measurableEmbedding
        change Integrable ((fun η : K ↦ ‖(ψtilde₀ : K → ℂ) η‖ ^ 2 * sobolevWeight K (-s) η) ∘
          fun ω : K ↦ ω + cosetRep p c ζ π r) (localAddHaar K)
        rw [← hemb.integrable_map_iff, map_add_right_eq_self]
        exact h2_base
      have hdom := (((h1.mul_const W_neg).add (h2.mul_const W_pos)).div_const 2).mul_const
        ((R : ℝ) * (R : ℝ))
      refine hdom.integrableOn.mono'
        (((hw_meas r).mul ((Lp.stronglyMeasurable ψ₀).measurable.mul
          (continuous_star.measurable.comp ((Lp.stronglyMeasurable ψtilde₀).measurable.comp
            (measurable_id.add measurable_const))))).aestronglyMeasurable.restrict)
        ((ae_restrict_mem (hSr_meas r)).mono fun ω hω ↦ ?_)
      rw [norm_mul, norm_mul, norm_star, norm_mul, norm_star]
      have hw1 : 1 ≤ sobolevWeight K s ω * W_neg := by
        have hinv : sobolevWeight K s ω * sobolevWeight K (-s) ω = 1 := sobolevWeight_mul_neg s ω
        have hle : sobolevWeight K (-s) ω ≤ W_neg :=
          sobolevWeight_le_on_valuationBall hζ hπ (-s) R hω.2
        nlinarith [sobolevWeight_pos s ω]
      have hw2 : 1 ≤ sobolevWeight K (-s) (ω + cosetRep p c ζ π r) * W_pos := by
        have hinv : sobolevWeight K (-s) (ω + cosetRep p c ζ π r) *
            sobolevWeight K s (ω + cosetRep p c ζ π r) = 1 := by
          rw [mul_comm]; exact sobolevWeight_mul_neg s (ω + cosetRep p c ζ π r)
        have hle : sobolevWeight K s (ω + cosetRep p c ζ π r) ≤ W_pos :=
          sobolevWeight_le_on_valuationBall hζ hπ s R
            (add_cosetRep_mem_valuationBall hζ hπ hr hω.2)
        nlinarith [sobolevWeight_pos (-s) (ω + cosetRep p c ζ π r)]
      have hsq1 : ‖(ψ₀ : K → ℂ) ω‖ ^ 2 ≤
          ‖(ψ₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω * W_neg := by
        nlinarith [sq_nonneg ‖(ψ₀ : K → ℂ) ω‖]
      have hsq2 : ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2 ≤
          ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2 *
            sobolevWeight K (-s) (ω + cosetRep p c ζ π r) * W_pos := by
        nlinarith [sq_nonneg ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖]
      have hab : ‖(ψ₀ : K → ℂ) ω‖ * ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ≤
          (‖(ψ₀ : K → ℂ) ω‖ ^ 2 + ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2) / 2 := by
        linarith [two_mul_le_add_sq ‖(ψ₀ : K → ℂ) ω‖
          ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖]
      have hw_norm :
          ‖ψ_seq R ω‖ * ‖φ_seq R (ω + cosetRep p c ζ π r)‖ ≤ (R : ℝ) * (R : ℝ) := by
        simpa [w_r, norm_mul, norm_star] using hw_bdd r ω
      dsimp only [Pi.add_apply]
      calc ‖ψ_seq R ω‖ * ‖φ_seq R (ω + cosetRep p c ζ π r)‖ *
            (‖(ψ₀ : K → ℂ) ω‖ * ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖)
        _ ≤ ((R : ℝ) * (R : ℝ)) *
              ((‖(ψ₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω * W_neg +
                ‖(ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)‖ ^ 2 *
                  sobolevWeight K (-s) (ω + cosetRep p c ζ π r) * W_pos) / 2) :=
              mul_le_mul hw_norm (by linarith)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = _ := by ring
    have hfine_int_rl {r : ℕ} (hr : r < (p ^ c) ^ R) (l : Fin L) :
        IntegrableOn
          (fun ω : K ↦ w_r r ω *
            (∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
          (S_r r) (localAddHaar K) := by
      have hbase := (fineKernel_hasSum_setIntegral hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
        hoff_self₁ hoff_self₂ hΩ hbess₁ hbess₂ hr l).1
      refine (hbase.norm.mul_const ((R : ℝ) * (R : ℝ))).mono'
        (((hw_meas r).aestronglyMeasurable.restrict).mul hbase.1)
        ((ae_restrict_mem (hSr_meas r)).mono fun ω _ ↦ ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hw_bdd r ω) (norm_nonneg _)
    rw [hcoarse_sum, Finset.sum_congr rfl fun l _ ↦ hfine_sum l]
    rw [Finset.sum_comm]
    have hcomb :
        (∑ r ∈ Finset.range ((p ^ c) ^ R),
          ∫ ω in S_r r, w_r r ω *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
            ∂(localAddHaar K)) +
        (∑ r ∈ Finset.range ((p ^ c) ^ R), ∑ l : Fin L,
          ∫ ω in S_r r, w_r r ω *
            (∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
            ∂(localAddHaar K)) =
        ∑ r ∈ Finset.range ((p ^ c) ^ R),
          ∫ ω in S_r r, w_r r ω *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
              (∑ l : Fin L, ∑' j : ℕ,
                (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ)
                    (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
            ∂(localAddHaar K) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt := Finset.mem_range.mp hr
      have hfine_sum_int (s : Finset (Fin L)) :
          IntegrableOn (fun ω : K ↦ ∑ l ∈ s, w_r r ω *
            (∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
            (S_r r) (localAddHaar K) := by
        refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
        have hadd := (hfine_int_rl hr_lt a).add ih
        convert hadd using 1
        ext ω; simp only [Finset.sum_insert ha, Pi.add_apply]
      have hsum_int :
          (∑ l : Fin L, ∫ ω in S_r r, w_r r ω *
            (∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) ∂(localAddHaar K)) =
          ∫ ω in S_r r, ∑ l : Fin L, w_r r ω *
            (∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) ∂(localAddHaar K) := by
        refine Finset.induction_on (Finset.univ : Finset (Fin L)) (by simp) fun a s ha ih ↦ ?_
        simp only [Finset.sum_insert ha]
        rw [ih, ← integral_add (hfine_int_rl hr_lt a) (hfine_sum_int s)]
      rw [hsum_int, ← integral_add (hcoarse_int_r hr_lt) (hfine_sum_int Finset.univ)]
      refine setIntegral_congr_fun (hSr_meas r) fun ω _ ↦ ?_
      rw [mul_add, Finset.mul_sum]
    rw [hcomb, Finset.sum_eq_single 0]
    · have hker0 :
          (∫ ω in S_r 0, w_r 0 ω *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π 0)) +
              (∑ l : Fin L, ∑' j : ℕ,
                (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ)
                    (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π 0)))))
            ∂(localAddHaar K)) =
          ∫ ω in S_r 0, w_r 0 ω * 1 ∂(localAddHaar K) := by
        refine setIntegral_congr_ae (hSr_meas 0) ?_
        filter_upwards [hker.1] with ω hω hmem
        have h1 := hω hmem.1.1
        simp only [cosetRep_zero, add_zero] at h1 ⊢
        rw [h1]
      rw [hker0]
      simp_rw [mul_one]
      have hind0 :
          (∫ ω in S_r 0, w_r 0 ω ∂(localAddHaar K)) =
            ∫ ω, φ_seq R ω * star (ψ_seq R ω) ∂(localAddHaar K) := by
        rw [← integral_indicator (hSr_meas 0)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hmem : ω ∈ S_r 0
        · simp [Set.indicator_of_mem hmem, w_r, cosetRep_zero, mul_comm]
        · have h0 : w_r 0 ω = 0 := hw_supp 0 hmem
          dsimp only [w_r] at h0
          simp only [cosetRep_zero, add_zero] at h0
          rw [Set.indicator_of_notMem hmem]
          dsimp only
          rw [mul_comm, h0]
      rw [hind0, sobolevDualityPairing_apply]
      refine integral_congr_ae ?_
      filter_upwards [hf_ae R, hg_ae R] with ω hfω hgω
      rw [hfω, hgω]
    · intro r _ hr0
      rw [← integral_indicator (hSr_meas r)]
      refine integral_eq_zero_of_ae ?_
      have hr_ge1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      filter_upwards [hker.2 r hr_ge1] with ω hω
      by_cases hmem : ω ∈ S_r r
      · rw [Set.indicator_of_mem hmem, hω hmem.1, mul_zero]; rfl
      · simp [Set.indicator_of_notMem hmem]
    · intro hnot
      have hpos : 0 < (p ^ c) ^ R := pow_pos (pow_pos (Fact.out : p.Prime).pos c) R
      exact absurd (Finset.mem_range.mpr hpos) hnot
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
    (hoff_self₁ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψ l : K → ℂ)))
    (hoff_self₂ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψtilde l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
    (hoff_cross : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂) :
    IsNonhomogWaveletBiframe hζ hπ s ψ₀ ψtilde₀ Ψ Ψtilde Ω B₁ B₂ ↔
      IsNonhomogWaveletBiframeKernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde Ω :=
  ⟨fun hbiframe ↦ nonhomogWaveletBiframe_necessity hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
    hoff_self₁ hoff_self₂ hoff_cross hΩ hbiframe,
   fun hker ↦ nonhomogWaveletBiframe_of_kernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
    hoff_self₁ hoff_self₂ hoff_cross hΩ hbess₁ hbess₂ hker⟩

/-- Full-space specialization ($\Omega = K$, where $FH^s(K) = H^s(K)$) of Theorem 3.3 (`t 3.1`,
eq. `3.12`) characterizing nonhomogeneous wavelet bi-frames in $(H^s(K), H^{-s}(K))$. -/
theorem nonhomogWaveletBiframe_full_space_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (hoff_self₁ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψ l : K → ℂ)))
    (hoff_self₂ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψtilde l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
    (hoff_cross : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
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
    hoff_self₁ hoff_self₂ hoff_cross MeasurableSet.univ hbess₁' hbess₂'

end BiframeTheorem

end Papers.arxiv_2110_11243
