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

public import Papers.arxiv_2110_11243.SobolevWaveletIdentities

/-!
# Sobolev Ball Localization and Bessel Energy Bounds for Wavelet Bi-frames

This module provides the Sobolev ball indicator embeddings, uniform fine-scale Bessel energy
bounds across all dilation scales $j \ge 0$, and ultrametric coset-ball $\pi$-$\lambda$
localization used in the proof of Theorem 3.3 (`t 3.1`, eq. `3.12`) of M. Y. Bhat,
*Characterization of Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces
over Local Fields of Prime Characteristics* (`arXiv:2110.11243`).

## Main declarations

* `Papers.«arxiv-2110.11243».isCompact_valuationBall_neg`: compactness of $B_K(-R)$ for
  $R \in \mathbb{N}$.
* `Papers.«arxiv-2110.11243».memLp_indicator_reducingSubspace`: membership of
  $\mathbf{1}_E$ in $H^s(K)$ for measurable $E \subseteq B_K(-R)$.
* `Papers.«arxiv-2110.11243».bessel_fine_energy_lintegral_bound`: uniform $L^2$ Bessel energy bound
  $\sum_{j=0}^\infty \int_{\Omega \cap B_K(-R)} q^{-2js}
  |\widehat{\psi_\ell}(\mathfrak{p}^{-j}\omega)|^2\,d\omega \le B \int_{\Omega \cap B_K(-R)}
  (1 + |\omega|^2)^{-s}\,d\omega$.
* `Papers.«arxiv-2110.11243».cosetCell`: the ultrametric coset ball
  $\mathfrak{p}^M u(m) + \mathfrak{p}^M \mathcal{O}_K$.
* `Papers.«arxiv-2110.11243».ae_eq_zero_of_setIntegral_cosetCell_eq_zero`: Dynkin $\pi$-$\lambda$
  localization showing that an integrable function on $B_K(-R)$ whose integral vanishes on every
  coset cell $\mathfrak{p}^M u(m) + \mathfrak{p}^M \mathcal{O}_K$ ($m < q^{R+M}$) vanishes a.e.
  on $B_K(-R)$.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section SobolevLocalization

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

omit [MeasurableSpace K] [BorelSpace K] in
/-- Compactness of the valuation ball $B_K(-R) = \mathfrak{p}^{-R}\mathcal{O}_K$. -/
lemma isCompact_valuationBall_neg {π : Kˣ} (hπ : IsUniformizer K π) (R : ℕ) :
    IsCompact (valuationBall K (-(R : ℤ))) := by
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
  have hO_comp : IsCompact (𝒪[K] : Set K) := by
    have hrange : (𝒪[K] : Set K) = Set.range ((↑) : 𝒪[K] → K) := by
      ext x; simp
    rw [hrange]
    exact isCompact_range continuous_subtype_val
  exact hO_comp.smul ((π ^ (-(R : ℤ)) : Kˣ) : K)

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
/-- Uniform upper bound on $(1 + |\omega|^2)^s$ over $\omega \in B_K(-R)$. -/
lemma sobolevWeight_le_on_valuationBall {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (R : ℕ) {ω : K} (hball : ω ∈ valuationBall K (-(R : ℤ))) :
    sobolevWeight K s ω ≤ max 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ s) := by
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  have hcard : Nat.card 𝓀[K] = p ^ c := hζ.1
  have habs_le : (normalizedAbsoluteValue K ω : ℝ) ≤ (p ^ c : ℝ) ^ R := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
      mem_smul_set] at hball
    rcases hball with ⟨z, hz, rfl⟩
    have hpi_neg : ((π ^ (-(R : ℤ)) : Kˣ) : K) = ((ϖ : K) ^ R)⁻¹ := by
      rw [zpow_neg, Units.val_inv_eq_inv_val, zpow_natCast, Units.val_pow_eq_pow_val, hϖ_eq]
    change (normalizedAbsoluteValue K (((π ^ (-(R : ℤ)) : Kˣ) : K) * z) : ℝ) ≤
      (p ^ c : ℝ) ^ R
    rw [hpi_neg, map_mul, map_inv₀, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hcard]
    have hz_le : (normalizedAbsoluteValue K z : ℝ) ≤ 1 := by
      exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one z).mp hz
    push_cast; rw [inv_pow, inv_inv]
    exact (mul_le_mul_of_nonneg_left hz_le (by positivity)).trans_eq (mul_one _)
  have h1 : 1 ≤ 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (normalizedAbsoluteValue K ω : ℝ)]
  have h2 : 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 ≤ 1 + ((p ^ c : ℝ) ^ R) ^ 2 := by
    have ha0 : 0 ≤ (normalizedAbsoluteValue K ω : ℝ) :=
      Rat.cast_nonneg.mpr (NNRat.coe_nonneg (normalizedAbsoluteValue K ω))
    have hqR0 : 0 ≤ (p ^ c : ℝ) ^ R := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr habs_le) (add_nonneg hqR0 ha0)]
  by_cases hs : 0 ≤ s
  · exact (Real.rpow_le_rpow (by positivity) h2 hs).trans (le_max_right 1 _)
  · push Not at hs
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) h1 hs.le).trans
      (by rw [Real.one_rpow]; exact le_max_left 1 _)

omit [CharP K p] in
/-- Indicator of a measurable subset $E \subseteq B_K(-R)$ lies in $H^s(K)$. -/
lemma memLp_indicator_reducingSubspace {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {E : Set K} (hE : MeasurableSet E) (R : ℕ)
    (hE_ball : E ⊆ valuationBall K (-(R : ℤ))) :
    MemLp (E.indicator (fun _ : K ↦ (1 : ℂ))) 2 (sobolevFreqMeasure K s) := by
  have hfin : sobolevFreqMeasure K s E < ∞ := by
    rw [sobolevFreqMeasure_apply s hE]
    let W : ℝ := max 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ s)
    calc ∫⁻ ω in E, ENNReal.ofReal (sobolevWeight K s ω) ∂(localAddHaar K)
      _ ≤ ∫⁻ _ in E, ENNReal.ofReal W ∂(localAddHaar K) :=
            setLIntegral_mono' hE fun ω hω ↦
              ENNReal.ofReal_le_ofReal (sobolevWeight_le_on_valuationBall hζ hπ s R (hE_ball hω))
      _ = ENNReal.ofReal W * localAddHaar K E := setLIntegral_const E (ENNReal.ofReal W)
      _ ≤ ENNReal.ofReal W * localAddHaar K (valuationBall K (-(R : ℤ))) :=
            mul_le_mul_right (measure_mono hE_ball) _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (isCompact_valuationBall_neg hπ R).measure_lt_top
  exact memLp_indicator_const 2 hE.nullMeasurableSet (1 : ℂ) (Or.inr hfin.ne)

omit [CharP K p] in
/-- Weight-compensated indicator $\mathbf{1}_E(\omega)(1 + |\omega|^2)^{-s}$ lies in $H^s(K)$
for measurable $E \subseteq B_K(-R)$, with $\|g\|_{H^s(K)}^2 = \mu_{-s}(E)$. -/
lemma memLp_indicator_weight_neg_reducingSubspace {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {E : Set K} (hE : MeasurableSet E) (R : ℕ)
    (hE_ball : E ⊆ valuationBall K (-(R : ℤ))) :
    MemLp (E.indicator (fun ω : K ↦ ((sobolevWeight K (-s) ω : ℝ) : ℂ))) 2
      (sobolevFreqMeasure K s) := by
  let W_neg : ℝ := max 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ (-s))
  have haesm : AEStronglyMeasurable
      (E.indicator (fun ω : K ↦ ((sobolevWeight K (-s) ω : ℝ) : ℂ)))
      (sobolevFreqMeasure K s) :=
    ((Complex.continuous_ofReal.measurable.comp
      (sobolevWeight_measurable (-s))).indicator hE).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have h1_memLp := memLp_indicator_reducingSubspace hζ hπ (s := s) hE R hE_ball
  have hint1 := h1_memLp.integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hint1
  refine (hint1.mul_const (W_neg ^ 2)).mono' (haesm.norm.pow 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hω : ω ∈ E
  · simp only [Set.indicator_of_mem hω, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeight_pos (-s) ω).le, norm_one, one_pow, one_mul]
    exact pow_le_pow_left₀ (sobolevWeight_pos (-s) ω).le
      (sobolevWeight_le_on_valuationBall hζ hπ (-s) R (hE_ball hω)) 2
  · simp [Set.indicator_of_notMem hω]

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
/-- Every integer coset $u(m) + \mathcal{O}_K$ with $m < q^R$ is contained in $B_K(-R)$. -/
lemma cosetRep_vadd_integer_subset_valuationBall {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (R m : ℕ) (hm : m < (p ^ c) ^ R) :
    cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K) ⊆ valuationBall K (-(R : ℤ)) := by
  intro ω hω
  rw [Set.mem_vadd_set] at hω
  rcases hω with ⟨z, hz, rfl⟩
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)), mem_smul_set]
  have hpiR_int : ((π ^ (R : ℤ) : Kˣ) : K) ∈ 𝒪[K] := by
    rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, _, hϖπ⟩
    rw [zpow_natCast, Units.val_pow_eq_pow_val, ← hϖπ]
    exact pow_mem ϖ.2 _
  have hsum_mem : ((π ^ (R : ℤ) : Kˣ) : K) * (cosetRep p c ζ π m + z) ∈ 𝒪[K] := by
    rw [mul_add]
    exact add_mem (uniformizer_pow_mul_cosetRep_mem_integer hζ hπ R m hm) (mul_mem hpiR_int hz)
  refine ⟨_, hsum_mem, ?_⟩
  change ((π ^ (-(R : ℤ)) : Kˣ) : K) * (((π ^ (R : ℤ) : Kˣ) : K) * (cosetRep p c ζ π m + z)) =
    cosetRep p c ζ π m +ᵥ z
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_mul, vadd_eq_add]

/-- Single-coset $L^2(E_m)$ Bessel energy bound for measurable
$E_m \subseteq \Omega \cap (u(m) + \mathcal{O}_K)$ ($m < q^R$). -/
theorem bessel_fine_energy_coset_lintegral_bound {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (hoff : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψ l : K → ℂ)))
    {Ω : Set K} {B : ℝ}
    (hbess : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B)
    (R m : ℕ) (hm : m < (p ^ c) ^ R) {E_m : Set K} (hEm_meas : MeasurableSet E_m)
    (hEm_Omega : E_m ⊆ Ω) (hEm_coset : E_m ⊆ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K))
    (l : Fin L) :
    (∑' j : ℕ, ∫⁻ ω in E_m,
      ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
        ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) ≤
      ENNReal.ofReal B * sobolevFreqMeasure K (-s) E_m := by
  have hB_pos : 0 < B := hbess.1
  have hEm_ball : E_m ⊆ valuationBall K (-(R : ℤ)) :=
    hEm_coset.trans (cosetRep_vadd_integer_subset_valuationBall hζ hπ R m hm)
  let g_fn : K → ℂ := E_m.indicator (fun ω : K ↦ ((sobolevWeight K (-s) ω : ℝ) : ℂ))
  have hg_memLp := memLp_indicator_weight_neg_reducingSubspace hζ hπ (s := s) hEm_meas R hEm_ball
  let g : SobolevFreqSpace K s := hg_memLp.toLp g_fn
  have hg_ae : (g : K → ℂ) =ᵐ[localAddHaar K] g_fn :=
    (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq (MemLp.coeFn_toLp hg_memLp)
  have hg_sub : g ∈ reducingSubspace K s Ω := mem_reducingSubspace_iff.mpr
    (hg_ae.mono fun ω hω hnot ↦ by
      rw [hω]; exact Set.indicator_of_notMem (fun hmem ↦ hnot (hEm_Omega hmem)) _)
  have hint_w : IntegrableOn (sobolevWeight K (-s)) E_m (localAddHaar K) :=
    IntegrableOn.of_bound
      ((measure_mono hEm_ball).trans_lt (isCompact_valuationBall_neg hπ R).measure_lt_top)
      (sobolevWeight_measurable (-s)).aestronglyMeasurable
      (max 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ (-s)))
      ((ae_restrict_mem hEm_meas).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sobolevWeight_pos (-s) ω).le]
        exact sobolevWeight_le_on_valuationBall hζ hπ (-s) R (hEm_ball hω))
  have hg_norm_sq : ENNReal.ofReal (‖g‖ ^ 2) = sobolevFreqMeasure K (-s) E_m := by
    have hnorm_eq : ‖g‖ ^ 2 = (sobolevFreqMeasure K (-s) E_m).toReal := by
      rw [sobolevFreqSpace_norm_sq]
      have h1 : (∫ ω, ‖(g : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K)) =
          ∫ ω in E_m, sobolevWeight K (-s) ω ∂(localAddHaar K) := by
        rw [← integral_indicator hEm_meas]
        refine integral_congr_ae (hg_ae.mono fun ω hω ↦ ?_)
        dsimp only
        rw [hω]
        by_cases hmem : ω ∈ E_m
        · simp only [g_fn, Set.indicator_of_mem hmem, Complex.norm_real,
            Real.norm_of_nonneg (sobolevWeight_pos (-s) ω).le]
          calc sobolevWeight K (-s) ω ^ 2 * sobolevWeight K s ω
            _ = sobolevWeight K (-s) ω * (sobolevWeight K s ω * sobolevWeight K (-s) ω) := by
                  ring
            _ = sobolevWeight K (-s) ω := by rw [sobolevWeight_mul_neg, mul_one]
        · simp [g_fn, Set.indicator_of_notMem hmem]
      rw [h1, sobolevFreqMeasure_apply (-s) hEm_meas,
        ← ofReal_integral_eq_lintegral_ofReal hint_w
          (Filter.Eventually.of_forall fun ω ↦ (sobolevWeight_pos (-s) ω).le),
        ENNReal.toReal_ofReal
          (setIntegral_nonneg hEm_meas fun ω _ ↦ (sobolevWeight_pos (-s) ω).le)]
    rw [hnorm_eq, ENNReal.ofReal_toReal]
    rw [sobolevFreqMeasure_apply (-s) hEm_meas]
    exact ((setLIntegral_mono' hEm_meas fun ω hω ↦
      ENNReal.ofReal_le_ofReal
        (sobolevWeight_le_on_valuationBall hζ hπ (-s) R (hEm_ball hω))).trans_lt
      (by
        rw [setLIntegral_const (μ := localAddHaar K)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_mono hEm_ball).trans_lt (isCompact_valuationBall_neg hπ R).measure_lt_top))).ne
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun J ↦ ?_
  have hbess_g := hbess.2 ⟨g, hg_sub⟩
  have hfin_bound :
      (∑ j ∈ Finset.range J, ∫⁻ ω in E_m,
        ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
          ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) ≤
      ENNReal.ofReal (B * ‖g‖ ^ 2) := by
    have h_each_j (j : ℕ) :
        (∫⁻ ω in E_m,
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) =
        ENNReal.ofReal (∑' k : ℕ,
          ‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) := by
      have hψ_meas : Measurable (Ψ l : K → ℂ) := (Lp.stronglyMeasurable (Ψ l)).measurable
      have h_int_fin :
          IntegrableOn (fun ω : K ↦ ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) E_m (localAddHaar K) := by
        let u_neg : Kˣ := π ^ (-(j : ℤ))
        have hemb : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
          (Homeomorph.mulLeft₀ (u_neg : K) (Units.ne_zero u_neg)).measurableEmbedding
        have hψ_w : Integrable (fun η : K ↦ ‖(Ψ l : K → ℂ) η‖ ^ 2 * sobolevWeight K s η)
            (localAddHaar K) :=
          integrable_sq_mul_sobolevWeight (Ψ l)
        have hψ_comp : Integrable
            (fun ω : K ↦ ‖(Ψ l : K → ℂ) ((u_neg : K) * ω)‖ ^ 2 *
              sobolevWeight K s ((u_neg : K) * ω)) (localAddHaar K) := by
          change Integrable ((fun η : K ↦ ‖(Ψ l : K → ℂ) η‖ ^ 2 * sobolevWeight K s η) ∘
            fun ω : K ↦ (u_neg : K) * ω) (localAddHaar K)
          rw [← hemb.integrable_map_iff, map_mulLeft_units_zpow_haar hζ hπ j]
          exact hψ_w.smul_measure ENNReal.coe_ne_top
        let c_min : ℝ := min 1 ((1 + ((p ^ c : ℝ) ^ (R + j)) ^ 2) ^ s)
        have hc_pos : 0 < c_min := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) s)
        rw [← integrable_indicator_iff hEm_meas]
        have hmeas_norm : Measurable (fun ω : K ↦
            ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) :=
          (hψ_meas.comp (measurable_const.mul measurable_id)).norm.pow_const 2
        refine ((hψ_comp.div_const c_min).const_mul
          ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s))).mono'
          ((Measurable.const_mul hmeas_norm _).indicator hEm_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ E_m
        · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ hc_pos]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hu_ball : (u_neg : K) * ω ∈ valuationBall K (-((R + j : ℕ) : ℤ)) := by
            have hb := hEm_ball hω
            rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
              mem_smul_set] at hb
            rcases hb with ⟨z, hz, hzeq⟩
            rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-((R + j : ℕ) : ℤ)),
              mem_smul_set]
            refine ⟨z, hz, ?_⟩
            change ((π ^ (-((R + j : ℕ) : ℤ)) : Kˣ) : K) * z = (u_neg : K) * ω
            rw [← hzeq]
            change ((π ^ (-((R + j : ℕ) : ℤ)) : Kˣ) : K) * z =
              ((π ^ (-(j : ℤ)) : Kˣ) : K) * (((π ^ (-(R : ℤ)) : Kˣ) : K) * z)
            rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
            congr 3; push_cast; ring
          rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
          have habs_le : (normalizedAbsoluteValue K ((u_neg : K) * ω) : ℝ) ≤
              (p ^ c : ℝ) ^ (R + j) := by
            rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-((R + j : ℕ) : ℤ)),
              mem_smul_set] at hu_ball
            rcases hu_ball with ⟨z, hz, hzeq⟩
            have hpi_neg : ((π ^ (-((R + j : ℕ) : ℤ)) : Kˣ) : K) = ((ϖ : K) ^ (R + j))⁻¹ := by
              rw [zpow_neg, Units.val_inv_eq_inv_val, zpow_natCast,
                Units.val_pow_eq_pow_val, ← hϖ_eq]
            rw [← hzeq]
            change (normalizedAbsoluteValue K (((π ^ (-((R + j : ℕ) : ℤ)) : Kˣ) : K) * z) : ℝ) ≤
              (p ^ c : ℝ) ^ (R + j)
            rw [hpi_neg, map_mul, map_inv₀, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr,
              hζ.1]
            have hz_le : (normalizedAbsoluteValue K z : ℝ) ≤ 1 := by
              exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one z).mp hz
            push_cast; rw [inv_pow, inv_inv]
            exact (mul_le_mul_of_nonneg_left hz_le (by positivity)).trans_eq (mul_one _)
          have h1 : 1 ≤ 1 + (normalizedAbsoluteValue K ((u_neg : K) * ω) : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (normalizedAbsoluteValue K ((u_neg : K) * ω) : ℝ)]
          have h2 : 1 + (normalizedAbsoluteValue K ((u_neg : K) * ω) : ℝ) ^ 2 ≤
              1 + ((p ^ c : ℝ) ^ (R + j)) ^ 2 := by
            have ha0 : 0 ≤ (normalizedAbsoluteValue K ((u_neg : K) * ω) : ℝ) :=
              Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)
            have hq0 : 0 ≤ (p ^ c : ℝ) ^ (R + j) := by positivity
            nlinarith [mul_nonneg (sub_nonneg.mpr habs_le) (add_nonneg hq0 ha0)]
          by_cases hs : 0 ≤ s
          · exact (min_le_left 1 _).trans (Real.one_le_rpow h1 hs)
          · push Not at hs
            exact (min_le_right 1 _).trans (Real.rpow_le_rpow_of_nonpos (by positivity) h2 hs.le)
        · rw [Set.indicator_of_notMem hω, norm_zero]
          exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (sq_nonneg _)
            (sobolevWeight_pos s _).le) hc_pos.le)
      rw [← ofReal_integral_eq_lintegral_ofReal h_int_fin
        (Filter.Eventually.of_forall fun _ ↦ by positivity)]
      congr 1
      let ind_fn : K → ℂ := E_m.indicator (fun _ : K ↦ (1 : ℂ))
      have hind_fn_meas : Measurable ind_fn := measurable_const.indicator hEm_meas
      have hind_fn_supp : ∀ ω, ω ∉ valuationBall K (-(R : ℤ)) → ind_fn ω = 0 := fun ω hω ↦
        Set.indicator_of_notMem (fun hmem ↦ hω (hEm_ball hmem)) _
      have hind_fn_bdd : ∀ ω, ‖ind_fn ω‖ ≤ 1 := fun ω ↦ by
        by_cases hω : ω ∈ E_m
        · simp [ind_fn, Set.indicator_of_mem hω]
        · simp [ind_fn, Set.indicator_of_notMem hω]
      have hinner_eq (k : ℕ) :
          ‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 =
          ‖((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            ∫ ω, ind_fn ω * star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
              charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)
              ∂(localAddHaar K)‖ ^ 2 := by
        congr 2
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hg_ae] with ω hgw
        have hprod_ind : g_fn ω * ((sobolevWeight K s ω : ℝ) : ℂ) = ind_fn ω := by
          by_cases hω : ω ∈ E_m
          · simp only [g_fn, ind_fn, Set.indicator_of_mem hω]
            rw [mul_comm]
            exact_mod_cast sobolevWeight_mul_neg s ω
          · simp [g_fn, ind_fn, Set.indicator_of_notMem hω]
        calc (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
              ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
              star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
              charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              ((sobolevWeight K s ω : ℝ) : ℂ)
          _ = ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
                ((g_fn ω * ((sobolevWeight K s ω : ℝ) : ℂ)) *
                  star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
                  charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) := by
                rw [hgw]; ring
          _ = _ := by rw [hprod_ind]
      set u_pos : Kˣ := π ^ (j : ℤ)
      set u_neg : Kˣ := π ^ (-(j : ℤ))
      have hu_cancel : ∀ ω : K, (u_pos : K) * ((u_neg : K) * ω) = ω := fun ω ↦ by
        dsimp [u_neg, u_pos]
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
          one_mul]
      let h₁ : K → ℂ := fun η ↦ (Ψ l : K → ℂ) η * star (ind_fn ((u_pos : K) * η))
      have hh₁_supp : ∀ η, η ∉ valuationBall K (-((R + j : ℕ) : ℤ)) → h₁ η = 0 := by
        intro η hη
        have hnot : (u_pos : K) * η ∉ valuationBall K (-(R : ℤ)) := by
          intro hmem
          apply hη
          rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
            mem_smul_set] at hmem
          rcases hmem with ⟨z, hz, hzeq⟩
          rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-((R + j : ℕ) : ℤ)),
            mem_smul_set]
          refine ⟨z, hz, ?_⟩
          change ((π ^ (-(R : ℤ)) : Kˣ) : K) * z = (u_pos : K) * η at hzeq
          have hmul := congrArg ((u_neg : K) * ·) hzeq
          have huneg_upos : (u_neg : K) * (u_pos : K) = 1 := by
            dsimp [u_neg, u_pos]
            rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
          have hmul_rhs : (u_neg : K) * ((u_pos : K) * η) = η := by
            rw [← mul_assoc, huneg_upos, one_mul]
          rw [hmul_rhs] at hmul
          change ((π ^ (-((R + j : ℕ) : ℤ)) : Kˣ) : K) * z = η
          rw [← hmul, ← mul_assoc]
          dsimp [u_neg]
          rw [← Units.val_mul, ← zpow_add]
          have hexp : (-((R : ℤ) + (j : ℤ))) = -(j : ℤ) + -(R : ℤ) := by ring
          rw [hexp]
        simp [h₁, hind_fn_supp _ hnot]
      have hh₁_memLp (m : ℕ) :
          MemLp (fun η ↦ h₁ (η + cosetRep p c ζ π m)) 2 (integerAddHaar K) := by
        dsimp only [h₁]
        exact memLp_mul_bounded_translate_integer hζ hπ (Ψ l)
          (hind_fn_meas.comp (measurable_const_mul (u_pos : K)))
          (fun η ↦ hind_fn_bdd _) m
      have hcorr := periodized_correlation_identity hζ hπ (R + j)
        hh₁_supp hh₁_supp hh₁_memLp hh₁_memLp
      have hcov (F : K → ℂ) :
          (∫ ω, F ((u_neg : K) * ω) ∂(localAddHaar K)) =
            (((p ^ c : ℝ)⁻¹) ^ j : ℂ) * ∫ η, F η ∂(localAddHaar K) := by
        have hemb : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
          (Homeomorph.mulLeft₀ (u_neg : K) (Units.ne_zero u_neg)).measurableEmbedding
        rw [← hemb.integral_map, map_mulLeft_units_zpow_haar hζ hπ j, integral_smul_measure]
        simp [ENNReal.toReal_pow, ENNReal.toReal_inv, Complex.real_smul]
      have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
      have hterm_c :
          (fun k : ℕ ↦
            ((‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
              ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
              star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
              charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 : ℝ) : ℂ)) =
          fun k : ℕ ↦
            ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
              ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ)) *
              ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
               star (∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
                 ∂(localAddHaar K))) := by
        ext k
        rw [hinner_eq k]
        have h1 :
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
              ∫ ω, ind_fn ω * star ((Ψ l : K → ℂ) ((u_neg : K) * ω)) *
                charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω) ∂(localAddHaar K) =
            star (((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
              ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
                ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
                  ∂(localAddHaar K))) := by
          have hq_star : star ((((p ^ c : ℝ)⁻¹) ^ j : ℂ)) = (((p ^ c : ℝ)⁻¹) ^ j : ℂ) := by
            norm_cast; simp
          have hsc_star : star ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) =
              ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) := by simp
          calc ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
                ∫ ω, ind_fn ω * star ((Ψ l : K → ℂ) ((u_neg : K) * ω)) *
                  charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω) ∂(localAddHaar K)
            _ = ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
                  star ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
                    ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
                      ∂(localAddHaar K)) := by
                  congr 1
                  rw [star_mul, hq_star, mul_comm, Complex.star_def, ← integral_conj,
                    ← hcov (fun η ↦ (starRingEnd ℂ)
                      (h₁ η * (starRingEnd ℂ) ((charPairing hζ hπ (cosetRep p c ζ π k)) η)))]
                  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
                  dsimp only [h₁]
                  simp only [map_mul, Complex.star_def, starRingEnd_self_apply, hu_cancel]
                  ring
            _ = _ := by conv_rhs => rw [star_mul, hsc_star, mul_comm]
        set qinv : ℂ := (((p ^ c : ℝ)⁻¹) ^ j : ℂ)
        set sc : ℂ := ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ)
        have hsc2 : sc * sc * qinv = ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) := by
          dsimp [sc, qinv]
          rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          have hqinv : (((p ^ c : ℝ)⁻¹) ^ j) = (p ^ c : ℝ) ^ (-(j : ℝ)) := by
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq_pos.le]
          rw [hqinv, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
          congr 1; ring
        have hsc_star : star sc = sc := by
          dsimp [sc]; simp
        have hreal_star : star qinv = qinv := by
          dsimp [qinv]
          norm_cast; simp
        calc ((‖sc *
              ∫ ω, ind_fn ω * star ((Ψ l : K → ℂ) ((u_neg : K) * ω)) *
                charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)
                ∂(localAddHaar K)‖ ^ 2 : ℝ) : ℂ)
          _ = (sc *
                ∫ ω, ind_fn ω * star ((Ψ l : K → ℂ) ((u_neg : K) * ω)) *
                  charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)
                  ∂(localAddHaar K)) *
              star (sc *
                ∫ ω, ind_fn ω * star ((Ψ l : K → ℂ) ((u_neg : K) * ω)) *
                  charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)
                  ∂(localAddHaar K)) := by
              rw [Complex.star_def, RCLike.mul_conj]; push_cast; rfl
          _ = star (sc * (qinv *
                  ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
                    ∂(localAddHaar K))) *
              (sc * (qinv *
                  ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
                    ∂(localAddHaar K))) := by rw [h1, star_star]
          _ = (sc * sc * qinv) * (star qinv *
              ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
               star (∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
                 ∂(localAddHaar K)))) := by
              rw [star_mul, star_mul, hsc_star]; ring
          _ = (qinv * ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ)) *
              ((∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) *
               star (∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η)
                 ∂(localAddHaar K))) := by
              rw [hsc2, hreal_star]; ring
      rw [← Complex.ofReal_inj, Complex.ofReal_tsum, hterm_c]
      have hscaled := hcorr.mul_left
        ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ))
      rw [hscaled.tsum_eq]
      have hterm_k (k : ℕ) :
          ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
            ∫ η, h₁ η * star (h₁ (η + cosetRep p c ζ π k)) ∂(localAddHaar K)) =
          ∫ ω, star (ind_fn ω) * ind_fn (ω + (u_pos : K) * cosetRep p c ζ π k) *
            (Ψ l : K → ℂ) ((u_neg : K) * ω) *
            star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π k)) ∂(localAddHaar K) := by
        rw [← hcov (fun η ↦ h₁ η * star (h₁ (η + cosetRep p c ζ π k)))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only [h₁]
        simp only [star_mul, star_star, mul_add, hu_cancel]
        ring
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
      rw [hmul_assoc, integral_const_mul, Complex.ofReal_mul]
      congr 1
      have hsum_k :
          (∑ k ∈ Finset.range ((p ^ c) ^ (R + j)),
            ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
              ∫ η, h₁ η * star (h₁ (η + cosetRep p c ζ π k)) ∂(localAddHaar K))) =
          ∑ r ∈ Finset.range ((p ^ c) ^ R),
            ∫ ω, star (ind_fn ω) * ind_fn (ω + cosetRep p c ζ π r) *
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
              ∂(localAddHaar K) := by
        refine (Finset.sum_congr rfl fun k _ ↦ hterm_k k).trans ?_
        have hpow_split : (p ^ c) ^ (R + j) = (p ^ c) ^ R * (p ^ c) ^ j := pow_add _ R j
        have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
        have hbij :
            (∑ x ∈ Finset.range ((p ^ c) ^ R) ×ˢ Finset.range ((p ^ c) ^ j),
              ∫ ω, star (ind_fn ω) *
                ind_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * x.1 + x.2)) *
                (Ψ l : K → ℂ) ((u_neg : K) * ω) *
                star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * x.1 + x.2)))
                ∂(localAddHaar K)) =
            ∑ k ∈ Finset.range ((p ^ c) ^ R * (p ^ c) ^ j),
              ∫ ω, star (ind_fn ω) * ind_fn (ω + (u_pos : K) * cosetRep p c ζ π k) *
                (Ψ l : K → ℂ) ((u_neg : K) * ω) *
                star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π k)) ∂(localAddHaar K) := by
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
              ∫ ω, star (ind_fn ω) *
                ind_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) *
                (Ψ l : K → ℂ) ((u_neg : K) * ω) *
                star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)))
                ∂(localAddHaar K)) =
            (∫ ω, star (ind_fn ω) *
              ind_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + 0)) *
              (Ψ l : K → ℂ) ((u_neg : K) * ω) *
              star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + 0)))
              ∂(localAddHaar K)) +
            ∑ s_idx ∈ Finset.Ico 1 ((p ^ c) ^ j),
              ∫ ω, star (ind_fn ω) *
                ind_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) *
                (Ψ l : K → ℂ) ((u_neg : K) * ω) *
                star ((Ψ l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)))
                ∂(localAddHaar K) := by
          rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hqj_pos]
          simp
        rw [hsplit_s]
        have hoff_zero :
            (∑ s_idx ∈ Finset.Ico 1 ((p ^ c) ^ j),
              ∫ ω, star (ind_fn ω) *
                ind_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) *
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
          calc star (ind_fn ω) *
                ind_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) *
                (Ψ l : K → ℂ) ((u_neg : K) * ω) *
                star ((Ψ l : K → ℂ)
                  ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s_idx))
            _ = star (ind_fn ω) *
                  ind_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s_idx)) *
                  ((Ψ l : K → ℂ) ((u_neg : K) * ω) *
                    star ((Ψ l : K → ℂ)
                      ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s_idx))) := by ring
            _ = 0 := by rw [hω, mul_zero]
        rw [hoff_zero, add_zero]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        have h1 : (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r) = cosetRep p c ζ π r :=
          cosetRep_mul_pow_eq (hc := hc) ζ π j r
        have h2 : (u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r) =
            (u_neg : K) * (ω + cosetRep p c ζ π r) := by
          have hmul := cosetRep_mul_pow_add p c hc ζ π r j 0 hqj_pos
          rw [add_zero, cosetRep_zero, add_zero] at hmul
          rw [mul_comm ((p ^ c) ^ j) r, hmul]; dsimp [u_neg]; ring
        rw [add_zero, h1, h2]
      rw [hsum_k]
      have hpos_qR : 0 < (p ^ c) ^ R := pow_pos (pow_pos (Fact.out : p.Prime).pos c) R
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hpos_qR]
      simp only [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton]
      have hr_ge1 :
          (∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
            ∫ ω, star (ind_fn ω) * ind_fn (ω + cosetRep p c ζ π r) *
              (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
              ∂(localAddHaar K)) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hωE : ω ∈ E_m
        · have hnot_r : ω + cosetRep p c ζ π r ∉ E_m := by
            intro hmem
            have h1 := hEm_coset hωE
            have h2 := hEm_coset hmem
            rw [Set.mem_vadd_set] at h1 h2
            rcases h1 with ⟨z₁, hz₁, hz₁_eq⟩
            rcases h2 with ⟨z₂, hz₂, hz₂_eq⟩
            have hdiff : cosetRep p c ζ π r - cosetRep p c ζ π 0 = z₂ - z₁ := by
              rw [cosetRep_zero, sub_zero]
              rw [vadd_eq_add] at hz₁_eq hz₂_eq
              linear_combination hz₁_eq - hz₂_eq
            have hr0 := (cosetRep_sub_mem_integer_iff hζ hπ r 0).mp (hdiff ▸ sub_mem hz₂ hz₁)
            omega
          simp [ind_fn, Set.indicator_of_notMem hnot_r]
        · simp [ind_fn, Set.indicator_of_notMem hωE]
      rw [hr_ge1]
      simp only [cosetRep_zero, add_zero]
      have hr0_eq :
          (∫ ω, star (ind_fn ω) * ind_fn ω *
            (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) ∂(localAddHaar K)) =
          ((∫ ω in E_m, ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2
            ∂(localAddHaar K) : ℝ) : ℂ) := by
        rw [← integral_indicator hEm_meas, ← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hmem : ω ∈ E_m
        · simp [ind_fn, Set.indicator_of_mem hmem, RCLike.mul_conj]
        · simp [ind_fn, Set.indicator_of_notMem hmem]
      exact hr0_eq.symm
    have hsum_j :
        (∑ j ∈ Finset.range J, ∫⁻ ω in E_m,
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) =
        ENNReal.ofReal
          (∑ j ∈ Finset.range J, ∑' k : ℕ,
            ‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
              ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
              star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
              charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) := by
      simp_rw [h_each_j]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ tsum_nonneg fun k ↦ sq_nonneg _)]
    rw [hsum_j]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 :
        (∑ j ∈ Finset.range J, ∑' k : ℕ,
          ‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤
        ∑' j : ℕ, ∑' k : ℕ,
          ‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 :=
      Summable.sum_le_tsum (Finset.range J) (fun j _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
        (hbess_g.2.2.1 l)
    have h2 :
        (∑' j : ℕ, ∑' k : ℕ,
          ‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤
        ∑ l' : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          ‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            star ((Ψ l' : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 :=
      Finset.single_le_sum (f := fun l' : Fin L ↦ ∑' j : ℕ, ∑' k : ℕ,
          ‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            star ((Ψ l' : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2)
        (fun l' _ ↦ tsum_nonneg fun j ↦ tsum_nonneg fun k ↦ sq_nonneg _)
        (Finset.mem_univ l)
    have h3 :
        (∑ l' : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          ‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            star ((Ψ l' : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤ B * ‖g‖ ^ 2 := by
      have htot := hbess_g.2.2.2
      have hnonneg :
          0 ≤ ∑' k : ℕ,
            ‖∫ ω, (((⟨g, hg_sub⟩ : reducingSubspace K s Ω) : SobolevFreqSpace K s) : K → ℂ) ω *
              star ((ψ₀ : K → ℂ) ω) *
              charPairing hζ hπ (cosetRep p c ζ π k) ω *
              ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 :=
        tsum_nonneg fun _ ↦ sq_nonneg _
      linarith
    exact h1.trans (h2.trans h3)
  calc (∑ j ∈ Finset.range J, ∫⁻ ω in E_m,
        ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
          ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K))
    _ ≤ ENNReal.ofReal (B * ‖g‖ ^ 2) := hfin_bound
    _ = ENNReal.ofReal B * ENNReal.ofReal (‖g‖ ^ 2) := ENNReal.ofReal_mul hB_pos.le
    _ = ENNReal.ofReal B * sobolevFreqMeasure K (-s) E_m := by rw [hg_norm_sq]

/-- Uniform $L^2(\Omega \cap B_K(-R))$ Bessel energy bound across all dilation scales $j \ge 0$
for a Bessel family $X^s(\psi_0; \Psi)$ on $FH^s(\Omega)$ with vanishing self-correlation
off-residue cross-terms:
$$\sum_{j=0}^\infty \int_{\Omega \cap B_K(-R)} q^{-2js}
|\widehat{\psi_\ell}(\mathfrak{p}^{-j}\omega)|^2\,d\omega \le
B \int_{\Omega \cap B_K(-R)} (1 + |\omega|^2)^{-s}\,d\omega.$$ -/
theorem bessel_fine_energy_lintegral_bound {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (hoff : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψ l : K → ℂ)))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B : ℝ}
    (hbess : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B)
    (R : ℕ) (l : Fin L) :
    (∑' j : ℕ, ∫⁻ ω in Ω ∩ valuationBall K (-(R : ℤ)),
      ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
        ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) ≤
      ENNReal.ofReal B * sobolevFreqMeasure K (-s) (Ω ∩ valuationBall K (-(R : ℤ))) := by
  have hO_meas : MeasurableSet (𝒪[K] : Set K) := Valuation.isOpen_integer.measurableSet
  let S := Finset.range ((p ^ c) ^ R)
  let E_m (m : ℕ) : Set K := Ω ∩ (cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K))
  have hEm_meas (m : ℕ) : MeasurableSet (E_m m) := hΩ.inter (hO_meas.const_vadd _)
  have hdisj : (S : Set ℕ).PairwiseDisjoint E_m := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    rcases h₁ with ⟨_, h₁c⟩
    rcases h₂ with ⟨_, h₂c⟩
    rw [Set.mem_vadd_set] at h₁c h₂c
    rcases h₁c with ⟨z₁, hz₁, hz₁_eq⟩
    rcases h₂c with ⟨z₂, hz₂, hz₂_eq⟩
    have hdiff : cosetRep p c ζ π m₁ - cosetRep p c ζ π m₂ = z₂ - z₁ := by
      rw [vadd_eq_add] at hz₁_eq hz₂_eq
      calc cosetRep p c ζ π m₁ - cosetRep p c ζ π m₂
        _ = (cosetRep p c ζ π m₁ + z₁) - (cosetRep p c ζ π m₂ + z₂) + (z₂ - z₁) := by ring
        _ = z₂ - z₁ := by rw [hz₁_eq, hz₂_eq, sub_self, zero_add]
    exact hne ((cosetRep_sub_mem_integer_iff hζ hπ m₁ m₂).mp (hdiff ▸ sub_mem hz₂ hz₁))
  have hE_eq : Ω ∩ valuationBall K (-(R : ℤ)) = ⋃ m ∈ S, E_m m := by
    ext ω
    simp only [mem_inter_iff, mem_iUnion, S, Finset.mem_range, E_m]
    constructor
    · rintro ⟨hωΩ, hωB⟩
      exact ⟨cosetIndex hζ hπ ω,
        ⟨cosetIndex_lt_of_mem_valuationBall hζ hπ R hωB,
          hωΩ, mem_vadd_integer_cosetIndex hζ hπ ω⟩⟩
    · rintro ⟨m, hm, hωΩ, hωC⟩
      exact ⟨hωΩ, cosetRep_vadd_integer_subset_valuationBall hζ hπ R m hm hωC⟩
  rw [hE_eq]
  have hsplit_j (j : ℕ) :
      (∫⁻ ω in ⋃ m ∈ S, E_m m,
        ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
          ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) =
      ∑ m ∈ S, ∫⁻ ω in E_m m,
        ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
          ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K) :=
    lintegral_biUnion_finset hdisj (fun m _ ↦ hEm_meas m) _
  simp_rw [hsplit_j]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun J ↦ ?_
  rw [Finset.sum_comm]
  have hmeas_union :
      sobolevFreqMeasure K (-s) (⋃ m ∈ S, E_m m) = ∑ m ∈ S, sobolevFreqMeasure K (-s) (E_m m) :=
    measure_biUnion_finset hdisj (fun m _ ↦ hEm_meas m)
  rw [hmeas_union, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  exact (sum_le_tsum (Finset.range J)).trans
    (bessel_fine_energy_coset_lintegral_bound hζ hπ ψ₀ Ψ hoff hbess R m hm
      (hEm_meas m) inter_subset_left inter_subset_right l)

/-! ### Ultrametric Coset Cells and $\pi$-$\lambda$ Localization -/

/-- The ultrametric coset ball $\mathfrak{p}^M u(m) + \mathfrak{p}^M \mathcal{O}_K$ of level
$M \in \mathbb{N}$ and index $m \in \mathbb{N}$. -/
def cosetCell {hc : 0 < c} {ζ : Fin c → K} (_hζ : IsResidueBasisLifts K p hc ζ)
    {π : Kˣ} (_hπ : IsUniformizer K π) (M m : ℕ) : Set K :=
  ((π ^ (M : ℤ) : Kˣ) : K) * cosetRep p c ζ π m +ᵥ
    (((π ^ (M : ℤ) : Kˣ) : K) • (𝒪[K] : Set K))

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
theorem cosetCell_def {hc : 0 < c} {ζ : Fin c → K} (hζ : IsResidueBasisLifts K p hc ζ)
    {π : Kˣ} (hπ : IsUniformizer K π) (M m : ℕ) :
    cosetCell hζ hπ M m =
      ((π ^ (M : ℤ) : Kˣ) : K) * cosetRep p c ζ π m +ᵥ
        (((π ^ (M : ℤ) : Kˣ) : K) • (𝒪[K] : Set K)) := rfl

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma isOpen_cosetCell {hc : 0 < c} {ζ : Fin c → K} (hζ : IsResidueBasisLifts K p hc ζ)
    {π : Kˣ} (hπ : IsUniformizer K π) (M m : ℕ) :
    IsOpen (cosetCell hζ hπ M m) := by
  rw [cosetCell_def]
  exact (Valuation.isOpen_integer.smul₀ (π ^ (M : ℤ)).ne_zero).vadd _

omit [CharP K p] in
lemma measurableSet_cosetCell {hc : 0 < c} {ζ : Fin c → K} (hζ : IsResidueBasisLifts K p hc ζ)
    {π : Kˣ} (hπ : IsUniformizer K π) (M m : ℕ) :
    MeasurableSet (cosetCell hζ hπ M m) :=
  (isOpen_cosetCell hζ hπ M m).measurableSet

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma cosetCell_eq_vadd_of_mem {hc : 0 < c} {ζ : Fin c → K} (hζ : IsResidueBasisLifts K p hc ζ)
    {π : Kˣ} (hπ : IsUniformizer K π) {M m : ℕ} {x : K} (hx : x ∈ cosetCell hζ hπ M m) :
    cosetCell hζ hπ M m = x +ᵥ (((π ^ (M : ℤ) : Kˣ) : K) • (𝒪[K] : Set K)) := by
  rw [cosetCell_def, Set.mem_vadd_set] at hx
  rcases hx with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  ext w
  simp only [cosetCell_def, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨((π ^ (M : ℤ) : Kˣ) : K) * (y - z), ⟨y - z, sub_mem hy hz, rfl⟩, ?_⟩
    ring
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨((π ^ (M : ℤ) : Kˣ) : K) * (z + y), ⟨z + y, add_mem hz hy, rfl⟩, ?_⟩
    ring

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma cosetCell_inter_eq_empty_or_cosetCell {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (M₁ m₁ M₂ m₂ : ℕ) :
    cosetCell hζ hπ M₁ m₁ ∩ cosetCell hζ hπ M₂ m₂ = ∅ ∨
      cosetCell hζ hπ M₁ m₁ ∩ cosetCell hζ hπ M₂ m₂ = cosetCell hζ hπ M₁ m₁ ∨
      cosetCell hζ hπ M₁ m₁ ∩ cosetCell hζ hπ M₂ m₂ = cosetCell hζ hπ M₂ m₂ := by
  rcases (cosetCell hζ hπ M₁ m₁ ∩ cosetCell hζ hπ M₂ m₂).eq_empty_or_nonempty with hemp | hne
  · exact Or.inl hemp
  · rcases hne with ⟨x, hx₁, hx₂⟩
    have hsub_ball {A B : ℕ} (hAB : A ≤ B) :
        ((π ^ (B : ℤ) : Kˣ) : K) • (𝒪[K] : Set K) ⊆
          ((π ^ (A : ℤ) : Kˣ) : K) • (𝒪[K] : Set K) := by
      intro y hy
      rw [Set.mem_smul_set] at hy ⊢
      rcases hy with ⟨z, hz, rfl⟩
      rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, _, hϖπ⟩
      have hpow_int : ((π ^ ((B - A : ℕ) : ℤ) : Kˣ) : K) ∈ 𝒪[K] := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, ← hϖπ]
        exact pow_mem ϖ.2 _
      refine ⟨_, mul_mem hpow_int hz, ?_⟩
      change ((π ^ (A : ℤ) : Kˣ) : K) * (((π ^ ((B - A : ℕ) : ℤ) : Kˣ) : K) * z) =
        ((π ^ (B : ℤ) : Kˣ) : K) * z
      have hexp : (A : ℤ) + ((B - A : ℕ) : ℤ) = (B : ℤ) := by omega
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, hexp]
    rcases le_total M₁ M₂ with hle | hle
    · right; right
      rw [inter_eq_right, cosetCell_eq_vadd_of_mem hζ hπ hx₁,
        cosetCell_eq_vadd_of_mem hζ hπ hx₂]
      exact Set.vadd_set_mono (hsub_ball hle)
    · right; left
      rw [inter_eq_left, cosetCell_eq_vadd_of_mem hζ hπ hx₁,
        cosetCell_eq_vadd_of_mem hζ hπ hx₂]
      exact Set.vadd_set_mono (hsub_ball hle)

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma cosetCell_subset_valuationBall {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (R M m : ℕ) (hm : m < (p ^ c) ^ (R + M)) :
    cosetCell hζ hπ M m ⊆ valuationBall K (-(R : ℤ)) := by
  intro x hx
  rw [cosetCell_def, Set.mem_vadd_set] at hx
  rcases hx with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)), mem_smul_set]
  have hpiR_mem :
      ((π ^ (R : ℤ) : Kˣ) : K) *
        (((π ^ (M : ℤ) : Kˣ) : K) * cosetRep p c ζ π m +
          ((π ^ (M : ℤ) : Kˣ) : K) * y) ∈ 𝒪[K] := by
    have h1 :
        ((π ^ (R : ℤ) : Kˣ) : K) *
          (((π ^ (M : ℤ) : Kˣ) : K) * cosetRep p c ζ π m +
            ((π ^ (M : ℤ) : Kˣ) : K) * y) =
        ((π ^ ((R + M : ℕ) : ℤ) : Kˣ) : K) * cosetRep p c ζ π m +
          ((π ^ ((R + M : ℕ) : ℤ) : Kˣ) : K) * y := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      congr 2
    rw [h1]
    refine add_mem (uniformizer_pow_mul_cosetRep_mem_integer hζ hπ (R + M) m hm) ?_
    rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, _, hϖπ⟩
    have hpow_int : ((π ^ ((R + M : ℕ) : ℤ) : Kˣ) : K) ∈ 𝒪[K] := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, ← hϖπ]
      exact pow_mem ϖ.2 _
    exact mul_mem hpow_int hy
  refine ⟨((π ^ (R : ℤ) : Kˣ) : K) *
    (((π ^ (M : ℤ) : Kˣ) : K) * cosetRep p c ζ π m + ((π ^ (M : ℤ) : Kˣ) : K) * y),
    hpiR_mem, ?_⟩
  simp only [vadd_eq_add, smul_eq_mul]
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]

omit [MeasurableSpace K] [BorelSpace K] in
lemma cosetCell_disjoint_valuationBall {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (R M m : ℕ) (hm : (p ^ c) ^ (R + M) ≤ m) :
    cosetCell hζ hπ M m ∩ valuationBall K (-(R : ℤ)) = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx_cell hx_ball
  rw [cosetCell_def, Set.mem_vadd_set] at hx_cell
  rcases hx_cell with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  let u_negM : Kˣ := π ^ (-(M : ℤ))
  have hscaled : (u_negM : K) *
      (((π ^ (M : ℤ) : Kˣ) : K) * cosetRep p c ζ π m + ((π ^ (M : ℤ) : Kˣ) : K) * y) =
      cosetRep p c ζ π m + y := by
    dsimp [u_negM]
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, one_mul, one_mul]
  have hidx1 : cosetIndex hζ hπ (cosetRep p c ζ π m + y) = m :=
    cosetIndex_eq_of_sub_mem_integer hζ hπ (by ring_nf; exact hy)
  have hball_M : cosetRep p c ζ π m + y ∈ valuationBall K (-((R + M : ℕ) : ℤ)) := by
    rw [← hscaled]
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
      mem_smul_set] at hx_ball
    rcases hx_ball with ⟨z, hz, hzeq⟩
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-((R + M : ℕ) : ℤ)),
      mem_smul_set]
    refine ⟨z, hz, ?_⟩
    change ((π ^ (-(R : ℤ)) : Kˣ) : K) * z =
      ((π ^ (M : ℤ) : Kˣ) : K) * cosetRep p c ζ π m +ᵥ (((π ^ (M : ℤ) : Kˣ) : K) • y) at hzeq
    rw [vadd_eq_add, smul_eq_mul] at hzeq
    change ((π ^ (-((R + M : ℕ) : ℤ)) : Kˣ) : K) * z = _
    rw [← hzeq, ← mul_assoc]
    dsimp [u_negM]
    rw [← Units.val_mul, ← zpow_add]
    congr 2; ring_nf
  have hlt := cosetIndex_lt_of_mem_valuationBall hζ hπ (R + M) hball_M
  rw [hidx1] at hlt
  omega

omit [MeasurableSpace K] [BorelSpace K] in
lemma valuationBall_eq_biUnion_cosetCell_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (R : ℕ) :
    valuationBall K (-(R : ℤ)) = ⋃ m ∈ Finset.range ((p ^ c) ^ R), cosetCell hζ hπ 0 m := by
  ext ω
  simp only [mem_iUnion, Finset.mem_range, cosetCell_def, Nat.cast_zero, zpow_zero, Units.val_one,
    one_mul, one_smul]
  constructor
  · intro hω
    exact ⟨cosetIndex hζ hπ ω, cosetIndex_lt_of_mem_valuationBall hζ hπ R hω,
      mem_vadd_integer_cosetIndex hζ hπ ω⟩
  · rintro ⟨m, hm, hω⟩
    exact cosetRep_vadd_integer_subset_valuationBall hζ hπ R m hm hω

omit [MeasurableSpace K] [BorelSpace K] in
lemma exists_cosetCell_subset_of_isOpen {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {U : Set K} (hU : IsOpen U) {x : K} (hx : x ∈ U) :
    ∃ M m : ℕ, x ∈ cosetCell hζ hπ M m ∧ cosetCell hζ hπ M m ⊆ U := by
  have h0 : (fun y : K ↦ x + y) ⁻¹' U ∈ 𝓝 (0 : K) :=
    (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  obtain ⟨r, hr, hrs⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp h0
  obtain ⟨y, rfl⟩ := ValuativeRel.valuation_surjective r
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hr
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  have hq_gt : (1 : ℚ≥0) < p ^ c := by
    exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hπ_abs : normalizedAbsoluteValue K (π : K) = (p ^ c : ℚ≥0)⁻¹ := by
    rw [← hϖ_eq, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
    push_cast; rfl
  have hπ_lt : normalizedAbsoluteValue K (π : K) < 1 := by
    rw [hπ_abs]; exact inv_lt_one_of_one_lt₀ hq_gt
  have hy_pos : 0 < normalizedAbsoluteValue K y := by
    rw [pos_iff_ne_zero]
    exact mt (map_eq_zero _).mp hy
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hy_pos hπ_lt
  let m := cosetIndex hζ hπ (((π ^ (-(M : ℤ)) : Kˣ) : K) * x)
  have hx_mem : x ∈ cosetCell hζ hπ M m := by
    have hm := mem_vadd_integer_cosetIndex hζ hπ (((π ^ (-(M : ℤ)) : Kˣ) : K) * x)
    rw [Set.mem_vadd_set] at hm
    rcases hm with ⟨z, hz, hzeq⟩
    rw [cosetCell_def, Set.mem_vadd_set]
    refine ⟨((π ^ (M : ℤ) : Kˣ) : K) * z, ⟨z, hz, rfl⟩, ?_⟩
    have hmul := congrArg (((π ^ (M : ℤ) : Kˣ) : K) * ·) hzeq
    rw [vadd_eq_add, mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, one_mul] at hmul
    rw [vadd_eq_add]
    exact hmul
  refine ⟨M, m, hx_mem, ?_⟩
  rw [cosetCell_eq_vadd_of_mem hζ hπ hx_mem,
    ← valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (M : ℤ)]
  intro w hw
  rw [Set.mem_vadd_set] at hw
  rcases hw with ⟨z, hz, hzeq⟩
  rw [← hzeq, vadd_eq_add]
  apply hrs
  change valuation K z < valuation K y
  rw [← normalizedAbsoluteValue_lt_normalizedAbsoluteValue_iff]
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hz
  have hle : ((Nat.card 𝓀[K] : ℚ≥0) ^ (-(M : ℤ))) ≤ (normalizedAbsoluteValue K (π : K)) ^ M := by
    rw [hζ.1, hπ_abs]
    push_cast; rw [zpow_neg, zpow_natCast, inv_pow]
  exact hz.trans_lt (hle.trans_lt hM)

/-- Dynkin $\pi$-$\lambda$ localization on $B_K(-R)$: if $f \in L^1(B_K(-R))$ has vanishing
integral on every coset ball $\mathfrak{p}^M u(m) + \mathfrak{p}^M \mathcal{O}_K$
($m < q^{R+M}$), then $f = 0$ a.e. on $B_K(-R)$. -/
theorem ae_eq_zero_of_setIntegral_cosetCell_eq_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (R : ℕ) {f : K → ℂ}
    (hf_int : IntegrableOn f (valuationBall K (-(R : ℤ))) (localAddHaar K))
    (hcell : ∀ M m : ℕ, m < (p ^ c) ^ (R + M) →
      ∫ ω in cosetCell hζ hπ M m, f ω ∂(localAddHaar K) = 0) :
    ∀ᵐ ω ∂(localAddHaar K), ω ∈ valuationBall K (-(R : ℤ)) → f ω = 0 := by
  have hball_meas : MeasurableSet (valuationBall K (-(R : ℤ))) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
    exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet
  let μR : Measure K := (localAddHaar K).restrict (valuationBall K (-(R : ℤ)))
  have : IsFiniteMeasure μR := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_valuationBall_neg hπ R).measure_lt_top⟩
  let f₀ : K → ℂ := hf_int.1.mk f
  have hf₀_meas : Measurable f₀ := hf_int.1.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[μR] f₀ := hf_int.1.ae_eq_mk
  have hf₀_int : Integrable f₀ μR := hf_int.congr hf₀_ae
  have hreal_part {φ : K → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable φ μR)
      (hφ_cell : ∀ M m : ℕ, m < (p ^ c) ^ (R + M) →
        ∫ ω in cosetCell hζ hπ M m, φ ω ∂μR = 0) :
      φ =ᵐ[μR] 0 := by
    let φ_pos : K → ℝ := fun ω ↦ max (φ ω) 0
    let φ_neg : K → ℝ := fun ω ↦ max (-φ ω) 0
    have hφ_pos_meas : Measurable φ_pos := hφ_meas.max measurable_const
    have hφ_neg_meas : Measurable φ_neg := hφ_meas.neg.max measurable_const
    have hφ_pos_int : Integrable φ_pos μR := hφ_int.pos_part
    have hφ_neg_int : Integrable φ_neg μR := hφ_int.neg_part
    let μ_pos : Measure K := μR.withDensity (fun ω ↦ ENNReal.ofReal (φ_pos ω))
    let μ_neg : Measure K := μR.withDensity (fun ω ↦ ENNReal.ofReal (φ_neg ω))
    have : IsFiniteMeasure μ_pos := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)).mp hφ_pos_int.2⟩
    have : IsFiniteMeasure μ_neg := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)).mp hφ_neg_int.2⟩
    have hmeas_eq_of_int_zero {S : Set K} (hS : MeasurableSet S)
        (hint0 : ∫ ω in S, φ ω ∂μR = 0) : μ_pos S = μ_neg S := by
      have hpos_real : (μ_pos S).toReal = ∫ ω in S, φ_pos ω ∂μR := by
        dsimp only [μ_pos]
        rw [withDensity_apply _ hS,
          ← ofReal_integral_eq_lintegral_ofReal hφ_pos_int.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _),
          ENNReal.toReal_ofReal (setIntegral_nonneg hS fun _ _ ↦ le_max_right _ _)]
      have hneg_real : (μ_neg S).toReal = ∫ ω in S, φ_neg ω ∂μR := by
        dsimp only [μ_neg]
        rw [withDensity_apply _ hS,
          ← ofReal_integral_eq_lintegral_ofReal hφ_neg_int.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _),
          ENNReal.toReal_ofReal (setIntegral_nonneg hS fun _ _ ↦ le_max_right _ _)]
      have hdiff : (μ_pos S).toReal - (μ_neg S).toReal = 0 := by
        rw [hpos_real, hneg_real, ← integral_sub hφ_pos_int.integrableOn hφ_neg_int.integrableOn]
        have hsub_eq : (fun ω ↦ φ_pos ω - φ_neg ω) = φ := by
          ext ω; exact max_zero_sub_eq_self (φ ω)
        rw [hsub_eq, hint0]
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ_pos S) (measure_ne_top μ_neg S)]
      linarith
    let C : Set (Set K) := { S : Set K | MeasurableSet S ∧
      (S ∩ valuationBall K (-(R : ℤ)) = ∅ ∨
        ∃ (M m : ℕ), m < (p ^ c) ^ (R + M) ∧
          S ∩ valuationBall K (-(R : ℤ)) = cosetCell hζ hπ M m) }
    have hpi : IsPiSystem C := by
      intro A hA B hB _
      refine ⟨hA.1.inter hB.1, ?_⟩
      have hinter_eq : (A ∩ B) ∩ valuationBall K (-(R : ℤ)) =
          (A ∩ valuationBall K (-(R : ℤ))) ∩ (B ∩ valuationBall K (-(R : ℤ))) := by
        ext x; simp only [mem_inter_iff]; tauto
      rw [hinter_eq]
      rcases hA.2 with hA0 | ⟨M₁, m₁, hm₁, hA_cell⟩
      · left; rw [hA0, empty_inter]
      · rcases hB.2 with hB0 | ⟨M₂, m₂, hm₂, hB_cell⟩
        · left; rw [hB0, inter_empty]
        · rw [hA_cell, hB_cell]
          rcases cosetCell_inter_eq_empty_or_cosetCell hζ hπ M₁ m₁ M₂ m₂ with h0 | h1 | h2
          · exact Or.inl h0
          · exact Or.inr ⟨M₁, m₁, hm₁, h1⟩
          · exact Or.inr ⟨M₂, m₂, hm₂, h2⟩
    have hgen : (‹MeasurableSpace K›) = MeasurableSpace.generateFrom C := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S hS ↦ hS.1)
      rw [BorelSpace.measurable_eq (α := K)]
      refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
      let I := { idx : ℕ × ℕ // cosetCell hζ hπ idx.1 idx.2 ⊆ U }
      have hU_eq : U = ⋃ idx : I, cosetCell hζ hπ idx.1.1 idx.1.2 := by
        ext x
        simp only [mem_iUnion]
        constructor
        · intro hx
          obtain ⟨M, m, hxm, hsub⟩ := exists_cosetCell_subset_of_isOpen hζ hπ hU hx
          exact ⟨⟨(M, m), hsub⟩, hxm⟩
        · rintro ⟨⟨⟨M, m⟩, hsub⟩, hxm⟩
          exact hsub hxm
      rw [hU_eq]
      refine MeasurableSet.iUnion fun idx ↦ MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨measurableSet_cosetCell hζ hπ idx.1.1 idx.1.2, ?_⟩
      by_cases hm : idx.1.2 < (p ^ c) ^ (R + idx.1.1)
      · right
        exact ⟨idx.1.1, idx.1.2, hm,
          inter_eq_left.mpr (cosetCell_subset_valuationBall hζ hπ R idx.1.1 idx.1.2 hm)⟩
      · left
        push Not at hm
        exact cosetCell_disjoint_valuationBall hζ hπ R idx.1.1 idx.1.2 hm
    have hμ_eq : μ_pos = μ_neg := by
      refine ext_of_generate_finite C hgen hpi (fun S hS ↦ ?_) ?_
      · have hpos_S : μ_pos S = μ_pos (S ∩ valuationBall K (-(R : ℤ))) := by
          dsimp only [μ_pos]
          rw [withDensity_apply _ hS.1, withDensity_apply _ (hS.1.inter hball_meas)]
          dsimp only [μR]
          rw [Measure.restrict_restrict hS.1, Measure.restrict_restrict (hS.1.inter hball_meas)]
          congr 2; ext x; simp
        have hneg_S : μ_neg S = μ_neg (S ∩ valuationBall K (-(R : ℤ))) := by
          dsimp only [μ_neg]
          rw [withDensity_apply _ hS.1, withDensity_apply _ (hS.1.inter hball_meas)]
          dsimp only [μR]
          rw [Measure.restrict_restrict hS.1, Measure.restrict_restrict (hS.1.inter hball_meas)]
          congr 2; ext x; simp
        rw [hpos_S, hneg_S]
        rcases hS.2 with hemp | ⟨M, m, hm, hcell_eq⟩
        · rw [hemp, measure_empty, measure_empty]
        · rw [hcell_eq]
          exact hmeas_eq_of_int_zero (measurableSet_cosetCell hζ hπ M m) (hφ_cell M m hm)
      · refine hmeas_eq_of_int_zero MeasurableSet.univ ?_
        rw [setIntegral_univ]
        have hdisj0 : ((Finset.range ((p ^ c) ^ R) : Set ℕ)).PairwiseDisjoint
            (fun m ↦ cosetCell hζ hπ 0 m) := by
          intro m₁ _ m₂ _ hne
          rw [Function.onFun, Set.disjoint_left]
          intro x hx₁ hx₂
          rcases cosetCell_inter_eq_empty_or_cosetCell hζ hπ 0 m₁ 0 m₂ with hemp | h1 | h2
          · have hmem : x ∈ (∅ : Set K) := hemp ▸ ⟨hx₁, hx₂⟩
            exact hmem
          · have hsub : cosetCell hζ hπ 0 m₁ ⊆ cosetCell hζ hπ 0 m₂ := by
              rw [← h1]; exact inter_subset_right
            have hx₂' := hsub hx₁
            rw [cosetCell_def, Nat.cast_zero, zpow_zero, Units.val_one, one_mul, one_smul,
              Set.mem_vadd_set] at hx₁ hx₂'
            rcases hx₁ with ⟨z₁, hz₁, hz₁_eq⟩
            rcases hx₂' with ⟨z₂, hz₂, hz₂_eq⟩
            have hdiff : cosetRep p c ζ π m₁ - cosetRep p c ζ π m₂ = z₂ - z₁ := by
              rw [vadd_eq_add] at hz₁_eq hz₂_eq
              calc cosetRep p c ζ π m₁ - cosetRep p c ζ π m₂
                _ = (cosetRep p c ζ π m₁ + z₁) - (cosetRep p c ζ π m₂ + z₂) + (z₂ - z₁) := by
                      ring
                _ = z₂ - z₁ := by rw [hz₁_eq, hz₂_eq, sub_self, zero_add]
            exact hne ((cosetRep_sub_mem_integer_iff hζ hπ m₁ m₂).mp (hdiff ▸ sub_mem hz₂ hz₁))
          · have hsub : cosetCell hζ hπ 0 m₂ ⊆ cosetCell hζ hπ 0 m₁ := by
              rw [← h2]; exact inter_subset_left
            have hx₁' := hsub hx₂
            rw [cosetCell_def, Nat.cast_zero, zpow_zero, Units.val_one, one_mul, one_smul,
              Set.mem_vadd_set] at hx₁' hx₂
            rcases hx₁' with ⟨z₁, hz₁, hz₁_eq⟩
            rcases hx₂ with ⟨z₂, hz₂, hz₂_eq⟩
            have hdiff : cosetRep p c ζ π m₁ - cosetRep p c ζ π m₂ = z₂ - z₁ := by
              rw [vadd_eq_add] at hz₁_eq hz₂_eq
              calc cosetRep p c ζ π m₁ - cosetRep p c ζ π m₂
                _ = (cosetRep p c ζ π m₁ + z₁) - (cosetRep p c ζ π m₂ + z₂) + (z₂ - z₁) := by
                      ring
                _ = z₂ - z₁ := by rw [hz₁_eq, hz₂_eq, sub_self, zero_add]
            exact hne ((cosetRep_sub_mem_integer_iff hζ hπ m₁ m₂).mp (hdiff ▸ sub_mem hz₂ hz₁))
        have huniv_eq : (univ : Set K) =ᵐ[μR]
            ⋃ m ∈ Finset.range ((p ^ c) ^ R), cosetCell hζ hπ 0 m := by
          rw [← valuationBall_eq_biUnion_cosetCell_zero hζ hπ R, ae_eq_set]
          refine ⟨?_, ?_⟩
          · dsimp only [μR]
            rw [Measure.restrict_apply' hball_meas, Set.sdiff_inter_self, measure_empty]
          · rw [Set.sdiff_univ, measure_empty]
        rw [← setIntegral_univ, setIntegral_congr_set huniv_eq]
        rw [integral_biUnion_finset (Finset.range ((p ^ c) ^ R))
          (fun m _ ↦ measurableSet_cosetCell hζ hπ 0 m) hdisj0
          (fun m _ ↦ hφ_int.integrableOn)]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        exact hφ_cell 0 m hm
    have hφ_pos_enn_meas : Measurable (fun ω ↦ ENNReal.ofReal (φ_pos ω)) :=
      ENNReal.measurable_ofReal.comp hφ_pos_meas
    have hφ_neg_enn_meas : Measurable (fun ω ↦ ENNReal.ofReal (φ_neg ω)) :=
      ENNReal.measurable_ofReal.comp hφ_neg_meas
    have hpos_ae : φ_pos =ᵐ[μR] 0 := by
      have hpos_meas : MeasurableSet {ω : K | 0 < φ ω} :=
        measurableSet_lt measurable_const hφ_meas
      have hneg_zero : μ_neg {ω : K | 0 < φ ω} = 0 := by
        dsimp only [μ_neg]
        rw [withDensity_apply _ hpos_meas,
          setLIntegral_eq_zero_iff' hpos_meas hφ_neg_enn_meas.aemeasurable.restrict]
        exact Filter.Eventually.of_forall fun ω hω ↦
          ENNReal.ofReal_of_nonpos (max_le (neg_nonpos.mpr hω.le) le_rfl)
      have hpos_zero : μ_pos {ω : K | 0 < φ ω} = 0 := by rw [hμ_eq, hneg_zero]
      dsimp only [μ_pos] at hpos_zero
      rw [withDensity_apply _ hpos_meas,
        setLIntegral_eq_zero_iff' hpos_meas hφ_pos_enn_meas.aemeasurable.restrict]
        at hpos_zero
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {ω : K | φ_pos ω ≠ 0} ⊆ {ω : K | 0 < φ ω} := by
        intro ω hω
        simp only [mem_ofPred_eq, φ_pos, ne_eq, max_eq_right_iff, not_le] at hω ⊢
        exact hω
      refine measure_mono_null hsub ?_
      rw [ae_iff] at hpos_zero
      convert hpos_zero using 2
      ext ω
      simp only [mem_ofPred_eq, Classical.not_imp, ENNReal.ofReal_eq_zero, not_le, φ_pos,
        lt_max_iff, lt_self_iff_false, or_false, iff_self_and]
      exact fun h ↦ h
    have hneg_ae : φ_neg =ᵐ[μR] 0 := by
      have hneg_meas : MeasurableSet {ω : K | φ ω < 0} :=
        measurableSet_lt hφ_meas measurable_const
      have hpos_zero : μ_pos {ω : K | φ ω < 0} = 0 := by
        dsimp only [μ_pos]
        rw [withDensity_apply _ hneg_meas,
          setLIntegral_eq_zero_iff' hneg_meas hφ_pos_enn_meas.aemeasurable.restrict]
        exact Filter.Eventually.of_forall fun ω hω ↦
          ENNReal.ofReal_of_nonpos (max_le hω.le le_rfl)
      have hneg_zero : μ_neg {ω : K | φ ω < 0} = 0 := by rw [← hμ_eq, hpos_zero]
      dsimp only [μ_neg] at hneg_zero
      rw [withDensity_apply _ hneg_meas,
        setLIntegral_eq_zero_iff' hneg_meas hφ_neg_enn_meas.aemeasurable.restrict]
        at hneg_zero
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {ω : K | φ_neg ω ≠ 0} ⊆ {ω : K | φ ω < 0} := by
        intro ω hω
        simp only [mem_ofPred_eq, φ_neg, ne_eq, max_eq_right_iff, not_le, Left.neg_pos_iff] at hω ⊢
        exact hω
      refine measure_mono_null hsub ?_
      rw [ae_iff] at hneg_zero
      convert hneg_zero using 2
      ext ω
      simp only [mem_ofPred_eq, Classical.not_imp, ENNReal.ofReal_eq_zero, not_le, φ_neg,
        lt_max_iff, lt_self_iff_false, or_false, Left.neg_pos_iff, iff_self_and]
      exact fun h ↦ h
    filter_upwards [hpos_ae, hneg_ae] with ω h1 h2
    have hsub := max_zero_sub_eq_self (φ ω)
    dsimp only [φ_pos, φ_neg] at h1 h2
    dsimp only [Pi.zero_apply] at h1 h2 hsub
    rw [h1, h2, sub_zero] at hsub
    exact hsub.symm
  have hre := hreal_part (Complex.continuous_re.measurable.comp hf₀_meas)
      (hf₀_int.re.congr (Filter.Eventually.of_forall fun _ ↦ rfl)) fun M m hm ↦ by
    have hsub := cosetCell_subset_valuationBall hζ hπ R M m hm
    change ∫ ω in cosetCell hζ hπ M m, RCLike.re (f₀ ω) ∂μR = 0
    rw [integral_re (hf₀_int.integrableOn.mono_set hsub)]
    dsimp only [μR]
    rw [Measure.restrict_restrict_of_subset hsub]
    have hcell_eq : ∫ ω in cosetCell hζ hπ M m, f₀ ω ∂(localAddHaar K) =
        ∫ ω in cosetCell hζ hπ M m, f ω ∂(localAddHaar K) :=
      setIntegral_congr_ae (measurableSet_cosetCell hζ hπ M m)
        ((ae_restrict_iff' hball_meas).mp hf₀_ae |>.mono fun ω hω hmem ↦ (hω (hsub hmem)).symm)
    rw [hcell_eq]
    exact congrArg RCLike.re (hcell M m hm)
  have him := hreal_part (Complex.continuous_im.measurable.comp hf₀_meas)
      (hf₀_int.im.congr (Filter.Eventually.of_forall fun _ ↦ rfl)) fun M m hm ↦ by
    have hsub := cosetCell_subset_valuationBall hζ hπ R M m hm
    change ∫ ω in cosetCell hζ hπ M m, RCLike.im (f₀ ω) ∂μR = 0
    rw [integral_im (hf₀_int.integrableOn.mono_set hsub)]
    dsimp only [μR]
    rw [Measure.restrict_restrict_of_subset hsub]
    have hcell_eq : ∫ ω in cosetCell hζ hπ M m, f₀ ω ∂(localAddHaar K) =
        ∫ ω in cosetCell hζ hπ M m, f ω ∂(localAddHaar K) :=
      setIntegral_congr_ae (measurableSet_cosetCell hζ hπ M m)
        ((ae_restrict_iff' hball_meas).mp hf₀_ae |>.mono fun ω hω hmem ↦ (hω (hsub hmem)).symm)
    rw [hcell_eq]
    exact congrArg RCLike.im (hcell M m hm)
  rw [← ae_restrict_iff' hball_meas]
  filter_upwards [hf₀_ae, hre, him] with ω hω0 hω_re hω_im
  rw [hω0]
  exact Complex.ext hω_re hω_im

end SobolevLocalization

end Papers.arxiv_2110_11243
