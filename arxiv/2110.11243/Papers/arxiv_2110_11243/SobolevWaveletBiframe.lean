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

public import Papers.arxiv_2110_11243.DiscreteWavePacket

/-!
# Sobolev Spaces, Reducing Subspaces, and Nonhomogeneous Wavelet Bi-frames over Local Fields

This module formalizes Section 3 of M. Y. Bhat, *Characterization of Nonhomogeneous Wavelet
Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields of Prime Characteristics*
(`arXiv:2110.11243`).

## Main declarations

* `Papers.«arxiv-2110.11243».sobolevWeight`,
  `Papers.«arxiv-2110.11243».sobolevFreqMeasure`,
  `Papers.«arxiv-2110.11243».SobolevFreqSpace`,
  `Papers.«arxiv-2110.11243».sobolevDualityPairing`: the Sobolev space $H^s(K)$ ($s \in \mathbb{R}$)
  realized in frequency via the weighted $L^2$ space $L^2(K, (1 + |\omega|^2)^s\,d\omega)$ and the
  pairing $\langle f, g \rangle = \int_K \widehat{f}(\omega)\overline{\widehat{g}(\omega)}\,d\omega$
  between $H^s(K)$ and $H^{-s}(K)$.
* `Papers.«arxiv-2110.11243».reducingSubspace`,
  `Papers.«arxiv-2110.11243».restrictToFreqSet`: reducing subspaces $FH^s(\Omega)$ of $H^s(K)$
  associated with a measurable frequency support $\Omega \subseteq K$ and orthogonal projection
  $f \mapsto \widehat{f}\,\mathbf{1}_\Omega$.
* `Papers.«arxiv-2110.11243».cosetOrder`,
  `Papers.«arxiv-2110.11243».nonhomogCoarseAtomFreq`,
  `Papers.«arxiv-2110.11243».nonhomogFineAtomFreq`,
  `Papers.«arxiv-2110.11243».IsNonhomogWaveletBessel`,
  `Papers.«arxiv-2110.11243».IsNonhomogWaveletBiframe`: the nonhomogeneous wavelet system
  $X^s(\psi_0; \Psi) = \{\psi_{0,0,k} : k \in \mathbb{N}_0\} \cup \{\psi_{\ell,j,k}^s :
  1 \le \ell \le L, j \in \mathbb{N}_0, k \in \mathbb{N}_0\}$, Bessel property, and bi-frame
  property on $(FH^s(\Omega), FH^{-s}(\Omega))$.
* `Papers.«arxiv-2110.11243».nonhomogWavelet_frame_energy_identity` (Lemma 3.1, `l 3.1`),
  `Papers.«arxiv-2110.11243».nonhomogWavelet_biframe_pairing_identity` (Lemma 3.2, `l 3.2`),
  `Papers.«arxiv-2110.11243».nonhomogWaveletBiframe_necessity`,
  `Papers.«arxiv-2110.11243».nonhomogWaveletBiframe_iff_on_reducingSubspace`,
  `Papers.«arxiv-2110.11243».nonhomogWaveletBiframe_full_space_iff` (Theorem 3.3, `t 3.1`).

## Source correspondence

* `main.tex` (Section 3, lines 213–402):
  - Lemma 3.1 (`l 3.1`, eq. `3.1`, lines 215–291): `nonhomogWavelet_frame_energy_identity`.
  - Lemma 3.2 (`l 3.2`, eq. `3.5`, lines 292–349): `nonhomogWavelet_biframe_pairing_identity`.
  - Theorem 3.3 (`t 3.1`, eq. `3.12`, lines 351–401): `nonhomogWaveletBiframe_necessity`,
    `nonhomogWaveletBiframe_iff_on_reducingSubspace`, `nonhomogWaveletBiframe_full_space_iff`.

## Formalization notes

* Lines 215, 293, and 353 of `main.tex` write "Given $s \in K$" for the real Sobolev smoothness
  exponent $s \in \mathbb{R}$.
* Equations `(3.1)`, `(3.5)`, and `(3.12)` of `main.tex` write $\mathfrak{p}^{-j}\omega$ instead of
  the expansive frequency-domain dilation $\mathfrak{p}^j \omega$ (corresponding to spatial dilation
  $\psi_{\ell,j,k}^s(x) = q^{j(1/2 - s)}\psi_\ell(\mathfrak{p}^{-j} x - u(k))$ with
  $|\mathfrak{p}|_K = q^{-1}$, for which $\mathfrak{p}^{-j} u(k) = u(q^j k) \in \mathcal{Z}$ yields
  the exact finite upper bound $\sum_{j=0}^{\kappa(r)}$ for $r \ge 1$).
* Line 355 of `main.tex` omits the `+` sign between
  $\widehat{\psi_0}(\cdot)\overline{\widehat{\tilde{\psi}_0}(\cdot+u(k))}$ and $\sum_{\ell=1}^L$,
  writes a single upper limit $\kappa(k)$ without separating the $k = 0$ diagonal sum
  ($\sum_{j=0}^\infty$, cf. lines 296, 370, 387) from $k \ge 1$, and states necessity for
  $k \ge 1$ a.e. on $\Omega$ rather than a.e. on $\Omega \cap (\Omega - u(k))$.
-/

public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section SobolevWeightDefs

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The Sobolev frequency weight $w_s(\omega) = (1 + |\omega|^2)^s$ for $s \in \mathbb{R}$ and
$\omega \in K$ (Section 3, lines 278–279). -/
def sobolevWeight (s : ℝ) (ω : K) : ℝ :=
  (1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2) ^ s

theorem sobolevWeight_def (s : ℝ) (ω : K) :
    sobolevWeight K s ω = (1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2) ^ s := by rfl

/-- Extended-nonnegative Sobolev weight $(1 + |\omega|^2)^s \in \mathbb{R}_{\ge 0}^\infty$. -/
def sobolevWeightENNReal (s : ℝ) (ω : K) : ℝ≥0∞ :=
  ENNReal.ofReal (sobolevWeight K s ω)

theorem sobolevWeightENNReal_def (s : ℝ) (ω : K) :
    sobolevWeightENNReal K s ω = ENNReal.ofReal (sobolevWeight K s ω) := by rfl

section Measurable

variable [MeasurableSpace K] [BorelSpace K]

/-- The weighted frequency Haar measure $(1 + |\omega|^2)^s\,d\omega$ defining $H^s(K)$. -/
abbrev sobolevFreqMeasure (s : ℝ) : Measure K :=
  (localAddHaar K).withDensity (sobolevWeightENNReal K s)

theorem sobolevFreqMeasure_def (s : ℝ) :
    sobolevFreqMeasure K s = (localAddHaar K).withDensity (sobolevWeightENNReal K s) := by rfl

/-- The Sobolev space $H^s(K)$ ($s \in \mathbb{R}$) realized on the frequency side as
$L^2(K, (1 + |\omega|^2)^s\,d\omega)$ (Section 3, line 214 & line 279). -/
abbrev SobolevFreqSpace (s : ℝ) : Type _ :=
  Lp ℂ 2 (sobolevFreqMeasure K s)

end Measurable

end SobolevWeightDefs

section SobolevSpaces

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem sobolevWeight_pos (s : ℝ) (ω : K) : 0 < sobolevWeight K s ω := by
  unfold sobolevWeight
  exact Real.rpow_pos_of_pos (by positivity) s

@[simp]
theorem sobolevWeight_zero (ω : K) : sobolevWeight K 0 ω = 1 := by
  simp [sobolevWeight]

theorem sobolevWeight_neg (s : ℝ) (ω : K) :
    sobolevWeight K (-s) ω = (sobolevWeight K s ω)⁻¹ := by
  unfold sobolevWeight
  exact Real.rpow_neg (by positivity) s

theorem sobolevWeight_mul_neg (s : ℝ) (ω : K) :
    sobolevWeight K s ω * sobolevWeight K (-s) ω = 1 := by
  rw [sobolevWeight_neg, mul_inv_cancel₀ (sobolevWeight_pos s ω).ne']

theorem sobolevWeight_measurable [MeasurableSpace K] [BorelSpace K] (s : ℝ) :
    Measurable (sobolevWeight K s) := by
  have hcont_abs : Continuous (fun ω : K ↦ (normalizedAbsoluteValue K ω : ℝ)) := by
    have hcont_norm : @Continuous K ℝ (normalizedNormedFieldTopology K) _
        (fun ω : K ↦ (normalizedAbsoluteValue K ω : ℝ)) := by
      let _ : NormedField K := normalizedNormedField K
      have hnorm : (fun ω : K ↦ (normalizedAbsoluteValue K ω : ℝ)) = fun ω : K ↦ ‖ω‖ := by
        ext ω; exact (normalizedNormedField_norm_def ω).symm
      rw [hnorm]
      exact continuous_norm
    convert hcont_norm using 1
    exact (normalizedNormedField_topology_eq (K := K)).symm
  have hcont : Continuous (sobolevWeight K s) :=
    ((continuous_const.add (hcont_abs.pow 2)).rpow_const fun ω ↦ Or.inl (by
      dsimp only [Pi.add_apply, Pi.pow_apply]
      have hnonneg : (0 : ℝ) ≤ (normalizedAbsoluteValue K ω : ℝ) ^ 2 := sq_nonneg _
      linarith))
  exact hcont.measurable

theorem sobolevWeightENNReal_measurable [MeasurableSpace K] [BorelSpace K] (s : ℝ) :
    Measurable (sobolevWeightENNReal K s) :=
  ENNReal.measurable_ofReal.comp (sobolevWeight_measurable s)

theorem sobolevWeightENNReal_ne_top (s : ℝ) (ω : K) :
    sobolevWeightENNReal K s ω ≠ ∞ :=
  ENNReal.ofReal_ne_top

@[simp]
theorem sobolevFreqMeasure_zero [MeasurableSpace K] [BorelSpace K] :
    sobolevFreqMeasure K 0 = localAddHaar K := by
  have h1 : sobolevWeightENNReal K 0 = 1 := by
    ext ω; simp [sobolevWeightENNReal, sobolevWeight_zero]
  rw [sobolevFreqMeasure, h1, withDensity_one]

/-- Squared norm $\|f\|_{H^s(K)}^2 = \int_K |\widehat{f}(\omega)|^2 (1 + |\omega|^2)^s\,d\omega$. -/
theorem sobolevFreqSpace_norm_sq [MeasurableSpace K] [BorelSpace K]
    {s : ℝ} (f : SobolevFreqSpace K s) :
    ‖f‖ ^ 2 = ∫ ω, ‖(f : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K) := by
  have h1 : ‖f‖ ^ 2 = ∫ ω, ‖(f : K → ℂ) ω‖ ^ 2 ∂(sobolevFreqMeasure K s) := by
    rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
      L2.inner_def, ← integral_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, RCLike.mul_conj]
    push_cast; rfl
  rw [h1]
  dsimp only [sobolevFreqMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul (sobolevWeightENNReal_measurable s)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [sobolevWeightENNReal, ENNReal.toReal_ofReal (sobolevWeight_pos s ω).le, smul_eq_mul,
    mul_comm]

theorem sobolevFreqMeasure_apply [MeasurableSpace K] [BorelSpace K]
    (s : ℝ) {E : Set K} (hE : MeasurableSet E) :
    sobolevFreqMeasure K s E =
      ∫⁻ ω in E, ENNReal.ofReal (sobolevWeight K s ω) ∂(localAddHaar K) := by
  dsimp only [sobolevFreqMeasure, sobolevWeightENNReal]
  exact withDensity_apply _ hE

theorem integrable_sq_mul_sobolevWeight [MeasurableSpace K] [BorelSpace K]
    {s : ℝ} (f : SobolevFreqSpace K s) :
    Integrable (fun ω ↦ ‖(f : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) (localAddHaar K) := by
  have hint := (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hint
  dsimp only [sobolevFreqMeasure] at hint
  rw [integrable_withDensity_iff (sobolevWeightENNReal_measurable s)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [sobolevWeightENNReal, ENNReal.toReal_ofReal (sobolevWeight_pos s ω).le, mul_comm]

theorem memLp_sobolevFreqSpace_iff_integrable_sq_mul_weight [MeasurableSpace K] [BorelSpace K]
    {s : ℝ} {f : K → ℂ} (hf : AEStronglyMeasurable f (sobolevFreqMeasure K s)) :
    MemLp f 2 (sobolevFreqMeasure K s) ↔
      Integrable (fun ω ↦ ‖f ω‖ ^ 2 * sobolevWeight K s ω) (localAddHaar K) := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  dsimp only [sobolevFreqMeasure]
  rw [integrable_withDensity_iff (sobolevWeightENNReal_measurable s)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [sobolevWeightENNReal, ENNReal.toReal_ofReal (sobolevWeight_pos s ω).le]

theorem inner_sobolevFreqSpace_eq [MeasurableSpace K] [BorelSpace K]
    {s : ℝ} (f g : SobolevFreqSpace K s) :
    inner ℂ f g = ∫ ω, (g : K → ℂ) ω * star ((f : K → ℂ) ω) *
      ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K) := by
  rw [L2.inner_def]
  dsimp only [sobolevFreqMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul (sobolevWeightENNReal_measurable s)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [sobolevWeightENNReal, ENNReal.toReal_ofReal (sobolevWeight_pos s ω).le,
    RCLike.inner_apply, starRingEnd_apply, Complex.real_smul]
  ring

lemma haar_absolutelyContinuous_sobolevFreqMeasure [MeasurableSpace K] [BorelSpace K]
    (s : ℝ) : localAddHaar K ≪ sobolevFreqMeasure K s := by
  refine Measure.AbsolutelyContinuous.mk fun E hEm hE0 ↦ ?_
  dsimp only [sobolevFreqMeasure] at hE0
  rw [withDensity_apply _ hEm,
    lintegral_eq_zero_iff (sobolevWeightENNReal_measurable s)] at hE0
  have hpos : ∀ ω : K, sobolevWeightENNReal K s ω ≠ 0 := fun ω ↦
    (ENNReal.ofReal_pos.mpr (sobolevWeight_pos s ω)).ne'
  rw [Filter.EventuallyEq, ae_restrict_iff' hEm, ae_iff] at hE0
  dsimp only [Pi.zero_apply] at hE0
  have heq : {a : K | ¬(a ∈ E → sobolevWeightENNReal K s a = 0)} = E := by
    ext ω
    simp [hpos ω]
  rwa [heq] at hE0

end SobolevSpaces

section ReducingSubspaceDef

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The reducing subspace
$FH^s(\Omega) = \{f \in H^s(K) : \widehat{f} = 0 \text{ a.e. off } \Omega\}$ of $H^s(K)$ associated
with a measurable subset $\Omega \subseteq K$ (Section 3, line 214 & line 368). -/
def reducingSubspace (s : ℝ) (Ω : Set K) :
    Submodule ℂ (SobolevFreqSpace K s) where
  carrier := { f | ∀ᵐ ω ∂(localAddHaar K), ω ∉ Ω → (f : K → ℂ) ω = 0 }
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    have h0 := (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
      (Lp.coeFn_zero ℂ 2 (sobolevFreqMeasure K s))
    filter_upwards [h0] with ω hω _
    exact hω
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
        (Lp.coeFn_add f g),
      hf, hg] with ω hadd hf0 hg0 hnot
    rw [hadd, Pi.add_apply, hf0 hnot, hg0 hnot, add_zero]
  smul_mem' a {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
        (Lp.coeFn_smul a f),
      hf] with ω hsmul hf0 hnot
    rw [hsmul, Pi.smul_apply, hf0 hnot, smul_zero]

end ReducingSubspaceDef

section SobolevSpaces

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem mem_reducingSubspace_iff [MeasurableSpace K] [BorelSpace K]
    {s : ℝ} {Ω : Set K} {f : SobolevFreqSpace K s} :
    f ∈ reducingSubspace K s Ω ↔ ∀ᵐ ω ∂(localAddHaar K), ω ∉ Ω → (f : K → ℂ) ω = 0 := by
  exact Iff.rfl

lemma sobolevFreqMeasure_absolutelyContinuous_haar [MeasurableSpace K] [BorelSpace K]
    (s : ℝ) : sobolevFreqMeasure K s ≪ localAddHaar K :=
  withDensity_absolutelyContinuous (localAddHaar K) (sobolevWeightENNReal K s)

/-- Integrability of $\widehat{f}(\omega)\overline{\widehat{g}(\omega)}$ with respect to
`localAddHaar K` for $f \in H^s(K)$ and $g \in H^{-s}(K)$. -/
theorem integrable_sobolevDualityPairing [MeasurableSpace K] [BorelSpace K]
    {s : ℝ} (f : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) :
    Integrable (fun ω ↦ (f : K → ℂ) ω * star ((g : K → ℂ) ω)) (localAddHaar K) := by
  have hf_int := integrable_sq_mul_sobolevWeight f
  have hg_int := integrable_sq_mul_sobolevWeight g
  have haesm : AEStronglyMeasurable (fun ω ↦ (f : K → ℂ) ω * star ((g : K → ℂ) ω))
      (localAddHaar K) := by
    have hfw : AEStronglyMeasurable (f : K → ℂ) (localAddHaar K) :=
      (Lp.aestronglyMeasurable f).mono_ac (haar_absolutelyContinuous_sobolevFreqMeasure s)
    have hgw : AEStronglyMeasurable (g : K → ℂ) (localAddHaar K) :=
      (Lp.aestronglyMeasurable g).mono_ac (haar_absolutelyContinuous_sobolevFreqMeasure (-s))
    exact hfw.mul hgw.star
  refine ((hf_int.add hg_int).div_const 2).mono' haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  have h1 : ‖(f : K → ℂ) ω * star ((g : K → ℂ) ω)‖ =
      (‖(f : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K s ω)) *
        (‖(g : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K (-s) ω)) := by
    rw [norm_mul, norm_star]
    calc ‖(f : K → ℂ) ω‖ * ‖(g : K → ℂ) ω‖
      _ = ‖(f : K → ℂ) ω‖ * ‖(g : K → ℂ) ω‖ *
            Real.sqrt (sobolevWeight K s ω * sobolevWeight K (-s) ω) := by
          rw [sobolevWeight_mul_neg, Real.sqrt_one, mul_one]
      _ = (‖(f : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K s ω)) *
            (‖(g : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K (-s) ω)) := by
          rw [Real.sqrt_mul (sobolevWeight_pos s ω).le]; ring
  rw [h1]
  have h2ab := two_mul_le_add_sq (‖(f : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K s ω))
    (‖(g : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K (-s) ω))
  rw [mul_pow, Real.sq_sqrt (sobolevWeight_pos s ω).le,
    mul_pow, Real.sq_sqrt (sobolevWeight_pos (-s) ω).le, mul_assoc] at h2ab
  linarith

/-- The Sobolev duality pairing
$\langle f, g \rangle = \int_K \widehat{f}(\omega)\overline{\widehat{g}(\omega)}\,d\omega$
between $f \in H^s(K)$ and $g \in H^{-s}(K)$ (Section 3, eq. `3.5` & eq. `3.13`). -/
def sobolevDualityPairing [MeasurableSpace K] [BorelSpace K]
    {s : ℝ} (f : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) : ℂ :=
  ∫ ω, (f : K → ℂ) ω * star ((g : K → ℂ) ω) ∂(localAddHaar K)

theorem sobolevDualityPairing_apply [MeasurableSpace K] [BorelSpace K]
    {s : ℝ} (f : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) :
    sobolevDualityPairing f g =
      ∫ ω, (f : K → ℂ) ω * star ((g : K → ℂ) ω) ∂(localAddHaar K) := by
  rfl

/-- Cauchy–Schwarz inequality $|\langle f, g \rangle| \le \|f\|_{H^s(K)} \|g\|_{H^{-s}(K)}$. -/
theorem norm_sobolevDualityPairing_le [MeasurableSpace K] [BorelSpace K]
    {s : ℝ} (f : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) :
    ‖sobolevDualityPairing f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hhalf (u : SobolevFreqSpace K s) (v : SobolevFreqSpace K (-s)) :
      ‖sobolevDualityPairing u v‖ ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
    have hf_int := integrable_sq_mul_sobolevWeight u
    have hg_int := integrable_sq_mul_sobolevWeight v
    calc ‖sobolevDualityPairing u v‖
      _ ≤ ∫ ω, ‖(u : K → ℂ) ω * star ((v : K → ℂ) ω)‖ ∂(localAddHaar K) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (‖(u : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω +
            ‖(v : K → ℂ) ω‖ ^ 2 * sobolevWeight K (-s) ω) / 2 ∂(localAddHaar K) := by
          refine integral_mono (integrable_sobolevDualityPairing u v).norm
            ((hf_int.add hg_int).div_const 2) fun ω ↦ ?_
          dsimp only [Pi.add_apply]
          have h1 : ‖(u : K → ℂ) ω * star ((v : K → ℂ) ω)‖ =
              (‖(u : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K s ω)) *
                (‖(v : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K (-s) ω)) := by
            rw [norm_mul, norm_star]
            calc ‖(u : K → ℂ) ω‖ * ‖(v : K → ℂ) ω‖
              _ = ‖(u : K → ℂ) ω‖ * ‖(v : K → ℂ) ω‖ *
                    Real.sqrt (sobolevWeight K s ω * sobolevWeight K (-s) ω) := by
                  rw [sobolevWeight_mul_neg, Real.sqrt_one, mul_one]
              _ = (‖(u : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K s ω)) *
                    (‖(v : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K (-s) ω)) := by
                  rw [Real.sqrt_mul (sobolevWeight_pos s ω).le]; ring
          rw [h1]
          have h2ab := two_mul_le_add_sq (‖(u : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K s ω))
            (‖(v : K → ℂ) ω‖ * Real.sqrt (sobolevWeight K (-s) ω))
          rw [mul_pow, Real.sq_sqrt (sobolevWeight_pos s ω).le,
            mul_pow, Real.sq_sqrt (sobolevWeight_pos (-s) ω).le, mul_assoc] at h2ab
          linarith
      _ = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
          rw [integral_div, integral_add hf_int hg_int, sobolevFreqSpace_norm_sq u,
            sobolevFreqSpace_norm_sq v]
  by_cases hf0 : ‖f‖ = 0
  · have hpair0 : sobolevDualityPairing f g = 0 := by
      have hf_eq : f = 0 := norm_eq_zero.mp hf0
      subst hf_eq
      simp only [sobolevDualityPairing]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
        (Lp.coeFn_zero ℂ 2 (sobolevFreqMeasure K s))] with ω hω
      rw [hω, Pi.zero_apply, zero_mul]
    simp [hf0, hpair0]
  by_cases hg0 : ‖g‖ = 0
  · have hpair0 : sobolevDualityPairing f g = 0 := by
      have hg_eq : g = 0 := norm_eq_zero.mp hg0
      subst hg_eq
      simp only [sobolevDualityPairing]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure (-s)).ae_eq
        (Lp.coeFn_zero ℂ 2 (sobolevFreqMeasure K (-s)))] with ω hω
      rw [hω, Pi.zero_apply, star_zero, mul_zero]
    simp [hg0, hpair0]
  have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
  have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
  let u : SobolevFreqSpace K s := ((‖f‖⁻¹ : ℝ) : ℂ) • f
  let v : SobolevFreqSpace K (-s) := ((‖g‖⁻¹ : ℝ) : ℂ) • g
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
      inv_mul_cancel₀ hf0]
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le),
      inv_mul_cancel₀ hg0]
  have hscale : sobolevDualityPairing u v = ((‖f‖ * ‖g‖)⁻¹ : ℝ) • sobolevDualityPairing f g := by
    simp only [sobolevDualityPairing, u, v, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
        (Lp.coeFn_smul (((‖f‖⁻¹ : ℝ) : ℂ)) f),
      (haar_absolutelyContinuous_sobolevFreqMeasure (-s)).ae_eq
        (Lp.coeFn_smul (((‖g‖⁻¹ : ℝ) : ℂ)) g)] with ω h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
    push_cast; ring
  have h1 := hhalf u v
  rw [hu_norm, hv_norm, hscale, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hf_pos.le hg_pos.le)),
    show ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / 2 = 1 by norm_num] at h1
  simpa using (inv_mul_le_iff₀ (mul_pos hf_pos hg_pos)).mp h1

/-! ### Reducing Subspaces $FH^s(\Omega)$ -/

@[simp]
theorem reducingSubspace_univ [MeasurableSpace K] [BorelSpace K] (s : ℝ) :
    reducingSubspace K s Set.univ = ⊤ := by
  rw [eq_top_iff]
  intro f _
  exact mem_reducingSubspace_iff.mpr
    (Filter.Eventually.of_forall fun _ hnot ↦ absurd (Set.mem_univ _) hnot)

lemma memLp_restrictToFreqSet [MeasurableSpace K] [BorelSpace K] {s : ℝ} {Ω : Set K}
    (hΩ : MeasurableSet Ω) (f : SobolevFreqSpace K s) :
    MemLp (Ω.indicator (f : K → ℂ)) 2 (sobolevFreqMeasure K s) :=
  (Lp.memLp f).indicator hΩ.nullMeasurableSet

/-- Orthogonal frequency restriction $f \mapsto \widehat{f}\,\mathbf{1}_\Omega$ in $FH^s(K)$. -/
def restrictToFreqSetLp [MeasurableSpace K] [BorelSpace K] {s : ℝ} {Ω : Set K}
    (hΩ : MeasurableSet Ω) (f : SobolevFreqSpace K s) : SobolevFreqSpace K s :=
  (memLp_restrictToFreqSet hΩ f).toLp (Ω.indicator (f : K → ℂ))

theorem restrictToFreqSetLp_coeFn [MeasurableSpace K] [BorelSpace K] {s : ℝ} {Ω : Set K}
    (hΩ : MeasurableSet Ω) (f : SobolevFreqSpace K s) :
    (restrictToFreqSetLp hΩ f : K → ℂ) =ᵐ[localAddHaar K] Ω.indicator (f : K → ℂ) :=
  (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
    (MemLp.coeFn_toLp (memLp_restrictToFreqSet hΩ f))

/-- Orthogonal frequency restriction $f \mapsto \widehat{f}\,\mathbf{1}_\Omega$ into the reducing
subspace $FH^s(\Omega)$ (Section 3, eq. `3.13`, line 365). -/
def restrictToFreqSet [MeasurableSpace K] [BorelSpace K] {s : ℝ} {Ω : Set K} (hΩ : MeasurableSet Ω)
    (f : SobolevFreqSpace K s) : reducingSubspace K s Ω :=
  ⟨restrictToFreqSetLp hΩ f, mem_reducingSubspace_iff.mpr
    ((restrictToFreqSetLp_coeFn hΩ f).mono fun ω hω hnot ↦ by
      rw [hω, Set.indicator_of_notMem hnot])⟩

theorem restrictToFreqSet_coeFn [MeasurableSpace K] [BorelSpace K] {s : ℝ} {Ω : Set K}
    (hΩ : MeasurableSet Ω) (f : SobolevFreqSpace K s) :
    ((restrictToFreqSet hΩ f : SobolevFreqSpace K s) : K → ℂ) =ᵐ[localAddHaar K]
      Ω.indicator (f : K → ℂ) :=
  restrictToFreqSetLp_coeFn hΩ f

end SobolevSpaces

section NonhomogWaveletBiframe

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The $q$-adic valuation $\kappa(k)$ ($q = p^c$) appearing as the upper scale bound in
equations `(3.1)`, `(3.5)`, and `(3.12)` for $k \ge 1$ (`0` for $k = 0$). -/
def cosetOrder (p c k : ℕ) : ℕ :=
  multiplicity (p ^ c) k

theorem pow_dvd_iff_le_cosetOrder {hc : 0 < c} {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    (p ^ c) ^ j ∣ k ↔ j ≤ cosetOrder p c k := by
  have hq : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hfin : FiniteMultiplicity (p ^ c) k :=
    Nat.finiteMultiplicity_iff.mpr ⟨by omega, Nat.pos_of_ne_zero hk⟩
  exact hfin.pow_dvd_iff_le_multiplicity

lemma memLp_coarseAtomFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψ₀ : SobolevFreqSpace K s) (k : ℕ) :
    MemLp (fun ω : K ↦ (ψ₀ : K → ℂ) ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω))
      2 (sobolevFreqMeasure K s) := by
  have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
  have hmeas_char : Measurable (fun ω : K ↦
      star (charPairing hζ hπ (cosetRep p c ζ π k) ω)) := by
    simp_rw [charPairing_apply]
    exact (continuous_star.comp (hchar.1.comp (continuous_const.mul continuous_id))).measurable
  have haesm : AEStronglyMeasurable (fun ω : K ↦
      (ψ₀ : K → ℂ) ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω))
      (sobolevFreqMeasure K s) :=
    (Lp.aestronglyMeasurable ψ₀).mul hmeas_char.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hint0 := (Lp.memLp ψ₀).integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hint0
  refine hint0.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [norm_mul, norm_star, charPairing_apply, hchar.2.1, mul_one]

/-- Frequency-domain coarse wavelet atom
$\widehat{\psi_{0,0,k}}(\omega) = \widehat{\psi_0}(\omega)\overline{\chi_{u(k)}(\omega)}$
for $k \in \mathbb{N}_0$ (Section 3, eq. `3.1` & eq. `3.5`). -/
def nonhomogCoarseAtomFreq {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψ₀ : SobolevFreqSpace K s) (k : ℕ) : SobolevFreqSpace K s :=
  (memLp_coarseAtomFn hζ hπ s ψ₀ k).toLp _

theorem nonhomogCoarseAtomFreq_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψ₀ : SobolevFreqSpace K s) (k : ℕ) :
    (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k : K → ℂ) =ᵐ[localAddHaar K]
      fun ω ↦ (ψ₀ : K → ℂ) ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) :=
  (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
    (MemLp.coeFn_toLp (memLp_coarseAtomFn hζ hπ s ψ₀ k))

theorem sobolevDualityPairing_nonhomogCoarseAtomFreq_right {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (f : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s)) (k : ℕ) :
    sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) =
      ∫ ω, (f : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) *
        charPairing hζ hπ (cosetRep p c ζ π k) ω ∂(localAddHaar K) := by
  simp only [sobolevDualityPairing]
  refine integral_congr_ae ?_
  filter_upwards [nonhomogCoarseAtomFreq_coeFn hζ hπ (-s) ψtilde₀ k] with ω hω
  rw [hω, star_mul, star_star]; ring

omit [CharP K p] in
lemma map_mulLeft_units_zpow_haar {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (j : ℕ) :
    Measure.map (fun ω : K ↦ ((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) (localAddHaar K) =
      ((((p ^ c : ℝ≥0)⁻¹) ^ j : ℝ≥0) : ℝ≥0∞) • localAddHaar K := by
  let u_neg : Kˣ := π ^ (-(j : ℤ))
  have hcard : Nat.card 𝓀[K] = p ^ c := hζ.1
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  have habs_inv : normalizedAbsoluteValue K ((u_neg : K)⁻¹) =
      ((p ^ c : ℝ≥0)⁻¹) ^ j := by
    have hinv_eq : ((u_neg : K)⁻¹) = (ϖ : K) ^ j := by
      simp [u_neg, zpow_neg, zpow_natCast, hϖ_eq]
    rw [hinv_eq, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hcard, Nat.cast_pow]
    push_cast; rfl
  ext E hE
  rw [Measure.map_apply (measurable_const_mul _) hE, smul_apply, smul_eq_mul]
  have hpre : (fun ω : K ↦ (u_neg : K) * ω) ⁻¹' E = ((u_neg⁻¹ : Kˣ) : K) • E := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
    refine ⟨fun hω ↦ ⟨(u_neg : K) * ω, hω, ?_⟩, ?_⟩
    · rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · rintro ⟨y, hy, rfl⟩
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      exact hy
  rw [hpre, Units.val_inv_eq_inv_val,
    addHaar_smul_of_isNonarchimedeanLocalField (localAddHaar K) (u_neg⁻¹)]
  congr 1
  exact congrArg ENNReal.ofNNReal habs_inv

omit [CharP K p] in
lemma map_mulLeft_units_zpow_pos_haar {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (j : ℕ) :
    Measure.map (fun ω : K ↦ ((π ^ (j : ℤ) : Kˣ) : K) * ω) (localAddHaar K) =
      (((p ^ c : ℝ≥0) ^ j : ℝ≥0) : ℝ≥0∞) • localAddHaar K := by
  let u_pos : Kˣ := π ^ (j : ℤ)
  have hcard : Nat.card 𝓀[K] = p ^ c := hζ.1
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  have habs_inv : normalizedAbsoluteValue K ((u_pos : K)⁻¹) = (p ^ c : ℝ≥0) ^ j := by
    have hinv_eq : ((u_pos : K)⁻¹) = ((ϖ : K) ^ j)⁻¹ := by
      simp [u_pos, zpow_natCast, hϖ_eq]
    rw [hinv_eq, map_inv₀, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hcard, Nat.cast_pow]
    push_cast; simp
  ext E hE
  rw [Measure.map_apply (measurable_const_mul _) hE, smul_apply, smul_eq_mul]
  have hpre : (fun ω : K ↦ (u_pos : K) * ω) ⁻¹' E = ((u_pos⁻¹ : Kˣ) : K) • E := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
    refine ⟨fun hω ↦ ⟨(u_pos : K) * ω, hω, ?_⟩, ?_⟩
    · rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · rintro ⟨y, hy, rfl⟩
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      exact hy
  rw [hpre, Units.val_inv_eq_inv_val,
    addHaar_smul_of_isNonarchimedeanLocalField (localAddHaar K) (u_pos⁻¹)]
  congr 1
  exact congrArg ENNReal.ofNNReal habs_inv

lemma memLp_fineAtomFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (j k : ℕ) :
    MemLp (fun ω : K ↦
      ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
        (ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
      2 (sobolevFreqMeasure K s) := by
  have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
  let u_pos : Kˣ := π ^ (j : ℤ)
  have hcard : Nat.card 𝓀[K] = p ^ c := hζ.1
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  have hw_bound : ∀ ω : K,
      sobolevWeight K s ω ≤
        max 1 (((p ^ c : ℝ) ^ (2 : ℝ)) ^ ((j : ℝ) * s)) *
          sobolevWeight K s ((u_pos : K) * ω) := by
    intro ω
    have hu_val : (u_pos : K) = (ϖ : K) ^ j := by
      simp [u_pos, zpow_natCast, hϖ_eq]
    have habs_u : (normalizedAbsoluteValue K ω : ℝ) =
        (p ^ c : ℝ) ^ j * (normalizedAbsoluteValue K ((u_pos : K) * ω) : ℝ) := by
      rw [map_mul, hu_val, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hcard]
      have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by
        exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
      push_cast; rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hq_pos.ne'), one_mul]
    have hq_ge1 : (1 : ℝ) ≤ (p ^ c : ℝ) := by
      exact_mod_cast (Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt).le
    have hqj_ge1 : (1 : ℝ) ≤ (p ^ c : ℝ) ^ j := one_le_pow₀ hq_ge1
    have hqj2_ge1 : (1 : ℝ) ≤ ((p ^ c : ℝ) ^ j) ^ 2 := one_le_pow₀ hqj_ge1
    have hbase_le : 1 + (normalizedAbsoluteValue K ((u_pos : K) * ω) : ℝ) ^ 2 ≤
        1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 := by
      rw [habs_u, mul_pow]
      nlinarith [sq_nonneg (normalizedAbsoluteValue K ((u_pos : K) * ω) : ℝ)]
    have hbase_ge : 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 ≤
        ((p ^ c : ℝ) ^ (2 : ℝ)) ^ (j : ℝ) *
          (1 + (normalizedAbsoluteValue K ((u_pos : K) * ω) : ℝ) ^ 2) := by
      rw [habs_u, mul_pow]
      have hpow_eq : ((p ^ c : ℝ) ^ (2 : ℝ)) ^ (j : ℝ) = ((p ^ c : ℝ) ^ j) ^ 2 := by
        rw [← Real.rpow_natCast ((p ^ c : ℝ) ^ j) 2, ← Real.rpow_natCast (p ^ c : ℝ) j,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hpow_eq]
      nlinarith [sq_nonneg (normalizedAbsoluteValue K ((u_pos : K) * ω) : ℝ)]
    by_cases hs : 0 ≤ s
    · have h1 := Real.rpow_le_rpow (by positivity) hbase_ge hs
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sobolevWeight_pos s _).le)
    · push Not at hs
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le hs.le).trans
        (le_mul_of_one_le_left (sobolevWeight_pos s _).le (le_max_left _ _))
  let scale : ℂ := ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ)
  let C : ℝ := max 1 (((p ^ c : ℝ) ^ (2 : ℝ)) ^ ((j : ℝ) * s))
  have hψ_int : Integrable (fun ω ↦ ‖(ψₗ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω)
      (localAddHaar K) := by
    have hhint := (Lp.memLp ψₗ).integrable_norm_rpow (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hhint
    dsimp only [sobolevFreqMeasure] at hhint
    have hhint2 := (integrable_withDensity_iff (sobolevWeightENNReal_measurable s)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hhint
    refine hhint2.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [sobolevWeightENNReal, ENNReal.toReal_ofReal (sobolevWeight_pos s ω).le, mul_comm]
  have hemb : MeasurableEmbedding (fun ω : K ↦ (u_pos : K) * ω) :=
    (Homeomorph.mulLeft₀ (u_pos : K) (Units.ne_zero u_pos)).measurableEmbedding
  have hcomp_int : Integrable
      (fun ω ↦ ‖(ψₗ : K → ℂ) ((u_pos : K) * ω)‖ ^ 2 * sobolevWeight K s ((u_pos : K) * ω))
      (localAddHaar K) := by
    change Integrable ((fun ω ↦ ‖(ψₗ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) ∘
      (fun ω : K ↦ (u_pos : K) * ω)) (localAddHaar K)
    rw [← hemb.integrable_map_iff, map_mulLeft_units_zpow_pos_haar hζ hπ j]
    exact hψ_int.smul_measure ENNReal.coe_ne_top
  have haesm_fn : AEStronglyMeasurable (fun ω : K ↦
      scale * (ψₗ : K → ℂ) ((u_pos : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_pos : K) * ω)))
      (sobolevFreqMeasure K s) := by
    have hψ_ae_haar : AEStronglyMeasurable (ψₗ : K → ℂ) (localAddHaar K) :=
      (Lp.aestronglyMeasurable ψₗ).mono_ac (haar_absolutelyContinuous_sobolevFreqMeasure s)
    have hcomp_ae : AEStronglyMeasurable (fun ω : K ↦ (ψₗ : K → ℂ) ((u_pos : K) * ω))
        (localAddHaar K) := by
      have h1 : AEStronglyMeasurable (ψₗ : K → ℂ)
          (Measure.map (fun ω : K ↦ (u_pos : K) * ω) (localAddHaar K)) := by
        rw [map_mulLeft_units_zpow_pos_haar hζ hπ j]
        exact hψ_ae_haar.smul_measure _
      exact h1.comp_measurable hemb.measurable
    have hchar_cont : Continuous (fun ω : K ↦
        star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_pos : K) * ω))) := by
      simp_rw [charPairing_apply]
      exact continuous_star.comp (hchar.1.comp (continuous_const.mul
        (continuous_const.mul continuous_id)))
    have hae_haar : AEStronglyMeasurable (fun ω : K ↦
        scale * (ψₗ : K → ℂ) ((u_pos : K) * ω) *
          star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_pos : K) * ω)))
        (localAddHaar K) :=
      (aestronglyMeasurable_const.mul hcomp_ae).mul hchar_cont.aestronglyMeasurable
    exact hae_haar.mono_ac (sobolevFreqMeasure_absolutelyContinuous_haar s)
  rw [memLp_two_iff_integrable_sq_norm haesm_fn]
  dsimp only [sobolevFreqMeasure]
  refine (integrable_withDensity_iff (sobolevWeightENNReal_measurable (K := K) s)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
  refine ((hcomp_int.const_mul (‖scale‖ ^ 2 * C))).mono'
    ((haesm_fn.mono_ac (haar_absolutelyContinuous_sobolevFreqMeasure s)).norm.pow 2 |>.mul
      (sobolevWeightENNReal_measurable (K := K) s).ennreal_toReal.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnorm_fn :
      ‖scale * (ψₗ : K → ℂ) ((u_pos : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_pos : K) * ω))‖ =
      ‖scale‖ * ‖(ψₗ : K → ℂ) ((u_pos : K) * ω)‖ := by
    rw [norm_mul, norm_mul, norm_star, charPairing_apply, hchar.2.1, mul_one]
  have hnonneg :
      0 ≤ ‖scale‖ ^ 2 * ‖(ψₗ : K → ℂ) ((u_pos : K) * ω)‖ ^ 2 * sobolevWeight K s ω :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sobolevWeight_pos s ω).le
  rw [hnorm_fn, mul_pow, sobolevWeightENNReal,
    ENNReal.toReal_ofReal (sobolevWeight_pos s ω).le, Real.norm_of_nonneg hnonneg]
  calc ‖scale‖ ^ 2 * ‖(ψₗ : K → ℂ) ((u_pos : K) * ω)‖ ^ 2 * sobolevWeight K s ω
    _ ≤ ‖scale‖ ^ 2 * ‖(ψₗ : K → ℂ) ((u_pos : K) * ω)‖ ^ 2 *
          (C * sobolevWeight K s ((u_pos : K) * ω)) := by
        gcongr; exact hw_bound ω
    _ = ‖scale‖ ^ 2 * C *
          (‖(ψₗ : K → ℂ) ((u_pos : K) * ω)‖ ^ 2 * sobolevWeight K s ((u_pos : K) * ω)) := by
        ring

/-- Frequency-domain fine wavelet atom
$\widehat{\psi_{\ell,j,k}^s}(\omega) = q^{-j(1/2 + s)}\widehat{\psi_\ell}(\mathfrak{p}^j\omega)
\overline{\chi_{u(k)}(\mathfrak{p}^j\omega)}$ for $j, k \in \mathbb{N}_0$, corresponding to the
$L^2$-unitary spatial dilation normalization
$\psi_{\ell,j,k}^s(x) = q^{j(1/2 - s)}\psi_\ell(\mathfrak{p}^{-j} x - u(k))$
(Section 3, eq. `3.1`, eq. `3.5`, and eq. `3.12`, with $m^d = q = p^c$). -/
def nonhomogFineAtomFreq {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (j k : ℕ) : SobolevFreqSpace K s :=
  (memLp_fineAtomFn hζ hπ s ψₗ j k).toLp _

theorem nonhomogFineAtomFreq_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (j k : ℕ) :
    (nonhomogFineAtomFreq hζ hπ s ψₗ j k : K → ℂ) =ᵐ[localAddHaar K]
      fun ω ↦ ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
        (ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) :=
  (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
    (MemLp.coeFn_toLp (memLp_fineAtomFn hζ hπ s ψₗ j k))

/-- $L^2$-isometry of fine-scale wavelet atoms at $s = 0$:
$\|\psi_{\ell,j,k}^0\|_{H^0(K)} = \|\psi_\ell\|_{H^0(K)}$ for all $j, k \in \mathbb{N}_0$. -/
theorem norm_nonhomogFineAtomFreq_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (ψₗ : SobolevFreqSpace K 0) (j k : ℕ) :
    ‖nonhomogFineAtomFreq hζ hπ 0 ψₗ j k‖ = ‖ψₗ‖ := by
  have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
  let u_pos : Kˣ := π ^ (j : ℤ)
  have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
  have hsc_sq :
      ‖((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + 0)))) : ℝ) : ℂ)‖ ^ 2 =
        ((p ^ c : ℝ) ^ j)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
    have hexp : -((j : ℝ) * ((1 : ℝ) / 2 + 0)) * ((2 : ℕ) : ℝ) = -((j : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_neg hq_pos.le, Real.rpow_natCast]
  have hsq : ‖nonhomogFineAtomFreq hζ hπ 0 ψₗ j k‖ ^ 2 = ‖ψₗ‖ ^ 2 := by
    rw [sobolevFreqSpace_norm_sq, sobolevFreqSpace_norm_sq]
    have hae :
        (fun ω : K ↦ ‖(nonhomogFineAtomFreq hζ hπ 0 ψₗ j k : K → ℂ) ω‖ ^ 2 *
          sobolevWeight K 0 ω) =ᵐ[localAddHaar K]
        fun ω : K ↦ ((p ^ c : ℝ) ^ j)⁻¹ * ‖(ψₗ : K → ℂ) ((u_pos : K) * ω)‖ ^ 2 := by
      filter_upwards [nonhomogFineAtomFreq_coeFn hζ hπ 0 ψₗ j k] with ω hω
      rw [hω, norm_mul, norm_mul, norm_star, charPairing_apply, hchar.2.1, mul_one,
        mul_pow, hsc_sq, sobolevWeight_zero, mul_one]
    rw [integral_congr_ae hae, integral_const_mul]
    have hemb : MeasurableEmbedding (fun ω : K ↦ (u_pos : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_pos : K) (Units.ne_zero u_pos)).measurableEmbedding
    have hcov (F : K → ℝ) :
        (∫ ω, F ((u_pos : K) * ω) ∂(localAddHaar K)) =
        (p ^ c : ℝ) ^ j * ∫ η, F η ∂(localAddHaar K) := by
      rw [← hemb.integral_map, map_mulLeft_units_zpow_pos_haar hζ hπ j, integral_smul_measure]
      simp [ENNReal.toReal_pow]
    have hcancel : ((p ^ c : ℝ) ^ j)⁻¹ * (p ^ c : ℝ) ^ j = 1 :=
      inv_mul_cancel₀ (pow_ne_zero j hq_pos.ne')
    rw [hcov (fun η ↦ ‖(ψₗ : K → ℂ) η‖ ^ 2), ← mul_assoc, hcancel, one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    simp [sobolevWeight_zero]
  nlinarith [norm_nonneg (nonhomogFineAtomFreq hζ hπ 0 ψₗ j k), norm_nonneg ψₗ]

theorem sobolevDualityPairing_nonhomogFineAtomFreq_right {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (f : SobolevFreqSpace K s) (ψtildeₗ : SobolevFreqSpace K (-s)) (j k : ℕ) :
    sobolevDualityPairing f (nonhomogFineAtomFreq hζ hπ (-s) ψtildeₗ j k) =
      ∫ ω, (f : K → ℂ) ω *
        ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 - s)))) : ℝ) : ℂ) *
        star ((ψtildeₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω)
        ∂(localAddHaar K) := by
  simp only [sobolevDualityPairing]
  refine integral_congr_ae ?_
  filter_upwards [nonhomogFineAtomFreq_coeFn hζ hπ (-s) ψtildeₗ j k] with ω hω
  rw [hω, star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  have hneg : -((j : ℝ) * ((1 : ℝ) / 2 + -s)) = -((j : ℝ) * ((1 : ℝ) / 2 - s)) := by ring
  rw [hneg]; ring

theorem sobolevDualityPairing_nonhomogFineAtomFreq_left {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) (j k : ℕ) :
    sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s ψₗ j k) g =
      ∫ ω, ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
        (ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
        star ((g : K → ℂ) ω) ∂(localAddHaar K) := by
  simp only [sobolevDualityPairing]
  refine integral_congr_ae ?_
  filter_upwards [nonhomogFineAtomFreq_coeFn hζ hπ s ψₗ j k] with ω hω
  rw [hω]

theorem sobolevDualityPairing_nonhomogCoarseAtomFreq_left {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψ₀ : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) (k : ℕ) :
    sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g =
      ∫ ω, (ψ₀ : K → ℂ) ω *
        star (charPairing hζ hπ (cosetRep p c ζ π k) ω) *
        star ((g : K → ℂ) ω) ∂(localAddHaar K) := by
  simp only [sobolevDualityPairing]
  refine integral_congr_ae ?_
  filter_upwards [nonhomogCoarseAtomFreq_coeFn hζ hπ s ψ₀ k] with ω hω
  rw [hω]

/-- Bessel condition for the nonhomogeneous wavelet system $X^s(\psi_0; \Psi)$ on a closed
subspace $V \subseteq H^s(K)$ with Bessel bound $B > 0$ (Section 3, line 215 & line 353). -/
@[expose] def IsNonhomogWaveletBessel {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (V : Submodule ℂ (SobolevFreqSpace K s)) (B : ℝ) : Prop :=
  0 < B ∧
    ∀ f : V,
      Summable (fun k : ℕ ↦
        ‖∫ ω, ((f : SobolevFreqSpace K s) : K → ℂ) ω * star ((ψ₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ∧
      (∀ (l : Fin L) (j : ℕ), Summable (fun k : ℕ ↦
        ‖∫ ω, ((f : SobolevFreqSpace K s) : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          star ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2)) ∧
      (∀ l : Fin L, Summable (fun j : ℕ ↦ ∑' k : ℕ,
        ‖∫ ω, ((f : SobolevFreqSpace K s) : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          star ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2)) ∧
      (∑' k : ℕ,
        ‖∫ ω, ((f : SobolevFreqSpace K s) : K → ℂ) ω * star ((ψ₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) +
      (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
        ‖∫ ω, ((f : SobolevFreqSpace K s) : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          star ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤
        B * ‖(f : SobolevFreqSpace K s)‖ ^ 2

theorem isNonhomogWaveletBessel_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (V : Submodule ℂ (SobolevFreqSpace K s)) (B : ℝ) :
    IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ V B ↔
      0 < B ∧
        ∀ f : V,
          Summable (fun k : ℕ ↦
            ‖∫ ω, ((f : SobolevFreqSpace K s) : K → ℂ) ω * star ((ψ₀ : K → ℂ) ω) *
              charPairing hζ hπ (cosetRep p c ζ π k) ω *
              ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ∧
          (∀ (l : Fin L) (j : ℕ), Summable (fun k : ℕ ↦
            ‖∫ ω, ((f : SobolevFreqSpace K s) : K → ℂ) ω *
              ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
              star ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
              charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2)) ∧
          (∀ l : Fin L, Summable (fun j : ℕ ↦ ∑' k : ℕ,
            ‖∫ ω, ((f : SobolevFreqSpace K s) : K → ℂ) ω *
              ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
              star ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
              charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2)) ∧
          (∑' k : ℕ,
            ‖∫ ω, ((f : SobolevFreqSpace K s) : K → ℂ) ω * star ((ψ₀ : K → ℂ) ω) *
              charPairing hζ hπ (cosetRep p c ζ π k) ω *
              ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) +
          (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
            ‖∫ ω, ((f : SobolevFreqSpace K s) : K → ℂ) ω *
              ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
              star ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
              charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤
            B * ‖(f : SobolevFreqSpace K s)‖ ^ 2 :=
  Iff.rfl

/-- Nonhomogeneous wavelet bi-frame `(NWBF)` condition for
$(X^s(\psi_0; \Psi), X^{-s}(\tilde{\psi}_0; \tilde{\Psi}))$ on
$(FH^s(\Omega), FH^{-s}(\Omega))$ (Section 3, Definition in Theorem 3.3 & eq. `3.13`,
lines 353–367). -/
@[expose] def IsNonhomogWaveletBiframe {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (Ω : Set K) (B₁ B₂ : ℝ) : Prop :=
  IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁ ∧
  IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂ ∧
  ∀ (f : reducingSubspace K s Ω) (g : reducingSubspace K (-s) Ω),
    (∑' k : ℕ,
      sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
      sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
        (g : SobolevFreqSpace K (-s))) +
    (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
      sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
      sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
        (g : SobolevFreqSpace K (-s))) =
    sobolevDualityPairing (f : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s))

theorem isNonhomogWaveletBiframe_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (Ω : Set K) (B₁ B₂ : ℝ) :
    IsNonhomogWaveletBiframe hζ hπ s ψ₀ ψtilde₀ Ψ Ψtilde Ω B₁ B₂ ↔
      IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁ ∧
      IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂ ∧
      ∀ (f : reducingSubspace K s Ω) (g : reducingSubspace K (-s) Ω),
        (∑' k : ℕ,
          sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
          sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (g : SobolevFreqSpace K (-s))) +
        (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (g : SobolevFreqSpace K (-s))) =
        sobolevDualityPairing (f : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) :=
  Iff.rfl

end NonhomogWaveletBiframe

end Papers.arxiv_2110_11243
