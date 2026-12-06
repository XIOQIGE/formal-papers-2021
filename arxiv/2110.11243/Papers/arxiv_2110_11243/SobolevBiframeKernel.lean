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

public import Papers.arxiv_2110_11243.SobolevBiframeSynthesis

/-!
# Frequency-Domain Bi-Frame Kernel and Energy / Pairing Identities

This module defines the frequency-domain bi-frame kernel condition `(3.12)` from Section 3 of
M. Y. Bhat, *Characterization of Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of
Sobolev Spaces over Local Fields of Prime Characteristics* (`arXiv:2110.11243`), and proves the
dominated convergence estimates, Lemma 3.1 (`l 3.1`, eq. `3.1`), and Lemma 3.2 (`l 3.2`, eq. `3.5`):

* `Papers.«arxiv-2110.11243».IsNonhomogWaveletBiframeKernel`,
  `Papers.«arxiv-2110.11243».isNonhomogWaveletBiframeKernel_iff`: the frequency-domain bi-frame
  kernel characterization `(3.12)` on a reducing-subspace support $\Omega \subseteq K$.
* `Papers.«arxiv-2110.11243».fineKernel_hasSum_setIntegral`: dominated convergence for the
  scale-summed fine-scale kernel series on $\Omega \cap (\Omega - u(r)) \cap B_K(-R)$.
* `Papers.«arxiv-2110.11243».nonhomogWavelet_biframe_pairing_identity_ae`,
  `Papers.«arxiv-2110.11243».nonhomogWavelet_biframe_pairing_identity`: Lemma 3.2 (`l 3.2`,
  eq. `3.5`).
* `Papers.«arxiv-2110.11243».nonhomogWavelet_frame_energy_identity`: Lemma 3.1 (`l 3.1`,
  eq. `3.1`).

## Source correspondence

* `main.tex` (Section 3, lines 215–401):
  - Lemma 3.1 (`l 3.1`, eq. `3.1`, lines 215–291): `nonhomogWavelet_frame_energy_identity`.
  - Lemma 3.2 (`l 3.2`, eq. `3.5`, lines 292–349): `nonhomogWavelet_biframe_pairing_identity_ae`,
    `nonhomogWavelet_biframe_pairing_identity`.
  - Theorem 3.3 (`t 3.1`, eq. `3.12`, lines 352–401): `IsNonhomogWaveletBiframeKernel` and
    supporting kernel convergence estimates.
-/

public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section BiframeKernel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- Frequency-domain bi-frame kernel condition `(3.12)` on a measurable frequency support
$\Omega \subseteq K$:
- a.e. convergence on $\Omega$ of the $r = 0$ scale series
  $\sum_{j=0}^\infty \widehat{\psi_\ell}(\mathfrak{p}^j\omega)
  \overline{\widehat{\tilde{\psi}_\ell}(\mathfrak{p}^j\omega)}$ for each $\ell$;
- for $r = 0$: $\widehat{\psi_0}(\omega)\overline{\widehat{\tilde{\psi}_0}(\omega)} +
  \sum_{\ell=1}^L \sum_{j=0}^\infty
  \widehat{\psi_\ell}(\mathfrak{p}^j\omega)
  \overline{\widehat{\tilde{\psi}_\ell}(\mathfrak{p}^j\omega)} = 1$ a.e. on $\Omega$;
- for $r \ge 1$: $\widehat{\psi_0}(\omega)\overline{\widehat{\tilde{\psi}_0}(\omega + u(r))} +
  \sum_{\ell=1}^L \sum_{j=0}^{\kappa(r)}
  \widehat{\psi_\ell}(\mathfrak{p}^j\omega)
  \overline{\widehat{\tilde{\psi}_\ell}(\mathfrak{p}^j(\omega + u(r)))} = 0$
  a.e. on $\Omega \cap (\Omega - u(r))$. -/
@[expose] def IsNonhomogWaveletBiframeKernel {hc : 0 < c} {ζ : Fin c → K}
    (_hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (Ω : Set K) : Prop :=
  (∀ l : Fin L, ∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω →
    Summable (fun j : ℕ ↦
      (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
        star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))) ∧
  (∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω →
    (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
      (∑ l : Fin L, ∑' j : ℕ,
        (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) = 1) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ᵐ ω ∂(localAddHaar K),
    ω ∈ Ω ∧ ω + cosetRep p c ζ π r ∈ Ω →
    (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
      (∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
        (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) = 0)

omit [CharP K p] in
theorem isNonhomogWaveletBiframeKernel_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (Ω : Set K) :
    IsNonhomogWaveletBiframeKernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde Ω ↔
      (∀ l : Fin L, ∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω →
        Summable (fun j : ℕ ↦
          (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))) ∧
      (∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω →
        (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
          (∑ l : Fin L, ∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) = 1) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ᵐ ω ∂(localAddHaar K),
        ω ∈ Ω ∧ ω + cosetRep p c ζ π r ∈ Ω →
        (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
          (∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) = 0) :=
  Iff.rfl

/-- Pointwise AM–GM upper bound for the $j$-th fine-scale kernel term at coset shift $u(r)$ and
frequency $\omega \in K$. -/
def fineKernelBound {hc : 0 < c} {ζ : Fin c → K}
    (_hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (ψtildeₗ : SobolevFreqSpace K (-s))
    (r j : ℕ) (ω : K) : ℝ :=
  (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
      ‖(ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 +
    ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
      ‖(ψtildeₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2) / 2

omit [CharP K p] in
lemma fineKernelBound_nonneg {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (ψtildeₗ : SobolevFreqSpace K (-s))
    (r j : ℕ) (ω : K) :
    0 ≤ fineKernelBound hζ hπ s ψₗ ψtildeₗ r j ω := by
  dsimp [fineKernelBound]
  positivity

omit [CharP K p] in
lemma norm_fineKernelTerm_le_fineKernelBound {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (ψtildeₗ : SobolevFreqSpace K (-s))
    (r j : ℕ) (ω : K) :
    ‖(ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
        star ((ψtildeₗ : K → ℂ)
          (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))‖ ≤
      fineKernelBound hζ hπ s ψₗ ψtildeₗ r j ω := by
  have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
  rw [norm_mul, norm_star]
  let a : ℝ := ((p ^ c : ℝ) ^ (-(j : ℝ) * s)) *
    ‖(ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖
  let b : ℝ := ((p ^ c : ℝ) ^ (-(j : ℝ) * (-s))) *
    ‖(ψtildeₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖
  have hab_cancel : ((p ^ c : ℝ) ^ (-(j : ℝ) * s)) * ((p ^ c : ℝ) ^ (-(j : ℝ) * (-s))) = 1 := by
    rw [← Real.rpow_add hq_pos]
    have hexp : -(j : ℝ) * s + -(j : ℝ) * -s = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hab_eq :
      ‖(ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ *
        ‖(ψtildeₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ =
      a * b := by
    dsimp [a, b]
    calc ‖(ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ *
          ‖(ψtildeₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖
      _ = 1 * (‖(ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ *
            ‖(ψtildeₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖) :=
            (one_mul _).symm
      _ = _ := by rw [← hab_cancel]; ring
  have ha_sq : a ^ 2 = ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
      ‖(ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 := by
    dsimp [a]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    congr 2; push_cast; ring
  have hb_sq : b ^ 2 = ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
      ‖(ψtildeₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2 := by
    dsimp [b]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    congr 2; push_cast; ring
  have h2ab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by linarith [two_mul_le_add_sq a b]
  rw [hab_eq]
  calc a * b
    _ ≤ (a ^ 2 + b ^ 2) / 2 := h2ab
    _ = fineKernelBound hζ hπ s ψₗ ψtildeₗ r j ω := by
          rw [ha_sq, hb_sq]; dsimp [fineKernelBound]

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma add_cosetRep_mem_valuationBall {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {R r : ℕ} (hr : r < (p ^ c) ^ R) {ω : K} (hω : ω ∈ valuationBall K (-(R : ℤ))) :
    ω + cosetRep p c ζ π r ∈ valuationBall K (-(R : ℤ)) := by
  have hur : cosetRep p c ζ π r ∈ valuationBall K (-(R : ℤ)) := by
    apply cosetRep_vadd_integer_subset_valuationBall hζ hπ R r hr
    exact ⟨0, zero_mem _, by simp⟩
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
    mem_smul_set] at hω hur ⊢
  rcases hω with ⟨z₁, hz₁, rfl⟩
  rcases hur with ⟨z₂, hz₂, hz₂_eq⟩
  refine ⟨z₁ + z₂, add_mem hz₁ hz₂, ?_⟩
  rw [← hz₂_eq]
  simp only [smul_eq_mul, mul_add]

omit [CharP K p] in
lemma sobolevFreqMeasure_inter_valuationBall_lt_top {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) {Ω : Set K} (hΩ : MeasurableSet Ω) (R : ℕ) :
    sobolevFreqMeasure K s (Ω ∩ valuationBall K (-(R : ℤ))) < ∞ := by
  have hball_meas : MeasurableSet (valuationBall K (-(R : ℤ))) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
    exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet
  rw [sobolevFreqMeasure_apply s (hΩ.inter hball_meas)]
  let W : ℝ := max 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ s)
  calc ∫⁻ ω in Ω ∩ valuationBall K (-(R : ℤ)),
        ENNReal.ofReal (sobolevWeight K s ω) ∂(localAddHaar K)
    _ ≤ ∫⁻ _ in Ω ∩ valuationBall K (-(R : ℤ)), ENNReal.ofReal W ∂(localAddHaar K) :=
          setLIntegral_mono' (hΩ.inter hball_meas) fun ω hω ↦
            ENNReal.ofReal_le_ofReal (sobolevWeight_le_on_valuationBall hζ hπ s R hω.2)
    _ = ENNReal.ofReal W * localAddHaar K (Ω ∩ valuationBall K (-(R : ℤ))) :=
          setLIntegral_const _ (ENNReal.ofReal W)
    _ ≤ ENNReal.ofReal W * localAddHaar K (valuationBall K (-(R : ℤ))) :=
          mul_le_mul_right (measure_mono inter_subset_right) _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (isCompact_valuationBall_neg hπ R).measure_lt_top

lemma fineKernelBound_tsum_lintegral_lt_top {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂)
    {R r : ℕ} (hr : r < (p ^ c) ^ R) (l : Fin L) :
    (∑' j : ℕ, ∫⁻ ω in
      Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π r) ⁻¹' Ω) ∩ valuationBall K (-(R : ℤ)),
      ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω) ∂(localAddHaar K)) < ∞ := by
  have hball_meas : MeasurableSet (valuationBall K (-(R : ℤ))) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
    exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet
  let S_r : Set K :=
    Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π r) ⁻¹' Ω) ∩ valuationBall K (-(R : ℤ))
  have hSr_meas : MeasurableSet S_r :=
    (hΩ.inter ((measurable_id.add measurable_const) hΩ)).inter hball_meas
  have hS_sub1 : S_r ⊆ Ω ∩ valuationBall K (-(R : ℤ)) := fun ω hω ↦ ⟨hω.1.1, hω.2⟩
  have hS_sub2 : (fun ω : K ↦ ω + cosetRep p c ζ π r) '' S_r ⊆
      Ω ∩ valuationBall K (-(R : ℤ)) := by
    rintro _ ⟨ω, hω, rfl⟩
    exact ⟨hω.1.2, add_cosetRep_mem_valuationBall hζ hπ hr hω.2⟩
  have hterm_le (j : ℕ) :
      (∫⁻ ω in S_r, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)
        ∂(localAddHaar K)) ≤
      (∫⁻ ω in Ω ∩ valuationBall K (-(R : ℤ)),
        ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
          ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) +
      (∫⁻ η in Ω ∩ valuationBall K (-(R : ℤ)),
        ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
          ‖(Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * η)‖ ^ 2) ∂(localAddHaar K)) := by
    have hpt :
        (∫⁻ ω in S_r, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)
          ∂(localAddHaar K)) ≤
        (∫⁻ ω in S_r,
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) +
        (∫⁻ ω in S_r,
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
            ‖(Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2)
          ∂(localAddHaar K)) := by
      have h1 :
          (∫⁻ ω in S_r, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)
            ∂(localAddHaar K)) ≤
          ∫⁻ ω in S_r,
            (ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
                ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2) +
              ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
                ‖(Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2))
            ∂(localAddHaar K) := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [fineKernelBound]
        linarith [show 0 ≤ ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 by positivity,
          show 0 ≤ ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
            ‖(Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2 by
              positivity]
      have hmeas1 : Measurable (fun ω : K ↦
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (((Lp.stronglyMeasurable (Ψ l)).measurable.comp
            (measurable_const_mul _)).norm.pow_const 2))
      exact h1.trans_eq (lintegral_add_left hmeas1 _)
    have hshift :
        (∫⁻ ω in S_r,
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
            ‖(Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2)
          ∂(localAddHaar K)) =
        ∫⁻ η in (fun ω : K ↦ ω + cosetRep p c ζ π r) '' S_r,
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
            ‖(Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * η)‖ ^ 2) ∂(localAddHaar K) := by
      have hemb : MeasurableEmbedding (fun ω : K ↦ ω + cosetRep p c ζ π r) :=
        (Homeomorph.addRight (cosetRep p c ζ π r)).measurableEmbedding
      have himg_meas : MeasurableSet ((fun ω : K ↦ ω + cosetRep p c ζ π r) '' S_r) :=
        hemb.measurableSet_image.mpr hSr_meas
      let g_enn : K → ℝ≥0∞ := fun η ↦
        ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
          ‖(Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * η)‖ ^ 2)
      rw [← lintegral_indicator hSr_meas, ← lintegral_indicator himg_meas]
      have hmap_eq :
          (∫⁻ η, ((fun ω : K ↦ ω + cosetRep p c ζ π r) '' S_r).indicator g_enn η
            ∂(localAddHaar K)) =
          ∫⁻ ω, ((fun ω : K ↦ ω + cosetRep p c ζ π r) '' S_r).indicator g_enn
            (ω + cosetRep p c ζ π r) ∂(localAddHaar K) := by
        conv_lhs => rw [← map_add_right_eq_self (localAddHaar K) (cosetRep p c ζ π r)]
        exact hemb.lintegral_map _
      rw [hmap_eq]
      refine lintegral_congr fun ω ↦ ?_
      have hmem_iff :
          ω + cosetRep p c ζ π r ∈ (fun x : K ↦ x + cosetRep p c ζ π r) '' S_r ↔ ω ∈ S_r :=
        ⟨by rintro ⟨x, hx, heq⟩; exact (add_right_cancel heq) ▸ hx, fun hω ↦ ⟨ω, hω, rfl⟩⟩
      by_cases hω : ω ∈ S_r
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hmem_iff.mpr hω)]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hmem_iff.mp hω)]
    exact hpt.trans (add_le_add (lintegral_mono_set hS_sub1)
      (hshift.le.trans (lintegral_mono_set hS_sub2)))
  calc (∑' j : ℕ, ∫⁻ ω in S_r, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)
        ∂(localAddHaar K))
    _ ≤ ∑' j : ℕ,
          ((∫⁻ ω in Ω ∩ valuationBall K (-(R : ℤ)),
              ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
                ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) +
            (∫⁻ η in Ω ∩ valuationBall K (-(R : ℤ)),
              ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
                ‖(Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * η)‖ ^ 2)
              ∂(localAddHaar K))) :=
          Summable.tsum_le_tsum hterm_le CompleteLattice.summable CompleteLattice.summable
    _ = (∑' j : ℕ, ∫⁻ ω in Ω ∩ valuationBall K (-(R : ℤ)),
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) +
        (∑' j : ℕ, ∫⁻ η in Ω ∩ valuationBall K (-(R : ℤ)),
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
            ‖(Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * η)‖ ^ 2)
          ∂(localAddHaar K)) :=
          CompleteLattice.summable.tsum_add CompleteLattice.summable
    _ ≤ ENNReal.ofReal B₁ * sobolevFreqMeasure K (-s) (Ω ∩ valuationBall K (-(R : ℤ))) +
        ENNReal.ofReal B₂ * sobolevFreqMeasure K (-(-s)) (Ω ∩ valuationBall K (-(R : ℤ))) :=
          add_le_add
            (bessel_fine_energy_lintegral_bound hζ hπ ψ₀ Ψ hΩ hbess₁ R l)
            (bessel_fine_energy_lintegral_bound hζ hπ ψtilde₀ Ψtilde hΩ hbess₂ R l)
    _ < ∞ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (sobolevFreqMeasure_inter_valuationBall_lt_top hζ hπ (-s) hΩ R),
           ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (sobolevFreqMeasure_inter_valuationBall_lt_top hζ hπ (-(-s)) hΩ R)⟩

lemma fineKernel_hasSum_setIntegral {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂)
    {R r : ℕ} (hr : r < (p ^ c) ^ R) (l : Fin L) :
    IntegrableOn (fun ω : K ↦ ∑' j : ℕ,
        (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
      (Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π r) ⁻¹' Ω) ∩ valuationBall K (-(R : ℤ)))
      (localAddHaar K) ∧
    ∀ {E : Set K} (_hE_meas : MeasurableSet E)
      (_hE_sub : E ⊆ Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π r) ⁻¹' Ω) ∩
        valuationBall K (-(R : ℤ)))
      {w : K → ℂ} (_hw_meas : Measurable w) {Cw : ℝ} (_hw_bdd : ∀ ω : K, ‖w ω‖ ≤ Cw),
      HasSum
        (fun j : ℕ ↦ ∫ ω in E, w ω *
          ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) ∂(localAddHaar K))
        (∫ ω in E, w ω *
          (∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) ∂(localAddHaar K)) := by
  let S_r : Set K :=
    Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π r) ⁻¹' Ω) ∩ valuationBall K (-(R : ℤ))
  let μS : Measure K := (localAddHaar K).restrict S_r
  have hb_meas (j : ℕ) : Measurable (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j) := by
    refine ((measurable_const.mul (((Lp.stronglyMeasurable (Ψ l)).measurable.comp
      (measurable_const_mul _)).norm.pow_const 2)).add
      (measurable_const.mul (((Lp.stronglyMeasurable (Ψtilde l)).measurable.comp
        ((measurable_const_mul _).comp (measurable_id.add measurable_const))).norm.pow_const
          2))).div_const 2
  have hb_enn_meas (j : ℕ) :
      Measurable (fun ω : K ↦ ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)) :=
    ENNReal.measurable_ofReal.comp (hb_meas j)
  have htsum_lt :
      (∫⁻ ω, ∑' j : ℕ, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω) ∂μS) <
        ∞ := by
    rw [lintegral_tsum fun j ↦ (hb_enn_meas j).aemeasurable]
    exact fineKernelBound_tsum_lintegral_lt_top hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
      hΩ hbess₁ hbess₂ hr l
  have hae_lt_top :
      ∀ᵐ ω ∂μS, (∑' j : ℕ, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)) < ∞ :=
    ae_lt_top (Measurable.tsum hb_enn_meas) htsum_lt.ne
  have hae_summable_b :
      ∀ᵐ ω ∂μS, Summable (fun j : ℕ ↦ fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω) := by
    filter_upwards [hae_lt_top] with ω hω
    have hsum_toReal :
        Summable (fun j : ℕ ↦
          (ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)).toReal) :=
      ENNReal.summable_toReal hω.ne
    refine hsum_toReal.congr fun j ↦ ?_
    exact ENNReal.toReal_ofReal (fineKernelBound_nonneg hζ hπ s (Ψ l) (Ψtilde l) r j ω)
  have hb_tsum_int :
      Integrable (fun ω : K ↦ ∑' j : ℕ, fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω) μS := by
    refine ⟨(Measurable.tsum hb_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr :
        (fun ω : K ↦ ‖∑' j : ℕ, fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω‖ₑ) =ᵐ[μS]
        fun ω : K ↦ ∑' j : ℕ, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω) := by
      filter_upwards [hae_summable_b] with ω hω
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (tsum_nonneg fun j ↦ fineKernelBound_nonneg hζ hπ s (Ψ l) (Ψtilde l) r j ω),
        ENNReal.ofReal_tsum_of_nonneg
          (fun j ↦ fineKernelBound_nonneg hζ hπ s (Ψ l) (Ψtilde l) r j ω) hω]
    rw [lintegral_congr_ae hcongr]
    exact htsum_lt
  let F (j : ℕ) (ω : K) : ℂ :=
    (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
      star ((Ψtilde l : K → ℂ)
        (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
  have hF_meas (j : ℕ) : Measurable (F j) :=
    ((Lp.stronglyMeasurable (Ψ l)).measurable.comp (measurable_const_mul _)).mul
      (continuous_star.measurable.comp ((Lp.stronglyMeasurable (Ψtilde l)).measurable.comp
        ((measurable_const_mul _).comp (measurable_id.add measurable_const))))
  refine ⟨?_, ?_⟩
  · refine hb_tsum_int.mono' (Measurable.tsum hF_meas).aestronglyMeasurable ?_
    filter_upwards [hae_summable_b] with ω hω
    have hF_summable : Summable (fun j : ℕ ↦ ‖F j ω‖) :=
      hω.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun j ↦ norm_fineKernelTerm_le_fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)
    calc ‖∑' j : ℕ, F j ω‖
      _ ≤ ∑' j : ℕ, ‖F j ω‖ := norm_tsum_le_tsum_norm hF_summable
      _ ≤ ∑' j : ℕ, fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω :=
            hF_summable.tsum_le_tsum
              (fun j ↦ norm_fineKernelTerm_le_fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω) hω
  · intro E hE_meas hE_sub w hw_meas Cw hw_bdd
    let C₀ : ℝ := max 0 Cw
    have hw_le (ω : K) : ‖w ω‖ ≤ C₀ := (hw_bdd ω).trans (le_max_right 0 Cw)
    have hμE : (localAddHaar K).restrict E = μS.restrict E :=
      (Measure.restrict_restrict_of_subset hE_sub).symm
    rw [hμE]
    refine hasSum_integral_of_dominated_convergence
      (fun j ω ↦ C₀ * fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)
      (fun j ↦ (hw_meas.mul (hF_meas j)).aestronglyMeasurable)
      (fun j ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      ?_
      ((hb_tsum_int.restrict).const_mul C₀ |>.congr (Filter.Eventually.of_forall fun ω ↦
        (tsum_mul_left).symm))
      ?_
    · rw [norm_mul]
      exact mul_le_mul (hw_le ω)
        (norm_fineKernelTerm_le_fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)
        (norm_nonneg _) (le_max_left 0 Cw)
    · filter_upwards [ae_restrict_of_ae hae_summable_b] with ω hω
      exact hω.mul_left C₀
    · filter_upwards [ae_restrict_of_ae hae_summable_b] with ω hω
      have hF_summable : Summable (fun j : ℕ ↦ F j ω) :=
        (hω.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun j ↦ norm_fineKernelTerm_le_fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)).of_norm
      exact hF_summable.hasSum.mul_left (w ω)

lemma fineKernel_ae_summable_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂)
    (l : Fin L) :
    ∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω →
      Summable (fun j : ℕ ↦
        (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) := by
  have hR (R : ℕ) :
      ∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω ∩ valuationBall K (-(R : ℤ)) →
        Summable (fun j : ℕ ↦
          (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) := by
    have hball_meas : MeasurableSet (valuationBall K (-(R : ℤ))) := by
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
      exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet
    have hpos : 0 < (p ^ c) ^ R := pow_pos (pow_pos (Fact.out : p.Prime).pos c) R
    have hlt := fineKernelBound_tsum_lintegral_lt_top hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
      hΩ hbess₁ hbess₂ hpos l
    have hS0 : Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π 0) ⁻¹' Ω) ∩ valuationBall K (-(R : ℤ)) =
        Ω ∩ valuationBall K (-(R : ℤ)) := by
      ext ω; simp [cosetRep_zero]
    rw [hS0] at hlt
    have hb_meas (j : ℕ) : Measurable (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) 0 j) := by
      refine ((measurable_const.mul (((Lp.stronglyMeasurable (Ψ l)).measurable.comp
        (measurable_const_mul _)).norm.pow_const 2)).add
        (measurable_const.mul (((Lp.stronglyMeasurable (Ψtilde l)).measurable.comp
          ((measurable_const_mul _).comp (measurable_id.add measurable_const))).norm.pow_const
            2))).div_const 2
    have hb_enn_meas (j : ℕ) :
        Measurable (fun ω : K ↦ ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) 0 j ω)) :=
      ENNReal.measurable_ofReal.comp (hb_meas j)
    let μR := (localAddHaar K).restrict (Ω ∩ valuationBall K (-(R : ℤ)))
    have htsum_lt :
        (∫⁻ ω, ∑' j : ℕ, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) 0 j ω) ∂μR) <
          ∞ := by
      rw [lintegral_tsum fun j ↦ (hb_enn_meas j).aemeasurable]
      exact hlt
    have hae_lt :
        ∀ᵐ ω ∂μR, (∑' j : ℕ, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) 0 j ω)) < ∞ :=
      ae_lt_top (Measurable.tsum hb_enn_meas) htsum_lt.ne
    rw [ae_restrict_iff' (hΩ.inter hball_meas)] at hae_lt
    filter_upwards [hae_lt] with ω hω hmem
    have hsum_b : Summable (fun j : ℕ ↦ fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) 0 j ω) := by
      refine (ENNReal.summable_toReal (hω hmem).ne).congr fun j ↦ ?_
      exact ENNReal.toReal_ofReal (fineKernelBound_nonneg hζ hπ s (Ψ l) (Ψtilde l) 0 j ω)
    have hsum_norm : Summable (fun j : ℕ ↦
        ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))‖) := by
      refine hsum_b.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      have hle := norm_fineKernelTerm_le_fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) 0 j ω
      simpa [cosetRep_zero, add_zero] using hle
    exact hsum_norm.of_norm
  filter_upwards [ae_all_iff.mpr hR] with ω hall hωΩ
  obtain ⟨R, hRmem⟩ := exists_valuationBall_neg_of_mem hζ hπ ω
  exact hall R ⟨hωΩ, hRmem⟩

omit [CharP K p] in
lemma integrableOn_sq_dilated_ball {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψₗ : SobolevFreqSpace K s) (R j : ℕ) :
    IntegrableOn (fun ω : K ↦ ‖(ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2)
      (valuationBall K (-(R : ℤ))) (localAddHaar K) := by
  let u_pos : Kˣ := π ^ (j : ℤ)
  have hemb : MeasurableEmbedding (fun ω : K ↦ (u_pos : K) * ω) :=
    (Homeomorph.mulLeft₀ (u_pos : K) u_pos.ne_zero).measurableEmbedding
  have hψ_w : Integrable (fun η : K ↦ ‖(ψₗ : K → ℂ) η‖ ^ 2 * sobolevWeight K s η)
      (localAddHaar K) := integrable_sq_mul_sobolevWeight ψₗ
  have hψ_comp : Integrable
      (fun ω : K ↦ ‖(ψₗ : K → ℂ) ((u_pos : K) * ω)‖ ^ 2 *
        sobolevWeight K s ((u_pos : K) * ω)) (localAddHaar K) := by
    change Integrable ((fun η : K ↦ ‖(ψₗ : K → ℂ) η‖ ^ 2 * sobolevWeight K s η) ∘
      fun ω : K ↦ (u_pos : K) * ω) (localAddHaar K)
    rw [← hemb.integrable_map_iff, map_mulLeft_units_zpow_pos_haar hζ hπ j]
    exact hψ_w.smul_measure ENNReal.coe_ne_top
  have hpi_j_mem : ((u_pos : Kˣ) : K) ∈ (𝒪[K] : Set K) := by
    change ((π ^ (j : ℤ) : Kˣ) : K) ∈ 𝒪[K]
    rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
    rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
    have hu_eq : ((π ^ (j : ℤ) : Kˣ) : K) = (ϖ : K) ^ j := by simp [zpow_natCast, hϖ_eq]
    rw [hu_eq, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
    have hq_ge1 : (1 : ℚ≥0) ≤ ((p ^ c : ℕ) : ℚ≥0) := by
      exact_mod_cast Nat.one_le_pow c p (Fact.out : p.Prime).pos
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq_ge1)
  have hball_meas : MeasurableSet (valuationBall K (-(R : ℤ))) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
    exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet
  let c_min : ℝ := min 1 ((1 + ((p ^ c : ℝ) ^ R) ^ 2) ^ s)
  have hc_pos : 0 < c_min := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) s)
  rw [← integrable_indicator_iff hball_meas]
  have hmeas : Measurable (fun ω : K ↦
      ‖(ψₗ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2) :=
    ((Lp.stronglyMeasurable ψₗ).measurable.comp (measurable_const_mul _)).norm.pow_const 2
  refine (hψ_comp.div_const c_min).mono'
    (hmeas.indicator hball_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ valuationBall K (-(R : ℤ))
  · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ hc_pos]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hu_ball : (u_pos : K) * ω ∈ valuationBall K (-(R : ℤ)) := by
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
        mem_smul_set] at hω ⊢
      rcases hω with ⟨z, hz, rfl⟩
      refine ⟨((u_pos : Kˣ) : K) * z, mul_mem hpi_j_mem hz, ?_⟩
      change ((π ^ (-(R : ℤ)) : Kˣ) : K) * ((u_pos : K) * z) =
        (u_pos : K) * (((π ^ (-(R : ℤ)) : Kˣ) : K) * z)
      ring
    rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
    have habs_le : (normalizedAbsoluteValue K ((u_pos : K) * ω) : ℝ) ≤ (p ^ c : ℝ) ^ R := by
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
        mem_smul_set] at hu_ball
      rcases hu_ball with ⟨z, hz, hzeq⟩
      have hpi_neg : ((π ^ (-(R : ℤ)) : Kˣ) : K) = ((ϖ : K) ^ R)⁻¹ := by
        rw [zpow_neg, Units.val_inv_eq_inv_val, zpow_natCast, Units.val_pow_eq_pow_val, hϖ_eq]
      rw [← hzeq]
      change (normalizedAbsoluteValue K (((π ^ (-(R : ℤ)) : Kˣ) : K) * z) : ℝ) ≤
        (p ^ c : ℝ) ^ R
      rw [hpi_neg, map_mul, map_inv₀, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
      have hz_le : (normalizedAbsoluteValue K z : ℝ) ≤ 1 := by
        exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one z).mp hz
      push_cast; rw [inv_pow, inv_inv]
      exact (mul_le_mul_of_nonneg_left hz_le (by positivity)).trans_eq (mul_one _)
    have h1 : 1 ≤ 1 + (normalizedAbsoluteValue K ((u_pos : K) * ω) : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (normalizedAbsoluteValue K ((u_pos : K) * ω) : ℝ)]
    have h2 : 1 + (normalizedAbsoluteValue K ((u_pos : K) * ω) : ℝ) ^ 2 ≤
        1 + ((p ^ c : ℝ) ^ R) ^ 2 := by
      have ha0 : 0 ≤ (normalizedAbsoluteValue K ((u_pos : K) * ω) : ℝ) :=
        Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)
      have hq0 : 0 ≤ (p ^ c : ℝ) ^ R := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr habs_le) (add_nonneg hq0 ha0)]
    by_cases hs : 0 ≤ s
    · rw [sobolevWeight_def]; exact (min_le_left 1 _).trans (Real.one_le_rpow h1 hs)
    · push Not at hs; rw [sobolevWeight_def]
      exact (min_le_right 1 _).trans (Real.rpow_le_rpow_of_nonpos (by positivity) h2 hs.le)
  · rw [Set.indicator_of_notMem hω, norm_zero]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sobolevWeight_pos s _).le) hc_pos.le

omit [CharP K p] in
lemma integrable_weighted_dilated_prod {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s₁ s₂ : ℝ} (ψ₁ : SobolevFreqSpace K s₁) (ψ₂ : SobolevFreqSpace K s₂)
    {R r : ℕ} (hr : r < (p ^ c) ^ R) (j : ℕ) {w : K → ℂ} (hw_meas : Measurable w)
    (hw_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → w ω = 0)
    {Cw : ℝ} (hw_bdd : ∀ ω : K, ‖w ω‖ ≤ Cw) :
    Integrable (fun ω : K ↦ w ω *
      ((ψ₁ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
        star ((ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
      (localAddHaar K) := by
  have hball_meas : MeasurableSet (valuationBall K (-(R : ℤ))) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
    exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet
  have h1 := integrableOn_sq_dilated_ball hζ hπ ψ₁ R j
  have h2 : IntegrableOn (fun ω : K ↦
      ‖(ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2)
      (valuationBall K (-(R : ℤ))) (localAddHaar K) := by
    have hbase := integrableOn_sq_dilated_ball hζ hπ ψ₂ R j
    rw [← integrable_indicator_iff hball_meas] at hbase ⊢
    have hemb : MeasurableEmbedding (fun ω : K ↦ ω + cosetRep p c ζ π r) :=
      (Homeomorph.addRight (cosetRep p c ζ π r)).measurableEmbedding
    have hshift : Integrable (fun ω : K ↦
        (valuationBall K (-(R : ℤ))).indicator
          (fun η : K ↦ ‖(ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * η)‖ ^ 2)
          (ω + cosetRep p c ζ π r)) (localAddHaar K) := by
      change Integrable (((valuationBall K (-(R : ℤ))).indicator
          (fun η : K ↦ ‖(ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * η)‖ ^ 2)) ∘
        fun ω : K ↦ ω + cosetRep p c ζ π r) (localAddHaar K)
      rw [← hemb.integrable_map_iff, map_add_right_eq_self]
      exact hbase
    refine hshift.mono'
      ((((((Lp.stronglyMeasurable ψ₂).measurable.comp
        ((measurable_const_mul _).comp (measurable_id.add measurable_const))).norm.pow_const
          2)).indicator hball_meas).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ valuationBall K (-(R : ℤ))
    · rw [Set.indicator_of_mem hω,
        Set.indicator_of_mem (add_cosetRep_mem_valuationBall hζ hπ hr hω)]
      simp [Real.norm_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem hω, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  let C₀ : ℝ := max 0 Cw
  have hdom : Integrable (fun ω : K ↦ C₀ *
      ((valuationBall K (-(R : ℤ))).indicator
        (fun ω : K ↦ ‖(ψ₁ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2) ω +
      (valuationBall K (-(R : ℤ))).indicator
        (fun ω : K ↦ ‖(ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) *
          (ω + cosetRep p c ζ π r))‖ ^ 2) ω) / 2) (localAddHaar K) := by
    rw [← integrable_indicator_iff hball_meas] at h1 h2
    refine (((h1.add h2).div_const 2).const_mul C₀).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  have hmeas_prod : Measurable (fun ω : K ↦ w ω *
      ((ψ₁ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
        star ((ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))) :=
    hw_meas.mul (((Lp.stronglyMeasurable ψ₁).measurable.comp (measurable_const_mul _)).mul
      (continuous_star.measurable.comp ((Lp.stronglyMeasurable ψ₂).measurable.comp
        ((measurable_const_mul _).comp (measurable_id.add measurable_const)))))
  refine hdom.mono' hmeas_prod.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ valuationBall K (-(R : ℤ))
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, norm_mul, norm_mul, norm_star]
    have hw_le : ‖w ω‖ ≤ C₀ := (hw_bdd ω).trans (le_max_right 0 Cw)
    have h2ab : ‖(ψ₁ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ *
          ‖(ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ≤
        (‖(ψ₁ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 +
          ‖(ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2) / 2 := by
      linarith [two_mul_le_add_sq ‖(ψ₁ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖
        ‖(ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖]
    calc ‖w ω‖ * (‖(ψ₁ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ *
          ‖(ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖)
      _ ≤ C₀ * ((‖(ψ₁ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 +
            ‖(ψ₂ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2) / 2) :=
          mul_le_mul hw_le h2ab (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_left 0 Cw)
      _ = _ := by ring
  · simp only [hw_supp ω hω, zero_mul, norm_zero, Set.indicator_of_notMem hω, add_zero, zero_div,
      mul_zero, le_refl]

/-- Bi-frame correlation identity (Lemma 3.2, `l 3.2`, eq. `3.5`) stated directly for
$f \in H^s(K)$ and $g \in H^{-s}(K)$ admitting bounded compactly supported a.e. representatives
$f_{\mathrm{fn}}, g_{\mathrm{fn}} : K \to \mathbb{C}$, before scale interchange on $r = 0$. -/
theorem nonhomogWavelet_biframe_pairing_identity_ae {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (ψtilde₀ : SobolevFreqSpace K (-s)) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (R : ℕ) {f : SobolevFreqSpace K s} {g : SobolevFreqSpace K (-s)}
    {f_fn g_fn : K → ℂ}
    (hf_ae : (f : K → ℂ) =ᵐ[localAddHaar K] f_fn)
    (hg_ae : (g : K → ℂ) =ᵐ[localAddHaar K] g_fn)
    (hf_meas : Measurable f_fn) (hg_meas : Measurable g_fn)
    (hf_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → f_fn ω = 0)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → g_fn ω = 0)
    {Cf Cg : ℝ} (hf_bdd : ∀ ω : K, ‖f_fn ω‖ ≤ Cf)
    (hg_bdd : ∀ ω : K, ‖g_fn ω‖ ≤ Cg) :
    (∑' k : ℕ,
        sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
        sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g) +
      (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
        sobolevDualityPairing f (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
        sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g) =
      (∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) +
      (∑ l : Fin L, ∑' j : ℕ,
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
            else 0)) := by
  have hcoarse := (coarseScale_pairing_hasSum_ae hζ hπ ψ₀ ψtilde₀ R hf_ae hg_ae hf_meas hg_meas
    hf_supp hg_supp hf_bdd hg_bdd).tsum_eq
  rw [hcoarse]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine tsum_congr fun j ↦ ?_
  exact (fineScale_pairing_hasSum_ae hζ hπ Ψ Ψtilde R hf_ae hg_ae hf_meas hg_meas
    hf_supp hg_supp hf_bdd hg_bdd l j).tsum_eq

/-- Interchanged bi-frame pairing identity on a reducing subspace $FH^s(\Omega)$ for bounded
compactly supported elements $f \in FH^s(\Omega)$, $g \in FH^{-s}(\Omega)$. -/
theorem nonhomogWavelet_biframe_pairing_identity_reducingSubspace {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (ψtilde₀ : SobolevFreqSpace K (-s)) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂)
    (R : ℕ) {f : SobolevFreqSpace K s} {g : SobolevFreqSpace K (-s)}
    {f_fn g_fn : K → ℂ}
    (hf_ae : (f : K → ℂ) =ᵐ[localAddHaar K] f_fn)
    (hg_ae : (g : K → ℂ) =ᵐ[localAddHaar K] g_fn)
    (hf_meas : Measurable f_fn) (hg_meas : Measurable g_fn)
    (_hf_omega : ∀ ω : K, ω ∉ Ω → f_fn ω = 0)
    (hg_omega : ∀ ω : K, ω ∉ Ω → g_fn ω = 0)
    (hf_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → f_fn ω = 0)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → g_fn ω = 0)
    {Cf Cg : ℝ} (hf_bdd : ∀ ω : K, ‖f_fn ω‖ ≤ Cf)
    (hg_bdd : ∀ ω : K, ‖g_fn ω‖ ≤ Cg) :
    (∑' k : ℕ,
        sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
        sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g) +
      (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
        sobolevDualityPairing f (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
        sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g) =
      (∫ ω, star (g_fn ω) * f_fn ω *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
            ∑ l : Fin L, ∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
          ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
              ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
                (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                  star ((Ψtilde l : K → ℂ)
                    (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
            ∂(localAddHaar K) := by
  have hraw := nonhomogWavelet_biframe_pairing_identity_ae hζ hπ ψ₀ Ψ ψtilde₀ Ψtilde R
    hf_ae hg_ae hf_meas hg_meas hf_supp hg_supp hf_bdd hg_bdd
  rw [hraw]
  have hball_meas : MeasurableSet (valuationBall K (-(R : ℤ))) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
    exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet
  have hpos_qR : 0 < (p ^ c) ^ R := pow_pos (pow_pos (Fact.out : p.Prime).pos c) R
  have hcoarse_split :
      (∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) =
      (∫ ω, star (g_fn ω) * f_fn ω *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω)) ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
            ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
            ∂(localAddHaar K) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hpos_qR]
    simp [cosetRep_zero]
  let w0 : K → ℂ := fun ω ↦ star (g_fn ω) * f_fn ω
  have hw0_meas : Measurable w0 := (continuous_star.measurable.comp hg_meas).mul hf_meas
  have hw0_supp_ball : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → w0 ω = 0 := fun ω hω ↦ by
    simp [w0, hg_supp ω hω]
  have hw0_supp_S0 : ∀ ω : K,
      ω ∉ Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π 0) ⁻¹' Ω) ∩ valuationBall K (-(R : ℤ)) →
      w0 ω = 0 := fun ω hω ↦ by
    by_cases hωΩ : ω ∈ Ω
    · have hnot : ω ∉ valuationBall K (-(R : ℤ)) := fun hb ↦
        hω ⟨⟨hωΩ, by simpa [cosetRep_zero] using hωΩ⟩, hb⟩
      exact hw0_supp_ball ω hnot
    · simp [w0, hg_omega ω hωΩ]
  have hw0_bdd : ∀ ω : K, ‖w0 ω‖ ≤ max 0 Cg * max 0 Cf := fun ω ↦ by
    rw [norm_mul, norm_star]
    exact mul_le_mul ((hg_bdd ω).trans (le_max_right 0 Cg))
      ((hf_bdd ω).trans (le_max_right 0 Cf)) (norm_nonneg _) (le_max_left 0 Cg)
  let S0 : Set K :=
    Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π 0) ⁻¹' Ω) ∩ valuationBall K (-(R : ℤ))
  have hS0_meas : MeasurableSet S0 :=
    (hΩ.inter ((measurable_id.add measurable_const) hΩ)).inter hball_meas
  have hfine_interchange (l : Fin L) :
      (∑' j : ℕ,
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
            else 0)) =
      (∫ ω in S0, w0 ω *
          (∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          ∑ j ∈ Finset.range (cosetOrder p c r + 1),
            ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
              ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ)
                  (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
              ∂(localAddHaar K) := by
    have h0_has : HasSum
        (fun j : ℕ ↦ ∫ ω, star (g_fn ω) * f_fn ω *
          ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) ∂(localAddHaar K))
        (∫ ω in S0, w0 ω *
          (∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) ∂(localAddHaar K)) := by
      have hhas := (fineKernel_hasSum_setIntegral hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
        hΩ hbess₁ hbess₂ hpos_qR l).2 hS0_meas Subset.rfl hw0_meas hw0_bdd
      have heq_lhs (j : ℕ) :
          (∫ ω in S0, w0 ω *
            ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π 0)))) ∂(localAddHaar K)) =
          ∫ ω, star (g_fn ω) * f_fn ω *
            ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) ∂(localAddHaar K) := by
        rw [← integral_indicator hS0_meas]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hmem : ω ∈ S0
        · simp [Set.indicator_of_mem hmem, cosetRep_zero, w0]
        · rw [Set.indicator_of_notMem hmem]
          change 0 = w0 ω * _
          rw [hw0_supp_S0 ω hmem, zero_mul]
      simp_rw [heq_lhs] at hhas
      simpa only [cosetRep_zero, add_zero] using hhas
    have hr_has (r : ℕ) : HasSum
        (fun j : ℕ ↦
          if j ≤ cosetOrder p c r then
            ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
              ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ)
                  (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
              ∂(localAddHaar K)
          else 0)
        (∑ j ∈ Finset.range (cosetOrder p c r + 1),
          ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
            ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
            ∂(localAddHaar K)) := by
      let T : ℕ → ℂ := fun j ↦
        ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
          ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) ∂(localAddHaar K)
      change HasSum (fun j : ℕ ↦ if j ≤ cosetOrder p c r then T j else 0)
        (∑ j ∈ Finset.range (cosetOrder p c r + 1), T j)
      have hfin : (∑ j ∈ Finset.range (cosetOrder p c r + 1),
          if j ≤ cosetOrder p c r then T j else 0) =
          ∑ j ∈ Finset.range (cosetOrder p c r + 1), T j :=
        Finset.sum_congr rfl fun j hj ↦ by
          split_ifs with h
          · rfl
          · exact absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hj
      split_ifs with h
      · exact absurd h (not_le.mpr hj)
      · rfl
    exact (h0_has.add (hasSum_sum fun r _ ↦ hr_has r)).tsum_eq
  rw [hcoarse_split, Finset.sum_congr rfl fun l _ ↦ hfine_interchange l, Finset.sum_add_distrib]
  have hr0_comb :
      (∫ ω, star (g_fn ω) * f_fn ω *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω)) ∂(localAddHaar K)) +
        ∑ l : Fin L, ∫ ω in S0, w0 ω *
          (∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) ∂(localAddHaar K) =
      ∫ ω, star (g_fn ω) * f_fn ω *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
            ∑ l : Fin L, ∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
          ∂(localAddHaar K) := by
    have hcoarse0_int : Integrable (fun ω : K ↦ w0 ω *
        ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω))) (localAddHaar K) := by
      have h := integrable_weighted_dilated_prod hζ hπ ψ₀ ψtilde₀ hpos_qR 0 hw0_meas
        hw0_supp_ball hw0_bdd
      simpa [cosetRep_zero, add_zero] using h
    have hfine0_int (l : Fin L) : Integrable (fun ω : K ↦ w0 ω *
        (∑' j : ℕ,
          (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))) (localAddHaar K) := by
      have hbase := (fineKernel_hasSum_setIntegral hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
        hΩ hbess₁ hbess₂ hpos_qR l).1
      have hind_int : IntegrableOn (fun ω : K ↦ w0 ω *
          (∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))))
          S0 (localAddHaar K) := by
        refine (hbase.norm.mul_const (max 0 Cg * max 0 Cf)).mono'
          ((hw0_meas.aestronglyMeasurable.restrict).mul
            (by simpa [cosetRep_zero, add_zero] using hbase.1))
          ((ae_restrict_mem hS0_meas).mono fun ω _ ↦ ?_)
        rw [norm_mul, mul_comm]
        simpa [cosetRep_zero, add_zero] using
          mul_le_mul_of_nonneg_left (hw0_bdd ω) (norm_nonneg _)
      rw [← integrable_indicator_iff hS0_meas] at hind_int
      refine hind_int.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hmem : ω ∈ S0
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem, hw0_supp_S0 ω hmem]
    have hfine0_eq (l : Fin L) :
        (∫ ω in S0, w0 ω *
          (∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) ∂(localAddHaar K)) =
        ∫ ω, w0 ω *
          (∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω))) ∂(localAddHaar K) := by
      rw [← integral_indicator hS0_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hmem : ω ∈ S0
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem, hw0_supp_S0 ω hmem]
    simp_rw [hfine0_eq]
    rw [← integral_finsetSum _ fun l _ ↦ hfine0_int l,
      ← integral_add hcoarse0_int (integrable_finsetSum _ fun l _ ↦ hfine0_int l)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [w0]; rw [mul_add, Finset.mul_sum]
  have hr_ge1_comb :
      (∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) +
      (∑ l : Fin L, ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
        ∑ j ∈ Finset.range (cosetOrder p c r + 1),
          ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
            ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
            ∂(localAddHaar K)) =
      ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
            ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
              (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ)
                  (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
          ∂(localAddHaar K) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < (p ^ c) ^ R := (Finset.mem_Ico.mp hr).2
    let wr : K → ℂ := fun ω ↦ star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r)
    have hwr_meas : Measurable wr :=
      (continuous_star.measurable.comp hg_meas).mul
        (hf_meas.comp (measurable_id.add measurable_const))
    have hwr_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → wr ω = 0 := fun ω hω ↦ by
      simp [wr, hg_supp ω hω]
    have hwr_bdd : ∀ ω : K, ‖wr ω‖ ≤ max 0 Cg * max 0 Cf := fun ω ↦ by
      rw [norm_mul, norm_star]
      exact mul_le_mul ((hg_bdd ω).trans (le_max_right 0 Cg))
        ((hf_bdd _).trans (le_max_right 0 Cf)) (norm_nonneg _) (le_max_left 0 Cg)
    have hcoarse_int : Integrable (fun ω : K ↦ wr ω *
        ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r))))
        (localAddHaar K) := by
      have h := integrable_weighted_dilated_prod hζ hπ ψ₀ ψtilde₀ hr_lt 0 hwr_meas
        hwr_supp hwr_bdd
      simpa using h
    have hfine_int (l : Fin L) (j : ℕ) : Integrable (fun ω : K ↦ wr ω *
        ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
        (localAddHaar K) :=
      integrable_weighted_dilated_prod hζ hπ (Ψ l) (Ψtilde l) hr_lt j hwr_meas hwr_supp hwr_bdd
    have hsum_j (l : Fin L) :
        (∑ j ∈ Finset.range (cosetOrder p c r + 1),
          ∫ ω, wr ω *
            ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
            ∂(localAddHaar K)) =
        ∫ ω, ∑ j ∈ Finset.range (cosetOrder p c r + 1), wr ω *
          ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
          ∂(localAddHaar K) :=
      (integral_finsetSum _ fun j _ ↦ hfine_int l j).symm
    have hsum_l :
        (∑ l : Fin L, ∫ ω, ∑ j ∈ Finset.range (cosetOrder p c r + 1), wr ω *
          ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
          ∂(localAddHaar K)) =
        ∫ ω, ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1), wr ω *
          ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
          ∂(localAddHaar K) :=
      (integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦ hfine_int l j).symm
    have hfine_tot_int := integrable_finsetSum (Finset.univ : Finset (Fin L)) fun l _ ↦
      integrable_finsetSum (Finset.range (cosetOrder p c r + 1)) fun j _ ↦ hfine_int l j
    change (∫ ω, wr ω * ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
        ∂(localAddHaar K)) +
      (∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
        ∫ ω, wr ω *
          ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
          ∂(localAddHaar K)) = _
    simp_rw [hsum_j]
    rw [hsum_l, ← integral_add hcoarse_int hfine_tot_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [wr]
    simp only [mul_add, Finset.mul_sum]
  rw [add_add_add_comm, hr0_comb, hr_ge1_comb]

/-- **Lemma 3.2** (`l 3.2`, eq. `3.5`, `main.tex` lines 292–298): bi-frame duality pairing
identity for Bessel sequences $X^s(\psi_0; \Psi)$ in $H^s(K)$ and
$X^{-s}(\tilde{\psi}_0; \tilde{\Psi})$ in $H^{-s}(K)$, applied to bounded compactly supported
elements $f \in H^s(K)$ and $g \in H^{-s}(K)$ supported in $B_K(-R)$. -/
theorem nonhomogWavelet_biframe_pairing_identity {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (ψtilde₀ : SobolevFreqSpace K (-s)) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ ⊤ B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde ⊤ B₂)
    (R : ℕ) {f : SobolevFreqSpace K s} {g : SobolevFreqSpace K (-s)}
    {f_fn g_fn : K → ℂ}
    (hf_ae : (f : K → ℂ) =ᵐ[localAddHaar K] f_fn)
    (hg_ae : (g : K → ℂ) =ᵐ[localAddHaar K] g_fn)
    (hf_meas : Measurable f_fn) (hg_meas : Measurable g_fn)
    (hf_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → f_fn ω = 0)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → g_fn ω = 0)
    {Cf Cg : ℝ} (hf_bdd : ∀ ω : K, ‖f_fn ω‖ ≤ Cf)
    (hg_bdd : ∀ ω : K, ‖g_fn ω‖ ≤ Cg) :
    (∑' k : ℕ,
        sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
        sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g) +
      (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
        sobolevDualityPairing f (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
        sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g) =
      (∫ ω, star (g_fn ω) * f_fn ω *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
            ∑ l : Fin L, ∑' j : ℕ,
              (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
          ∂(localAddHaar K)) +
        ∫ ω, star (g_fn ω) *
          ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
            f_fn (ω + cosetRep p c ζ π r) *
              ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
                ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
                  (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                    star ((Ψtilde l : K → ℂ)
                      (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
          ∂(localAddHaar K) := by
  have hbess₁' : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Set.univ) B₁ := by
    simpa [reducingSubspace_univ] using hbess₁
  have hbess₂' :
      IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Set.univ) B₂ := by
    simpa [reducingSubspace_univ] using hbess₂
  have hid := nonhomogWavelet_biframe_pairing_identity_reducingSubspace hζ hπ ψ₀ Ψ ψtilde₀ Ψtilde
    MeasurableSet.univ hbess₁' hbess₂' R hf_ae hg_ae hf_meas hg_meas
    (fun _ hnot ↦ absurd (Set.mem_univ _) hnot) (fun _ hnot ↦ absurd (Set.mem_univ _) hnot)
    hf_supp hg_supp hf_bdd hg_bdd
  rw [hid]
  congr 1
  have hr_int (r : ℕ) (hr : r ∈ Finset.Ico 1 ((p ^ c) ^ R)) :
      Integrable (fun ω : K ↦ star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
        ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
          ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
            (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
        (localAddHaar K) := by
    have hr_lt : r < (p ^ c) ^ R := (Finset.mem_Ico.mp hr).2
    let wr : K → ℂ := fun ω ↦ star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r)
    have hwr_meas : Measurable wr :=
      (continuous_star.measurable.comp hg_meas).mul
        (hf_meas.comp (measurable_id.add measurable_const))
    have hwr_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → wr ω = 0 := fun ω hω ↦ by
      simp [wr, hg_supp ω hω]
    have hwr_bdd : ∀ ω : K, ‖wr ω‖ ≤ max 0 Cg * max 0 Cf := fun ω ↦ by
      rw [norm_mul, norm_star]
      exact mul_le_mul ((hg_bdd ω).trans (le_max_right 0 Cg))
        ((hf_bdd _).trans (le_max_right 0 Cf)) (norm_nonneg _) (le_max_left 0 Cg)
    have h0 := integrable_weighted_dilated_prod hζ hπ ψ₀ ψtilde₀ hr_lt 0 hwr_meas hwr_supp hwr_bdd
    have hf_int := integrable_finsetSum (Finset.univ : Finset (Fin L)) fun l _ ↦
      integrable_finsetSum (Finset.range (cosetOrder p c r + 1)) fun j _ ↦
        integrable_weighted_dilated_prod hζ hπ (Ψ l) (Ψtilde l) hr_lt j hwr_meas hwr_supp hwr_bdd
    have h0' : Integrable (fun ω : K ↦ wr ω *
        ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r))))
        (localAddHaar K) := by simpa using h0
    refine (h0'.add hf_int).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply, wr]; simp only [mul_add, Finset.mul_sum]
  rw [← integral_finsetSum _ hr_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Lemma 3.1** (`l 3.1`, eq. `3.1`, `main.tex` lines 215–222): wavelet frame energy identity
in the $(H^{-s}(K), H^s(K))$ duality pairing for a Bessel sequence $X^s(\psi_0; \Psi)$ in $H^s(K)$
applied to a bounded compactly supported element $g \in H^{-s}(K)$ supported in $B_K(-R)$. -/
theorem nonhomogWavelet_frame_energy_identity {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    {B : ℝ} (hbess : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ ⊤ B)
    (R : ℕ) {g : SobolevFreqSpace K (-s)} {g_fn : K → ℂ}
    (hg_ae : (g : K → ℂ) =ᵐ[localAddHaar K] g_fn)
    (hg_meas : Measurable g_fn)
    (hg_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → g_fn ω = 0)
    {Cg : ℝ} (hg_bdd : ∀ ω : K, ‖g_fn ω‖ ≤ Cg) :
    (∑' k : ℕ, ((‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g‖ ^ 2 : ℝ) : ℂ)) +
      (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
        ((‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k) g‖ ^ 2 : ℝ) : ℂ)) =
      (∫ ω, ((‖g_fn ω‖ ^ 2 : ℝ) : ℂ) *
          (((‖(ψ₀ : K → ℂ) ω‖ ^ 2 : ℝ) : ℂ) +
            ∑ l : Fin L, ∑' j : ℕ,
              ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
                ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 : ℝ) : ℂ))
          ∂(localAddHaar K)) +
        ∫ ω, star (g_fn ω) *
          ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
            g_fn (ω + cosetRep p c ζ π r) *
              ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
                ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
                  ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
                    ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                      star ((Ψ l : K → ℂ)
                        (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
          ∂(localAddHaar K) := by
  have hbess' : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Set.univ) B := by
    simpa [reducingSubspace_univ] using hbess
  have hcoarse := (coarseScale_energy_hasSum hζ hπ ψ₀ R hg_ae hg_meas hg_supp hg_bdd).tsum_eq
  have hfine (l : Fin L) (j : ℕ) :=
    (fineScale_energy_hasSum hζ hπ Ψ R hg_ae hg_meas hg_supp hg_bdd l j).tsum_eq
  rw [hcoarse]
  simp_rw [hfine]
  have hball_meas : MeasurableSet (valuationBall K (-(R : ℤ))) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
    exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet
  have hpos_qR : 0 < (p ^ c) ^ R := pow_pos (pow_pos (Fact.out : p.Prime).pos c) R
  let μR : Measure K := (localAddHaar K).restrict (valuationBall K (-(R : ℤ)))
  let w0 : K → ℂ := fun ω ↦ ((‖g_fn ω‖ ^ 2 : ℝ) : ℂ)
  let C₀ : ℝ := (max 0 Cg) ^ 2
  have hw0_meas : Measurable w0 :=
    Complex.continuous_ofReal.measurable.comp (hg_meas.norm.pow_const 2)
  have hw0_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → w0 ω = 0 := fun ω hω ↦ by
    simp [w0, hg_supp ω hω]
  have hw0_bdd : ∀ ω : K, ‖w0 ω‖ ≤ C₀ := fun ω ↦ by
    dsimp only [w0, C₀]
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hg_bdd ω).trans (le_max_right 0 Cg)) 2
  have hfine_diag (l : Fin L) :
      IntegrableOn (fun ω : K ↦ ∑' j : ℕ,
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 : ℝ) : ℂ))
        (valuationBall K (-(R : ℤ))) (localAddHaar K) ∧
      HasSum
        (fun j : ℕ ↦ ∫ ω, w0 ω *
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 : ℝ) : ℂ) ∂(localAddHaar K))
        (∫ ω, w0 ω *
          (∑' j : ℕ, ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 : ℝ) : ℂ)) ∂(localAddHaar K)) := by
    let b (j : ℕ) (ω : K) : ℝ :=
      ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) * ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2
    have hb_nn (j : ℕ) (ω : K) : 0 ≤ b j ω := by dsimp [b]; positivity
    have hb_meas (j : ℕ) : Measurable (b j) :=
      measurable_const.mul
        (((Lp.stronglyMeasurable (Ψ l)).measurable.comp (measurable_const_mul _)).norm.pow_const 2)
    have hb_enn_meas (j : ℕ) : Measurable (fun ω : K ↦ ENNReal.ofReal (b j ω)) :=
      ENNReal.measurable_ofReal.comp (hb_meas j)
    have htsum_lt : (∫⁻ ω, ∑' j : ℕ, ENNReal.ofReal (b j ω) ∂μR) < ∞ := by
      rw [lintegral_tsum fun j ↦ (hb_enn_meas j).aemeasurable]
      have hbound := bessel_fine_energy_lintegral_bound hζ hπ ψ₀ Ψ MeasurableSet.univ hbess' R l
      rw [Set.univ_inter] at hbound
      exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by simpa [Set.univ_inter] using
          sobolevFreqMeasure_inter_valuationBall_lt_top hζ hπ (-s) MeasurableSet.univ R))
    have hae_lt : ∀ᵐ ω ∂μR, (∑' j : ℕ, ENNReal.ofReal (b j ω)) < ∞ :=
      ae_lt_top (Measurable.tsum hb_enn_meas) htsum_lt.ne
    have hae_sum : ∀ᵐ ω ∂μR, Summable (fun j : ℕ ↦ b j ω) := by
      filter_upwards [hae_lt] with ω hω
      refine (ENNReal.summable_toReal hω.ne).congr fun j ↦ ?_
      exact ENNReal.toReal_ofReal (hb_nn j ω)
    have hb_int : Integrable (fun ω : K ↦ ∑' j : ℕ, b j ω) μR := by
      refine ⟨(Measurable.tsum hb_meas).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : (fun ω : K ↦ ‖∑' j : ℕ, b j ω‖ₑ) =ᵐ[μR]
          fun ω : K ↦ ∑' j : ℕ, ENNReal.ofReal (b j ω) := by
        filter_upwards [hae_sum] with ω hω
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun j ↦ hb_nn j ω),
          ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hb_nn j ω) hω]
      rw [lintegral_congr_ae hcongr]
      exact htsum_lt
    refine ⟨?_, ?_⟩
    · refine hb_int.mono' (Measurable.tsum (fun j ↦
          Complex.continuous_ofReal.measurable.comp (hb_meas j))).aestronglyMeasurable ?_
      filter_upwards [hae_sum] with ω hω
      have hsum_c : Summable (fun j : ℕ ↦ ((b j ω : ℝ) : ℂ)) := Complex.summable_ofReal.mpr hω
      rw [← Complex.ofReal_tsum, Complex.norm_real,
        Real.norm_of_nonneg (tsum_nonneg fun j ↦ hb_nn j ω)]
    · have hind_int (j : ℕ) :
          (∫ ω, w0 ω * ((b j ω : ℝ) : ℂ) ∂(localAddHaar K)) =
            ∫ ω in valuationBall K (-(R : ℤ)), w0 ω * ((b j ω : ℝ) : ℂ) ∂(localAddHaar K) := by
        rw [← integral_indicator hball_meas]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ valuationBall K (-(R : ℤ))
        · simp [Set.indicator_of_mem hω]
        · simp [Set.indicator_of_notMem hω, hw0_supp ω hω]
      have hind_tsum :
          (∫ ω, w0 ω * (∑' j : ℕ, ((b j ω : ℝ) : ℂ)) ∂(localAddHaar K)) =
            ∫ ω in valuationBall K (-(R : ℤ)), w0 ω * (∑' j : ℕ, ((b j ω : ℝ) : ℂ))
              ∂(localAddHaar K) := by
        rw [← integral_indicator hball_meas]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ valuationBall K (-(R : ℤ))
        · simp [Set.indicator_of_mem hω]
        · simp [Set.indicator_of_notMem hω, hw0_supp ω hω]
      change HasSum (fun j : ℕ ↦ ∫ ω, w0 ω * ((b j ω : ℝ) : ℂ) ∂(localAddHaar K))
        (∫ ω, w0 ω * (∑' j : ℕ, ((b j ω : ℝ) : ℂ)) ∂(localAddHaar K))
      simp_rw [hind_int]
      rw [hind_tsum]
      refine hasSum_integral_of_dominated_convergence (fun j ω ↦ C₀ * b j ω)
        (fun j ↦ (hw0_meas.mul (Complex.continuous_ofReal.measurable.comp
          (hb_meas j))).aestronglyMeasurable)
        (fun j ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
        ?_
        ((hb_int.const_mul C₀).congr (Filter.Eventually.of_forall fun ω ↦ tsum_mul_left.symm))
        ?_
      · rw [norm_mul]
        have h2 : ‖((b j ω : ℝ) : ℂ)‖ = b j ω := by
          rw [Complex.norm_real, Real.norm_of_nonneg (hb_nn j ω)]
        change ‖w0 ω‖ * ‖((b j ω : ℝ) : ℂ)‖ ≤ C₀ * b j ω
        rw [h2]
        exact mul_le_mul_of_nonneg_right (hw0_bdd ω) (hb_nn j ω)
      · filter_upwards [hae_sum] with ω hω
        exact hω.mul_left C₀
      · filter_upwards [hae_sum] with ω hω
        exact (Complex.summable_ofReal.mpr hω).hasSum.mul_left (w0 ω)
  have hfine_sum (l : Fin L) :
      (∑' j : ℕ,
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
            else 0)) =
      (∫ ω, w0 ω *
          (∑' j : ℕ, ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 : ℝ) : ℂ))
          ∂(localAddHaar K)) +
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          ∑ j ∈ Finset.range (cosetOrder p c r + 1),
            ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
              ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
                ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                  star ((Ψ l : K → ℂ)
                    (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
                ∂(localAddHaar K) := by
    have hr_has (r : ℕ) : HasSum
        (fun j : ℕ ↦
          if j ≤ cosetOrder p c r then
            ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
              ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
                ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                  star ((Ψ l : K → ℂ)
                    (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
                ∂(localAddHaar K)
          else 0)
        (∑ j ∈ Finset.range (cosetOrder p c r + 1),
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
            ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
              ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψ l : K → ℂ)
                  (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
              ∂(localAddHaar K)) := by
      let T : ℕ → ℂ := fun j ↦
        ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
          ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
            ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψ l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) ∂(localAddHaar K)
      change HasSum (fun j : ℕ ↦ if j ≤ cosetOrder p c r then T j else 0)
        (∑ j ∈ Finset.range (cosetOrder p c r + 1), T j)
      have hfin : (∑ j ∈ Finset.range (cosetOrder p c r + 1),
          if j ≤ cosetOrder p c r then T j else 0) =
          ∑ j ∈ Finset.range (cosetOrder p c r + 1), T j :=
        Finset.sum_congr rfl fun j hj ↦ by
          split_ifs with h
          · rfl
          · exact absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hj
      split_ifs with h
      · exact absurd h (not_le.mpr hj)
      · rfl
    exact ((hfine_diag l).2.add (hasSum_sum fun r _ ↦ hr_has r)).tsum_eq
  rw [Finset.sum_congr rfl fun l _ ↦ hfine_sum l, Finset.sum_add_distrib]
  have hr0_comb :
      (∫ ω, ((‖g_fn ω‖ ^ 2 : ℝ) : ℂ) * ((‖(ψ₀ : K → ℂ) ω‖ ^ 2 : ℝ) : ℂ) ∂(localAddHaar K)) +
        ∑ l : Fin L, ∫ ω, w0 ω *
          (∑' j : ℕ, ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 : ℝ) : ℂ))
          ∂(localAddHaar K) =
      ∫ ω, ((‖g_fn ω‖ ^ 2 : ℝ) : ℂ) *
          (((‖(ψ₀ : K → ℂ) ω‖ ^ 2 : ℝ) : ℂ) +
            ∑ l : Fin L, ∑' j : ℕ,
              ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
                ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 : ℝ) : ℂ))
          ∂(localAddHaar K) := by
    have hcoarse0_int : Integrable (fun ω : K ↦ w0 ω * ((‖(ψ₀ : K → ℂ) ω‖ ^ 2 : ℝ) : ℂ))
        (localAddHaar K) := by
      have h := integrable_weighted_dilated_prod hζ hπ ψ₀ ψ₀ hpos_qR 0 hw0_meas hw0_supp hw0_bdd
      refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [cosetRep_zero, Complex.mul_conj']
    have hfine0_int (l : Fin L) : Integrable (fun ω : K ↦ w0 ω *
        (∑' j : ℕ, ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
          ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 : ℝ) : ℂ)))
        (localAddHaar K) := by
      have hind_int : IntegrableOn (fun ω : K ↦ w0 ω *
          (∑' j : ℕ, ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)‖ ^ 2 : ℝ) : ℂ)))
          (valuationBall K (-(R : ℤ))) (localAddHaar K) := by
        have hbase := (hfine_diag l).1
        refine (hbase.norm.mul_const C₀).mono'
          ((hw0_meas.aestronglyMeasurable.restrict).mul hbase.1)
          ((ae_restrict_mem hball_meas).mono fun ω _ ↦ ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hw0_bdd ω) (norm_nonneg _)
      rw [← integrable_indicator_iff hball_meas] at hind_int
      refine hind_int.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hmem : ω ∈ valuationBall K (-(R : ℤ))
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem, hw0_supp ω hmem]
    rw [← integral_finsetSum _ fun l _ ↦ hfine0_int l,
      ← integral_add hcoarse0_int (integrable_finsetSum _ fun l _ ↦ hfine0_int l)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [w0]; rw [mul_add, Finset.mul_sum]
  have hr_ge1_comb :
      (∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K)) +
      (∑ l : Fin L, ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
        ∑ j ∈ Finset.range (cosetOrder p c r + 1),
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
            ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
              ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                star ((Ψ l : K → ℂ)
                  (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
              ∂(localAddHaar K)) =
      ∫ ω, star (g_fn ω) *
        ∑ r ∈ Finset.Ico 1 ((p ^ c) ^ R),
          g_fn (ω + cosetRep p c ζ π r) *
            ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
              ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
                ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
                  ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                    star ((Ψ l : K → ℂ)
                      (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))
        ∂(localAddHaar K) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    let wr (r : ℕ) : K → ℂ := fun ω ↦ star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r)
    have hwr_meas (r : ℕ) : Measurable (wr r) :=
      (continuous_star.measurable.comp hg_meas).mul
        (hg_meas.comp (measurable_id.add measurable_const))
    have hwr_supp (r : ℕ) : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → wr r ω = 0 :=
      fun ω hω ↦ by simp [wr, hg_supp ω hω]
    have hwr_bdd (r : ℕ) : ∀ ω : K, ‖wr r ω‖ ≤ C₀ := fun ω ↦ by
      dsimp only [C₀]
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul ((hg_bdd ω).trans (le_max_right 0 Cg))
        ((hg_bdd _).trans (le_max_right 0 Cg)) (norm_nonneg _) (le_max_left 0 Cg)
    have hcoarse_int {r : ℕ} (hr_lt : r < (p ^ c) ^ R) :
        Integrable (fun ω : K ↦ wr r ω *
          ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r))))
          (localAddHaar K) := by
      simpa using integrable_weighted_dilated_prod hζ hπ ψ₀ ψ₀ hr_lt 0
        (hwr_meas r) (hwr_supp r) (hwr_bdd r)
    have hfine_int {r : ℕ} (hr_lt : r < (p ^ c) ^ R) (l : Fin L) (j : ℕ) :
        Integrable (fun ω : K ↦
          ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) * (wr r ω *
            ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((Ψ l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))))
          (localAddHaar K) :=
      (integrable_weighted_dilated_prod hζ hπ (Ψ l) (Ψ l) hr_lt j
        (hwr_meas r) (hwr_supp r) (hwr_bdd r)).const_mul _
    have hr_each (r : ℕ) (hr : r ∈ Finset.Ico 1 ((p ^ c) ^ R)) :
        (∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
            ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
            ∂(localAddHaar K)) +
          (∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
            ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
              ∫ ω, star (g_fn ω) * g_fn (ω + cosetRep p c ζ π r) *
                ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                  star ((Ψ l : K → ℂ)
                    (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
                ∂(localAddHaar K)) =
        ∫ ω, star (g_fn ω) * (g_fn (ω + cosetRep p c ζ π r) *
            ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
              ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
                ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
                  ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                    star ((Ψ l : K → ℂ)
                      (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))))
          ∂(localAddHaar K) := by
      have hr_lt : r < (p ^ c) ^ R := (Finset.mem_Ico.mp hr).2
      simp_rw [← integral_const_mul]
      let Jr := Finset.range (cosetOrder p c r + 1)
      have hsum_j (l : Fin L) := (integral_finsetSum Jr fun j _ ↦ hfine_int hr_lt l j).symm
      have hsum_l := (integral_finsetSum (Finset.univ : Finset (Fin L)) fun l _ ↦
        integrable_finsetSum Jr fun j _ ↦ hfine_int hr_lt l j).symm
      have hft := integrable_finsetSum Finset.univ fun l _ ↦
        integrable_finsetSum Jr fun j _ ↦ hfine_int hr_lt l j
      have hct := hcoarse_int hr_lt
      dsimp only [wr, Jr] at hsum_j hsum_l hft hct
      simp_rw [hsum_j]
      rw [hsum_l, ← integral_add hct hft]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hr_int (r : ℕ) (hr : r ∈ Finset.Ico 1 ((p ^ c) ^ R)) :
        Integrable (fun ω : K ↦ star (g_fn ω) * (g_fn (ω + cosetRep p c ζ π r) *
            ((ψ₀ : K → ℂ) ω * star ((ψ₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
              ∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
                ((((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) : ℝ) : ℂ) *
                  ((Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
                    star ((Ψ l : K → ℂ)
                      (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))))))
          (localAddHaar K) := by
      have hr_lt : r < (p ^ c) ^ R := (Finset.mem_Ico.mp hr).2
      have hf_int := integrable_finsetSum (Finset.univ : Finset (Fin L)) fun l _ ↦
        integrable_finsetSum (Finset.range (cosetOrder p c r + 1)) fun j _ ↦
          hfine_int hr_lt l j
      refine ((hcoarse_int hr_lt).add hf_int).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply, wr]; simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl fun r hr ↦ hr_each r hr, ← integral_finsetSum _ hr_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Finset.mul_sum]
  rw [add_add_add_comm, hr0_comb, hr_ge1_comb]

end BiframeKernel

end Papers.arxiv_2110_11243
