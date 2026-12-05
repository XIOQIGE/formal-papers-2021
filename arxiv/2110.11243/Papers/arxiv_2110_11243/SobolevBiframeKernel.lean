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
# Frequency-Domain Bi-Frame Kernel and Pairing Identity

This module defines the frequency-domain bi-frame kernel condition `(3.12)` from Section 3 of
M. Y. Bhat, *Characterization of Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of
Sobolev Spaces over Local Fields of Prime Characteristics* (`arXiv:2110.11243`), and proves the
dominated convergence estimates and Lemma 3.2 (`l 3.2`, eq. `3.5`) pairing identity:

* `Papers.«arxiv-2110.11243».IsNonhomogWaveletBiframeKernel`,
  `Papers.«arxiv-2110.11243».isNonhomogWaveletBiframeKernel_iff`: the frequency-domain bi-frame
  kernel characterization `(3.12)` on a reducing-subspace support $\Omega \subseteq K$.
* `Papers.«arxiv-2110.11243».fineKernel_hasSum_setIntegral`: dominated convergence for the
  scale-summed fine-scale kernel series on $\Omega \cap (\Omega - u(r)) \cap B_K(-R)$.
* `Papers.«arxiv-2110.11243».nonhomogWavelet_biframe_pairing_identity_ae`: Lemma 3.2 (`l 3.2`,
  eq. `3.5`) stated directly for $f \in H^s(K)$ and $g \in H^{-s}(K)$ admitting bounded
  compactly supported a.e. representatives.

## Source correspondence

* `main.tex` (Section 3, lines 292–401):
  - Lemma 3.2 (`l 3.2`, eq. `3.5`, lines 292–349): `nonhomogWavelet_biframe_pairing_identity_ae`.
  - Theorem 3.3 (`t 3.1`, eq. `3.12`, lines 352–401): `IsNonhomogWaveletBiframeKernel` and
    supporting kernel convergence estimates.
-/

@[expose] public section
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
- for $r = 0$: $\widehat{\psi_0}(\omega)\overline{\widehat{\tilde{\psi}_0}(\omega)} +
  \sum_{\ell=1}^L \sum_{j=0}^\infty
  \widehat{\psi_\ell}(\mathfrak{p}^{-j}\omega)
  \overline{\widehat{\tilde{\psi}_\ell}(\mathfrak{p}^{-j}\omega)} = 1$ a.e. on $\Omega$;
- for $r \ge 1$: $\widehat{\psi_0}(\omega)\overline{\widehat{\tilde{\psi}_0}(\omega + u(r))} +
  \sum_{\ell=1}^L \sum_{j=0}^\infty
  \widehat{\psi_\ell}(\mathfrak{p}^{-j}\omega)
  \overline{\widehat{\tilde{\psi}_\ell}(\mathfrak{p}^{-j}(\omega + u(r)))} = 0$
  a.e. on $\Omega \cap (\Omega - u(r))$. -/
def IsNonhomogWaveletBiframeKernel {hc : 0 < c} {ζ : Fin c → K}
    (_hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (Ω : Set K) : Prop :=
  (∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω →
    (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
      (∑ l : Fin L, ∑' j : ℕ,
        (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω))) = 1) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ᵐ ω ∂(localAddHaar K),
    ω ∈ Ω ∧ ω + cosetRep p c ζ π r ∈ Ω →
    (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
      (∑ l : Fin L, ∑' j : ℕ,
        (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) = 0)

omit [CharP K p] in
theorem isNonhomogWaveletBiframeKernel_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (Ω : Set K) :
    IsNonhomogWaveletBiframeKernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde Ω ↔
      (∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω →
        (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
          (∑ l : Fin L, ∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω))) = 1) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ᵐ ω ∂(localAddHaar K),
        ω ∈ Ω ∧ ω + cosetRep p c ζ π r ∈ Ω →
        (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
          (∑ l : Fin L, ∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) = 0) :=
  Iff.rfl


/-- Pointwise AM–GM upper bound for the $j$-th fine-scale kernel term at coset shift $u(r)$ and
frequency $\omega \in K$. -/
def fineKernelBound {hc : 0 < c} {ζ : Fin c → K}
    (_hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (ψtildeₗ : SobolevFreqSpace K (-s))
    (r j : ℕ) (ω : K) : ℝ :=
  (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
      ‖(ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2 +
    ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
      ‖(ψtildeₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2) / 2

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
    ‖(ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        star ((ψtildeₗ : K → ℂ)
          (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))‖ ≤
      fineKernelBound hζ hπ s ψₗ ψtildeₗ r j ω := by
  have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
  rw [norm_mul, norm_star]
  let a : ℝ := ((p ^ c : ℝ) ^ (-(j : ℝ) * s)) *
    ‖(ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖
  let b : ℝ := ((p ^ c : ℝ) ^ (-(j : ℝ) * (-s))) *
    ‖(ψtildeₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖
  have hab_cancel : ((p ^ c : ℝ) ^ (-(j : ℝ) * s)) * ((p ^ c : ℝ) ^ (-(j : ℝ) * (-s))) = 1 := by
    rw [← Real.rpow_add hq_pos]
    have hexp : -(j : ℝ) * s + -(j : ℝ) * -s = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hab_eq :
      ‖(ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ *
        ‖(ψtildeₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ =
      a * b := by
    dsimp [a, b]
    calc ‖(ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ *
          ‖(ψtildeₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖
      _ = 1 * (‖(ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ *
            ‖(ψtildeₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖) :=
            (one_mul _).symm
      _ = _ := by rw [← hab_cancel]; ring
  have ha_sq : a ^ 2 = ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
      ‖(ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2 := by
    dsimp [a]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    congr 2; push_cast; ring
  have hb_sq : b ^ 2 = ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
      ‖(ψtildeₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2 := by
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
    (hoff_self₁ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψ l : K → ℂ)))
    (hoff_self₂ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψtilde l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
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
          ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) +
      (∫⁻ η in Ω ∩ valuationBall K (-(R : ℤ)),
        ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
          ‖(Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * η)‖ ^ 2) ∂(localAddHaar K)) := by
    have hpt :
        (∫⁻ ω in S_r, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)
          ∂(localAddHaar K)) ≤
        (∫⁻ ω in S_r,
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) +
        (∫⁻ ω in S_r,
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
            ‖(Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2)
          ∂(localAddHaar K)) := by
      have h1 :
          (∫⁻ ω in S_r, ENNReal.ofReal (fineKernelBound hζ hπ s (Ψ l) (Ψtilde l) r j ω)
            ∂(localAddHaar K)) ≤
          ∫⁻ ω in S_r,
            (ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
                ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) +
              ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
                ‖(Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2))
            ∂(localAddHaar K) := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [fineKernelBound]
        linarith [show 0 ≤ ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2 by positivity,
          show 0 ≤ ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
            ‖(Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2 by
              positivity]
      have hmeas1 : Measurable (fun ω : K ↦
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (((Lp.stronglyMeasurable (Ψ l)).measurable.comp
            (measurable_const_mul _)).norm.pow_const 2))
      exact h1.trans_eq (lintegral_add_left hmeas1 _)
    have hshift :
        (∫⁻ ω in S_r,
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
            ‖(Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))‖ ^ 2)
          ∂(localAddHaar K)) =
        ∫⁻ η in (fun ω : K ↦ ω + cosetRep p c ζ π r) '' S_r,
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
            ‖(Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * η)‖ ^ 2) ∂(localAddHaar K) := by
      have hemb : MeasurableEmbedding (fun ω : K ↦ ω + cosetRep p c ζ π r) :=
        (Homeomorph.addRight (cosetRep p c ζ π r)).measurableEmbedding
      have himg_meas : MeasurableSet ((fun ω : K ↦ ω + cosetRep p c ζ π r) '' S_r) :=
        hemb.measurableSet_image.mpr hSr_meas
      let g_enn : K → ℝ≥0∞ := fun η ↦
        ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
          ‖(Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * η)‖ ^ 2)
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
                ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) +
            (∫⁻ η in Ω ∩ valuationBall K (-(R : ℤ)),
              ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
                ‖(Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * η)‖ ^ 2)
              ∂(localAddHaar K))) :=
          Summable.tsum_le_tsum hterm_le CompleteLattice.summable CompleteLattice.summable
    _ = (∑' j : ℕ, ∫⁻ ω in Ω ∩ valuationBall K (-(R : ℤ)),
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) *
            ‖(Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)‖ ^ 2) ∂(localAddHaar K)) +
        (∑' j : ℕ, ∫⁻ η in Ω ∩ valuationBall K (-(R : ℤ)),
          ENNReal.ofReal (((p ^ c : ℝ) ^ (-2 * (j : ℝ) * (-s))) *
            ‖(Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * η)‖ ^ 2)
          ∂(localAddHaar K)) :=
          CompleteLattice.summable.tsum_add CompleteLattice.summable
    _ ≤ ENNReal.ofReal B₁ * sobolevFreqMeasure K (-s) (Ω ∩ valuationBall K (-(R : ℤ))) +
        ENNReal.ofReal B₂ * sobolevFreqMeasure K (-(-s)) (Ω ∩ valuationBall K (-(R : ℤ))) :=
          add_le_add
            (bessel_fine_energy_lintegral_bound hζ hπ ψ₀ Ψ hoff_self₁ hΩ hbess₁ R l)
            (bessel_fine_energy_lintegral_bound hζ hπ ψtilde₀ Ψtilde hoff_self₂ hΩ hbess₂ R l)
    _ < ∞ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (sobolevFreqMeasure_inter_valuationBall_lt_top hζ hπ (-s) hΩ R),
           ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (sobolevFreqMeasure_inter_valuationBall_lt_top hζ hπ (-(-s)) hΩ R)⟩

lemma fineKernel_hasSum_setIntegral {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (hoff_self₁ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψ l : K → ℂ)))
    (hoff_self₂ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψtilde l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
    {Ω : Set K} (hΩ : MeasurableSet Ω) {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂)
    {R r : ℕ} (hr : r < (p ^ c) ^ R) (l : Fin L) :
    IntegrableOn (fun ω : K ↦ ∑' j : ℕ,
        (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))
      (Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π r) ⁻¹' Ω) ∩ valuationBall K (-(R : ℤ)))
      (localAddHaar K) ∧
    ∀ {E : Set K} (_hE_meas : MeasurableSet E)
      (_hE_sub : E ⊆ Ω ∩ ((fun ω : K ↦ ω + cosetRep p c ζ π r) ⁻¹' Ω) ∩
        valuationBall K (-(R : ℤ)))
      {w : K → ℂ} (_hw_meas : Measurable w) {Cw : ℝ} (_hw_bdd : ∀ ω : K, ‖w ω‖ ≤ Cw),
      HasSum
        (fun j : ℕ ↦ ∫ ω in E, w ω *
          ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ)
              (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) ∂(localAddHaar K))
        (∫ ω in E, w ω *
          (∑' j : ℕ,
            (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ)
              (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) ∂(localAddHaar K)) := by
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
      hoff_self₁ hoff_self₂ hΩ hbess₁ hbess₂ hr l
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
    (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
      star ((Ψtilde l : K → ℂ)
        (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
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

/-- Bi-frame correlation identity (Lemma 3.2, `l 3.2`, eq. `3.5`) stated directly for
$f \in H^s(K)$ and $g \in H^{-s}(K)$ admitting bounded compactly supported a.e. representatives
$f_{\mathrm{fn}}, g_{\mathrm{fn}} : K \to \mathbb{C}$. -/
theorem nonhomogWavelet_biframe_pairing_identity_ae {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s)
    (ψtilde₀ : SobolevFreqSpace K (-s)) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (hoff : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)))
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
        ∑ r ∈ Finset.range ((p ^ c) ^ R),
          ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
            (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            star ((Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
            ∂(localAddHaar K)) := by
  have hcoarse :
      (∑' k : ℕ,
        sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
        sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g) =
      ∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
          ((ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K) := by
    let h₁ : K → ℂ := fun ω ↦ (ψ₀ : K → ℂ) ω * star (g_fn ω)
    let h₂ : K → ℂ := fun ω ↦ (ψtilde₀ : K → ℂ) ω * star (f_fn ω)
    have hh₁_supp : ∀ ω, ω ∉ valuationBall K (-(R : ℤ)) → h₁ ω = 0 := fun ω hω ↦ by
      simp [h₁, hg_supp ω hω]
    have hh₂_supp : ∀ ω, ω ∉ valuationBall K (-(R : ℤ)) → h₂ ω = 0 := fun ω hω ↦ by
      simp [h₂, hf_supp ω hω]
    have hcorr := periodized_correlation_identity hζ hπ R hh₁_supp hh₂_supp
      (memLp_mul_bounded_translate_integer hζ hπ ψ₀ hg_meas hg_bdd)
      (memLp_mul_bounded_translate_integer hζ hπ ψtilde₀ hf_meas hf_bdd)
    have hterm : (fun k : ℕ ↦
        (∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) *
        star (∫ ω, h₂ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K))) =
        fun k : ℕ ↦
          sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
          sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g := by
      ext k
      have h1 : sobolevDualityPairing f (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) =
          star (∫ ω, h₂ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) := by
        rw [sobolevDualityPairing_nonhomogCoarseAtomFreq_right, Complex.star_def, ← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [hf_ae] with ω hω
        rw [hω]
        simp only [h₂, map_mul, starRingEnd_self_apply]; rw [← Complex.star_def, star_star]
        ring
      have h2 : sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k) g =
          ∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K) := by
        rw [sobolevDualityPairing_nonhomogCoarseAtomFreq_left]
        refine integral_congr_ae ?_
        filter_upwards [hg_ae] with ω hω
        rw [hω]; dsimp only [h₁]; ring
      rw [h1, h2, mul_comm]
    rw [hterm] at hcorr
    rw [hcorr.tsum_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [h₁, h₂]
    rw [star_mul, star_star]; ring
  rw [hcoarse]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  ext j
  let u_pos : Kˣ := π ^ (j : ℤ)
  let u_neg : Kˣ := π ^ (-(j : ℤ))
  have hu_cancel2 : ∀ ω : K, (u_pos : K) * ((u_neg : K) * ω) = ω := fun ω ↦ by
    dsimp [u_neg, u_pos]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  let h₁ : K → ℂ := fun η ↦ (Ψ l : K → ℂ) η * star (g_fn ((u_pos : K) * η))
  let h₂ : K → ℂ := fun η ↦ (Ψtilde l : K → ℂ) η * star (f_fn ((u_pos : K) * η))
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
  have hcorr := periodized_correlation_identity hζ hπ (R + j) hh₁_supp hh₂_supp
    (memLp_mul_bounded_translate_integer hζ hπ (Ψ l)
      (hg_meas.comp (measurable_const.mul measurable_id)) (fun η ↦ hg_bdd _))
    (memLp_mul_bounded_translate_integer hζ hπ (Ψtilde l)
      (hf_meas.comp (measurable_const.mul measurable_id)) (fun η ↦ hf_bdd _))
  have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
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
      have hae1 : (fun ω : K ↦ (f : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 + s))) : ℝ) : ℂ) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)) =ᵐ[localAddHaar K]
          fun ω ↦ ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 + s))) : ℝ) : ℂ) *
            ((fun η ↦ f_fn ((u_pos : K) * η) * star ((Ψtilde l : K → ℂ) η) *
              charPairing hζ hπ (cosetRep p c ζ π k) η) ((u_neg : K) * ω)) := by
        filter_upwards [hf_ae] with ω hω
        rw [hω, hu_cancel2]; ring
      rw [integral_congr_ae hae1, integral_const_mul]
      congr 1
      rw [hcov (fun η ↦ f_fn ((u_pos : K) * η) * star ((Ψtilde l : K → ℂ) η) *
        charPairing hζ hπ (cosetRep p c ζ π k) η)]
      congr 2
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      simp only [h₂, map_mul, starRingEnd_self_apply]; rw [← Complex.star_def, star_star]; ring
    have hI2 :
        (∫ ω, ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)) *
          star ((g : K → ℂ) ω) ∂(localAddHaar K)) =
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) * ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
          ∫ η, h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η) ∂(localAddHaar K)) := by
      have hae2 : (fun ω : K ↦ ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)) *
          star ((g : K → ℂ) ω)) =ᵐ[localAddHaar K]
          fun ω ↦ ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
            ((fun η ↦ h₁ η * star (charPairing hζ hπ (cosetRep p c ζ π k) η))
              ((u_neg : K) * ω)) := by
        filter_upwards [hg_ae] with ω hω
        dsimp only [h₁]; rw [hω, hu_cancel2]; ring
      rw [integral_congr_ae hae2, integral_const_mul]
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
      ∫ ω, star (g_fn ω) * f_fn (ω + (u_pos : K) * cosetRep p c ζ π k) *
        (Ψ l : K → ℂ) ((u_neg : K) * ω) *
        star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π k)) ∂(localAddHaar K) := by
    rw [← hcov (fun η ↦ h₁ η * star (h₂ (η + cosetRep p c ζ π k)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [h₁, h₂]
    rw [star_mul, star_star, mul_add, hu_cancel2]; ring
  suffices hsum_eq :
      ((((p ^ c : ℝ)⁻¹) ^ j : ℂ) *
        ∑ k ∈ Finset.range ((p ^ c) ^ (R + j)),
          ∫ η, h₁ η * star (h₂ (η + cosetRep p c ζ π k)) ∂(localAddHaar K)) =
      ∑ r ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, star (g_fn ω) * f_fn (ω + cosetRep p c ζ π r) *
          (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))
          ∂(localAddHaar K) by
    exact hsum_eq ▸ hscaled.tsum_eq
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm_k k]
  have hpow_split : (p ^ c) ^ (R + j) = (p ^ c) ^ R * (p ^ c) ^ j := pow_add _ R j
  rw [hpow_split]
  have hbij :
      (∑ x ∈ Finset.range ((p ^ c) ^ R) ×ˢ Finset.range ((p ^ c) ^ j),
        ∫ ω, star (g_fn ω) *
          f_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * x.1 + x.2)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * x.1 + x.2)))
          ∂(localAddHaar K)) =
      ∑ k ∈ Finset.range ((p ^ c) ^ R * (p ^ c) ^ j),
        ∫ ω, star (g_fn ω) * f_fn (ω + (u_pos : K) * cosetRep p c ζ π k) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π k)) ∂(localAddHaar K) := by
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
  rw [← hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsplit_s :
      (∑ s ∈ Finset.range ((p ^ c) ^ j),
        ∫ ω, star (g_fn ω) *
          f_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s)))
          ∂(localAddHaar K)) =
      (∫ ω, star (g_fn ω) *
        f_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + 0)) *
        (Ψ l : K → ℂ) ((u_neg : K) * ω) *
        star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + 0)))
        ∂(localAddHaar K)) +
      ∑ s ∈ Finset.Ico 1 ((p ^ c) ^ j),
        ∫ ω, star (g_fn ω) *
          f_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r + s)))
          ∂(localAddHaar K) := by
    have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hqj_pos]
    simp
  rw [hsplit_s]
  have hoff_zero :
      (∑ s ∈ Finset.Ico 1 ((p ^ c) ^ j),
        ∫ ω, star (g_fn ω) *
          f_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s)) *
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
    calc star (g_fn ω) *
          f_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s)) *
          (Ψ l : K → ℂ) ((u_neg : K) * ω) *
          star ((Ψtilde l : K → ℂ) ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s))
      _ = star (g_fn ω) *
            f_fn (ω + (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r + s)) *
            ((Ψ l : K → ℂ) ((u_neg : K) * ω) *
              star ((Ψtilde l : K → ℂ)
                ((u_neg : K) * (ω + cosetRep p c ζ π r) + cosetRep p c ζ π s))) := by ring
      _ = 0 := by rw [hω, mul_zero]
  rw [hoff_zero, add_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [add_zero]
  have h1 : (u_pos : K) * cosetRep p c ζ π ((p ^ c) ^ j * r) = cosetRep p c ζ π r :=
    cosetRep_mul_pow_eq (hc := hc) ζ π j r
  have h2 : (u_neg : K) * ω + cosetRep p c ζ π ((p ^ c) ^ j * r) =
      (u_neg : K) * (ω + cosetRep p c ζ π r) := by
    have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
    have hmul := cosetRep_mul_pow_add p c hc ζ π r j 0 hqj_pos
    rw [add_zero, cosetRep_zero, add_zero] at hmul
    rw [mul_comm ((p ^ c) ^ j) r, hmul]; dsimp [u_neg]; ring
  dsimp only
  rw [h1, h2]

end BiframeKernel

end Papers.arxiv_2110_11243
