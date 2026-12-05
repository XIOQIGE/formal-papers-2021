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

public import Papers.arxiv_2110_11243.SobolevBiframeLocalization

/-!
# Bi-Frame Synthesis Series Continuity and Bounded Truncation Density

This module establishes the bilinear continuity of the nonhomogeneous wavelet bi-frame synthesis
series and bounded compactly supported approximation in reducing subspaces $FH^s(\Omega)$ from
Section 3 of M. Y. Bhat, *Characterization of Nonhomogeneous Wavelet Bi-frames for Reducing
Subspaces of Sobolev Spaces over Local Fields of Prime Characteristics* (`arXiv:2110.11243`):

* `Papers.«arxiv-2110.11243».biframeSynthesisSum`,
  `Papers.«arxiv-2110.11243».biframeSynthesisSum_sub_norm_le`: convergence and bilinear
  continuity of the bi-frame synthesis series on $(FH^s(\Omega), FH^{-s}(\Omega))$.
* `Papers.«arxiv-2110.11243».sobolevDualityPairing_sub_norm_le`: bilinear continuity of the
  Sobolev duality pairing on $(FH^s(\Omega), FH^{-s}(\Omega))$.
* `Papers.«arxiv-2110.11243».exists_tendsto_bdd_truncation_reducingSubspace`: bounded compactly
  supported $FH^s(\Omega)$-approximation of arbitrary elements of $FH^s(\Omega)$.

## Source correspondence

* `main.tex` (Section 3, lines 351–374):
  - Synthesis series convergence and density reduction `(3.13)`–`(3.14)`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section BiframeSynthesis

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The nonhomogeneous wavelet bi-frame synthesis series
$\sum_{k \in \mathbb{N}_0} \langle f, \tilde{\psi}_{0,0,k}\rangle \langle \psi_{0,0,k}, g\rangle +
\sum_{\ell=1}^L \sum_{j=0}^\infty \sum_{k \in \mathbb{N}_0}
\langle f, \tilde{\psi}_{\ell,j,k}^{-s}\rangle \langle \psi_{\ell,j,k}^s, g\rangle$
on $(FH^s(\Omega), FH^{-s}(\Omega))$ (Section 3, eq. `3.13`, lines 362–366). -/
def biframeSynthesisSum {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    {Ω : Set K} (f : reducingSubspace K s Ω) (g : reducingSubspace K (-s) Ω) : ℂ :=
  (∑' k : ℕ,
    sobolevDualityPairing (f : SobolevFreqSpace K s)
      (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
    sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
      (g : SobolevFreqSpace K (-s))) +
  (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
    sobolevDualityPairing (f : SobolevFreqSpace K s)
      (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
    sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
      (g : SobolevFreqSpace K (-s)))

omit [CharP K p] in
lemma sobolevDualityPairing_add_left {s : ℝ}
    (f₁ f₂ : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) :
    sobolevDualityPairing (f₁ + f₂) g =
      sobolevDualityPairing f₁ g + sobolevDualityPairing f₂ g := by
  simp only [sobolevDualityPairing_apply]
  rw [← integral_add (integrable_sobolevDualityPairing f₁ g)
    (integrable_sobolevDualityPairing f₂ g)]
  refine integral_congr_ae ?_
  filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq (Lp.coeFn_add f₁ f₂)]
    with ω hω
  rw [hω, Pi.add_apply]; ring

omit [CharP K p] in
lemma sobolevDualityPairing_add_right {s : ℝ}
    (f : SobolevFreqSpace K s) (g₁ g₂ : SobolevFreqSpace K (-s)) :
    sobolevDualityPairing f (g₁ + g₂) =
      sobolevDualityPairing f g₁ + sobolevDualityPairing f g₂ := by
  simp only [sobolevDualityPairing_apply]
  rw [← integral_add (integrable_sobolevDualityPairing f g₁)
    (integrable_sobolevDualityPairing f g₂)]
  refine integral_congr_ae ?_
  filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure (-s)).ae_eq
    (Lp.coeFn_add g₁ g₂)] with ω hω
  rw [hω, Pi.add_apply, star_add]; ring

omit [CharP K p] in
lemma sobolevDualityPairing_smul_left {s : ℝ} (α : ℂ)
    (f : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) :
    sobolevDualityPairing (α • f) g = α * sobolevDualityPairing f g := by
  simp only [sobolevDualityPairing_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq (Lp.coeFn_smul α f)]
    with ω hω
  rw [hω, Pi.smul_apply, smul_eq_mul]; ring

omit [CharP K p] in
lemma sobolevDualityPairing_smul_right {s : ℝ} (β : ℂ)
    (f : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) :
    sobolevDualityPairing f (β • g) = star β * sobolevDualityPairing f g := by
  simp only [sobolevDualityPairing_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure (-s)).ae_eq
    (Lp.coeFn_smul β g)] with ω hω
  rw [hω, Pi.smul_apply, smul_eq_mul, star_mul]; ring

omit [CharP K p] in
/-- The Riesz multiplier $M_s : H^s(K) \to H^{-s}(K)$ preserves the reducing subspace
$FH^s(\Omega) \to FH^{-s}(\Omega)$ and preserves the Sobolev norm. -/
def reducingSubspaceDual {s : ℝ} {Ω : Set K} (f : reducingSubspace K s Ω) :
    reducingSubspace K (-s) Ω :=
  ⟨sobolevWeightDual s (f : SobolevFreqSpace K s), mem_reducingSubspace_iff.mpr
    (by
      filter_upwards [sobolevWeightDual_coeFn s (f : SobolevFreqSpace K s),
        mem_reducingSubspace_iff.mp f.2] with ω hdual hf0 hnot
      rw [hdual, hf0 hnot, mul_zero])⟩

omit [CharP K p] in
lemma norm_reducingSubspaceDual {s : ℝ} {Ω : Set K} (f : reducingSubspace K s Ω) :
    ‖((reducingSubspaceDual f : reducingSubspace K (-s) Ω) : SobolevFreqSpace K (-s))‖ =
      ‖(f : SobolevFreqSpace K s)‖ := by
  have hsq :
      ‖((reducingSubspaceDual f : reducingSubspace K (-s) Ω) : SobolevFreqSpace K (-s))‖ ^ 2 =
        ‖(f : SobolevFreqSpace K s)‖ ^ 2 := by
    rw [sobolevFreqSpace_norm_sq, sobolevFreqSpace_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [sobolevWeightDual_coeFn s (f : SobolevFreqSpace K s)] with ω hdual
    dsimp only [reducingSubspaceDual]
    rw [hdual, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos s ω).le]
    calc (sobolevWeight K s ω * ‖((f : SobolevFreqSpace K s) : K → ℂ) ω‖) ^ 2 *
          sobolevWeight K (-s) ω
      _ = ‖((f : SobolevFreqSpace K s) : K → ℂ) ω‖ ^ 2 *
            (sobolevWeight K s ω * (sobolevWeight K s ω * sobolevWeight K (-s) ω)) := by ring
      _ = ‖((f : SobolevFreqSpace K s) : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω := by
            rw [sobolevWeight_mul_neg, mul_one]
  calc ‖((reducingSubspaceDual f : reducingSubspace K (-s) Ω) : SobolevFreqSpace K (-s))‖
    _ = Real.sqrt
          (‖((reducingSubspaceDual f : reducingSubspace K (-s) Ω) :
            SobolevFreqSpace K (-s))‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖(f : SobolevFreqSpace K s)‖ ^ 2) := by rw [hsq]
    _ = ‖(f : SobolevFreqSpace K s)‖ := Real.sqrt_sq (norm_nonneg _)


omit [CharP K p] in
/-- The inverse Riesz multiplier $M_{-s} : FH^{-s}(\Omega) \to FH^s(\Omega)$ mapping into
$FH^s(\Omega)$ directly without $-(-s)$ reindexing. -/
def reducingSubspaceDualNeg {s : ℝ} {Ω : Set K} (g : reducingSubspace K (-s) Ω) :
    reducingSubspace K s Ω := by
  have hmeas : Measurable (fun ω : K ↦
      ((sobolevWeight K (-s) ω : ℝ) : ℂ) * ((g : SobolevFreqSpace K (-s)) : K → ℂ) ω) :=
    (Complex.continuous_ofReal.measurable.comp (sobolevWeight_measurable (-s))).mul
      (Lp.stronglyMeasurable (g : SobolevFreqSpace K (-s))).measurable
  have hmem : MemLp (fun ω : K ↦
      ((sobolevWeight K (-s) ω : ℝ) : ℂ) * ((g : SobolevFreqSpace K (-s)) : K → ℂ) ω)
      2 (sobolevFreqMeasure K s) := by
    rw [memLp_sobolevFreqSpace_iff_integrable_sq_mul_weight hmeas.aestronglyMeasurable]
    refine (integrable_sq_mul_sobolevWeight (g : SobolevFreqSpace K (-s))).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos (-s) ω).le]
    calc ‖((g : SobolevFreqSpace K (-s)) : K → ℂ) ω‖ ^ 2 * sobolevWeight K (-s) ω
      _ = ‖((g : SobolevFreqSpace K (-s)) : K → ℂ) ω‖ ^ 2 *
            (sobolevWeight K (-s) ω * (sobolevWeight K s ω * sobolevWeight K (-s) ω)) := by
            rw [sobolevWeight_mul_neg, mul_one]
      _ = (sobolevWeight K (-s) ω * ‖((g : SobolevFreqSpace K (-s)) : K → ℂ) ω‖) ^ 2 *
            sobolevWeight K s ω := by ring
  refine ⟨hmem.toLp _, mem_reducingSubspace_iff.mpr ?_⟩
  filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq (MemLp.coeFn_toLp hmem),
    mem_reducingSubspace_iff.mp g.2] with ω hcoe hg0 hnot
  rw [hcoe, hg0 hnot, mul_zero]

omit [CharP K p] in
lemma reducingSubspaceDualNeg_coeFn {s : ℝ} {Ω : Set K} (g : reducingSubspace K (-s) Ω) :
    ((reducingSubspaceDualNeg g : reducingSubspace K s Ω) : SobolevFreqSpace K s)
      =ᵐ[localAddHaar K]
      fun ω : K ↦ ((sobolevWeight K (-s) ω : ℝ) : ℂ) *
        ((g : SobolevFreqSpace K (-s)) : K → ℂ) ω := by
  dsimp only [reducingSubspaceDualNeg]
  exact (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq (MemLp.coeFn_toLp _)

omit [CharP K p] in
lemma norm_reducingSubspaceDualNeg {s : ℝ} {Ω : Set K} (g : reducingSubspace K (-s) Ω) :
    ‖((reducingSubspaceDualNeg g : reducingSubspace K s Ω) : SobolevFreqSpace K s)‖ =
      ‖(g : SobolevFreqSpace K (-s))‖ := by
  have hsq :
      ‖((reducingSubspaceDualNeg g : reducingSubspace K s Ω) : SobolevFreqSpace K s)‖ ^ 2 =
        ‖(g : SobolevFreqSpace K (-s))‖ ^ 2 := by
    rw [sobolevFreqSpace_norm_sq, sobolevFreqSpace_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [reducingSubspaceDualNeg_coeFn g] with ω hdual
    rw [hdual, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos (-s) ω).le]
    calc (sobolevWeight K (-s) ω * ‖((g : SobolevFreqSpace K (-s)) : K → ℂ) ω‖) ^ 2 *
          sobolevWeight K s ω
      _ = ‖((g : SobolevFreqSpace K (-s)) : K → ℂ) ω‖ ^ 2 *
            (sobolevWeight K (-s) ω * (sobolevWeight K s ω * sobolevWeight K (-s) ω)) := by
            ring
      _ = ‖((g : SobolevFreqSpace K (-s)) : K → ℂ) ω‖ ^ 2 * sobolevWeight K (-s) ω := by
            rw [sobolevWeight_mul_neg, mul_one]
  calc ‖((reducingSubspaceDualNeg g : reducingSubspace K s Ω) : SobolevFreqSpace K s)‖
    _ = Real.sqrt
          (‖((reducingSubspaceDualNeg g : reducingSubspace K s Ω) :
            SobolevFreqSpace K s)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖(g : SobolevFreqSpace K (-s))‖ ^ 2) := by rw [hsq]
    _ = ‖(g : SobolevFreqSpace K (-s))‖ := Real.sqrt_sq (norm_nonneg _)

lemma coarse_pairing_right_norm_sq_eq {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {Ω : Set K} (ψtilde₀ : SobolevFreqSpace K (-s))
    (f : reducingSubspace K s Ω) (k : ℕ) :
    ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k)‖ ^ 2 =
      ‖∫ ω, (((reducingSubspaceDual f : reducingSubspace K (-s) Ω) : SobolevFreqSpace K (-s)) :
          K → ℂ) ω *
        star ((ψtilde₀ : K → ℂ) ω) *
        charPairing hζ hπ (cosetRep p c ζ π k) ω *
        ((sobolevWeight K (-s) ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 := by
  rw [sobolevDualityPairing_nonhomogCoarseAtomFreq_right]
  refine congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
  refine integral_congr_ae ?_
  filter_upwards [sobolevWeightDual_coeFn s (f : SobolevFreqSpace K s)] with ω hdual
  dsimp only [reducingSubspaceDual]
  rw [hdual]
  have hw_cancel :
      (((sobolevWeight K s ω : ℝ) : ℂ)) * (((sobolevWeight K (-s) ω : ℝ) : ℂ)) = 1 := by
    exact_mod_cast sobolevWeight_mul_neg s ω
  calc (((f : SobolevFreqSpace K s) : K → ℂ) ω) * star ((ψtilde₀ : K → ℂ) ω) *
        charPairing hζ hπ (cosetRep p c ζ π k) ω
    _ = (((sobolevWeight K s ω : ℝ) : ℂ) * (((sobolevWeight K (-s) ω : ℝ) : ℂ))) *
          ((((f : SobolevFreqSpace K s) : K → ℂ) ω) * star ((ψtilde₀ : K → ℂ) ω) *
            charPairing hζ hπ (cosetRep p c ζ π k) ω) := by rw [hw_cancel, one_mul]
    _ = _ := by ring

lemma coarse_pairing_left_norm_sq_eq {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {Ω : Set K} (ψ₀ : SobolevFreqSpace K s)
    (g : reducingSubspace K (-s) Ω) (k : ℕ) :
    ‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
        (g : SobolevFreqSpace K (-s))‖ ^ 2 =
      ‖∫ ω, (((reducingSubspaceDualNeg g : reducingSubspace K s Ω) : SobolevFreqSpace K s) :
          K → ℂ) ω *
        star ((ψ₀ : K → ℂ) ω) *
        charPairing hζ hπ (cosetRep p c ζ π k) ω *
        ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 := by
  rw [sobolevDualityPairing_nonhomogCoarseAtomFreq_left]
  have hconj :
      star (∫ ω, (ψ₀ : K → ℂ) ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) *
        star (((g : SobolevFreqSpace K (-s)) : K → ℂ) ω) ∂(localAddHaar K)) =
      ∫ ω, (((reducingSubspaceDualNeg g : reducingSubspace K s Ω) : SobolevFreqSpace K s) :
          K → ℂ) ω *
        star ((ψ₀ : K → ℂ) ω) *
        charPairing hζ hπ (cosetRep p c ζ π k) ω *
        ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K) := by
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [reducingSubspaceDualNeg_coeFn g] with ω hdual
    rw [hdual]
    have hw_cancel :
        (((sobolevWeight K (-s) ω : ℝ) : ℂ)) * (((sobolevWeight K s ω : ℝ) : ℂ)) = 1 := by
      rw [mul_comm, ← Complex.ofReal_mul, sobolevWeight_mul_neg s ω, Complex.ofReal_one]
    simp only [map_mul, starRingEnd_self_apply]
    rw [← Complex.star_def]
    calc star ((ψ₀ : K → ℂ) ω) * charPairing hζ hπ (cosetRep p c ζ π k) ω *
          (((g : SobolevFreqSpace K (-s)) : K → ℂ) ω)
      _ = (((sobolevWeight K (-s) ω : ℝ) : ℂ) * (((sobolevWeight K s ω : ℝ) : ℂ))) *
            (star ((ψ₀ : K → ℂ) ω) * charPairing hζ hπ (cosetRep p c ζ π k) ω *
              (((g : SobolevFreqSpace K (-s)) : K → ℂ) ω)) := by rw [hw_cancel, one_mul]
      _ = _ := by ring
  rw [← hconj, norm_star]

lemma fine_pairing_right_norm_sq_eq {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {Ω : Set K} (ψtildeₗ : SobolevFreqSpace K (-s))
    (f : reducingSubspace K s Ω) (j k : ℕ) :
    ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogFineAtomFreq hζ hπ (-s) ψtildeₗ j k)‖ ^ 2 =
      ‖∫ ω, (((reducingSubspaceDual f : reducingSubspace K (-s) Ω) : SobolevFreqSpace K (-s)) :
          K → ℂ) ω *
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - (-s)))) : ℝ) : ℂ) *
        star ((ψtildeₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        ((sobolevWeight K (-s) ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 := by
  rw [sobolevDualityPairing_nonhomogFineAtomFreq_right]
  refine congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
  refine integral_congr_ae ?_
  filter_upwards [sobolevWeightDual_coeFn s (f : SobolevFreqSpace K s)] with ω hdual
  dsimp only [reducingSubspaceDual]
  rw [hdual]
  have hw_cancel :
      (((sobolevWeight K s ω : ℝ) : ℂ)) * (((sobolevWeight K (-s) ω : ℝ) : ℂ)) = 1 := by
    exact_mod_cast sobolevWeight_mul_neg s ω
  have hneg : (j : ℝ) * ((1 : ℝ) / 2 + s) = (j : ℝ) * ((1 : ℝ) / 2 - -s) := by ring
  rw [hneg]
  calc (((f : SobolevFreqSpace K s) : K → ℂ) ω) *
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - -s))) : ℝ) : ℂ) *
        star ((ψtildeₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)
    _ = (((sobolevWeight K s ω : ℝ) : ℂ) * (((sobolevWeight K (-s) ω : ℝ) : ℂ))) *
          ((((f : SobolevFreqSpace K s) : K → ℂ) ω) *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - -s))) : ℝ) : ℂ) *
            star ((ψtildeₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) := by
          rw [hw_cancel, one_mul]
    _ = _ := by ring

lemma fine_pairing_left_norm_sq_eq {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {Ω : Set K} (ψₗ : SobolevFreqSpace K s)
    (g : reducingSubspace K (-s) Ω) (j k : ℕ) :
    ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s ψₗ j k)
        (g : SobolevFreqSpace K (-s))‖ ^ 2 =
      ‖∫ ω, (((reducingSubspaceDualNeg g : reducingSubspace K s Ω) : SobolevFreqSpace K s) :
          K → ℂ) ω *
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
        star ((ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 := by
  rw [sobolevDualityPairing_nonhomogFineAtomFreq_left]
  have hconj :
      star (∫ ω, ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
        (ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
        star (((g : SobolevFreqSpace K (-s)) : K → ℂ) ω) ∂(localAddHaar K)) =
      ∫ ω, (((reducingSubspaceDualNeg g : reducingSubspace K s Ω) : SobolevFreqSpace K s) :
          K → ℂ) ω *
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
        star ((ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K) := by
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [reducingSubspaceDualNeg_coeFn g] with ω hdual
    rw [hdual]
    have hw_cancel :
        (((sobolevWeight K (-s) ω : ℝ) : ℂ)) * (((sobolevWeight K s ω : ℝ) : ℂ)) = 1 := by
      rw [mul_comm, ← Complex.ofReal_mul, sobolevWeight_mul_neg s ω, Complex.ofReal_one]
    simp only [map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    rw [← Complex.star_def]
    calc ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
          star ((ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          (((g : SobolevFreqSpace K (-s)) : K → ℂ) ω)
      _ = (((sobolevWeight K (-s) ω : ℝ) : ℂ) * (((sobolevWeight K s ω : ℝ) : ℂ))) *
            (((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
              star ((ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
              charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              (((g : SobolevFreqSpace K (-s)) : K → ℂ) ω)) := by rw [hw_cancel, one_mul]
      _ = _ := by ring
  rw [← hconj, norm_star]

lemma biframeSynthesisSum_summable_and_quad_le {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {ψ₀ : SobolevFreqSpace K s} {ψtilde₀ : SobolevFreqSpace K (-s)}
    {L : ℕ} {Ψ : Fin L → SobolevFreqSpace K s} {Ψtilde : Fin L → SobolevFreqSpace K (-s)}
    {Ω : Set K} {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂)
    (f : reducingSubspace K s Ω) (g : reducingSubspace K (-s) Ω) :
    Summable (fun k : ℕ ↦
      sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
      sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
        (g : SobolevFreqSpace K (-s))) ∧
    (∀ (l : Fin L) (j : ℕ), Summable (fun k : ℕ ↦
      sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
      sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
        (g : SobolevFreqSpace K (-s)))) ∧
    (∀ l : Fin L, Summable (fun j : ℕ ↦ ∑' k : ℕ,
      sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
      sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
        (g : SobolevFreqSpace K (-s)))) ∧
    ‖biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f g‖ ≤
      (B₂ * ‖(f : SobolevFreqSpace K s)‖ ^ 2 + B₁ * ‖(g : SobolevFreqSpace K (-s))‖ ^ 2) / 2 := by
  have hf := ((isNonhomogWaveletBessel_iff hζ hπ (-s) ψtilde₀ Ψtilde
    (reducingSubspace K (-s) Ω) B₂).mp hbess₂).2 (reducingSubspaceDual f)
  have hg := ((isNonhomogWaveletBessel_iff hζ hπ s ψ₀ Ψ
    (reducingSubspace K s Ω) B₁).mp hbess₁).2 (reducingSubspaceDualNeg g)
  have hsum_coarse_f : Summable (fun k : ℕ ↦
      ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k)‖ ^ 2) := by
    have hcongr :
        (fun k : ℕ ↦ ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
          (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k)‖ ^ 2) =
        (fun k : ℕ ↦ ‖∫ ω, (((reducingSubspaceDual f : reducingSubspace K (-s) Ω) :
            SobolevFreqSpace K (-s)) : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K (-s) ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) :=
      funext fun k ↦ coarse_pairing_right_norm_sq_eq hζ hπ ψtilde₀ f k
    rw [hcongr]; exact hf.1
  have hsum_coarse_g : Summable (fun k : ℕ ↦
      ‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
        (g : SobolevFreqSpace K (-s))‖ ^ 2) := by
    have hcongr :
        (fun k : ℕ ↦ ‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
          (g : SobolevFreqSpace K (-s))‖ ^ 2) =
        (fun k : ℕ ↦ ‖∫ ω, (((reducingSubspaceDualNeg g : reducingSubspace K s Ω) :
            SobolevFreqSpace K s) : K → ℂ) ω * star ((ψ₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) :=
      funext fun k ↦ coarse_pairing_left_norm_sq_eq hζ hπ ψ₀ g k
    rw [hcongr]; exact hg.1
  have hsum_coarse_norm : Summable (fun k : ℕ ↦
      ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
      sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
        (g : SobolevFreqSpace K (-s))‖) := by
    refine ((hsum_coarse_f.add hsum_coarse_g).div_const 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    rw [norm_mul]
    linarith [two_mul_le_add_sq
      ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k)‖
      ‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
        (g : SobolevFreqSpace K (-s))‖]
  have hsum_fine_f (l : Fin L) (j : ℕ) : Summable (fun k : ℕ ↦
      ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) := by
    have hcongr :
        (fun k : ℕ ↦ ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
          (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) =
        (fun k : ℕ ↦ ‖∫ ω, (((reducingSubspaceDual f : reducingSubspace K (-s) Ω) :
            SobolevFreqSpace K (-s)) : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - (-s)))) : ℝ) : ℂ) *
          star ((Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          ((sobolevWeight K (-s) ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) :=
      funext fun k ↦ fine_pairing_right_norm_sq_eq hζ hπ (Ψtilde l) f j k
    rw [hcongr]; exact hf.2.1 l j
  have hsum_fine_g (l : Fin L) (j : ℕ) : Summable (fun k : ℕ ↦
      ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
        (g : SobolevFreqSpace K (-s))‖ ^ 2) := by
    have hcongr :
        (fun k : ℕ ↦ ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
          (g : SobolevFreqSpace K (-s))‖ ^ 2) =
        (fun k : ℕ ↦ ‖∫ ω, (((reducingSubspaceDualNeg g : reducingSubspace K s Ω) :
            SobolevFreqSpace K s) : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
          star ((Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) :=
      funext fun k ↦ fine_pairing_left_norm_sq_eq hζ hπ (Ψ l) g j k
    rw [hcongr]; exact hg.2.1 l j
  have hsum_fine_norm (l : Fin L) (j : ℕ) : Summable (fun k : ℕ ↦
      ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
      sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
        (g : SobolevFreqSpace K (-s))‖) := by
    refine (((hsum_fine_f l j).add (hsum_fine_g l j)).div_const 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    rw [norm_mul]
    linarith [two_mul_le_add_sq
      ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖
      ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
        (g : SobolevFreqSpace K (-s))‖]
  have hsum_fine_j_f (l : Fin L) : Summable (fun j : ℕ ↦ ∑' k : ℕ,
      ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) :=
    (hf.2.2.1 l).congr fun j ↦
      tsum_congr fun k ↦ (fine_pairing_right_norm_sq_eq hζ hπ (Ψtilde l) f j k).symm
  have hsum_fine_j_g (l : Fin L) : Summable (fun j : ℕ ↦ ∑' k : ℕ,
      ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
        (g : SobolevFreqSpace K (-s))‖ ^ 2) :=
    (hg.2.2.1 l).congr fun j ↦
      tsum_congr fun k ↦ (fine_pairing_left_norm_sq_eq hζ hπ (Ψ l) g j k).symm
  have hsum_fine_j_norm (l : Fin L) : Summable (fun j : ℕ ↦
      ‖∑' k : ℕ, sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
      sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
        (g : SobolevFreqSpace K (-s))‖) := by
    refine (((hsum_fine_j_f l).add (hsum_fine_j_g l)).div_const 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    calc ‖∑' k : ℕ, sobolevDualityPairing (f : SobolevFreqSpace K s)
          (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
        sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
          (g : SobolevFreqSpace K (-s))‖
      _ ≤ ∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (g : SobolevFreqSpace K (-s))‖ :=
          norm_tsum_le_tsum_norm (hsum_fine_norm l j)
      _ ≤ ∑' k : ℕ, (‖sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2 +
          ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (g : SobolevFreqSpace K (-s))‖ ^ 2) / 2 := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum_fine_norm l j)
            (((hsum_fine_f l j).add (hsum_fine_g l j)).div_const 2)
          rw [norm_mul]
          linarith [two_mul_le_add_sq
            ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
              (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖
            ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
              (g : SobolevFreqSpace K (-s))‖]
      _ = ((∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) +
          (∑' k : ℕ, ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (g : SobolevFreqSpace K (-s))‖ ^ 2)) / 2 := by
          rw [tsum_div_const, (hsum_fine_f l j).tsum_add (hsum_fine_g l j)]
  refine ⟨hsum_coarse_norm.of_norm, fun l j ↦ (hsum_fine_norm l j).of_norm,
    fun l ↦ (hsum_fine_j_norm l).of_norm, ?_⟩
  have hcoarse_bound :
      ‖∑' k : ℕ, sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
      sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
        (g : SobolevFreqSpace K (-s))‖ ≤
      ((∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
          (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k)‖ ^ 2) +
        (∑' k : ℕ, ‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
          (g : SobolevFreqSpace K (-s))‖ ^ 2)) / 2 := by
    calc ‖∑' k : ℕ, sobolevDualityPairing (f : SobolevFreqSpace K s)
          (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
        sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
          (g : SobolevFreqSpace K (-s))‖
      _ ≤ ∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
          sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (g : SobolevFreqSpace K (-s))‖ :=
          norm_tsum_le_tsum_norm hsum_coarse_norm
      _ ≤ ∑' k : ℕ, (‖sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k)‖ ^ 2 +
          ‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (g : SobolevFreqSpace K (-s))‖ ^ 2) / 2 := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_coarse_norm
            ((hsum_coarse_f.add hsum_coarse_g).div_const 2)
          rw [norm_mul]
          linarith [two_mul_le_add_sq
            ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
              (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k)‖
            ‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
              (g : SobolevFreqSpace K (-s))‖]
      _ = ((∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k)‖ ^ 2) +
          (∑' k : ℕ, ‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (g : SobolevFreqSpace K (-s))‖ ^ 2)) / 2 := by
          rw [tsum_div_const, hsum_coarse_f.tsum_add hsum_coarse_g]
  have hfine_bound :
      ‖∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
        sobolevDualityPairing (f : SobolevFreqSpace K s)
          (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
        sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
          (g : SobolevFreqSpace K (-s))‖ ≤
      ((∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) +
        (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (g : SobolevFreqSpace K (-s))‖ ^ 2)) / 2 := by
    calc ‖∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (g : SobolevFreqSpace K (-s))‖
      _ ≤ ∑ l : Fin L, ‖∑' j : ℕ, ∑' k : ℕ,
            sobolevDualityPairing (f : SobolevFreqSpace K s)
              (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
            sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
              (g : SobolevFreqSpace K (-s))‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin L, ∑' j : ℕ, ‖∑' k : ℕ,
            sobolevDualityPairing (f : SobolevFreqSpace K s)
              (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
            sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
              (g : SobolevFreqSpace K (-s))‖ :=
          Finset.sum_le_sum fun l _ ↦ norm_tsum_le_tsum_norm (hsum_fine_j_norm l)
      _ ≤ ∑ l : Fin L, ∑' j : ℕ,
            ((∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
                (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) +
              (∑' k : ℕ, ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
                (g : SobolevFreqSpace K (-s))‖ ^ 2)) / 2 := by
          refine Finset.sum_le_sum fun l _ ↦
            Summable.tsum_le_tsum (fun j ↦ ?_) (hsum_fine_j_norm l)
              (((hsum_fine_j_f l).add (hsum_fine_j_g l)).div_const 2)
          calc ‖∑' k : ℕ, sobolevDualityPairing (f : SobolevFreqSpace K s)
                (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
              sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
                (g : SobolevFreqSpace K (-s))‖
            _ ≤ ∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
                  (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
                sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
                  (g : SobolevFreqSpace K (-s))‖ :=
                norm_tsum_le_tsum_norm (hsum_fine_norm l j)
            _ ≤ ∑' k : ℕ, (‖sobolevDualityPairing (f : SobolevFreqSpace K s)
                  (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2 +
                ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
                  (g : SobolevFreqSpace K (-s))‖ ^ 2) / 2 := by
                refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum_fine_norm l j)
                  (((hsum_fine_f l j).add (hsum_fine_g l j)).div_const 2)
                rw [norm_mul]
                linarith [two_mul_le_add_sq
                  ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
                    (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖
                  ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
                    (g : SobolevFreqSpace K (-s))‖]
            _ = ((∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
                  (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) +
                (∑' k : ℕ, ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
                  (g : SobolevFreqSpace K (-s))‖ ^ 2)) / 2 := by
                rw [tsum_div_const, (hsum_fine_f l j).tsum_add (hsum_fine_g l j)]
      _ = ((∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
            ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
              (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) +
          (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
            ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
              (g : SobolevFreqSpace K (-s))‖ ^ 2)) / 2 := by
          have h_each_l (l : Fin L) :
              (∑' j : ℕ,
                ((∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
                    (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) +
                  (∑' k : ℕ, ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
                    (g : SobolevFreqSpace K (-s))‖ ^ 2)) / 2) =
              ((∑' j : ℕ, ∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
                  (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) +
                (∑' j : ℕ, ∑' k : ℕ, ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
                  (g : SobolevFreqSpace K (-s))‖ ^ 2)) / 2 := by
            rw [tsum_div_const, (hsum_fine_j_f l).tsum_add (hsum_fine_j_g l)]
          simp_rw [h_each_l, ← Finset.sum_div, Finset.sum_add_distrib]
  have htot_f :
      (∑' k : ℕ, ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
        (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k)‖ ^ 2) +
      (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
        ‖sobolevDualityPairing (f : SobolevFreqSpace K s)
          (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)‖ ^ 2) ≤
      B₂ * ‖(f : SobolevFreqSpace K s)‖ ^ 2 := by
    have h := hf.2.2.2
    rw [norm_reducingSubspaceDual] at h
    convert h using 2
    · exact tsum_congr fun k ↦ coarse_pairing_right_norm_sq_eq hζ hπ ψtilde₀ f k
    · exact Finset.sum_congr rfl fun l _ ↦ tsum_congr fun j ↦ tsum_congr fun k ↦
        fine_pairing_right_norm_sq_eq hζ hπ (Ψtilde l) f j k
  have htot_g :
      (∑' k : ℕ, ‖sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
        (g : SobolevFreqSpace K (-s))‖ ^ 2) +
      (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
        ‖sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
          (g : SobolevFreqSpace K (-s))‖ ^ 2) ≤
      B₁ * ‖(g : SobolevFreqSpace K (-s))‖ ^ 2 := by
    have h := hg.2.2.2
    rw [norm_reducingSubspaceDualNeg] at h
    convert h using 2
    · exact tsum_congr fun k ↦ coarse_pairing_left_norm_sq_eq hζ hπ ψ₀ g k
    · exact Finset.sum_congr rfl fun l _ ↦ tsum_congr fun j ↦ tsum_congr fun k ↦
        fine_pairing_left_norm_sq_eq hζ hπ (Ψ l) g j k
  calc ‖biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f g‖
    _ ≤ ‖∑' k : ℕ, sobolevDualityPairing (f : SobolevFreqSpace K s)
          (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
        sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
          (g : SobolevFreqSpace K (-s))‖ +
        ‖∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          sobolevDualityPairing (f : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (g : SobolevFreqSpace K (-s))‖ := norm_add_le _ _
    _ ≤ (B₂ * ‖(f : SobolevFreqSpace K s)‖ ^ 2 + B₁ * ‖(g : SobolevFreqSpace K (-s))‖ ^ 2) / 2 := by
        linarith

lemma biframeSynthesisSum_bilinear_norm_le {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {ψ₀ : SobolevFreqSpace K s} {ψtilde₀ : SobolevFreqSpace K (-s)}
    {L : ℕ} {Ψ : Fin L → SobolevFreqSpace K s} {Ψtilde : Fin L → SobolevFreqSpace K (-s)}
    {Ω : Set K} {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂)
    (f : reducingSubspace K s Ω) (g : reducingSubspace K (-s) Ω) :
    ‖biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f g‖ ≤
      ((B₁ + B₂) / 2) * ‖(f : SobolevFreqSpace K s)‖ * ‖(g : SobolevFreqSpace K (-s))‖ := by
  have hsmul_left (α : ℂ) (u : reducingSubspace K s Ω) (v : reducingSubspace K (-s) Ω) :
      biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (α • u) v =
        α * biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u v := by
    have h1 := biframeSynthesisSum_summable_and_quad_le hζ hπ hbess₁ hbess₂ u v
    simp only [biframeSynthesisSum, Submodule.coe_smul, sobolevDualityPairing_smul_left, mul_assoc]
    rw [tsum_mul_left, mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← (h1.2.2.1 l).tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [← (h1.2.1 l j).tsum_mul_left]
  have hsmul_right (β : ℂ) (u : reducingSubspace K s Ω) (v : reducingSubspace K (-s) Ω) :
      biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u (β • v) =
        star β * biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u v := by
    have h1 := biframeSynthesisSum_summable_and_quad_le hζ hπ hbess₁ hbess₂ u v
    simp only [biframeSynthesisSum, Submodule.coe_smul, sobolevDualityPairing_smul_right]
    have hterm_c :
        (fun k : ℕ ↦
          sobolevDualityPairing (u : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
          (star β * sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (v : SobolevFreqSpace K (-s)))) =
        fun k : ℕ ↦
          star β * (sobolevDualityPairing (u : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
          sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (v : SobolevFreqSpace K (-s))) := by ext k; ring
    rw [hterm_c, tsum_mul_left, mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← (h1.2.2.1 l).tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hterm_f :
        (fun k : ℕ ↦
          sobolevDualityPairing (u : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          (star β * sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (v : SobolevFreqSpace K (-s)))) =
        fun k : ℕ ↦
          star β * (sobolevDualityPairing (u : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (v : SobolevFreqSpace K (-s))) := by ext k; ring
    rw [hterm_f, ← (h1.2.1 l j).tsum_mul_left]
  by_cases hf0 : ‖(f : SobolevFreqSpace K s)‖ = 0
  · have hfeq : f = 0 := Subtype.ext (norm_eq_zero.mp hf0)
    subst hfeq
    have h0 := hsmul_left 0 0 g
    rw [zero_smul, zero_mul] at h0
    simp [h0]
  · by_cases hg0 : ‖(g : SobolevFreqSpace K (-s))‖ = 0
    · have hgeq : g = 0 := Subtype.ext (norm_eq_zero.mp hg0)
      subst hgeq
      have h0 := hsmul_right 0 f 0
      rw [zero_smul, star_zero, zero_mul] at h0
      simp [h0]
    · let u : reducingSubspace K s Ω := ((‖(f : SobolevFreqSpace K s)‖⁻¹ : ℝ) : ℂ) • f
      let v : reducingSubspace K (-s) Ω := ((‖(g : SobolevFreqSpace K (-s))‖⁻¹ : ℝ) : ℂ) • g
      have hu_norm : ‖(u : SobolevFreqSpace K s)‖ = 1 := by
        have hpos : 0 < ‖(f : SobolevFreqSpace K s)‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
        dsimp only [u]
        rw [Submodule.coe_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hf0]
      have hv_norm : ‖(v : SobolevFreqSpace K (-s))‖ = 1 := by
        have hpos : 0 < ‖(g : SobolevFreqSpace K (-s))‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
        dsimp only [v]
        rw [Submodule.coe_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hg0]
      have hscale :
          biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f g =
            ((‖(f : SobolevFreqSpace K s)‖ * ‖(g : SobolevFreqSpace K (-s))‖ : ℝ) : ℂ) *
              biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u v := by
        have h1 := hsmul_left ((‖(f : SobolevFreqSpace K s)‖⁻¹ : ℝ) : ℂ) f g
        have h2 := hsmul_right ((‖(g : SobolevFreqSpace K (-s))‖⁻¹ : ℝ) : ℂ) u g
        change biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u g = _ at h1
        change biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u v = _ at h2
        rw [h2, h1, Complex.star_def, Complex.conj_ofReal]
        push_cast
        have hne1 : ((‖(f : SobolevFreqSpace K s)‖ : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast hf0
        have hne2 : ((‖(g : SobolevFreqSpace K (-s))‖ : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast hg0
        field_simp [hne1, hne2]
      rw [hscale, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hquad := (biframeSynthesisSum_summable_and_quad_le hζ hπ hbess₁ hbess₂ u v).2.2.2
      rw [hu_norm, hv_norm, one_pow, mul_one, mul_one] at hquad
      have hquad' : ‖biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u v‖ ≤ (B₁ + B₂) / 2 := by
        linarith
      calc ‖(f : SobolevFreqSpace K s)‖ * ‖(g : SobolevFreqSpace K (-s))‖ *
            ‖biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u v‖
        _ ≤ ‖(f : SobolevFreqSpace K s)‖ * ‖(g : SobolevFreqSpace K (-s))‖ * ((B₁ + B₂) / 2) :=
            mul_le_mul_of_nonneg_left hquad' (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ((B₁ + B₂) / 2) * ‖(f : SobolevFreqSpace K s)‖ * ‖(g : SobolevFreqSpace K (-s))‖ := by
            ring

lemma biframeSynthesisSum_sub_norm_le {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {ψ₀ : SobolevFreqSpace K s} {ψtilde₀ : SobolevFreqSpace K (-s)}
    {L : ℕ} {Ψ : Fin L → SobolevFreqSpace K s} {Ψtilde : Fin L → SobolevFreqSpace K (-s)}
    {Ω : Set K} {B₁ B₂ : ℝ}
    (hbess₁ : IsNonhomogWaveletBessel hζ hπ s ψ₀ Ψ (reducingSubspace K s Ω) B₁)
    (hbess₂ : IsNonhomogWaveletBessel hζ hπ (-s) ψtilde₀ Ψtilde (reducingSubspace K (-s) Ω) B₂)
    (f f' : reducingSubspace K s Ω) (g g' : reducingSubspace K (-s) Ω) :
    ‖biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f g -
      biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f' g'‖ ≤
      ((B₁ + B₂) / 2) *
        (‖(f : SobolevFreqSpace K s) - (f' : SobolevFreqSpace K s)‖ *
            ‖(g : SobolevFreqSpace K (-s))‖ +
          ‖(f' : SobolevFreqSpace K s)‖ *
            ‖(g : SobolevFreqSpace K (-s)) - (g' : SobolevFreqSpace K (-s))‖) := by
  have hadd_left (u₁ u₂ : reducingSubspace K s Ω) (v : reducingSubspace K (-s) Ω) :
      biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (u₁ + u₂) v =
        biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u₁ v +
          biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u₂ v := by
    have h1 := biframeSynthesisSum_summable_and_quad_le hζ hπ hbess₁ hbess₂ u₁ v
    have h2 := biframeSynthesisSum_summable_and_quad_le hζ hπ hbess₁ hbess₂ u₂ v
    simp only [biframeSynthesisSum, Submodule.coe_add, sobolevDualityPairing_add_left]
    have hcoarse_add :
        (∑' k : ℕ,
          (sobolevDualityPairing (u₁ : SobolevFreqSpace K s)
              (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) +
            sobolevDualityPairing (u₂ : SobolevFreqSpace K s)
              (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k)) *
          sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (v : SobolevFreqSpace K (-s))) =
        (∑' k : ℕ,
          sobolevDualityPairing (u₁ : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
          sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (v : SobolevFreqSpace K (-s))) +
        (∑' k : ℕ,
          sobolevDualityPairing (u₂ : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
          sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (v : SobolevFreqSpace K (-s))) := by
      simp_rw [add_mul]
      exact h1.1.tsum_add h2.1
    rw [hcoarse_add]
    have hfine_add :
        (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          (sobolevDualityPairing (u₁ : SobolevFreqSpace K s)
              (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) +
            sobolevDualityPairing (u₂ : SobolevFreqSpace K s)
              (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k)) *
          sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (v : SobolevFreqSpace K (-s))) =
        (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          sobolevDualityPairing (u₁ : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (v : SobolevFreqSpace K (-s))) +
        (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          sobolevDualityPairing (u₂ : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (v : SobolevFreqSpace K (-s))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← (h1.2.2.1 l).tsum_add (h2.2.2.1 l)]
      refine tsum_congr fun j ↦ ?_
      simp_rw [add_mul]
      exact (h1.2.1 l j).tsum_add (h2.2.1 l j)
    rw [hfine_add]; ring
  have hadd_right (u : reducingSubspace K s Ω) (v₁ v₂ : reducingSubspace K (-s) Ω) :
      biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u (v₁ + v₂) =
        biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u v₁ +
          biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde u v₂ := by
    have h1 := biframeSynthesisSum_summable_and_quad_le hζ hπ hbess₁ hbess₂ u v₁
    have h2 := biframeSynthesisSum_summable_and_quad_le hζ hπ hbess₁ hbess₂ u v₂
    simp only [biframeSynthesisSum, Submodule.coe_add, sobolevDualityPairing_add_right]
    have hcoarse_add :
        (∑' k : ℕ,
          sobolevDualityPairing (u : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
          (sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
              (v₁ : SobolevFreqSpace K (-s)) +
            sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
              (v₂ : SobolevFreqSpace K (-s)))) =
        (∑' k : ℕ,
          sobolevDualityPairing (u : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
          sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (v₁ : SobolevFreqSpace K (-s))) +
        (∑' k : ℕ,
          sobolevDualityPairing (u : SobolevFreqSpace K s)
            (nonhomogCoarseAtomFreq hζ hπ (-s) ψtilde₀ k) *
          sobolevDualityPairing (nonhomogCoarseAtomFreq hζ hπ s ψ₀ k)
            (v₂ : SobolevFreqSpace K (-s))) := by
      simp_rw [mul_add]
      exact h1.1.tsum_add h2.1
    rw [hcoarse_add]
    have hfine_add :
        (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          sobolevDualityPairing (u : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          (sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
              (v₁ : SobolevFreqSpace K (-s)) +
            sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
              (v₂ : SobolevFreqSpace K (-s)))) =
        (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          sobolevDualityPairing (u : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (v₁ : SobolevFreqSpace K (-s))) +
        (∑ l : Fin L, ∑' j : ℕ, ∑' k : ℕ,
          sobolevDualityPairing (u : SobolevFreqSpace K s)
            (nonhomogFineAtomFreq hζ hπ (-s) (Ψtilde l) j k) *
          sobolevDualityPairing (nonhomogFineAtomFreq hζ hπ s (Ψ l) j k)
            (v₂ : SobolevFreqSpace K (-s))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← (h1.2.2.1 l).tsum_add (h2.2.2.1 l)]
      refine tsum_congr fun j ↦ ?_
      simp_rw [mul_add]
      exact (h1.2.1 l j).tsum_add (h2.2.1 l j)
    rw [hfine_add]; ring
  have hsplit :
      biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f g -
        biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f' g' =
      biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (f - f') g +
        biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f' (g - g') := by
    have hf_eq : f = (f - f') + f' := (sub_add_cancel f f').symm
    have hg_eq : g = (g - g') + g' := (sub_add_cancel g g').symm
    have hstep1 : biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f g =
        biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (f - f') g +
          biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f' g := by
      rw [← hadd_left (f - f') f' g, sub_add_cancel]
    have hstep2 : biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f' g =
        biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f' (g - g') +
          biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f' g' := by
      rw [← hadd_right f' (g - g') g', sub_add_cancel]
    rw [hstep1, hstep2]; ring
  rw [hsplit]
  calc ‖biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (f - f') g +
        biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f' (g - g')‖
    _ ≤ ‖biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (f - f') g‖ +
        ‖biframeSynthesisSum hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde f' (g - g')‖ := norm_add_le _ _
    _ ≤ ((B₁ + B₂) / 2) * ‖((f - f' : reducingSubspace K s Ω) : SobolevFreqSpace K s)‖ *
          ‖(g : SobolevFreqSpace K (-s))‖ +
        ((B₁ + B₂) / 2) * ‖(f' : SobolevFreqSpace K s)‖ *
          ‖((g - g' : reducingSubspace K (-s) Ω) : SobolevFreqSpace K (-s))‖ :=
        add_le_add (biframeSynthesisSum_bilinear_norm_le hζ hπ hbess₁ hbess₂ (f - f') g)
          (biframeSynthesisSum_bilinear_norm_le hζ hπ hbess₁ hbess₂ f' (g - g'))
    _ = ((B₁ + B₂) / 2) *
          (‖(f : SobolevFreqSpace K s) - (f' : SobolevFreqSpace K s)‖ *
              ‖(g : SobolevFreqSpace K (-s))‖ +
            ‖(f' : SobolevFreqSpace K s)‖ *
              ‖(g : SobolevFreqSpace K (-s)) - (g' : SobolevFreqSpace K (-s))‖) := by
        simp only [Submodule.coe_sub]; ring

omit [CharP K p] in
lemma sobolevDualityPairing_sub_norm_le {s : ℝ}
    (f f' : SobolevFreqSpace K s) (g g' : SobolevFreqSpace K (-s)) :
    ‖sobolevDualityPairing f g - sobolevDualityPairing f' g'‖ ≤
      ‖f - f'‖ * ‖g‖ + ‖f'‖ * ‖g - g'‖ := by
  have hsplit :
      sobolevDualityPairing f g - sobolevDualityPairing f' g' =
        sobolevDualityPairing (f - f') g + sobolevDualityPairing f' (g - g') := by
    have hf_eq : f = (f - f') + f' := (sub_add_cancel f f').symm
    have hg_eq : g = (g - g') + g' := (sub_add_cancel g g').symm
    have hstep1 : sobolevDualityPairing f g =
        sobolevDualityPairing (f - f') g + sobolevDualityPairing f' g := by
      rw [← sobolevDualityPairing_add_left (f - f') f' g, sub_add_cancel]
    have hstep2 : sobolevDualityPairing f' g =
        sobolevDualityPairing f' (g - g') + sobolevDualityPairing f' g' := by
      rw [← sobolevDualityPairing_add_right f' (g - g') g', sub_add_cancel]
    rw [hstep1, hstep2]; ring
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_sobolevDualityPairing_le (f - f') g)
      (norm_sobolevDualityPairing_le f' (g - g')))

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma exists_valuationBall_neg_of_mem {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π) (ω : K) :
    ∃ R : ℕ, ω ∈ valuationBall K (-(R : ℤ)) := by
  have hq_gt : (1 : ℝ) < (p ^ c : ℝ) := by
    exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (normalizedAbsoluteValue K ω : ℝ) hq_gt
  refine ⟨R, ?_⟩
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, hζ.1]
  have hle : (normalizedAbsoluteValue K ω : ℝ) ≤ (p ^ c : ℝ) ^ R := hR.le
  have hle_nn : normalizedAbsoluteValue K ω ≤ (p ^ c : ℚ≥0) ^ R := by exact_mod_cast hle
  simpa [zpow_neg, zpow_natCast] using hle_nn

omit [CharP K p] in
lemma exists_tendsto_bdd_truncation_reducingSubspace {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} {Ω : Set K} (hΩ : MeasurableSet Ω) (f : reducingSubspace K s Ω) :
    ∃ (f_seq : ℕ → reducingSubspace K s Ω) (φ_seq : ℕ → K → ℂ),
      Tendsto (fun R ↦ (f_seq R : SobolevFreqSpace K s)) atTop
        (𝓝 (f : SobolevFreqSpace K s)) ∧
      (∀ R : ℕ, ((f_seq R : SobolevFreqSpace K s) : K → ℂ) =ᵐ[localAddHaar K] φ_seq R) ∧
      (∀ R : ℕ, Measurable (φ_seq R)) ∧
      (∀ (R : ℕ) (ω : K), ω ∉ Ω → φ_seq R ω = 0) ∧
      (∀ (R : ℕ) (ω : K), ω ∉ valuationBall K (-(R : ℤ)) → φ_seq R ω = 0) ∧
      (∀ (R : ℕ) (ω : K), ‖φ_seq R ω‖ ≤ (R : ℝ)) := by
  have hf_meas : Measurable ((f : SobolevFreqSpace K s) : K → ℂ) :=
    (Lp.stronglyMeasurable (f : SobolevFreqSpace K s)).measurable
  let E (R : ℕ) : Set K :=
    Ω ∩ valuationBall K (-(R : ℤ)) ∩
      {ω : K | ‖((f : SobolevFreqSpace K s) : K → ℂ) ω‖ ≤ (R : ℝ)}
  have hE_meas (R : ℕ) : MeasurableSet (E R) := by
    have hball : MeasurableSet (valuationBall K (-(R : ℤ))) := by
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ))]
      exact (Valuation.isOpen_integer.smul₀ (π ^ (-(R : ℤ))).ne_zero).measurableSet
    exact (hΩ.inter hball).inter (measurableSet_le hf_meas.norm measurable_const)
  let φ_seq (R : ℕ) : K → ℂ := (E R).indicator ((f : SobolevFreqSpace K s) : K → ℂ)
  have hφ_meas (R : ℕ) : Measurable (φ_seq R) := hf_meas.indicator (hE_meas R)
  have hφ_memLp (R : ℕ) : MemLp (φ_seq R) 2 (sobolevFreqMeasure K s) :=
    (Lp.memLp (f : SobolevFreqSpace K s)).indicator (hE_meas R).nullMeasurableSet
  let f_seq (R : ℕ) : reducingSubspace K s Ω :=
    ⟨(hφ_memLp R).toLp (φ_seq R), mem_reducingSubspace_iff.mpr
      (((haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
        (MemLp.coeFn_toLp (hφ_memLp R))).mono fun ω hω hnot ↦ by
          rw [hω]; exact Set.indicator_of_notMem
            (fun hmem : ω ∈ E R ↦ hnot hmem.1.1) _)⟩
  refine ⟨f_seq, φ_seq, ?_,
    fun R ↦ (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
      (MemLp.coeFn_toLp (hφ_memLp R)),
    hφ_meas,
    fun R ω hnot ↦ Set.indicator_of_notMem (fun hmem : ω ∈ E R ↦ hnot hmem.1.1) _,
    fun R ω hnot ↦ Set.indicator_of_notMem (fun hmem : ω ∈ E R ↦ hnot hmem.1.2) _,
    fun R ω ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tendsto :
        Tendsto (fun R : ℕ ↦ ‖(f_seq R : SobolevFreqSpace K s) - (f : SobolevFreqSpace K s)‖ ^ 2)
          atTop (𝓝 0) := by
      have hdom : Integrable (fun ω : K ↦ ‖((f : SobolevFreqSpace K s) : K → ℂ) ω‖ ^ 2 *
          sobolevWeight K s ω) (localAddHaar K) :=
        integrable_sq_mul_sobolevWeight (f : SobolevFreqSpace K s)
      have hnorm_eq (R : ℕ) :
          ‖(f_seq R : SobolevFreqSpace K s) - (f : SobolevFreqSpace K s)‖ ^ 2 =
          ∫ ω, ‖((f_seq R : SobolevFreqSpace K s) : K → ℂ) ω -
            ((f : SobolevFreqSpace K s) : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω
            ∂(localAddHaar K) := by
        rw [sobolevFreqSpace_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
          (Lp.coeFn_sub (f_seq R : SobolevFreqSpace K s) (f : SobolevFreqSpace K s))] with ω hω
        rw [hω, Pi.sub_apply]
      simp_rw [hnorm_eq]
      rw [← integral_zero K ℝ]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω : K ↦ ‖((f : SobolevFreqSpace K s) : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω)
        (Filter.Eventually.of_forall fun R ↦ ?_)
        (Filter.Eventually.of_forall fun R ↦ ?_) hdom ?_
      · have hae_R := (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
          (MemLp.coeFn_toLp (hφ_memLp R))
        have hmeas_R : AEStronglyMeasurable
            (fun ω : K ↦ ‖φ_seq R ω - ((f : SobolevFreqSpace K s) : K → ℂ) ω‖ ^ 2 *
              sobolevWeight K s ω) (localAddHaar K) :=
          (((hφ_meas R).sub hf_meas).norm.pow_const 2 |>.mul
            (sobolevWeight_measurable s)).aestronglyMeasurable
        refine hmeas_R.congr (hae_R.mono fun ω hω ↦ ?_)
        dsimp only [f_seq]
        rw [← hω]
      · filter_upwards [(haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
          (MemLp.coeFn_toLp (hφ_memLp R))] with ω hω
        change ‖‖((f_seq R : SobolevFreqSpace K s) : K → ℂ) ω -
          ((f : SobolevFreqSpace K s) : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω‖ ≤ _
        rw [hω, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sobolevWeight_pos s ω).le)]
        refine mul_le_mul_of_nonneg_right ?_ (sobolevWeight_pos s ω).le
        by_cases hmem : ω ∈ E R
        · simp [φ_seq, Set.indicator_of_mem hmem]
        · simp [φ_seq, Set.indicator_of_notMem hmem]
      · have hae_all : ∀ᵐ ω ∂(localAddHaar K),
            ∀ R : ℕ, ((f_seq R : SobolevFreqSpace K s) : K → ℂ) ω = φ_seq R ω :=
          ae_all_iff.mpr fun R ↦ (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
            (MemLp.coeFn_toLp (hφ_memLp R))
        filter_upwards [hae_all, mem_reducingSubspace_iff.mp f.2] with ω hω_seq hω_sub
        refine tendsto_const_nhds.congr' ?_
        by_cases hωΩ : ω ∈ Ω
        · obtain ⟨R₁, hR₁⟩ := exists_valuationBall_neg_of_mem hζ hπ ω
          obtain ⟨R₂, hR₂⟩ := exists_nat_ge ‖((f : SobolevFreqSpace K s) : K → ℂ) ω‖
          refine (Filter.eventually_ge_atTop (max R₁ R₂)).mono fun R hR ↦ ?_
          have hmem_ball : ω ∈ valuationBall K (-(R : ℤ)) := by
            rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg] at hR₁ ⊢
            have hcard1 : (1 : ℚ≥0) ≤ Nat.card 𝓀[K] := by
              rw [hζ.1]; exact_mod_cast one_le_pow₀ (Fact.out : p.Prime).one_lt.le
            have hexp : (R₁ : ℤ) ≤ (R : ℤ) := by
              exact_mod_cast (le_max_left R₁ R₂).trans hR
            exact hR₁.trans (zpow_le_zpow_right₀ hcard1 hexp)
          have hmem_norm : ‖((f : SobolevFreqSpace K s) : K → ℂ) ω‖ ≤ (R : ℝ) :=
            hR₂.trans (Nat.cast_le.mpr ((le_max_right R₁ R₂).trans hR))
          have hmem_E : ω ∈ E R := ⟨⟨hωΩ, hmem_ball⟩, hmem_norm⟩
          dsimp only
          rw [hω_seq R]
          simp [φ_seq, Set.indicator_of_mem hmem_E]
        · refine Filter.Eventually.of_forall fun R ↦ ?_
          dsimp only
          rw [hω_seq R, hω_sub hωΩ]
          simp [φ_seq, Set.indicator_of_notMem (fun hmem : ω ∈ E R ↦ hωΩ hmem.1.1)]
    have hsqrt :
        Tendsto (fun R : ℕ ↦
            Real.sqrt (‖(f_seq R : SobolevFreqSpace K s) - (f : SobolevFreqSpace K s)‖ ^ 2))
          atTop (𝓝 (Real.sqrt 0)) :=
      (Continuous.tendsto Real.continuous_sqrt 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun R ↦ Real.sqrt_sq (norm_nonneg _)
  · by_cases hmem : ω ∈ E R
    · simp only [φ_seq, Set.indicator_of_mem hmem]
      exact hmem.2
    · simp [φ_seq, Set.indicator_of_notMem hmem]

end BiframeSynthesis

end Papers.arxiv_2110_11243
