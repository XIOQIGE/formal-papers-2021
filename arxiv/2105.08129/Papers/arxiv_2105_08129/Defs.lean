module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Solomyak, "Fourier decay for
   homogeneous self-affine measures", arXiv:2105.08129, https://arxiv.org/abs/2105.08129, DOI:
   https://doi.org/10.4171/jfg/119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg

/-!
# Rajchman Measures and Power Fourier Decay Classes

This module develops the foundational harmonic-analytic definitions and properties for finite
Borel measures on `EuclideanSpace ℝ (Fin d)` used in `arXiv:2105.08129`:

1. **Rajchman measures** (`IsRajchman`): Borel measures whose Fourier transform
   `MeasureTheory.fourierMeasure μ ξ` vanishes as `‖ξ‖ → ∞`, together with the Riemann–Lebesgue
   corollary `isRajchman_of_absolutelyContinuous` for finite measures absolutely continuous with
   respect to Lebesgue measure.
2. **Power Fourier decay classes** $\mathscr{D}_d(\alpha)$ (`powerFourierDecayWith`) and
   $\mathscr{D}_d = \bigcup_{\alpha > 0} \mathscr{D}_d(\alpha)$ (`powerFourierDecay`): antitonicity
   in the exponent, inclusion in Rajchman measures, bridges between Euclidean and sup-norm decay
   bounds, invariance under translations and invertible linear transformations, and additivity of
   decay exponents under binary and nonempty iterated convolution.
3. **Smooth Radon–Nikodym densities** (`exists_contDiff_density_of_mem_powerFourierDecayWith`):
   every measure $\mu \in \mathscr{D}_d(\beta)$ with $\beta > d + k$ is absolutely continuous with
   respect to Lebesgue measure and admits a nonnegative $C^k(\mathbb{R}^d)$ Radon–Nikodym density
   via Fourier inversion.

## Main declarations

* `Papers.arxiv_2105_08129.IsRajchman`, `Papers.arxiv_2105_08129.isRajchman_def`,
  `Papers.arxiv_2105_08129.isRajchman_iff`,
  `Papers.arxiv_2105_08129.isRajchman_iff_norm_tendsto_zero`,
  `Papers.arxiv_2105_08129.isRajchman_of_absolutelyContinuous`
* `Papers.arxiv_2105_08129.powerFourierDecayWith`,
  `Papers.arxiv_2105_08129.powerFourierDecay`,
  `Papers.arxiv_2105_08129.mem_powerFourierDecayWith_iff`,
  `Papers.arxiv_2105_08129.mem_powerFourierDecay_iff`,
  `Papers.arxiv_2105_08129.powerFourierDecayWith_anti`,
  `Papers.arxiv_2105_08129.IsRajchman.of_mem_powerFourierDecayWith`,
  `Papers.arxiv_2105_08129.IsRajchman.of_mem_powerFourierDecay`,
  `Papers.arxiv_2105_08129.mem_powerFourierDecayWith_of_supNorm_bound`,
  `Papers.arxiv_2105_08129.exists_norm_bound_of_mem_powerFourierDecayWith`,
  `Papers.arxiv_2105_08129.mem_powerFourierDecayWith_map_add_const`,
  `Papers.arxiv_2105_08129.mem_powerFourierDecayWith_map_continuousLinearEquiv`,
  `Papers.arxiv_2105_08129.mem_powerFourierDecayWith_conv`,
  `Papers.arxiv_2105_08129.mem_powerFourierDecayWith_nonempty_foldr_conv`
* `Papers.arxiv_2105_08129.exists_contDiff_density_of_mem_powerFourierDecayWith`

## Source correspondence

Read against `SAF13.tex` (`arXiv:2105.08129`):
* §1 lines 221–231 (Rajchman measures and Riemann–Lebesgue property): `IsRajchman`,
  `isRajchman_of_absolutelyContinuous`.
* §1 lines 234–240 (Definition 1.1, power Fourier decay classes $\mathscr{D}_d(\alpha)$ and
  $\mathscr{D}_d$): `powerFourierDecayWith`, `powerFourierDecay`, and associated invariance and
  convolution lemmas.
* §1.2 line 357 ($C^k(\mathbb{R}^d)$ Fourier inversion regularity from
  $\mu \in \mathscr{D}_d(\beta)$ for $\beta > d + k$):
  `exists_contDiff_density_of_mem_powerFourierDecayWith`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_08129

open Asymptotics Bornology Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Topology

/-! ### Rajchman measures -/

section Rajchman

variable {d : ℕ}

/-- A Borel measure `μ` on `EuclideanSpace ℝ (Fin d)` is *Rajchman* if its Fourier transform
`fourierMeasure μ ξ` tends to `0` along the cobounded filter as `‖ξ‖ → ∞`. -/
@[expose] def IsRajchman (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  Filter.Tendsto (fourierMeasure μ) (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (nhds 0)

lemma isRajchman_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsRajchman μ =
      Filter.Tendsto (fourierMeasure μ)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (nhds 0) := rfl

@[simp] lemma isRajchman_iff {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsRajchman μ ↔
      Filter.Tendsto (fourierMeasure μ)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (nhds 0) := Iff.rfl

/-- A measure is Rajchman if and only if the norm of its Fourier transform tends to `0` along the
cobounded filter. -/
lemma isRajchman_iff_norm_tendsto_zero {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsRajchman μ ↔
      Filter.Tendsto (fun ξ ↦ ‖fourierMeasure μ ξ‖)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (nhds 0) := by
  rw [isRajchman_iff, tendsto_zero_iff_norm_tendsto_zero]

/-- Every finite Borel measure on `EuclideanSpace ℝ (Fin d)` that is absolutely continuous with
respect to Lebesgue measure is Rajchman, by the Riemann–Lebesgue lemma. -/
theorem isRajchman_of_absolutelyContinuous {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (h : μ ≪ volume) : IsRajchman μ := by
  rw [isRajchman_iff, Metric.cobounded_eq_cocompact]
  have hμ : volume.withDensity (μ.rnDeriv volume) = μ :=
    Measure.withDensity_rnDeriv_eq μ volume h
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ((μ.rnDeriv volume x).toReal : ℂ)
  have heq : fourierMeasure μ = fun ξ ↦ ∫ x, Real.fourierChar (-⟪x, ξ⟫_ℝ) • f x := by
    ext ξ
    rw [fourierMeasure_def]
    conv_lhs => rw [← hμ]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ volume)
      (Measure.rnDeriv_lt_top μ volume) (expChar ξ)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]
    rw [Complex.real_smul, Circle.smul_def, smul_eq_mul, mul_comm, Real.fourierChar_apply,
      expChar_def, real_inner_comm]
    congr 2
    push_cast
    ring
  rw [heq]
  exact tendsto_integral_exp_inner_smul_cocompact f

end Rajchman

/-! ### Power Fourier decay classes $\mathscr{D}_d(\alpha)$ and $\mathscr{D}_d$ -/

section PowerFourierDecay

/-- The class $\mathscr{D}_d(\alpha)$ of finite Borel measures `ν` on `EuclideanSpace ℝ (Fin d)`
with exponent `α > 0` whose Fourier transform satisfies `fourierMeasure ν t = O(‖t‖ ^ (-α))` as
`‖t‖ → ∞`. -/
@[expose] def powerFourierDecayWith (d : ℕ) (α : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {ν | 0 < α ∧ IsFiniteMeasure ν ∧
    (fun t ↦ fourierMeasure ν t) =O[Bornology.cobounded (EuclideanSpace ℝ (Fin d))]
      (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ (-α))}

lemma powerFourierDecayWith_def (d : ℕ) (α : ℝ) :
    powerFourierDecayWith d α =
      {ν | 0 < α ∧ IsFiniteMeasure ν ∧
        (fun t ↦ fourierMeasure ν t) =O[Bornology.cobounded (EuclideanSpace ℝ (Fin d))]
          (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ (-α))} := rfl

/-- The class $\mathscr{D}_d = \bigcup_{\alpha > 0} \mathscr{D}_d(\alpha)$ of finite Borel measures
on `EuclideanSpace ℝ (Fin d)` having power Fourier decay at infinity. -/
@[expose] def powerFourierDecay (d : ℕ) : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  ⋃ (α : ℝ) (_ : 0 < α), powerFourierDecayWith d α

lemma powerFourierDecay_def (d : ℕ) :
    powerFourierDecay d = ⋃ (α : ℝ) (_ : 0 < α), powerFourierDecayWith d α := rfl

lemma mem_powerFourierDecayWith_iff {d : ℕ} {α : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} :
    ν ∈ powerFourierDecayWith d α ↔
      0 < α ∧ IsFiniteMeasure ν ∧
        (fun t ↦ fourierMeasure ν t) =O[Bornology.cobounded (EuclideanSpace ℝ (Fin d))]
          (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ (-α)) := Iff.rfl

lemma mem_powerFourierDecay_iff {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} :
    ν ∈ powerFourierDecay d ↔ ∃ α > 0, ν ∈ powerFourierDecayWith d α := by
  simp only [powerFourierDecay_def, mem_iUnion, exists_prop]

/-- The power Fourier decay classes are antitone in the positive exponent: for `0 < α ≤ β`, every
measure in `powerFourierDecayWith d β` also belongs to `powerFourierDecayWith d α`. -/
theorem powerFourierDecayWith_anti {d : ℕ} {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    powerFourierDecayWith d β ⊆ powerFourierDecayWith d α := by
  intro ν hν
  obtain ⟨_, hfin, hO⟩ := mem_powerFourierDecayWith_iff.mp hν
  refine mem_powerFourierDecayWith_iff.mpr ⟨hα, hfin, hO.trans ?_⟩
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with t ht
  have ht0 : 0 ≤ ‖t‖ := norm_nonneg t
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), Real.norm_of_nonneg (Real.rpow_nonneg ht0 _),
    one_mul]
  exact Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hαβ)

/-- Every measure in `powerFourierDecayWith d α` is a Rajchman measure. -/
theorem IsRajchman.of_mem_powerFourierDecayWith {d : ℕ} {α : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν ∈ powerFourierDecayWith d α) :
    IsRajchman ν := by
  obtain ⟨hα, _, hO⟩ := mem_powerFourierDecayWith_iff.mp hν
  rw [isRajchman_iff]
  exact hO.trans_tendsto ((tendsto_rpow_neg_atTop hα).comp tendsto_norm_cobounded_atTop)

/-- Every measure with power Fourier decay is a Rajchman measure. -/
theorem IsRajchman.of_mem_powerFourierDecay {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν ∈ powerFourierDecay d) :
    IsRajchman ν := by
  obtain ⟨α, _, hα⟩ := mem_powerFourierDecay_iff.mp hν
  exact .of_mem_powerFourierDecayWith hα

private lemma euclideanNorm_le_sqrt_mul_supNorm {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ≤ Real.sqrt d * ‖ξ.ofLp‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖ξ i‖ ^ 2 ≤ (d : ℝ) * ‖ξ.ofLp‖ ^ 2 := by
    calc ∑ i : Fin d, ‖ξ i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖ξ.ofLp‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ.ofLp i) 2
      _ = (d : ℝ) * ‖ξ.ofLp‖ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖ξ i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * ‖ξ.ofLp‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * Real.sqrt (‖ξ.ofLp‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * ‖ξ.ofLp‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- In positive dimension, a power decay bound outside a sup-norm ball implies membership in
`powerFourierDecayWith d α`. -/
theorem mem_powerFourierDecayWith_of_supNorm_bound {d : ℕ} [NeZero d] {α C R : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hα : 0 < α) (hR : 0 < R)
    (h : ∀ ξ : EuclideanSpace ℝ (Fin d), R ≤ ‖ξ.ofLp‖ →
      ‖fourierMeasure ν ξ‖ ≤ C * ‖ξ.ofLp‖ ^ (-α)) :
    ν ∈ powerFourierDecayWith d α := by
  refine mem_powerFourierDecayWith_iff.mpr ⟨hα, inferInstance, ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let ξ₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ R
  have hξ₀_norm : ‖ξ₀.ofLp‖ = R := by
    refine le_antisymm ?_ ?_
    · refine pi_norm_le_iff_of_nonneg hR.le |>.mpr fun i ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [ξ₀, abs_of_pos hR]
      · simp [ξ₀, hi, hR.le]
    · have := norm_le_pi_norm ξ₀.ofLp i₀
      simpa [ξ₀, abs_of_pos hR] using this
  have hC_nonneg : 0 ≤ C := by
    have h0 := (norm_nonneg _).trans (h ξ₀ hξ₀_norm.ge)
    rw [hξ₀_norm] at h0
    exact nonneg_of_mul_nonneg_left h0 (Real.rpow_pos_of_pos hR (-α))
  refine isBigO_iff.mpr ⟨C * (Real.sqrt d) ^ α, ?_⟩
  filter_upwards [eventually_cobounded_le_norm (Real.sqrt d * R)] with ξ hξ
  have hsup_ge : R ≤ ‖ξ.ofLp‖ := by
    have := hξ.trans (euclideanNorm_le_sqrt_mul_supNorm ξ)
    exact (mul_le_mul_iff_right₀ hsqrt_pos).mp this
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (mul_pos hsqrt_pos hR) hξ
  have hdiv_pos : 0 < ‖ξ‖ / Real.sqrt d := div_pos hξ_pos hsqrt_pos
  have hdiv_le : ‖ξ‖ / Real.sqrt d ≤ ‖ξ.ofLp‖ :=
    (div_le_iff₀' hsqrt_pos).mpr (euclideanNorm_le_sqrt_mul_supNorm ξ)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _)]
  calc ‖fourierMeasure ν ξ‖
      ≤ C * ‖ξ.ofLp‖ ^ (-α) := h ξ hsup_ge
    _ ≤ C * (‖ξ‖ / Real.sqrt d) ^ (-α) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hdiv_pos hdiv_le (neg_nonpos.mpr hα.le)) hC_nonneg
    _ = C * (Real.sqrt d) ^ α * ‖ξ‖ ^ (-α) := by
        rw [Real.div_rpow hξ_pos.le hsqrt_pos.le (-α), div_eq_mul_inv,
          ← Real.rpow_neg hsqrt_pos.le, neg_neg]
        ring

/-- Every measure in `powerFourierDecayWith d α` satisfies a uniform explicit bound
`‖fourierMeasure ν ξ‖ ≤ C * ‖ξ‖ ^ (-α)` with `C > 0` across the entire exterior `1 ≤ ‖ξ‖`. -/
theorem exists_norm_bound_of_mem_powerFourierDecayWith {d : ℕ} {α : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν ∈ powerFourierDecayWith d α) :
    ∃ C > 0, ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖fourierMeasure ν ξ‖ ≤ C * ‖ξ‖ ^ (-α) := by
  obtain ⟨hα, _, hO⟩ := mem_powerFourierDecayWith_iff.mp hν
  obtain ⟨c, hc⟩ := isBigO_iff.mp hO
  obtain ⟨R₀, -, hR₀⟩ := (Filter.hasBasis_cobounded_norm.eventually_iff.mp hc)
  let R : ℝ := max R₀ 1
  let C : ℝ := max (max c (ν.real Set.univ * R ^ α)) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine ⟨C, hC_pos, fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ
  have hrpow_pos : 0 < ‖ξ‖ ^ (-α) := Real.rpow_pos_of_pos hξ_pos (-α)
  by_cases hξR : R ≤ ‖ξ‖
  · have hcξ := hR₀ ((le_max_left R₀ 1).trans hξR)
    rw [Real.norm_of_nonneg hrpow_pos.le] at hcξ
    have hcC : c ≤ C := (le_max_left c _).trans (le_max_left _ 1)
    exact hcξ.trans (mul_le_mul_of_nonneg_right hcC hrpow_pos.le)
  · push Not at hξR
    have hpow_le : ‖ξ‖ ^ α ≤ R ^ α :=
      Real.rpow_le_rpow hξ_pos.le hξR.le hα.le
    have h1_le : 1 ≤ R ^ α * ‖ξ‖ ^ (-α) := by
      calc (1 : ℝ) = ‖ξ‖ ^ α * ‖ξ‖ ^ (-α) := by
            rw [← Real.rpow_add hξ_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ R ^ α * ‖ξ‖ ^ (-α) := mul_le_mul_of_nonneg_right hpow_le hrpow_pos.le
    have hM_le : ν.real Set.univ * R ^ α ≤ C :=
      (le_max_right c _).trans (le_max_left _ 1)
    calc ‖fourierMeasure ν ξ‖
        ≤ ν.real Set.univ := norm_fourierMeasure_le ν ξ
      _ ≤ ν.real Set.univ * (R ^ α * ‖ξ‖ ^ (-α)) :=
          le_mul_of_one_le_right measureReal_nonneg h1_le
      _ = (ν.real Set.univ * R ^ α) * ‖ξ‖ ^ (-α) := by ring
      _ ≤ C * ‖ξ‖ ^ (-α) := mul_le_mul_of_nonneg_right hM_le hrpow_pos.le

/-- Translating a measure by `a` preserves membership in `powerFourierDecayWith d α`. -/
theorem mem_powerFourierDecayWith_map_add_const {d : ℕ} {α : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (a : EuclideanSpace ℝ (Fin d))
    (hν : ν ∈ powerFourierDecayWith d α) :
    ν.map (· + a) ∈ powerFourierDecayWith d α := by
  obtain ⟨hα, hfin, hO⟩ := mem_powerFourierDecayWith_iff.mp hν
  refine mem_powerFourierDecayWith_iff.mpr ⟨hα, inferInstance, ?_⟩
  obtain ⟨c, hc⟩ := isBigO_iff.mp hO
  refine isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [hc] with ξ hξ
  rwa [fourierMeasure_map_add_const, norm_mul, norm_expChar, one_mul]

/-- Pushing forward a measure under a continuous linear equivalence preserves membership in
`powerFourierDecayWith d α`. -/
theorem mem_powerFourierDecayWith_map_continuousLinearEquiv {d : ℕ} {α : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hν : ν ∈ powerFourierDecayWith d α) :
    ν.map L ∈ powerFourierDecayWith d α := by
  obtain ⟨hα, hfin, _⟩ := mem_powerFourierDecayWith_iff.mp hν
  obtain ⟨C, hC_pos, hbound⟩ := exists_norm_bound_of_mem_powerFourierDecayWith hν
  refine mem_powerFourierDecayWith_iff.mpr ⟨hα, inferInstance, ?_⟩
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
  let S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
  have hST : ∀ ξ, S (T ξ) = ξ := fun ξ ↦ by
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply]
  let M : ℝ := max ‖S‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine isBigO_iff.mpr ⟨C * M ^ α, ?_⟩
  filter_upwards [eventually_cobounded_le_norm M] with ξ hξ
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le hM_pos hξ
  have hξ_le : ‖ξ‖ ≤ M * ‖T ξ‖ := by
    calc ‖ξ‖ = ‖S (T ξ)‖ := by rw [hST ξ]
      _ ≤ ‖S‖ * ‖T ξ‖ := S.le_opNorm (T ξ)
      _ ≤ M * ‖T ξ‖ := mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _)
  have hdiv_le : ‖ξ‖ / M ≤ ‖T ξ‖ := (div_le_iff₀' hM_pos).mpr hξ_le
  have h1_le_T : 1 ≤ ‖T ξ‖ := ((one_le_div hM_pos).mpr hξ).trans hdiv_le
  have hmap : fourierMeasure (ν.map L) ξ = fourierMeasure ν (T ξ) :=
    fourierMeasure_map_continuousLinearMap ν
      (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ξ
  rw [hmap, Real.norm_of_nonneg (Real.rpow_nonneg hξ_pos.le _)]
  calc ‖fourierMeasure ν (T ξ)‖
      ≤ C * ‖T ξ‖ ^ (-α) := hbound (T ξ) h1_le_T
    _ ≤ C * (‖ξ‖ / M) ^ (-α) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (div_pos hξ_pos hM_pos) hdiv_le (neg_nonpos.mpr hα.le))
          hC_pos.le
    _ = C * M ^ α * ‖ξ‖ ^ (-α) := by
        rw [Real.div_rpow hξ_pos.le hM_pos.le (-α), div_eq_mul_inv,
          ← Real.rpow_neg hM_pos.le, neg_neg]
        ring

/-- Convolution of two measures with power Fourier decay adds their decay exponents. -/
theorem mem_powerFourierDecayWith_conv {d : ℕ} {α β : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ powerFourierDecayWith d α) (hν : ν ∈ powerFourierDecayWith d β) :
    μ ∗ ν ∈ powerFourierDecayWith d (α + β) := by
  obtain ⟨hα, hfinμ, hOμ⟩ := mem_powerFourierDecayWith_iff.mp hμ
  obtain ⟨hβ, hfinν, hOν⟩ := mem_powerFourierDecayWith_iff.mp hν
  refine mem_powerFourierDecayWith_iff.mpr ⟨add_pos hα hβ, inferInstance, ?_⟩
  refine (hOμ.mul hOν).congr'
    (Eventually.of_forall fun t ↦ (fourierMeasure_conv t).symm) ?_
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with t ht
  have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le zero_lt_one ht
  rw [← Real.rpow_add ht_pos, neg_add]

/-- Nonempty iterated convolution of `L.length` measures in `powerFourierDecayWith d α` belongs to
`powerFourierDecayWith d (L.length * α)`. -/
theorem mem_powerFourierDecayWith_nonempty_foldr_conv {d : ℕ} {α : ℝ}
    {L : List (Measure (EuclideanSpace ℝ (Fin d)))} (hL : L ≠ [])
    (hmem : ∀ μ ∈ L, μ ∈ powerFourierDecayWith d α) :
    L.foldr (· ∗ ·) (Measure.dirac 0) ∈ powerFourierDecayWith d ((L.length : ℝ) * α) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons μ tl ih =>
    rcases tl with _ | ⟨ν, tl'⟩
    · have hμ := hmem μ (List.mem_singleton_self μ)
      obtain ⟨_, hfin, _⟩ := mem_powerFourierDecayWith_iff.mp hμ
      have hconv : μ ∗ Measure.dirac 0 = μ := by
        refine Measure.ext_of_fourierMeasure (funext fun ξ ↦ ?_)
        rw [fourierMeasure_conv, fourierMeasure_dirac, expChar_zero_right, mul_one]
      simpa only [List.foldr_cons, List.foldr_nil, List.length_singleton, Nat.cast_one, one_mul,
        hconv] using hμ
    · have hμ := hmem μ (List.mem_cons_self ..)
      have htl := ih (List.cons_ne_nil ν tl') (fun κ hκ ↦ hmem κ (List.mem_cons_of_mem μ hκ))
      have hconv := mem_powerFourierDecayWith_conv hμ htl
      have hlen : α + (((ν :: tl').length : ℝ) * α) = (((μ :: ν :: tl').length : ℝ) * α) := by
        simp only [List.length_cons]
        push_cast
        ring
      simpa only [List.foldr_cons, hlen] using hconv

end PowerFourierDecay

/-! ### Smooth Radon–Nikodym densities from power Fourier decay -/

section SmoothDensity

/-- Every measure `μ ∈ powerFourierDecayWith d β` with `d + k < β` is absolutely continuous with
respect to Lebesgue measure and admits a nonnegative `C^k` density `ρ` such that
`μ = volume.withDensity (ENNReal.ofReal ∘ ρ)` and `ENNReal.ofReal ∘ ρ =ᵐ[volume] μ.rnDeriv volume`.
-/
theorem exists_contDiff_density_of_mem_powerFourierDecayWith {d k : ℕ} {β : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hβ : (d : ℝ) + k < β) (hμ : μ ∈ powerFourierDecayWith d β) :
    μ ≪ volume ∧ ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ k ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
      (fun x ↦ ENNReal.ofReal (ρ x)) =ᵐ[volume] μ.rnDeriv volume := by
  obtain ⟨_, hfin, _⟩ := mem_powerFourierDecayWith_iff.mp hμ
  obtain ⟨C, hC_pos, hbound⟩ := exists_norm_bound_of_mem_powerFourierDecayWith hμ
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun v ↦ charFun μ ((-2 * Real.pi) • v)
  have hF_eq : F = fourierMeasure μ := by
    ext v
    dsimp [F]
    rw [fourierMeasure_eq_charFun, neg_mul]
  have hF_cont : Continuous F := hF_eq ▸ continuous_fourierMeasure μ
  let r : ℝ := β - k
  have hr_gt_d : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < r := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (Nat.cast_nonneg _) hr_gt_d
  have hint_jap : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖) ^ (-r)) volume :=
    integrable_one_add_norm hr_gt_d
  let M : ℝ := max (μ.real Set.univ * (2 : ℝ) ^ r) (C * (2 : ℝ) ^ r)
  have hint_pow : ∀ (n : ℕ), n ≤ (k : ℕ∞) →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ n * ‖F v‖) volume := by
    intro n hn_top
    have hn : n ≤ k := Nat.cast_le.mp hn_top
    refine (hint_jap.const_mul M).mono'
      (((continuous_norm.pow n).mul hF_cont.norm).aestronglyMeasurable)
      (ae_of_all _ fun v ↦ ?_)
    have hv_nonneg : 0 ≤ ‖v‖ ^ n * ‖F v‖ :=
      mul_nonneg (pow_nonneg (norm_nonneg v) n) (norm_nonneg _)
    rw [Real.norm_of_nonneg hv_nonneg]
    have h1v_pos : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
    have hrpow_pos : 0 < (1 + ‖v‖) ^ (-r) := Real.rpow_pos_of_pos h1v_pos (-r)
    by_cases hv1 : 1 ≤ ‖v‖
    · have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv1
      have hpow_le : ‖v‖ ^ n ≤ ‖v‖ ^ (k : ℝ) := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_right₀ hv1 hn
      have hFv_le : ‖F v‖ ≤ C * ‖v‖ ^ (-β) := by
        rw [hF_eq]
        exact hbound v hv1
      have hhalf_le : (1 + ‖v‖) / 2 ≤ ‖v‖ := by linarith
      have hv_rpow_le : ‖v‖ ^ (-r) ≤ (2 : ℝ) ^ r * (1 + ‖v‖) ^ (-r) := by
        calc ‖v‖ ^ (-r)
            ≤ ((1 + ‖v‖) / 2) ^ (-r) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_le (neg_nonpos.mpr hr_pos.le)
          _ = (2 : ℝ) ^ r * (1 + ‖v‖) ^ (-r) := by
              rw [Real.div_rpow h1v_pos.le zero_le_two (-r), div_eq_mul_inv,
                ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
      calc ‖v‖ ^ n * ‖F v‖
          ≤ ‖v‖ ^ (k : ℝ) * (C * ‖v‖ ^ (-β)) :=
            mul_le_mul hpow_le hFv_le (norm_nonneg _) (Real.rpow_nonneg hv_pos.le _)
        _ = C * (‖v‖ ^ (k : ℝ) * ‖v‖ ^ (-β)) := by ring
        _ = C * ‖v‖ ^ (-r) := by
            rw [← Real.rpow_add hv_pos]
            congr 2
            dsimp [r]
            ring
        _ ≤ C * ((2 : ℝ) ^ r * (1 + ‖v‖) ^ (-r)) :=
            mul_le_mul_of_nonneg_left hv_rpow_le hC_pos.le
        _ = (C * (2 : ℝ) ^ r) * (1 + ‖v‖) ^ (-r) := by ring
        _ ≤ M * (1 + ‖v‖) ^ (-r) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_pos.le
    · push Not at hv1
      have hpow_le : ‖v‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg v) hv1.le
      have hFv_le : ‖F v‖ ≤ μ.real Set.univ := by
        rw [hF_eq]
        exact norm_fourierMeasure_le μ v
      have h1v_le_2 : 1 + ‖v‖ ≤ 2 := by linarith
      have h1_le : 1 ≤ (2 : ℝ) ^ r * (1 + ‖v‖) ^ (-r) := by
        have h2_le : (2 : ℝ) ^ (-r) ≤ (1 + ‖v‖) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos h1v_pos h1v_le_2 (neg_nonpos.mpr hr_pos.le)
        calc (1 : ℝ) = (2 : ℝ) ^ r * (2 : ℝ) ^ (-r) := by
              rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
          _ ≤ (2 : ℝ) ^ r * (1 + ‖v‖) ^ (-r) :=
              mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg zero_le_two r)
      calc ‖v‖ ^ n * ‖F v‖
          ≤ 1 * μ.real Set.univ :=
            mul_le_mul hpow_le hFv_le (norm_nonneg _) zero_le_one
        _ = μ.real Set.univ := one_mul _
        _ ≤ μ.real Set.univ * ((2 : ℝ) ^ r * (1 + ‖v‖) ^ (-r)) :=
            le_mul_of_one_le_right measureReal_nonneg h1_le
        _ = (μ.real Set.univ * (2 : ℝ) ^ r) * (1 + ‖v‖) ^ (-r) := by ring
        _ ≤ M * (1 + ‖v‖) ^ (-r) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le
  have hint_F : Integrable F volume := by
    have h0 := hint_pow 0 bot_le
    simp only [pow_zero, one_mul] at h0
    exact (integrable_norm_iff hF_cont.aestronglyMeasurable).mp h0
  have hint_charFun : Integrable (charFun μ) volume := by
    have hcomp := Integrable.comp_smul hint_F (inv_ne_zero TauCeti.neg_two_pi_ne_zero)
    refine hcomp.congr (ae_of_all _ fun t ↦ ?_)
    dsimp [F]
    rw [smul_smul, mul_inv_cancel₀ TauCeti.neg_two_pi_ne_zero, one_smul]
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (𝓕⁻ F x).re
  have hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
    Measure.eq_withDensity_re_fourierInv_charFun hint_charFun
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := fun x ↦
    TauCeti.fourierInv_re_nonneg_of_posSemidef F
      TauCeti.posSemidef_charFun_neg_two_pi_smul_sub hF_cont x
  have hρ_contDiff : ContDiff ℝ k ρ := by
    have hcd_fourier : ContDiff ℝ k (𝓕 F) := Real.contDiff_fourier hint_pow
    have hρ_eq : ρ = fun x ↦ Complex.reCLM (𝓕 F (-x)) := by
      ext x
      change (𝓕⁻ F x).re = (𝓕 F (-x)).re
      rw [Real.fourierInv_eq_fourier_neg]
    rw [hρ_eq]
    exact Complex.reCLM.contDiff.comp (hcd_fourier.comp contDiff_neg)
  have h_ac : μ ≪ volume := hμ_eq ▸ withDensity_absolutelyContinuous volume _
  have h_rn : (fun x ↦ ENNReal.ofReal (ρ x)) =ᵐ[volume] μ.rnDeriv volume := by
    have hmeas : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) :=
      ENNReal.measurable_ofReal.comp hρ_contDiff.continuous.measurable
    conv_rhs => rw [hμ_eq]
    exact (Measure.rnDeriv_withDensity volume hmeas).symm
  exact ⟨h_ac, ρ, hρ_contDiff, hρ_nonneg, hμ_eq, h_rn⟩

end SmoothDensity

end Papers.arxiv_2105_08129
