/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaldi Said, "Pitt inequality for the
   linear structurally damped $\sigma$-evolution equations", arXiv:2106.12342,
   https://arxiv.org/abs/2106.12342. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: "Pitt inequality for the linear structurally damped σ-evolution equations"
- Author: Khaldi Said (Khaldi Saïd)
- Source: arXiv:2106.12342 (v1, 2021-06-23), https://arxiv.org/abs/2106.12342
- Copyright © 2021 Khaldi Said
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided as-is without warranties under Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 formalization is an AI-generated adapted work derived from
  the source preprint above; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Fourier.PittInequality
import PaperLib.Analysis.Fourier.PittInequalitySchwartz
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Preliminaries for Structurally Damped $\sigma$-Evolution Equations

This module formalizes the function spaces, fractional Laplacian operator, critical exponent, and
preliminary Fourier and Hölder inequalities from Sections 1 and 2 of Khaldi Saïd,
*Pitt inequality for the linear structurally damped $\sigma$-evolution equations*
(`arXiv:2106.12342v1`).

## Main declarations

* `Papers.arxiv_2106_12342.fractionalLaplacianLp`: fractional Laplacian `(-Δ)^a` on `L²(ℝⁿ)`
  defined via the Fourier multiplier `|ξ|^{2a}` (Equation (1.2)).
* `Papers.arxiv_2106_12342.sobolevHNorm` and `Papers.arxiv_2106_12342.MemSobolevH`:
  homogeneous/inhomogeneous Sobolev space `H^s(ℝⁿ)` with norm `‖(1 + |ξ|²)^{s/2} 𝓕 f‖_{L²}`.
* `Papers.arxiv_2106_12342.weightedLpNorm` and `Papers.arxiv_2106_12342.MemWeightedLp`:
  radial power-weighted Lebesgue space `L^{ρ, m}(ℝⁿ)` with norm `‖|x|^ρ g‖_{L^m}`.
* `Papers.arxiv_2106_12342.criticalExponent`: Fujita-type critical exponent
  `p_crit(n, m, σ, δ) = 1 + 2mσ / (n - 2mδ)` (Equation (1.5)).
* `Papers.arxiv_2106_12342.pitt_inequality`: Pitt's weighted Fourier inequality on Schwartz
  space `𝓢(ℝⁿ, ℂ)` (Lemma 2.1, Equation (2.1)).
* `Papers.arxiv_2106_12342.hausdorff_young_schwartz`: Hausdorff–Young inequality on `𝓢(ℝⁿ, ℂ)`
  (Remark 2.2, Equation (2.2)).
* `Papers.arxiv_2106_12342.product_inequality`: Hölder product estimate
  `‖f g‖_{L²} ≤ ‖f‖_{L^{2m/(2-m)}} ‖g‖_{L^{m'}}` (Lemma 2.3, Equation (2.3)).

## Source correspondence

* Section 1, Equation `(1.2)`: `fractionalLaplacianLp`, `fourier_fractionalLaplacianLp`.
* Section 1, Sobolev & weighted spaces: `sobolevHNorm`, `MemSobolevH`, `weightedLpNorm`,
  `MemWeightedLp`.
* Section 1, Equation `(1.5)`: `criticalExponent`.
* Section 2, Lemma 2.1 (``, Equation `(2.1)`): `pitt_inequality`.
* Section 2, Remark 2.2 (Equation `(2.2)`): `hausdorff_young_schwartz`.
* Section 2, Lemma 2.3 (``, Equation `(2.3)`): `product_inequality`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

namespace Papers.arxiv_2106_12342

/-- Euclidean space `ℝⁿ` modeled canonically via `EuclideanSpace ℝ (Fin n)`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Canonical `L²(ℝⁿ; ℂ)` Hilbert space. -/
abbrev L2Space (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))

section SpacesAndOperators

variable {n : ℕ}

/-- Fourier multiplier symbol `|ξ|^{2a}` of the fractional Laplacian `(-Δ)^a` (Equation (1.2)). -/
def fractionalLaplacianSymbol (a : ℝ) (ξ : Space n) : ℝ :=
  ‖ξ‖ ^ (2 * a)

lemma fractionalLaplacianSymbol_def (a : ℝ) (ξ : Space n) :
    fractionalLaplacianSymbol a ξ = ‖ξ‖ ^ (2 * a) :=
  rfl

/-- Domain condition `u ∈ H^{2a}(ℝⁿ)` in `L²(ℝⁿ)` ensuring `ξ ↦ |ξ|^{2a} 𝓕 u(ξ)` belongs to
`L²(ℝⁿ)`. -/
def MemFractionalSobolev (a : ℝ) (u : L2Space n) : Prop :=
  MemLp
    (fun ξ : Space n ↦ (fractionalLaplacianSymbol a ξ : ℂ) * ((𝓕 u : L2Space n) : Space n → ℂ) ξ)
    2 volume

/-- The fractional Laplacian `(-Δ)^a` on `L²(ℝⁿ)`, defined via `𝓕((-Δ)^a f)(ξ) = |ξ|^{2a} 𝓕 f(ξ)`
(Equation (1.2)). -/
def fractionalLaplacianLp (a : ℝ) (u : L2Space n) : L2Space n := by
  classical
  exact if h : MemFractionalSobolev a u then
    (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (h.toLp _) else 0

lemma fractionalLaplacianLp_of_not_mem {a : ℝ} {u : L2Space n}
    (h : ¬MemFractionalSobolev a u) :
    fractionalLaplacianLp a u = 0 := by
  classical
  simp [fractionalLaplacianLp, h]

/-- Fourier characterization `𝓕((-Δ)^a u)(ξ) = |ξ|^{2a} 𝓕 u(ξ)` almost everywhere (Equation (1.2)).
-/
theorem fourier_fractionalLaplacianLp {a : ℝ} {u : L2Space n}
    (hu : MemFractionalSobolev a u) :
    ((𝓕 (fractionalLaplacianLp a u) : L2Space n) : Space n → ℂ) =ᵐ[volume]
      fun ξ : Space n ↦
        (fractionalLaplacianSymbol a ξ : ℂ) * ((𝓕 u : L2Space n) : Space n → ℂ) ξ := by
  classical
  have hdef : fractionalLaplacianLp a u = (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hu.toLp _) := by
    simp [fractionalLaplacianLp, hu]
  rw [hdef]
  have happ : (𝓕 ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hu.toLp _)) : L2Space n) = hu.toLp _ :=
    (Lp.fourierTransformₗᵢ (Space n) ℂ).apply_symm_apply _
  rw [happ]
  exact hu.coeFn_toLp

/-- Plancherel `L²(ℝⁿ)` Fourier transform extending `𝓕` from `L¹(ℝⁿ) ∩ L²(ℝⁿ)` to all of
`L²(ℝⁿ)` via `Lp.instFourierTransform` (Section 1). -/
def fourierL2 (f : Space n → ℂ) : Space n → ℂ := by
  classical
  exact if hf : MemLp f 2 volume then ((𝓕 (hf.toLp f) : L2Space n) : Space n → ℂ) else 0

lemma fourierL2_eq_of_memLp {f : Space n → ℂ} (hf : MemLp f 2 volume) :
    fourierL2 f = ((𝓕 (hf.toLp f) : L2Space n) : Space n → ℂ) := by
  classical
  simp [fourierL2, hf]

lemma aestronglyMeasurable_fourierL2 (f : Space n → ℂ) :
    AEStronglyMeasurable (fourierL2 f) volume := by
  classical
  dsimp only [fourierL2]
  split_ifs with hf
  · exact Lp.aestronglyMeasurable (𝓕 (hf.toLp f) : L2Space n)
  · exact aestronglyMeasurable_zero

lemma eLpNorm_fourierL2_eq {f : Space n → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (fourierL2 f) 2 volume = eLpNorm f 2 volume := by
  rw [fourierL2_eq_of_memLp hf]
  have h1 : ENNReal.ofReal ‖(𝓕 (hf.toLp f) : L2Space n)‖ = ENNReal.ofReal ‖hf.toLp f‖ := by
    rw [Lp.norm_fourier_eq]
  rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at h1
  exact h1.trans (eLpNorm_congr_ae hf.coeFn_toLp)

lemma fourierL2_ae_eq_fourier {f : Space n → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    fourierL2 f =ᵐ[volume] 𝓕 f := by
  rw [fourierL2_eq_of_memLp hf2]
  exact hf1.coeFn_fourier_toLp hf2

lemma fourierL2_sub {f g : Space n → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    fourierL2 (f - g) =ᵐ[volume] fourierL2 f - fourierL2 g := by
  rw [fourierL2_eq_of_memLp (hf.sub hg), fourierL2_eq_of_memLp hf, fourierL2_eq_of_memLp hg]
  have htoLp : (hf.sub hg).toLp (f - g) = hf.toLp f - hg.toLp g := by
    ext1
    filter_upwards [(hf.sub hg).coeFn_toLp, Lp.coeFn_sub (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply, hx3, hx4]
  have hsub : (𝓕 (hf.toLp f - hg.toLp g) : L2Space n) =
      (𝓕 (hf.toLp f) : L2Space n) - (𝓕 (hg.toLp g) : L2Space n) :=
    map_sub (Lp.fourierTransformₗᵢ (Space n) ℂ) _ _
  rw [htoLp, hsub]
  exact Lp.coeFn_sub _ _

/-- Sobolev weight `(1 + |ξ|²)^{s/2}` defining `H^s(ℝⁿ)` (Section 1). -/
def sobolevWeight (s : ℝ) (ξ : Space n) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (s / 2)

/-- Sobolev `H^s(ℝⁿ)` seminorm `‖(1 + |ξ|²)^{s/2} 𝓕_{L²} f(ξ)‖_{L²(ℝⁿ)}` (Section 1). -/
def sobolevHNorm (s : ℝ) (f : Space n → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun ξ : Space n ↦ sobolevWeight s ξ • fourierL2 f ξ) 2 volume

lemma sobolevHNorm_def (s : ℝ) (f : Space n → ℂ) :
    sobolevHNorm s f = eLpNorm (fun ξ : Space n ↦ sobolevWeight s ξ • fourierL2 f ξ) 2 volume :=
  rfl

/-- Membership `f ∈ H^s(ℝⁿ)` in the Sobolev space of order `s ≥ 0` (Section 1). -/
def MemSobolevH (s : ℝ) (f : Space n → ℂ) : Prop :=
  MemLp f 2 volume ∧ sobolevHNorm s f < ⊤

/-- Radial power-weighted Lebesgue seminorm `‖|x|^ρ g‖_{L^m(ℝⁿ)}` (Section 1). -/
def weightedLpNorm (ρ m : ℝ) (g : Space n → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x : Space n ↦ ‖x‖ ^ ρ • g x) (ENNReal.ofReal m) volume

lemma weightedLpNorm_def (ρ m : ℝ) (g : Space n → ℂ) :
    weightedLpNorm ρ m g = eLpNorm (fun x : Space n ↦ ‖x‖ ^ ρ • g x) (ENNReal.ofReal m) volume :=
  rfl

/-- Membership `g ∈ L^{ρ, m}(ℝⁿ)` in the radial power-weighted Lebesgue space (Section 1). -/
def MemWeightedLp (ρ m : ℝ) (g : Space n → ℂ) : Prop :=
  AEStronglyMeasurable g volume ∧ weightedLpNorm ρ m g < ⊤

/-- Intersection norm `‖u‖_{L^{ρ, m}(ℝⁿ) ∩ L²(ℝⁿ)} = ‖|x|^ρ u‖_{L^m} + ‖u‖_{L²}` (Theorem 1.1). -/
def lpInterWeightedLpNorm (ρ m : ℝ) (u : Space n → ℂ) : ℝ≥0∞ :=
  weightedLpNorm ρ m u + eLpNorm u 2 volume

/-- Intersection norm `‖u‖_{L^m(ℝⁿ) ∩ H^s(ℝⁿ)} = ‖u‖_{L^m} + ‖u‖_{H^s}` (Theorem 1.1). -/
def lpInterSobolevNorm (m s : ℝ) (u : Space n → ℂ) : ℝ≥0∞ :=
  eLpNorm u (ENNReal.ofReal m) volume + sobolevHNorm s u

lemma lpInterSobolevNorm_def (m s : ℝ) (u : Space n → ℂ) :
    lpInterSobolevNorm m s u = eLpNorm u (ENNReal.ofReal m) volume + sobolevHNorm s u :=
  rfl

/-- Intersection norm `‖u‖_{L^{ρ, m}(ℝⁿ) ∩ H^s(ℝⁿ)} = ‖|x|^ρ u‖_{L^m} + ‖u‖_{H^s}` (Corollary 1.1).
-/
def weightedLpInterSobolevNorm (ρ m s : ℝ) (u : Space n → ℂ) : ℝ≥0∞ :=
  weightedLpNorm ρ m u + sobolevHNorm s u

/-- Fujita-type critical exponent `p_crit(n, m, σ, δ) = 1 + 2mσ / (n - 2mδ)` (Equation (1.5)). -/
def criticalExponent (n : ℕ) (m σ δ : ℝ) : ℝ :=
  1 + 2 * m * σ / ((n : ℝ) - 2 * m * δ)

lemma sobolevWeight_pos (s : ℝ) (ξ : Space n) : 0 < sobolevWeight s ξ := by
  dsimp only [sobolevWeight]
  exact Real.rpow_pos_of_pos (by positivity) _

lemma continuous_sobolevWeight (s : ℝ) : Continuous (sobolevWeight (n := n) s) :=
  Continuous.rpow_const (by fun_prop) fun ξ ↦ Or.inl (by positivity)

lemma one_le_sobolevWeight {s : ℝ} (hs : 0 ≤ s) (ξ : Space n) : 1 ≤ sobolevWeight s ξ := by
  dsimp only [sobolevWeight]
  exact Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) (by positivity)

lemma sobolevWeight_le_sobolevWeight {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (ξ : Space n) :
    sobolevWeight s₁ ξ ≤ sobolevWeight s₂ ξ := by
  dsimp only [sobolevWeight]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by linarith)

@[simp]
lemma sobolevWeight_zero (ξ : Space n) : sobolevWeight 0 ξ = 1 := by
  simp [sobolevWeight]

lemma sobolevHNorm_zero_eq {f : Space n → ℂ} (hf : MemLp f 2 volume) :
    sobolevHNorm 0 f = eLpNorm f 2 volume := by
  simp [sobolevHNorm, eLpNorm_fourierL2_eq hf]

/-- For `s ≥ 0`, `‖𝓕_{L²} f‖_{L²} ≤ ‖f‖_{H^s}`. -/
lemma eLpNorm_fourierL2_le_sobolevHNorm {s : ℝ} (hs : 0 ≤ s) (f : Space n → ℂ) :
    eLpNorm (fourierL2 f) 2 volume ≤ sobolevHNorm s f := by
  dsimp only [sobolevHNorm]
  refine eLpNorm_mono_eNorm (aestronglyMeasurable_fourierL2 f) fun ξ ↦ ?_
  rw [eNorm_smul, Real.eNorm_of_nonneg (sobolevWeight_pos s ξ).le]
  exact le_mul_of_one_le_left zero_le
    (ENNReal.one_le_ofReal.mpr (one_le_sobolevWeight hs ξ))

/-- Monotonicity of Sobolev norms `‖f‖_{H^{s₁}} ≤ ‖f‖_{H^{s₂}}` for `s₁ ≤ s₂`. -/
lemma sobolevHNorm_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (f : Space n → ℂ) :
    sobolevHNorm s₁ f ≤ sobolevHNorm s₂ f := by
  dsimp only [sobolevHNorm]
  refine eLpNorm_mono_eNorm
    (((continuous_sobolevWeight s₁).aestronglyMeasurable).fun_smul
      (aestronglyMeasurable_fourierL2 f))
    fun ξ ↦ ?_
  rw [eNorm_smul, eNorm_smul, Real.eNorm_of_nonneg (sobolevWeight_pos s₁ ξ).le,
    Real.eNorm_of_nonneg (sobolevWeight_pos s₂ ξ).le]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (sobolevWeight_le_sobolevWeight hs ξ)) zero_le

/-- Pointwise bound `‖ξ‖^a ≤ (1 + ‖ξ‖²)^{s/2}` for `0 ≤ a ≤ s`. -/
lemma norm_rpow_le_sobolevWeight {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (ξ : Space n) :
    ‖ξ‖ ^ a ≤ sobolevWeight s ξ := by
  dsimp only [sobolevWeight]
  have h1 : ‖ξ‖ ^ a ≤ (1 + ‖ξ‖ ^ 2) ^ (a / 2) := by
    have hsq : ‖ξ‖ ^ a = (‖ξ‖ ^ 2) ^ (a / 2) := by
      rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
      congr 1; ring
    rw [hsq]
    exact Real.rpow_le_rpow (sq_nonneg ‖ξ‖) (by linarith) (by positivity)
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by linarith))

end SpacesAndOperators

section SectionTwoInequalities

/-- **Pitt's weighted Fourier inequality** (Lemma 2.1, ``, Equation (2.1)):
for `n ≥ 1`, `1 < r₂ ≤ r₁ < ∞`, and `s₁, s₂ ≥ 0` satisfying `r₁ s₁ < n`, `r₂ s₂ / (r₂ - 1) < n`,
and `s₁ = s₂ + n (1 / r₁ + 1 / r₂ - 1)`, there exists `c > 0` such that
`‖|ξ|^{-s₁} 𝓕(f)‖_{L^{r₁}(ℝⁿ)} ≤ c ‖|x|^{s₂} f‖_{L^{r₂}(ℝⁿ)}` for all `f ∈ 𝓢(ℝⁿ)`. -/
theorem pitt_inequality {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ s₁ s₂ : ℝ}
    (hr₂ : 1 < r₂) (hr₁₂ : r₂ ≤ r₁) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs₁_sub : r₁ * s₁ < (n : ℝ)) (hs₂_sub : r₂ / (r₂ - 1) * s₂ < (n : ℝ))
    (hscale : s₁ = s₂ + (n : ℝ) * (1 / r₁ + 1 / r₂ - 1)) :
    ∃ c > 0, ∀ f : 𝓢(Space n, ℂ),
      eLpNorm (fun ξ : Space n ↦ ‖ξ‖ ^ (-s₁) • 𝓕 (f : Space n → ℂ) ξ)
          (ENNReal.ofReal r₁) volume ≤
        ENNReal.ofReal c *
          eLpNorm (fun x : Space n ↦ ‖x‖ ^ s₂ • (f : Space n → ℂ) x)
            (ENNReal.ofReal r₂) volume := by
  have hd : 1 ≤ Module.finrank ℝ (Space n) := by simpa using hn
  exact MeasureTheory.exists_pitt_inequality_schwartz hd hr₂ hr₁₂ hs₁ hs₂
    (by simpa using hs₁_sub) (by simpa using hs₂_sub) (by simpa using hscale)

/-- **Hausdorff–Young inequality on Schwartz space** (Remark 2.2, Equation (2.2)):
when `1 < r₂ ≤ 2 ≤ r₁ < ∞` and `1 / r₁ + 1 / r₂ = 1`, `‖𝓕(f)‖_{L^{r₁}(ℝⁿ)} ≤ ‖f‖_{L^{r₂}(ℝⁿ)}`
for all `f ∈ 𝓢(ℝⁿ)`. -/
theorem hausdorff_young_schwartz {n : ℕ} {r₁ r₂ : ℝ}
    (hr₂_gt : 1 < r₂) (hr₂_le : r₂ ≤ 2) (hconj : 1 / r₁ + 1 / r₂ = 1)
    (f : 𝓢(Space n, ℂ)) :
    eLpNorm (𝓕 (f : Space n → ℂ)) (ENNReal.ofReal r₁) volume ≤
      eLpNorm (f : Space n → ℂ) (ENNReal.ofReal r₂) volume := by
  have hr₂_pos : 0 < r₂ := zero_lt_one.trans hr₂_gt
  have hr₁_pos : 0 < r₁ := by
    have : 1 / r₁ = 1 - 1 / r₂ := by linarith
    have : 0 < 1 - 1 / r₂ := by
      have : 1 / r₂ < 1 := (div_lt_one hr₂_pos).mpr hr₂_gt
      linarith
    exact one_div_pos.mp (by linarith)
  have hrc_enn : (ENNReal.ofReal r₂).HolderConjugate (ENNReal.ofReal r₁) := by
    rw [ENNReal.holderConjugate_iff]
    have h1 : (ENNReal.ofReal r₂)⁻¹ = ENNReal.ofReal (1 / r₂) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hr₂_pos]
    have h2 : (ENNReal.ofReal r₁)⁻¹ = ENNReal.ofReal (1 / r₁) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hr₁_pos]
    rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity), add_comm, hconj,
      ENNReal.ofReal_one]
  rw [← hrc_enn.conjExponent_eq]
  exact (f.integrable (μ := volume)).eLpNorm_fourier_le (ENNReal.one_le_ofReal.mpr hr₂_gt.le)
    (by simpa using ENNReal.ofReal_le_ofReal hr₂_le)

/-- **Hölder product inequality** (Lemma 2.3, ``, Equation (2.3)):
for `1 < m < 2` and `1 / m + 1 / m' = 1`,
`‖f g‖_{L²(ℝⁿ)} ≤ ‖f‖_{L^{2m / (2 - m)}(ℝⁿ)} ‖g‖_{L^{m'}(ℝⁿ)}`. -/
theorem product_inequality {n : ℕ} {m m' : ℝ}
    (hm_gt : 1 < m) (hm_lt : m < 2) (hconj : 1 / m + 1 / m' = 1)
    {f g : Space n → ℂ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (f * g) 2 volume ≤
      eLpNorm f (ENNReal.ofReal (2 * m / (2 - m))) volume *
        eLpNorm g (ENNReal.ofReal m') volume := by
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hm2 : 0 < 2 - m := sub_pos.mpr hm_lt
  have hq_pos : 0 < 2 * m / (2 - m) := by positivity
  have hm'_pos : 0 < m' := by
    have : 1 / m' = 1 - 1 / m := by linarith
    have : 1 / m < 1 := (div_lt_one hm_pos).mpr hm_gt
    exact one_div_pos.mp (by linarith)
  set p₀ : ℝ := m / (2 - m)
  set q₀ : ℝ := m' / 2
  have hp₀_gt : 1 < p₀ := by
    rw [one_lt_div hm2]
    linarith
  have hrc0 : p₀.HolderConjugate q₀ := by
    refine (Real.holderConjugate_iff (p := p₀) (q := q₀)).mpr ⟨hp₀_gt, ?_⟩
    have h1m' : 1 / m' = 1 - 1 / m := by linarith
    dsimp only [p₀, q₀]
    rw [inv_div, inv_div]
    have h2m' : 2 / m' = 2 * (1 / m') := by ring
    rw [h2m', h1m']
    field_simp [hm_pos.ne']
    ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hf.mul hg),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hm'_pos).ne'
      ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hm'_pos.le]
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrc0
    (hf.aemeasurable.eNorm.pow_const 2) (hg.aemeasurable.eNorm.pow_const 2)
  have hlhs_eq : ∫⁻ x : Space n, ‖(f * g) x‖ₑ ^ (2 : ℝ) =
      ∫⁻ x : Space n, ‖f x‖ₑ ^ (2 : ℕ) * ‖g x‖ₑ ^ (2 : ℕ) := by
    refine lintegral_congr fun x ↦ ?_
    simp [Pi.mul_apply, eNorm_mul, mul_pow]
  have hp_eq : (∫⁻ x : Space n, (‖f x‖ₑ ^ (2 : ℕ)) ^ p₀) ^ (1 / p₀) =
      ((∫⁻ x : Space n, ‖f x‖ₑ ^ (2 * m / (2 - m))) ^ (1 / (2 * m / (2 - m)))) ^ (2 : ℝ) := by
    have h1 : ∀ x : Space n, (‖f x‖ₑ ^ (2 : ℕ)) ^ p₀ = ‖f x‖ₑ ^ (2 * m / (2 - m)) := fun x ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1; dsimp only [p₀]; norm_num; ring
    simp_rw [h1]
    rw [← ENNReal.rpow_mul]
    congr 1; dsimp only [p₀]; field_simp [hm_pos.ne', hm2.ne']
  have hq_eq : (∫⁻ x : Space n, (‖g x‖ₑ ^ (2 : ℕ)) ^ q₀) ^ (1 / q₀) =
      ((∫⁻ x : Space n, ‖g x‖ₑ ^ m') ^ (1 / m')) ^ (2 : ℝ) := by
    have h1 : ∀ x : Space n, (‖g x‖ₑ ^ (2 : ℕ)) ^ q₀ = ‖g x‖ₑ ^ m' := fun x ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1; dsimp only [q₀]; norm_num; ring
    simp_rw [h1]
    rw [← ENNReal.rpow_mul]
    congr 1; dsimp only [q₀]; field_simp [hm'_pos.ne']
  rw [hlhs_eq]
  have hhol' : ∫⁻ x : Space n, ‖f x‖ₑ ^ (2 : ℕ) * ‖g x‖ₑ ^ (2 : ℕ) ≤
      ((∫⁻ x : Space n, ‖f x‖ₑ ^ (2 * m / (2 - m))) ^ (1 / (2 * m / (2 - m)))) ^ (2 : ℝ) *
        ((∫⁻ x : Space n, ‖g x‖ₑ ^ m') ^ (1 / m')) ^ (2 : ℝ) := by
    dsimp only [Pi.mul_apply] at hhol
    exact hhol.trans_eq (congrArg₂ (· * ·) hp_eq hq_eq)
  have hpow := ENNReal.rpow_le_rpow hhol' (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hpow
  have h1 : (((∫⁻ x : Space n, ‖f x‖ₑ ^ (2 * m / (2 - m))) ^ (1 / (2 * m / (2 - m)))) ^
      (2 : ℝ)) ^ (1 / 2 : ℝ) =
      (∫⁻ x : Space n, ‖f x‖ₑ ^ (2 * m / (2 - m))) ^ (1 / (2 * m / (2 - m))) := by
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  have h2 : (((∫⁻ x : Space n, ‖g x‖ₑ ^ m') ^ (1 / m')) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      (∫⁻ x : Space n, ‖g x‖ₑ ^ m') ^ (1 / m') := by
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  rwa [h1, h2] at hpow

/-- Endpoint `m = 2` Hölder product inequality `‖f g‖_{L²(ℝⁿ)} ≤ ‖f‖_{L^∞(ℝⁿ)} ‖g‖_{L²(ℝⁿ)}`
(Lemma 2.3 at `m = 2`, `m' = 2`). -/
theorem product_inequality_two {n : ℕ} {f g : Space n → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (f * g) 2 volume ≤ eLpNorm f ⊤ volume * eLpNorm g 2 volume := by
  rcases eq_or_ne (eLpNorm f ⊤ volume) ⊤ with htop | hfin
  · rw [htop]
    rcases eq_or_ne (eLpNorm g 2 volume) 0 with hg0 | hgpos
    · have hae : g =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp hg0
      have hfg0 : f * g =ᵐ[volume] 0 := hae.mono fun x hx ↦ by simp [hx]
      rw [eLpNorm_congr_ae hfg0, eLpNorm_zero, hg0, mul_zero]
    · rw [ENNReal.top_mul hgpos]
      exact le_top
  · have hae_le : ∀ᵐ x : Space n ∂volume, ‖(f * g) x‖ₑ ≤ eLpNorm f ⊤ volume * ‖g x‖ₑ := by
      have hf_ae : ∀ᵐ x : Space n ∂volume, ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
        rw [eLpNorm_exponent_top hf, eLpNormEssSup_eq_essSup_eNorm]
        exact ae_le_essSup
      filter_upwards [hf_ae] with x hx
      rw [Pi.mul_apply, eNorm_mul]
      exact mul_le_mul_of_nonneg_right hx zero_le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hf.mul hg),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg,
      ENNReal.toReal_ofNat]
    have hint_le : ∫⁻ x : Space n, ‖(f * g) x‖ₑ ^ (2 : ℝ) ≤
        eLpNorm f ⊤ volume ^ (2 : ℝ) * ∫⁻ x : Space n, ‖g x‖ₑ ^ (2 : ℝ) := by
      calc ∫⁻ x : Space n, ‖(f * g) x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x : Space n, (eLpNorm f ⊤ volume * ‖g x‖ₑ) ^ (2 : ℝ) :=
            lintegral_mono_ae (hae_le.mono fun x hx ↦ ENNReal.rpow_le_rpow hx zero_le_two)
        _ = ∫⁻ x : Space n, eLpNorm f ⊤ volume ^ (2 : ℝ) * ‖g x‖ₑ ^ (2 : ℝ) := by
            refine lintegral_congr fun x ↦ ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
        _ = eLpNorm f ⊤ volume ^ (2 : ℝ) * ∫⁻ x : Space n, ‖g x‖ₑ ^ (2 : ℝ) :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two hfin)
    have hpow := ENNReal.rpow_le_rpow hint_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hpow
    exact hpow

/-- Endpoint `m = 1` Hölder product inequality `‖f g‖_{L²(ℝⁿ)} ≤ ‖f‖_{L²(ℝⁿ)} ‖g‖_{L^∞(ℝⁿ)}`
(Lemma 2.3 at `m = 1`, `m' = ∞`). -/
theorem product_inequality_one {n : ℕ} {f g : Space n → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (f * g) 2 volume ≤ eLpNorm f 2 volume * eLpNorm g ⊤ volume := by
  have hmul : eLpNorm (f * g) 2 volume ≤ eLpNorm g ⊤ volume * eLpNorm f 2 volume := by
    rw [mul_comm]
    exact product_inequality_two hg hf
  exact hmul.trans_eq (mul_comm _ _)

end SectionTwoInequalities

end Papers.arxiv_2106_12342
