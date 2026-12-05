module

/- Source paper attribution (adapted work):
   Title: "Nonlinear Inequalities with Double Riesz Potentials"
   Authors: Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz
   Source: arXiv:2106.03581 (v1), https://arxiv.org/abs/2106.03581
     (Potential Analysis, 2021, DOI: 10.1007/s11118-021-09962-9)
   Copyright (c) 2021 Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (CC BY 4.0, Section 5).
   Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
     paper above. No endorsement by the original authors or licensor is implied. -/

public import PaperLib.Analysis.FractionalSobolev.RieszChoquard

/-!
# Preliminaries on Normalized and Double Riesz Potentials

This module formalizes the foundational definitions, Riesz kernel estimates, integrability
criteria, positivity lower bounds, and decoupled nonexistence regime for the double-nonlocal
integral inequality
$$u \ge I_\alpha * ((I_\beta * u^p) u^q) \quad \text{a.e. in } \mathbb{R}^N$$
from Sections 1 and 2 of Ghergu, Liu, Miyamoto, and Moroz (`arXiv:2106.03581v1`).

Working on `EuclideanSpace ℝ (Fin N)` with Lebesgue `volume`, we define:
* the normalized extended-nonnegative Riesz potential `rieszPotentialENN N γ g`,
  its real-input specialization `rieszPotentialOfReal N γ f`, and the normalized Bochner Riesz
  potential `normalizedRieszBochner N γ f` scaled by `TauCeti.rieszPotentialConst N γ`;
* the weighted $L^1$ predicate `MemRieszWeightedL1 N γ f` for the measure
  $(1 + \lVert x \rVert)^{-(N - \gamma)} \, dx$;
* the composite operator `doubleRieszPotential N α β p q u` and the supersolution predicate
  `IsDoubleRieszSolution N α β p q u`.

We then prove:
1. the well-definedness characterization and everywhere-infinity dichotomy for Riesz potentials of
   order $\alpha \in (0, N)$;
2. origin-ball and pole-ball kernel lower bounds together with the quantitative annulus estimate on
   $B_{2R} \setminus B_R$;
3. strict a.e. positivity, global decay lower bounds $(1 + \lVert x \rVert)^{-(N - \beta)}$ and
   $(1 + \lVert x \rVert)^{-(N - \alpha)}$, weighted $L^1$ membership of $u^p$ and
   $(I_\beta * u^p) u^q$, local integrability of $u^p$, $u^q$, and $u^{(q - 1)/2}$ on balls, and
   annulus/liminf asymptotic lower bounds for nontrivial solutions;
4. nonexistence of nontrivial nonnegative solutions when $p \le \beta / (N - \alpha)$ or when
   $N < \alpha + \beta$ and $q \le \beta / (N - \alpha) - 1$.

## Main declarations

* `Papers.arxiv_2106_03581.rieszPotentialENN`, `Papers.arxiv_2106_03581.rieszPotentialOfReal`,
  `Papers.arxiv_2106_03581.normalizedRieszBochner`.
* `Papers.arxiv_2106_03581.MemRieszWeightedL1`, `Papers.arxiv_2106_03581.doubleRieszPotential`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution`.
* `Papers.arxiv_2106_03581.ae_rieszPotentialENN_lt_top_iff`,
  `Papers.arxiv_2106_03581.rieszPotentialENN_eq_top_of_not_ae_lt_top`,
  `Papers.arxiv_2106_03581.ae_rieszPotentialOfReal_lt_top_iff_memRieszWeightedL1`,
  `Papers.arxiv_2106_03581.rieszPotentialOfReal_eq_top_of_not_ae_lt_top`.
* `Papers.arxiv_2106_03581.rieszPotentialENN_ge_ball_origin`,
  `Papers.arxiv_2106_03581.rieszPotentialOfReal_ge_ball_origin`,
  `Papers.arxiv_2106_03581.rieszPotentialENN_ge_ball_self`,
  `Papers.arxiv_2106_03581.rieszPotentialOfReal_ge_ball_self`.
* `Papers.arxiv_2106_03581.exists_setLIntegral_annulus_rieszPotentialENN_rpow_ge`,
  `Papers.arxiv_2106_03581.exists_setLIntegral_annulus_rieszPotentialOfReal_rpow_ge`.
* `Papers.arxiv_2106_03581.IsDoubleRieszSolution.exists_inner_ge`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.exists_ae_ge`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.ae_pos`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.memRieszWeightedL1_rpow`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.lintegral_inner_mul_rpow_lt_top`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.memRieszWeightedL1_inner_mul_rpow`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.integrableOn_rpow_ball_left`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.integrableOn_rpow_ball_right`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.integrableOn_rpow_sub_one_div_two_ball`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.exists_annulus_integral_ge`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.liminf_mul_norm_rpow_pos`.
* `Papers.arxiv_2106_03581.eq_zero_ae_of_le_div_or_le_div_sub_one`.

## Source correspondence

* `\label{eqC}`, `\label{eqCdom}`, `\label{cd}`: `Papers.arxiv_2106_03581.rieszPotentialENN`,
  `Papers.arxiv_2106_03581.rieszPotentialOfReal`,
  `Papers.arxiv_2106_03581.normalizedRieszBochner`,
  `Papers.arxiv_2106_03581.MemRieszWeightedL1`, `Papers.arxiv_2106_03581.doubleRieszPotential`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution`.
* `\label{remark01}`, `\label{2lowint+}`, `\label{2lowint}`:
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.liminf_mul_norm_rpow_pos`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.exists_annulus_integral_ge`.
* `\label{leq}`, `\label{Rwell}`, `\label{Rup}`:
  `ae_rieszPotentialENN_lt_top_iff`, `rieszPotentialENN_eq_top_of_not_ae_lt_top`,
  `ae_rieszPotentialOfReal_lt_top_iff_memRieszWeightedL1_of_aestronglyMeasurable`,
  `ae_rieszPotentialOfReal_lt_top_iff_memRieszWeightedL1`,
  `rieszPotentialOfReal_eq_top_of_not_ae_lt_top` (in `Papers.arxiv_2106_03581`).
* `\label{Rlow}`: `Papers.arxiv_2106_03581.rieszPotentialENN_ge_ball_origin`,
  `Papers.arxiv_2106_03581.rieszPotentialOfReal_ge_ball_origin`,
  `Papers.arxiv_2106_03581.rieszPotentialENN_ge_ball_self`,
  `Papers.arxiv_2106_03581.rieszPotentialOfReal_ge_ball_self`.
* `\label{eq-quant}`, `\label{eRieszint}`:
  `Papers.arxiv_2106_03581.exists_setLIntegral_annulus_rieszPotentialENN_rpow_ge`,
  `Papers.arxiv_2106_03581.exists_setLIntegral_annulus_rieszPotentialOfReal_rpow_ge`,
  `Papers.arxiv_2106_03581.exists_setLIntegral_annulus_rieszPotentialOfReal_rpow_ge_ae`.
* `\label{2low}`, `\label{betalow}`, `\label{eup}`, `\label{eIbeta}`:
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.exists_inner_ge`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.exists_ae_ge`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.ae_pos`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.memRieszWeightedL1_rpow`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.lintegral_inner_mul_rpow_lt_top`,
  `Papers.arxiv_2106_03581.IsDoubleRieszSolution.memRieszWeightedL1_inner_mul_rpow`.
* `\label{p1}`: `Papers.arxiv_2106_03581.eq_zero_ae_of_le_div_or_le_div_sub_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_03581

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal

private lemma nontrivial_euclideanSpace_of_pos {N : ℕ} (hN : 0 < N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hfr : 0 < finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [finrank_euclideanSpace_fin]; exact hN
  exact Module.finrank_pos_iff.mp hfr

private lemma nontrivial_euclideanSpace_of_lt {N : ℕ} {γ : ℝ} (hγ₀ : 0 < γ)
    (hγN : γ < (N : ℝ)) : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  nontrivial_euclideanSpace_of_pos (Nat.cast_pos.mp (hγ₀.trans hγN))

private lemma one_add_norm_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 < 1 + ‖x‖ :=
  add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)

private lemma setLIntegral_le_mul_lintegral {N : ℕ} {s : Set (EuclideanSpace ℝ (Fin N))}
    (hs : MeasurableSet s) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hfg : ∀ x ∈ s, f x ≤ c * g x) :
    ∫⁻ x in s, f x ≤ c * ∫⁻ x, g x := by
  rw [← lintegral_const_mul' _ _ hc]
  exact (setLIntegral_mono' hs hfg).trans (lintegral_mono' Measure.restrict_le_self le_rfl)

/-! ### 1. Normalized Riesz potential operators -/

section Operators

/-- Normalized extended-nonnegative Riesz potential of order `γ` on `EuclideanSpace ℝ (Fin N)`:
`A_{N,γ} * ∫⁻ y, ‖x - y‖ₑ ^ (γ - N) * g y`, where `A_{N,γ} = TauCeti.rieszPotentialConst N γ`. -/
def rieszPotentialENN (N : ℕ) (γ : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ENNReal.ofReal (TauCeti.rieszPotentialConst N γ) *
    ∫⁻ y : EuclideanSpace ℝ (Fin N), ‖x - y‖ₑ ^ (γ - (N : ℝ)) * g y

theorem rieszPotentialENN_def (N : ℕ) (γ : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialENN N γ g x = ENNReal.ofReal (TauCeti.rieszPotentialConst N γ) *
      ∫⁻ y : EuclideanSpace ℝ (Fin N), ‖x - y‖ₑ ^ (γ - (N : ℝ)) * g y := by rfl

@[simp, grind =]
theorem rieszPotentialENN_zero (N : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialENN N γ 0 x = 0 := by simp [rieszPotentialENN_def]

/-- Scaling a nonnegative integrand by a finite constant `c` scales `rieszPotentialENN` by `c`. -/
theorem rieszPotentialENN_const_mul (N : ℕ) (γ : ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialENN N γ (fun y ↦ c * g y) x = c * rieszPotentialENN N γ g x := by
  rw [rieszPotentialENN_def, rieszPotentialENN_def]
  have hlin : ∫⁻ y : EuclideanSpace ℝ (Fin N), ‖x - y‖ₑ ^ (γ - (N : ℝ)) * (c * g y) =
      c * ∫⁻ y : EuclideanSpace ℝ (Fin N), ‖x - y‖ₑ ^ (γ - (N : ℝ)) * g y := by
    rw [← lintegral_const_mul' _ _ hc]; exact lintegral_congr fun y ↦ by ring
  rw [hlin]; ring

/-- Almost-everywhere monotonicity of `rieszPotentialENN`. -/
theorem rieszPotentialENN_mono_ae {N : ℕ} {γ : ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (h : g₁ ≤ᵐ[volume] g₂) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialENN N γ g₁ x ≤ rieszPotentialENN N γ g₂ x := by
  rw [rieszPotentialENN_def, rieszPotentialENN_def]
  exact mul_le_mul_right (lintegral_mono_ae (h.mono fun _ hy ↦ mul_le_mul_right hy _)) _

/-- Functions agreeing almost everywhere have the same `rieszPotentialENN`. -/
theorem rieszPotentialENN_congr_ae {N : ℕ} {γ : ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (h : g₁ =ᵐ[volume] g₂) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialENN N γ g₁ x = rieszPotentialENN N γ g₂ x :=
  le_antisymm (rieszPotentialENN_mono_ae h.le x) (rieszPotentialENN_mono_ae h.symm.le x)

/-- `rieszPotentialENN` equals `ENNReal.ofReal (TauCeti.rieszPotentialConst N γ)` times
`TauCeti.rieszPotential volume γ g`. -/
theorem rieszPotentialENN_eq_rieszConst_mul_rieszPotential (N : ℕ) (γ : ℝ)
    (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialENN N γ g x =
      ENNReal.ofReal (TauCeti.rieszPotentialConst N γ) * TauCeti.rieszPotential volume γ g x := by
  rw [rieszPotentialENN_def, TauCeti.rieszPotential_def, finrank_euclideanSpace_fin]
  simp only [eNorm_eq_self]

/-- `rieszPotentialENN` preserves almost-everywhere measurability. -/
theorem aemeasurable_rieszPotentialENN {N : ℕ} {γ : ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hg : AEMeasurable g volume) : AEMeasurable (rieszPotentialENN N γ g) volume := by
  rw [funext (rieszPotentialENN_eq_rieszConst_mul_rieszPotential N γ g)]
  exact (TauCeti.aemeasurable_rieszPotential (by simpa only [eNorm_eq_self] using hg)).const_mul _

/-- Normalized extended-nonnegative Riesz potential of a real-valued function `f` on
`EuclideanSpace ℝ (Fin N)`, defined via `ENNReal.ofReal ∘ f`. -/
def rieszPotentialOfReal (N : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  rieszPotentialENN N γ (fun y ↦ ENNReal.ofReal (f y)) x

theorem rieszPotentialOfReal_def (N : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialOfReal N γ f x = rieszPotentialENN N γ (fun y ↦ ENNReal.ofReal (f y)) x := by rfl

@[simp, grind =]
theorem rieszPotentialOfReal_zero (N : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialOfReal N γ 0 x = 0 := by simp [rieszPotentialOfReal_def, rieszPotentialENN_def]

/-- Nonnegative scalar homogeneity of `rieszPotentialOfReal`. -/
theorem rieszPotentialOfReal_const_mul (N : ℕ) (γ : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialOfReal N γ (fun y ↦ c * f y) x =
      ENNReal.ofReal c * rieszPotentialOfReal N γ f x := by
  rw [rieszPotentialOfReal_def, rieszPotentialOfReal_def,
    ← rieszPotentialENN_const_mul N γ ENNReal.ofReal_ne_top]
  exact rieszPotentialENN_congr_ae (.of_forall fun _ ↦ ENNReal.ofReal_mul hc) x

/-- Almost-everywhere monotonicity of `rieszPotentialOfReal`. -/
theorem rieszPotentialOfReal_mono_ae {N : ℕ} {γ : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : f₁ ≤ᵐ[volume] f₂) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialOfReal N γ f₁ x ≤ rieszPotentialOfReal N γ f₂ x :=
  rieszPotentialENN_mono_ae (h.mono fun _ hy ↦ ENNReal.ofReal_le_ofReal hy) x

/-- Functions agreeing almost everywhere have the same `rieszPotentialOfReal`. -/
theorem rieszPotentialOfReal_congr_ae {N : ℕ} {γ : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : f₁ =ᵐ[volume] f₂) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialOfReal N γ f₁ x = rieszPotentialOfReal N γ f₂ x :=
  rieszPotentialENN_congr_ae (h.mono fun _ hy ↦ congrArg ENNReal.ofReal hy) x

/-- For an almost-everywhere nonnegative real function `f`, `rieszPotentialOfReal N γ f` coincides
with `ENNReal.ofReal (TauCeti.rieszPotentialConst N γ) * TauCeti.rieszPotential volume γ f`. -/
theorem rieszPotentialOfReal_eq_rieszConst_mul_rieszPotential {N : ℕ} {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : 0 ≤ᵐ[volume] f) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialOfReal N γ f x =
      ENNReal.ofReal (TauCeti.rieszPotentialConst N γ) * TauCeti.rieszPotential volume γ f x := by
  rw [rieszPotentialOfReal_def, rieszPotentialENN_eq_rieszConst_mul_rieszPotential]; congr 1
  exact TauCeti.rieszPotential_congr_ae (hf.mono fun _ hy ↦ by
    rw [eNorm_eq_self, Real.eNorm_of_nonneg hy])

/-- `rieszPotentialOfReal` of an a.e. strongly measurable function is a.e. measurable. -/
theorem aemeasurable_rieszPotentialOfReal {N : ℕ} {γ : ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : AEStronglyMeasurable f volume) : AEMeasurable (rieszPotentialOfReal N γ f) volume :=
  aemeasurable_rieszPotentialENN hf.aemeasurable.ennreal_ofReal

/-- Normalized real-valued Bochner Riesz potential of order `γ` on `EuclideanSpace ℝ (Fin N)`:
`TauCeti.rieszPotentialConst N γ * TauCeti.rieszBochner volume γ f x`. -/
def normalizedRieszBochner (N : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  TauCeti.rieszPotentialConst N γ * TauCeti.rieszBochner volume γ f x

theorem normalizedRieszBochner_def (N : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    normalizedRieszBochner N γ f x =
      TauCeti.rieszPotentialConst N γ * TauCeti.rieszBochner volume γ f x := by rfl

@[simp, grind =]
theorem normalizedRieszBochner_zero (N : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    normalizedRieszBochner N γ 0 x = 0 := by simp [normalizedRieszBochner_def]

/-- Scalar homogeneity of `normalizedRieszBochner`. -/
@[simp, grind =]
theorem normalizedRieszBochner_smul (N : ℕ) (γ c : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    normalizedRieszBochner N γ (c • f) x = c * normalizedRieszBochner N γ f x := by
  rw [normalizedRieszBochner_def, normalizedRieszBochner_def, TauCeti.rieszBochner_smul]; ring

/-- Nonnegativity of `normalizedRieszBochner` for `0 < γ < N` and `0 ≤ᵐ[volume] f`. -/
theorem normalizedRieszBochner_nonneg {N : ℕ} {γ : ℝ} (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ))
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : 0 ≤ᵐ[volume] f) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ normalizedRieszBochner N γ f x := by
  rw [normalizedRieszBochner_def]
  exact mul_nonneg (TauCeti.rieszPotentialConst_pos hγ₀ hγN).le (TauCeti.rieszBochner_nonneg hf x)

/-- Functions agreeing almost everywhere have the same `normalizedRieszBochner`. -/
theorem normalizedRieszBochner_congr_ae {N : ℕ} {γ : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : f₁ =ᵐ[volume] f₂) (x : EuclideanSpace ℝ (Fin N)) :
    normalizedRieszBochner N γ f₁ x = normalizedRieszBochner N γ f₂ x := by
  rw [normalizedRieszBochner_def, normalizedRieszBochner_def, TauCeti.rieszBochner_congr_ae h]

/-- `normalizedRieszBochner` preserves `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_normalizedRieszBochner {N : ℕ} {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (normalizedRieszBochner N γ f) volume := by
  let E := EuclideanSpace ℝ (Fin N)
  have hk : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ (γ - (finrank ℝ E : ℝ)) := by fun_prop
  rw [funext (normalizedRieszBochner_def N γ f), funext (TauCeti.rieszBochner_def volume γ f)]
  exact (AEStronglyMeasurable.integral_prod_right'
    (hk.aestronglyMeasurable.mul hf.comp_snd)).const_mul _

/-- Pointwise `toReal` bridge from `rieszPotentialOfReal` to `normalizedRieszBochner` for
`0 < γ < N` and an a.e. nonnegative, a.e. strongly measurable function `f`. -/
theorem toReal_rieszPotentialOfReal_eq_normalizedRieszBochner {N : ℕ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ)) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_nonneg : 0 ≤ᵐ[volume] f)
    (x : EuclideanSpace ℝ (Fin N)) :
    (rieszPotentialOfReal N γ f x).toReal = normalizedRieszBochner N γ f x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_lt hγ₀ hγN
  rw [rieszPotentialOfReal_def, rieszPotentialENN_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (TauCeti.rieszPotentialConst_pos hγ₀ hγN).le, normalizedRieszBochner_def,
    TauCeti.rieszBochner_def, finrank_euclideanSpace_fin]
  congr 1
  have hk : Measurable fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (γ - (N : ℝ)) := by fun_prop
  have hprod_nn : 0 ≤ᵐ[volume] fun y ↦ ‖x - y‖ ^ (γ - (N : ℝ)) * f y :=
    hf_nonneg.mono fun y hy ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy
  rw [integral_eq_lintegral_of_nonneg_ae hprod_nn (hk.aestronglyMeasurable.mul hf_meas)]
  congr 1
  have hne : ∀ᵐ y ∂volume, y ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
  refine lintegral_congr_ae (hne.mono fun y hyx ↦ ?_)
  dsimp only
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← ofReal_norm,
    ENNReal.ofReal_rpow_of_pos hpos]

/-- Exact `ENNReal.ofReal` bridge from `normalizedRieszBochner` to `rieszPotentialOfReal` whenever
`0 < γ < N`, `f` is a.e. strongly measurable and a.e. nonnegative, and the potential is finite at
`x`. -/
theorem ofReal_normalizedRieszBochner_eq_rieszPotentialOfReal {N : ℕ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ)) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_nonneg : 0 ≤ᵐ[volume] f)
    {x : EuclideanSpace ℝ (Fin N)} (hfin : rieszPotentialOfReal N γ f x < ⊤) :
    ENNReal.ofReal (normalizedRieszBochner N γ f x) = rieszPotentialOfReal N γ f x := by
  rw [← toReal_rieszPotentialOfReal_eq_normalizedRieszBochner hγ₀ hγN hf_meas hf_nonneg x,
    ENNReal.ofReal_toReal hfin.ne]

end Operators

/-! ### 2. Weighted `L¹` space and double Riesz supersolutions -/

section WeightedL1AndSolutions

/-- Membership in the Riesz-weighted integrable space
$L^1((1 + \lVert x \rVert)^{-(N - \gamma)} \, dx, \mathbb{R}^N)$. -/
def MemRieszWeightedL1 (N : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ f x * (1 + ‖x‖) ^ (-((N : ℝ) - γ))) volume

theorem memRieszWeightedL1_def (N : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemRieszWeightedL1 N γ f ↔
      Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ f x * (1 + ‖x‖) ^ (-((N : ℝ) - γ)))
        volume := by rfl

@[simp]
theorem memRieszWeightedL1_zero (N : ℕ) (γ : ℝ) : MemRieszWeightedL1 N γ 0 := by
  simp [MemRieszWeightedL1]

/-- `MemRieszWeightedL1` respects almost-everywhere equality. -/
theorem MemRieszWeightedL1.congr_ae {N : ℕ} {γ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf : MemRieszWeightedL1 N γ f₁)
    (h : f₁ =ᵐ[volume] f₂) : MemRieszWeightedL1 N γ f₂ :=
  Integrable.congr hf (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Any function in `MemRieszWeightedL1 N γ` is a.e. strongly measurable. -/
theorem MemRieszWeightedL1.aestronglyMeasurable {N : ℕ} {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : MemRieszWeightedL1 N γ f) :
    AEStronglyMeasurable f volume := by
  let E := EuclideanSpace ℝ (Fin N)
  have hw : Continuous fun x : E ↦ (1 + ‖x‖) ^ ((N : ℝ) - γ) :=
    Continuous.rpow_const (continuous_const.add continuous_norm) fun x ↦
      Or.inl (one_add_norm_pos x).ne'
  refine (hf.1.mul hw.aestronglyMeasurable).congr (.of_forall fun x ↦ ?_)
  change f x * (1 + ‖x‖) ^ (-((N : ℝ) - γ)) * (1 + ‖x‖) ^ ((N : ℝ) - γ) = f x
  rw [mul_assoc, ← Real.rpow_add (one_add_norm_pos x), neg_add_cancel, Real.rpow_zero, mul_one]

/-- Any function in `MemRieszWeightedL1 N γ` is locally integrable on `ℝ^N`. -/
theorem MemRieszWeightedL1.locallyIntegrable {N : ℕ} {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : MemRieszWeightedL1 N γ f) :
    LocallyIntegrable f volume := by
  let E := EuclideanSpace ℝ (Fin N)
  rw [locallyIntegrable_iff]
  intro K hK
  have hw : ContinuousOn (fun x : E ↦ (1 + ‖x‖) ^ ((N : ℝ) - γ)) K :=
    (Continuous.rpow_const (continuous_const.add continuous_norm) fun x ↦
      Or.inl (one_add_norm_pos x).ne').continuousOn
  refine (hf.integrableOn.mul_continuousOn hw hK).congr_fun (fun x _ ↦ ?_) hK.measurableSet
  dsimp only
  rw [mul_assoc, ← Real.rpow_add (one_add_norm_pos x), neg_add_cancel, Real.rpow_zero, mul_one]

/-- Any function in `MemRieszWeightedL1 N γ` is integrable on every ball `ball 0 R`. -/
theorem MemRieszWeightedL1.integrableOn_ball {N : ℕ} {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : MemRieszWeightedL1 N γ f) (R : ℝ) :
    IntegrableOn f (ball 0 R) volume :=
  (hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set
    ball_subset_closedBall

/-- Characterization of `MemRieszWeightedL1 N γ f` via the extended Lebesgue integral for a.e.
nonnegative, a.e. strongly measurable functions. -/
theorem memRieszWeightedL1_iff_lintegral_lt_top {N : ℕ} {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_nonneg : 0 ≤ᵐ[volume] f) :
    MemRieszWeightedL1 N γ f ↔
      ∫⁻ x : EuclideanSpace ℝ (Fin N),
        ENNReal.ofReal (f x) * ENNReal.ofReal ((1 + ‖x‖) ^ (-((N : ℝ) - γ))) < ⊤ := by
  let E := EuclideanSpace ℝ (Fin N)
  rw [memRieszWeightedL1_def]
  have hw : Measurable fun x : E ↦ (1 + ‖x‖) ^ (-((N : ℝ) - γ)) := by fun_prop
  have hm : AEStronglyMeasurable (fun x : E ↦ f x * (1 + ‖x‖) ^ (-((N : ℝ) - γ))) volume :=
    hf_meas.mul hw.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] fun x : E ↦ f x * (1 + ‖x‖) ^ (-((N : ℝ) - γ)) :=
    hf_nonneg.mono fun x hx ↦ mul_nonneg hx (Real.rpow_nonneg (one_add_norm_pos x).le _)
  rw [Integrable, and_iff_right hm, hasFiniteIntegral_iff_ofReal hnn,
    lintegral_congr_ae (hf_nonneg.mono fun _ hx ↦ ENNReal.ofReal_mul hx)]

/-- Composite double Riesz potential operator
$x \mapsto I_\alpha * ((I_\beta * u^p) u^q)(x)$ valued in `ℝ≥0∞`. -/
def doubleRieszPotential (N : ℕ) (α β p q : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  rieszPotentialENN N α
    (fun y ↦ rieszPotentialOfReal N β (fun z ↦ u z ^ p) y * ENNReal.ofReal (u y ^ q)) x

theorem doubleRieszPotential_def (N : ℕ) (α β p q : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    doubleRieszPotential N α β p q u x = rieszPotentialENN N α
      (fun y ↦ rieszPotentialOfReal N β (fun z ↦ u z ^ p) y * ENNReal.ofReal (u y ^ q)) x := by
  rfl

@[simp, grind =]
theorem doubleRieszPotential_zero (N : ℕ) (α β : ℝ) {p : ℝ} (hp : 0 < p) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    doubleRieszPotential N α β p q 0 x = 0 := by
  simp [doubleRieszPotential_def, Real.zero_rpow hp.ne', rieszPotentialOfReal_def,
    rieszPotentialENN_def]

/-- `doubleRieszPotential` respects almost-everywhere equality. -/
theorem doubleRieszPotential_congr_ae {N : ℕ} {α β p q : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ} (h : u₁ =ᵐ[volume] u₂)
    (x : EuclideanSpace ℝ (Fin N)) :
    doubleRieszPotential N α β p q u₁ x = doubleRieszPotential N α β p q u₂ x := by
  rw [doubleRieszPotential_def, doubleRieszPotential_def]
  have hp_eq : (fun z ↦ u₁ z ^ p) =ᵐ[volume] (fun z ↦ u₂ z ^ p) :=
    h.mono fun _ hz ↦ congrArg (· ^ p) hz
  refine rieszPotentialENN_congr_ae (h.mono fun y hy ↦ ?_) x
  rw [rieszPotentialOfReal_congr_ae hp_eq y, hy]

/-- Nonnegative scalar homogeneity of `doubleRieszPotential` with exponent `p + q` for `p > 0`,
`q > 0`, and a.e. nonnegative functions. -/
theorem doubleRieszPotential_const_mul {N : ℕ} {α β p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {c : ℝ} (hc : 0 ≤ c) {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : 0 ≤ᵐ[volume] u)
    (x : EuclideanSpace ℝ (Fin N)) :
    doubleRieszPotential N α β p q (fun y ↦ c * u y) x =
      ENNReal.ofReal (c ^ (p + q)) * doubleRieszPotential N α β p q u x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have h0 : (fun y : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ) * u y) = 0 := funext fun _ ↦ zero_mul _
    rw [h0, doubleRieszPotential_zero N α β hp q x, Real.zero_rpow (add_pos hp hq).ne']; simp
  rw [doubleRieszPotential_def, doubleRieszPotential_def,
    ← rieszPotentialENN_const_mul N α ENNReal.ofReal_ne_top]
  have hp_ae : (fun z ↦ (c * u z) ^ p) =ᵐ[volume] fun z ↦ c ^ p * u z ^ p :=
    hu.mono fun _ hz ↦ Real.mul_rpow hc_pos.le hz
  refine rieszPotentialENN_congr_ae (hu.mono fun y hy ↦ ?_) x
  rw [rieszPotentialOfReal_congr_ae hp_ae y, rieszPotentialOfReal_const_mul N β (by positivity),
    Real.mul_rpow hc_pos.le hy, ENNReal.ofReal_mul (by positivity), Real.rpow_add hc_pos,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- `doubleRieszPotential` preserves `AEMeasurable` for a.e. strongly measurable inputs. -/
theorem aemeasurable_doubleRieszPotential {N : ℕ} {α β p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : AEStronglyMeasurable u volume) :
    AEMeasurable (doubleRieszPotential N α β p q u) volume :=
  aemeasurable_rieszPotentialENN
    ((aemeasurable_rieszPotentialOfReal
      (hu.aemeasurable.pow_const p).aestronglyMeasurable).mul
      (hu.aemeasurable.pow_const q).ennreal_ofReal)

/-- Predicate asserting that `u` is a nonnegative locally integrable solution to the double Riesz
potential inequality $u \ge I_\alpha * ((I_\beta * u^p) u^q)$ a.e. in $\mathbb{R}^N$, with the
right-hand side finite a.e. in $\mathbb{R}^N$. -/
def IsDoubleRieszSolution (N : ℕ) (α β p q : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  LocallyIntegrable u volume ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
    (∀ᵐ x ∂volume, doubleRieszPotential N α β p q u x < ⊤) ∧
    (∀ᵐ x ∂volume, doubleRieszPotential N α β p q u x ≤ ENNReal.ofReal (u x))

@[simp, grind =]
theorem isDoubleRieszSolution_iff {N : ℕ} {α β p q : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsDoubleRieszSolution N α β p q u ↔ LocallyIntegrable u volume ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, doubleRieszPotential N α β p q u x < ⊤) ∧
      (∀ᵐ x ∂volume, doubleRieszPotential N α β p q u x ≤ ENNReal.ofReal (u x)) := by rfl

theorem IsDoubleRieszSolution.locallyIntegrable {N : ℕ} {α β p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    LocallyIntegrable u volume := hu.1
theorem IsDoubleRieszSolution.aestronglyMeasurable {N : ℕ} {α β p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    AEStronglyMeasurable u volume := hu.1.aestronglyMeasurable
theorem IsDoubleRieszSolution.nonneg_ae {N : ℕ} {α β p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    ∀ᵐ x ∂volume, 0 ≤ u x := hu.2.1
theorem IsDoubleRieszSolution.dom_ae {N : ℕ} {α β p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    ∀ᵐ x ∂volume, doubleRieszPotential N α β p q u x < ⊤ := hu.2.2.1
theorem IsDoubleRieszSolution.le_ae {N : ℕ} {α β p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    ∀ᵐ x ∂volume, doubleRieszPotential N α β p q u x ≤ ENNReal.ofReal (u x) := hu.2.2.2

/-- The zero function is a solution of the double Riesz potential inequality for `p > 0`. -/
theorem isDoubleRieszSolution_zero (N : ℕ) (α β : ℝ) {p : ℝ} (hp : 0 < p) (q : ℝ) :
    IsDoubleRieszSolution N α β p q 0 :=
  ⟨locallyIntegrable_const 0, .of_forall fun _ ↦ le_rfl,
    .of_forall fun _ ↦ by simp [hp], .of_forall fun _ ↦ by simp [hp]⟩

/-- `IsDoubleRieszSolution` is invariant under almost-everywhere equality. -/
theorem IsDoubleRieszSolution.congr_ae {N : ℕ} {α β p q : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u₁)
    (h : u₁ =ᵐ[volume] u₂) : IsDoubleRieszSolution N α β p q u₂ := by
  refine ⟨hu.locallyIntegrable.congr h, ?_, ?_, ?_⟩
  · filter_upwards [hu.nonneg_ae, h] with _ hx hxeq; rwa [← hxeq]
  · filter_upwards [hu.dom_ae] with x hx; rwa [← doubleRieszPotential_congr_ae h x]
  · filter_upwards [hu.le_ae, h] with x hx hxeq
    rwa [← doubleRieszPotential_congr_ae h x, ← hxeq]

end WeightedL1AndSolutions

/-! ### 3. Well-definedness characterization and everywhere-infinity dichotomy -/

section Dichotomy

private lemma mul_weighted_lintegral_le_rieszPotentialENN {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin N)) :
    ENNReal.ofReal (TauCeti.rieszPotentialConst N α * (1 + ‖x‖) ^ (-((N : ℝ) - α))) *
      (∫⁻ y : EuclideanSpace ℝ (Fin N),
        g y * ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α)))) ≤
      rieszPotentialENN N α g x := by
  have hA : 0 < TauCeti.rieszPotentialConst N α := TauCeti.rieszPotentialConst_pos hα₀ hαN
  have hsub : α - (N : ℝ) < 0 := sub_neg.mpr hαN
  rw [rieszPotentialENN_def, ENNReal.ofReal_mul hA.le, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg hsub]
    rcases eq_or_ne (g x) 0 with hg0 | hg0
    · simp [hg0]
    · rw [ENNReal.top_mul hg0]; exact le_top
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hprod_le : ‖x - y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
      linarith [norm_sub_le x y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]
    have hrpow : ((1 + ‖x‖) * (1 + ‖y‖)) ^ (α - (N : ℝ)) ≤ ‖x - y‖ ^ (α - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos hprod_le hsub.le
    have hsplit : ((1 + ‖x‖) * (1 + ‖y‖)) ^ (α - (N : ℝ)) =
        (1 + ‖x‖) ^ (-((N : ℝ) - α)) * (1 + ‖y‖) ^ (-((N : ℝ) - α)) := by
      rw [show α - (N : ℝ) = -((N : ℝ) - α) by ring,
        Real.mul_rpow (one_add_norm_pos x).le (one_add_norm_pos y).le]
    have henn : ENNReal.ofReal ((1 + ‖x‖) ^ (-((N : ℝ) - α))) *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α))) ≤ ‖x - y‖ₑ ^ (α - (N : ℝ)) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (one_add_norm_pos x).le _), ← hsplit]
      exact ENNReal.ofReal_le_ofReal hrpow
    calc ENNReal.ofReal ((1 + ‖x‖) ^ (-((N : ℝ) - α))) *
          (g y * ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α))))
        = g y * (ENNReal.ofReal ((1 + ‖x‖) ^ (-((N : ℝ) - α))) *
            ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α)))) := by ring
      _ ≤ g y * ‖x - y‖ₑ ^ (α - (N : ℝ)) := mul_le_mul_right henn (g y)
      _ = ‖x - y‖ₑ ^ (α - (N : ℝ)) * g y := mul_comm _ _

private lemma weighted_lintegral_lt_top_of_rieszPotentialENN_lt_top {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {x : EuclideanSpace ℝ (Fin N)} (hx : rieszPotentialENN N α g x < ⊤) :
    ∫⁻ y : EuclideanSpace ℝ (Fin N), g y * ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α))) < ⊤ := by
  have hle := mul_weighted_lintegral_le_rieszPotentialENN hα₀ hαN g x
  have hc_ne :
      ENNReal.ofReal (TauCeti.rieszPotentialConst N α * (1 + ‖x‖) ^ (-((N : ℝ) - α))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (TauCeti.rieszPotentialConst_pos hα₀ hαN)
      (Real.rpow_pos_of_pos (one_add_norm_pos x) _))).ne'
  by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hc_ne] at hle
  exact (hle.trans_lt hx).false

private lemma exists_measurable_le_forall_lintegral_mul_eq (N : ℕ)
    (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) :
    ∃ g' : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable g' ∧ g' ≤ g ∧
      ∀ k : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable k → (∀ᵐ y ∂volume, k y < ⊤) →
        ∫⁻ y, k y * g y = ∫⁻ y, k y * g' y := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨g', hg'_meas, hg'_le, hg'_set⟩ := exists_measurable_le_forall_setLIntegral_eq volume g
  have hmax : ∀ h : E → ℝ≥0∞, Measurable h → h ≤ g → h ≤ᵐ[volume] g' := by
    intro h hh_meas hhg
    rw [EventuallyLE, ae_iff]
    have hsub : {y : E | ¬ h y ≤ g' y} ⊆
        ⋃ (M : ℕ) (R : ℕ), {y ∈ ball (0 : E) (R + 1) | g' y ≤ M ∧ ¬ h y ≤ g' y} := by
      intro y hy
      rw [mem_ofPred_eq, not_le] at hy
      have hlt_top : g' y < ⊤ := hy.trans_le le_top
      obtain ⟨M, hM⟩ := exists_nat_ge (g' y).toReal
      obtain ⟨R, hR⟩ := exists_nat_gt ‖y‖
      refine mem_iUnion₂.mpr ⟨M, R, ?_, ?_, hy.not_ge⟩
      · simpa [mem_ball, dist_zero_right] using hR.trans (by linarith)
      · rw [← ENNReal.ofReal_toReal hlt_top.ne]
        exact (ENNReal.ofReal_le_ofReal hM).trans (by simp)
    refine measure_mono_null hsub (measure_iUnion_null fun M ↦ measure_iUnion_null fun R ↦ ?_)
    set t : Set E := {y ∈ ball (0 : E) (R + 1) | g' y ≤ M}
    have ht_meas : MeasurableSet t :=
      measurableSet_ball.inter (measurableSet_le hg'_meas measurable_const)
    have hvol_t : volume t < ⊤ :=
      (measure_mono (fun _ hy ↦ hy.1 : t ⊆ ball (0 : E) (R + 1))).trans_lt measure_ball_lt_top
    have ht_fin : ∫⁻ y in t, g' y ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' ht_meas fun y hy ↦ hy.2)
      rw [setLIntegral_const]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) hvol_t.ne
    have hle_int : ∫⁻ y in t, max (g' y) (h y) ≤ ∫⁻ y in t, g' y := by
      rw [← hg'_set t]; exact lintegral_mono fun y ↦ max_le (hg'_le y) (hhg y)
    have hae_eq : g' =ᵐ[volume.restrict t] fun y ↦ max (g' y) (h y) :=
      ae_eq_of_ae_le_of_lintegral_le (.of_forall fun _ ↦ le_max_left _ _) ht_fin
        (hg'_meas.max hh_meas).aemeasurable.restrict hle_int
    rw [EventuallyEq, ae_restrict_iff' ht_meas, ae_iff] at hae_eq
    refine measure_mono_null (fun y hy ↦ ?_) hae_eq
    rw [mem_ofPred_eq]; exact fun himp ↦ hy.2.2 (himp ⟨hy.1, hy.2.1⟩ ▸ le_max_right _ _)
  refine ⟨g', hg'_meas, hg'_le, fun k hk_meas hk_fin ↦
    le_antisymm ?_ (lintegral_mono fun y ↦ mul_le_mul_right (hg'_le y) (k y))⟩
  rw [lintegral_eq_nnreal]; refine iSup₂_le fun ψ hψ ↦ ?_
  rw [← SimpleFunc.lintegral_eq_lintegral, SimpleFunc.coe_map]
  set h : E → ℝ≥0∞ := fun y ↦ if k y = 0 ∨ k y = ⊤ then 0 else (ψ y : ℝ≥0∞) / k y
  have hh_meas : Measurable h :=
    Measurable.ite ((hk_meas (measurableSet_singleton 0)).union
      (hk_meas (measurableSet_singleton ⊤))) measurable_const
      (ψ.measurable.coe_nnreal_ennreal.div hk_meas)
  have hhg : h ≤ g := fun y ↦ by
    dsimp only [h]; split_ifs with hk0
    · exact zero_le
    · push Not at hk0
      rw [ENNReal.div_le_iff_le_mul (.inl hk0.1) (.inl hk0.2), mul_comm]; exact hψ y
  refine lintegral_mono_ae ((hmax h hh_meas hhg).and hk_fin |>.mono fun y ⟨hy_le, hy_top⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  rcases eq_or_ne (k y) 0 with hk0 | hk0
  · exact (by simpa [hk0] using hψ y : (ψ y : ℝ≥0∞) ≤ 0).trans zero_le
  · have hy_div : (ψ y : ℝ≥0∞) / k y ≤ g' y := by simpa [h, hk0, hy_top.ne] using hy_le
    rwa [ENNReal.div_le_iff_le_mul (.inl hk0) (.inl hy_top.ne), mul_comm] at hy_div

/-- For `0 < α < N` and an a.e. measurable `g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞`,
`rieszPotentialENN N α g` is finite almost everywhere if and only if `g` has finite integral
against `(1 + ‖y‖) ^ (-(N - α))`. -/
theorem ae_rieszPotentialENN_lt_top_iff {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hg : AEMeasurable g volume) :
    (∀ᵐ x ∂volume, rieszPotentialENN N α g x < ⊤) ↔
      ∫⁻ y : EuclideanSpace ℝ (Fin N),
        g y * ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α))) < ⊤ := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := nontrivial_euclideanSpace_of_lt hα₀ hαN
  have hN : (0 : ℝ) < (N : ℝ) := hα₀.trans hαN
  constructor
  · intro hae
    obtain ⟨x₀, hx₀⟩ := hae.exists
    exact weighted_lintegral_lt_top_of_rieszPotentialENN_lt_top hα₀ hαN hx₀
  · intro hI
    suffices hballs : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ ball (0 : E) ((n : ℝ) + 1) →
        rieszPotentialENN N α g x < ⊤ by
      rw [← ae_all_iff] at hballs
      filter_upwards [hballs] with x hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact hx n (by simpa [mem_ball, dist_zero_right] using hn.trans (by linarith))
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    have hg_ball : ∫⁻ y in ball (0 : E) (2 * R), g y < ⊤ := by
      refine (setLIntegral_le_mul_lintegral measurableSet_ball ENNReal.ofReal_ne_top
        (c := ENNReal.ofReal ((1 + 2 * R) ^ ((N : ℝ) - α))) fun y hy ↦ ?_).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI)
      have hy_norm : ‖y‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hy
      have hw_le : (1 + 2 * R) ^ (-((N : ℝ) - α)) ≤ (1 + ‖y‖) ^ (-((N : ℝ) - α)) :=
        Real.rpow_le_rpow_of_nonpos (one_add_norm_pos y) (by linarith)
          (neg_nonpos.mpr (sub_pos.mpr hαN).le)
      have h1 : (1 : ℝ) ≤ (1 + 2 * R) ^ ((N : ℝ) - α) * (1 + ‖y‖) ^ (-((N : ℝ) - α)) :=
        calc (1 : ℝ) = (1 + 2 * R) ^ ((N : ℝ) - α) * (1 + 2 * R) ^ (-((N : ℝ) - α)) := by
              rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
          _ ≤ (1 + 2 * R) ^ ((N : ℝ) - α) * (1 + ‖y‖) ^ (-((N : ℝ) - α)) :=
              mul_le_mul_of_nonneg_left hw_le (by positivity)
      calc g y = g y * 1 := (mul_one _).symm
        _ ≤ g y * ENNReal.ofReal ((1 + 2 * R) ^ ((N : ℝ) - α) * (1 + ‖y‖) ^ (-((N : ℝ) - α))) :=
            mul_le_mul_right (ENNReal.one_le_ofReal.mpr h1) (g y)
        _ = ENNReal.ofReal ((1 + 2 * R) ^ ((N : ℝ) - α)) *
              (g y * ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α)))) := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
    have hk_meas : Measurable fun p : E × E ↦ ‖p.1 - p.2‖ₑ ^ (α - (N : ℝ)) := by fun_prop
    have hnear_int : ∫⁻ x in ball (0 : E) R,
        ∫⁻ y in ball (0 : E) (2 * R), ‖x - y‖ₑ ^ (α - (N : ℝ)) * g y < ⊤ := by
      rw [lintegral_lintegral_swap (hk_meas.aemeasurable.mul hg.restrict.comp_snd)]
      set κ : ℝ := α / (N : ℝ)
      have hκ0 : 0 < κ := div_pos hα₀ hN
      have hκ1 : κ ≤ 1 := (div_le_one hN).mpr hαN.le
      set K : ℝ≥0∞ :=
        ENNReal.ofReal (κ⁻¹ * volume.real (ball (0 : E) 1) ^ (1 - κ)) * volume (ball (0 : E) R) ^ κ
      have hK_lt : K < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hκ0.le measure_ball_lt_top.ne)
      refine (le_trans ?_ (le_of_eq (lintegral_const_mul'' K hg.restrict))).trans_lt
        (ENNReal.mul_lt_top hK_lt hg_ball)
      refine lintegral_mono_ae ((ae_lt_top' hg.restrict hg_ball.ne).mono fun y hy_top ↦ ?_)
      rw [lintegral_mul_const' _ _ hy_top.ne, mul_comm _ (g y), mul_comm K (g y)]
      refine mul_le_mul_right ?_ (g y)
      have hexp : α - (N : ℝ) = (finrank ℝ E : ℝ) * (κ - 1) := by
        rw [finrank_euclideanSpace_fin]; dsimp only [κ]; field_simp [hN.ne']
      rw [show ∫⁻ x in ball (0 : E) R, ‖x - y‖ₑ ^ (α - (N : ℝ)) =
          ∫⁻ x in ball (0 : E) R, ‖y - x‖ₑ ^ ((finrank ℝ E : ℝ) * (κ - 1)) from
        lintegral_congr fun x ↦ by rw [eNorm_sub_rev, hexp]]
      exact TauCeti.setLIntegral_enorm_sub_rpow_le hκ0 hκ1 measurableSet_ball y
    have hnear_ae := ae_lt_top'
      (hk_meas.aemeasurable.mul hg.restrict.comp_snd).lintegral_prod_right' hnear_int.ne
    rw [ae_restrict_iff' measurableSet_ball] at hnear_ae
    filter_upwards [hnear_ae] with x hx hmem
    have hfar_x : ∫⁻ y in (ball (0 : E) (2 * R))ᶜ, ‖x - y‖ₑ ^ (α - (N : ℝ)) * g y < ⊤ := by
      have hx_norm : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hmem
      refine (setLIntegral_le_mul_lintegral measurableSet_ball.compl ENNReal.ofReal_ne_top
        (c := ENNReal.ofReal (3 ^ ((N : ℝ) - α))) fun y hy ↦ ?_).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI)
      have hy_norm : 2 * R ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hy
      have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
        calc ‖y‖ = ‖y - x + x‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
          _ = ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]
      have hxy_pos : 0 < ‖x - y‖ := by linarith
      have hrpow : (3 * ‖x - y‖) ^ (-((N : ℝ) - α)) ≤ (1 + ‖y‖) ^ (-((N : ℝ) - α)) :=
        Real.rpow_le_rpow_of_nonpos (one_add_norm_pos y) (by linarith)
          (neg_nonpos.mpr (sub_pos.mpr hαN).le)
      have hk_le : ‖x - y‖ ^ (α - (N : ℝ)) ≤
          3 ^ ((N : ℝ) - α) * (1 + ‖y‖) ^ (-((N : ℝ) - α)) := by
        rw [show ‖x - y‖ ^ (α - (N : ℝ)) = 3 ^ ((N : ℝ) - α) * (3 * ‖x - y‖) ^ (-((N : ℝ) - α)) by
          rw [Real.mul_rpow (by norm_num) hxy_pos.le, show α - (N : ℝ) = -((N : ℝ) - α) by ring,
            ← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]]
        exact mul_le_mul_of_nonneg_left hrpow (by positivity)
      calc ‖x - y‖ₑ ^ (α - (N : ℝ)) * g y
          = g y * ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ))) := by
            rw [mul_comm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxy_pos]
        _ ≤ g y * ENNReal.ofReal (3 ^ ((N : ℝ) - α) * (1 + ‖y‖) ^ (-((N : ℝ) - α))) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hk_le) (g y)
        _ = ENNReal.ofReal (3 ^ ((N : ℝ) - α)) *
              (g y * ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α)))) := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
    rw [rieszPotentialENN_def, ← lintegral_add_compl _ measurableSet_ball]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hx hmem, hfar_x⟩)

/-- Dichotomy for `rieszPotentialENN`: for `0 < α < N`, if `rieszPotentialENN N α g` fails to be
finite almost everywhere, then it equals `⊤` at every point of `EuclideanSpace ℝ (Fin N)`. -/
theorem rieszPotentialENN_eq_top_of_not_ae_lt_top {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hnot : ¬ ∀ᵐ x ∂volume, rieszPotentialENN N α g x < ⊤)
    (x : EuclideanSpace ℝ (Fin N)) : rieszPotentialENN N α g x = ⊤ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_lt hα₀ hαN
  obtain ⟨g', hg'_meas, _, hg'_eq⟩ := exists_measurable_le_forall_lintegral_mul_eq N g
  have hpot_eq : ∀ z, rieszPotentialENN N α g z = rieszPotentialENN N α g' z := fun z ↦ by
    rw [rieszPotentialENN_def, rieszPotentialENN_def]; congr 1
    refine hg'_eq (fun y ↦ ‖z - y‖ₑ ^ (α - (N : ℝ))) (by fun_prop) ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z)] with y hy
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))]
    exact ENNReal.ofReal_lt_top
  by_contra hx_ne
  have hI := weighted_lintegral_lt_top_of_rieszPotentialENN_lt_top hα₀ hαN
    ((hpot_eq x) ▸ lt_top_iff_ne_top.mpr hx_ne)
  have hae' := (ae_rieszPotentialENN_lt_top_iff hα₀ hαN hg'_meas.aemeasurable).mpr hI
  exact hnot (hae'.mono fun z hz ↦ by rwa [hpot_eq z])

/-- Almost-everywhere finiteness of `rieszPotentialOfReal N α f` is equivalent to
`MemRieszWeightedL1 N α f` for `0 < α < N` and an a.e. strongly measurable, a.e. nonnegative
function `f`. -/
theorem ae_rieszPotentialOfReal_lt_top_iff_memRieszWeightedL1_of_aestronglyMeasurable
    {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_nonneg : 0 ≤ᵐ[volume] f) :
    (∀ᵐ x ∂volume, rieszPotentialOfReal N α f x < ⊤) ↔ MemRieszWeightedL1 N α f := by
  rw [memRieszWeightedL1_iff_lintegral_lt_top hf_meas hf_nonneg]
  exact ae_rieszPotentialENN_lt_top_iff hα₀ hαN hf_meas.aemeasurable.ennreal_ofReal

/-- For `0 < α < N` and a nonnegative measurable function `f : ℝ^N → ℝ`, the Riesz potential
`rieszPotentialOfReal N α f` is finite almost everywhere if and only if `f` belongs to
`MemRieszWeightedL1 N α`. -/
theorem ae_rieszPotentialOfReal_lt_top_iff_memRieszWeightedL1
    {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    (∀ᵐ x ∂volume, rieszPotentialOfReal N α f x < ⊤) ↔ MemRieszWeightedL1 N α f :=
  ae_rieszPotentialOfReal_lt_top_iff_memRieszWeightedL1_of_aestronglyMeasurable hα₀ hαN
    hf_meas.aestronglyMeasurable (.of_forall hf_nonneg)

/-- For `0 < α < N` and a nonnegative function `f : ℝ^N → ℝ`, if `rieszPotentialOfReal N α f`
fails to be finite almost everywhere, then it equals `⊤` everywhere on `ℝ^N`. -/
theorem rieszPotentialOfReal_eq_top_of_not_ae_lt_top
    {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hnot : ¬ ∀ᵐ x ∂volume, rieszPotentialOfReal N α f x < ⊤)
    (x : EuclideanSpace ℝ (Fin N)) : rieszPotentialOfReal N α f x = ⊤ := by
  have heq : ∀ z, rieszPotentialOfReal N α f z =
      rieszPotentialENN N α (fun y ↦ ‖f y‖ₑ) z := fun z ↦ by
    rw [rieszPotentialOfReal_eq_rieszConst_mul_rieszPotential (.of_forall hf_nonneg) z,
      rieszPotentialENN_eq_rieszConst_mul_rieszPotential, TauCeti.rieszPotential_enorm]
  rw [heq x]
  exact rieszPotentialENN_eq_top_of_not_ae_lt_top hα₀ hαN
    (fun hae ↦ hnot (hae.mono fun z hz ↦ by rwa [heq z])) x

end Dichotomy

/-! ### 4. Kernel lower bounds and quantitative annulus estimate -/

section KernelAndAnnulusBounds

/-- Origin-ball lower bound for `rieszPotentialENN`: for `0 < α < N` and `x ≠ 0`,
`I_α * g(x) ≥ (A_α * 2 ^ (-(N - α)) / ‖x‖ ^ (N - α)) * ∫⁻ y in ball 0 ‖x‖, g y`. -/
theorem rieszPotentialENN_ge_ball_origin {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ENNReal.ofReal (TauCeti.rieszPotentialConst N α * 2 ^ (-((N : ℝ) - α)) / ‖x‖ ^ ((N : ℝ) - α)) *
      ∫⁻ y in ball 0 ‖x‖, g y ≤ rieszPotentialENN N α g x := by
  have hA : 0 < TauCeti.rieszPotentialConst N α := TauCeti.rieszPotentialConst_pos hα₀ hαN
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : TauCeti.rieszPotentialConst N α * 2 ^ (-((N : ℝ) - α)) / ‖x‖ ^ ((N : ℝ) - α) =
      TauCeti.rieszPotentialConst N α * (2 * ‖x‖) ^ (α - (N : ℝ)) := by
    rw [show α - (N : ℝ) = -((N : ℝ) - α) by ring, Real.mul_rpow (by norm_num) hx_pos.le,
      Real.rpow_neg hx_pos.le, div_eq_mul_inv, mul_assoc]
  rw [hc, ENNReal.ofReal_mul hA.le, mul_assoc, rieszPotentialENN_def]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_).trans
    (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hy_lt : ‖y‖ < ‖x‖ := by simpa [mem_ball, dist_zero_right] using hy
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy_lt.ne (by rw [h]))
  have hrpow : (2 * ‖x‖) ^ (α - (N : ℝ)) ≤ ‖x - y‖ ^ (α - (N : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hxy_pos (by linarith [norm_sub_le x y]) (sub_neg.mpr hαN).le
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxy_pos, mul_comm _ (g y), mul_comm _ (g y)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hrpow) (g y)

/-- Origin-ball lower bound for `rieszPotentialOfReal` on `ball 0 ‖x‖` (`x ≠ 0`). -/
theorem rieszPotentialOfReal_ge_ball_origin {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_nonneg : ∀ y, 0 ≤ f y) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0)
    (hf_int : IntegrableOn f (ball 0 ‖x‖) volume) :
    ENNReal.ofReal (TauCeti.rieszPotentialConst N α * 2 ^ (-((N : ℝ) - α)) / ‖x‖ ^ ((N : ℝ) - α) *
      ∫ y in ball 0 ‖x‖, f y) ≤ rieszPotentialOfReal N α f x := by
  have hA : 0 < TauCeti.rieszPotentialConst N α := TauCeti.rieszPotentialConst_pos hα₀ hαN
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nonneg)]
  exact rieszPotentialENN_ge_ball_origin hα₀ hαN (fun y ↦ ENNReal.ofReal (f y)) hx

/-- Pole-ball lower bound for `rieszPotentialENN`: for `0 < α < N` and `0 < R`,
`I_α * g(x) ≥ (A_α / R ^ (N - α)) * ∫⁻ y in ball x R, g y`. -/
theorem rieszPotentialENN_ge_ball_self {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (TauCeti.rieszPotentialConst N α / R ^ ((N : ℝ) - α)) *
      ∫⁻ y in ball x R, g y ≤ rieszPotentialENN N α g x := by
  have hA : 0 < TauCeti.rieszPotentialConst N α := TauCeti.rieszPotentialConst_pos hα₀ hαN
  have hsub : α - (N : ℝ) < 0 := sub_neg.mpr hαN
  have hc : TauCeti.rieszPotentialConst N α / R ^ ((N : ℝ) - α) =
      TauCeti.rieszPotentialConst N α * R ^ (α - (N : ℝ)) := by
    rw [show α - (N : ℝ) = -((N : ℝ) - α) by ring, Real.rpow_neg hR.le, div_eq_mul_inv]
  rw [hc, ENNReal.ofReal_mul hA.le, mul_assoc, rieszPotentialENN_def]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_).trans
    (lintegral_mono' Measure.restrict_le_self le_rfl)
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg hsub]
    rcases eq_or_ne (g x) 0 with hg0 | hg0
    · simp [hg0]
    · rw [ENNReal.top_mul hg0]; exact le_top
  · have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hxy_le : ‖x - y‖ ≤ R := by
      have hd : dist y x < R := mem_ball.mp hy; rw [dist_comm, dist_eq_norm] at hd; exact hd.le
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxy_pos, mul_comm _ (g y), mul_comm _ (g y)]
    exact mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le hsub.le)) (g y)

/-- Pole-ball lower bound for `rieszPotentialOfReal` on `ball x R` (`0 < R`). -/
theorem rieszPotentialOfReal_ge_ball_self {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_nonneg : ∀ y, 0 ≤ f y) (x : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R)
    (hf_int : IntegrableOn f (ball x R) volume) :
    ENNReal.ofReal (TauCeti.rieszPotentialConst N α / R ^ ((N : ℝ) - α) * ∫ y in ball x R, f y) ≤
      rieszPotentialOfReal N α f x := by
  have hA : 0 < TauCeti.rieszPotentialConst N α := TauCeti.rieszPotentialConst_pos hα₀ hαN
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nonneg)]
  exact rieszPotentialENN_ge_ball_self hα₀ hαN (fun y ↦ ENNReal.ofReal (f y)) x hR

private lemma volume_annulus_eq {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    volume (ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) \ ball 0 R) =
      ENNReal.ofReal (((2 : ℝ) ^ N - 1) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) * R ^ (N : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := nontrivial_euclideanSpace_of_pos hN
  have hsum := measure_inter_add_sdiff (μ := volume) (ball (0 : E) (2 * R))
    (measurableSet_ball (x := (0 : E)) (ε := R))
  rw [inter_eq_self_of_subset_right (ball_subset_ball (by linarith))] at hsum
  have hdiff : volume (ball (0 : E) (2 * R) \ ball 0 R) =
      volume (ball (0 : E) (2 * R)) - volume (ball (0 : E) R) := by
    rw [← hsum, ENNReal.add_sub_cancel_left measure_ball_lt_top.ne]
  rw [hdiff, Measure.addHaar_ball volume (0 : E) (by positivity : 0 ≤ 2 * R),
    Measure.addHaar_ball volume (0 : E) hR.le, finrank_euclideanSpace_fin,
    ← ofReal_measureReal (μ := volume) (s := ball (0 : E) 1) measure_ball_lt_top.ne]
  have hω : 0 ≤ volume.real (ball (0 : E) 1) := measureReal_nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) hω), Real.rpow_natCast]
  congr 1; rw [mul_pow]; ring

/-- Quantitative annulus lower bound for `rieszPotentialENN`: for `0 < α < N` and `0 < θ`, there
exists `C > 0` independent of `g` and `R` such that for all `g` and `R > 0`,
`C * R ^ (N - (N - α) * θ) * (∫⁻ y in ball 0 R, g y) ^ θ ≤ ∫⁻ x in B_{2R} \ B_R, (I_α * g) ^ θ`. -/
theorem exists_setLIntegral_annulus_rieszPotentialENN_rpow_ge {N : ℕ} {α θ : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hθ : 0 < θ) :
    ∃ C > 0, ∀ (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) (R : ℝ), 0 < R →
      ENNReal.ofReal (C * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ)) * (∫⁻ y in ball 0 R, g y) ^ θ ≤
        ∫⁻ x in ball 0 (2 * R) \ ball 0 R, rieszPotentialENN N α g x ^ θ := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := nontrivial_euclideanSpace_of_lt hα₀ hαN
  have hN : 0 < N := Nat.cast_pos.mp (hα₀.trans hαN)
  have hA : 0 < TauCeti.rieszPotentialConst N α := TauCeti.rieszPotentialConst_pos hα₀ hαN
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have h2N : (1 : ℝ) < (2 : ℝ) ^ N := one_lt_pow₀ one_lt_two hN.ne'
  set k₀ : ℝ := TauCeti.rieszPotentialConst N α * 4 ^ (-((N : ℝ) - α))
  have hk₀ : 0 < k₀ := mul_pos hA (by positivity)
  set C : ℝ := k₀ ^ θ * (((2 : ℝ) ^ N - 1) * volume.real (ball (0 : E) 1))
  refine ⟨C, mul_pos (Real.rpow_pos_of_pos hk₀ θ) (mul_pos (sub_pos.mpr h2N) hω), fun g R hR ↦ ?_⟩
  have hpt : ∀ x ∈ ball (0 : E) (2 * R) \ ball 0 R,
      ENNReal.ofReal (k₀ ^ θ * R ^ (-(((N : ℝ) - α) * θ))) * (∫⁻ y in ball 0 R, g y) ^ θ ≤
        rieszPotentialENN N α g x ^ θ := fun x hx ↦ by
    have hx_lt : ‖x‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hx.1
    have hx_ge : R ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hx.2
    have hpow_le : (2 * R) ^ (-((N : ℝ) - α)) ≤ ‖x‖ ^ (-((N : ℝ) - α)) :=
      Real.rpow_le_rpow_of_nonpos (hR.trans_le hx_ge) hx_lt.le (neg_nonpos.mpr (sub_pos.mpr hαN).le)
    have h4 : (4 : ℝ) ^ (-((N : ℝ) - α)) = 2 ^ (-((N : ℝ) - α)) * 2 ^ (-((N : ℝ) - α)) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hcoef : k₀ * R ^ (-((N : ℝ) - α)) ≤
        TauCeti.rieszPotentialConst N α * 2 ^ (-((N : ℝ) - α)) / ‖x‖ ^ ((N : ℝ) - α) := by
      calc k₀ * R ^ (-((N : ℝ) - α))
          = TauCeti.rieszPotentialConst N α * 2 ^ (-((N : ℝ) - α)) *
              (2 * R) ^ (-((N : ℝ) - α)) := by
            dsimp only [k₀]; rw [h4, Real.mul_rpow (by norm_num) hR.le]; ring
        _ ≤ TauCeti.rieszPotentialConst N α * 2 ^ (-((N : ℝ) - α)) * ‖x‖ ^ (-((N : ℝ) - α)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = TauCeti.rieszPotentialConst N α * 2 ^ (-((N : ℝ) - α)) / ‖x‖ ^ ((N : ℝ) - α) := by
            rw [Real.rpow_neg (norm_nonneg x), div_eq_mul_inv]
    have hbase := (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef)
      (lintegral_mono_set (ball_subset_ball hx_ge))).trans
      (rieszPotentialENN_ge_ball_origin hα₀ hαN g (norm_pos_iff.mp (hR.trans_le hx_ge)))
    rw [show ENNReal.ofReal (k₀ ^ θ * R ^ (-(((N : ℝ) - α) * θ))) * (∫⁻ y in ball 0 R, g y) ^ θ =
        (ENNReal.ofReal (k₀ * R ^ (-((N : ℝ) - α))) * ∫⁻ y in ball 0 R, g y) ^ θ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ.le,
        Real.mul_rpow hk₀.le (by positivity), ← Real.rpow_mul hR.le]; ring_nf]
    exact ENNReal.rpow_le_rpow hbase hθ.le
  refine le_of_eq_of_le ?_ (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt)
  rw [setLIntegral_const, volume_annulus_eq hN hR, show C * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) =
      (k₀ ^ θ * R ^ (-(((N : ℝ) - α) * θ))) *
        (((2 : ℝ) ^ N - 1) * volume.real (ball (0 : E) 1) * R ^ (N : ℝ)) by
    dsimp only [C]; rw [show R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) =
      R ^ (-(((N : ℝ) - α) * θ)) * R ^ (N : ℝ) by rw [← Real.rpow_add hR]; congr 1; ring]; ring,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- Quantitative annulus lower bound for `rieszPotentialOfReal` on a.e. nonnegative functions in
`MemRieszWeightedL1 N α`. -/
theorem exists_setLIntegral_annulus_rieszPotentialOfReal_rpow_ge_ae {N : ℕ} {α θ : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hθ : 0 < θ) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ),
      (0 ≤ᵐ[volume] f) → MemRieszWeightedL1 N α f → ∀ (R : ℝ), 0 < R →
        ENNReal.ofReal (C * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) * (∫ y in ball 0 R, f y) ^ θ) ≤
          ∫⁻ x in ball 0 (2 * R) \ ball 0 R, rieszPotentialOfReal N α f x ^ θ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_setLIntegral_annulus_rieszPotentialENN_rpow_ge hα₀ hαN hθ
  refine ⟨C, hC_pos, fun f hf_nn hf_mem R hR ↦ ?_⟩
  rw [ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg_of_ae hf_nn) hθ.le,
    ofReal_integral_eq_lintegral_ofReal (hf_mem.integrableOn_ball R) (ae_restrict_of_ae hf_nn)]
  exact hC (fun y ↦ ENNReal.ofReal (f y)) R hR

/-- Quantitative annulus lower bound for `rieszPotentialOfReal`: for `0 < α < N` and `0 < θ`,
there exists `C > 0` such that for every nonnegative `f ∈ MemRieszWeightedL1 N α` and `R > 0`,
`C * R ^ (N - (N - α) * θ) * (∫ y in ball 0 R, f y) ^ θ ≤ ∫⁻ x in B_{2R} \ B_R, (I_α * f) ^ θ`. -/
theorem exists_setLIntegral_annulus_rieszPotentialOfReal_rpow_ge {N : ℕ} {α θ : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hθ : 0 < θ) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ x, 0 ≤ f x) → MemRieszWeightedL1 N α f → ∀ (R : ℝ), 0 < R →
        ENNReal.ofReal (C * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) * (∫ y in ball 0 R, f y) ^ θ) ≤
          ∫⁻ x in ball 0 (2 * R) \ ball 0 R, rieszPotentialOfReal N α f x ^ θ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_setLIntegral_annulus_rieszPotentialOfReal_rpow_ge_ae hα₀ hαN hθ
  exact ⟨C, hC_pos, fun f hf_nn hf_mem R hR ↦ hC f (.of_forall hf_nn) hf_mem R hR⟩

end KernelAndAnnulusBounds

/-! ### 5. Positivity, lower bounds, integrability, and asymptotic growth of solutions -/

section NontrivialSolutions

private lemma not_ae_eq_zero_of_ae_pos {N : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpos : ∀ᵐ x ∂volume, 0 < u x) : ¬ (u =ᵐ[volume] 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_lt hα₀ hαN
  intro hzero
  have hfalse : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), False := by
    filter_upwards [hpos, hzero] with _ hx hx0; exact hx.ne' hx0
  rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  have hball := measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) one_pos
  simp [hfalse] at hball

private lemma exists_ball_lintegral_rpow_pos {N : ℕ} (r : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu_nn : 0 ≤ᵐ[volume] u) (hne : ¬ (u =ᵐ[volume] 0)) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      0 < ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin N)) R₀, ENNReal.ofReal (u z ^ r) := by
  let E := EuclideanSpace ℝ (Fin N)
  have htot_pos : 0 < ∫⁻ z : E, ENNReal.ofReal (u z ^ r) := by
    rw [pos_iff_ne_zero]; intro h0
    have hae0 := (lintegral_eq_zero_iff' (hu_meas.aemeasurable.pow_const r).ennreal_ofReal).mp h0
    refine hne ?_
    filter_upwards [hu_nn, hae0] with z hz_nn hz0
    rcases hz_nn.eq_or_lt with hz_eq | hz_pos
    · exact hz_eq.symm
    · exact absurd hz0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hz_pos r)).ne'
  have hunion : (⋃ n : ℕ, ball (0 : E) ((n : ℝ) + 1)) = univ := by
    ext z; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖; exact ⟨n, hn.trans (by linarith)⟩
  have hmono : Monotone fun n : ℕ ↦ ball (0 : E) ((n : ℝ) + 1) := fun _ _ hij ↦
    ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1)
  rw [← setLIntegral_univ, ← hunion,
    setLIntegral_iUnion_of_directed _ (directed_of_isDirected_le hmono), lt_iSup_iff] at htot_pos
  obtain ⟨n, hn⟩ := htot_pos
  exact ⟨(n : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) n], hn⟩

private lemma exists_rieszPotentialENN_ge_of_ball_pos {N : ℕ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ)) {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (hg_pos : 0 < ∫⁻ z in ball 0 R₀, g z) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin N),
      ENNReal.ofReal (c * (1 + ‖x‖) ^ (-((N : ℝ) - γ))) ≤ rieszPotentialENN N γ g x := by
  have hA : 0 < TauCeti.rieszPotentialConst N γ := TauCeti.rieszPotentialConst_pos hγ₀ hγN
  set m : ℝ≥0∞ := min 1 (∫⁻ z in ball 0 R₀, g z)
  have hm_top : m ≠ ⊤ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  have hm_real_pos : 0 < m.toReal := ENNReal.toReal_pos (lt_min zero_lt_one hg_pos).ne' hm_top
  set c : ℝ := TauCeti.rieszPotentialConst N γ * R₀ ^ (-((N : ℝ) - γ)) * m.toReal
  refine ⟨c, mul_pos (mul_pos hA (by positivity)) hm_real_pos, fun x ↦ ?_⟩
  have hpos1 : 0 < 1 + ‖x‖ := one_add_norm_pos x
  have hrad_pos : 0 < R₀ * (1 + ‖x‖) := mul_pos (zero_lt_one.trans_le hR₀) hpos1
  have hsub : ball (0 : EuclideanSpace ℝ (Fin N)) R₀ ⊆ ball x (R₀ * (1 + ‖x‖)) := by
    intro z hz
    have hz_lt : ‖z‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hz
    rw [mem_ball, dist_eq_norm]
    linarith [show ‖z - x‖ ≤ ‖x‖ + ‖z‖ by simpa [norm_sub_rev] using norm_sub_le x z,
      le_mul_of_one_le_left (norm_nonneg x) hR₀]
  calc ENNReal.ofReal (c * (1 + ‖x‖) ^ (-((N : ℝ) - γ)))
      = ENNReal.ofReal
          (TauCeti.rieszPotentialConst N γ / (R₀ * (1 + ‖x‖)) ^ ((N : ℝ) - γ)) * m := by
        have halg : c * (1 + ‖x‖) ^ (-((N : ℝ) - γ)) =
            (TauCeti.rieszPotentialConst N γ / (R₀ * (1 + ‖x‖)) ^ ((N : ℝ) - γ)) * m.toReal := by
          dsimp only [c]
          rw [Real.mul_rpow (by positivity) hpos1.le, Real.rpow_neg (by positivity : 0 ≤ R₀),
            Real.rpow_neg hpos1.le, div_eq_mul_inv, mul_inv]; ring
        rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hm_top]
    _ ≤ ENNReal.ofReal (TauCeti.rieszPotentialConst N γ / (R₀ * (1 + ‖x‖)) ^ ((N : ℝ) - γ)) *
          ∫⁻ z in ball x (R₀ * (1 + ‖x‖)), g z :=
        mul_le_mul_right ((min_le_right _ _).trans (lintegral_mono_set hsub)) _
    _ ≤ rieszPotentialENN N γ g x := rieszPotentialENN_ge_ball_self hγ₀ hγN g x hrad_pos

/-- Global inner Riesz potential lower bound for any nontrivial nonnegative solution `u` when
`0 < β < N`: there exists `c > 0` such that `c * (1 + ‖x‖) ^ (-(N - β)) ≤ I_β * u^p(x)` for all
`x ∈ ℝ^N`. -/
theorem IsDoubleRieszSolution.exists_inner_ge {N : ℕ} {α β p q : ℝ}
    (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u)
    (hne : ¬ (u =ᵐ[volume] 0)) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin N),
      ENNReal.ofReal (c * (1 + ‖x‖) ^ (-((N : ℝ) - β))) ≤
        rieszPotentialOfReal N β (fun z ↦ u z ^ p) x := by
  obtain ⟨R₀, hR₀, hpos⟩ :=
    exists_ball_lintegral_rpow_pos p hu.aestronglyMeasurable hu.nonneg_ae hne
  exact exists_rieszPotentialENN_ge_of_ball_pos hβ₀ hβN hR₀ hpos

/-- Natural algebraic lower bound for any nontrivial nonnegative solution `u` when `0 < α < N` and
`0 < β < N`: there exists `c > 0` such that `c * (1 + ‖x‖) ^ (-(N - α)) ≤ u x` a.e. on `ℝ^N`. -/
theorem IsDoubleRieszSolution.exists_ae_ge {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u)
    (hne : ¬ (u =ᵐ[volume] 0)) :
    ∃ c > 0, ∀ᵐ x ∂volume, c * (1 + ‖x‖) ^ (-((N : ℝ) - α)) ≤ u x := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hu.exists_inner_ge hβ₀ hβN hne
  obtain ⟨R₁, hR₁, hq_pos⟩ :=
    exists_ball_lintegral_rpow_pos q hu.aestronglyMeasurable hu.nonneg_ae hne
  have hG_pos : 0 < ∫⁻ y in ball 0 R₁,
      rieszPotentialOfReal N β (fun z ↦ u z ^ p) y * ENNReal.ofReal (u y ^ q) := by
    have hlow : ENNReal.ofReal (c₁ * (1 + R₁) ^ (-((N : ℝ) - β))) *
          ∫⁻ y in ball 0 R₁, ENNReal.ofReal (u y ^ q) ≤
        ∫⁻ y in ball 0 R₁,
          rieszPotentialOfReal N β (fun z ↦ u z ^ p) y * ENNReal.ofReal (u y ^ q) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
      have hy_lt : ‖y‖ < R₁ := by simpa [mem_ball, dist_zero_right] using hy
      have hw : (1 + R₁) ^ (-((N : ℝ) - β)) ≤ (1 + ‖y‖) ^ (-((N : ℝ) - β)) :=
        Real.rpow_le_rpow_of_nonpos (one_add_norm_pos y) (by linarith)
          (neg_nonpos.mpr (sub_pos.mpr hβN).le)
      have hcy := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw hc₁_pos.le)).trans (hc₁ y)
      rw [mul_comm _ (ENNReal.ofReal (u y ^ q)), mul_comm _ (ENNReal.ofReal (u y ^ q))]
      exact mul_le_mul_right hcy _
    have hR₁_pos : 0 < 1 + R₁ := by linarith
    exact lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hq_pos.ne') hlow
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_rieszPotentialENN_ge_of_ball_pos hα₀ hαN hR₁ hG_pos
  refine ⟨c₂, hc₂_pos, ?_⟩
  filter_upwards [hu.nonneg_ae, hu.le_ae] with x hx_nn hx_le
  exact (ENNReal.ofReal_le_ofReal_iff hx_nn).mp ((hc₂ x).trans hx_le)

/-- For `0 < α < N` and `0 < β < N`, any nontrivial nonnegative solution `u` is strictly positive
almost everywhere on `ℝ^N`. -/
theorem IsDoubleRieszSolution.ae_pos {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u)
    (hne : ¬ (u =ᵐ[volume] 0)) : ∀ᵐ x ∂volume, 0 < u x := by
  obtain ⟨c, hc_pos, hc⟩ := hu.exists_ae_ge hα₀ hαN hβ₀ hβN hne
  filter_upwards [hc] with x hx
  exact lt_of_lt_of_le (mul_pos hc_pos (Real.rpow_pos_of_pos (one_add_norm_pos x) _)) hx

/-- Weighted extended-Lebesgue finiteness of `(I_β * u^p) u^q` against `(1 + ‖y‖) ^ (-(N - α))`
for any solution `u` when `0 < α < N`. -/
theorem IsDoubleRieszSolution.lintegral_inner_mul_rpow_lt_top {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    ∫⁻ y : EuclideanSpace ℝ (Fin N),
      rieszPotentialOfReal N β (fun z ↦ u z ^ p) y * ENNReal.ofReal (u y ^ q) *
        ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α))) < ⊤ :=
  (ae_rieszPotentialENN_lt_top_iff hα₀ hαN
    ((aemeasurable_rieszPotentialOfReal
      (hu.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable).mul
      (hu.aestronglyMeasurable.aemeasurable.pow_const q).ennreal_ofReal)).mp hu.dom_ae

/-- For `0 < α < N`, `0 < β < N`, and `p > 0`, any solution `u` has `I_β * u^p < ⊤` a.e. -/
theorem IsDoubleRieszSolution.ae_inner_lt_top {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ)) (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    ∀ᵐ y ∂volume, rieszPotentialOfReal N β (fun z ↦ u z ^ p) y < ⊤ := by
  by_cases h0 : u =ᵐ[volume] 0
  · have hp0 : (fun z ↦ u z ^ p) =ᵐ[volume] 0 :=
      h0.mono fun _ hz ↦ by simp [hz, Real.zero_rpow hp.ne']
    filter_upwards with y
    rw [rieszPotentialOfReal_congr_ae hp0 y, rieszPotentialOfReal_zero]; exact ENNReal.zero_lt_top
  · have hlin := hu.lintegral_inner_mul_rpow_lt_top hα₀ hαN
    have hm : AEMeasurable
        (fun y ↦ rieszPotentialOfReal N β (fun z ↦ u z ^ p) y * ENNReal.ofReal (u y ^ q) *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α)))) volume :=
      ((aemeasurable_rieszPotentialOfReal
        (hu.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable).mul
        (hu.aestronglyMeasurable.aemeasurable.pow_const q).ennreal_ofReal).mul (by fun_prop)
    filter_upwards [ae_lt_top' hm hlin.ne, hu.ae_pos hα₀ hαN hβ₀ hβN h0] with y hy hy_pos
    have huq_ne : ENNReal.ofReal (u y ^ q) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hy_pos q)).ne'
    have hw_ne : ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (one_add_norm_pos y) _)).ne'
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul huq_ne, ENNReal.top_mul hw_ne] at hy; exact hy.false

/-- Weighted $L^1$ integrability of `u ^ p` against `(1 + ‖x‖) ^ (-(N - β))` for any solution `u`
when `0 < α < N`, `0 < β < N`, and `p > 0`. -/
theorem IsDoubleRieszSolution.memRieszWeightedL1_rpow {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ)) (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    MemRieszWeightedL1 N β (fun x ↦ u x ^ p) :=
  (ae_rieszPotentialOfReal_lt_top_iff_memRieszWeightedL1_of_aestronglyMeasurable hβ₀ hβN
    (hu.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
    (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p)).mp
    (hu.ae_inner_lt_top hα₀ hαN hβ₀ hβN hp)

/-- Weighted $L^1$ integrability of the real composite integrand
`y ↦ normalizedRieszBochner N β (fun z ↦ u z ^ p) y * u y ^ q` against
`(1 + ‖y‖) ^ (-(N - α))` for any solution `u` when `0 < α < N`, `0 < β < N`, and `p > 0`. -/
theorem IsDoubleRieszSolution.memRieszWeightedL1_inner_mul_rpow {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ)) (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    MemRieszWeightedL1 N α
      (fun y ↦ normalizedRieszBochner N β (fun z ↦ u z ^ p) y * u y ^ q) := by
  have hp_meas : AEStronglyMeasurable (fun z ↦ u z ^ p) volume :=
    (hu.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
  have hp_nn : 0 ≤ᵐ[volume] fun z ↦ u z ^ p := hu.nonneg_ae.mono fun _ hz ↦ Real.rpow_nonneg hz p
  have hcomb_meas : AEStronglyMeasurable
      (fun y ↦ normalizedRieszBochner N β (fun z ↦ u z ^ p) y * u y ^ q) volume :=
    (aestronglyMeasurable_normalizedRieszBochner hp_meas).mul
      (hu.aestronglyMeasurable.aemeasurable.pow_const q).aestronglyMeasurable
  have hcomb_nn : 0 ≤ᵐ[volume]
      fun y ↦ normalizedRieszBochner N β (fun z ↦ u z ^ p) y * u y ^ q :=
    hu.nonneg_ae.mono fun y hy ↦ mul_nonneg (normalizedRieszBochner_nonneg hβ₀ hβN hp_nn y)
      (Real.rpow_nonneg hy q)
  rw [memRieszWeightedL1_iff_lintegral_lt_top hcomb_meas hcomb_nn]
  have hae_eq : (fun y ↦ ENNReal.ofReal
        (normalizedRieszBochner N β (fun z ↦ u z ^ p) y * u y ^ q) *
        ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α)))) =ᵐ[volume]
      fun y ↦ rieszPotentialOfReal N β (fun z ↦ u z ^ p) y * ENNReal.ofReal (u y ^ q) *
        ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α))) := by
    filter_upwards [hu.ae_inner_lt_top hα₀ hαN hβ₀ hβN hp] with y hy_fin
    rw [ENNReal.ofReal_mul (normalizedRieszBochner_nonneg hβ₀ hβN hp_nn y),
      ofReal_normalizedRieszBochner_eq_rieszPotentialOfReal hβ₀ hβN hp_meas hp_nn hy_fin]
  rw [lintegral_congr_ae hae_eq]; exact hu.lintegral_inner_mul_rpow_lt_top hα₀ hαN

/-- For `0 < α < N`, `0 < β < N`, and `p > 0`, `doubleRieszPotential N α β p q u x` agrees
everywhere with
`rieszPotentialOfReal N α (fun y ↦ normalizedRieszBochner N β (fun z ↦ u z ^ p) y * u y ^ q) x`. -/
theorem IsDoubleRieszSolution.doubleRieszPotential_eq_rieszPotentialOfReal {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ)) (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u)
    (x : EuclideanSpace ℝ (Fin N)) :
    doubleRieszPotential N α β p q u x = rieszPotentialOfReal N α
      (fun y ↦ normalizedRieszBochner N β (fun z ↦ u z ^ p) y * u y ^ q) x := by
  have hp_meas : AEStronglyMeasurable (fun z ↦ u z ^ p) volume :=
    (hu.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
  have hp_nn : 0 ≤ᵐ[volume] fun z ↦ u z ^ p := hu.nonneg_ae.mono fun _ hz ↦ Real.rpow_nonneg hz p
  rw [doubleRieszPotential_def, rieszPotentialOfReal_def]
  refine rieszPotentialENN_congr_ae ?_ x
  filter_upwards [hu.ae_inner_lt_top hα₀ hαN hβ₀ hβN hp] with y hy_fin
  rw [ENNReal.ofReal_mul (normalizedRieszBochner_nonneg hβ₀ hβN hp_nn y),
    ofReal_normalizedRieszBochner_eq_rieszPotentialOfReal hβ₀ hβN hp_meas hp_nn hy_fin]

/-- Local integrability of `u ^ p` on `ball 0 R` for any solution `u` (`0 < α, β < N`, `p > 0`). -/
theorem IsDoubleRieszSolution.integrableOn_rpow_ball_left {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ)) (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) (R : ℝ) :
    IntegrableOn (fun x ↦ u x ^ p) (ball 0 R) volume :=
  (hu.memRieszWeightedL1_rpow hα₀ hαN hβ₀ hβN hp).integrableOn_ball R

/-- Local integrability of `u ^ q` on `ball 0 R` for any solution `u` (`0 < α, β < N`, `q > 0`). -/
theorem IsDoubleRieszSolution.integrableOn_rpow_ball_right {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ)) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) (R : ℝ) :
    IntegrableOn (fun x ↦ u x ^ q) (ball 0 R) volume := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.mpr hR]
  by_cases h0 : u =ᵐ[volume] 0
  · refine integrableOn_zero.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae h0] with _ hx; simp [hx, Real.zero_rpow hq.ne']
  · obtain ⟨c₁, hc₁_pos, hc₁⟩ := hu.exists_inner_ge hβ₀ hβN h0
    refine ⟨(hu.aestronglyMeasurable.aemeasurable.pow_const q).aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_of_ae hu.nonneg_ae).mono fun _ hx ↦
      Real.rpow_nonneg hx q)]
    set M : ℝ := (c₁ * (1 + R) ^ (-((N : ℝ) - β)) * (1 + R) ^ (-((N : ℝ) - α)))⁻¹
    have hM_nn : 0 ≤ M := by positivity
    refine (setLIntegral_le_mul_lintegral measurableSet_ball ENNReal.ofReal_ne_top
      (c := ENNReal.ofReal M) fun x hx ↦ ?_).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.lintegral_inner_mul_rpow_lt_top hα₀ hαN))
    have hx_lt : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hx
    have hwβ : (1 + R) ^ (-((N : ℝ) - β)) ≤ (1 + ‖x‖) ^ (-((N : ℝ) - β)) :=
      Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
        (neg_nonpos.mpr (sub_pos.mpr hβN).le)
    have hwα : (1 + R) ^ (-((N : ℝ) - α)) ≤ (1 + ‖x‖) ^ (-((N : ℝ) - α)) :=
      Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
        (neg_nonpos.mpr (sub_pos.mpr hαN).le)
    have hden : 0 < c₁ * (1 + R) ^ (-((N : ℝ) - β)) * (1 + R) ^ (-((N : ℝ) - α)) := by positivity
    have h1 : (1 : ℝ) ≤ M * (c₁ * (1 + ‖x‖) ^ (-((N : ℝ) - β))) * (1 + ‖x‖) ^ (-((N : ℝ) - α)) := by
      calc (1 : ℝ) = M * (c₁ * (1 + R) ^ (-((N : ℝ) - β)) * (1 + R) ^ (-((N : ℝ) - α))) :=
            (inv_mul_cancel₀ hden.ne').symm
        _ ≤ M * (c₁ * (1 + ‖x‖) ^ (-((N : ℝ) - β)) * (1 + ‖x‖) ^ (-((N : ℝ) - α))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hwβ hc₁_pos.le) hwα
              (by positivity) (mul_nonneg hc₁_pos.le (Real.rpow_nonneg (one_add_norm_pos x).le _)))
              hM_nn
        _ = M * (c₁ * (1 + ‖x‖) ^ (-((N : ℝ) - β))) * (1 + ‖x‖) ^ (-((N : ℝ) - α)) := by ring
    calc ENNReal.ofReal (u x ^ q)
        = ENNReal.ofReal (u x ^ q) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal (u x ^ q) * ENNReal.ofReal
            (M * (c₁ * (1 + ‖x‖) ^ (-((N : ℝ) - β))) * (1 + ‖x‖) ^ (-((N : ℝ) - α))) :=
          mul_le_mul_right (ENNReal.one_le_ofReal.mpr h1) _
      _ = ENNReal.ofReal M * (ENNReal.ofReal (c₁ * (1 + ‖x‖) ^ (-((N : ℝ) - β))) *
            ENNReal.ofReal (u x ^ q) * ENNReal.ofReal ((1 + ‖x‖) ^ (-((N : ℝ) - α)))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hM_nn
            (mul_nonneg hc₁_pos.le (Real.rpow_nonneg (one_add_norm_pos x).le _))),
            ENNReal.ofReal_mul hM_nn]; ring
      _ ≤ ENNReal.ofReal M * (rieszPotentialOfReal N β (fun z ↦ u z ^ p) x *
            ENNReal.ofReal (u x ^ q) * ENNReal.ofReal ((1 + ‖x‖) ^ (-((N : ℝ) - α)))) :=
          mul_le_mul_right (mul_le_mul' (mul_le_mul' (hc₁ x) le_rfl) le_rfl) _

/-- Local integrability of `u ^ ((q - 1) / 2)` on every ball `ball 0 R` for any nontrivial
nonnegative solution `u` (covering negative, zero, and positive exponents `(q - 1) / 2`). -/
theorem IsDoubleRieszSolution.integrableOn_rpow_sub_one_div_two_ball {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ)) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u)
    (hne : ¬ (u =ᵐ[volume] 0)) (R : ℝ) :
    IntegrableOn (fun x ↦ u x ^ ((q - 1) / 2)) (ball 0 R) volume := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.mpr hR]
  have hm : AEStronglyMeasurable (fun x ↦ u x ^ ((q - 1) / 2)) (volume.restrict (ball 0 R)) :=
    (hu.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable.restrict
  rcases le_or_gt q 1 with hq1 | hq1
  · obtain ⟨c, hc_pos, hc⟩ := hu.exists_ae_ge hα₀ hαN hβ₀ hβN hne
    refine Integrable.mono' (integrableOn_const measure_ball_lt_top.ne
      (C := (c * (1 + R) ^ (-((N : ℝ) - α))) ^ ((q - 1) / 2))) hm ?_
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem measurableSet_ball] with x hx hx_ball
    have hx_lt : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hx_ball
    have hlow : c * (1 + R) ^ (-((N : ℝ) - α)) ≤ u x :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
        (neg_nonpos.mpr (sub_pos.mpr hαN).le)) hc_pos.le).trans hx
    have hpos_low : 0 < c * (1 + R) ^ (-((N : ℝ) - α)) := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos_low.le.trans hlow) _)]
    exact Real.rpow_le_rpow_of_nonpos hpos_low hlow
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq1) zero_le_two)
  · refine Integrable.mono' ((integrableOn_const measure_ball_lt_top.ne (C := (1 : ℝ))).add
      (hu.integrableOn_rpow_ball_right hα₀ hαN hβ₀ hβN hq R)) hm ?_
    filter_upwards [ae_restrict_of_ae hu.nonneg_ae] with x hx_nn
    rw [Pi.add_apply, Real.norm_of_nonneg (Real.rpow_nonneg hx_nn _)]
    rcases le_or_gt (u x) 1 with hx1 | hx1
    · linarith [Real.rpow_le_one hx_nn hx1 (div_nonneg (sub_nonneg.mpr hq1.le) zero_le_two),
        Real.rpow_nonneg hx_nn q]
    · linarith [Real.rpow_le_rpow_of_exponent_le hx1.le (show (q - 1) / 2 ≤ q by linarith)]

/-- Local integrability of `u ^ ((q - 1) / 2)` on `ball 0 R` for any a.e. positive solution `u`
when `0 < α < N`, `0 < β < N`, and `q > 0`. -/
theorem IsDoubleRieszSolution.integrableOn_rpow_sub_one_div_two_ball_of_ae_pos {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ)) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u)
    (hpos : ∀ᵐ x ∂volume, 0 < u x) (R : ℝ) :
    IntegrableOn (fun x ↦ u x ^ ((q - 1) / 2)) (ball 0 R) volume :=
  hu.integrableOn_rpow_sub_one_div_two_ball hα₀ hαN hβ₀ hβN hq
    (not_ae_eq_zero_of_ae_pos hα₀ hαN hpos) R

/-- Natural annulus integral lower bound for nontrivial nonnegative solutions when `0 < α < N` and
`0 < β < N`: there exists `c > 0` such that `c * R ^ α ≤ ∫ x in ball 0 (2 * R) \ ball 0 R, u x`
for every `R ≥ 1`. -/
theorem IsDoubleRieszSolution.exists_annulus_integral_ge {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u)
    (hne : ¬ (u =ᵐ[volume] 0)) :
    ∃ c > 0, ∀ R ≥ 1, c * R ^ α ≤ ∫ x in ball 0 (2 * R) \ ball 0 R, u x := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := nontrivial_euclideanSpace_of_lt hα₀ hαN
  have hN : 0 < N := Nat.cast_pos.mp (hα₀.trans hαN)
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hu.exists_ae_ge hα₀ hαN hβ₀ hβN hne
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have h2N : (1 : ℝ) < (2 : ℝ) ^ N := one_lt_pow₀ one_lt_two hN.ne'
  set c : ℝ := c₀ * 3 ^ (-((N : ℝ) - α)) * (((2 : ℝ) ^ N - 1) * volume.real (ball (0 : E) 1))
  refine ⟨c, mul_pos (mul_pos hc₀_pos (by positivity)) (mul_pos (sub_pos.mpr h2N) hω),
    fun R hR1 ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  set A : Set E := ball 0 (2 * R) \ ball 0 R
  have hu_int : IntegrableOn u A volume :=
    (hu.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).mono_set
      (sdiff_subset.trans ball_subset_closedBall)
  set K : ℝ := c₀ * 3 ^ (-((N : ℝ) - α)) * R ^ (-((N : ℝ) - α))
  have hmono : ∫ _ in A, K ≤ ∫ x in A, u x := by
    refine setIntegral_mono_ae_restrict
      (integrableOn_const ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne) hu_int ?_
    filter_upwards [ae_restrict_of_ae hc₀,
      ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hx hx_mem
    have hx_lt : ‖x‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hx_mem.1
    rw [show K = c₀ * (3 * R) ^ (-((N : ℝ) - α)) by
      dsimp only [K]; rw [Real.mul_rpow (by norm_num) hR0.le, mul_assoc]]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
      (neg_nonpos.mpr (sub_pos.mpr hαN).le)) hc₀_pos.le).trans hx
  refine le_trans ?_ hmono
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_annulus_eq hN hR0,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sub_nonneg.mpr h2N.le) hω.le) (by positivity))]
  dsimp only [c, K]
  rw [show R ^ α = R ^ (N : ℝ) * R ^ (-((N : ℝ) - α)) by
    rw [← Real.rpow_add hR0]; congr 1; ring]
  exact le_of_eq (by ring)

/-- Essential inferior limit lower bound at infinity when `0 < α < N` and `0 < β < N`: for any
nontrivial nonnegative solution `u`, `0 < liminf_{|x| → ∞, a.e.} u(x) * ‖x‖ ^ (N - α)`. -/
theorem IsDoubleRieszSolution.liminf_mul_norm_rpow_pos {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u)
    (hne : ¬ (u =ᵐ[volume] 0)) :
    (0 : EReal) < Filter.liminf
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ((u x * ‖x‖ ^ ((N : ℝ) - α) : ℝ) : EReal))
      (Filter.comap norm Filter.atTop ⊓ ae volume) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hu.exists_ae_ge hα₀ hαN hβ₀ hβN hne
  set b : ℝ := c₀ * 2 ^ (-((N : ℝ) - α))
  have hev : ∀ᶠ x : E in Filter.comap norm Filter.atTop ⊓ ae volume,
      (b : EReal) ≤ ((u x * ‖x‖ ^ ((N : ℝ) - α) : ℝ) : EReal) := by
    filter_upwards [Filter.mem_inf_of_left (Filter.preimage_mem_comap (Filter.Ici_mem_atTop 1)),
      Filter.mem_inf_of_right hc₀] with x hx1 hx2
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
    have hw : (2 * ‖x‖) ^ (-((N : ℝ) - α)) ≤ (1 + ‖x‖) ^ (-((N : ℝ) - α)) :=
      Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith [mem_Ici.mp hx1])
        (neg_nonpos.mpr (sub_pos.mpr hαN).le)
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [show b = c₀ * (2 * ‖x‖) ^ (-((N : ℝ) - α)) * ‖x‖ ^ ((N : ℝ) - α) by
      dsimp only [b]; rw [Real.mul_rpow (by norm_num) hx_pos.le, mul_assoc, mul_assoc,
        ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, mul_one]]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hc₀_pos.le)
      (Real.rpow_nonneg hx_pos.le _)).trans (mul_le_mul_of_nonneg_right hx2
      (Real.rpow_nonneg hx_pos.le _))
  exact lt_of_lt_of_le (EReal.coe_pos.mpr (mul_pos hc₀_pos (by positivity)))
    (le_liminf_of_le (by isBoundedDefault) hev)

end NontrivialSolutions

/-! ### 6. Decoupled nonexistence regime -/

section Nonexistence

private lemma lintegral_one_add_norm_rpow_eq_top {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : -(N : ℝ) ≤ s) :
    ∫⁻ x : EuclideanSpace ℝ (Fin N), ENNReal.ofReal ((1 + ‖x‖) ^ s) = ⊤ := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := nontrivial_euclideanSpace_of_pos hN
  by_contra hne_top
  have hm : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖) ^ s) volume :=
    (Continuous.rpow_const (continuous_const.add continuous_norm) fun x ↦
      Or.inl (one_add_norm_pos x).ne').aestronglyMeasurable
  have hint : Integrable (fun x : E ↦ (1 + ‖x‖) ^ s) volume :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦
      Real.rpow_nonneg (one_add_norm_pos x).le s)).mpr (lt_top_iff_ne_top.mpr hne_top)⟩
  set c : ℝ := min 1 ((2 : ℝ) ^ s)
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hint_compl : IntegrableOn (fun x : E ↦ ‖x‖ ^ s) (closedBall 0 1)ᶜ volume := by
    refine Integrable.mono' (hint.const_mul c⁻¹).integrableOn
      ((by fun_prop : Measurable fun x : E ↦ ‖x‖ ^ s).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
    have hx1 : 1 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hx
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le s)]
    have hcx : c * ‖x‖ ^ s ≤ (1 + ‖x‖) ^ s := by
      rcases le_or_gt 0 s with hs0 | hs0
      · calc c * ‖x‖ ^ s ≤ 1 * ‖x‖ ^ s :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx_pos.le s)
          _ = ‖x‖ ^ s := one_mul _
          _ ≤ (1 + ‖x‖) ^ s := Real.rpow_le_rpow hx_pos.le (by linarith) hs0
      · calc c * ‖x‖ ^ s ≤ (2 : ℝ) ^ s * ‖x‖ ^ s :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx_pos.le s)
          _ = (2 * ‖x‖) ^ s := (Real.mul_rpow (by norm_num) hx_pos.le).symm
          _ ≤ (1 + ‖x‖) ^ s :=
              Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith) hs0.le
    calc ‖x‖ ^ s = c⁻¹ * (c * ‖x‖ ^ s) := (inv_mul_cancel_left₀ hc_pos.ne' _).symm
      _ ≤ c⁻¹ * (1 + ‖x‖) ^ s := mul_le_mul_of_nonneg_left hcx (inv_nonneg.mpr hc_pos.le)
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff one_pos,
    finrank_euclideanSpace_fin] at hint_compl
  linarith

/-- Nonexistence in the decoupled parameter regimes: for `0 < α < N`, `0 < β < N`, and `p, q > 0`,
if either `p ≤ β / (N - α)` or `N < α + β` and `q ≤ β / (N - α) - 1`, then every nonnegative
solution `u` of the double Riesz potential inequality vanishes almost everywhere. -/
theorem eq_zero_ae_of_le_div_or_le_div_sub_one {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq : 0 < q)
    (hcond : p ≤ β / ((N : ℝ) - α) ∨ ((N : ℝ) < α + β ∧ q ≤ β / ((N : ℝ) - α) - 1))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    u =ᵐ[volume] 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  by_contra hne
  have hN : 0 < N := Nat.cast_pos.mp (hα₀.trans hαN)
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hu.exists_ae_ge hα₀ hαN hβ₀ hβN hne
  have hrpow_bound : ∀ {r : ℝ}, 0 < r → ∀ x : E, c₂ * (1 + ‖x‖) ^ (-((N : ℝ) - α)) ≤ u x →
      c₂ ^ r * (1 + ‖x‖) ^ (-((N : ℝ) - α) * r) ≤ u x ^ r := fun {r} hr x hx ↦ by
    have hpos1 : 0 < 1 + ‖x‖ := one_add_norm_pos x
    rw [Real.rpow_mul hpos1.le, ← Real.mul_rpow hc₂_pos.le (Real.rpow_nonneg hpos1.le _)]
    exact Real.rpow_le_rpow (mul_nonneg hc₂_pos.le (Real.rpow_nonneg hpos1.le _)) hx hr.le
  rcases hcond with hp_le | hq_branch
  · have hmem := hu.memRieszWeightedL1_rpow hα₀ hαN hβ₀ hβN hp
    rw [memRieszWeightedL1_iff_lintegral_lt_top
      (hu.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
      (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p)] at hmem
    set s₁ : ℝ := -((N : ℝ) - α) * p - ((N : ℝ) - β)
    have hs₁ : -(N : ℝ) ≤ s₁ := by
      have hp_mul := (le_div_iff₀' hsubα).mp hp_le; dsimp only [s₁]; linarith
    have hle : ENNReal.ofReal (c₂ ^ p) * ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖) ^ s₁) ≤
        ∫⁻ x : E, ENNReal.ofReal (u x ^ p) * ENNReal.ofReal ((1 + ‖x‖) ^ (-((N : ℝ) - β))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (hc₂.mono fun x hx ↦ ?_)
      have hpos1 : 0 < 1 + ‖x‖ := one_add_norm_pos x
      rw [← ENNReal.ofReal_mul (by positivity),
        show c₂ ^ p * (1 + ‖x‖) ^ s₁ =
          (c₂ ^ p * (1 + ‖x‖) ^ (-((N : ℝ) - α) * p)) * (1 + ‖x‖) ^ (-((N : ℝ) - β)) by
          rw [mul_assoc, ← Real.rpow_add hpos1]; dsimp only [s₁]; ring_nf,
        ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hpos1.le _))]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hrpow_bound hp x hx)) le_rfl
    rw [lintegral_one_add_norm_rpow_eq_top hN hs₁,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc₂_pos p)).ne'] at hle
    exact (hle.trans_lt hmem).false
  · obtain ⟨c₁, hc₁_pos, hc₁⟩ := hu.exists_inner_ge hβ₀ hβN hne
    set s₂ : ℝ := -((N : ℝ) - β) - ((N : ℝ) - α) * q - ((N : ℝ) - α)
    have hs₂ : -(N : ℝ) ≤ s₂ := by
      have hq_mul : ((N : ℝ) - α) * (q + 1) ≤ β :=
        (le_div_iff₀' hsubα).mp (by linarith [hq_branch.2])
      dsimp only [s₂]; linarith
    have hle : ENNReal.ofReal (c₁ * c₂ ^ q) * ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖) ^ s₂) ≤
        ∫⁻ y : E, rieszPotentialOfReal N β (fun z ↦ u z ^ p) y * ENNReal.ofReal (u y ^ q) *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-((N : ℝ) - α))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (hc₂.mono fun x hx ↦ ?_)
      have hpos1 : 0 < 1 + ‖x‖ := one_add_norm_pos x
      rw [← ENNReal.ofReal_mul (by positivity),
        show c₁ * c₂ ^ q * (1 + ‖x‖) ^ s₂ = (c₁ * (1 + ‖x‖) ^ (-((N : ℝ) - β))) *
          (c₂ ^ q * (1 + ‖x‖) ^ (-((N : ℝ) - α) * q)) * (1 + ‖x‖) ^ (-((N : ℝ) - α)) by
          rw [show (1 + ‖x‖) ^ s₂ = (1 + ‖x‖) ^ (-((N : ℝ) - β)) *
            (1 + ‖x‖) ^ (-((N : ℝ) - α) * q) * (1 + ‖x‖) ^ (-((N : ℝ) - α)) by
            rw [← Real.rpow_add hpos1, ← Real.rpow_add hpos1]; dsimp only [s₂]; ring_nf]; ring,
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc₁_pos.le (Real.rpow_nonneg hpos1.le _))
          (mul_nonneg (by positivity) (Real.rpow_nonneg hpos1.le _))),
        ENNReal.ofReal_mul (mul_nonneg hc₁_pos.le (Real.rpow_nonneg hpos1.le _))]
      exact mul_le_mul' (mul_le_mul' (hc₁ x) (ENNReal.ofReal_le_ofReal (hrpow_bound hq x hx)))
        le_rfl
    have hc_ne : ENNReal.ofReal (c₁ * c₂ ^ q) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos hc₁_pos (Real.rpow_pos_of_pos hc₂_pos q))).ne'
    rw [lintegral_one_add_norm_rpow_eq_top hN hs₂, ENNReal.mul_top hc_ne] at hle
    exact (hle.trans_lt (hu.lintegral_inner_mul_rpow_lt_top hα₀ hαN)).false

end Nonexistence

end Papers.arxiv_2106_03581

end
