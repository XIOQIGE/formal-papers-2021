module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Exponents and Canonical Sobolev Carriers on `ℝⁿ`

Core definitions and Hilbert-Sobolev infrastructure for the strongly damped semilinear wave
equation `u_{tt} - Δu - (1 + t)^{-β} Δu_t = |u|^p` on `ℝⁿ` (`n ≥ 1`):

* The local well-posedness exponent condition `Papers.«arxiv-2111.01433».IsAdmissibleExponent`
  (`p > 1` for `n = 1, 2`; `1 < p ≤ n / (n - 2)` for `n ≥ 3`).
* The generalized Kato blow-up exponent condition `Papers.«arxiv-2111.01433».IsBlowUpExponent`
  covering both `β ≥ -1` (`p ≤ (n + 1) / (n - 1)` when `n ≥ 2`, `1 < p` when `n = 1`) and
  `β < -1` (`1 < p ≤ (n(1 - β) + 2) / (n(1 - β) - 2)`), plus
  `IsBlowUpExponent.isAdmissibleExponent` and `kato_lt_straussExponent`.
* Canonical whole-space carriers `Papers.«arxiv-2111.01433».Space n`, `L2Space n`, `L2Spaceℂ n`,
  `H1Space n`, and `H2Space n` built on `EuclideanSpace ℝ (Fin n)`, `MeasureTheory.Lp`,
  `TauCeti.W1p`, and `TauCeti.Wkp`, together with `h1ValueL`, `h1GradL`, `h2ToH1L`, `h2ToL2L`,
  `h2HessianL`, `weakLaplacianL`, Green's identity `inner_weakLaplacianL_eq_neg_inner_h1GradL`,
  Hessian/Laplacian bound `norm_h2HessianL_le_weakLaplacianL`, and density of `𝓓(⊤, ℝ)` in
  `H¹` and `H²`.

## Main declarations

* `Papers.«arxiv-2111.01433».IsAdmissibleExponent`, `Papers.«arxiv-2111.01433».IsBlowUpExponent`,
  `IsBlowUpExponent.isAdmissibleExponent`, `straussExponent`,
  `Papers.«arxiv-2111.01433».kato_lt_straussExponent`.
* `Papers.«arxiv-2111.01433».Space`, `L2Space`, `L2Spaceℂ`, `H1Space`, `H2Space`.
* `h1ValueL`, `h1GradL`, `h2ToH1L`, `h2ToL2L`, `h2HessianL`, `weakLaplacianL`.
* `Papers.«arxiv-2111.01433».h1OfTest`, `h2OfTest`, `denseRange_h1OfTest`, `denseRange_h2OfTest`,
  `testToSchwartz`, `testToSchwartzℂ`.
* `Papers.«arxiv-2111.01433».inner_weakLaplacianL_eq_neg_inner_h1GradL`,
  `norm_h2HessianL_le_weakLaplacianL`, `norm_sq_h2Space_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Module TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace Laplacian
  LineDeriv Real RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2111_01433

/-! ### Exponents and admissibility comparisons -/

/-- Standing nonlinearity exponent condition: `p > 1` for `n = 1, 2`, and `1 < p ≤ n / (n - 2)`
for `n ≥ 3`. -/
@[expose] def IsAdmissibleExponent (n : ℕ) (p : ℝ) : Prop :=
  1 < p ∧ (3 ≤ n → p ≤ (n : ℝ) / ((n : ℝ) - 2))

theorem isAdmissibleExponent_def (n : ℕ) (p : ℝ) :
    IsAdmissibleExponent n p = (1 < p ∧ (3 ≤ n → p ≤ (n : ℝ) / ((n : ℝ) - 2))) :=
  rfl

@[simp]
theorem isAdmissibleExponent_iff {n : ℕ} {p : ℝ} :
    IsAdmissibleExponent n p ↔ 1 < p ∧ (3 ≤ n → p ≤ (n : ℝ) / ((n : ℝ) - 2)) :=
  Iff.rfl

theorem IsAdmissibleExponent.one_lt {n : ℕ} {p : ℝ} (hp : IsAdmissibleExponent n p) : 1 < p :=
  hp.1

/-- Generalized Kato blow-up exponent condition:
* if `β ≥ -1`: `1 < p` when `n = 1`, and `1 < p ≤ (n + 1) / (n - 1)` when `n ≥ 2`;
* if `β < -1`: `1 < p ≤ (n(1 - β) + 2) / (n(1 - β) - 2)` (for `n ≥ 1`, where
  `n(1 - β) - 2 > 0`). -/
@[expose] def IsBlowUpExponent (n : ℕ) (β p : ℝ) : Prop :=
  1 < p ∧
    if -1 ≤ β then
      2 ≤ n → p ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1)
    else
      0 < (n : ℝ) * (1 - β) - 2 →
        p ≤ ((n : ℝ) * (1 - β) + 2) / ((n : ℝ) * (1 - β) - 2)

theorem isBlowUpExponent_def (n : ℕ) (β p : ℝ) :
    IsBlowUpExponent n β p =
      (1 < p ∧
        if -1 ≤ β then
          2 ≤ n → p ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1)
        else
          0 < (n : ℝ) * (1 - β) - 2 →
            p ≤ ((n : ℝ) * (1 - β) + 2) / ((n : ℝ) * (1 - β) - 2)) :=
  rfl

@[simp]
theorem isBlowUpExponent_iff {n : ℕ} {β p : ℝ} :
    IsBlowUpExponent n β p ↔
      1 < p ∧
        if -1 ≤ β then
          2 ≤ n → p ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1)
        else
          0 < (n : ℝ) * (1 - β) - 2 →
            p ≤ ((n : ℝ) * (1 - β) + 2) / ((n : ℝ) * (1 - β) - 2) :=
  Iff.rfl

theorem IsBlowUpExponent.one_lt {n : ℕ} {β p : ℝ} (hp : IsBlowUpExponent n β p) : 1 < p :=
  hp.1

/-- For `n ≥ 1` and `β = -1`, both branches of the blow-up exponent definition agree. -/
theorem isBlowUpExponent_neg_one_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ} :
    IsBlowUpExponent n (-1) p ↔
      1 < p ∧ (0 < (n : ℝ) * (1 - (-1 : ℝ)) - 2 →
        p ≤ ((n : ℝ) * (1 - (-1 : ℝ)) + 2) / ((n : ℝ) * (1 - (-1 : ℝ)) - 2)) := by
  simp only [isBlowUpExponent_iff, le_refl, ↓reduceIte]
  refine and_congr_right fun _ ↦ ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1m : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
  rw [h1m]
  constructor
  · intro h hden
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have : n = 1 := by omega
      subst this
      norm_num at hden
    have hle := h hn2
    have hden1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hden2 : (n : ℝ) * 2 - 2 ≠ 0 := hden.ne'
    exact hle.trans_eq (by field_simp)
  · intro h hn2
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hden : 0 < (n : ℝ) * 2 - 2 := by linarith
    have hle := h hden
    have hden1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hden2 : (n : ℝ) * 2 - 2 ≠ 0 := hden.ne'
    exact hle.trans_eq (by field_simp)

/-- For `n ≥ 1` and `β < -1`, the denominator `n(1 - β) - 2` is positive and `IsBlowUpExponent`
simplifies to `1 < p ∧ p ≤ (n(1 - β) + 2) / (n(1 - β) - 2)`. -/
theorem isBlowUpExponent_of_lt_neg_one_iff {n : ℕ} (hn : 1 ≤ n) {β p : ℝ} (hβ : β < -1) :
    IsBlowUpExponent n β p ↔
      1 < p ∧ p ≤ ((n : ℝ) * (1 - β) + 2) / ((n : ℝ) * (1 - β) - 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * (1 - β) - 2 := by nlinarith
  simp only [isBlowUpExponent_iff, not_le.mpr hβ, ↓reduceIte]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hden⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- For all `n ≥ 1` and `β ∈ ℝ`, every blow-up exponent satisfies the local well-posedness
admissibility condition `IsAdmissibleExponent n p`. -/
theorem IsBlowUpExponent.isAdmissibleExponent {n : ℕ} (hn : 1 ≤ n) {β p : ℝ}
    (hp : IsBlowUpExponent n β p) : IsAdmissibleExponent n p := by
  refine ⟨hp.1, fun hn3 ↦ ?_⟩
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  by_cases hβ : -1 ≤ β
  · have hle : p ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
      have h2 := hp.2
      simp only [hβ, ↓reduceIte] at h2
      exact h2 (by omega)
    refine hle.trans ?_
    rw [div_le_div_iff₀ hn1_pos hn2_pos]
    nlinarith
  · have hβ_lt : β < -1 := lt_of_not_ge hβ
    obtain ⟨-, hle⟩ := (isBlowUpExponent_of_lt_neg_one_iff hn hβ_lt).mp hp
    have hden_pos : 0 < (n : ℝ) * (1 - β) - 2 := by nlinarith
    refine hle.trans ?_
    rw [div_le_div_iff₀ hden_pos hn2_pos]
    nlinarith

/-- The Strauss critical exponent `p_S(n) = (n + 1 + √(n² + 10n - 7)) / (2(n - 1))` for `n ≥ 2`
(guarded by `0` when `n ≤ 1`). -/
@[expose] def straussExponent (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else ((n : ℝ) + 1 + √((n : ℝ) ^ 2 + 10 * n - 7)) / (2 * ((n : ℝ) - 1))

theorem straussExponent_def (n : ℕ) :
    straussExponent n =
      if n ≤ 1 then 0 else ((n : ℝ) + 1 + √((n : ℝ) ^ 2 + 10 * n - 7)) / (2 * ((n : ℝ) - 1)) :=
  rfl

/-- For `n ≥ 2`, Kato's exponent `(n + 1) / (n - 1)` is strictly smaller than `p_S(n)`. -/
theorem kato_lt_straussExponent {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) + 1) / ((n : ℝ) - 1) < straussExponent n := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ¬ n ≤ 1 := by omega
  rw [straussExponent_def, ite_eq_right_iff.mpr (by omega)]
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hrad : (n : ℝ) + 1 < √((n : ℝ) ^ 2 + 10 * n - 7) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ n + 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  rw [div_lt_div_iff₀ hn1 (by positivity)]
  nlinarith

/-! ### Canonical Euclidean, Lebesgue, and Sobolev spaces on `ℝⁿ` -/

/-- Spatial domain `ℝⁿ` with Euclidean inner product. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Real `L²(ℝⁿ)` space. -/
abbrev L2Space (n : ℕ) := Lp ℝ 2 (volume : Measure (Space n))

/-- Complex `L²(ℝⁿ)` space. -/
abbrev L2Spaceℂ (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))

/-- Real `H¹(ℝⁿ) = W^{1,2}(ℝⁿ)` space. -/
abbrev H1Space (n : ℕ) := TauCeti.W1p (volume : Measure (Space n)) ⊤ 2

/-- Real `H²(ℝⁿ) = W^{2,2}(ℝⁿ)` space. -/
abbrev H2Space (n : ℕ) := TauCeti.Wkp (volume : Measure (Space n)) ⊤ 2 2

/-- Equality between the whole-space restricted measure and ambient Lebesgue measure on `ℝⁿ`. -/
theorem topRestrict_eq (n : ℕ) :
    (volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n)) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- Continuous linear map sending `u ∈ H¹(ℝⁿ)` to its value in `L²(ℝⁿ)`. -/
def h1ValueL (n : ℕ) : H1Space n →L[ℝ] L2Space n :=
  ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (topRestrict_eq n)).toContinuousLinearEquiv :
      Lp ℝ 2 ((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))) →L[ℝ]
        L2Space n) ∘L
    TauCeti.W1p.valueL

/-- Continuous linear map sending `u ∈ H¹(ℝⁿ)` to its weak gradient in `L²(ℝⁿ; ℝⁿ)`. -/
def h1GradL (n : ℕ) : H1Space n →L[ℝ] Lp (Space n) 2 (volume : Measure (Space n)) :=
  ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Space n) (p := 2) (topRestrict_eq n)).toContinuousLinearEquiv :
      Lp (Space n) 2
          ((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))) →L[ℝ]
        Lp (Space n) 2 (volume : Measure (Space n))) ∘L
    TauCeti.W1p.gradientL

/-- Continuous inclusion `H²(ℝⁿ) →L[ℝ] H¹(ℝⁿ)`. -/
def h2ToH1L (n : ℕ) : H2Space n →L[ℝ] H1Space n :=
  TauCeti.Wkp.lowerOrderL 1

/-- Continuous inclusion `H²(ℝⁿ) →L[ℝ] L²(ℝⁿ)`. -/
def h2ToL2L (n : ℕ) : H2Space n →L[ℝ] L2Space n :=
  (h1ValueL n).comp (h2ToH1L n)

/-- Continuous projection from `H²(ℝⁿ)` to its weak Hessian in `L²(ℝⁿ; ℝⁿ →L[ℝ] ℝⁿ)`. -/
def h2HessianL (n : ℕ) :
    H2Space n →L[ℝ] Lp (Space n →L[ℝ] Space n) 2 (volume : Measure (Space n)) :=
  ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Space n →L[ℝ] Space n) (p := 2)
      (topRestrict_eq n)).toContinuousLinearEquiv :
      Lp (Space n →L[ℝ] Space n) 2
          ((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))) →L[ℝ]
        Lp (Space n →L[ℝ] Space n) 2 (volume : Measure (Space n))) ∘L
    TauCeti.Wkp.iteratedGradientL 1

/-- The weak Laplacian `Δ : H²(ℝⁿ) →L[ℝ] L²(ℝⁿ)` defined as the trace of the weak Hessian. -/
def weakLaplacianL (n : ℕ) : H2Space n →L[ℝ] L2Space n :=
  ((TauCeti.traceCLM ℝ (Space n)).compLpL 2 (volume : Measure (Space n))).comp (h2HessianL n)

variable {n : ℕ}

theorem h1ValueL_norm (u : H1Space n) : ‖h1ValueL n u‖ = ‖TauCeti.W1p.value u‖ := by
  rw [h1ValueL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map,
    TauCeti.W1p.valueL_apply]

theorem h1GradL_norm (u : H1Space n) : ‖h1GradL n u‖ = ‖TauCeti.W1p.gradient u‖ := by
  rw [h1GradL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map,
    TauCeti.W1p.gradientL_apply]

theorem h2HessianL_norm (u : H2Space n) :
    ‖h2HessianL n u‖ = ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  rw [h2HessianL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map,
    TauCeti.Wkp.iteratedGradientL_apply]

private theorem h2ToH1L_eq (u : H2Space n) :
    h2ToH1L n u = TauCeti.Wkp.lowerOrder 1 u := by
  rw [h2ToH1L]
  exact TauCeti.Wkp.lowerOrderL_apply 1 u

theorem h1ValueL_ae_eq (u : H1Space n) :
    (h1ValueL n u : Space n → ℝ) =ᵐ[volume] TauCeti.W1p.value u :=
  Filter.Eventually.of_forall fun x ↦ by
    rw [h1ValueL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, TauCeti.W1p.valueL_apply]
    exact TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (topRestrict_eq n) (TauCeti.W1p.value u) x

theorem h1GradL_ae_eq (u : H1Space n) :
    (h1GradL n u : Space n → Space n) =ᵐ[volume] TauCeti.W1p.gradient u :=
  Filter.Eventually.of_forall fun x ↦ by
    rw [h1GradL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, TauCeti.W1p.gradientL_apply]
    exact TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (topRestrict_eq n) (TauCeti.W1p.gradient u) x

theorem h2ToL2L_apply (u : H2Space n) : h2ToL2L n u = h1ValueL n (h2ToH1L n u) := by
  rw [h2ToL2L, ContinuousLinearMap.comp_apply]

theorem h2ToL2L_ae_eq (u : H2Space n) :
    (h2ToL2L n u : Space n → ℝ) =ᵐ[volume] TauCeti.Wkp.value 2 u := by
  have hval : TauCeti.W1p.value (h2ToH1L n u) = TauCeti.Wkp.value 2 u := by
    rw [h2ToH1L_eq u, TauCeti.Wkp.value_lowerOrder_one]
  rw [h2ToL2L_apply u]
  filter_upwards [h1ValueL_ae_eq (h2ToH1L n u)] with x hx
  rw [hx, hval]

theorem h2HessianL_ae_eq (u : H2Space n) :
    (h2HessianL n u : Space n → Space n →L[ℝ] Space n) =ᵐ[volume]
      TauCeti.Wkp.iteratedGradient 1 u :=
  Filter.Eventually.of_forall fun x ↦ by
    rw [h2HessianL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, TauCeti.Wkp.iteratedGradientL_apply]
    exact TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (topRestrict_eq n)
      (TauCeti.Wkp.iteratedGradient 1 u) x

/-- Exact Hilbert norm decomposition `‖u‖_{H¹}² = ‖u‖_{L²}² + ‖∇u‖_{L²}²`. -/
theorem norm_sq_h1Space (u : H1Space n) :
    ‖u‖ ^ 2 = ‖h1ValueL n u‖ ^ 2 + ‖h1GradL n u‖ ^ 2 := by
  rw [h1ValueL_norm, h1GradL_norm]
  exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u

theorem norm_h1ValueL_le (u : H1Space n) : ‖h1ValueL n u‖ ≤ ‖u‖ := by
  rw [h1ValueL_norm]
  exact TauCeti.W1p.norm_value_le u

theorem norm_h1GradL_le (u : H1Space n) : ‖h1GradL n u‖ ≤ ‖u‖ := by
  rw [h1GradL_norm]
  exact TauCeti.W1p.norm_gradient_le u

theorem norm_le_norm_h1ValueL_add_norm_h1GradL (u : H1Space n) :
    ‖u‖ ≤ ‖h1ValueL n u‖ + ‖h1GradL n u‖ := by
  rw [h1ValueL_norm, h1GradL_norm]
  exact TauCeti.W1p.norm_le_norm_value_add_norm_gradient u

theorem norm_h2ToH1L_le (u : H2Space n) : ‖h2ToH1L n u‖ ≤ ‖u‖ := by
  rw [h2ToH1L_eq u]
  exact TauCeti.Wkp.norm_lowerOrder_le 1 u

theorem norm_h2ToL2L_le (u : H2Space n) : ‖h2ToL2L n u‖ ≤ ‖u‖ :=
  (norm_h1ValueL_le _).trans (norm_h2ToH1L_le u)

theorem h1ValueL_injective (n : ℕ) : Function.Injective (h1ValueL n) := by
  intro u v huv
  apply TauCeti.W1p.ext_value
  have h' : TauCeti.W1p.valueL u = TauCeti.W1p.valueL v :=
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (topRestrict_eq n)).toContinuousLinearEquiv.injective huv
  simpa only [TauCeti.W1p.valueL_apply] using h'

theorem h2ToH1L_injective (n : ℕ) : Function.Injective (h2ToH1L n) := by
  intro u v huv
  apply TauCeti.Wkp.ext_lowerOrder 1
  rwa [← h2ToH1L_eq u, ← h2ToH1L_eq v]

theorem h2ToL2L_injective (n : ℕ) : Function.Injective (h2ToL2L n) :=
  (h1ValueL_injective n).comp (h2ToH1L_injective n)

/-- Embedding a smooth compactly supported test function into `H¹(ℝⁿ)`. -/
def h1OfTest (n : ℕ) : 𝓓((⊤ : Opens (Space n)), ℝ) →ₗ[ℝ] H1Space n :=
  TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2

/-- Embedding a smooth compactly supported test function into `H²(ℝⁿ)`. -/
def h2OfTest (n : ℕ) : 𝓓((⊤ : Opens (Space n)), ℝ) →ₗ[ℝ] H2Space n :=
  TauCeti.Wkp.ofTestFunctionₗ 2

theorem denseRange_h1OfTest (n : ℕ) : DenseRange (h1OfTest n) :=
  TauCeti.W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top

theorem denseRange_h2OfTest (n : ℕ) : DenseRange (h2OfTest n) :=
  TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2

theorem h2ToH1L_h2OfTest (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    h2ToH1L n (h2OfTest n φ) = h1OfTest n φ := by
  apply TauCeti.W1p.ext_value
  rw [h2ToH1L_eq, TauCeti.Wkp.value_lowerOrder_one, h2OfTest,
    TauCeti.Wkp.value_ofTestFunctionₗ, h1OfTest, TauCeti.W1p.value_ofTestFunctionₗ]

theorem h1ValueL_h1OfTest_ae_eq (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    (h1ValueL n (h1OfTest n φ) : Space n → ℝ) =ᵐ[volume] φ := by
  filter_upwards [h1ValueL_ae_eq (h1OfTest n φ),
    TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ] with x hx₁ hx₂
  exact hx₁.trans hx₂

theorem h1GradL_h1OfTest_ae_eq (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    (h1GradL n (h1OfTest n φ) : Space n → Space n) =ᵐ[volume]
      _root_.gradient (φ : Space n → ℝ) := by
  filter_upwards [h1GradL_ae_eq (h1OfTest n φ),
    TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ] with x hx₁ hx₂
  exact hx₁.trans hx₂

theorem h2ToL2L_h2OfTest_ae_eq (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    (h2ToL2L n (h2OfTest n φ) : Space n → ℝ) =ᵐ[volume] φ := by
  rw [h2ToL2L_apply, h2ToH1L_h2OfTest]
  exact h1ValueL_h1OfTest_ae_eq φ

theorem weakLaplacianL_h2OfTest_ae_eq (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    (weakLaplacianL n (h2OfTest n φ) : Space n → ℝ) =ᵐ[volume] Δ (φ : Space n → ℝ) := by
  have h1 := (TauCeti.traceCLM ℝ (Space n)).coeFn_compLpL (μ := (volume : Measure (Space n)))
    (h2HessianL n (h2OfTest n φ))
  have h2 := h2HessianL_ae_eq (h2OfTest n φ)
  have h3 := (TauCeti.Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq
    (mu := (volume : Measure (Space n))) (Omega := ⊤) (p := 2) φ).filter_mono
    (le_of_eq (congrArg ae (topRestrict_eq n).symm))
  filter_upwards [h1, h2, h3] with x hx₁ hx₂ hx₃
  have hw : weakLaplacianL n (h2OfTest n φ) =
      (TauCeti.traceCLM ℝ (Space n)).compLpL 2 (volume : Measure (Space n))
        (h2HessianL n (h2OfTest n φ)) := rfl
  rw [hw, hx₁, TauCeti.traceCLM_apply, hx₂]
  exact hx₃

/-- Converting a real test function `φ : 𝓓(⊤, ℝ)` into a complex Schwartz map `𝓢(Space n, ℂ)`. -/
def testToSchwartz (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) : 𝓢(Space n, ℝ) :=
  φ.hasCompactSupport.toSchwartzMap φ.contDiff

@[simp]
theorem testToSchwartz_apply (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) (x : Space n) :
    testToSchwartz φ x = φ x :=
  HasCompactSupport.toSchwartzMap_toFun _ _ _

/-- Converting `φ : 𝓓(⊤, ℝ)` to a complex Schwartz function `𝓢(Space n, ℂ)`. -/
def testToSchwartzℂ (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) : 𝓢(Space n, ℂ) :=
  (testToSchwartz φ).postcompCLM Complex.ofRealCLM

@[simp]
theorem testToSchwartzℂ_apply (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) (x : Space n) :
    testToSchwartzℂ φ x = (φ x : ℂ) := by
  rw [testToSchwartzℂ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    testToSchwartz_apply]

private lemma inner_toDual_symm (L : Space n →L[ℝ] ℝ) (v : Space n) :
    ⟪v, (InnerProductSpace.toDual ℝ (Space n)).symm L⟫_ℝ = L v := by
  rw [real_inner_comm]
  exact congrArg (fun f ↦ f v) ((InnerProductSpace.toDual ℝ (Space n)).apply_symm_apply L)

private lemma lineDerivOp_testToSchwartz (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) (v x : Space n) :
    ∂_{v} (testToSchwartz φ) x = ⟪v, _root_.gradient (φ : Space n → ℝ) x⟫_ℝ := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfe : (testToSchwartz φ : Space n → ℝ) = φ := by ext y; exact testToSchwartz_apply φ y
  rw [hfe, gradient]
  exact (inner_toDual_symm (fderiv ℝ (φ : Space n → ℝ) x) v).symm

/-- Green's identity on `H² × H¹`: `⟪Δu, v⟫_{L²} = -⟪∇u, ∇v⟫_{L²}`. -/
theorem inner_weakLaplacianL_eq_neg_inner_h1GradL (u : H2Space n) (v : H1Space n) :
    ⟪weakLaplacianL n u, h1ValueL n v⟫_ℝ = -⟪h1GradL n (h2ToH1L n u), h1GradL n v⟫_ℝ := by
  have h_test (φ ψ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
      ⟪weakLaplacianL n (h2OfTest n φ), h1ValueL n (h1OfTest n ψ)⟫_ℝ =
        -⟪h1GradL n (h2ToH1L n (h2OfTest n φ)), h1GradL n (h1OfTest n ψ)⟫_ℝ := by
    rw [h2ToH1L_h2OfTest, L2.inner_def, L2.inner_def]
    have hL : ∫ x, inner ℝ (weakLaplacianL n (h2OfTest n φ) x) (h1ValueL n (h1OfTest n ψ) x) =
        ∫ x, Δ (φ : Space n → ℝ) x * ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [weakLaplacianL_h2OfTest_ae_eq φ, h1ValueL_h1OfTest_ae_eq ψ] with x hx₁ hx₂
      simp [hx₁, hx₂, mul_comm]
    have hR : ∫ x, inner ℝ (h1GradL n (h1OfTest n φ) x) (h1GradL n (h1OfTest n ψ) x) =
        ∫ x, ⟪_root_.gradient (φ : Space n → ℝ) x, _root_.gradient (ψ : Space n → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [h1GradL_h1OfTest_ae_eq φ, h1GradL_h1OfTest_ae_eq ψ] with x hx₁ hx₂
      rw [hx₁, hx₂]
    rw [hL, hR]
    let b := stdOrthonormalBasis ℝ (Space n)
    let f : 𝓢(Space n, ℝ) := testToSchwartz ψ
    let g : 𝓢(Space n, ℝ) := testToSchwartz φ
    have h_gr := SchwartzMap.integral_bilinear_laplacian_right_eq_neg_sum
      (μ := (volume : Measure (Space n))) b f g (ContinuousLinearMap.mul ℝ ℝ)
    have h_lhs : ∫ x, Δ (φ : Space n → ℝ) x * ψ x =
        ∫ x, (ContinuousLinearMap.mul ℝ ℝ) (f x) (Δ g x) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hg : Δ (g : Space n → ℝ) x = Δ (φ : Space n → ℝ) x :=
        congrArg (fun h : Space n → ℝ ↦ Δ h x) (funext (testToSchwartz_apply φ))
      simp only [ContinuousLinearMap.mul_apply', f, testToSchwartz_apply]
      rw [SchwartzMap.laplacian_apply, hg, mul_comm]
    have h_rhs : ∫ x, ⟪_root_.gradient (φ : Space n → ℝ) x, _root_.gradient (ψ : Space n → ℝ) x⟫_ℝ =
        ∑ i, ∫ x, (ContinuousLinearMap.mul ℝ ℝ) (∂_{b i} f x) (∂_{b i} g x) := by
      have hint (i) :
          Integrable (fun x ↦ (ContinuousLinearMap.mul ℝ ℝ) (∂_{b i} f x) (∂_{b i} g x)) := by
        simpa only [ContinuousLinearMap.mul_apply'] using
          ((∂_{b i} f).memLp 2).integrable_mul ((∂_{b i} g).memLp 2)
      rw [← integral_finsetSum _ fun i _ ↦ hint i]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hb := b.sum_inner_mul_inner
        (_root_.gradient (ψ : Space n → ℝ) x) (_root_.gradient (φ : Space n → ℝ) x)
      dsimp only
      rw [real_inner_comm]
      refine hb.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [ContinuousLinearMap.mul_apply', f, g, lineDerivOp_testToSchwartz, real_inner_comm]
    rw [h_lhs, h_rhs, h_gr]
  have hu_step : ∀ (ψ : 𝓓((⊤ : Opens (Space n)), ℝ)),
      ⟪weakLaplacianL n u, h1ValueL n (h1OfTest n ψ)⟫_ℝ =
        -⟪h1GradL n (h2ToH1L n u), h1GradL n (h1OfTest n ψ)⟫_ℝ := by
    intro ψ
    refine (denseRange_h2OfTest n).induction_on u ?_ (fun φ ↦ h_test φ ψ)
    exact isClosed_eq
      ((weakLaplacianL n).continuous.inner continuous_const)
      (((h1GradL n).comp (h2ToH1L n)).continuous.inner continuous_const |>.neg)
  refine (denseRange_h1OfTest n).induction_on v ?_ hu_step
  exact isClosed_eq
    (continuous_const.inner (h1ValueL n).continuous)
    ((continuous_const.inner (h1GradL n).continuous).neg)

private lemma norm_clm_sq_le_sum_sum_inner_sq (T : Space n →L[ℝ] Space n) :
    ‖T‖ ^ 2 ≤ ∑ i, ∑ j,
      ⟪T (stdOrthonormalBasis ℝ (Space n) i), stdOrthonormalBasis ℝ (Space n) j⟫_ℝ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (Space n)
  set S : ℝ := ∑ i, ∑ j, ⟪T (b i), b j⟫_ℝ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle (x : Space n) : ‖T x‖ ≤ √S * ‖x‖ := by
    have hx : x = ∑ i, ⟪x, b i⟫_ℝ • b i := by
      simpa only [real_inner_comm] using (b.sum_repr' x).symm
    have hTx (j) : ⟪T x, b j⟫_ℝ = ∑ i, ⟪x, b i⟫_ℝ * ⟪T (b i), b j⟫_ℝ := by
      conv_lhs => rw [hx, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, real_inner_smul_left]
    have hnorm_sq : ‖T x‖ ^ 2 = ∑ j, ⟪T x, b j⟫_ℝ ^ 2 :=
      (b.sum_sq_inner_left (T x)).symm
    have hcs (j) : ⟪T x, b j⟫_ℝ ^ 2 ≤
        (∑ i, ⟪x, b i⟫_ℝ ^ 2) * ∑ i, ⟪T (b i), b j⟫_ℝ ^ 2 := by
      rw [hTx j]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hx_sq : ∑ i, ⟪x, b i⟫_ℝ ^ 2 = ‖x‖ ^ 2 := b.sum_sq_inner_left x
    have hsq : ‖T x‖ ^ 2 ≤ S * ‖x‖ ^ 2 := by
      calc ‖T x‖ ^ 2 = ∑ j, ⟪T x, b j⟫_ℝ ^ 2 := hnorm_sq
        _ ≤ ∑ j, (∑ i, ⟪x, b i⟫_ℝ ^ 2) * ∑ i, ⟪T (b i), b j⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hcs j
        _ = ∑ j, ‖x‖ ^ 2 * ∑ i, ⟪T (b i), b j⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hx_sq]
        _ = ‖x‖ ^ 2 * ∑ j, ∑ i, ⟪T (b i), b j⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = S * ‖x‖ ^ 2 := by rw [Finset.sum_comm, mul_comm]
    rw [← Real.sqrt_sq (norm_nonneg (T x)), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hS]
    exact Real.sqrt_le_sqrt hsq
  have hop : ‖T‖ ≤ √S := ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg S) hle
  exact (pow_le_pow_left₀ (norm_nonneg T) hop 2).trans_eq (Real.sq_sqrt hS)

private lemma testToSchwartzℂ_lineDerivOp (ψ : 𝓢(Space n, ℝ)) (v x : Space n) :
    (∂_{v} (ψ.postcompCLM Complex.ofRealCLM)) x = ((∂_{v} ψ x : ℝ) : ℂ) := by
  rw [TauCeti.lineDerivOp_postcompCLM, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]

/-- Directional derivative of `testToSchwartzℂ φ` matches the inner product with `∇φ`. -/
theorem testToSchwartzℂ_lineDerivOp_eq (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) (v x : Space n) :
    (∂_{v} (testToSchwartzℂ φ)) x = ((⟪v, _root_.gradient (φ : Space n → ℝ) x⟫_ℝ : ℝ) : ℂ) := by
  rw [testToSchwartzℂ, testToSchwartzℂ_lineDerivOp, lineDerivOp_testToSchwartz]

/-- Laplacian of `testToSchwartzℂ φ` agrees pointwise with `(Δφ : ℂ)`. -/
theorem testToSchwartzℂ_laplacian (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) (x : Space n) :
    (Δ (testToSchwartzℂ φ)) x = ((Δ (φ : Space n → ℝ) x : ℝ) : ℂ) := by
  rw [testToSchwartzℂ, TauCeti.laplacian_postcompCLM, SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply, SchwartzMap.laplacian_apply]
  exact congrArg (fun h : Space n → ℝ ↦ ((Δ h x : ℝ) : ℂ)) (funext (testToSchwartz_apply φ))

private lemma norm_hessian_pt_le (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) (x : Space n) :
    ‖(TauCeti.iteratedGradientChain (φ : Space n → ℝ) 1 x : Space n →L[ℝ] Space n)‖ ^ 2 ≤
      ∑ i, ∑ j, ‖(∂_{stdOrthonormalBasis ℝ (Space n) i}
        (∂_{stdOrthonormalBasis ℝ (Space n) j} (testToSchwartzℂ φ))) x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (Space n)
  let f : 𝓢(Space n, ℝ) := testToSchwartz φ
  let g : 𝓢(Space n, ℂ) := testToSchwartzℂ φ
  refine (norm_clm_sq_le_sum_sum_inner_sq _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  let df : 𝓢(Space n, ℝ) := ∂_{b j} f
  have h_id (y : Space n) :
      ⟪b j, _root_.gradient (φ : Space n → ℝ) y⟫_ℝ = df y :=
    (lineDerivOp_testToSchwartz φ (b j) y).symm
  have hcd : ContDiff ℝ ∞ (_root_.gradient (φ : Space n → ℝ)) := by
    simpa only [← TauCeti.iteratedGradientChain_zero] using
      contDiff_iff_contDiffAt.mpr fun z ↦
        TauCeti.contDiffAt_iteratedGradientChain φ.contDiff.contDiffAt 0 (by simp)
  have hfd1 : HasFDerivAt (fun y ↦ ⟪b j, _root_.gradient (φ : Space n → ℝ) y⟫_ℝ)
      ((innerSL ℝ (b j)).comp (fderiv ℝ (_root_.gradient (φ : Space n → ℝ)) x)) x :=
    (innerSL ℝ (b j)).hasFDerivAt.comp x (hcd.differentiable (by simp) x).hasFDerivAt
  have hfd2 : HasFDerivAt (fun y ↦ df y) (fderiv ℝ (df : Space n → ℝ) x) x :=
    ((df.smooth 1).differentiable one_ne_zero x).hasFDerivAt
  have heq_fd : (innerSL ℝ (b j)).comp (fderiv ℝ (_root_.gradient (φ : Space n → ℝ)) x) =
      fderiv ℝ (df : Space n → ℝ) x :=
    (hfd1.congr_of_eventuallyEq (.of_forall fun y ↦ (h_id y).symm)).unique hfd2
  have hcomp : ⟪TauCeti.iteratedGradientChain (φ : Space n → ℝ) 1 x (b i), b j⟫_ℝ =
      (∂_{b i} df) x := by
    rw [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero,
      real_inner_comm]
    have := congrArg (fun L : Space n →L[ℝ] ℝ ↦ L (b i)) heq_fd
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv] using this
  have hg_eq : (∂_{b i} (∂_{b j} g)) x = ((∂_{b i} df x : ℝ) : ℂ) := by
    rw [show g = f.postcompCLM Complex.ofRealCLM from rfl, TauCeti.lineDerivOp_postcompCLM]
    exact testToSchwartzℂ_lineDerivOp df (b i) x
  rw [hcomp, hg_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `‖h2HessianL n u‖ ≤ ‖weakLaplacianL n u‖` for all `u ∈ H²(ℝⁿ)`. -/
theorem norm_h2HessianL_le_weakLaplacianL (u : H2Space n) :
    ‖h2HessianL n u‖ ≤ ‖weakLaplacianL n u‖ := by
  have h_test (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
      ‖h2HessianL n (h2OfTest n φ)‖ ^ 2 ≤ ‖weakLaplacianL n (h2OfTest n φ)‖ ^ 2 := by
    let b := stdOrthonormalBasis ℝ (Space n)
    let g : 𝓢(Space n, ℂ) := testToSchwartzℂ φ
    have h1 := h2HessianL_ae_eq (h2OfTest n φ)
    have h2 := (TauCeti.iteratedGradientTestFunctionLp_apply_ae
      (mu := volume) (Omega := ⊤) 2 1 φ).filter_mono
      (le_of_eq (congrArg ae (topRestrict_eq n).symm))
    have hig : TauCeti.Wkp.iteratedGradient 1 (h2OfTest n φ) =
        TauCeti.iteratedGradientTestFunctionLp (mu := volume) (Omega := ⊤) 2 1 φ := by
      simpa only [h2OfTest] using
        TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 1 φ
    have hpt_ae : ∀ᵐ x ∂(volume : Measure (Space n)),
        ‖h2HessianL n (h2OfTest n φ) x‖ ^ 2 ≤ ∑ i, ∑ j, ‖(∂_{b i} (∂_{b j} g)) x‖ ^ 2 := by
      filter_upwards [h1, h2] with x hx₁ hx₂
      have h_eq : (h2HessianL n (h2OfTest n φ) x : Space n →L[ℝ] Space n) =
          TauCeti.iteratedGradientChain (φ : Space n → ℝ) 1 x := by
        rw [hx₁, hig, hx₂, TauCeti.iteratedGradientTestFunction_def]
      simpa only [h_eq] using norm_hessian_pt_le φ x
    have hint1 : Integrable (fun x ↦ ‖h2HessianL n (h2OfTest n φ) x‖ ^ 2) :=
      (Lp.memLp (h2HessianL n (h2OfTest n φ))).integrable_norm_pow two_ne_zero
    have hint2 (i j) : Integrable (fun x ↦ ‖(∂_{b i} (∂_{b j} g)) x‖ ^ 2) :=
      ((∂_{b i} (∂_{b j} g)).memLp 2).integrable_norm_pow two_ne_zero
    have hint2_sum : Integrable (fun x ↦ ∑ i, ∑ j, ‖(∂_{b i} (∂_{b j} g)) x‖ ^ 2) := by
      simpa only [Finset.sum_apply] using
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint2 i j
    have hLap : ‖weakLaplacianL n (h2OfTest n φ)‖ ^ 2 = ‖(Δ g).toLp 2‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [weakLaplacianL_h2OfTest_ae_eq φ, (Δ g).coeFn_toLp 2] with x hx₁ hx₂
      rw [hx₁, hx₂, testToSchwartzℂ_laplacian φ x, Complex.norm_real]
    have h_eq1 : ‖h2HessianL n (h2OfTest n φ)‖ ^ 2 = ∫ x, ‖h2HessianL n (h2OfTest n φ) x‖ ^ 2 :=
      (Lp.integral_norm_sq_eq_norm_sq (h2HessianL n (h2OfTest n φ))).symm
    have h_mono : ∫ x, ‖h2HessianL n (h2OfTest n φ) x‖ ^ 2 ≤
        ∫ x, ∑ i, ∑ j, ‖(∂_{b i} (∂_{b j} g)) x‖ ^ 2 :=
      integral_mono_ae hint1 hint2_sum hpt_ae
    have h_eq2 : ∫ x, ∑ i, ∑ j, ‖(∂_{b i} (∂_{b j} g)) x‖ ^ 2 =
        ∑ i, ∑ j, ∫ x, ‖(∂_{b i} (∂_{b j} g)) x‖ ^ 2 := by
      have hsub (i) : Integrable (fun x ↦ ∑ j, ‖(∂_{b i} (∂_{b j} g)) x‖ ^ 2) := by
        simpa only [Finset.sum_apply] using integrable_finsetSum _ fun j _ ↦ hint2 i j
      rw [integral_finsetSum _ fun i _ ↦ hsub i]
      refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint2 i j
    have h_eq3 : ∑ i, ∑ j, ∫ x, ‖(∂_{b i} (∂_{b j} g)) x‖ ^ 2 =
        ∑ i, ∑ j, ‖(∂_{b i} (∂_{b j} g)).toLp 2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(∂_{b i} (∂_{b j} g)).coeFn_toLp 2] with x hx
      rw [hx]
    have h_eq4 : ∑ i, ∑ j, ‖(∂_{b i} (∂_{b j} g)).toLp 2‖ ^ 2 = ‖(Δ g).toLp 2‖ ^ 2 :=
      SchwartzMap.sum_sum_norm_toLp_lineDerivOp_lineDerivOp_sq b g
    linarith [h_eq1, h_mono, h_eq2, h_eq3, h_eq4, hLap]
  have h_test' (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
      ‖h2HessianL n (h2OfTest n φ)‖ ≤ ‖weakLaplacianL n (h2OfTest n φ)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h_test φ)
  refine (denseRange_h2OfTest n).induction_on u ?_ h_test'
  exact isClosed_le (h2HessianL n).continuous.norm (weakLaplacianL n).continuous.norm

/-- The `H²(ℝⁿ)` norm is controlled by the `L²` norm and the `L²` norm of the weak Laplacian:
`‖u‖²_{H²} ≤ 2 (‖u‖²_{L²} + ‖Δu‖²_{L²})`. -/
theorem norm_sq_h2Space_le (u : H2Space n) :
    ‖u‖ ^ 2 ≤ 2 * (‖h2ToL2L n u‖ ^ 2 + ‖weakLaplacianL n u‖ ^ 2) := by
  have h1 : ‖u‖ ^ 2 = ‖h2ToH1L n u‖ ^ 2 + ‖h2HessianL n u‖ ^ 2 := by
    rw [h2ToH1L_eq u, h2HessianL_norm]
    exact TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
  have h2 : ‖h2ToH1L n u‖ ^ 2 = ‖h2ToL2L n u‖ ^ 2 + ‖h1GradL n (h2ToH1L n u)‖ ^ 2 :=
    norm_sq_h1Space (h2ToH1L n u)
  have hgr : ‖h1GradL n (h2ToH1L n u)‖ ^ 2 = -⟪weakLaplacianL n u, h2ToL2L n u⟫_ℝ := by
    have := inner_weakLaplacianL_eq_neg_inner_h1GradL u (h2ToH1L n u)
    rw [← h2ToL2L_apply, real_inner_self_eq_norm_sq] at this
    linarith
  have hcs : -⟪weakLaplacianL n u, h2ToL2L n u⟫_ℝ ≤
      ‖weakLaplacianL n u‖ * ‖h2ToL2L n u‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hyoung : 2 * (‖weakLaplacianL n u‖ * ‖h2ToL2L n u‖) ≤
      ‖weakLaplacianL n u‖ ^ 2 + ‖h2ToL2L n u‖ ^ 2 := by
    nlinarith [sq_nonneg (‖weakLaplacianL n u‖ - ‖h2ToL2L n u‖)]
  have hhess : ‖h2HessianL n u‖ ^ 2 ≤ ‖weakLaplacianL n u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_h2HessianL_le_weakLaplacianL u) 2
  linarith [sq_nonneg ‖h2ToL2L n u‖, sq_nonneg ‖weakLaplacianL n u‖]

end Papers.arxiv_2111_01433
