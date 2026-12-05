module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, Yu. Petrova, N.
   Rastegaev, "Impact of dissipation ratio on vanishing viscosity solutions of the Riemann
   problem for chemical flooding model", arXiv:2111.15001, https://arxiv.org/abs/2111.15001,
   DOI: https://doi.org/10.1142/S0219891623500121. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15001.NullclinesAndPortraits
public import Papers.arxiv_2111_15001.SmoothExtension

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar ODE Vector Field and Decoupled Concentration Flow

Sets up the canonical autonomous planar ODEs `\eqref{eq:dyn_sys_cap_non-eq}` and
`\eqref{eq:dyn_sys_cap_diff}` on `Ω = (0, 1) × (c⁺, c⁻)` together with their global `C¹`
compactly supported/uniformly bounded extensions and the decoupled 1D concentration flow:

1. **`SystemKind`, `systemField`, `extVectorField`**: unified parameterization of both the
   non-equilibrium adsorption system (`\eqref{eq:dyn_sys_cap_non-eq}`) and the diffusion system
   (`\eqref{eq:dyn_sys_cap_diff}`), extending smoothly off `[0, 1]²` with a `ContDiffBump` cutoff.
2. **Decoupled 1D concentration flow `cFlow` and time parameterization `cTime`**: because `c_ξ`
   is independent of `s`, `c(ξ) = cFlow(c₀, κ⁻¹ * cFactor * ξ)` everywhere on `ℝ`, giving an
   explicit jointly continuous bijection `ℝ ≃ (c⁺, c⁻)`.

## Main declarations

* `Papers.arxiv_2111_15001.SystemKind`, `cFactor`, `systemField`, `omega`, `omegaClosure`:
  ODE system selector, right-hand side on `[0, 1]²`, and phase rectangles.
* `Papers.arxiv_2111_15001.extCapillaryFn`, `extCField`, `extVectorField`,
  `contDiff_extVectorField`: canonical global `C¹` extension agreeing with `systemField` on
  `[0, 1]²`.
* `Papers.arxiv_2111_15001.cFlow`, `cTime`, `cFlow_strictAnti`, `continuousOn_cTime`:
  1D global concentration flow and continuous inverse time map.

## Source correspondence

* `04-Dyn-system.tex` §4.1 (`\eqref{eq:dyn_sys_cap_non-eq}`, `\eqref{eq:dyn_sys_cap_diff}`),
  §4.3 (`\label{prop1}` part A), and `06-Appendix.tex`.

## Formalization Notes

None in the local existence/continuity setup.
-/

open Filter Metric Set Topology
open scoped ContDiff NNReal

noncomputable section

namespace Papers.arxiv_2111_15001

section SystemAndDomain

public section

/-- Selection between the non-equilibrium adsorption (`\eqref{eq:dyn_sys_cap_non-eq}`) and
chemical diffusion (`\eqref{eq:dyn_sys_cap_diff}`) regularizations. -/
inductive SystemKind
  | nonEq
  | diff
  deriving DecidableEq, Repr

/-- Positive speed-dependent multiplier in the concentration ODE: `(v * d₁)⁻¹` for `nonEq` and `v`
for `diff`. -/
@[expose] def cFactor (sys : SystemKind) (d₁ v : ℝ) : ℝ :=
  match sys with
  | .nonEq => (v * d₁)⁻¹
  | .diff => v

theorem cFactor_def (sys : SystemKind) (d₁ v : ℝ) :
    cFactor sys d₁ v = match sys with | .nonEq => (v * d₁)⁻¹ | .diff => v := rfl

@[simp]
theorem cFactor_nonEq (d₁ v : ℝ) : cFactor .nonEq d₁ v = (v * d₁)⁻¹ := rfl

@[simp]
theorem cFactor_diff (d₁ v : ℝ) : cFactor .diff d₁ v = v := rfl

theorem cFactor_pos (sys : SystemKind) {d₁ v : ℝ} (hd1 : 0 < d₁) (hv : 0 < v) :
    0 < cFactor sys d₁ v := by
  cases sys <;> simp only [cFactor_nonEq, cFactor_diff] <;> positivity

/-- Intrinsic planar vector field of `\eqref{eq:dyn_sys_cap_non-eq}` /
`\eqref{eq:dyn_sys_cap_diff}` on `[0, 1]²`. -/
@[expose] def systemField (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let d₁ := adsorptionChordSlope a cMinus cPlus
  let d₂ := adsorptionIntercept a cMinus cPlus
  ((f p - v * (p.1 + d₁)) / A p, κ⁻¹ * cFactor sys d₁ v * (d₁ * p.2 - d₂ - a p.2))

theorem systemField_def (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v : ℝ) (p : ℝ × ℝ) :
    systemField sys f a A cMinus cPlus κ v p =
      ((f p - v * (p.1 + adsorptionChordSlope a cMinus cPlus)) / A p,
        κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
          (adsorptionChordSlope a cMinus cPlus * p.2 -
            adsorptionIntercept a cMinus cPlus - a p.2)) := rfl

/-- Open phase domain `Ω = (0, 1) × (c⁺, c⁻)`. -/
@[expose] def omega (cPlus cMinus : ℝ) : Set (ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo cPlus cMinus

theorem omega_def (cPlus cMinus : ℝ) : omega cPlus cMinus = Ioo (0 : ℝ) 1 ×ˢ Ioo cPlus cMinus :=
  rfl

@[simp]
theorem mem_omega_iff {cPlus cMinus : ℝ} {p : ℝ × ℝ} :
    p ∈ omega cPlus cMinus ↔ p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo cPlus cMinus :=
  Iff.rfl

/-- Closed phase rectangle `[0, 1] × [c⁺, c⁻]`. -/
@[expose] def omegaClosure (cPlus cMinus : ℝ) : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc cPlus cMinus

theorem omegaClosure_def (cPlus cMinus : ℝ) :
    omegaClosure cPlus cMinus = Icc (0 : ℝ) 1 ×ˢ Icc cPlus cMinus := rfl

@[simp]
theorem mem_omegaClosure_iff {cPlus cMinus : ℝ} {p : ℝ × ℝ} :
    p ∈ omegaClosure cPlus cMinus ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc cPlus cMinus :=
  Iff.rfl

end

end SystemAndDomain

section Helpers

private lemma locallyLipschitz_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : E → F} (hV : ContDiff ℝ 1 V) (x : E) :
    ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball x r) := by
  have hx := hV.contDiffAt (x := x)
  have hdf := (hV.differentiable one_ne_zero x).hasFDerivAt
  obtain ⟨s, hs, hL⟩ := (hx.hasStrictFDerivAt hdf one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt
    (‖fderiv ℝ V x‖₊ + 1) (lt_add_one _)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r, hr, ‖fderiv ℝ V x‖₊ + 1, hL.mono hrs⟩

public section

/-- `unitBump` equals `1` everywhere on `[0, 1]`. -/
theorem unitBump_eq_one_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : unitBump x = 1 := by
  apply unitBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
  change x - 1 / 2 ≤ 1 / 2 ∧ 1 / 2 - x ≤ 1 / 2
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- `unitBump` vanishes outside `[-1 / 4, 5 / 4]`. -/
theorem unitBump_eq_zero_notIcc {x : ℝ} (hx : x ∉ Icc (-1 / 4 : ℝ) (5 / 4)) :
    unitBump x = 0 := by
  apply unitBump.zero_of_le_dist
  change (3 / 4 : ℝ) ≤ dist x (1 / 2)
  rw [Real.dist_eq]
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)

end

private lemma bounded_of_contDiff_support_Icc {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} (hg : Continuous g) (hsupp : ∀ x ∉ Icc (-1 / 4 : ℝ) (5 / 4), g x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖g x‖ ≤ M := by
  have hne : (Icc (-1 / 4 : ℝ) (5 / 4)).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨xmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg.norm.continuousOn
  refine ⟨max 0 ‖g xmax‖, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (5 / 4)
  · exact (hmax hx).trans (le_max_right _ _)
  · rw [hsupp x hx, norm_zero]
    exact le_max_left _ _

end Helpers

section CapillaryAndExtField

public section

/-- Canonical `C¹` globally bounded positive extension of `A` from `[0, 1]²` to `ℝ²`. -/
def extCapillaryFn (A : ℝ × ℝ → ℝ) (hA : CapillaryAssumptions A) : ℝ × ℝ → ℝ :=
  (exists_extendCapillary hA).choose

theorem contDiff_extCapillaryFn {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) :
    ContDiff ℝ 1 (extCapillaryFn A hA) :=
  (exists_extendCapillary hA).choose_spec.choose_spec.choose_spec.1

theorem exists_bounds_extCapillaryFn {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) :
    ∃ m M : ℝ, 0 < m ∧ ∀ p : ℝ × ℝ, m ≤ extCapillaryFn A hA p ∧ extCapillaryFn A hA p ≤ M :=
  let hspec := (exists_extendCapillary hA).choose_spec
  ⟨hspec.choose, hspec.choose_spec.choose, hspec.choose_spec.choose_spec.2.1,
    hspec.choose_spec.choose_spec.2.2.1⟩

theorem extCapillaryFn_pos {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) (p : ℝ × ℝ) :
    0 < extCapillaryFn A hA p :=
  let ⟨_, _, hm, hbd⟩ := exists_bounds_extCapillaryFn hA
  lt_of_lt_of_le hm (hbd p).1

theorem extCapillaryFn_eq_on {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    extCapillaryFn A hA p = A p :=
  (exists_extendCapillary hA).choose_spec.choose_spec.choose_spec.2.2.2.1 p hp

/-- Smooth globally bounded 1D concentration vector field extending `c ↦ d₁ c - d₂ - a(c)`. -/
@[expose] def extCField (a : ℝ → ℝ) (cMinus cPlus c : ℝ) : ℝ :=
  unitBump c * (adsorptionChordSlope a cMinus cPlus * c -
    adsorptionIntercept a cMinus cPlus - extendAdsorption a c)

theorem extCField_def (a : ℝ → ℝ) (cMinus cPlus c : ℝ) :
    extCField a cMinus cPlus c = unitBump c * (adsorptionChordSlope a cMinus cPlus * c -
      adsorptionIntercept a cMinus cPlus - extendAdsorption a c) := rfl

theorem contDiff_extCField {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) (cMinus cPlus : ℝ) :
    ContDiff ℝ 1 (extCField a cMinus cPlus) := by
  have hb : ContDiff ℝ 1 unitBump := unitBump.contDiff (n := (1 : ℕ∞))
  have hae : ContDiff ℝ 1 (extendAdsorption a) :=
    (contDiff_extendAdsorption ha.1).of_le (by decide)
  have hlin : ContDiff ℝ 1 (fun c ↦ adsorptionChordSlope a cMinus cPlus * c -
      adsorptionIntercept a cMinus cPlus) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact hb.mul (hlin.sub hae)

theorem extCField_support {a : ℝ → ℝ} {cMinus cPlus c : ℝ}
    (hc : c ∉ Icc (-1 / 4 : ℝ) (5 / 4)) : extCField a cMinus cPlus c = 0 := by
  simp [extCField_def, unitBump_eq_zero_notIcc hc]

theorem extCField_eq_on {a : ℝ → ℝ} {cMinus cPlus c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    extCField a cMinus cPlus c =
      adsorptionChordSlope a cMinus cPlus * c - adsorptionIntercept a cMinus cPlus - a c := by
  simp [extCField_def, unitBump_eq_one_Icc hc, extendAdsorption_eq_on hc]

end

private lemma extCField_lip {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) (cMinus cPlus : ℝ) :
    ∀ x : ℝ, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (extCField a cMinus cPlus) (Metric.ball x r) :=
  locallyLipschitz_of_contDiff (contDiff_extCField ha cMinus cPlus)

private lemma extCField_bdd {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) (cMinus cPlus : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖extCField a cMinus cPlus x‖ ≤ M :=
  bounded_of_contDiff_support_Icc (contDiff_extCField ha cMinus cPlus).continuous
    fun _ hx ↦ extCField_support hx

public section

/-- Canonical global `C¹`, uniformly bounded vector field extending `systemField` from `[0, 1]²`
to `ℝ²` (`c`-component decoupled and depending only on `c`). -/
@[expose] def extVectorField (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let d₁ := adsorptionChordSlope a cMinus cPlus
  (unitBump p.1 * unitBump p.2 *
      ((extendFlux f p - v * (p.1 + d₁)) / extCapillaryFn A hA p),
    κ⁻¹ * cFactor sys d₁ v * extCField a cMinus cPlus p.2)

theorem extVectorField_def (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ) (p : ℝ × ℝ) :
    extVectorField sys f a A hA cMinus cPlus κ v p =
      (unitBump p.1 * unitBump p.2 *
          ((extendFlux f p - v * (p.1 + adsorptionChordSlope a cMinus cPlus)) /
            extCapillaryFn A hA p),
        κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
          extCField a cMinus cPlus p.2) := rfl

theorem extVectorField_eq_systemField_of_mem (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    extVectorField sys f a A hA cMinus cPlus κ v p =
      systemField sys f a A cMinus cPlus κ v p := by
  rw [extVectorField_def, systemField_def, unitBump_eq_one_Icc hp.1, unitBump_eq_one_Icc hp.2,
    one_mul, one_mul, extendFlux_eq_on hp, extCapillaryFn_eq_on hA hp, extCField_eq_on hp.2]

theorem contDiff_extVectorField (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ) :
    ContDiff ℝ 1 (extVectorField sys f a A hA cMinus cPlus κ v) := by
  have hb1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ unitBump p.1) :=
    (unitBump.contDiff (n := (1 : ℕ∞))).comp contDiff_fst
  have hb2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ unitBump p.2) :=
    (unitBump.contDiff (n := (1 : ℕ∞))).comp contDiff_snd
  have hf_cd : ContDiff ℝ 1 (extendFlux f) := (contDiff_extendFlux hf.1).of_le (by decide)
  have hs_num : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      extendFlux f p - v * (p.1 + adsorptionChordSlope a cMinus cPlus)) :=
    hf_cd.sub (contDiff_const.mul (contDiff_fst.add contDiff_const))
  have hs_div : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      (extendFlux f p - v * (p.1 + adsorptionChordSlope a cMinus cPlus)) /
        extCapillaryFn A hA p) :=
    hs_num.div (contDiff_extCapillaryFn hA) fun p ↦ (extCapillaryFn_pos hA p).ne'
  have hc_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
        extCField a cMinus cPlus p.2) :=
    contDiff_const.mul ((contDiff_extCField ha cMinus cPlus).comp contDiff_snd)
  exact ((hb1.mul hb2).mul hs_div).prodMk hc_cd

end

end CapillaryAndExtField

section ConcentrationFlow

public section

/-- Canonical decoupled 1D concentration flow `τ ↦ cFlow a ha cMinus cPlus c₀ τ` solving
`c'(τ) = d₁ * c(τ) - d₂ - a(c(τ))` inside `[0, 1]`. -/
def cFlow (a : ℝ → ℝ) (ha : AdsorptionAssumptions a) (cMinus cPlus c₀ τ : ℝ) : ℝ :=
  ODE.boundedLipschitzFlow (extCField a cMinus cPlus)
    (extCField_lip ha cMinus cPlus) (extCField_bdd ha cMinus cPlus) c₀ τ

@[simp]
theorem cFlow_zero (a : ℝ → ℝ) (ha : AdsorptionAssumptions a) (cMinus cPlus c₀ : ℝ) :
    cFlow a ha cMinus cPlus c₀ 0 = c₀ :=
  ODE.boundedLipschitzFlow_zero _ _ _ c₀

theorem hasDerivAt_cFlow (a : ℝ → ℝ) (ha : AdsorptionAssumptions a)
    (cMinus cPlus c₀ τ : ℝ) :
    HasDerivAt (cFlow a ha cMinus cPlus c₀)
      (extCField a cMinus cPlus (cFlow a ha cMinus cPlus c₀ τ)) τ :=
  ODE.hasDerivAt_boundedLipschitzFlow _ _ _ c₀ τ

theorem cFlow_add (a : ℝ → ℝ) (ha : AdsorptionAssumptions a) (cMinus cPlus c₀ s t : ℝ) :
    cFlow a ha cMinus cPlus c₀ (s + t) =
      cFlow a ha cMinus cPlus (cFlow a ha cMinus cPlus c₀ s) t :=
  ODE.boundedLipschitzFlow_add _ _ _ c₀ s t

theorem continuous_cFlow (a : ℝ → ℝ) (ha : AdsorptionAssumptions a) (cMinus cPlus : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ cFlow a ha cMinus cPlus p.1 p.2) :=
  ODE.continuous_boundedLipschitzFlow _ _ _

theorem cFlow_eq_cPlus {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (τ : ℝ) :
    cFlow a ha cMinus cPlus cPlus τ = cPlus := by
  refine ODE.boundedLipschitzFlow_eq_self_of_zero _ _ _ ?_ τ
  rw [extCField_eq_on ⟨hcP0, hcPM.le.trans hcM1⟩, adsorptionChordSlope_apply,
    adsorptionIntercept_apply]
  have hne : cMinus - cPlus ≠ 0 := sub_ne_zero.mpr hcPM.ne'
  field_simp [hne]; ring

theorem cFlow_eq_cMinus {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (τ : ℝ) :
    cFlow a ha cMinus cPlus cMinus τ = cMinus := by
  refine ODE.boundedLipschitzFlow_eq_self_of_zero _ _ _ ?_ τ
  rw [extCField_eq_on ⟨hcP0.trans hcPM.le, hcM1⟩, adsorptionChordSlope_apply,
    adsorptionIntercept_apply]
  have hne : cMinus - cPlus ≠ 0 := sub_ne_zero.mpr hcPM.ne'
  field_simp [hne]; ring

theorem cFlow_mem_Ioo {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus) (τ : ℝ) :
    cFlow a ha cMinus cPlus c₀ τ ∈ Ioo cPlus cMinus := by
  have hcPM : cPlus < cMinus := hc₀.1.trans hc₀.2
  have hcont : Continuous (cFlow a ha cMinus cPlus c₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cFlow a ha cMinus cPlus c₀ t).continuousAt
  have hconn : IsConnected (Icc (min τ 0) (max τ 0)) := isConnected_Icc min_le_max
  constructor
  · by_contra hle
    push Not at hle
    have hivt : cPlus ∈ Icc (cFlow a ha cMinus cPlus c₀ τ) (cFlow a ha cMinus cPlus c₀ 0) :=
      ⟨hle, by rw [cFlow_zero]; exact hc₀.1.le⟩
    obtain ⟨t₁, _, ht₁⟩ :=
      (hconn.image _ hcont.continuousOn).Icc_subset
        (mem_image_of_mem _ (by cases le_total τ 0 <;> simp [*]))
        (mem_image_of_mem _ (by cases le_total τ 0 <;> simp [*])) hivt
    have heq : c₀ = cFlow a ha cMinus cPlus (cFlow a ha cMinus cPlus c₀ t₁) (-t₁) := by
      rw [← cFlow_add, add_neg_cancel, cFlow_zero]
    rw [ht₁, cFlow_eq_cPlus ha hcP0 hcPM hcM1] at heq
    exact hc₀.1.ne' heq
  · by_contra hge
    push Not at hge
    have hivt : cMinus ∈ Icc (cFlow a ha cMinus cPlus c₀ 0) (cFlow a ha cMinus cPlus c₀ τ) :=
      ⟨by rw [cFlow_zero]; exact hc₀.2.le, hge⟩
    obtain ⟨t₁, _, ht₁⟩ :=
      (hconn.image _ hcont.continuousOn).Icc_subset
        (mem_image_of_mem _ (by cases le_total τ 0 <;> simp [*]))
        (mem_image_of_mem _ (by cases le_total τ 0 <;> simp [*])) hivt
    have heq : c₀ = cFlow a ha cMinus cPlus (cFlow a ha cMinus cPlus c₀ t₁) (-t₁) := by
      rw [← cFlow_add, add_neg_cancel, cFlow_zero]
    rw [ht₁, cFlow_eq_cMinus ha hcP0 hcPM hcM1] at heq
    exact hc₀.2.ne heq

theorem cFlow_strictAnti {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    StrictAnti (cFlow a ha cMinus cPlus c₀) := by
  have hcPM : cPlus < cMinus := hc₀.1.trans hc₀.2
  have hneg := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).2.1
  refine strictAnti_of_deriv_neg fun τ ↦ ?_
  rw [(hasDerivAt_cFlow a ha cMinus cPlus c₀ τ).deriv]
  have hmem := cFlow_mem_Ioo ha hcP0 hcM1 hc₀ τ
  rw [extCField_eq_on ⟨hcP0.trans hmem.1.le, hmem.2.le.trans hcM1⟩]
  exact hneg _ hmem

theorem cFlow_tendsto_atTop {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    Tendsto (cFlow a ha cMinus cPlus c₀) atTop (𝓝 cPlus) := by
  have hanti := cFlow_strictAnti ha hcP0 hcM1 hc₀
  have hmem : ∀ τ, cFlow a ha cMinus cPlus c₀ τ ∈ Ioo cPlus cMinus :=
    cFlow_mem_Ioo ha hcP0 hcM1 hc₀
  have hdisj := tendsto_atTop_of_antitone hanti.antitone
  have hnot : ¬ Tendsto (cFlow a ha cMinus cPlus c₀) atTop atBot := fun hb ↦ by
    obtain ⟨τ, hτ⟩ := (hb.eventually (Iic_mem_atBot (cPlus - 1))).exists
    linarith [(hmem τ).1, hτ]
  obtain ⟨L, hL⟩ := hdisj.resolve_left hnot
  have hL_ge : cPlus ≤ L := ge_of_tendsto hL (Eventually.of_forall fun τ ↦ (hmem τ).1.le)
  have hL_lt : L < cMinus := by
    have h1 := hanti zero_lt_one
    rw [cFlow_zero] at h1
    have hle1 : L ≤ cFlow a ha cMinus cPlus c₀ 1 :=
      le_of_tendsto hL (eventually_ge_atTop 1 |>.mono fun τ hτ ↦ hanti.antitone hτ)
    linarith [hc₀.2]
  have hL_shift : Tendsto (fun τ ↦ cFlow a ha cMinus cPlus c₀ (τ + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hL_flow : Tendsto (fun τ ↦ cFlow a ha cMinus cPlus (cFlow a ha cMinus cPlus c₀ τ) 1)
      atTop (𝓝 (cFlow a ha cMinus cPlus L 1)) :=
    ((continuous_cFlow a ha cMinus cPlus).continuousAt (x := (L, 1))).tendsto.comp
      (hL.prodMk_nhds tendsto_const_nhds)
  have hfix : cFlow a ha cMinus cPlus L 1 = L :=
    tendsto_nhds_unique hL_flow (hL_shift.congr fun τ ↦ cFlow_add a ha cMinus cPlus c₀ τ 1)
  rcases eq_or_lt_of_le hL_ge with rfl | hL_gt
  · exact hL
  · have hlt := cFlow_strictAnti ha hcP0 hcM1 ⟨hL_gt, hL_lt⟩ zero_lt_one
    rw [cFlow_zero] at hlt
    exact absurd hfix hlt.ne

theorem cFlow_tendsto_atBot {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    Tendsto (cFlow a ha cMinus cPlus c₀) atBot (𝓝 cMinus) := by
  have hanti := cFlow_strictAnti ha hcP0 hcM1 hc₀
  have hmem : ∀ τ, cFlow a ha cMinus cPlus c₀ τ ∈ Ioo cPlus cMinus :=
    cFlow_mem_Ioo ha hcP0 hcM1 hc₀
  have hdisj := tendsto_atBot_of_antitone hanti.antitone
  have hnot : ¬ Tendsto (cFlow a ha cMinus cPlus c₀) atBot atTop := fun hb ↦ by
    obtain ⟨τ, hτ⟩ := (hb.eventually (Ici_mem_atTop (cMinus + 1))).exists
    linarith [(hmem τ).2, hτ]
  obtain ⟨L, hL⟩ := hdisj.resolve_left hnot
  have hL_le : L ≤ cMinus := le_of_tendsto hL (Eventually.of_forall fun τ ↦ (hmem τ).2.le)
  have hL_gt : cPlus < L := by
    have h1 := hanti (by norm_num : (-1 : ℝ) < 0)
    rw [cFlow_zero] at h1
    have hge1 : cFlow a ha cMinus cPlus c₀ (-1) ≤ L :=
      ge_of_tendsto hL (eventually_le_atBot (-1) |>.mono fun τ hτ ↦ hanti.antitone hτ)
    linarith [hc₀.1]
  have hL_shift : Tendsto (fun τ ↦ cFlow a ha cMinus cPlus c₀ (τ + 1)) atBot (𝓝 L) :=
    hL.comp (tendsto_id.atBot_add tendsto_const_nhds)
  have hL_flow : Tendsto (fun τ ↦ cFlow a ha cMinus cPlus (cFlow a ha cMinus cPlus c₀ τ) 1)
      atBot (𝓝 (cFlow a ha cMinus cPlus L 1)) :=
    ((continuous_cFlow a ha cMinus cPlus).continuousAt (x := (L, 1))).tendsto.comp
      (hL.prodMk_nhds tendsto_const_nhds)
  have hfix : cFlow a ha cMinus cPlus L 1 = L :=
    tendsto_nhds_unique hL_flow (hL_shift.congr fun τ ↦ cFlow_add a ha cMinus cPlus c₀ τ 1)
  rcases eq_or_lt_of_le hL_le with rfl | hL_lt
  · exact hL
  · have hlt := cFlow_strictAnti ha hcP0 hcM1 ⟨hL_gt, hL_lt⟩ zero_lt_one
    rw [cFlow_zero] at hlt
    exact absurd hfix hlt.ne

theorem existsUnique_cFlow_eq {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus c₀ c : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc : c ∈ Ioo cPlus cMinus) :
    ∃! τ : ℝ, cFlow a ha cMinus cPlus c₀ τ = c := by
  have hbot := cFlow_tendsto_atBot ha hcP0 hcM1 hc₀
  have htop := cFlow_tendsto_atTop ha hcP0 hcM1 hc₀
  obtain ⟨τ₁, hτ₁⟩ := (hbot.eventually (Ioi_mem_nhds hc.2)).exists
  obtain ⟨τ₂, hτ₂⟩ := (htop.eventually (Iio_mem_nhds hc.1)).exists
  have hτ12 : τ₁ ≤ τ₂ := by
    by_contra hlt; push Not at hlt
    have := (cFlow_strictAnti ha hcP0 hcM1 hc₀) hlt
    linarith
  have hcont : Continuous (cFlow a ha cMinus cPlus c₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cFlow a ha cMinus cPlus c₀ t).continuousAt
  obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc' hτ12 hcont.continuousOn ⟨hτ₂.le, hτ₁.le⟩
  exact ⟨τ, hτ, fun τ' hτ' ↦ (cFlow_strictAnti ha hcP0 hcM1 hc₀).injective (hτ'.trans hτ.symm)⟩

/-- Unique concentration transition time `cTime a ha cMinus cPlus c₀ c` solving
`cFlow a ha cMinus cPlus c₀ τ = c` for `c₀, c ∈ (c⁺, c⁻)`. -/
def cTime (a : ℝ → ℝ) (ha : AdsorptionAssumptions a) (cMinus cPlus c₀ c : ℝ) : ℝ :=
  sInf {τ : ℝ | cFlow a ha cMinus cPlus c₀ τ ≤ c}

theorem cTime_spec {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus c₀ c : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc : c ∈ Ioo cPlus cMinus) :
    cFlow a ha cMinus cPlus c₀ (cTime a ha cMinus cPlus c₀ c) = c ∧
      (∀ τ : ℝ, cFlow a ha cMinus cPlus c₀ τ = c ↔ τ = cTime a ha cMinus cPlus c₀ c) := by
  obtain ⟨τ₀, hτ₀, huniq⟩ := existsUnique_cFlow_eq ha hcP0 hcM1 hc₀ hc
  have hanti := cFlow_strictAnti ha hcP0 hcM1 hc₀
  have hset : {τ : ℝ | cFlow a ha cMinus cPlus c₀ τ ≤ c} = Ici τ₀ := by
    ext τ
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · intro hle
      by_contra hlt; push Not at hlt
      exact (hanti hlt).not_ge (hτ₀ ▸ hle)
    · intro hge
      exact hτ₀ ▸ hanti.antitone hge
  have hct : cTime a ha cMinus cPlus c₀ c = τ₀ := by
    rw [cTime, hset, csInf_Ici]
  rw [hct]
  exact ⟨hτ₀, fun τ ↦ ⟨fun h ↦ huniq τ h, fun h ↦ h ▸ hτ₀⟩⟩

theorem cTime_self {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    cTime a ha cMinus cPlus c₀ c₀ = 0 :=
  ((cTime_spec ha hcP0 hcM1 hc₀ hc₀).2 0).mp (cFlow_zero a ha cMinus cPlus c₀) |>.symm

theorem cTime_add {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus c₀ c₁ c₂ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc₁ : c₁ ∈ Ioo cPlus cMinus) (hc₂ : c₂ ∈ Ioo cPlus cMinus) :
    cTime a ha cMinus cPlus c₀ c₁ + cTime a ha cMinus cPlus c₁ c₂ =
      cTime a ha cMinus cPlus c₀ c₂ := by
  refine ((cTime_spec ha hcP0 hcM1 hc₀ hc₂).2 _).mp ?_
  rw [cFlow_add, (cTime_spec ha hcP0 hcM1 hc₀ hc₁).1, (cTime_spec ha hcP0 hcM1 hc₁ hc₂).1]

theorem continuousOn_cTime {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ cTime a ha cMinus cPlus p.1 p.2)
      (Ioo cPlus cMinus ×ˢ Ioo cPlus cMinus) := by
  intro ⟨c₀, c⟩ ⟨hc₀, hc⟩
  change c₀ ∈ Ioo cPlus cMinus at hc₀
  change c ∈ Ioo cPlus cMinus at hc
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set τ₀ := cTime a ha cMinus cPlus c₀ c
  have hτ₀ := (cTime_spec ha hcP0 hcM1 hc₀ hc).1
  have hanti := cFlow_strictAnti ha hcP0 hcM1 hc₀
  have hL : c < cFlow a ha cMinus cPlus c₀ (τ₀ - ε / 2) :=
    hτ₀ ▸ hanti (by linarith)
  have hR : cFlow a ha cMinus cPlus c₀ (τ₀ + ε / 2) < c :=
    hτ₀ ▸ hanti (by linarith)
  have hcont := continuous_cFlow a ha cMinus cPlus
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (c₀, τ₀ - ε / 2)))
    ((cFlow a ha cMinus cPlus c₀ (τ₀ - ε / 2) - c) / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (c₀, τ₀ + ε / 2)))
    ((c - cFlow a ha cMinus cPlus c₀ (τ₀ + ε / 2)) / 3) (by linarith)
  set η := min (min δ₁ δ₂)
    (min ((cFlow a ha cMinus cPlus c₀ (τ₀ - ε / 2) - c) / 3)
      ((c - cFlow a ha cMinus cPlus c₀ (τ₀ + ε / 2)) / 3))
  have hη : 0 < η := lt_min (lt_min hδ₁ hδ₂) (lt_min (by linarith) (by linarith))
  refine ⟨η, hη, fun ⟨c₀', c'⟩ ⟨hc₀', hc'⟩ hdist ↦ ?_⟩
  change c₀' ∈ Ioo cPlus cMinus at hc₀'
  change c' ∈ Ioo cPlus cMinus at hc'
  have hdc0 : dist c₀' c₀ < δ₁ :=
    (le_max_left _ _ |>.trans_lt hdist).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdc0' : dist c₀' c₀ < δ₂ :=
    (le_max_left _ _ |>.trans_lt hdist).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdc : |c' - c| < (cFlow a ha cMinus cPlus c₀ (τ₀ - ε / 2) - c) / 3 := by
    simpa [Real.dist_eq] using
      (le_max_right (dist c₀' c₀) (dist c' c) |>.trans_lt hdist).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
  have hdc' : |c' - c| < (c - cFlow a ha cMinus cPlus c₀ (τ₀ + ε / 2)) / 3 := by
    simpa [Real.dist_eq] using
      (le_max_right (dist c₀' c₀) (dist c' c) |>.trans_lt hdist).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
  have hm1 := hb₁ (x := (c₀', τ₀ - ε / 2)) (by
    change max (dist c₀' c₀) (dist (τ₀ - ε / 2) (τ₀ - ε / 2)) < δ₁
    simpa [dist_self, hδ₁] using hdc0)
  have hm2 := hb₂ (x := (c₀', τ₀ + ε / 2)) (by
    change max (dist c₀' c₀) (dist (τ₀ + ε / 2) (τ₀ + ε / 2)) < δ₂
    simpa [dist_self, hδ₂] using hdc0')
  rw [Real.dist_eq, abs_lt] at hm1 hm2
  rw [abs_lt] at hdc hdc'
  have hc_lt_1 : c' < cFlow a ha cMinus cPlus c₀' (τ₀ - ε / 2) := by linarith
  have hc_gt_2 : cFlow a ha cMinus cPlus c₀' (τ₀ + ε / 2) < c' := by linarith
  set τ' := cTime a ha cMinus cPlus c₀' c'
  have hτ' := (cTime_spec ha hcP0 hcM1 hc₀' hc').1
  have hanti' := cFlow_strictAnti ha hcP0 hcM1 hc₀'
  have hlo : τ₀ - ε / 2 < τ' := by
    by_contra hle; push Not at hle
    have := hanti'.antitone hle
    linarith
  have hhi : τ' < τ₀ + ε / 2 := by
    by_contra hge; push Not at hge
    have := hanti'.antitone hge
    linarith
  change dist τ' τ₀ < ε
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

end

end ConcentrationFlow

end Papers.arxiv_2111_15001

end
