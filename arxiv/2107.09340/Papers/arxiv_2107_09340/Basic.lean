module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Mehlitz, Gerd Wachsmuth,
   "Subdifferentiation of Nonconvex Sparsity-Promoting Functionals on Lebesgue Spaces",
   arXiv:2107.09340v1, https://arxiv.org/abs/2107.09340, DOI: https://doi.org/10.1137/21m1435173.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.MeasureTheory.Function.Lp.Duality

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Sparsity-Promoting Functionals, Partial $L^\nu$ Quantities, and $L^r$ Subdifferentials

Foundational definitions, $L^s$-$L^r$ duality representations, and continuity properties for
Patrick Mehlitz and Gerd Wachsmuth, *Subdifferentiation of nonconvex sparsity-promoting functionals
on Lebesgue spaces* (`SubdifferentialsSparsity.tex`,
`arXiv:2107.09340v1`, §§1, 2.1–2.4).

## Main declarations

- `l0Indicator`, `sparsityFunctional`, `setLpNorm`.
- `lpDualEquiv`, `lpFrechetSubdiff`, `lpLimitingSubdiff`, `lpSingularSubdiff`, `IsLpSNECAt`.
- `lowerSemicontinuous_sparsityFunctional_zero`, `continuousAt_sparsityFunctional_zero_iff`,
  `uniformContinuous_sparsityFunctional`.
- `isFiniteMeasure_restrict_of_isBounded`, `nullSingletonClass_restrict_euclideanSpace`,
  `isAtomless_restrict_euclideanSpace`, `neZero_restrict_of_measure_pos`.

## Source correspondence

- Eq. (1.1), Eq. (1.2): `l0Indicator`, `sparsityFunctional`,
  `integrable_l0Indicator_lp`, `sparsityFunctional_zero_eq_measureReal`, `integrable_abs_rpow_lp`.
- Section 2: `setLpNorm`, `setLpNorm_eq_eLpNorm_restrict`,
  `setLpNorm_toReal_eq_eLpNorm_restrict`, `setLpNorm_pos_of_ae_ne_zero`, Euclidean domain lemmas.
- Section 2.3, Lemma 2.1(b): `lpDualEquiv`, `lpFrechetSubdiff`,
  `mem_lpFrechetSubdiff_iff_liminf`, `mem_lpFrechetSubdiff_iff_toDual_mem_frechetSubdiff`,
  `neg_symm_fderiv_mem_lpFrechetSubdiff_of_isLocalMin`, `lpLimitingSubdiff`, `lpSingularSubdiff`,
  `IsLpSNECAt`, and weak-convergence / scaling-sequence characterizations.
- Lemma 2.2, Lemma 2.3:
  `lowerSemicontinuous_sparsityFunctional_zero`, `continuousAt_sparsityFunctional_zero_iff`,
  `abs_sparsityFunctional_sub_le`, `sparsityFunctional_le_measureReal_rpow_mul_norm_rpow`,
  `uniformContinuous_sparsityFunctional`, `lowerSemicontinuous_sparsityFunctional`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09340

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Scalar $\ell_0$ Indicator and Sparsity Functional -/

/-- The scalar $\ell_0$ indicator $|y|_0$ equal to `0` at `0` and `1` at nonzero reals. -/
noncomputable def l0Indicator (y : ℝ) : ℝ := if y = 0 then 0 else 1
theorem l0Indicator_def (y : ℝ) : l0Indicator y = if y = 0 then 0 else 1 := rfl
@[simp, grind =] theorem l0Indicator_zero : l0Indicator 0 = 0 := by simp [l0Indicator_def]
@[simp] theorem l0Indicator_of_ne_zero {y : ℝ} (hy : y ≠ 0) : l0Indicator y = 1 := by
  simp [l0Indicator_def, hy]
theorem l0Indicator_nonneg (y : ℝ) : 0 ≤ l0Indicator y := by by_cases hy : y = 0 <;> simp [hy]
theorem l0Indicator_le_one (y : ℝ) : l0Indicator y ≤ 1 := by by_cases hy : y = 0 <;> simp [hy]
@[simp] theorem l0Indicator_neg (y : ℝ) : l0Indicator (-y) = l0Indicator y := by
  by_cases hy : y = 0 <;> simp [hy]
@[simp] theorem l0Indicator_abs (y : ℝ) : l0Indicator |y| = l0Indicator y := by
  by_cases hy : y = 0 <;> simp [hy]

/-- The scalar $\ell_0$ indicator `l0Indicator` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_l0Indicator : LowerSemicontinuous l0Indicator := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro a
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · convert isOpen_univ; exact eq_univ_of_forall fun y ↦ ha.trans_le (l0Indicator_nonneg y)
  · convert isOpen_compl_singleton (x := (0 : ℝ)); ext y; by_cases hy : y = 0 <;> simp [hy]
  · by_cases ha1 : a < 1
    · convert isOpen_compl_singleton (x := (0 : ℝ)); ext y
      by_cases hy : y = 0 <;> simp [hy, ha.not_gt, ha1]
    · convert isOpen_empty; exact eq_empty_of_forall_notMem fun y (hy : a < l0Indicator y) ↦
        ha1 ((l0Indicator_le_one y).trans_lt' hy)

section MeasureSpaceOps

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The sparsity-promoting integral functional $q_{s,p}$ on `Lp ℝ s μ`. -/
noncomputable def sparsityFunctional (μ : Measure Ω) {s : ℝ≥0∞} (p : ℝ) (u : Lp ℝ s μ) : ℝ :=
  if p = 0 then ∫ x, l0Indicator (u x) ∂μ else ∫ x, |u x| ^ p ∂μ
theorem sparsityFunctional_def (μ : Measure Ω) {s : ℝ≥0∞} (p : ℝ) (u : Lp ℝ s μ) :
    sparsityFunctional μ p u =
      if p = 0 then ∫ x, l0Indicator (u x) ∂μ else ∫ x, |u x| ^ p ∂μ := rfl
@[simp, grind =] theorem sparsityFunctional_zero (μ : Measure Ω) {s : ℝ≥0∞} (u : Lp ℝ s μ) :
    sparsityFunctional μ 0 u = ∫ x, l0Indicator (u x) ∂μ := by simp [sparsityFunctional_def]
/-- Evaluation of `sparsityFunctional` at any nonzero exponent `p ≠ 0`. -/
theorem sparsityFunctional_of_ne_zero (μ : Measure Ω) {s : ℝ≥0∞} {p : ℝ} (hp : p ≠ 0)
    (u : Lp ℝ s μ) : sparsityFunctional μ p u = ∫ x, |u x| ^ p ∂μ := by
  simp [sparsityFunctional_def, hp]

/-- At `0 : Lp ℝ s μ`, `sparsityFunctional μ p 0 = 0` for every `0 ≤ p`. -/
theorem sparsityFunctional_apply_zero (μ : Measure Ω) {s : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) :
    sparsityFunctional μ p (0 : Lp ℝ s μ) = 0 := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rw [sparsityFunctional_zero]; exact integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ s μ).mono
      fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, l0Indicator_zero])
  · rw [sparsityFunctional_of_ne_zero μ hp_pos.ne']; exact integral_eq_zero_of_ae
      ((Lp.coeFn_zero ℝ s μ).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne'])

/-- The sparsity functional `sparsityFunctional μ p u` is nonnegative for all `p` and `u`. -/
theorem sparsityFunctional_nonneg (μ : Measure Ω) {s : ℝ≥0∞} (p : ℝ) (u : Lp ℝ s μ) :
    0 ≤ sparsityFunctional μ p u := by
  by_cases hp : p = 0
  · subst hp; rw [sparsityFunctional_zero]; exact integral_nonneg fun x ↦ l0Indicator_nonneg (u x)
  · rw [sparsityFunctional_of_ne_zero μ hp]
    exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) p

/-- Evenness: `sparsityFunctional μ p (-u) = sparsityFunctional μ p u`. -/
theorem sparsityFunctional_neg (μ : Measure Ω) {s : ℝ≥0∞} (p : ℝ) (u : Lp ℝ s μ) :
    sparsityFunctional μ p (-u) = sparsityFunctional μ p u := by
  by_cases hp : p = 0
  · subst hp; simp only [sparsityFunctional_zero]; exact integral_congr_ae
      ((Lp.coeFn_neg u).mono fun x hx ↦ by dsimp only; rw [hx, Pi.neg_apply, l0Indicator_neg])
  · rw [sparsityFunctional_of_ne_zero μ hp, sparsityFunctional_of_ne_zero μ hp]
    exact integral_congr_ae
      ((Lp.coeFn_neg u).mono fun x hx ↦ by dsimp only; rw [hx, Pi.neg_apply, abs_neg])

/-- On a finite measure space, `x ↦ l0Indicator (u x)` is integrable for every `u : Lp ℝ s μ`. -/
theorem integrable_l0Indicator_lp {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℝ≥0∞} (u : Lp ℝ s μ) :
    Integrable (fun x ↦ l0Indicator (u x)) μ :=
  Integrable.of_bound (lowerSemicontinuous_l0Indicator.measurable.comp_aemeasurable
    (Lp.aestronglyMeasurable u).aemeasurable).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦
      (Real.norm_of_nonneg (l0Indicator_nonneg (u x))).trans_le (l0Indicator_le_one (u x)))

/-- For every `u : Lp ℝ s μ`, `sparsityFunctional μ 0 u = μ.real {x | u x ≠ 0}`. -/
theorem sparsityFunctional_zero_eq_measureReal {μ : Measure Ω} {s : ℝ≥0∞}
    (u : Lp ℝ s μ) : sparsityFunctional μ 0 u = μ.real {x | u x ≠ 0} := by
  let f := (Lp.aestronglyMeasurable u).mk u
  have hae : u =ᵐ[μ] f := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hS : MeasurableSet {x | f x ≠ 0} :=
    (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable (measurableSet_singleton 0).compl
  have hcongr : ({x | u x ≠ 0} : Set Ω) =ᵐ[μ] {x | f x ≠ 0} :=
    hae.mono fun x hx ↦ by simp [hx]
  rw [sparsityFunctional_zero, measureReal_congr hcongr]
  refine (integral_congr_ae (g := ({x | f x ≠ 0}).indicator (fun _ : Ω ↦ (1 : ℝ)))
    (hae.mono fun x hx ↦ by by_cases hfx : f x = 0 <;> simp [hx, hfx])).trans ?_
  rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]

/-- On a finite measure space (`s ≠ ∞`), `x ↦ |u x| ^ p` is integrable for `0 < p ≤ s.toReal`. -/
theorem integrable_abs_rpow_lp {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℝ≥0∞} (hs_top : s ≠ ∞)
    {p : ℝ} (hp0 : 0 < p) (hps : p ≤ s.toReal) (u : Lp ℝ s μ) :
    Integrable (fun x ↦ |u x| ^ p) μ := by
  have hmem := (Lp.memLp u).mono_exponent ((ENNReal.ofReal_le_iff_le_toReal hs_top).2 hps)
  simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using hmem.integrable_norm_rpow'

/-! ### 2. Restricted Partial $L^\nu$ Quantity $\|u\|_{\nu, A}$ -/

/-- The restricted partial $L^\nu$ quantity $(\int_A |u(x)|^\nu\,\mathrm{d}\mu)^{1/\nu}$. -/
noncomputable def setLpNorm (μ : Measure Ω) {s : ℝ≥0∞} (ν : ℝ) (A : Set Ω) (u : Lp ℝ s μ) : ℝ :=
  (∫ x in A, |u x| ^ ν ∂μ) ^ (1 / ν)
theorem setLpNorm_def (μ : Measure Ω) {s : ℝ≥0∞} (ν : ℝ) (A : Set Ω) (u : Lp ℝ s μ) :
    setLpNorm μ ν A u = (∫ x in A, |u x| ^ ν ∂μ) ^ (1 / ν) := rfl
theorem setLpNorm_nonneg (μ : Measure Ω) {s : ℝ≥0∞} (ν : ℝ) (A : Set Ω) (u : Lp ℝ s μ) :
    0 ≤ setLpNorm μ ν A u :=
  Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) ν) (1 / ν)
theorem setLpNorm_congr_ae_set {μ : Measure Ω} {s : ℝ≥0∞} {ν : ℝ} {A B : Set Ω}
    (hAB : A =ᵐ[μ] B) (u : Lp ℝ s μ) : setLpNorm μ ν A u = setLpNorm μ ν B u := by
  rw [setLpNorm_def, setLpNorm_def, Measure.restrict_congr_set hAB]
/-- On a finite measure space (`s ≠ ∞`), `|u| ^ ν` is integrable on `A` for `0 < ν ≤ s.toReal`. -/
theorem integrableOn_abs_rpow_lp {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℝ≥0∞} (hs_top : s ≠ ∞)
    {ν : ℝ} (hν0 : 0 < ν) (hνs : ν ≤ s.toReal) (A : Set Ω) (u : Lp ℝ s μ) :
    IntegrableOn (fun x ↦ |u x| ^ ν) A μ := (integrable_abs_rpow_lp hs_top hν0 hνs u).integrableOn

/-- For `0 < ν`, `setLpNorm μ ν A u = (eLpNorm u (ENNReal.ofReal ν) (μ.restrict A)).toReal`. -/
theorem setLpNorm_eq_eLpNorm_restrict {μ : Measure Ω} {s : ℝ≥0∞} {ν : ℝ} (hν0 : 0 < ν)
    (A : Set Ω) (u : Lp ℝ s μ) :
    setLpNorm μ ν A u = (eLpNorm u (ENNReal.ofReal ν) (μ.restrict A)).toReal := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hν0).ne'
    ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable u).restrict]
  simp only [setLpNorm_def, ENNReal.toReal_ofReal hν0.le, Real.norm_eq_abs, one_div]
/-- For `1 ≤ s < ∞`, `setLpNorm μ s.toReal A u = (eLpNorm u s (μ.restrict A)).toReal`. -/
theorem setLpNorm_toReal_eq_eLpNorm_restrict {μ : Measure Ω} {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ∞) (A : Set Ω) (u : Lp ℝ s μ) :
    setLpNorm μ s.toReal A u = (eLpNorm u s (μ.restrict A)).toReal := by
  rw [setLpNorm_eq_eLpNorm_restrict (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hs_top)
    A u, ENNReal.ofReal_toReal hs_top]

/-- Strict positivity guard: if `1 ≤ s < ∞`, `A` is measurable with `0 < μ A`, and `u ≠ 0` a.e. on
`A`, then `0 < setLpNorm μ s.toReal A u`. -/
theorem setLpNorm_pos_of_ae_ne_zero {μ : Measure Ω} {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞)
    {A : Set Ω} (hA_meas : MeasurableSet A) (hA_pos : 0 < μ A) {u : Lp ℝ s μ}
    (hae : ∀ᵐ x ∂μ, x ∈ A → u x ≠ 0) : 0 < setLpNorm μ s.toReal A u := by
  rw [setLpNorm_toReal_eq_eLpNorm_restrict hs_top]
  refine ENNReal.toReal_pos (fun hzero ↦ ?_)
    ((eLpNorm_mono_measure u Measure.restrict_le_self).trans_lt (Lp.eLpNorm_lt_top u)).ne
  have hu0 := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 hzero
  have hfalse : ∀ᵐ x ∂μ.restrict A, False := by
    filter_upwards [hu0, (ae_restrict_iff' hA_meas).2 hae] with x hx0 hne using hne hx0
  have hnull : μ.restrict A Set.univ = 0 := by simpa using ae_iff.1 hfalse
  rw [Measure.restrict_apply_univ] at hnull; exact hA_pos.ne' hnull

/-! ### 3. Unified $L^s$-$L^r$ Duality and $L^r$-Represented Subdifferentials -/

section LpDualEquiv

variable (μ : Measure Ω) (r s : ℝ≥0∞) [IsFiniteMeasure μ] [Fact (1 ≤ r)] [Fact (1 ≤ s)]
  [r.HolderConjugate s]

/-- Surjectivity of `Lp.toDual ℝ μ r s` on a finite measure space for all `1 ≤ s < ∞`. -/
theorem toDual_surjective_of_isFiniteMeasure (hs_top : s ≠ ∞) :
    Function.Surjective (Lp.toDual ℝ μ r s) := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ s) with hs1 | hs_gt
  · obtain rfl : s = 1 := hs1.symm
    obtain rfl : r = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one r 1).2 rfl
    exact fun Λ ↦ Lp.exists_toDual_eq Λ
  · exact Lp.toDual_surjective hs_gt hs_top

/-- Unified Riesz isometric equivalence `Lp ℝ r μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ s μ)` (`1 ≤ s < ∞`). -/
noncomputable def lpDualEquiv (hs_top : s ≠ ∞) : Lp ℝ r μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ s μ) :=
  LinearIsometryEquiv.ofSurjective (Lp.toDual ℝ μ r s)
    (toDual_surjective_of_isFiniteMeasure μ r s hs_top)
theorem lpDualEquiv_def (hs_top : s ≠ ∞) : lpDualEquiv μ r s hs_top =
    LinearIsometryEquiv.ofSurjective (Lp.toDual ℝ μ r s)
      (toDual_surjective_of_isFiniteMeasure μ r s hs_top) := rfl
@[simp] theorem coe_lpDualEquiv (hs_top : s ≠ ∞) :
    ⇑(lpDualEquiv μ r s hs_top) = Lp.toDual ℝ μ r s := LinearIsometryEquiv.coe_ofSurjective _ _
@[grind =] theorem lpDualEquiv_apply (hs_top : s ≠ ∞) (η : Lp ℝ r μ) (h : Lp ℝ s μ) :
    lpDualEquiv μ r s hs_top η h = ∫ x, η x * h x ∂μ := Lp.toDual_apply η h
@[simp] theorem lpDualEquiv_symm_toDual (hs_top : s ≠ ∞) (η : Lp ℝ r μ) :
    (lpDualEquiv μ r s hs_top).symm (Lp.toDual ℝ μ r s η) = η := by
  rw [← coe_lpDualEquiv μ r s hs_top, LinearIsometryEquiv.symm_apply_apply]
@[simp] theorem toDual_lpDualEquiv_symm (hs_top : s ≠ ∞) (Λ : StrongDual ℝ (Lp ℝ s μ)) :
    Lp.toDual ℝ μ r s ((lpDualEquiv μ r s hs_top).symm Λ) = Λ := by
  rw [← coe_lpDualEquiv μ r s hs_top, LinearIsometryEquiv.apply_symm_apply]
@[simp] theorem integral_lpDualEquiv_symm_mul (hs_top : s ≠ ∞) (Λ : StrongDual ℝ (Lp ℝ s μ))
    (h : Lp ℝ s μ) : ∫ x, (lpDualEquiv μ r s hs_top).symm Λ x * h x ∂μ = Λ h := by
  rw [← Lp.toDual_apply, toDual_lpDualEquiv_symm]

end LpDualEquiv

/-- The $L^r(\mu)$-represented Fréchet subdifferential $\widehat{\partial}\varphi(\bar u)$. -/
def lpFrechetSubdiff (μ : Measure Ω) {s : ℝ≥0∞} (r : ℝ≥0∞) [Fact (1 ≤ s)]
    (φ : Lp ℝ s μ → ℝ) (uBar : Lp ℝ s μ) : Set (Lp ℝ r μ) :=
  {η | ∀ ε > (0 : ℝ), ∀ᶠ u in 𝓝 uBar,
    φ uBar + (∫ x, η x * (u - uBar) x ∂μ) - ε * ‖u - uBar‖ ≤ φ u}
theorem lpFrechetSubdiff_def (μ : Measure Ω) {s : ℝ≥0∞} (r : ℝ≥0∞) [Fact (1 ≤ s)]
    (φ : Lp ℝ s μ → ℝ) (uBar : Lp ℝ s μ) : lpFrechetSubdiff μ r φ uBar = {η | ∀ ε > (0 : ℝ),
      ∀ᶠ u in 𝓝 uBar, φ uBar + (∫ x, η x * (u - uBar) x ∂μ) - ε * ‖u - uBar‖ ≤ φ u} := rfl
@[simp, grind =] theorem mem_lpFrechetSubdiff_iff {μ : Measure Ω} {s r : ℝ≥0∞} [Fact (1 ≤ s)]
    {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ} {η : Lp ℝ r μ} :
    η ∈ lpFrechetSubdiff μ r φ uBar ↔ ∀ ε > (0 : ℝ), ∀ᶠ u in 𝓝 uBar,
      φ uBar + (∫ x, η x * (u - uBar) x ∂μ) - ε * ‖u - uBar‖ ≤ φ u := Iff.rfl

/-- Difference-quotient `liminf` characterization of `lpFrechetSubdiff` along `𝓝[≠] 0`. -/
theorem mem_lpFrechetSubdiff_iff_liminf {μ : Measure Ω} {s r : ℝ≥0∞} [Fact (1 ≤ s)]
    {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ} {η : Lp ℝ r μ} :
    η ∈ lpFrechetSubdiff μ r φ uBar ↔ (0 : EReal) ≤ liminf
      (fun h : Lp ℝ s μ ↦ (((φ (uBar + h) - φ uBar - ∫ x, η x * h x ∂μ) / ‖h‖ : ℝ) : EReal))
      (𝓝[≠] 0) := by
  rw [mem_lpFrechetSubdiff_iff]; refine ⟨fun hη ↦ le_sSup_iff.2 fun b hb ↦ ?_, fun hlim ε hε ↦ ?_⟩
  · by_contra! hlt
    obtain ⟨ε, hε, hbε⟩ : ∃ ε > (0 : ℝ), b < ((-ε : ℝ) : EReal) := by
      induction b with
      | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe (-1)⟩
      | top => exact False.elim (not_top_lt hlt)
      | coe c => exact ⟨-c / 2, by linarith [EReal.coe_lt_coe_iff.1 hlt],
          EReal.coe_lt_coe_iff.2 (by linarith [EReal.coe_lt_coe_iff.1 hlt])⟩
    have hadd : Tendsto (fun h : Lp ℝ s μ ↦ uBar + h) (𝓝 0) (𝓝 uBar) := by
      simpa using (by fun_prop : Continuous fun h : Lp ℝ s μ ↦ uBar + h).tendsto 0
    refine hbε.not_ge (hb ?_)
    filter_upwards [(hadd.mono_left nhdsWithin_le_nhds).eventually (hη ε hε),
      self_mem_nhdsWithin] with h hineq hne
    rw [add_sub_cancel_left] at hineq
    exact show ((-ε : ℝ) : EReal) ≤ _ from
      EReal.coe_le_coe_iff.2 ((le_div_iff₀ (norm_pos_iff.2 hne)).2 (by linarith))
  · obtain ⟨a, ha_ev, hεa⟩ := lt_sSup_iff.1
      ((EReal.coe_lt_coe_iff.2 (by linarith : -ε < (0 : ℝ))).trans_le hlim)
    have hev0 : ∀ᶠ h : Lp ℝ s μ in 𝓝 0, h ≠ 0 →
        -ε ≤ (φ (uBar + h) - φ uBar - ∫ x, η x * h x ∂μ) / ‖h‖ := by
      filter_upwards [eventually_nhdsWithin_iff.1 ha_ev] with h hh hne
      exact EReal.coe_le_coe_iff.1 (hεa.le.trans (hh hne))
    have hsub : Tendsto (fun u : Lp ℝ s μ ↦ u - uBar) (𝓝 uBar) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun u : Lp ℝ s μ ↦ u - uBar).tendsto uBar
    filter_upwards [hsub.eventually hev0] with u hu
    by_cases huv : u - uBar = 0
    · have hint0 : ∫ x, η x * (0 : Lp ℝ s μ) x ∂μ = 0 := integral_eq_zero_of_ae
        ((Lp.coeFn_zero ℝ s μ).mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, mul_zero])
      rw [huv, hint0, norm_zero, mul_zero, add_zero, sub_zero, sub_eq_zero.1 huv]
    · have hineq := (le_div_iff₀ (norm_pos_iff.2 huv)).1 (hu huv)
      rw [add_sub_cancel] at hineq; linarith

/-- The $L^r(\mu)$-represented limiting subdifferential $\partial\varphi(\bar u)$. -/
def lpLimitingSubdiff (μ : Measure Ω) {s : ℝ≥0∞} (r : ℝ≥0∞) [Fact (1 ≤ s)] [Fact (1 ≤ r)]
    (φ : Lp ℝ s μ → ℝ) (uBar : Lp ℝ s μ) : Set (Lp ℝ r μ) :=
  {η | ∃ (u : ℕ → Lp ℝ s μ) (ηSeq : ℕ → Lp ℝ r μ),
    Tendsto u atTop (𝓝 uBar) ∧ Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ηSeq k)) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) ∧ ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k)}
theorem lpLimitingSubdiff_def (μ : Measure Ω) {s : ℝ≥0∞} (r : ℝ≥0∞) [Fact (1 ≤ s)] [Fact (1 ≤ r)]
    (φ : Lp ℝ s μ → ℝ) (uBar : Lp ℝ s μ) : lpLimitingSubdiff μ r φ uBar =
      {η | ∃ (u : ℕ → Lp ℝ s μ) (ηSeq : ℕ → Lp ℝ r μ), Tendsto u atTop (𝓝 uBar) ∧
        Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ηSeq k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) ∧ ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k)} := rfl
/-- Every Fréchet subgradient belongs to `lpLimitingSubdiff μ r φ uBar`. -/
theorem lpFrechetSubdiff_subset_lpLimitingSubdiff (μ : Measure Ω) {s : ℝ≥0∞} (r : ℝ≥0∞)
    [Fact (1 ≤ s)] [Fact (1 ≤ r)] (φ : Lp ℝ s μ → ℝ) (uBar : Lp ℝ s μ) :
    lpFrechetSubdiff μ r φ uBar ⊆ lpLimitingSubdiff μ r φ uBar :=
  fun η hη ↦ ⟨fun _ ↦ uBar, fun _ ↦ η, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
    fun _ ↦ hη⟩

/-- The $L^r(\mu)$-represented singular subdifferential $\partial^\infty \varphi(\bar u)$. -/
def lpSingularSubdiff (μ : Measure Ω) {s : ℝ≥0∞} (r : ℝ≥0∞) [Fact (1 ≤ s)] [Fact (1 ≤ r)]
    (φ : Lp ℝ s μ → ℝ) (uBar : Lp ℝ s μ) : Set (Lp ℝ r μ) :=
  {η | ∃ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ηSeq : ℕ → Lp ℝ r μ), (∀ k, 0 < t k) ∧
    Tendsto t atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 uBar) ∧ Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar))
      ∧ Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) ∧ ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k)}
theorem lpSingularSubdiff_def (μ : Measure Ω) {s : ℝ≥0∞} (r : ℝ≥0∞) [Fact (1 ≤ s)] [Fact (1 ≤ r)]
    (φ : Lp ℝ s μ → ℝ) (uBar : Lp ℝ s μ) : lpSingularSubdiff μ r φ uBar =
      {η | ∃ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ηSeq : ℕ → Lp ℝ r μ), (∀ k, 0 < t k) ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 uBar) ∧
        Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) ∧ ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k)} := rfl

/-- $L^r(\mu)$-represented sequential normal epi-compactness (SNEC) at `uBar : Lp ℝ s μ`. -/
def IsLpSNECAt (μ : Measure Ω) {s : ℝ≥0∞} (r : ℝ≥0∞) [Fact (1 ≤ s)] [Fact (1 ≤ r)]
    (φ : Lp ℝ s μ → ℝ) (uBar : Lp ℝ s μ) : Prop :=
  ∀ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ηSeq : ℕ → Lp ℝ r μ), (∀ k, 0 < t k) →
    Tendsto t atTop (𝓝 0) → Tendsto u atTop (𝓝 uBar) →
    Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) →
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop (𝓝 0) →
    (∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k)) → Tendsto (fun k ↦ t k • ηSeq k) atTop (𝓝 0)
theorem isLpSNECAt_def (μ : Measure Ω) {s : ℝ≥0∞} (r : ℝ≥0∞) [Fact (1 ≤ s)] [Fact (1 ≤ r)]
    (φ : Lp ℝ s μ → ℝ) (uBar : Lp ℝ s μ) : IsLpSNECAt μ r φ uBar =
      ∀ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ηSeq : ℕ → Lp ℝ r μ), (∀ k, 0 < t k) →
        Tendsto t atTop (𝓝 0) → Tendsto u atTop (𝓝 uBar) →
        Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) →
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop (𝓝 0) →
        (∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k)) →
        Tendsto (fun k ↦ t k • ηSeq k) atTop (𝓝 0) := rfl

private lemma exists_strictMono_strictAnti_of_pos_tendsto_zero {t : ℕ → ℝ} (hpos : ∀ k, 0 < t k)
    (ht0 : Tendsto t atTop (𝓝 0)) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ StrictAnti (t ∘ ψ) := by
  have hex : ∀ k : ℕ, ∃ m > k, t m < t k := fun k ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht0.eventually (gt_mem_nhds (hpos k)))
    exact ⟨max N (k + 1), Nat.lt_of_succ_le (le_max_right _ _), hN _ (le_max_left _ _)⟩
  choose nxt hnxt_gt hnxt_lt using hex
  let ψ : ℕ → ℕ := fun n ↦ Nat.rec 0 (fun _ m ↦ nxt m) n
  exact ⟨ψ, strictMono_nat_of_lt_succ fun n ↦ hnxt_gt (ψ n),
    strictAnti_nat_of_succ_lt fun n ↦ hnxt_lt (ψ n)⟩

section SubdiffIffs

variable {μ : Measure Ω} {s r : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ r)]

/-- Bridge between `lpFrechetSubdiff` and `VariationalAnalysis.frechetSubdiff` via `Lp.toDual`. -/
theorem mem_lpFrechetSubdiff_iff_toDual_mem_frechetSubdiff [SigmaFinite μ] [r.HolderConjugate s]
    {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ} {η : Lp ℝ r μ} : η ∈ lpFrechetSubdiff μ r φ uBar ↔
      Lp.toDual ℝ μ r s η ∈ VariationalAnalysis.frechetSubdiff (fun u ↦ (φ u : EReal)) uBar := by
  rw [mem_lpFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  simp only [Lp.toDual_apply]

/-- Smooth-perturbation Fermat optimality rule in `Lp`. -/
theorem neg_symm_fderiv_mem_lpFrechetSubdiff_of_isLocalMin [IsFiniteMeasure μ]
    [r.HolderConjugate s] (hs_top : s ≠ ∞) {f φ : Lp ℝ s μ → ℝ} {f' : StrongDual ℝ (Lp ℝ s μ)}
    {uBar : Lp ℝ s μ} (hmin : IsLocalMin (fun u ↦ f u + φ u) uBar) (hf : HasFDerivAt f f' uBar) :
    -(lpDualEquiv μ r s hs_top).symm f' ∈ lpFrechetSubdiff μ r φ uBar := by
  rw [mem_lpFrechetSubdiff_iff_toDual_mem_frechetSubdiff, map_neg, toDual_lpDualEquiv_symm]
  have hmin_ereal : IsLocalMin (fun u ↦ (φ u : EReal) + (f u : EReal)) uBar :=
    hmin.mono fun u (hu : f uBar + φ uBar ≤ f u + φ u) ↦ by
      dsimp only; rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  simpa using (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hf).1
    (VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin (by simp) (by simp) hmin_ereal)

@[simp, grind =] theorem mem_lpLimitingSubdiff_iff {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ}
    {η : Lp ℝ r μ} : η ∈ lpLimitingSubdiff μ r φ uBar ↔
      ∃ (u : ℕ → Lp ℝ s μ) (ηSeq : ℕ → Lp ℝ r μ), Tendsto u atTop (𝓝 uBar) ∧
        Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ηSeq k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) ∧ ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k) := Iff.rfl

/-- Weak convergence in `Lp ℝ r μ` via integral pairing against all `h : Lp ℝ s μ` (`1 < s < ∞`). -/
theorem tendsto_toWeakSpace_lp_iff_forall_integral_mul_tendsto [SigmaFinite μ]
    [r.HolderConjugate s] (hs : 1 < s) (hs_top : s ≠ ∞) {ι : Type*} {l : Filter ι}
    {ηSeq : ι → Lp ℝ r μ} {η : Lp ℝ r μ} :
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ηSeq k)) l (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) ↔
      ∀ h : Lp ℝ s μ, Tendsto (fun k ↦ ∫ x, ηSeq k x * h x ∂μ) l (𝓝 (∫ x, η x * h x ∂μ)) := by
  have hr_top : r ≠ ∞ := lt_top_iff_ne_top.1 ((ENNReal.HolderConjugate.lt_top_iff_one_lt r s).2 hs)
  have hr_gt := (ENNReal.HolderConjugate.lt_top_iff_one_lt s r).1 (lt_top_iff_ne_top.2 hs_top)
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine ⟨fun hall h ↦ ?_, fun hall f ↦ ?_⟩
  · simpa only [Lp.toDual_apply, mul_comm (h _)] using hall (Lp.toDual ℝ μ s r h)
  · obtain ⟨h, rfl⟩ := Lp.toDual_surjective (𝕜 := ℝ) (μ := μ) (p := s) (q := r) hr_gt hr_top f
    simpa only [Lp.toDual_apply, mul_comm (h _)] using hall h

/-- Weak convergence in `Lp ℝ r μ` coincides with weak-* convergence under `Lp.toDual`. -/
theorem tendsto_toWeakSpace_lp_iff_weakDual_toDual [SigmaFinite μ] [r.HolderConjugate s]
    (hs : 1 < s) (hs_top : s ≠ ∞) {ι : Type*} {l : Filter ι} {ηSeq : ι → Lp ℝ r μ}
    {η : Lp ℝ r μ} :
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ηSeq k)) l (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) ↔
      Tendsto (fun k ↦ WeakDual.toStrongDual.symm (Lp.toDual ℝ μ r s (ηSeq k))) l
        (𝓝 (WeakDual.toStrongDual.symm (Lp.toDual ℝ μ r s η))) := by
  rw [tendsto_toWeakSpace_lp_iff_forall_integral_mul_tendsto hs hs_top,
    tendsto_iff_forall_eval_tendsto_topDualPairing]
  refine forall_congr' fun h ↦ ?_
  change _ ↔ Tendsto (fun k ↦ Lp.toDual ℝ μ r s (ηSeq k) h) l (𝓝 (Lp.toDual ℝ μ r s η h))
  simp only [Lp.toDual_apply]

@[simp, grind =] theorem mem_lpSingularSubdiff_iff {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ}
    {η : Lp ℝ r μ} : η ∈ lpSingularSubdiff μ r φ uBar ↔
      ∃ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ηSeq : ℕ → Lp ℝ r μ), (∀ k, 0 < t k) ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 uBar) ∧
        Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) ∧ ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k) := Iff.rfl

/-- Characterization of `lpSingularSubdiff` using strictly decreasing sequences `StrictAnti t`. -/
theorem mem_lpSingularSubdiff_iff_strictAnti {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ}
    {η : Lp ℝ r μ} : η ∈ lpSingularSubdiff μ r φ uBar ↔
      ∃ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ηSeq : ℕ → Lp ℝ r μ), (∀ k, 0 < t k) ∧ StrictAnti t ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 uBar) ∧
        Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) ∧ ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k) := by
  rw [mem_lpSingularSubdiff_iff]
  refine ⟨fun ⟨u, t, ηSeq, hp, ht0, hu, hφ, hw, hm⟩ ↦ ?_,
    fun ⟨u, t, ηSeq, hp, _, ht0, hu, hφ, hw, hm⟩ ↦ ⟨u, t, ηSeq, hp, ht0, hu, hφ, hw, hm⟩⟩
  obtain ⟨ψ, hm_ψ, ha_ψ⟩ := exists_strictMono_strictAnti_of_pos_tendsto_zero hp ht0
  exact ⟨u ∘ ψ, t ∘ ψ, ηSeq ∘ ψ, fun _ ↦ hp _, ha_ψ, ht0.comp hm_ψ.tendsto_atTop,
    hu.comp hm_ψ.tendsto_atTop, hφ.comp hm_ψ.tendsto_atTop, hw.comp hm_ψ.tendsto_atTop,
    fun _ ↦ hm _⟩

/-- Characterization of `lpSingularSubdiff` using antitone positive null sequences `Antitone t`. -/
theorem mem_lpSingularSubdiff_iff_antitone {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ}
    {η : Lp ℝ r μ} : η ∈ lpSingularSubdiff μ r φ uBar ↔
      ∃ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ηSeq : ℕ → Lp ℝ r μ), (∀ k, 0 < t k) ∧ Antitone t ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 uBar) ∧
        Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) ∧ ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k) := by
  refine ⟨fun h ↦ ?_, fun ⟨u, t, ηSeq, hp, _, ht0, hu, hφ, hw, hm⟩ ↦
    mem_lpSingularSubdiff_iff.2 ⟨u, t, ηSeq, hp, ht0, hu, hφ, hw, hm⟩⟩
  obtain ⟨u, t, ηSeq, hp, hsa, ht0, hu, hφ, hw, hm⟩ := mem_lpSingularSubdiff_iff_strictAnti.1 h
  exact ⟨u, t, ηSeq, hp, hsa.antitone, ht0, hu, hφ, hw, hm⟩

@[simp, grind =] theorem isLpSNECAt_iff {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ} :
    IsLpSNECAt μ r φ uBar ↔ ∀ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ηSeq : ℕ → Lp ℝ r μ),
      (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto u atTop (𝓝 uBar) →
        Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) →
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop (𝓝 0) →
        (∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k)) →
        Tendsto (fun k ↦ t k • ηSeq k) atTop (𝓝 0) := Iff.rfl

/-- Equivalence of `IsLpSNECAt` with strictly decreasing scaling sequences `StrictAnti t`. -/
theorem isLpSNECAt_iff_strictAnti {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ} :
    IsLpSNECAt μ r φ uBar ↔ ∀ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ηSeq : ℕ → Lp ℝ r μ),
      (∀ k, 0 < t k) → StrictAnti t → Tendsto t atTop (𝓝 0) → Tendsto u atTop (𝓝 uBar) →
        Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) →
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop (𝓝 0) →
        (∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k)) →
        Tendsto (fun k ↦ t k • ηSeq k) atTop (𝓝 0) := by
  rw [isLpSNECAt_iff]
  refine ⟨fun h u t ηSeq hp _ ↦ h u t ηSeq hp,
    fun h u t ηSeq hp ht0 hu hφ hw hm ↦ Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  obtain ⟨ψ, hm_ψ, ha_ψ⟩ :=
    exists_strictMono_strictAnti_of_pos_tendsto_zero (fun k ↦ hp (ns k)) (ht0.comp hns)
  have hc := hns.comp hm_ψ.tendsto_atTop
  exact ⟨ψ, h (u ∘ ns ∘ ψ) (t ∘ ns ∘ ψ) (ηSeq ∘ ns ∘ ψ) (fun _ ↦ hp _) ha_ψ (ht0.comp hc)
    (hu.comp hc) (hφ.comp hc) (hw.comp hc) (fun _ ↦ hm _)⟩

/-- Equivalence of `IsLpSNECAt` with antitone scaling sequences `Antitone t`. -/
theorem isLpSNECAt_iff_antitone {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ} :
    IsLpSNECAt μ r φ uBar ↔ ∀ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ηSeq : ℕ → Lp ℝ r μ),
      (∀ k, 0 < t k) → Antitone t → Tendsto t atTop (𝓝 0) → Tendsto u atTop (𝓝 uBar) →
        Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) →
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop (𝓝 0) →
        (∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k)) →
        Tendsto (fun k ↦ t k • ηSeq k) atTop (𝓝 0) := by
  refine ⟨fun h u t ηSeq hp _ ↦ isLpSNECAt_iff.1 h u t ηSeq hp,
    fun h ↦ isLpSNECAt_iff_strictAnti.2 fun u t ηSeq hp hsa ↦ h u t ηSeq hp hsa.antitone⟩

end SubdiffIffs

/-! ### 4. Continuity Properties of Sparsity-Promoting Functionals -/

section Continuity

variable {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℝ≥0∞} [Fact (1 ≤ s)]

/-- On a finite measure space, `sparsityFunctional μ 0` is lower semicontinuous on `Lp ℝ s μ`. -/
theorem lowerSemicontinuous_sparsityFunctional_zero :
    LowerSemicontinuous (sparsityFunctional (s := s) μ 0) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c; rw [← isSeqClosed_iff_isClosed]; intro u uBar hu_le hu_lim
  have hc0 : 0 ≤ c := (sparsityFunctional_nonneg μ 0 (u 0)).trans (hu_le 0)
  obtain ⟨φ, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hu_lim).exists_seq_tendsto_ae
  let g : ℕ → Ω → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (l0Indicator (u (φ k) x))
  have hg_meas : ∀ k, AEMeasurable (g k) μ := fun k ↦
    (integrable_l0Indicator_lp (u (φ k))).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (l0Indicator (uBar x)) ≤ liminf (fun k ↦ g k x) atTop := by
    filter_upwards [hae] with x hx
    by_cases hx0 : uBar x = 0; · simp [hx0]
    have hev : ∀ᶠ k in atTop, g k x = 1 :=
      (hx.eventually (isOpen_compl_singleton.mem_nhds hx0)).mono
        fun k (hk : u (φ k) x ≠ 0) ↦ by simp [g, l0Indicator_of_ne_zero hk]
    simp [hx0, liminf_congr hev]
  have hfatou : ∫⁻ x, ENNReal.ofReal (l0Indicator (uBar x)) ∂μ ≤ ENNReal.ofReal c :=
    (lintegral_mono_ae hpt).trans ((lintegral_liminf_le' hg_meas).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_l0Indicator_lp (u (φ k)))
          (Eventually.of_forall fun _ ↦ l0Indicator_nonneg _), ← sparsityFunctional_zero]
        exact ENNReal.ofReal_le_ofReal (hu_le (φ k)))))
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_l0Indicator_lp uBar)
    (Eventually.of_forall fun _ ↦ l0Indicator_nonneg _), ← sparsityFunctional_zero] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hc0).1 hfatou

/-- `sparsityFunctional μ 0` is discontinuous whenever `0 < μ {x | uBar x = 0}`. -/
theorem not_continuousAt_sparsityFunctional_zero_of_measure_zero_pos {uBar : Lp ℝ s μ}
    (h0 : 0 < μ {x | uBar x = 0}) : ¬ ContinuousAt (sparsityFunctional (s := s) μ 0) uBar := by
  intro hcont
  let f := (Lp.aestronglyMeasurable uBar).mk uBar
  have hae : uBar =ᵐ[μ] f := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  let Z : Set Ω := {x | f x = 0}
  have hZ : MeasurableSet Z :=
    (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
  have hZ_eq : ({x | uBar x = 0} : Set Ω) =ᵐ[μ] Z := hae.mono fun x hx ↦ by simp [Z, hx]
  have hZ_pos : 0 < μ.real Z :=
    ENNReal.toReal_pos (h0.trans_eq (measure_congr hZ_eq)).ne' (measure_ne_top μ Z)
  let v : Lp ℝ s μ := indicatorConstLp s hZ (measure_ne_top μ Z) (1 : ℝ)
  let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hu_lim : Tendsto (fun n ↦ uBar + c n • v) atTop (𝓝 uBar) := by
    simpa [c, one_div] using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v)
  have hval : ∀ n, sparsityFunctional μ 0 (uBar + c n • v) = μ.real Set.univ := fun n ↦ by
    rw [sparsityFunctional_zero_eq_measureReal]
    have hcn : c n ≠ 0 := inv_ne_zero (by positivity)
    refine measureReal_congr ?_
    filter_upwards [Lp.coeFn_add uBar (c n • v), Lp.coeFn_smul (c n) v,
      indicatorConstLp_coeFn (p := s) (hs := hZ) (hμs := measure_ne_top μ Z) (c := (1 : ℝ)),
      hae] with x hadd hsmul hind hfx
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hind, smul_eq_mul, hfx]
    by_cases hxZ : f x = 0
    · rw [hxZ, Set.indicator_of_mem hxZ]; simpa using hcn
    · rw [Set.indicator_of_notMem hxZ, mul_zero, add_zero]; exact hxZ
  have hcompl : ({x | uBar x ≠ 0} : Set Ω) =ᵐ[μ] Zᶜ := hae.mono fun x hx ↦ by simp [Z, hx]
  have huBar_val : sparsityFunctional μ 0 uBar = μ.real Set.univ - μ.real Z := by
    rw [sparsityFunctional_zero_eq_measureReal, measureReal_congr hcompl, measureReal_compl hZ]
  linarith [tendsto_nhds_unique (hcont.tendsto.comp hu_lim)
    (tendsto_const_nhds.congr fun n ↦ (hval n).symm)]

/-- `sparsityFunctional μ 0` is continuous at `uBar` if and only if `μ {x | uBar x = 0} = 0`. -/
theorem continuousAt_sparsityFunctional_zero_iff {uBar : Lp ℝ s μ} :
    ContinuousAt (sparsityFunctional (s := s) μ 0) uBar ↔ μ {x | uBar x = 0} = 0 := by
  refine ⟨fun hcont ↦ by_contra fun hne ↦
    not_continuousAt_sparsityFunctional_zero_of_measure_zero_pos (pos_iff_ne_zero.2 hne) hcont,
    fun hzero ↦ ?_⟩
  have hmax : sparsityFunctional μ 0 uBar = μ.real Set.univ := by
    rw [sparsityFunctional_zero_eq_measureReal]; refine measureReal_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with x hx; simp [hx]
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hlow⟩ := Metric.eventually_nhds_iff.1
    (lowerSemicontinuous_sparsityFunctional_zero uBar (μ.real Set.univ - ε) (by linarith))
  refine ⟨δ, hδ, fun {u} hdist ↦ ?_⟩
  have hle : sparsityFunctional μ 0 u ≤ μ.real Set.univ := by
    rw [sparsityFunctional_zero_eq_measureReal]; exact measureReal_mono (subset_univ _)
  rw [Real.dist_eq, hmax, abs_lt]; exact ⟨by linarith [hlow hdist], by linarith⟩

omit [IsFiniteMeasure μ] [Fact (1 ≤ s)] in
private lemma abs_rpow_sub_abs_rpow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z₁ z₂ : ℝ) :
    |(|z₁| ^ p - |z₂| ^ p)| ≤ |z₁ - z₂| ^ p := by
  have hsub : ∀ a b : ℝ, |a| ^ p - |b| ^ p ≤ |a - b| ^ p := fun a b ↦ by
    have h1 := Real.rpow_le_rpow (abs_nonneg _)
      ((by ring_nf : |a| = |(a - b) + b|).trans_le (abs_add_le _ _)) hp0
    have h2 : (|a - b| + |b|) ^ p ≤ |a - b| ^ p + |b| ^ p := by
      exact_mod_cast NNReal.rpow_add_le_add_rpow ⟨|a - b|, abs_nonneg _⟩ ⟨|b|, abs_nonneg _⟩ hp0 hp1
    linarith
  rw [abs_le]; exact ⟨by have h := hsub z₂ z₁; rw [abs_sub_comm] at h; linarith, hsub z₁ z₂⟩

/-- Subadditive difference estimate for `sparsityFunctional` when `0 < p ≤ 1` and `1 ≤ s < ∞`. -/
theorem abs_sparsityFunctional_sub_le (hs_top : s ≠ ∞) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (u v : Lp ℝ s μ) :
    |sparsityFunctional μ p u - sparsityFunctional μ p v| ≤ sparsityFunctional μ p (u - v) := by
  have hps : p ≤ s.toReal :=
    hp1.trans (by simpa using ENNReal.toReal_mono hs_top (Fact.out : 1 ≤ s))
  have hint_u := integrable_abs_rpow_lp hs_top hp0 hps u
  have hint_v := integrable_abs_rpow_lp hs_top hp0 hps v
  rw [sparsityFunctional_of_ne_zero μ hp0.ne', sparsityFunctional_of_ne_zero μ hp0.ne',
    sparsityFunctional_of_ne_zero μ hp0.ne', ← integral_sub hint_u hint_v]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hint_u.sub hint_v).norm (integrable_abs_rpow_lp hs_top hp0 hps (u - v)) ?_)
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [hx, Pi.sub_apply]; exact abs_rpow_sub_abs_rpow_le hp0.le hp1 (u x) (v x)

/-- Hölder norm bound on `sparsityFunctional` for `0 < p ≤ s.toReal` and `1 ≤ s < ∞`. -/
theorem sparsityFunctional_le_measureReal_rpow_mul_norm_rpow (hs_top : s ≠ ∞) {p : ℝ}
    (hp0 : 0 < p) (hps : p ≤ s.toReal) (w : Lp ℝ s μ) :
    sparsityFunctional μ p w ≤ (μ.real Set.univ) ^ (1 - p / s.toReal) * ‖w‖ ^ p := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hqs : q ≤ s := (ENNReal.ofReal_le_iff_le_toReal hs_top).2 hps
  have hexp_nonneg : 0 ≤ 1 / p - 1 / s.toReal := sub_nonneg.2 (one_div_le_one_div_of_le hp0 hps)
  have hle_enn : eLpNorm w q μ ≤ eLpNorm w s μ * μ Set.univ ^ (1 / p - 1 / s.toReal) := by
    simpa [q, ENNReal.toReal_ofReal hp0.le] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqs (Lp.aestronglyMeasurable w)
  have hfin_rhs := ENNReal.mul_ne_top (Lp.eLpNorm_ne_top w)
    (ENNReal.rpow_ne_top_of_nonneg hexp_nonneg (measure_ne_top μ Set.univ))
  have hle_real : (eLpNorm w q μ).toReal ≤ ‖w‖ * (μ.real Set.univ) ^ (1 / p - 1 / s.toReal) := by
    have htr := ENNReal.toReal_mono hfin_rhs hle_enn
    rwa [ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow, ← measureReal_def] at htr
  have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hle_real hp0.le
  have h_lhs : ((eLpNorm w q μ).toReal) ^ p = sparsityFunctional μ p w := by
    have hset := setLpNorm_eq_eLpNorm_restrict hp0 Set.univ w
    rw [Measure.restrict_univ] at hset
    rw [← hset, setLpNorm_def, Measure.restrict_univ,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one, sparsityFunctional_of_ne_zero μ hp0.ne']
  rw [h_lhs, Real.mul_rpow (norm_nonneg w) (Real.rpow_nonneg measureReal_nonneg _),
    ← Real.rpow_mul measureReal_nonneg,
    show (1 / p - 1 / s.toReal) * p = 1 - p / s.toReal by field_simp, mul_comm] at hpow
  exact hpow

/-- Uniform continuity of `sparsityFunctional μ p` on `Lp ℝ s μ` for `0 < p ≤ 1` and `1 ≤ s < ∞`. -/
theorem uniformContinuous_sparsityFunctional (hs_top : s ≠ ∞) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) : UniformContinuous (sparsityFunctional (s := s) μ p) := by
  have hps : p ≤ s.toReal :=
    hp1.trans (by simpa using ENNReal.toReal_mono hs_top (Fact.out : 1 ≤ s))
  rw [Metric.uniformContinuous_iff]; intro ε hε
  let C : ℝ := (μ.real Set.univ) ^ (1 - p / s.toReal) + 1
  have hcont0 : ContinuousAt (fun t : ℝ ↦ C * |t| ^ p) 0 :=
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le)).continuousAt
  have hval0 : C * |(0 : ℝ)| ^ p = 0 := by simp [Real.zero_rpow hp0.ne']
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont0.eventually (gt_mem_nhds (hval0.symm ▸ hε)))
  refine ⟨δ, hδ, fun {u v} huv ↦ ?_⟩; rw [Real.dist_eq]
  have hleC : (μ.real Set.univ) ^ (1 - p / s.toReal) * ‖u - v‖ ^ p ≤ C * |‖u - v‖| ^ p := by
    rw [abs_of_nonneg (norm_nonneg _)]; dsimp [C]
    linarith [Real.rpow_nonneg (norm_nonneg (u - v)) p]
  exact ((abs_sparsityFunctional_sub_le hs_top hp0 hp1 u v).trans
    ((sparsityFunctional_le_measureReal_rpow_mul_norm_rpow hs_top hp0 hps (u - v)).trans
      hleC)).trans_lt (hball (by simpa [Real.dist_eq, dist_eq_norm] using huv))

/-- Continuity of `sparsityFunctional μ p` on `Lp ℝ s μ` for `0 < p ≤ 1` and `1 ≤ s < ∞`. -/
theorem continuous_sparsityFunctional (hs_top : s ≠ ∞) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Continuous (sparsityFunctional (s := s) μ p) :=
  (uniformContinuous_sparsityFunctional hs_top hp0 hp1).continuous

/-- Lower semicontinuity of `sparsityFunctional μ p` for `0 ≤ p ≤ 1` and `1 ≤ s < ∞`. -/
theorem lowerSemicontinuous_sparsityFunctional (hs_top : s ≠ ∞) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : LowerSemicontinuous (sparsityFunctional (s := s) μ p) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · exact lowerSemicontinuous_sparsityFunctional_zero
  · exact (continuous_sparsityFunctional hs_top hp_pos hp1).lowerSemicontinuous

end Continuity

end MeasureSpaceOps

/-! ### 5. Euclidean Domain Specialization and `[Nontrivial]` Witnesses -/

/-- Restricting Euclidean Lebesgue `volume` to any bounded set `Ω` yields a finite measure. -/
theorem isFiniteMeasure_restrict_of_isBounded {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
/-- Restricting Euclidean Lebesgue `volume` (`d ≥ 1`) to any `Ω` yields `NullSingletonClass`. -/
theorem nullSingletonClass_restrict_euclideanSpace {d : ℕ} [NeZero d]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : NullSingletonClass (volume.restrict Ω) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (NeZero.pos d); infer_instance
/-- Restricting Euclidean Lebesgue `volume` (`d ≥ 1`) to any `Ω` yields `IsAtomless`. -/
theorem isAtomless_restrict_euclideanSpace {d : ℕ} [NeZero d]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : IsAtomless (volume.restrict Ω) := by
  have := nullSingletonClass_restrict_euclideanSpace Ω
  exact isAtomless_iff_nullSingletonClass.2 inferInstance
/-- Restricting Euclidean Lebesgue `volume` to a set `Ω` of positive volume yields `NeZero`. -/
theorem neZero_restrict_of_measure_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_pos : 0 < volume Ω) : NeZero (volume.restrict Ω) :=
  ⟨Measure.restrict_eq_zero.not.2 hΩ_pos.ne'⟩

/-- `Lp ℝ s (volume.restrict (Set.Ioo (0 : ℝ) 1))` is `[Nontrivial]` for every `s : ℝ≥0∞`. -/
scoped instance instNontrivialLpRestrictIoo {s : ℝ≥0∞} :
    Nontrivial (Lp ℝ s (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  refine ⟨⟨0, indicatorConstLp s MeasurableSet.univ (measure_ne_top μ₀ Set.univ) (1 : ℝ),
    fun h ↦ ?_⟩⟩
  have h1 : ∀ᵐ x ∂μ₀, (1 : ℝ) = 0 := by
    filter_upwards [(Lp.ext_iff.1 h.symm).trans (Lp.coeFn_zero ℝ s μ₀),
      indicatorConstLp_coeFn (p := s) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top μ₀ Set.univ) (c := (1 : ℝ))] with x hx0 hind
    rwa [hind, Set.indicator_univ] at hx0
  have hμ0 : μ₀ Set.univ = 0 := by simpa using ae_iff.1 (h1.mono fun _ h ↦ one_ne_zero h)
  rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hμ0; norm_num at hμ0

/-- Positive `[Nontrivial]` witnesses on `volume.restrict (Set.Ioo (0 : ℝ) 1)`. -/
theorem exists_nontrivial_isLpSNECAt_restrict_Ioo :
    let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    Nontrivial (Lp ℝ 2 μ₀) ∧ (∃ φ : Lp ℝ 2 μ₀ → ℝ, IsLpSNECAt μ₀ 2 φ 0) ∧
      (∃ u : Lp ℝ 2 μ₀, ContinuousAt (sparsityFunctional μ₀ 0) u) ∧
      (∃ u : Lp ℝ 2 μ₀, ¬ ContinuousAt (sparsityFunctional μ₀ 0) u) := by
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  refine ⟨inferInstance, ⟨fun _ ↦ 0, ?_⟩,
    ⟨indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ₀ Set.univ) (1 : ℝ), ?_⟩, ⟨0, ?_⟩⟩
  · rw [isLpSNECAt_iff]; intro u t ηSeq _ _ _ _ _ hmem
    have hzero : ∀ k, ηSeq k = 0 := fun k ↦ by
      by_contra hne
      have hpos : 0 < ‖ηSeq k‖ := norm_pos_iff.2 hne
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
        (mem_lpFrechetSubdiff_iff.1 (hmem k) (‖ηSeq k‖ / 2) (half_pos hpos))
      let a : ℝ := r / (2 * ‖ηSeq k‖)
      have ha_pos : 0 < a := div_pos hr (by positivity)
      have hineq := hball (y := u k + a • ηSeq k) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha_pos.le]
        exact (show a * ‖ηSeq k‖ = r / 2 by dsimp [a]; field_simp).trans_lt (half_lt_self hr))
      rw [add_sub_cancel_left, ← Lp.toDual_apply (q := 2) (q' := 2), map_smul, smul_eq_mul,
        Lp.toDual_apply, norm_smul, Real.norm_of_nonneg ha_pos.le] at hineq
      have hsq : ∫ x, ηSeq k x * ηSeq k x ∂μ₀ = ‖ηSeq k‖ ^ 2 := by
        change ∫ x, inner ℝ (ηSeq k x) (ηSeq k x) ∂μ₀ = ‖ηSeq k‖ ^ 2
        rw [← L2.inner_def, real_inner_self_eq_norm_sq]
      rw [hsq] at hineq; nlinarith [mul_pos ha_pos (sq_pos_of_pos hpos)]
    simp_rw [hzero, smul_zero]; exact tendsto_const_nhds
  · rw [continuousAt_sparsityFunctional_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ₀ Set.univ) (c := (1 : ℝ))] with x hx
    rw [hx, Set.indicator_univ]; exact one_ne_zero
  · refine not_continuousAt_sparsityFunctional_zero_of_measure_zero_pos ?_
    have hcongr : ({x : ℝ | (0 : Lp ℝ 2 μ₀) x = 0} : Set ℝ) =ᵐ[μ₀] Set.univ :=
      (Lp.coeFn_zero ℝ 2 μ₀).mono fun x hx ↦ ⟨fun _ ↦ trivial, fun _ ↦ hx⟩
    rw [measure_congr hcongr, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num

/-- Negative `[Nontrivial]` witness on `volume.restrict (Set.Ioo (0 : ℝ) 1)` violating
`IsLpSNECAt`. -/
theorem exists_nontrivial_not_isLpSNECAt_restrict_Ioo :
    let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    Nontrivial (Lp ℝ 2 μ₀) ∧ ∃ φ : Lp ℝ 2 μ₀ → ℝ, ¬ IsLpSNECAt μ₀ 2 φ 0 := by
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  refine ⟨inferInstance, fun y ↦ l0Indicator ‖y‖, fun hSNEC ↦ ?_⟩
  let A : ℕ → Set ℝ := fun k ↦ Set.Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1))
  have hA_sub : ∀ k, A k ⊆ Set.Ioo (0 : ℝ) 1 := fun k _ hx ↦
    ⟨(by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)).trans hx.1,
      hx.2.trans_le (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))⟩
  have hm_pos : ∀ k, 0 < μ₀.real (A k) := fun k ↦ by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 (hA_sub k),
      Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by linarith)))]
    exact sub_pos.2 (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  let ind : ℕ → Lp ℝ 2 μ₀ :=
    fun k ↦ indicatorConstLp 2 measurableSet_Ioo (measure_ne_top μ₀ (A k)) (1 : ℝ)
  have hind_coe : ∀ k, (ind k : ℝ → ℝ) =ᵐ[μ₀] (A k).indicator (fun _ ↦ (1 : ℝ)) := fun k ↦
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo) (hμs := measure_ne_top μ₀ (A k))
      (c := (1 : ℝ))
  let e : ℕ → Lp ℝ 2 μ₀ := fun k ↦ (μ₀.real (A k) ^ (-(1 / 2 : ℝ))) • ind k
  have he_norm : ∀ k, ‖e k‖ = 1 := fun k ↦ by
    rw [norm_smul, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg measureReal_nonneg _),
      ← Real.rpow_add (hm_pos k), neg_add_cancel, Real.rpow_zero]
  have he_disj : ∀ j k, j ≠ k → Disjoint (A j) (A k) := by
    have haux : ∀ a b : ℕ, a < b → Disjoint (A a) (A b) := fun a b hab ↦
      Set.disjoint_left.2 fun _ hxa hxb ↦ not_lt.2 ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hab) 1)).trans hxa.1.le) hxb.2
    intro j k hjk; rcases lt_or_gt_of_ne hjk with h | h; exacts [haux j k h, (haux k j h).symm]
  have he_ortho : Orthonormal ℝ e := by
    refine ⟨he_norm, fun {j k} hjk ↦ ?_⟩; dsimp only; rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_smul (μ₀.real (A j) ^ (-(1 / 2 : ℝ))) (ind j),
      Lp.coeFn_smul (μ₀.real (A k) ^ (-(1 / 2 : ℝ))) (ind k), hind_coe j, hind_coe k]
      with x hej hek hij hik
    change e k x * e j x = 0; dsimp only [e]
    by_cases hxj : x ∈ A j
    · rw [hek, Pi.smul_apply, hik,
        Set.indicator_of_notMem (Set.disjoint_left.1 (he_disj j k hjk) hxj), smul_zero, zero_mul]
    · rw [hej, Pi.smul_apply, hij, Set.indicator_of_notMem hxj, smul_zero, mul_zero]
  let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let ηSeq : ℕ → Lp ℝ 2 μ₀ := fun k ↦ ((k : ℝ) + 1) • e k
  have htsmul : ∀ k, t k • ηSeq k = e k := fun k ↦ by
    dsimp [t, ηSeq]; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hmem : ∀ k, ηSeq k ∈ lpFrechetSubdiff μ₀ 2 (fun y ↦ l0Indicator ‖y‖) 0 := fun k ↦ by
    rw [mem_lpFrechetSubdiff_iff (s := 2)]; intro ε hε; rw [Metric.eventually_nhds_iff]
    refine ⟨1 / (‖ηSeq k‖ + 1), by positivity, fun {y} hy ↦ ?_⟩
    rw [norm_zero, l0Indicator_zero, zero_add, sub_zero, ← Lp.toDual_apply (q := 2) (q' := 2)]
    by_cases hy0 : y = 0
    · rw [hy0, map_zero, norm_zero, mul_zero, sub_zero, l0Indicator_zero]
    · rw [l0Indicator_of_ne_zero (norm_ne_zero_iff.2 hy0)]
      have hpair : Lp.toDual ℝ μ₀ 2 2 (ηSeq k) y ≤ ‖ηSeq k‖ * ‖y‖ := (le_abs_self _).trans
        ((ContinuousLinearMap.le_opNorm (Lp.toDual ℝ μ₀ 2 2 (ηSeq k)) y).trans_eq
          (by rw [(Lp.toDual ℝ μ₀ 2 2).norm_map]))
      have hy_lt : ‖y‖ ≤ 1 / (‖ηSeq k‖ + 1) := (by simpa [dist_eq_norm] using hy : ‖y‖ < _).le
      have h1 : ‖ηSeq k‖ * ‖y‖ ≤ 1 := (mul_le_mul_of_nonneg_left hy_lt (norm_nonneg _)).trans
        (by rw [mul_one_div, div_le_one (by positivity)]; linarith)
      linarith [mul_nonneg hε.le (norm_nonneg y)]
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ₀) (t k • ηSeq k)) atTop (𝓝 0) := by
    simp_rw [htsmul]
    change Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ₀) (e k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ₀) 0))
    rw [tendsto_toWeakSpace_lp_iff_forall_integral_mul_tendsto (s := 2) (by norm_num) (by norm_num)]
    intro h
    have h0 : ∫ x, (0 : Lp ℝ 2 μ₀) x * h x ∂μ₀ = 0 := by
      rw [← Lp.toDual_apply (q := 2) (q' := 2), map_zero, zero_apply]
    rw [h0]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (he_ortho.inner_products_summable h).tendsto_atTop_zero
    simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
    refine (tendsto_zero_iff_norm_tendsto_zero.2 hsqrt).congr fun k ↦ ?_
    rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have ht_anti : Antitone t := fun a b hab ↦
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa only [t, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hstrong := (isLpSNECAt_iff_antitone.1 hSNEC) (fun _ ↦ 0) t ηSeq
    (fun k ↦ by dsimp [t]; positivity) ht_anti ht0 tendsto_const_nhds tendsto_const_nhds hweak hmem
  simp_rw [htsmul] at hstrong
  have hnorm_lim : Tendsto (fun k ↦ ‖e k‖) atTop (𝓝 ‖(0 : Lp ℝ 2 μ₀)‖) := hstrong.norm
  simp only [he_ortho.norm_eq_one, norm_zero] at hnorm_lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm_lim)

end Papers.arxiv_2107_09340
