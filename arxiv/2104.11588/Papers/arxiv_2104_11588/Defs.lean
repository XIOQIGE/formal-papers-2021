module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović and Nikola Tuneski,
   "Coefficients of the inverse of functions for the subclass of the class U(\lambda)",
   arXiv:2104.11588 (arXiv:2104.11588v1, 2021-04-22), https://arxiv.org/abs/2104.11588.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

/-!
# Definitions and Basic API for the Subclass of $\mathcal{U}(\lambda)$ (`arXiv:2104.11588v1`)

Foundational definitions and basic API (under standard Lean axioms) for the formalization of
M. Obradović and N. Tuneski, *Coefficients of the inverse of functions for the subclass of the
class $\mathcal{U}(\lambda)$* (`main.tex`, `arXiv:2104.11588`,
`arXiv:2104.11588v1`, `2021-04-22`).

## Main declarations

- `Papers.arxiv_2104_11588.IsUClass`, `Papers.arxiv_2104_11588.IsUClassOne`,
  `Papers.arxiv_2104_11588.isUClass_iff_punctured`,
  `Papers.arxiv_2104_11588.isUClass_iff_of_le_one`: the classes $\mathcal{U}(\lambda)$ and
  $\mathcal{U} = \mathcal{U}(1)$ on `Metric.ball (0 : ℂ) 1`, punctured-disc characterizations,
  congruence, and positive/negative witnesses.
- `Papers.arxiv_2104_11588.uSubordTarget`, `Papers.arxiv_2104_11588.uSubordTargetNeg`,
  `Papers.arxiv_2104_11588.isSubordinate_uSubordTarget_iff`,
  `Papers.arxiv_2104_11588.isSubordinate_uSubordTargetNeg_iff_exists_schwarz`,
  `Papers.arxiv_2104_11588.isSubordinate_uSubordTarget_iff_exists_schwarz`,
  `Papers.arxiv_2104_11588.inv_dslope_eq_of_dslope_eq_uSubordTargetNeg`: subordination targets
  $((1 + z)(1 + \lambda z))^{-1}$ and $((1 - z)(1 - \lambda z))^{-1}$ and Schwarz-function
  characterizations.
- `Papers.arxiv_2104_11588.extremalUFun`,
  `Papers.arxiv_2104_11588.extremalUFun_one_eq_koebeFun`,
  `Papers.arxiv_2104_11588.dslope_extremalUFun_eq`: the extremal function
  $f_\lambda(z) = z / ((1 - z)(1 - \lambda z))$, specialization at $\lambda = 1$ to
  `Complex.koebeFun`, and origin difference quotient.
- `Papers.arxiv_2104_11588.invTaylorCoeff`, `Papers.arxiv_2104_11588.invTaylorCoeff_zero`,
  `Papers.arxiv_2104_11588.invTaylorCoeff_one`,
  `Papers.arxiv_2104_11588.invTaylorCoeff_eq_taylorCoeffZero`,
  `Papers.arxiv_2104_11588.invTaylorCoeff_eq_taylorCoeffZero_invFunOn`: Taylor coefficients
  $A_n$ of the local holomorphic inverse at the origin.

## Source correspondence

In `main.tex` (`arXiv:2104.11588v1`, `2021-04-22`):

- `` and line 76: `IsUClass`, `isUClass_iff`, `IsUClassOne`, `isUClassOne_iff`,
  `isUClass_iff_punctured`, `isUClass_iff_of_le_one`.
- `` & ``: `uSubordTarget`, `uSubordTargetNeg`,
  `isSubordinate_uSubordTarget_iff`, `isSubordinate_uSubordTargetNeg_iff_exists_schwarz`,
  `isSubordinate_uSubordTarget_iff_exists_schwarz`, `inv_dslope_eq_of_dslope_eq_uSubordTargetNeg`.
- ``: `invTaylorCoeff`, `invTaylorCoeff_zero`, `invTaylorCoeff_one`,
  `invTaylorCoeff_eq_taylorCoeffZero`, `invTaylorCoeff_eq_taylorCoeffZero_invFunOn`.
- ``: `extremalUFun`, `extremalUFun_one_eq_koebeFun`, `dslope_extremalUFun_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_11588

open Complex Filter Metric Set Topology

/-! ### The class $\mathcal{U}(\lambda)$ -/

section UClass

/-- The class $\mathcal{U}(\lambda)$ on `Metric.ball (0 : ℂ) 1`: functions in
`Complex.IsNormalizedAnalytic` with nonvanishing origin difference quotient `dslope f 0` satisfying
`‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam` throughout `Metric.ball (0 : ℂ) 1`. -/
def IsUClass (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam

/-- Definitional characterization of `IsUClass`. -/
@[simp, grind =]
theorem isUClass_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsUClass lam f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam :=
  Iff.rfl

/-- The class $\mathcal{U} = \mathcal{U}(1)$ on `Metric.ball (0 : ℂ) 1`, defined as
`IsUClass 1 f`. -/
def IsUClassOne (f : ℂ → ℂ) : Prop :=
  IsUClass 1 f

/-- Definitional characterization of `IsUClassOne` as `IsUClass 1`. -/
@[simp, grind =]
theorem isUClassOne_iff {f : ℂ → ℂ} : IsUClassOne f ↔ IsUClass 1 f :=
  Iff.rfl

/-- Every function in `IsUClass lam` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsUClass.isNormalizedAnalytic {lam : ℝ} {f : ℂ → ℂ} (hf : IsUClass lam f) :
    IsNormalizedAnalytic f :=
  hf.1

/-- For `IsUClass lam f`, the origin difference quotient `dslope f 0` does not vanish on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUClass.dslope_ne_zero {lam : ℝ} {f : ℂ → ℂ} (hf : IsUClass lam f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 :=
  hf.2.1 z hz

/-- Every function in `IsUClass lam` satisfies
`‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUClass.norm_inv_dslope_sq_mul_deriv_sub_one_lt {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsUClass lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam :=
  hf.2.2 z hz

/-- Membership in `IsUClass lam` forces `0 < lam` via evaluation at the origin. -/
theorem IsUClass.pos {lam : ℝ} {f : ℂ → ℂ} (hf : IsUClass lam f) : 0 < lam := by
  have hlt := hf.norm_inv_dslope_sq_mul_deriv_sub_one_lt (mem_ball_self one_pos)
  rwa [hf.isNormalizedAnalytic.dslope_zero, hf.isNormalizedAnalytic.deriv_zero,
    inv_one, one_pow, one_mul, sub_self, norm_zero] at hlt

/-- Every function in `IsUClass lam` is nonzero on the punctured unit disc
`Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem IsUClass.ne_zero {lam : ℝ} {f : ℂ → ℂ} (hf : IsUClass lam f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 := by
  rw [hf.isNormalizedAnalytic.eq_mul_dslope z]
  exact mul_ne_zero hz0 (hf.dslope_ne_zero hz)

/-- Membership in `IsUClass lam` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUClass.congr {lam : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsUClass lam f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUClass lam f₂ := by
  have hf2 : IsNormalizedAnalytic f₂ := hf.isNormalizedAnalytic.congr heq
  have hdslope : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f₁ 0 z = dslope f₂ 0 z := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [hf.isNormalizedAnalytic.dslope_zero, hf2.dslope_zero]
    · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0, hf2.dslope_eq_div hz0, heq hz]
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f₁ z = deriv f₂ z :=
    fun z hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  refine isUClass_iff.mpr ⟨hf2, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← hdslope z hz]
    exact hf.dslope_ne_zero hz
  · rw [← hdslope z hz, ← hderiv z hz]
    exact hf.norm_inv_dslope_sq_mul_deriv_sub_one_lt hz

/-- Punctured-disc characterization of `IsUClass lam` for `0 < lam`: `IsUClass lam f` holds if
and only if `IsNormalizedAnalytic f` and on `Metric.ball (0 : ℂ) 1 \ {0}`, `f z ≠ 0` and
`‖(z / f z) ^ 2 * deriv f z - 1‖ < lam`. -/
theorem isUClass_iff_punctured {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ} :
    IsUClass lam f ↔ IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        f z ≠ 0 ∧ ‖(z / f z) ^ 2 * deriv f z - 1‖ < lam := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun z hz hz0 ↦ ⟨hf.ne_zero hz hz0, ?_⟩⟩, ?_⟩
  · have hlt := hf.norm_inv_dslope_sq_mul_deriv_sub_one_lt hz
    rwa [hf.isNormalizedAnalytic.dslope_eq_div hz0, inv_div] at hlt
  · rintro ⟨hfA, hpunc⟩
    refine isUClass_iff.mpr ⟨hfA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hz0 : z = 0
      · subst hz0
        rw [hfA.dslope_zero]
        exact one_ne_zero
      · rw [hfA.dslope_eq_div hz0]
        exact div_ne_zero (hpunc z hz hz0).1 hz0
    · by_cases hz0 : z = 0
      · subst hz0
        simpa [hfA.dslope_zero, hfA.deriv_zero] using hlam
      · rw [hfA.dslope_eq_div hz0, inv_div]
        exact (hpunc z hz hz0).2

/-- When `0 < lam` and `lam ≤ 1`, the nonvanishing condition `f z ≠ 0` on
`Metric.ball (0 : ℂ) 1 \ {0}` follows automatically from `‖(z / f z) ^ 2 * deriv f z - 1‖ < lam`. -/
theorem isUClass_iff_of_le_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {f : ℂ → ℂ} :
    IsUClass lam f ↔ IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖(z / f z) ^ 2 * deriv f z - 1‖ < lam := by
  rw [isUClass_iff_punctured hlam0]
  refine ⟨fun ⟨hfA, h⟩ ↦ ⟨hfA, fun z hz hz0 ↦ (h z hz hz0).2⟩,
    fun ⟨hfA, h⟩ ↦ ⟨hfA, fun z hz hz0 ↦ ⟨?_, h z hz hz0⟩⟩⟩
  intro hfz
  have hlt := h z hz hz0
  rw [hfz, div_zero, zero_pow two_ne_zero, zero_mul, zero_sub, norm_neg, norm_one] at hlt
  linarith

/-- Positive witness: the identity map belongs to `IsUClass lam` whenever `0 < lam`. -/
theorem isUClass_id {lam : ℝ} (hlam : 0 < lam) : IsUClass lam id :=
  (isUClass_iff_punctured hlam).mpr ⟨isNormalizedAnalytic_id, fun z _ hz0 ↦ ⟨hz0, by
    simpa [id_eq, div_self hz0] using hlam⟩⟩

/-- Negative witness: `z ↦ z ^ 2` does not belong to `IsUClass lam` for any `lam : ℝ`. -/
theorem not_isUClass_sq (lam : ℝ) : ¬ IsUClass lam (fun z : ℂ ↦ z ^ 2) := fun hf ↦
  one_ne_zero (hf.isNormalizedAnalytic.deriv_zero.symm.trans (by simp))

/-- Positive non-vacuity witness for `IsUClass`. -/
theorem exists_isUClass : ∃ (lam : ℝ) (f : ℂ → ℂ), IsUClass lam f :=
  ⟨1, id, isUClass_id one_pos⟩

/-- Negative non-tautology witness for `IsUClass`. -/
theorem exists_not_isUClass : ∃ (lam : ℝ) (f : ℂ → ℂ), ¬ IsUClass lam f :=
  ⟨1, fun z ↦ z ^ 2, not_isUClass_sq 1⟩

end UClass

/-! ### Subordination targets and Schwarz-function representations -/

section SubordTargets

/-- The subordination target function `z ↦ ((1 + z) * (1 + lam * z))⁻¹`. -/
noncomputable def uSubordTarget (lam z : ℂ) : ℂ := ((1 + z) * (1 + lam * z))⁻¹

/-- Definitional formula for `uSubordTarget lam` as a function `ℂ → ℂ`. -/
theorem uSubordTarget_def (lam : ℂ) :
    uSubordTarget lam = fun z : ℂ ↦ ((1 + z) * (1 + lam * z))⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `uSubordTarget`. -/
@[simp, grind =]
theorem uSubordTarget_apply (lam z : ℂ) :
    uSubordTarget lam z = ((1 + z) * (1 + lam * z))⁻¹ := by
  rfl

/-- `uSubordTarget lam` takes the value `1` at the origin. -/
theorem uSubordTarget_zero (lam : ℂ) : uSubordTarget lam 0 = 1 := by
  simp

/-- The reflected subordination target function `z ↦ ((1 - z) * (1 - lam * z))⁻¹`. -/
noncomputable def uSubordTargetNeg (lam z : ℂ) : ℂ := ((1 - z) * (1 - lam * z))⁻¹

/-- Definitional formula for `uSubordTargetNeg lam` as a function `ℂ → ℂ`. -/
theorem uSubordTargetNeg_def (lam : ℂ) :
    uSubordTargetNeg lam = fun z : ℂ ↦ ((1 - z) * (1 - lam * z))⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `uSubordTargetNeg`. -/
@[simp, grind =]
theorem uSubordTargetNeg_apply (lam z : ℂ) :
    uSubordTargetNeg lam z = ((1 - z) * (1 - lam * z))⁻¹ := by
  rfl

/-- `uSubordTargetNeg lam` takes the value `1` at the origin. -/
theorem uSubordTargetNeg_zero (lam : ℂ) : uSubordTargetNeg lam 0 = 1 := by
  simp

/-- Sign reflection relates the two targets: `uSubordTargetNeg lam (-z) = uSubordTarget lam z`. -/
theorem uSubordTargetNeg_neg (lam z : ℂ) : uSubordTargetNeg lam (-z) = uSubordTarget lam z := by
  simp [mul_neg, sub_neg_eq_add]

private lemma one_sub_mul_ne_zero_of_norm_le_one {c z : ℂ} (hc : ‖c‖ ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - c * z ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans_lt (mem_ball_zero_iff.mp hz))).ne_zero

/-- When `‖lam‖ ≤ 1`, `uSubordTarget lam` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_uSubordTarget {lam : ℂ} (hlam : ‖lam‖ ≤ 1) :
    DifferentiableOn ℂ (uSubordTarget lam) (Metric.ball 0 1) := by
  rw [uSubordTarget_def]
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + z) (Metric.ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).add differentiableOn_id
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + lam * z) (Metric.ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).add ((differentiableOn_const lam).mul differentiableOn_id)
  refine (h1.mul h2).inv fun z hz ↦ mul_ne_zero ?_ ?_
  · have h := one_sub_mul_ne_zero_of_norm_le_one (c := (-1 : ℂ)) (by simp) hz
    simpa [sub_neg_eq_add] using h
  · have h := one_sub_mul_ne_zero_of_norm_le_one (c := -lam) (by simpa using hlam) hz
    simpa [neg_mul, sub_neg_eq_add] using h

/-- When `‖lam‖ ≤ 1`, `uSubordTargetNeg lam` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_uSubordTargetNeg {lam : ℂ} (hlam : ‖lam‖ ≤ 1) :
    DifferentiableOn ℂ (uSubordTargetNeg lam) (Metric.ball 0 1) := by
  rw [uSubordTargetNeg_def]
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - z) (Metric.ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).sub differentiableOn_id
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - lam * z) (Metric.ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const lam).mul differentiableOn_id)
  refine (h1.mul h2).inv fun z hz ↦ mul_ne_zero ?_ ?_
  · have h := one_sub_mul_ne_zero_of_norm_le_one (c := (1 : ℂ)) (by simp) hz
    simpa using h
  · exact one_sub_mul_ne_zero_of_norm_le_one hlam hz

private lemma isSchwarzMap_neg {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    IsSchwarzMap (fun z ↦ -ω z) :=
  isSchwarzMap_iff.mpr ⟨hω.differentiableOn.neg,
    fun z hz ↦ by simpa [mem_ball_zero_iff] using hω.mapsTo hz, by simp [hω.map_zero]⟩

/-- Subordination to `uSubordTarget lam` is equivalent to subordination to
`uSubordTargetNeg lam`. -/
theorem isSubordinate_uSubordTarget_iff {f : ℂ → ℂ} {lam : ℂ} :
    IsSubordinate f (uSubordTarget lam) ↔ IsSubordinate f (uSubordTargetNeg lam) := by
  rw [isSubordinate_iff, isSubordinate_iff]
  constructor
  · rintro ⟨ω, hω, heq⟩
    refine ⟨fun z ↦ -ω z, isSchwarzMap_neg hω, fun z hz ↦ ?_⟩
    rw [Function.comp_apply, uSubordTargetNeg_neg]
    exact heq hz
  · rintro ⟨ω, hω, heq⟩
    refine ⟨fun z ↦ -ω z, isSchwarzMap_neg hω, fun z hz ↦ ?_⟩
    rw [Function.comp_apply, ← uSubordTargetNeg_neg, neg_neg]
    exact heq hz

/-- Characterization of `IsSubordinate f (uSubordTargetNeg lam)` via a Schwarz map `ω`. -/
theorem isSubordinate_uSubordTargetNeg_iff_exists_schwarz {f : ℂ → ℂ} {lam : ℂ} :
    IsSubordinate f (uSubordTargetNeg lam) ↔
      ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ((1 - ω z) * (1 - lam * ω z))⁻¹ := by
  rw [isSubordinate_iff]
  constructor
  · rintro ⟨ω, hω, heq⟩
    exact ⟨ω, hω, fun z hz ↦ by simpa [Function.comp_apply, uSubordTargetNeg_apply] using heq hz⟩
  · rintro ⟨ω, hω, heq⟩
    exact ⟨ω, hω, fun z hz ↦ by simpa [Function.comp_apply, uSubordTargetNeg_apply] using heq z hz⟩

/-- Characterization of `IsSubordinate f (uSubordTarget lam)` via a Schwarz map `ω` satisfying
`f z = ((1 - ω z) * (1 - lam * ω z))⁻¹` on `Metric.ball (0 : ℂ) 1`. -/
theorem isSubordinate_uSubordTarget_iff_exists_schwarz {f : ℂ → ℂ} {lam : ℂ} :
    IsSubordinate f (uSubordTarget lam) ↔
      ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ((1 - ω z) * (1 - lam * ω z))⁻¹ :=
  isSubordinate_uSubordTarget_iff.trans isSubordinate_uSubordTargetNeg_iff_exists_schwarz

/-- Pointwise reciprocal identity: if `dslope f 0 z = uSubordTargetNeg lam w`, then
`(dslope f 0 z)⁻¹ = (1 - w) * (1 - lam * w)`. -/
theorem inv_dslope_eq_of_dslope_eq_uSubordTargetNeg {f : ℂ → ℂ} {lam w z : ℂ}
    (h : dslope f 0 z = uSubordTargetNeg lam w) :
    (dslope f 0 z)⁻¹ = (1 - w) * (1 - lam * w) := by
  rw [h, uSubordTargetNeg_apply, inv_inv]

end SubordTargets

/-! ### Extremal function $f_\lambda$ -/

section ExtremalFun

/-- The extremal function $f_\lambda(z) = z / ((1 - z)(1 - \lambda z))$ on `ℂ`. -/
noncomputable def extremalUFun (lam : ℝ) (z : ℂ) : ℂ :=
  z / ((1 - z) * (1 - (lam : ℂ) * z))

/-- Definitional formula for `extremalUFun lam` as a function `ℂ → ℂ`. -/
theorem extremalUFun_def (lam : ℝ) :
    extremalUFun lam = fun z : ℂ ↦ z / ((1 - z) * (1 - (lam : ℂ) * z)) := by
  rfl

/-- Pointwise evaluation formula for `extremalUFun`. -/
@[simp, grind =]
theorem extremalUFun_apply (lam : ℝ) (z : ℂ) :
    extremalUFun lam z = z / ((1 - z) * (1 - (lam : ℂ) * z)) := by
  rfl

/-- Every extremal function `extremalUFun lam` vanishes at the origin. -/
theorem extremalUFun_zero (lam : ℝ) : extremalUFun lam 0 = 0 := by
  simp

/-- At `lam = 1`, `extremalUFun 1` equals the Koebe function `Complex.koebeFun`. -/
theorem extremalUFun_one_eq_koebeFun : extremalUFun 1 = koebeFun := by
  ext z
  simp [extremalUFun_apply, koebeFun_apply, sq]

/-- For `0 ≤ lam`, `lam ≤ 1`, and `z ∈ Metric.ball (0 : ℂ) 1`, the origin difference quotient of
`extremalUFun lam` equals `((1 - z) * (1 - (lam : ℂ) * z))⁻¹`. -/
theorem dslope_extremalUFun_eq {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (extremalUFun lam) 0 z = ((1 - z) * (1 - (lam : ℂ) * z))⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0
    have hnorm : ‖(lam : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlam0]
      exact hlam1
    have hu_diff : DifferentiableOn ℂ (uSubordTargetNeg (lam : ℂ)) (Metric.ball 0 1) :=
      differentiableOn_uSubordTargetNeg hnorm
    have hu0 : HasDerivAt (uSubordTargetNeg (lam : ℂ))
        (deriv (uSubordTargetNeg (lam : ℂ)) 0) 0 :=
      (hu_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hext : extremalUFun lam = fun w : ℂ ↦ w * uSubordTargetNeg (lam : ℂ) w :=
      funext fun w ↦ by rw [extremalUFun_apply, uSubordTargetNeg_apply, div_eq_mul_inv]
    have hprod : HasDerivAt (extremalUFun lam)
        (1 * uSubordTargetNeg (lam : ℂ) 0 + 0 * deriv (uSubordTargetNeg (lam : ℂ)) 0) 0 := by
      rw [hext]
      exact (hasDerivAt_id' (0 : ℂ)).fun_mul hu0
    rw [dslope_same, hprod.deriv, uSubordTargetNeg_zero]
    simp
  · rw [dslope_of_ne _ hz0, slope_def_field, extremalUFun_zero, sub_zero, sub_zero,
      extremalUFun_apply, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hz0,
      one_mul]

end ExtremalFun

/-! ### Taylor coefficients of the local holomorphic inverse at `0` -/

section InvTaylorCoeff

/-- The `n`-th Taylor coefficient $A_n$ at `0` of the canonical local holomorphic inverse
`Complex.localInvZero f` of `f`. -/
noncomputable def invTaylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  taylorCoeffZero (localInvZero f) n

/-- Definitional formula for `invTaylorCoeff`. -/
theorem invTaylorCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    invTaylorCoeff f n = taylorCoeffZero (localInvZero f) n := by
  rw [invTaylorCoeff]

/-- For `IsNormalizedAnalytic f`, the zeroth inverse Taylor coefficient vanishes. -/
theorem invTaylorCoeff_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invTaylorCoeff f 0 = 0 := by
  rw [invTaylorCoeff_def, taylorCoeffZero_zero,
    (isLocalInverseAtZero_iff.mp hf.localInvZero_spec).2.1]

/-- For `IsNormalizedAnalytic f`, the first inverse Taylor coefficient equals `1`. -/
theorem invTaylorCoeff_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invTaylorCoeff f 1 = 1 := by
  rw [invTaylorCoeff_def, taylorCoeffZero_one, hf.deriv_localInv_zero hf.localInvZero_spec]

/-- For `IsNormalizedAnalytic f`, `invTaylorCoeff f n` agrees with `taylorCoeffZero g n` for every
local holomorphic inverse `g` of `f` at `0`. -/
theorem invTaylorCoeff_eq_taylorCoeffZero {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) (n : ℕ) :
    invTaylorCoeff f n = taylorCoeffZero g n := by
  have hev := hf.eq_eventuallyEq_of_isLocalInverseAtZero hf.localInvZero_spec hg
  rw [invTaylorCoeff_def, taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq n]

/-- For `IsSchlicht f`, `invTaylorCoeff f n` agrees with the `n`-th Taylor coefficient at `0` of
the global inverse `Function.invFunOn f (Metric.ball 0 1)`. -/
theorem invTaylorCoeff_eq_taylorCoeffZero_invFunOn {f : ℂ → ℂ} (hf : IsSchlicht f) (n : ℕ) :
    invTaylorCoeff f n = taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) n :=
  invTaylorCoeff_eq_taylorCoeffZero hf.isNormalizedAnalytic hf.isLocalInverseAtZero_invFunOn n

end InvTaylorCoeff

end Papers.arxiv_2104_11588
