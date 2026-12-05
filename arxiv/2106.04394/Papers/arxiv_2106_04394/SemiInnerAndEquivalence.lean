module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay S. Rane, "A note on the 2-dual space
   of $L^p[0,1]$", arXiv:2106.04394, https://arxiv.org/abs/2106.04394. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.LumerGiles
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2106_04394.GahlerTwoNorm
public import Papers.arxiv_2106_04394.GunawanTwoNorm

import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Sign

/-!
# Miličić Semi-Inner Product, Equivalence of `2`-Norms, and Characterization of the `2`-Dual

This module formalizes Miličić's semi-inner product `g(x, y)` on `L^p[0, 1]` (`1 ≤ p < ∞`),
`g`-orthogonality, Gram--Schmidt projection, `2`-rectangle volume `V(x₁, x₂) ≤ ‖x₁, x₂‖_p^G`,
Theorem 2.2 (equivalence of Gunawan's and Gähler's `2`-norms on `L^p[0, 1]`), Remark 1.1
(degeneracy and antisymmetry of bounded multilinear `n`-functionals), and Theorem 2.3
(characterization and norm bounds for the `2`-dual space of `(L^p[0, 1], ‖·, ·‖_p^G)`), following
Akshay S. Rane, *A note on the 2-dual space of `L^p[0, 1]`*, `arXiv:2106.04394v1`.

## Main declarations

* `Papers.arxiv_2106_04394.lpSemiInner`,
  `Papers.arxiv_2106_04394.isSemiInnerProduct_flip_lpSemiInner`,
  `Papers.arxiv_2106_04394.IsLpGOrthogonal`, `Papers.arxiv_2106_04394.lpGramDet`,
  `Papers.arxiv_2106_04394.lpGramSchmidtProj`, `Papers.arxiv_2106_04394.lpGOrthogonalFst`,
  `Papers.arxiv_2106_04394.lpGOrthogonalSnd`, `Papers.arxiv_2106_04394.lpParallelogramVol2`,
  `Papers.arxiv_2106_04394.lpParallelogramVol2_le_lpGahlerTwoNormFun`:
  Miličić's semi-inner product `g(x, y)` on `L^p[0, 1]`, Gram--Schmidt projection onto two-vector
  spans, `g`-orthogonalization, `2`-rectangle volume `V(x₁, x₂)`, and `V(x₁, x₂) ≤ ‖x₁, x₂‖_p^G`.
* `Papers.arxiv_2106_04394.two_rpow_sub_one_mul_lpGunawanTwoNormFun_le`,
  `Papers.arxiv_2106_04394.lpGahlerTwoNormFun_le_two_rpow_mul_lpGunawanTwoNormFun`,
  `Papers.arxiv_2106_04394.lpGunawanTwoNormFun_equiv_lpGahlerTwoNormFun`,
  `Papers.arxiv_2106_04394.lpGunawanTwoNorm_equiv_lpGahlerTwoNorm`,
  `Papers.arxiv_2106_04394.lpGahlerTwoNormFun_eq_zero_iff`:
  Theorem 2.2: `2 ^ (1 / p - 1) ‖x₁, x₂‖_p^H ≤ ‖x₁, x₂‖_p^G ≤ 2 ^ (1 / p) ‖x₁, x₂‖_p^H`.
* `Papers.arxiv_2106_04394.boundedNFunctional_eq_zero_of_not_linearIndependent`,
  `Papers.arxiv_2106_04394.boundedNFunctional_comp_perm`,
  `Papers.arxiv_2106_04394.boundedTwoFunctional_swap`,
  `Papers.arxiv_2106_04394.exists_bound_lpGahlerTwoNorm_iff`,
  `Papers.arxiv_2106_04394.norm_toContinuousBilin_lpGahlerTwoNorm_bounds`,
  `Papers.arxiv_2106_04394.lpGahlerDualEquivAntisymmBilin`:
  Remark 1.1 and Theorem 2.3 characterizing bounded bilinear `2`-functionals on
  `(L^p[0, 1], ‖·, ·‖_p^G)` with two-sided norm bounds
  `(1 / 2) ‖f‖_{2,1} ≤ ‖f‖_{2,2}^G ≤ ‖f‖_{2,1}`.

## Source correspondence

* Section 1, Remark 1.1 (`main.tex`, lines 187--190):
  `Papers.arxiv_2106_04394.boundedNFunctional_eq_zero_of_not_linearIndependent`,
  `Papers.arxiv_2106_04394.boundedNFunctional_comp_perm`,
  `Papers.arxiv_2106_04394.boundedTwoFunctional_swap`.
* Section 2 (`main.tex`, lines 268--290): Miličić's semi-inner product `g(x, y)` and properties
  (1)--(5), `g`-orthogonality, Gram determinant, Gram--Schmidt projection, `2`-rectangle volume,
  and `V(x₁, x₂) ≤ ‖x₁, x₂‖_p^G`.
* Section 2, Theorem 2.2 (`main.tex`, lines 292--295): equivalence of Gunawan's and Gähler's
  `2`-norms on `L^p[0, 1]`.
* Section 2, Theorem 2.3 (`main.tex`, lines 298--303): characterization and norm equivalence for
  the `2`-dual space of `(L^p[0, 1], ‖·, ·‖_p^G)`.
-/

public noncomputable section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_04394

private lemma lp_norm_nonneg' {α E : Type*} {_mα : MeasurableSpace α} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α} (f : Lp E p μ) : 0 ≤ ‖f‖ :=
  Lp.norm_def f ▸ ENNReal.toReal_nonneg

/-! ### Miličić Semi-Inner Product, Gram--Schmidt Projection, and `2`-Rectangle Volume -/

section MilicicSemiInner

/-- Miličić's semi-inner product `g(x, y)` on `Lp ℝ p (volume : Measure I)`:
`‖x‖ ^ (2 - p) * ∫ u : I, |x u| ^ (p - 1) * sgn(x u) * y u`. -/
def lpSemiInner (p : ℝ≥0∞) (x y : Lp ℝ p (volume : Measure I)) : ℝ :=
  ‖x‖ ^ (2 - p.toReal) * ∫ u : I, |x u| ^ (p.toReal - 1) * Real.sign (x u) * y u

theorem lpSemiInner_def (p : ℝ≥0∞) (x y : Lp ℝ p (volume : Measure I)) :
    lpSemiInner p x y =
      ‖x‖ ^ (2 - p.toReal) * ∫ u : I, |x u| ^ (p.toReal - 1) * Real.sign (x u) * y u := by rfl

/-- `g`-orthogonality `x ⊥_g y` on `Lp ℝ p (volume : Measure I)`, defined by `g(x, y) = 0`. -/
def IsLpGOrthogonal (p : ℝ≥0∞) (x y : Lp ℝ p (volume : Measure I)) : Prop :=
  lpSemiInner p x y = 0

theorem isLpGOrthogonal_def (p : ℝ≥0∞) (x y : Lp ℝ p (volume : Measure I)) :
    IsLpGOrthogonal p x y ↔ lpSemiInner p x y = 0 := by rfl

@[simp, grind =]
theorem isLpGOrthogonal_iff {p : ℝ≥0∞} {x y : Lp ℝ p (volume : Measure I)} :
    IsLpGOrthogonal p x y ↔ lpSemiInner p x y = 0 := by rfl

/-- Miličić's `2 × 2` Gram determinant `Γ(y₁, y₂) = g(y₁, y₁) g(y₂, y₂) - g(y₁, y₂) g(y₂, y₁)`. -/
def lpGramDet (p : ℝ≥0∞) (y₁ y₂ : Lp ℝ p (volume : Measure I)) : ℝ :=
  lpSemiInner p y₁ y₁ * lpSemiInner p y₂ y₂ - lpSemiInner p y₁ y₂ * lpSemiInner p y₂ y₁

theorem lpGramDet_def (p : ℝ≥0∞) (y₁ y₂ : Lp ℝ p (volume : Measure I)) :
    lpGramDet p y₁ y₂ =
      lpSemiInner p y₁ y₁ * lpSemiInner p y₂ y₂ - lpSemiInner p y₁ y₂ * lpSemiInner p y₂ y₁ := by
  rfl

/-- Miličić's Gram--Schmidt projection `x_Y` onto `span{y₁, y₂}`, defined by the row-1 cofactor
expansion of `-(1 / Γ(y₁, y₂)) * det !![0, y₁, y₂; g(y₁, x), g(y₁, y₁), g(y₁, y₂);
g(y₂, x), g(y₂, y₁), g(y₂, y₂)]`. -/
def lpGramSchmidtProj (p : ℝ≥0∞) (y₁ y₂ x : Lp ℝ p (volume : Measure I)) :
    Lp ℝ p (volume : Measure I) :=
  (-(1 / lpGramDet p y₁ y₂)) •
    (-((lpSemiInner p y₁ x * lpSemiInner p y₂ y₂ -
        lpSemiInner p y₂ x * lpSemiInner p y₁ y₂) • y₁) +
      (lpSemiInner p y₁ x * lpSemiInner p y₂ y₁ -
        lpSemiInner p y₂ x * lpSemiInner p y₁ y₁) • y₂)

theorem lpGramSchmidtProj_def (p : ℝ≥0∞) (y₁ y₂ x : Lp ℝ p (volume : Measure I)) :
    lpGramSchmidtProj p y₁ y₂ x =
      (-(1 / lpGramDet p y₁ y₂)) •
        (-((lpSemiInner p y₁ x * lpSemiInner p y₂ y₂ -
            lpSemiInner p y₂ x * lpSemiInner p y₁ y₂) • y₁) +
          (lpSemiInner p y₁ x * lpSemiInner p y₂ y₁ -
            lpSemiInner p y₂ x * lpSemiInner p y₁ y₁) • y₂) := by rfl

/-- Miličić's Gram--Schmidt projection `lpGramSchmidtProj p y₁ y₂ x` lies in
`Submodule.span ℝ {y₁, y₂}`. -/
theorem lpGramSchmidtProj_mem_span {p : ℝ≥0∞} (y₁ y₂ x : Lp ℝ p (volume : Measure I)) :
    lpGramSchmidtProj p y₁ y₂ x ∈
      Submodule.span ℝ ({y₁, y₂} : Set (Lp ℝ p (volume : Measure I))) := by
  rw [lpGramSchmidtProj_def]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

/-- First vector `x₁^o = x₁` of the left `g`-orthogonalized pair. -/
def lpGOrthogonalFst {p : ℝ≥0∞} (x₁ : Lp ℝ p (volume : Measure I)) :
    Lp ℝ p (volume : Measure I) := x₁

theorem lpGOrthogonalFst_def {p : ℝ≥0∞} (x₁ : Lp ℝ p (volume : Measure I)) :
    lpGOrthogonalFst x₁ = x₁ := by rfl

@[simp, grind =]
theorem lpGOrthogonalFst_apply {p : ℝ≥0∞} (x₁ : Lp ℝ p (volume : Measure I)) :
    lpGOrthogonalFst x₁ = x₁ := by rfl

/-- Second vector `x₂^o = x₂ - (g(x₁^o, x₂) / g(x₁^o, x₁^o)) • x₁^o` of the left
`g`-orthogonalized pair. -/
def lpGOrthogonalSnd (p : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    Lp ℝ p (volume : Measure I) :=
  x₂ - (lpSemiInner p x₁ x₂ / lpSemiInner p x₁ x₁) • x₁

theorem lpGOrthogonalSnd_def (p : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGOrthogonalSnd p x₁ x₂ = x₂ - (lpSemiInner p x₁ x₂ / lpSemiInner p x₁ x₁) • x₁ := by rfl

/-- Volume `V(x₁, x₂)` of the `2`-rectangle spanned by `x₁` and `x₂` in `L^p[0, 1]`, equal to
`‖x₁^o‖ ‖x₂^o‖` when `x₁, x₂` are linearly independent and `0` when linearly dependent. -/
def lpParallelogramVol2 (p : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) : ℝ := by
  classical
  exact if LinearIndependent ℝ ![x₁, x₂] then
    ‖lpGOrthogonalFst x₁‖ * ‖lpGOrthogonalSnd p x₁ x₂‖
  else 0

theorem lpParallelogramVol2_def (p : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpParallelogramVol2 p x₁ x₂ =
      @ite ℝ (LinearIndependent ℝ ![x₁, x₂]) (Classical.propDecidable _)
        (‖lpGOrthogonalFst x₁‖ * ‖lpGOrthogonalSnd p x₁ x₂‖) 0 := by rfl

private lemma abs_sign_le_one (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> simp [h]

private lemma sign_mul_eq (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb), Real.sign_of_neg ha, Real.sign_of_neg hb]
    ring
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb), Real.sign_of_neg ha, Real.sign_of_pos hb]
    ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb), Real.sign_of_pos ha, Real.sign_of_neg hb]
    ring
  · simp
  · rw [Real.sign_of_pos (mul_pos ha hb), Real.sign_of_pos ha, Real.sign_of_pos hb, mul_one]

private lemma abs_mul_sign (t : ℝ) : |t| * Real.sign t = t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [abs_of_neg h, Real.sign_of_neg h]; ring
  · simp
  · rw [abs_of_pos h, Real.sign_of_pos h, mul_one]

private lemma sign_mul_self_eq_abs (t : ℝ) : Real.sign t * t = |t| := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [abs_of_neg h, Real.sign_of_neg h]; ring
  · simp
  · rw [abs_of_pos h, Real.sign_of_pos h, one_mul]

section SemiInnerZero

variable {p : ℝ≥0∞}

@[simp, grind =]
theorem lpSemiInner_zero_left (y : Lp ℝ p (volume : Measure I)) :
    lpSemiInner p 0 y = 0 := by
  rw [lpSemiInner_def]
  have hint : (∫ u : I, |(0 : Lp ℝ p (volume : Measure I)) u| ^ (p.toReal - 1) *
      Real.sign ((0 : Lp ℝ p (volume : Measure I)) u) * y u) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ p (volume : Measure I)] with u hu
    change |(0 : Lp ℝ p (volume : Measure I)) u| ^ (p.toReal - 1) *
      Real.sign ((0 : Lp ℝ p (volume : Measure I)) u) * y u = 0
    rw [hu, Pi.zero_apply, Real.sign_zero, mul_zero, zero_mul]
  rw [hint, mul_zero]

@[simp, grind =]
theorem lpSemiInner_zero_right (x : Lp ℝ p (volume : Measure I)) :
    lpSemiInner p x 0 = 0 := by
  rw [lpSemiInner_def]
  have hint : (∫ u : I, |x u| ^ (p.toReal - 1) * Real.sign (x u) *
      (0 : Lp ℝ p (volume : Measure I)) u) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ p (volume : Measure I)] with u hu
    change |x u| ^ (p.toReal - 1) * Real.sign (x u) * (0 : Lp ℝ p (volume : Measure I)) u = 0
    rw [hu, Pi.zero_apply, mul_zero]
  rw [hint, mul_zero]

private lemma aestronglyMeasurable_semiInnerWeight (x : Lp ℝ p (volume : Measure I)) :
    AEStronglyMeasurable (fun u : I ↦ |x u| ^ (p.toReal - 1) * Real.sign (x u)) volume := by
  have hx : AEMeasurable x volume := (Lp.aestronglyMeasurable x).aemeasurable
  exact (((continuous_abs.measurable.comp_aemeasurable hx).pow_const (p.toReal - 1)).mul
    (TauCeti.measurable_real_sign.comp_aemeasurable hx)).aestronglyMeasurable

private lemma eLpNorm_semiInnerWeight_le {q : ℝ≥0∞} [p.HolderConjugate q] (hp : p ≠ ∞)
    (x : Lp ℝ p (volume : Measure I)) :
    eLpNorm (fun u : I ↦ |x u| ^ (p.toReal - 1) * Real.sign (x u)) q volume ≤
      eLpNorm x p volume ^ (p.toReal - 1) := by
  refine TauCeti.eLpNorm_le_eLpNorm_rpow_toReal_sub_one hp
    (aestronglyMeasurable_semiInnerWeight x) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) (abs_sign_le_one (x u))

end SemiInnerZero

section SemiInnerCalculus

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma memLp_semiInnerWeight {q : ℝ≥0∞} [p.HolderConjugate q] (hp : p ≠ ∞)
    (x : Lp ℝ p (volume : Measure I)) :
    MemLp (fun u : I ↦ |x u| ^ (p.toReal - 1) * Real.sign (x u)) q volume := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  rw [memLp_iff]
  exact (eLpNorm_semiInnerWeight_le hp x).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) (Lp.eLpNorm_ne_top x))

variable (p) in
private lemma holderConjugate_conj : p.HolderConjugate (1 - p⁻¹)⁻¹ :=
  ⟨by rw [inv_inv, inv_one]; exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr Fact.out)⟩

/-- For `1 ≤ p < ∞` and `x, y ∈ L^p(I)`, the integrand `|x u| ^ (p - 1) * sgn(x u) * y u` of
Miličić's semi-inner product is integrable on `(I, volume)` (covering both `p = 1` and
`1 < p < ∞`). -/
theorem integrable_lpSemiInner_integrand (hp : p ≠ ∞)
    (x y : Lp ℝ p (volume : Measure I)) :
    Integrable (fun u : I ↦ |x u| ^ (p.toReal - 1) * Real.sign (x u) * y u) volume := by
  let _ : p.HolderConjugate (1 - p⁻¹)⁻¹ := holderConjugate_conj p
  exact (memLp_semiInnerWeight (q := (1 - p⁻¹)⁻¹) hp x).integrable_mul (Lp.memLp y)

/-- Diagonal normalization `g(x, x) = ‖x‖ ^ 2` for `1 ≤ p < ∞`. -/
@[simp, grind =]
theorem lpSemiInner_self (hp : p ≠ ∞) (x : Lp ℝ p (volume : Measure I)) :
    lpSemiInner p x x = ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpoint (u : I) :
      |x u| ^ (p.toReal - 1) * Real.sign (x u) * x u = ‖x u‖ ^ p.toReal := by
    rw [Real.norm_eq_abs, mul_assoc, sign_mul_self_eq_abs]
    rcases eq_or_ne (x u) 0 with hu | hu
    · rw [hu, abs_zero, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one (abs_pos.mpr hu).ne', sub_add_cancel]
  rw [lpSemiInner_def]; simp_rw [hpoint]
  rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp x, ← Real.rpow_add hx_pos]
  ring_nf; exact Real.rpow_two ‖x‖

/-- Strict positivity `0 < g(x, x)` for `x ≠ 0` and `1 ≤ p < ∞`. -/
theorem lpSemiInner_self_pos_of_ne_zero (hp : p ≠ ∞) {x : Lp ℝ p (volume : Measure I)}
    (hx : x ≠ 0) : 0 < lpSemiInner p x x := by
  rw [lpSemiInner_self hp x]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)

/-- Simultaneous scalar homogeneity `g(α • x, β • y) = α * β * g(x, y)`. -/
theorem lpSemiInner_smul (α β : ℝ) (x y : Lp ℝ p (volume : Measure I)) :
    lpSemiInner p (α • x) (β • y) = α * β * lpSemiInner p x y := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hint : (∫ u : I, |(α • x) u| ^ (p.toReal - 1) * Real.sign ((α • x) u) * (β • y) u) =
      (|α| ^ (p.toReal - 1) * Real.sign α * β) *
        ∫ u : I, |x u| ^ (p.toReal - 1) * Real.sign (x u) * y u := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul α x, Lp.coeFn_smul β y] with u hux huy
    rw [hux, huy, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul,
      Real.mul_rpow (abs_nonneg α) (abs_nonneg (x u)), sign_mul_eq]; ring
  have hscale : |α| ^ (2 - p.toReal) * (|α| ^ (p.toReal - 1) * Real.sign α * β) = α * β := by
    have hexp : (2 - p.toReal) + (p.toReal - 1) = 1 := by ring
    calc |α| ^ (2 - p.toReal) * (|α| ^ (p.toReal - 1) * Real.sign α * β)
        = (|α| ^ (2 - p.toReal) * |α| ^ (p.toReal - 1)) * Real.sign α * β := by ring
      _ = |α| ^ ((2 - p.toReal) + (p.toReal - 1)) * Real.sign α * β := by
          rw [← Real.rpow_add hα_pos]
      _ = (|α| * Real.sign α) * β := by rw [hexp, Real.rpow_one]
      _ = α * β := by rw [abs_mul_sign]
  rw [lpSemiInner_def, lpSemiInner_def, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow hα_pos.le hx_pos.le, hint]
  linear_combination (‖x‖ ^ (2 - p.toReal) *
    ∫ u : I, |x u| ^ (p.toReal - 1) * Real.sign (x u) * y u) * hscale

/-- Homogeneity of `lpSemiInner` in its first argument. -/
theorem lpSemiInner_smul_left (α : ℝ) (x y : Lp ℝ p (volume : Measure I)) :
    lpSemiInner p (α • x) y = α * lpSemiInner p x y := by
  simpa using lpSemiInner_smul α 1 x y

/-- Homogeneity of `lpSemiInner` in its second argument. -/
theorem lpSemiInner_smul_right (β : ℝ) (x y : Lp ℝ p (volume : Measure I)) :
    lpSemiInner p x (β • y) = β * lpSemiInner p x y := by
  simpa using lpSemiInner_smul 1 β x y

/-- Additivity of `lpSemiInner` in its second argument. -/
theorem lpSemiInner_add_right (hp : p ≠ ∞) (x y₁ y₂ : Lp ℝ p (volume : Measure I)) :
    lpSemiInner p x (y₁ + y₂) = lpSemiInner p x y₁ + lpSemiInner p x y₂ := by
  rw [lpSemiInner_def, lpSemiInner_def, lpSemiInner_def, ← mul_add,
    ← integral_add (integrable_lpSemiInner_integrand hp x y₁)
      (integrable_lpSemiInner_integrand hp x y₂)]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add y₁ y₂] with u hu; rw [hu, Pi.add_apply, mul_add]

/-- Subtraction in the second argument of `lpSemiInner`. -/
theorem lpSemiInner_sub_right (hp : p ≠ ∞) (x y₁ y₂ : Lp ℝ p (volume : Measure I)) :
    lpSemiInner p x (y₁ - y₂) = lpSemiInner p x y₁ - lpSemiInner p x y₂ := by
  rw [sub_eq_add_neg, lpSemiInner_add_right hp, ← neg_one_smul ℝ y₂,
    lpSemiInner_smul_right, neg_one_mul, ← sub_eq_add_neg]

/-- Shift identity `g(x, x + y) = ‖x‖ ^ 2 + g(x, y)` for `1 ≤ p < ∞`. -/
theorem lpSemiInner_add_self_right (hp : p ≠ ∞) (x y : Lp ℝ p (volume : Measure I)) :
    lpSemiInner p x (x + y) = ‖x‖ ^ 2 + lpSemiInner p x y := by
  rw [lpSemiInner_add_right hp, lpSemiInner_self hp]

/-- Cauchy--Schwarz inequality `|g(x, y)| ≤ ‖x‖ * ‖y‖` for Miličić's semi-inner product
(`1 ≤ p < ∞`). -/
theorem abs_lpSemiInner_le (hp : p ≠ ∞) (x y : Lp ℝ p (volume : Measure I)) :
    |lpSemiInner p x y| ≤ ‖x‖ * ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  let _ : p.HolderConjugate q := holderConjugate_conj p
  let f : I → ℝ := fun u ↦ |x u| ^ (p.toReal - 1) * Real.sign (x u)
  have henorm : ‖∫ u : I, f u * y u‖ₑ ≤ eLpNorm x p volume ^ (p.toReal - 1) * eLpNorm y p volume :=
    (TauCeti.enorm_integral_mul_le (p := q) (q := p)).trans
      (mul_le_mul_left (eLpNorm_semiInnerWeight_le (q := q) hp x) (eLpNorm y p volume))
  have hfin : eLpNorm x p volume ^ (p.toReal - 1) * eLpNorm y p volume ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (Lp.eLpNorm_ne_top x))
      (Lp.eLpNorm_ne_top y)
  have hreal := ENNReal.toReal_mono hfin henorm
  rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← Lp.norm_def, ← Lp.norm_def] at hreal
  rw [lpSemiInner_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
  have hexp : (2 - p.toReal) + (p.toReal - 1) = 1 := by ring
  calc ‖x‖ ^ (2 - p.toReal) * |∫ u : I, f u * y u|
      ≤ (‖x‖ ^ (2 - p.toReal) * ‖x‖ ^ (p.toReal - 1)) * ‖y‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg hx_pos.le _)
    _ = ‖x‖ * ‖y‖ := by rw [← Real.rpow_add hx_pos, hexp, Real.rpow_one]

/-- The swapped Miličić pairing `(y, x) ↦ lpSemiInner p x y` (linear in its first slot `y`,
homogeneous in its second slot `x`) is a Lumer--Giles semi-inner product on `L^p(I)`. -/
theorem isSemiInnerProduct_flip_lpSemiInner (hp : p ≠ ∞) :
    NormedSpace.IsSemiInnerProduct ℝ (fun y x ↦ lpSemiInner p x y) := by
  rw [NormedSpace.isSemiInnerProduct_iff]
  exact ⟨fun y₁ y₂ x ↦ lpSemiInner_add_right hp x y₁ y₂,
    fun c y x ↦ lpSemiInner_smul_right c x y,
    fun c y x ↦ by simpa only [star_trivial] using lpSemiInner_smul_left c x y,
    fun x ↦ lpSemiInner_self hp x,
    fun y x ↦ by simpa only [Real.norm_eq_abs, mul_comm] using abs_lpSemiInner_le hp x y⟩

/-- When `Γ(y₁, y₂) ≠ 0`, the residual `x - x_Y` is `g`-orthogonal to `y₁` from the left. -/
theorem isLpGOrthogonal_sub_lpGramSchmidtProj_left (hp : p ≠ ∞)
    {y₁ y₂ : Lp ℝ p (volume : Measure I)} (hΓ : lpGramDet p y₁ y₂ ≠ 0)
    (x : Lp ℝ p (volume : Measure I)) :
    IsLpGOrthogonal p y₁ (x - lpGramSchmidtProj p y₁ y₂ x) := by
  rw [isLpGOrthogonal_iff, lpGramSchmidtProj_def, lpSemiInner_sub_right hp,
    lpSemiInner_smul_right, lpSemiInner_add_right hp,
    ← neg_one_smul ℝ ((lpSemiInner p y₁ x * lpSemiInner p y₂ y₂ -
      lpSemiInner p y₂ x * lpSemiInner p y₁ y₂) • y₁),
    lpSemiInner_smul_right, lpSemiInner_smul_right, lpSemiInner_smul_right]
  rw [lpGramDet_def] at hΓ ⊢; field_simp [hΓ]; ring

/-- When `Γ(y₁, y₂) ≠ 0`, the residual `x - x_Y` is `g`-orthogonal to `y₂` from the left. -/
theorem isLpGOrthogonal_sub_lpGramSchmidtProj_right (hp : p ≠ ∞)
    {y₁ y₂ : Lp ℝ p (volume : Measure I)} (hΓ : lpGramDet p y₁ y₂ ≠ 0)
    (x : Lp ℝ p (volume : Measure I)) :
    IsLpGOrthogonal p y₂ (x - lpGramSchmidtProj p y₁ y₂ x) := by
  rw [isLpGOrthogonal_iff, lpGramSchmidtProj_def, lpSemiInner_sub_right hp,
    lpSemiInner_smul_right, lpSemiInner_add_right hp,
    ← neg_one_smul ℝ ((lpSemiInner p y₁ x * lpSemiInner p y₂ y₂ -
      lpSemiInner p y₂ x * lpSemiInner p y₁ y₂) • y₁),
    lpSemiInner_smul_right, lpSemiInner_smul_right, lpSemiInner_smul_right]
  rw [lpGramDet_def] at hΓ ⊢; field_simp [hΓ]; ring

/-- Left `g`-orthogonality `x₁^o ⊥_g x₂^o` of the orthogonalized pair `(x₁^o, x₂^o)`. -/
theorem isLpGOrthogonal_lpGOrthogonalSnd (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    IsLpGOrthogonal p (lpGOrthogonalFst x₁) (lpGOrthogonalSnd p x₁ x₂) := by
  rw [isLpGOrthogonal_iff, lpGOrthogonalFst_apply, lpGOrthogonalSnd_def]
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · simp
  · have hself : lpSemiInner p x₁ x₁ ≠ 0 := (lpSemiInner_self_pos_of_ne_zero hp hx₁).ne'
    rw [lpSemiInner_sub_right hp, lpSemiInner_smul_right, div_mul_cancel₀ _ hself, sub_self]

/-- For `1 ≤ p < ∞`, the `2`-rectangle volume satisfies `V(x₁, x₂) = ‖x₁‖ * ‖x₂^o‖` unconditionally
(including the linearly dependent case where `‖x₁‖ * ‖x₂^o‖ = 0`). -/
@[simp]
theorem lpParallelogramVol2_eq_norm_mul (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpParallelogramVol2 p x₁ x₂ = ‖x₁‖ * ‖lpGOrthogonalSnd p x₁ x₂‖ := by
  classical
  rw [lpParallelogramVol2_def, lpGOrthogonalFst_apply]
  split_ifs with hli
  · rfl
  · rcases eq_or_ne x₁ 0 with rfl | hx₁
    · simp
    · rw [LinearIndependent.pair_iff' hx₁] at hli; push Not at hli
      obtain ⟨c, rfl⟩ := hli
      have hself : lpSemiInner p x₁ x₁ ≠ 0 := (lpSemiInner_self_pos_of_ne_zero hp hx₁).ne'
      simp [lpGOrthogonalSnd_def, lpSemiInner_smul_right, mul_div_cancel_right₀ c hself]

end SemiInnerCalculus

section ParallelogramBound

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]

private def lpDualSupportVec (hp : p ≠ ∞) (z : Lp ℝ p (volume : Measure I)) :
    Lp ℝ q (volume : Measure I) :=
  (‖z‖ ^ (1 - p.toReal)) • (memLp_semiInnerWeight (q := q) hp z).toLp _

private lemma norm_lpDualSupportVec_le_one (hp : p ≠ ∞)
    {z : Lp ℝ p (volume : Measure I)} (hz : z ≠ 0) :
    ‖lpDualSupportVec (q := q) hp z‖ ≤ 1 := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hwt : ‖(memLp_semiInnerWeight (q := q) hp z).toLp _‖ ≤ ‖z‖ ^ (p.toReal - 1) := by
    rw [Lp.norm_toLp]
    have hfin : eLpNorm z p volume ^ (p.toReal - 1) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (Lp.eLpNorm_ne_top z)
    have hr := ENNReal.toReal_mono hfin (eLpNorm_semiInnerWeight_le (q := q) hp z)
    rwa [← ENNReal.toReal_rpow, ← Lp.norm_def] at hr
  rw [lpDualSupportVec, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
  calc ‖z‖ ^ (1 - p.toReal) * ‖(memLp_semiInnerWeight (q := q) hp z).toLp _‖
      ≤ ‖z‖ ^ (1 - p.toReal) * ‖z‖ ^ (p.toReal - 1) :=
        mul_le_mul_of_nonneg_left hwt (Real.rpow_nonneg hz_pos.le _)
    _ = ‖z‖ ^ ((1 - p.toReal) + (p.toReal - 1)) := (Real.rpow_add hz_pos _ _).symm
    _ = 1 := by ring_nf; exact Real.rpow_zero ‖z‖

private lemma integral_mul_lpDualSupportVec (hp : p ≠ ∞)
    {z : Lp ℝ p (volume : Measure I)} (hz : z ≠ 0) (w : Lp ℝ p (volume : Measure I)) :
    (∫ u : I, w u * lpDualSupportVec (q := q) hp z u) = lpSemiInner p z w / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hint : (∫ u : I, w u * lpDualSupportVec (q := q) hp z u) =
      ‖z‖ ^ (1 - p.toReal) *
        ∫ u : I, |z u| ^ (p.toReal - 1) * Real.sign (z u) * w u := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (‖z‖ ^ (1 - p.toReal))
      ((memLp_semiInnerWeight (q := q) hp z).toLp _),
      (memLp_semiInnerWeight (q := q) hp z).coeFn_toLp] with u hsmul hcoe
    rw [lpDualSupportVec]
    change w u * ((‖z‖ ^ (1 - p.toReal)) • (memLp_semiInnerWeight (q := q) hp z).toLp _) u = _
    rw [hsmul, Pi.smul_apply, hcoe, smul_eq_mul]; ring
  have hpow : ‖z‖ ^ (1 - p.toReal) = ‖z‖ ^ (2 - p.toReal) / ‖z‖ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one ‖z‖, ← Real.rpow_add hz_pos]; ring_nf
  rw [hint, hpow, lpSemiInner_def, div_mul_eq_mul_div]

/-- Gunawan's `2`-rectangle volume inequality on `L^p[0, 1]`:
`V(x₁, x₂) ≤ ‖x₁, x₂‖_p^G` for `1 ≤ p < ∞` and Hölder conjugate `q`. -/
theorem lpParallelogramVol2_le_lpGahlerTwoNormFun (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpParallelogramVol2 p x₁ x₂ ≤ lpGahlerTwoNormFun p q x₁ x₂ := by
  rw [lpParallelogramVol2_eq_norm_mul hp]
  set x₂o := lpGOrthogonalSnd p x₁ x₂
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · simp
  rcases eq_or_ne x₂o 0 with hx₂0 | hx₂0
  · rw [hx₂0, norm_zero, mul_zero]; exact lpGahlerTwoNormFun_nonneg x₁ x₂
  have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁
  have hx₂_pos : 0 < ‖x₂o‖ := norm_pos_iff.mpr hx₂0
  have hx₂_decomp : x₂ = x₂o + (lpSemiInner p x₁ x₂ / lpSemiInner p x₁ x₁) • x₁ := by
    simp [x₂o, lpGOrthogonalSnd_def]
  have horth : lpSemiInner p x₁ x₂o = 0 := by
    simpa [x₂o] using isLpGOrthogonal_lpGOrthogonalSnd hp x₁ x₂
  have hdet : lpGahlerDet p q x₁ x₂ (lpDualSupportVec hp x₁) (lpDualSupportVec hp x₂o) =
      ‖x₁‖ * ‖x₂o‖ := by
    conv_lhs => rw [hx₂_decomp]
    rw [lpGahlerDet_add_smul_right, lpGahlerDet_def,
      integral_mul_lpDualSupportVec hp hx₁ x₁, integral_mul_lpDualSupportVec hp hx₂0 x₂o,
      integral_mul_lpDualSupportVec hp hx₁ x₂o, lpSemiInner_self hp x₁, lpSemiInner_self hp x₂o,
      horth, zero_div, zero_mul, sub_zero]
    field_simp [hx₁_pos.ne', hx₂_pos.ne']
  rw [lpGahlerTwoNormFun_def]
  exact le_csSup (bddAbove_lpGahlerSet x₁ x₂)
    (mem_lpGahlerSet_iff.mpr
      ⟨_, _, norm_lpDualSupportVec_le_one hp hx₁, norm_lpDualSupportVec_le_one hp hx₂0, hdet.symm⟩)

end ParallelogramBound

end MilicicSemiInner

/-! ### Theorem 2.2: Equivalence of Gunawan's and Gähler's `2`-Norms on `L^p[0, 1]` -/

section NormEquivalence

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]

/-- Lower comparison bound `2 ^ (1 / p - 1) * ‖x₁, x₂‖_p^H ≤ ‖x₁, x₂‖_p^G` on `L^p[0, 1]`
for `1 ≤ p < ∞` and Hölder conjugate `q`. -/
theorem two_rpow_sub_one_mul_lpGunawanTwoNormFun_le (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    (2 : ℝ) ^ ((1 / p.toReal) - 1) * lpGunawanTwoNormFun p x₁ x₂ ≤
      lpGahlerTwoNormFun p q x₁ x₂ := by
  set x₂o := lpGOrthogonalSnd p x₁ x₂
  have hx₂_decomp : x₂ = x₂o + (lpSemiInner p x₁ x₂ / lpSemiInner p x₁ x₁) • x₁ := by
    simp [x₂o, lpGOrthogonalSnd_def]
  have hw_eq : lpWedge p hp x₁ x₂ = lpWedge p hp x₁ x₂o := by
    conv_lhs => rw [hx₂_decomp]
    exact lpWedge_add_smul_right hp _ x₁ x₂o
  have hw_le : ‖lpWedge p hp x₁ x₂‖ ≤ 2 * lpParallelogramVol2 p x₁ x₂ := by
    rw [hw_eq, lpParallelogramVol2_eq_norm_mul hp, ← mul_assoc]
    exact norm_lpWedge_le_two_mul_norm hp x₁ x₂o
  have htwo : (2 : ℝ) ^ ((1 / p.toReal) - 1) * (2 : ℝ) ^ (-(1 / p.toReal)) = (1 / 2 : ℝ) := by
    rw [← Real.rpow_add zero_lt_two]
    have hexp : (1 / p.toReal) - 1 + -(1 / p.toReal) = -1 := by ring
    rw [hexp, Real.rpow_neg_one, one_div]
  calc (2 : ℝ) ^ ((1 / p.toReal) - 1) * lpGunawanTwoNormFun p x₁ x₂
      = (1 / 2 : ℝ) * ‖lpWedge p hp x₁ x₂‖ := by
        rw [lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge hp x₁ x₂, ← mul_assoc, htwo]
    _ ≤ (1 / 2 : ℝ) * (2 * lpParallelogramVol2 p x₁ x₂) :=
        mul_le_mul_of_nonneg_left hw_le (by positivity)
    _ = lpParallelogramVol2 p x₁ x₂ := by ring
    _ ≤ lpGahlerTwoNormFun p q x₁ x₂ := lpParallelogramVol2_le_lpGahlerTwoNormFun hp x₁ x₂

/-- Upper comparison bound `‖x₁, x₂‖_p^G ≤ 2 ^ (1 / p) * ‖x₁, x₂‖_p^H` on `L^p[0, 1]`
for `1 ≤ p < ∞` and Hölder conjugate `q`. -/
theorem lpGahlerTwoNormFun_le_two_rpow_mul_lpGunawanTwoNormFun (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q x₁ x₂ ≤
      (2 : ℝ) ^ (1 / p.toReal) * lpGunawanTwoNormFun p x₁ x₂ := by
  rw [← norm_lpWedge_eq_two_rpow_mul_lpGunawanTwoNormFun hp x₁ x₂, lpGahlerTwoNormFun_def]
  refine csSup_le (nonempty_lpGahlerSet x₁ x₂) ?_
  intro r hr
  obtain ⟨y₁, y₂, hy₁, hy₂, rfl⟩ := mem_lpGahlerSet_iff.mp hr
  have hprod_int : lpGahlerDet p q x₁ x₂ y₁ y₂ =
      ∫ z : I × I, lpWedge p hp x₁ x₂ z * (y₁ z.1 * y₂ z.2) := by
    have hcongr : (∫ z : I × I, lpWedge p hp x₁ x₂ z * (y₁ z.1 * y₂ z.2)) =
        ∫ z : I × I, ((x₁ z.1 * y₁ z.1) * (x₂ z.2 * y₂ z.2) -
          (x₂ z.1 * y₁ z.1) * (x₁ z.2 * y₂ z.2)) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_lpWedge hp x₁ x₂] with z hz; rw [hz]; ring
    rw [hcongr, Measure.volume_eq_prod I I,
      integral_sub ((integrable_mul_unitInterval x₁ y₁).mul_prod
          (integrable_mul_unitInterval x₂ y₂))
        ((integrable_mul_unitInterval x₂ y₁).mul_prod (integrable_mul_unitInterval x₁ y₂)),
      integral_prod_mul (fun u : I ↦ x₁ u * y₁ u) (fun v : I ↦ x₂ v * y₂ v),
      integral_prod_mul (fun u : I ↦ x₂ u * y₁ u) (fun v : I ↦ x₁ v * y₂ v),
      lpGahlerDet_def]
  have hy_prod : eLpNorm (fun z : I × I ↦ y₁ z.1 * y₂ z.2) q (volume : Measure (I × I)) =
      eLpNorm y₁ q volume * eLpNorm y₂ q volume := by
    rw [Measure.volume_eq_prod I I]
    simpa only [smul_eq_mul] using
      TauCeti.eLpNorm_prod_smul (Lp.aestronglyMeasurable y₁) (Lp.aestronglyMeasurable y₂)
  have henorm : ‖∫ z : I × I, lpWedge p hp x₁ x₂ z * (y₁ z.1 * y₂ z.2)‖ₑ ≤
      eLpNorm (lpWedge p hp x₁ x₂) p volume * (eLpNorm y₁ q volume * eLpNorm y₂ q volume) :=
    hy_prod ▸ TauCeti.enorm_integral_mul_le (p := p) (q := q)
  have hfin : eLpNorm (lpWedge p hp x₁ x₂) p volume *
      (eLpNorm y₁ q volume * eLpNorm y₂ q volume) ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _)
      (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top y₁) (Lp.eLpNorm_ne_top y₂))
  have hreal := ENNReal.toReal_mono hfin henorm
  rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← Lp.norm_def, ← Lp.norm_def, ← Lp.norm_def] at hreal
  calc lpGahlerDet p q x₁ x₂ y₁ y₂
      ≤ |∫ z : I × I, lpWedge p hp x₁ x₂ z * (y₁ z.1 * y₂ z.2)| :=
        hprod_int ▸ le_abs_self _
    _ ≤ ‖lpWedge p hp x₁ x₂‖ * (‖y₁‖ * ‖y₂‖) := hreal
    _ ≤ ‖lpWedge p hp x₁ x₂‖ * (1 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hy₁ hy₂ (lp_norm_nonneg' y₂) zero_le_one) (norm_nonneg _)
    _ = ‖lpWedge p hp x₁ x₂‖ := by ring

/-- **Theorem 2.2**: sharp two-sided equivalence between Gunawan's and Gähler's `2`-norms on
`L^p[0, 1]` for `1 ≤ p < ∞` and Hölder conjugate `q`:
`2 ^ (1 / p - 1) * ‖x₁, x₂‖_p^H ≤ ‖x₁, x₂‖_p^G ≤ 2 ^ (1 / p) * ‖x₁, x₂‖_p^H`. -/
theorem lpGunawanTwoNormFun_equiv_lpGahlerTwoNormFun (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    (2 : ℝ) ^ ((1 / p.toReal) - 1) * lpGunawanTwoNormFun p x₁ x₂ ≤
        lpGahlerTwoNormFun p q x₁ x₂ ∧
      lpGahlerTwoNormFun p q x₁ x₂ ≤
        (2 : ℝ) ^ (1 / p.toReal) * lpGunawanTwoNormFun p x₁ x₂ :=
  ⟨two_rpow_sub_one_mul_lpGunawanTwoNormFun_le hp x₁ x₂,
    lpGahlerTwoNormFun_le_two_rpow_mul_lpGunawanTwoNormFun hp x₁ x₂⟩

/-- **Theorem 2.2** formulated directly for the bundled `NormedSpace.NNorm` structures
`lpGunawanTwoNorm` and `lpGahlerTwoNorm`. -/
theorem lpGunawanTwoNorm_equiv_lpGahlerTwoNorm [Fact (1 ≤ q)] (hp : p ≠ ∞)
    (x : Fin 2 → Lp ℝ p (volume : Measure I)) :
    (2 : ℝ) ^ ((1 / p.toReal) - 1) * lpGunawanTwoNorm p hp x ≤
        lpGahlerTwoNorm p q hp x ∧
      lpGahlerTwoNorm p q hp x ≤
        (2 : ℝ) ^ (1 / p.toReal) * lpGunawanTwoNorm p hp x := by
  simpa only [lpGunawanTwoNorm_apply, lpGahlerTwoNorm_apply] using
    lpGunawanTwoNormFun_equiv_lpGahlerTwoNormFun (q := q) hp (x 0) (x 1)

/-- Non-degeneracy of Gähler's `2`-norm on `L^p[0, 1]` for `1 ≤ p < ∞` and Hölder conjugate `q`:
`‖x₁, x₂‖_p^G = 0` if and only if `x₁` and `x₂` are linearly dependent over `ℝ`. -/
theorem lpGahlerTwoNormFun_eq_zero_iff (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q x₁ x₂ = 0 ↔ ¬ LinearIndependent ℝ ![x₁, x₂] := by
  rw [← lpGunawanTwoNormFun_eq_zero_iff hp x₁ x₂]
  constructor
  · intro hG
    have hlow := two_rpow_sub_one_mul_lpGunawanTwoNormFun_le (q := q) hp x₁ x₂
    rw [hG] at hlow
    exact le_antisymm
      (nonpos_of_mul_nonpos_right hlow (Real.rpow_pos_of_pos zero_lt_two _))
      (lpGunawanTwoNormFun_nonneg x₁ x₂)
  · intro hH
    have hup := lpGahlerTwoNormFun_le_two_rpow_mul_lpGunawanTwoNormFun (q := q) hp x₁ x₂
    rw [hH, mul_zero] at hup
    exact le_antisymm hup (lpGahlerTwoNormFun_nonneg x₁ x₂)

/-- Intended-domain positivity witness: on the linearly independent Haar pair `h₀, h₁` in
`Lp ℝ p (volume : Measure I)` (`1 ≤ p < ∞`), both Gunawan's and Gähler's `2`-norms are strictly
positive. -/
theorem lpGunawanTwoNormFun_haarFun_pos_and_lpGahlerTwoNormFun_pos (hp : p ≠ ∞) :
    let h₀ := (TauCeti.unitInterval.memLp_haarFun p 0).toLp (TauCeti.unitInterval.haarFun 0)
    let h₁ := (TauCeti.unitInterval.memLp_haarFun p 1).toLp (TauCeti.unitInterval.haarFun 1)
    0 < lpGunawanTwoNormFun p h₀ h₁ ∧ 0 < lpGahlerTwoNormFun p q h₀ h₁ := by
  intro h₀ h₁
  have hli := linearIndependent_haarFun_zero_one p
  exact ⟨lt_of_le_of_ne (lpGunawanTwoNormFun_nonneg h₀ h₁)
      (Ne.symm fun h0 ↦ (lpGunawanTwoNormFun_eq_zero_iff hp h₀ h₁).mp h0 hli),
    lt_of_le_of_ne (lpGahlerTwoNormFun_nonneg h₀ h₁)
      (Ne.symm fun h0 ↦ (lpGahlerTwoNormFun_eq_zero_iff hp h₀ h₁).mp h0 hli)⟩

end NormEquivalence

/-! ### Remark 1.1 and Theorem 2.3: Bounded `n`-Functionals and Gähler `2`-Dual of `L^p[0, 1]` -/

section GahlerTwoDual

/-- **Remark 1.1 (degeneracy)**: every bounded multilinear `n`-functional on an `n`-normed space
vanishes on linearly dependent `n`-tuples. -/
theorem boundedNFunctional_eq_zero_of_not_linearIndependent
    {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {ν : NNorm n E}
    (f : NormedSpace.BoundedNFunctional ν) {x : Fin n → E} (hx : ¬ LinearIndependent ℝ x) :
    f x = 0 :=
  f.apply_eq_zero_of_not_linearIndependent hx

/-- **Remark 1.1 (permutation antisymmetry)**: every bounded multilinear `n`-functional on an
`n`-normed space satisfies `f (x ∘ π) = Equiv.Perm.sign π • f x`. -/
theorem boundedNFunctional_comp_perm
    {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {ν : NNorm n E}
    (f : NormedSpace.BoundedNFunctional ν) (x : Fin n → E) (π : Equiv.Perm (Fin n)) :
    f (x ∘ π) = Equiv.Perm.sign π • f x :=
  f.apply_comp_perm x π

/-- **Remark 1.1 (`n = 2` antisymmetry)**: every bounded `2`-functional on a `2`-normed space
satisfies `f ![v, u] = -f ![u, v]`. -/
theorem boundedTwoFunctional_swap
    {E : Type*} [AddCommGroup E] [Module ℝ E] {ν : NNorm 2 E}
    (f : NormedSpace.BoundedNFunctional ν) (u v : E) :
    f ![v, u] = -f ![u, v] :=
  f.apply_swap_two u v

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- **Theorem 2.3 (boundedness characterization)**: a bilinear `2`-functional `B` on `L^p[0, 1]`
is bounded with respect to Gähler's `2`-norm `‖·, ·‖_p^G` if and only if `B` is antisymmetric and
bounded with respect to `‖·‖_p`. -/
theorem exists_bound_lpGahlerTwoNorm_iff (hp : p ≠ ∞)
    (B : (Fin 2 → Lp ℝ p (volume : Measure I)) →ₘₗ[ℝ] ℝ) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin 2 → Lp ℝ p (volume : Measure I),
        |B x| ≤ K * lpGahlerTwoNorm p q hp x) ↔
      (∀ u v : Lp ℝ p (volume : Measure I), B ![u, v] = -B ![v, u]) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : Lp ℝ p (volume : Measure I), |B ![u, v]| ≤ M * ‖u‖ * ‖v‖ := by
  simp only [lpGahlerTwoNorm_eq_gahlerTwoNorm (q := q) hp]
  exact NormedSpace.exists_bound_gahlerTwoNorm_iff B

/-- Isometric linear equivalence between `BoundedNFunctional (lpGahlerTwoNorm p q hp)` and
`BoundedNFunctional (NormedSpace.gahlerTwoNorm (Lp ℝ p (volume : Measure I)))`. -/
def lpGahlerDualEquivCanonical (hp : p ≠ ∞) :
    NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp) ≃L[ℝ]
      NormedSpace.BoundedNFunctional
        (NormedSpace.gahlerTwoNorm (Lp ℝ p (volume : Measure I))) :=
  NormedSpace.BoundedNFunctional.equivOfNNormEquiv zero_lt_one zero_lt_one fun x ↦ by
    have h := congrFun (congrArg DFunLike.coe (lpGahlerTwoNorm_eq_gahlerTwoNorm (q := q) hp)) x
    simp only [one_mul, h, le_rfl, and_self]

@[simp, grind =]
theorem lpGahlerDualEquivCanonical_apply (hp : p ≠ ∞)
    (f : NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp))
    (x : Fin 2 → Lp ℝ p (volume : Measure I)) :
    lpGahlerDualEquivCanonical hp f x = f x := by
  simp [lpGahlerDualEquivCanonical]

theorem norm_lpGahlerDualEquivCanonical (hp : p ≠ ∞)
    (f : NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp)) :
    ‖lpGahlerDualEquivCanonical hp f‖ = ‖f‖ := by
  have hb := NormedSpace.BoundedNFunctional.norm_equivOfNNormEquiv_bounds
    (ν₂ := NormedSpace.gahlerTwoNorm (Lp ℝ p (volume : Measure I))) zero_lt_one zero_lt_one
    (fun x ↦ by
      have h := congrFun (congrArg DFunLike.coe (lpGahlerTwoNorm_eq_gahlerTwoNorm (q := q) hp)) x
      simp only [one_mul, h, le_rfl, and_self]) f
  rw [inv_one, one_mul] at hb
  exact le_antisymm hb.2 hb.1

/-- **Theorem 2.3 (norm inequalities)**: for every bounded `2`-functional `f` on
`(L^p[0, 1], ‖·, ·‖_p^G)`, `(1 / 2) * ‖f‖_{2,1} ≤ ‖f‖_{2,2}^G ≤ ‖f‖_{2,1}`. -/
theorem norm_toContinuousBilin_lpGahlerTwoNorm_bounds (hp : p ≠ ∞)
    (f : NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp)) :
    (1 / 2 : ℝ) * ‖(lpGahlerDualEquivCanonical hp f).toContinuousBilin‖ ≤ ‖f‖ ∧
      ‖f‖ ≤ ‖(lpGahlerDualEquivCanonical hp f).toContinuousBilin‖ := by
  simpa only [norm_lpGahlerDualEquivCanonical hp f] using
    (lpGahlerDualEquivCanonical hp f).norm_toContinuousBilin_bounds

/-- Continuous linear isomorphism identifying the `2`-dual space of `(L^p[0, 1], ‖·, ·‖_p^G)`
with the closed subspace of antisymmetric continuous bilinear forms on `L^p[0, 1]`. -/
def lpGahlerDualEquivAntisymmBilin (hp : p ≠ ∞) :
    NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp) ≃L[ℝ]
      NormedSpace.antisymmBilinSubmodule (Lp ℝ p (volume : Measure I)) :=
  (lpGahlerDualEquivCanonical hp).trans
    (NormedSpace.gahlerDualEquivAntisymmBilin (Lp ℝ p (volume : Measure I)))

@[simp, grind =]
theorem lpGahlerDualEquivAntisymmBilin_apply (hp : p ≠ ∞)
    (f : NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp))
    (u v : Lp ℝ p (volume : Measure I)) :
    (lpGahlerDualEquivAntisymmBilin hp f).1 u v = f ![u, v] := by
  simp [lpGahlerDualEquivAntisymmBilin]

variable (q) in
@[simp, grind =]
theorem lpGahlerDualEquivAntisymmBilin_symm_apply (hp : p ≠ ∞)
    (B : NormedSpace.antisymmBilinSubmodule (Lp ℝ p (volume : Measure I)))
    (x : Fin 2 → Lp ℝ p (volume : Measure I)) :
    (lpGahlerDualEquivAntisymmBilin (q := q) hp).symm B x = B.1 (x 0) (x 1) := by
  simp [lpGahlerDualEquivAntisymmBilin, lpGahlerDualEquivCanonical]

end GahlerTwoDual

end Papers.arxiv_2106_04394

end
