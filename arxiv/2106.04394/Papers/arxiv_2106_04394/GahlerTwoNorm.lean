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

public import PaperLib.Analysis.Normed.NNormedSpace.GahlerDual
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Unconditional

import PaperLib.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Gähler's `2`-Norm on `L^p[0, 1]` and Unit-Interval Hölder Bridges

This module sets up the Lebesgue unit-interval bridge for `Lp ℝ p (volume : Measure I)`
(`1 ≤ p < ∞`, Hölder conjugate `q`), proves linear independence of the first two Haar functions,
and constructs Gähler's `2`-norm `‖x₁, x₂‖_p^G` as an `NNorm 2 (Lp ℝ p (volume : Measure I))`
coinciding with `NormedSpace.gahlerTwoNorm`, following Akshay S. Rane, *A note on the 2-dual
space of `L^p[0, 1]`*, `arXiv:2106.04394v1`.

## Main declarations

* `Papers.arxiv_2106_04394.integrable_mul_unitInterval`,
  `Papers.arxiv_2106_04394.intervalIntegrable_extend_mul_unitInterval`,
  `Papers.arxiv_2106_04394.intervalIntegrable_iccExtend_mul_unitInterval`,
  `Papers.arxiv_2106_04394.intervalIntegral_extend_mul_eq_integral_unitInterval`,
  `Papers.arxiv_2106_04394.intervalIntegral_iccExtend_mul_eq_integral_unitInterval`,
  `Papers.arxiv_2106_04394.abs_integral_mul_le_norm_mul_norm`:
  Hölder integrability and interval-integral bridges identifying `∫ t in 0..1, ...` with
  `∫ u : I, x u * y u` on `Lp ℝ p (volume : Measure I)`.
* `Papers.arxiv_2106_04394.linearIndependent_haarFun_zero_one`: linear independence of the first
  two Haar functions `h₀, h₁` in `Lp ℝ p (volume : Measure I)`.
* `Papers.arxiv_2106_04394.lpGahlerDet`, `Papers.arxiv_2106_04394.lpGahlerSet`,
  `Papers.arxiv_2106_04394.lpGahlerTwoNormFun`,
  `Papers.arxiv_2106_04394.lpGahlerTwoNormFun_eq_gahlerTwoNormFun`,
  `Papers.arxiv_2106_04394.lpGahlerTwoNorm`,
  `Papers.arxiv_2106_04394.lpGahlerTwoNorm_eq_gahlerTwoNorm`:
  Gähler's `2`-norm on `L^p[0, 1]`, its properties, and its identification with
  `NormedSpace.gahlerTwoNorm` over unit-ball pairs in
  `StrongDual ℝ (Lp ℝ p (volume : Measure I))`.

## Source correspondence

* Section 1 (`main.tex`, lines 154--169): `2`-norm axioms and Gähler's `2`-norm `‖x₁, x₂‖_p^G`
  (`Papers.arxiv_2106_04394.lpGahlerTwoNormFun`,
  `Papers.arxiv_2106_04394.lpGahlerTwoNorm`).

## Formalization Notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_04394

private lemma lp_norm_nonneg {α E : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α} (f : Lp E p μ) : 0 ≤ ‖f‖ :=
  Lp.norm_def f ▸ ENNReal.toReal_nonneg

/-! ### Interval-Integral Bridge and Haar Basis Pair on `L^p[0, 1]` -/

section UnitIntervalBridge

section IntegralEq

variable {p q : ℝ≥0∞}

/-- Extending `u ↦ x u * y u` by `0` outside `I = [0, 1]` identifies the interval integral
`∫ t in 0..1, ...` with the unit-interval Bochner integral `∫ u : I, x u * y u`. -/
theorem intervalIntegral_extend_mul_eq_integral_unitInterval
    (x : Lp ℝ p (volume : Measure I)) (y : Lp ℝ q (volume : Measure I)) :
    ∫ t in (0 : ℝ)..1, Function.extend Subtype.val (fun u : I ↦ x u * y u) 0 t =
      ∫ u : I, x u * y u := by
  rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
  exact integral_congr_ae (Eventually.of_forall fun u ↦
    Subtype.val_injective.extend_apply (fun v : I ↦ x v * y v) 0 u)

/-- Extending `u ↦ x u * y u` from `I = [0, 1]` to `ℝ` via `Set.IccExtend` identifies the interval
integral `∫ t in 0..1, ...` with `∫ u : I, x u * y u`. -/
theorem intervalIntegral_iccExtend_mul_eq_integral_unitInterval
    (x : Lp ℝ p (volume : Measure I)) (y : Lp ℝ q (volume : Measure I)) :
    ∫ t in (0 : ℝ)..1, Set.IccExtend zero_le_one (fun u : I ↦ x u * y u) t =
      ∫ u : I, x u * y u := by
  rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
  exact integral_congr_ae (Eventually.of_forall fun u ↦
    Set.IccExtend_val zero_le_one (fun v : I ↦ x v * y v) u)

end IntegralEq

section HolderIntegrable

variable {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- For Hölder conjugate exponents `p` and `q`, the pointwise product of `x ∈ L^p(I)` and
`y ∈ L^q(I)` is integrable on `(I, volume)`. -/
theorem integrable_mul_unitInterval
    (x : Lp ℝ p (volume : Measure I)) (y : Lp ℝ q (volume : Measure I)) :
    Integrable (fun u : I ↦ x u * y u) volume :=
  (Lp.memLp x).integrable_mul (Lp.memLp y)

/-- For Hölder conjugate exponents `p` and `q`, the zero-extension of `u ↦ x u * y u` from `I` to
`ℝ` is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_extend_mul_unitInterval
    (x : Lp ℝ p (volume : Measure I)) (y : Lp ℝ q (volume : Measure I)) :
    IntervalIntegrable (Function.extend Subtype.val (fun u : I ↦ x u * y u) 0) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one,
    integrableOn_iff_comap_subtypeVal measurableSet_Icc]
  exact (integrable_mul_unitInterval x y).congr (Eventually.of_forall fun u ↦
    (Subtype.val_injective.extend_apply (fun v : I ↦ x v * y v) 0 u).symm)

/-- For Hölder conjugate exponents `p` and `q`, the `Set.IccExtend` extension of `u ↦ x u * y u`
from `I` to `ℝ` is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_iccExtend_mul_unitInterval
    (x : Lp ℝ p (volume : Measure I)) (y : Lp ℝ q (volume : Measure I)) :
    IntervalIntegrable (Set.IccExtend zero_le_one fun u : I ↦ x u * y u) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one,
    integrableOn_iff_comap_subtypeVal measurableSet_Icc]
  exact (integrable_mul_unitInterval x y).congr (Eventually.of_forall fun u ↦
    (Set.IccExtend_val zero_le_one (fun v : I ↦ x v * y v) u).symm)

/-- Hölder's inequality for the unit-interval pairing `|∫ u : I, x u * y u| ≤ ‖x‖ * ‖y‖`. -/
theorem abs_integral_mul_le_norm_mul_norm
    (x : Lp ℝ p (volume : Measure I)) (y : Lp ℝ q (volume : Measure I)) :
    |∫ u : I, x u * y u| ≤ ‖x‖ * ‖y‖ := by
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top x) (Lp.eLpNorm_ne_top y))
    (TauCeti.enorm_integral_mul_le (p := p) (q := q))
  rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def] at hreal

end HolderIntegrable

/-- The first two Haar functions `h₀` and `h₁` define linearly independent vectors in
`Lp ℝ p (volume : Measure I)`. -/
theorem linearIndependent_haarFun_zero_one (p : ℝ≥0∞) :
    LinearIndependent ℝ
      ![(TauCeti.unitInterval.memLp_haarFun p 0).toLp (TauCeti.unitInterval.haarFun 0),
        (TauCeti.unitInterval.memLp_haarFun p 1).toLp (TauCeti.unitInterval.haarFun 1)] := by
  set v₀ := (TauCeti.unitInterval.memLp_haarFun p 0).toLp (TauCeti.unitInterval.haarFun 0)
  set v₁ := (TauCeti.unitInterval.memLp_haarFun p 1).toLp (TauCeti.unitInterval.haarFun 1)
  rw [LinearIndependent.pair_iff]
  intro c₀ c₁ hc
  have hae : ∀ᵐ u ∂(volume : Measure I),
      c₀ * TauCeti.unitInterval.haarFun 0 u + c₁ * TauCeti.unitInterval.haarFun 1 u = 0 := by
    filter_upwards [Lp.coeFn_add (c₀ • v₀) (c₁ • v₁), Lp.coeFn_smul c₀ v₀, Lp.coeFn_smul c₁ v₁,
      (TauCeti.unitInterval.memLp_haarFun p 0).coeFn_toLp,
      (TauCeti.unitInterval.memLp_haarFun p 1).coeFn_toLp,
      Lp.eq_zero_iff_ae_eq_zero.mp hc] with u hadd hs₀ hs₁ h₀ h₁ hzero
    have hu : (c₀ • v₀ + c₁ • v₁ : Lp ℝ p (volume : Measure I)) u = 0 := hzero
    rwa [hadd, Pi.add_apply, hs₀, hs₁, Pi.smul_apply, Pi.smul_apply, h₀, h₁,
      smul_eq_mul, smul_eq_mul] at hu
  have hex (k : ℕ) (hk : 0 < k) : ∃ u ∈ TauCeti.unitInterval.dyadicCell k,
      c₀ * TauCeti.unitInterval.haarFun 0 u + c₁ * TauCeti.unitInterval.haarFun 1 u = 0 := by
    by_contra! h
    have hvol : (volume : Measure I) (TauCeti.unitInterval.dyadicCell k) ≠ 0 := by
      rw [TauCeti.unitInterval.volume_dyadicCell hk]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    exact hvol (measure_mono_null (fun u hu ↦ h u hu) (ae_iff.mp hae))
  obtain ⟨u₂, hu₂, eq₂⟩ := hex 2 (by omega)
  obtain ⟨u₃, hu₃, eq₃⟩ := hex 3 (by omega)
  simp only [TauCeti.unitInterval.haarFun_zero, Pi.one_apply, mul_one,
    TauCeti.unitInterval.haarFun_eq_one zero_lt_one hu₂,
    TauCeti.unitInterval.haarFun_eq_neg_one zero_lt_one hu₃, mul_neg] at eq₂ eq₃
  exact ⟨by linarith, by linarith⟩

end UnitIntervalBridge

/-! ### Gähler's `2`-Norm on `L^p[0, 1]` -/

section GahlerTwoNorm

/-- The `2 × 2` Gram-type pairing determinant associated to `x₁, x₂ ∈ L^p(I)` and
`y₁, y₂ ∈ L^q(I)`: `(∫ x₁ y₁)(∫ x₂ y₂) - (∫ x₂ y₁)(∫ x₁ y₂)`. -/
def lpGahlerDet (p q : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) : ℝ :=
  (∫ u : I, x₁ u * y₁ u) * (∫ u : I, x₂ u * y₂ u) -
    (∫ u : I, x₂ u * y₁ u) * (∫ u : I, x₁ u * y₂ u)

theorem lpGahlerDet_def (p q : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) :
    lpGahlerDet p q x₁ x₂ y₁ y₂ =
      (∫ u : I, x₁ u * y₁ u) * (∫ u : I, x₂ u * y₂ u) -
        (∫ u : I, x₂ u * y₁ u) * (∫ u : I, x₁ u * y₂ u) := by rfl

/-- The set of `2 × 2` pairing determinants as `y₁, y₂` range over the closed unit ball of
`Lp ℝ q (volume : Measure I)`. -/
def lpGahlerSet (p q : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) : Set ℝ :=
  { r : ℝ | ∃ y₁ y₂ : Lp ℝ q (volume : Measure I),
      ‖y₁‖ ≤ 1 ∧ ‖y₂‖ ≤ 1 ∧ r = lpGahlerDet p q x₁ x₂ y₁ y₂ }

theorem lpGahlerSet_def (p q : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerSet p q x₁ x₂ =
      { r : ℝ | ∃ y₁ y₂ : Lp ℝ q (volume : Measure I),
          ‖y₁‖ ≤ 1 ∧ ‖y₂‖ ≤ 1 ∧ r = lpGahlerDet p q x₁ x₂ y₁ y₂ } := by rfl

@[simp, grind =]
theorem mem_lpGahlerSet_iff {p q : ℝ≥0∞} {x₁ x₂ : Lp ℝ p (volume : Measure I)} {r : ℝ} :
    r ∈ lpGahlerSet p q x₁ x₂ ↔
      ∃ y₁ y₂ : Lp ℝ q (volume : Measure I),
        ‖y₁‖ ≤ 1 ∧ ‖y₂‖ ≤ 1 ∧ r = lpGahlerDet p q x₁ x₂ y₁ y₂ := by rfl

/-- Gähler's `2`-norm `‖x₁, x₂‖_p^G` on `Lp ℝ p (volume : Measure I)`, defined as the supremum of
`lpGahlerDet p q x₁ x₂ y₁ y₂` over `y₁, y₂` in the closed unit ball of `L^q(I)`. -/
def lpGahlerTwoNormFun (p q : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) : ℝ :=
  sSup (lpGahlerSet p q x₁ x₂)

theorem lpGahlerTwoNormFun_def (p q : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q x₁ x₂ = sSup (lpGahlerSet p q x₁ x₂) := by rfl

section Unconditional

variable {p q : ℝ≥0∞}

private lemma integral_zero_lp_mul_left (y : Lp ℝ q (volume : Measure I)) :
    (∫ u : I, (0 : Lp ℝ p (volume : Measure I)) u * y u) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ p (volume : Measure I)] with u hu
  change (0 : Lp ℝ p (volume : Measure I)) u * y u = 0
  rw [hu, Pi.zero_apply, zero_mul]

@[simp, grind =]
theorem lpGahlerDet_self_left (x : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) :
    lpGahlerDet p q x x y₁ y₂ = 0 := by rw [lpGahlerDet_def]; ring

@[simp, grind =]
theorem lpGahlerDet_zero_left (x₂ : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) :
    lpGahlerDet p q 0 x₂ y₁ y₂ = 0 := by
  rw [lpGahlerDet_def, integral_zero_lp_mul_left, integral_zero_lp_mul_left]; ring

@[simp, grind =]
theorem lpGahlerDet_zero_right (x₁ : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) :
    lpGahlerDet p q x₁ 0 y₁ y₂ = 0 := by
  rw [lpGahlerDet_def, integral_zero_lp_mul_left, integral_zero_lp_mul_left]; ring

@[simp, grind =]
theorem lpGahlerDet_zero_dual_left (x₁ x₂ : Lp ℝ p (volume : Measure I))
    (y₂ : Lp ℝ q (volume : Measure I)) :
    lpGahlerDet p q x₁ x₂ 0 y₂ = 0 := by
  have h0 (x : Lp ℝ p (volume : Measure I)) :
      (∫ u : I, x u * (0 : Lp ℝ q (volume : Measure I)) u) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ q (volume : Measure I)] with u hu
    change x u * (0 : Lp ℝ q (volume : Measure I)) u = 0
    rw [hu, Pi.zero_apply, mul_zero]
  rw [lpGahlerDet_def, h0 x₁, h0 x₂]; ring

/-- Swapping `x₁` and `x₂` negates `lpGahlerDet`. -/
theorem lpGahlerDet_swap_left (x₁ x₂ : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) :
    lpGahlerDet p q x₂ x₁ y₁ y₂ = -lpGahlerDet p q x₁ x₂ y₁ y₂ := by
  rw [lpGahlerDet_def, lpGahlerDet_def]; ring

/-- Swapping `y₁` and `y₂` negates `lpGahlerDet`. -/
theorem lpGahlerDet_swap_right (x₁ x₂ : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) :
    lpGahlerDet p q x₁ x₂ y₂ y₁ = -lpGahlerDet p q x₁ x₂ y₁ y₂ := by
  rw [lpGahlerDet_def, lpGahlerDet_def]; ring

/-- Scaling the first vector `x₁` by `α : ℝ` scales `lpGahlerDet` by `α`. -/
theorem lpGahlerDet_smul_left (α : ℝ) (x₁ x₂ : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) :
    lpGahlerDet p q (α • x₁) x₂ y₁ y₂ = α * lpGahlerDet p q x₁ x₂ y₁ y₂ := by
  have hsmul (y : Lp ℝ q (volume : Measure I)) :
      (∫ u : I, (α • x₁) u * y u) = α * ∫ u : I, x₁ u * y u := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul α x₁] with u hu
    rw [hu, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [lpGahlerDet_def, lpGahlerDet_def, hsmul y₁, hsmul y₂]; ring

/-- Zero always belongs to `lpGahlerSet p q x₁ x₂` (witnessed by `y₁ = y₂ = 0`). -/
theorem zero_mem_lpGahlerSet (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    (0 : ℝ) ∈ lpGahlerSet p q x₁ x₂ :=
  ⟨0, 0, by simp [Lp.norm_zero], by simp [Lp.norm_zero], by simp⟩

/-- `lpGahlerSet p q x₁ x₂` is nonempty for all `p, q` and `x₁, x₂`. -/
theorem nonempty_lpGahlerSet (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    (lpGahlerSet p q x₁ x₂).Nonempty :=
  ⟨0, zero_mem_lpGahlerSet x₁ x₂⟩

/-- `lpGahlerSet p q x₁ x₂` is symmetric around `0` (via swapping `y₁` and `y₂`). -/
theorem neg_mem_lpGahlerSet {x₁ x₂ : Lp ℝ p (volume : Measure I)} {r : ℝ}
    (hr : r ∈ lpGahlerSet p q x₁ x₂) :
    -r ∈ lpGahlerSet p q x₁ x₂ := by
  obtain ⟨y₁, y₂, hy₁, hy₂, rfl⟩ := hr
  exact ⟨y₂, y₁, hy₂, hy₁, (lpGahlerDet_swap_right x₁ x₂ y₁ y₂).symm⟩

/-- If `r ∈ lpGahlerSet p q x₁ x₂`, then `|r| ∈ lpGahlerSet p q x₁ x₂`. -/
theorem abs_mem_lpGahlerSet {x₁ x₂ : Lp ℝ p (volume : Measure I)} {r : ℝ}
    (hr : r ∈ lpGahlerSet p q x₁ x₂) :
    |r| ∈ lpGahlerSet p q x₁ x₂ := by
  rcases le_total 0 r with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact neg_mem_lpGahlerSet hr

/-- Gähler's `2`-norm is nonnegative. -/
theorem lpGahlerTwoNormFun_nonneg (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    0 ≤ lpGahlerTwoNormFun p q x₁ x₂ := by
  rw [lpGahlerTwoNormFun_def]
  by_cases hbdd : BddAbove (lpGahlerSet p q x₁ x₂)
  · exact le_csSup hbdd (zero_mem_lpGahlerSet x₁ x₂)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Gähler's `2`-norm is symmetric under swapping `x₁` and `x₂`. -/
theorem lpGahlerTwoNormFun_swap (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q x₂ x₁ = lpGahlerTwoNormFun p q x₁ x₂ := by
  have hset : lpGahlerSet p q x₂ x₁ = lpGahlerSet p q x₁ x₂ := by
    ext r; constructor <;>
      · rintro ⟨y₁, y₂, hy₁, hy₂, rfl⟩
        exact ⟨y₂, y₁, hy₂, hy₁, by rw [lpGahlerDet_swap_left, lpGahlerDet_swap_right, neg_neg]⟩
  rw [lpGahlerTwoNormFun_def, lpGahlerTwoNormFun_def, hset]

@[simp, grind =]
theorem lpGahlerTwoNormFun_self (x : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q x x = 0 := by
  have hset : lpGahlerSet p q x x = {0} := by
    ext r; refine ⟨?_, fun hr ↦ hr.symm ▸ zero_mem_lpGahlerSet x x⟩
    rintro ⟨y₁, y₂, -, -, rfl⟩; simp
  rw [lpGahlerTwoNormFun_def, hset, csSup_singleton]

@[simp, grind =]
theorem lpGahlerTwoNormFun_zero_left (x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q 0 x₂ = 0 := by
  have hset : lpGahlerSet p q 0 x₂ = {0} := by
    ext r; refine ⟨?_, fun hr ↦ hr.symm ▸ zero_mem_lpGahlerSet 0 x₂⟩
    rintro ⟨y₁, y₂, -, -, rfl⟩; simp
  rw [lpGahlerTwoNormFun_def, hset, csSup_singleton]

@[simp, grind =]
theorem lpGahlerTwoNormFun_zero_right (x₁ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q x₁ 0 = 0 := by
  rw [lpGahlerTwoNormFun_swap, lpGahlerTwoNormFun_zero_left]

end Unconditional

section HolderProperties

variable {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- Additivity of `lpGahlerDet` in its first `L^p` argument. -/
theorem lpGahlerDet_add_left (x₁ x₁' x₂ : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) :
    lpGahlerDet p q (x₁ + x₁') x₂ y₁ y₂ =
      lpGahlerDet p q x₁ x₂ y₁ y₂ + lpGahlerDet p q x₁' x₂ y₁ y₂ := by
  have hadd (y : Lp ℝ q (volume : Measure I)) :
      (∫ u : I, (x₁ + x₁') u * y u) = (∫ u : I, x₁ u * y u) + ∫ u : I, x₁' u * y u := by
    rw [← integral_add (integrable_mul_unitInterval x₁ y) (integrable_mul_unitInterval x₁' y)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add x₁ x₁'] with u hu; rw [hu, Pi.add_apply, add_mul]
  rw [lpGahlerDet_def, lpGahlerDet_def, lpGahlerDet_def, hadd y₁, hadd y₂]; ring

/-- Adding a scalar multiple of `x₁` to `x₂` leaves `lpGahlerDet` invariant. -/
theorem lpGahlerDet_add_smul_right (c : ℝ) (x₁ x₂ : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) :
    lpGahlerDet p q x₁ (x₂ + c • x₁) y₁ y₂ = lpGahlerDet p q x₁ x₂ y₁ y₂ := by
  rw [lpGahlerDet_swap_left, lpGahlerDet_add_left, lpGahlerDet_smul_left, lpGahlerDet_self_left,
    mul_zero, add_zero, lpGahlerDet_swap_left, neg_neg]

/-- Pointwise Hölder bound `|lpGahlerDet p q x₁ x₂ y₁ y₂| ≤ 2 * ‖x₁‖ * ‖x₂‖ * ‖y₁‖ * ‖y₂‖`. -/
theorem abs_lpGahlerDet_le (x₁ x₂ : Lp ℝ p (volume : Measure I))
    (y₁ y₂ : Lp ℝ q (volume : Measure I)) :
    |lpGahlerDet p q x₁ x₂ y₁ y₂| ≤ 2 * ‖x₁‖ * ‖x₂‖ * ‖y₁‖ * ‖y₂‖ := by
  have h1 := mul_le_mul (abs_integral_mul_le_norm_mul_norm x₁ y₁)
    (abs_integral_mul_le_norm_mul_norm x₂ y₂) (abs_nonneg _)
    (mul_nonneg (lp_norm_nonneg x₁) (lp_norm_nonneg y₁))
  have h2 := mul_le_mul (abs_integral_mul_le_norm_mul_norm x₂ y₁)
    (abs_integral_mul_le_norm_mul_norm x₁ y₂) (abs_nonneg _)
    (mul_nonneg (lp_norm_nonneg x₂) (lp_norm_nonneg y₁))
  rw [lpGahlerDet_def]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith

private lemma lpGahlerDet_le_two_mul_norm {x₁ x₂ : Lp ℝ p (volume : Measure I)}
    {y₁ y₂ : Lp ℝ q (volume : Measure I)} (hy₁ : ‖y₁‖ ≤ 1) (hy₂ : ‖y₂‖ ≤ 1) :
    lpGahlerDet p q x₁ x₂ y₁ y₂ ≤ 2 * ‖x₁‖ * ‖x₂‖ := by
  have hx : 0 ≤ 2 * ‖x₁‖ * ‖x₂‖ :=
    mul_nonneg (mul_nonneg zero_le_two (lp_norm_nonneg x₁)) (lp_norm_nonneg x₂)
  calc lpGahlerDet p q x₁ x₂ y₁ y₂
      ≤ 2 * ‖x₁‖ * ‖x₂‖ * ‖y₁‖ * ‖y₂‖ := (le_abs_self _).trans (abs_lpGahlerDet_le x₁ x₂ y₁ y₂)
    _ ≤ 2 * ‖x₁‖ * ‖x₂‖ * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hy₁ hx) hy₂
          (lp_norm_nonneg y₂) (mul_nonneg hx zero_le_one)
    _ = 2 * ‖x₁‖ * ‖x₂‖ := by ring

/-- For Hölder conjugate exponents `p` and `q`, `lpGahlerSet p q x₁ x₂` is bounded above by
`2 * ‖x₁‖ * ‖x₂‖`. -/
theorem bddAbove_lpGahlerSet (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    BddAbove (lpGahlerSet p q x₁ x₂) :=
  ⟨2 * ‖x₁‖ * ‖x₂‖, fun _ ⟨_, _, hy₁, hy₂, hr⟩ ↦ hr ▸ lpGahlerDet_le_two_mul_norm hy₁ hy₂⟩

/-- Gähler's `2`-norm satisfies `‖x₁, x₂‖_p^G ≤ 2 ‖x₁‖ ‖x₂‖`. -/
theorem lpGahlerTwoNormFun_le_two_mul_norm (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q x₁ x₂ ≤ 2 * ‖x₁‖ * ‖x₂‖ :=
  csSup_le (nonempty_lpGahlerSet x₁ x₂) fun _ ⟨_, _, hy₁, hy₂, hr⟩ ↦
    hr ▸ lpGahlerDet_le_two_mul_norm hy₁ hy₂

/-- Gähler's `2`-norm coincides with the supremum of `|lpGahlerDet p q x₁ x₂ y₁ y₂|` over
`‖y₁‖ ≤ 1, ‖y₂‖ ≤ 1`. -/
theorem lpGahlerTwoNormFun_eq_sSup_abs (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q x₁ x₂ =
      sSup { r : ℝ | ∃ y₁ y₂ : Lp ℝ q (volume : Measure I),
        ‖y₁‖ ≤ 1 ∧ ‖y₂‖ ≤ 1 ∧ r = |lpGahlerDet p q x₁ x₂ y₁ y₂| } := by
  set Sabs : Set ℝ := { r : ℝ | ∃ y₁ y₂ : Lp ℝ q (volume : Measure I),
    ‖y₁‖ ≤ 1 ∧ ‖y₂‖ ≤ 1 ∧ r = |lpGahlerDet p q x₁ x₂ y₁ y₂| }
  have hsub : Sabs ⊆ lpGahlerSet p q x₁ x₂ := fun _ ⟨y₁, y₂, hy₁, hy₂, hr⟩ ↦
    hr ▸ abs_mem_lpGahlerSet ⟨y₁, y₂, hy₁, hy₂, rfl⟩
  have hne : Sabs.Nonempty := ⟨0, 0, 0, by simp [Lp.norm_zero], by simp [Lp.norm_zero], by simp⟩
  rw [lpGahlerTwoNormFun_def]
  refine le_antisymm ?_ (csSup_le_csSup (bddAbove_lpGahlerSet x₁ x₂) hne hsub)
  refine csSup_le (nonempty_lpGahlerSet x₁ x₂) fun _ ⟨y₁, y₂, hy₁, hy₂, hr⟩ ↦ ?_
  exact hr ▸ (le_abs_self _).trans (le_csSup ((bddAbove_lpGahlerSet x₁ x₂).mono hsub)
    ⟨y₁, y₂, hy₁, hy₂, rfl⟩)

/-- Absolute scalar homogeneity of Gähler's `2`-norm in its first argument:
`‖α • x₁, x₂‖_p^G = |α| ‖x₁, x₂‖_p^G`. -/
theorem lpGahlerTwoNormFun_smul_left (α : ℝ) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q (α • x₁) x₂ = |α| * lpGahlerTwoNormFun p q x₁ x₂ := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  have habs_pos : 0 < |α| := abs_pos.mpr hα
  refine le_antisymm ?_ ?_
  · rw [lpGahlerTwoNormFun_def]
    refine csSup_le (nonempty_lpGahlerSet (α • x₁) x₂) fun _ ⟨y₁, y₂, hy₁, hy₂, hr⟩ ↦ ?_
    rw [hr]
    calc lpGahlerDet p q (α • x₁) x₂ y₁ y₂
        ≤ |α| * |lpGahlerDet p q x₁ x₂ y₁ y₂| := by
          simpa only [lpGahlerDet_smul_left, abs_mul] using
            le_abs_self (lpGahlerDet p q (α • x₁) x₂ y₁ y₂)
      _ ≤ |α| * lpGahlerTwoNormFun p q x₁ x₂ := by
          gcongr
          exact le_csSup (bddAbove_lpGahlerSet x₁ x₂)
            (abs_mem_lpGahlerSet ⟨y₁, y₂, hy₁, hy₂, rfl⟩)
  · rw [← le_div_iff₀' habs_pos, lpGahlerTwoNormFun_def]
    refine csSup_le (nonempty_lpGahlerSet x₁ x₂) fun _ ⟨y₁, y₂, hy₁, hy₂, hr⟩ ↦ ?_
    have hmem : |α| * lpGahlerDet p q x₁ x₂ y₁ y₂ ∈ lpGahlerSet p q (α • x₁) x₂ := by
      rcases lt_or_gt_of_ne hα with hneg | hpos
      · exact ⟨y₂, y₁, hy₂, hy₁, by
          rw [lpGahlerDet_smul_left, lpGahlerDet_swap_right, abs_of_neg hneg]; ring⟩
      · exact ⟨y₁, y₂, hy₁, hy₂, by rw [lpGahlerDet_smul_left, abs_of_pos hpos]⟩
    exact hr ▸ (le_div_iff₀' habs_pos).mpr (le_csSup (bddAbove_lpGahlerSet (α • x₁) x₂) hmem)

/-- Triangle inequality for Gähler's `2`-norm in its first argument. -/
theorem lpGahlerTwoNormFun_add_left (x₁ x₁' x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q (x₁ + x₁') x₂ ≤
      lpGahlerTwoNormFun p q x₁ x₂ + lpGahlerTwoNormFun p q x₁' x₂ := by
  rw [lpGahlerTwoNormFun_def]
  refine csSup_le (nonempty_lpGahlerSet (x₁ + x₁') x₂) fun _ ⟨y₁, y₂, hy₁, hy₂, hr⟩ ↦ ?_
  rw [hr, lpGahlerDet_add_left]
  exact add_le_add (le_csSup (bddAbove_lpGahlerSet x₁ x₂) ⟨y₁, y₂, hy₁, hy₂, rfl⟩)
    (le_csSup (bddAbove_lpGahlerSet x₁' x₂) ⟨y₁, y₂, hy₁, hy₂, rfl⟩)

end HolderProperties

section DualBallBridge

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- For `1 ≤ p < ∞` with Hölder conjugate `q`, Gähler's `2`-norm on `Lp ℝ p (volume : Measure I)`
equals `NormedSpace.gahlerTwoNormFun`, the canonical dual-ball `2`-norm supremum over
`StrongDual ℝ (Lp ℝ p (volume : Measure I))`. -/
theorem lpGahlerTwoNormFun_eq_gahlerTwoNormFun (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNormFun p q x₁ x₂ = NormedSpace.gahlerTwoNormFun x₁ x₂ := by
  let e : Lp ℝ q (volume : Measure I) ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ p (volume : Measure I)) :=
    Lp.dualEquivOfHolderConjugate ℝ (volume : Measure I) q p hp
  have heval (y : Lp ℝ q (volume : Measure I)) (x : Lp ℝ p (volume : Measure I)) :
      e y x = ∫ u : I, x u * y u := by
    rw [Lp.dualEquivOfHolderConjugate_apply hp y x]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ mul_comm (y u) (x u))
  have hset : lpGahlerSet p q x₁ x₂ = NormedSpace.gahlerTwoNormSet x₁ x₂ := by
    ext r
    rw [mem_lpGahlerSet_iff, NormedSpace.mem_gahlerTwoNormSet_iff]
    constructor
    · rintro ⟨y₁, y₂, hy₁, hy₂, rfl⟩
      exact ⟨e y₁, e y₂, (e.norm_map y₁).trans_le hy₁, (e.norm_map y₂).trans_le hy₂, by
        simp only [lpGahlerDet_def, heval]⟩
    · rintro ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
      refine ⟨e.symm φ₁, e.symm φ₂, (e.symm.norm_map φ₁).trans_le hφ₁,
        (e.symm.norm_map φ₂).trans_le hφ₂, ?_⟩
      rw [lpGahlerDet_def, ← heval, ← heval, ← heval, ← heval,
        e.apply_symm_apply φ₁, e.apply_symm_apply φ₂]
  rw [lpGahlerTwoNormFun_def, NormedSpace.gahlerTwoNormFun_def, hset]

variable (p q) in
/-- Gähler's `2`-norm on `Lp ℝ p (volume : Measure I)` packaged as an `NNorm 2 _`, for
`1 ≤ p < ∞` with Hölder conjugate `q`. -/
def lpGahlerTwoNorm (hp : p ≠ ∞) : NNorm 2 (Lp ℝ p (volume : Measure I)) where
  two_le := le_refl 2
  toFun := fun x ↦ lpGahlerTwoNormFun p q (x 0) (x 1)
  eq_zero_iff' := fun x ↦ by
    rw [lpGahlerTwoNormFun_eq_gahlerTwoNormFun (q := q) hp (x 0) (x 1),
      ← NormedSpace.gahlerTwoNorm_apply (E := Lp ℝ p (volume : Measure I)) x]
    exact (NormedSpace.gahlerTwoNorm (Lp ℝ p (volume : Measure I))).apply_eq_zero_iff x
  map_perm' := fun x π ↦ by
    simp only [lpGahlerTwoNormFun_eq_gahlerTwoNormFun (q := q) hp,
      ← NormedSpace.gahlerTwoNorm_apply]
    exact (NormedSpace.gahlerTwoNorm (Lp ℝ p (volume : Measure I))).map_perm x π
  map_update_smul' := fun x i c ↦ by
    simp only [lpGahlerTwoNormFun_eq_gahlerTwoNormFun (q := q) hp,
      ← NormedSpace.gahlerTwoNorm_apply]
    exact (NormedSpace.gahlerTwoNorm (Lp ℝ p (volume : Measure I))).map_update_smul x i c
  map_update_add_le' := fun x i u v ↦ by
    simp only [lpGahlerTwoNormFun_eq_gahlerTwoNormFun (q := q) hp,
      ← NormedSpace.gahlerTwoNorm_apply]
    exact (NormedSpace.gahlerTwoNorm (Lp ℝ p (volume : Measure I))).map_update_add_le x i u v

@[simp, grind =]
theorem lpGahlerTwoNorm_apply (hp : p ≠ ∞) (x : Fin 2 → Lp ℝ p (volume : Measure I)) :
    lpGahlerTwoNorm p q hp x = lpGahlerTwoNormFun p q (x 0) (x 1) := by
  unfold lpGahlerTwoNorm; rfl

/-- Identification of `lpGahlerTwoNorm p q hp` with `NormedSpace.gahlerTwoNorm` on
`Lp ℝ p (volume : Measure I)`. -/
theorem lpGahlerTwoNorm_eq_gahlerTwoNorm (hp : p ≠ ∞) :
    lpGahlerTwoNorm p q hp = NormedSpace.gahlerTwoNorm (Lp ℝ p (volume : Measure I)) := by
  ext x
  rw [lpGahlerTwoNorm_apply, NormedSpace.gahlerTwoNorm_apply]
  exact lpGahlerTwoNormFun_eq_gahlerTwoNormFun hp (x 0) (x 1)

end DualBallBridge

end GahlerTwoNorm

end Papers.arxiv_2106_04394

end
