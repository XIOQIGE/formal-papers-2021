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

public import Papers.arxiv_2106_04394.GahlerTwoNorm

import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Gunawan's `2`-Norm on `L^p[0, 1]`

This module formalizes Gunawan's `2`-norm `‖x₁, x₂‖_p^H` on `Lp ℝ p (volume : Measure I)` for
`1 ≤ p < ∞` via the antisymmetric wedge kernel `lpWedge` in `L^p(I × I)`, establishing joint and
fiberwise integrability, the wedge norm representation `‖x₁, x₂‖_p^H = 2 ^ (-(1 / p)) ‖x₁ ∧ x₂‖`,
non-degeneracy, and the bundled `NNorm 2 (Lp ℝ p (volume : Measure I))` instance, following
Akshay S. Rane, *A note on the 2-dual space of `L^p[0, 1]`*, `arXiv:2106.04394v1`.

## Main declarations

* `Papers.arxiv_2106_04394.lpGunawanTwoNormFun`, `Papers.arxiv_2106_04394.lpWedge`,
  `Papers.arxiv_2106_04394.integrable_abs_sub_mul_rpow_prod`,
  `Papers.arxiv_2106_04394.integrable_abs_sub_mul_rpow_right`,
  `Papers.arxiv_2106_04394.integrable_integral_abs_sub_mul_rpow`,
  `Papers.arxiv_2106_04394.lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge`,
  `Papers.arxiv_2106_04394.lpGunawanTwoNormFun_eq_zero_iff`,
  `Papers.arxiv_2106_04394.lpGunawanTwoNorm`,
  `Papers.arxiv_2106_04394.lpGunawanTwoNorm_apply`:
  Gunawan's `2`-norm on `L^p[0, 1]`, joint and fiberwise integrability of the `2 × 2` determinant
  kernel, wedge-product `L^p(I × I)` norm representation, and bundled `NNorm` structure.

## Source correspondence

* Section 1 (`main.tex`, lines 170--172): Gunawan's `2`-norm `‖x₁, x₂‖_p^H`
  (`Papers.arxiv_2106_04394.lpGunawanTwoNormFun`,
  `Papers.arxiv_2106_04394.lpGunawanTwoNorm`).

## Formalization Notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_04394

/-! ### Gunawan's `2`-Norm on `L^p[0, 1]` -/

section GunawanTwoNorm

/-- Gunawan's `2`-norm `‖x₁, x₂‖_p^H` on `Lp ℝ p (volume : Measure I)`:
`((1 / 2) * ∫ u : I, ∫ v : I, |x₁ u * x₂ v - x₁ v * x₂ u| ^ p) ^ (1 / p)`. -/
def lpGunawanTwoNormFun (p : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) : ℝ :=
  ((1 / 2 : ℝ) * ∫ u : I, ∫ v : I, |x₁ u * x₂ v - x₁ v * x₂ u| ^ p.toReal) ^ (1 / p.toReal)

theorem lpGunawanTwoNormFun_def (p : ℝ≥0∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGunawanTwoNormFun p x₁ x₂ =
      ((1 / 2 : ℝ) * ∫ u : I, ∫ v : I, |x₁ u * x₂ v - x₁ v * x₂ u| ^ p.toReal) ^
        (1 / p.toReal) := by rfl

section UnconditionalGunawan

variable {p : ℝ≥0∞}

/-- Gunawan's `2`-norm is nonnegative. -/
theorem lpGunawanTwoNormFun_nonneg (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    0 ≤ lpGunawanTwoNormFun p x₁ x₂ := by
  rw [lpGunawanTwoNormFun_def]
  exact Real.rpow_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) _

/-- Gunawan's `2`-norm is symmetric under swapping `x₁` and `x₂`. -/
theorem lpGunawanTwoNormFun_swap (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGunawanTwoNormFun p x₂ x₁ = lpGunawanTwoNormFun p x₁ x₂ := by
  rw [lpGunawanTwoNormFun_def, lpGunawanTwoNormFun_def]
  have hpoint (u v : I) : |x₂ u * x₁ v - x₂ v * x₁ u| = |x₁ u * x₂ v - x₁ v * x₂ u| := by
    rw [mul_comm (x₂ u) (x₁ v), mul_comm (x₂ v) (x₁ u), abs_sub_comm]
  simp_rw [hpoint]

end UnconditionalGunawan

section WedgeProduct

private lemma memLp_prod_mul {p : ℝ≥0∞}
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    MemLp (fun z : I × I ↦ x₁ z.1 * x₂ z.2) p (volume : Measure (I × I)) := by
  rw [Measure.volume_eq_prod I I, memLp_iff]
  change eLpNorm (fun z : I × I ↦ x₁ z.1 • x₂ z.2) p
    ((volume : Measure I).prod (volume : Measure I)) < ∞
  rw [TauCeti.eLpNorm_prod_smul (Lp.aestronglyMeasurable x₁) (Lp.aestronglyMeasurable x₂)]
  exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top x₁) (Lp.eLpNorm_lt_top x₂)

private lemma memLp_wedge_raw {p : ℝ≥0∞}
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    MemLp (fun z : I × I ↦ x₁ z.1 * x₂ z.2 - x₁ z.2 * x₂ z.1) p (volume : Measure (I × I)) :=
  (memLp_prod_mul x₁ x₂).sub (by simpa only [mul_comm] using memLp_prod_mul x₂ x₁)

private lemma ae_prod_fst {f g : I → ℝ} (h : f =ᵐ[volume] g) :
    (fun z : I × I ↦ f z.1) =ᵐ[volume] fun z : I × I ↦ g z.1 := by
  rw [Measure.volume_eq_prod I I]; exact Measure.quasiMeasurePreserving_fst.ae_eq_comp h

private lemma ae_prod_snd {f g : I → ℝ} (h : f =ᵐ[volume] g) :
    (fun z : I × I ↦ f z.2) =ᵐ[volume] fun z : I × I ↦ g z.2 := by
  rw [Measure.volume_eq_prod I I]; exact Measure.quasiMeasurePreserving_snd.ae_eq_comp h

section FiniteExponent

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Joint integrability on `(I × I, volume)` of the `p`-th power of the `2 × 2` determinant kernel
`|x₁ u * x₂ v - x₁ v * x₂ u| ^ p.toReal` for `1 ≤ p < ∞`. -/
theorem integrable_abs_sub_mul_rpow_prod (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    Integrable (fun z : I × I ↦ |x₁ z.1 * x₂ z.2 - x₁ z.2 * x₂ z.1| ^ p.toReal)
      (volume : Measure (I × I)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  simpa only [Real.norm_eq_abs] using (memLp_wedge_raw x₁ x₂).integrable_norm_rpow hp0 hp

/-- Fiberwise integrability on `(I, volume)` of `v ↦ |x₁ u * x₂ v - x₁ v * x₂ u| ^ p.toReal` for
every `u : I` and `1 ≤ p < ∞`. -/
theorem integrable_abs_sub_mul_rpow_right (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) (u : I) :
    Integrable (fun v : I ↦ |x₁ u * x₂ v - x₁ v * x₂ u| ^ p.toReal) volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hmem : MemLp (fun v : I ↦ x₁ u * x₂ v - x₁ v * x₂ u) p volume :=
    ((Lp.memLp x₂).const_mul (x₁ u)).sub ((Lp.memLp x₁).mul_const (x₂ u))
  simpa only [Real.norm_eq_abs] using hmem.integrable_norm_rpow hp0 hp

/-- Integrability of the outer fiber integral `u ↦ ∫ v : I, |x₁ u * x₂ v - x₁ v * x₂ u| ^ p.toReal`
on `(I, volume)` for `1 ≤ p < ∞`. -/
theorem integrable_integral_abs_sub_mul_rpow (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    Integrable (fun u : I ↦ ∫ v : I, |x₁ u * x₂ v - x₁ v * x₂ u| ^ p.toReal) volume := by
  have hint := integrable_abs_sub_mul_rpow_prod hp x₁ x₂
  rw [Measure.volume_eq_prod I I] at hint
  exact hint.integral_prod_left

/-- Membership in `L^p(I × I)` of the `2 × 2` determinant kernel
`(u, v) ↦ x₁ u * x₂ v - x₁ v * x₂ u` for `1 ≤ p < ∞`. -/
theorem memLp_lpWedge_fun (hp : p ≠ ∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    MemLp (fun z : I × I ↦ x₁ z.1 * x₂ z.2 - x₁ z.2 * x₂ z.1) p (volume : Measure (I × I)) :=
  (integrable_norm_rpow_iff (memLp_wedge_raw x₁ x₂).aestronglyMeasurable
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp).mp
    (by simpa only [Real.norm_eq_abs] using integrable_abs_sub_mul_rpow_prod hp x₁ x₂)

variable (p) in
/-- The antisymmetric wedge element in `Lp ℝ p (volume : Measure (I × I))` representing
`(u, v) ↦ x₁ u * x₂ v - x₁ v * x₂ u` for `1 ≤ p < ∞`. -/
def lpWedge (hp : p ≠ ∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    Lp ℝ p (volume : Measure (I × I)) :=
  (memLp_lpWedge_fun hp x₁ x₂).toLp (fun z : I × I ↦ x₁ z.1 * x₂ z.2 - x₁ z.2 * x₂ z.1)

/-- Almost-everywhere evaluation of `lpWedge` on `I × I`. -/
theorem coeFn_lpWedge (hp : p ≠ ∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    (lpWedge p hp x₁ x₂ : I × I → ℝ) =ᵐ[volume]
      fun z : I × I ↦ x₁ z.1 * x₂ z.2 - x₁ z.2 * x₂ z.1 :=
  (memLp_lpWedge_fun hp x₁ x₂).coeFn_toLp

@[simp, grind =]
theorem lpWedge_self (hp : p ≠ ∞) (x : Lp ℝ p (volume : Measure I)) :
    lpWedge p hp x x = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpWedge hp x x,
    Lp.coeFn_zero ℝ p (volume : Measure (I × I))] with z hz h0
  rw [hz, h0, Pi.zero_apply]; ring

/-- Swapping `x₁` and `x₂` negates `lpWedge p hp x₁ x₂`. -/
theorem lpWedge_swap (hp : p ≠ ∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpWedge p hp x₂ x₁ = -lpWedge p hp x₁ x₂ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpWedge hp x₂ x₁, Lp.coeFn_neg (lpWedge p hp x₁ x₂),
    coeFn_lpWedge hp x₁ x₂] with z hz₁ hneg hz₂
  rw [hz₁, hneg, Pi.neg_apply, hz₂]; ring

/-- Scalar homogeneity of `lpWedge` in its first argument. -/
theorem lpWedge_smul_left (hp : p ≠ ∞) (α : ℝ) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpWedge p hp (α • x₁) x₂ = α • lpWedge p hp x₁ x₂ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpWedge hp (α • x₁) x₂,
    ae_prod_fst (Lp.coeFn_smul α x₁), ae_prod_snd (Lp.coeFn_smul α x₁),
    Lp.coeFn_smul α (lpWedge p hp x₁ x₂), coeFn_lpWedge hp x₁ x₂] with z hz₁ hs₁ hs₂ hsmul hz₂
  rw [hz₁, hs₁, hs₂, hsmul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hz₂,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

@[simp, grind =]
theorem lpWedge_zero_left (hp : p ≠ ∞) (x₂ : Lp ℝ p (volume : Measure I)) :
    lpWedge p hp 0 x₂ = 0 := by
  simpa using lpWedge_smul_left hp 0 0 x₂

@[simp, grind =]
theorem lpWedge_zero_right (hp : p ≠ ∞) (x₁ : Lp ℝ p (volume : Measure I)) :
    lpWedge p hp x₁ 0 = 0 := by
  rw [lpWedge_swap, lpWedge_zero_left, neg_zero]

/-- Additivity of `lpWedge` in its first argument. -/
theorem lpWedge_add_left (hp : p ≠ ∞) (x₁ x₁' x₂ : Lp ℝ p (volume : Measure I)) :
    lpWedge p hp (x₁ + x₁') x₂ = lpWedge p hp x₁ x₂ + lpWedge p hp x₁' x₂ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpWedge hp (x₁ + x₁') x₂,
    ae_prod_fst (Lp.coeFn_add x₁ x₁'), ae_prod_snd (Lp.coeFn_add x₁ x₁'),
    Lp.coeFn_add (lpWedge p hp x₁ x₂) (lpWedge p hp x₁' x₂),
    coeFn_lpWedge hp x₁ x₂, coeFn_lpWedge hp x₁' x₂] with z hz ha₁ ha₂ hadd hz₁ hz₂
  rw [hz, ha₁, ha₂, hadd, Pi.add_apply, Pi.add_apply, Pi.add_apply, hz₁, hz₂]; ring

/-- Adding a scalar multiple of `x₁` to `x₂` leaves `lpWedge` invariant. -/
theorem lpWedge_add_smul_right (hp : p ≠ ∞) (c : ℝ) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpWedge p hp x₁ (x₂ + c • x₁) = lpWedge p hp x₁ x₂ := by
  rw [lpWedge_swap, lpWedge_add_left, lpWedge_smul_left, lpWedge_self, smul_zero, add_zero,
    lpWedge_swap, neg_neg]

/-- Norm bound `‖lpWedge p hp x₁ x₂‖ ≤ 2 * ‖x₁‖ * ‖x₂‖` on `L^p(I × I)`. -/
theorem norm_lpWedge_le_two_mul_norm (hp : p ≠ ∞) (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    ‖lpWedge p hp x₁ x₂‖ ≤ 2 * ‖x₁‖ * ‖x₂‖ := by
  have h1 := memLp_prod_mul x₁ x₂
  have h2 : MemLp (fun z : I × I ↦ x₁ z.2 * x₂ z.1) p (volume : Measure (I × I)) := by
    simpa only [mul_comm] using memLp_prod_mul x₂ x₁
  have heq : lpWedge p hp x₁ x₂ = h1.toLp _ - h2.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_lpWedge hp x₁ x₂, Lp.coeFn_sub (h1.toLp _) (h2.toLp _),
      h1.coeFn_toLp, h2.coeFn_toLp] with z hw hsub ha hb
    rw [hw, hsub, Pi.sub_apply, ha, hb]
  have hn1 : ‖h1.toLp _‖ = ‖x₁‖ * ‖x₂‖ := by
    rw [Lp.norm_toLp, Measure.volume_eq_prod I I]
    change (eLpNorm (fun z : I × I ↦ x₁ z.1 • x₂ z.2) p
      ((volume : Measure I).prod (volume : Measure I))).toReal = ‖x₁‖ * ‖x₂‖
    rw [TauCeti.eLpNorm_prod_smul (Lp.aestronglyMeasurable x₁) (Lp.aestronglyMeasurable x₂),
      ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def]
  have hn2 : ‖h2.toLp _‖ = ‖x₁‖ * ‖x₂‖ := by
    rw [Lp.norm_toLp]
    have hcongr : eLpNorm (fun z : I × I ↦ x₁ z.2 * x₂ z.1) p (volume : Measure (I × I)) =
        eLpNorm (fun z : I × I ↦ x₂ z.1 • x₁ z.2) p
          ((volume : Measure I).prod (volume : Measure I)) := by
      rw [Measure.volume_eq_prod I I]; simp_rw [smul_eq_mul, mul_comm (x₁ _)]
    rw [hcongr, TauCeti.eLpNorm_prod_smul (Lp.aestronglyMeasurable x₂) (Lp.aestronglyMeasurable x₁),
      ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def, mul_comm]
  calc ‖lpWedge p hp x₁ x₂‖
      ≤ ‖h1.toLp _‖ + ‖h2.toLp _‖ := heq ▸ norm_sub_le _ _
    _ = 2 * ‖x₁‖ * ‖x₂‖ := by rw [hn1, hn2]; ring

/-- Fundamental norm representation of Gunawan's `2`-norm in terms of `lpWedge`:
`‖x₁, x₂‖_p^H = 2 ^ (-(1 / p)) * ‖lpWedge p hp x₁ x₂‖`. -/
theorem lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGunawanTwoNormFun p x₁ x₂ =
      (2 : ℝ) ^ (-(1 / p.toReal)) * ‖lpWedge p hp x₁ x₂‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hint_prod := integrable_abs_sub_mul_rpow_prod hp x₁ x₂
  rw [Measure.volume_eq_prod I I] at hint_prod
  have hint_eq : (∫ u : I, ∫ v : I, |x₁ u * x₂ v - x₁ v * x₂ u| ^ p.toReal) =
      ‖lpWedge p hp x₁ x₂‖ ^ p.toReal := by
    rw [← integral_prod _ hint_prod, ← Measure.volume_eq_prod I I,
      ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (lpWedge p hp x₁ x₂)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpWedge hp x₁ x₂] with z hz; rw [hz, Real.norm_eq_abs]
  have hhalf : (1 / 2 : ℝ) ^ (1 / p.toReal) = (2 : ℝ) ^ (-(1 / p.toReal)) := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  rw [lpGunawanTwoNormFun_def, hint_eq,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _), hhalf,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpr.ne', Real.rpow_one]

/-- Equivalent norm identity `‖lpWedge p hp x₁ x₂‖ = 2 ^ (1 / p) * lpGunawanTwoNormFun p x₁ x₂`. -/
theorem norm_lpWedge_eq_two_rpow_mul_lpGunawanTwoNormFun (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    ‖lpWedge p hp x₁ x₂‖ = (2 : ℝ) ^ (1 / p.toReal) * lpGunawanTwoNormFun p x₁ x₂ := by
  rw [lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge hp x₁ x₂, ← mul_assoc,
    ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Absolute scalar homogeneity of Gunawan's `2`-norm in its first argument. -/
theorem lpGunawanTwoNormFun_smul_left (hp : p ≠ ∞) (α : ℝ)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGunawanTwoNormFun p (α • x₁) x₂ = |α| * lpGunawanTwoNormFun p x₁ x₂ := by
  rw [lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge hp (α • x₁) x₂,
    lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge hp x₁ x₂,
    lpWedge_smul_left, norm_smul, Real.norm_eq_abs]; ring

/-- Triangle inequality for Gunawan's `2`-norm in its first argument. -/
theorem lpGunawanTwoNormFun_add_left (hp : p ≠ ∞)
    (x₁ x₁' x₂ : Lp ℝ p (volume : Measure I)) :
    lpGunawanTwoNormFun p (x₁ + x₁') x₂ ≤
      lpGunawanTwoNormFun p x₁ x₂ + lpGunawanTwoNormFun p x₁' x₂ := by
  rw [lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge hp (x₁ + x₁') x₂,
    lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge hp x₁ x₂,
    lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge hp x₁' x₂, ← mul_add, lpWedge_add_left]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg zero_le_two _)

@[simp, grind =]
theorem lpGunawanTwoNormFun_self (hp : p ≠ ∞) (x : Lp ℝ p (volume : Measure I)) :
    lpGunawanTwoNormFun p x x = 0 := by
  rw [lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge hp x x, lpWedge_self, norm_zero, mul_zero]

@[simp, grind =]
theorem lpGunawanTwoNormFun_zero_left (hp : p ≠ ∞) (x₂ : Lp ℝ p (volume : Measure I)) :
    lpGunawanTwoNormFun p 0 x₂ = 0 := by
  rw [lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge hp 0 x₂, lpWedge_zero_left,
    norm_zero, mul_zero]

@[simp, grind =]
theorem lpGunawanTwoNormFun_zero_right (hp : p ≠ ∞) (x₁ : Lp ℝ p (volume : Measure I)) :
    lpGunawanTwoNormFun p x₁ 0 = 0 := by
  rw [lpGunawanTwoNormFun_swap, lpGunawanTwoNormFun_zero_left hp]

/-- Non-degeneracy of Gunawan's `2`-norm for `1 ≤ p < ∞`: `‖x₁, x₂‖_p^H = 0` if and only if
`x₁` and `x₂` are linearly dependent over `ℝ`. -/
theorem lpGunawanTwoNormFun_eq_zero_iff (hp : p ≠ ∞)
    (x₁ x₂ : Lp ℝ p (volume : Measure I)) :
    lpGunawanTwoNormFun p x₁ x₂ = 0 ↔ ¬ LinearIndependent ℝ ![x₁, x₂] := by
  have hc : (2 : ℝ) ^ (-(1 / p.toReal)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  rw [lpGunawanTwoNormFun_eq_two_rpow_mul_norm_lpWedge hp x₁ x₂, mul_eq_zero,
    or_iff_right hc, norm_eq_zero]
  constructor
  · intro hw
    rcases eq_or_ne x₁ 0 with rfl | hx₁
    · exact fun hli ↦ hli.ne_zero (0 : Fin 2) rfl
    · rw [LinearIndependent.pair_iff' hx₁]; push Not
      have hae_prod : ∀ᵐ z ∂(volume : Measure (I × I)),
          x₁ z.1 * x₂ z.2 - x₁ z.2 * x₂ z.1 = 0 := by
        filter_upwards [coeFn_lpWedge hp x₁ x₂, Lp.eq_zero_iff_ae_eq_zero.mp hw] with z hz h0
        exact hz.symm.trans h0
      rw [Measure.volume_eq_prod I I] at hae_prod
      have hae_iter := Measure.ae_ae_of_ae_prod hae_prod
      obtain ⟨u₀, hu₀, hv_ae⟩ : ∃ u₀ : I, x₁ u₀ ≠ 0 ∧ ∀ᵐ v ∂(volume : Measure I),
          x₁ u₀ * x₂ v - x₁ v * x₂ u₀ = 0 := by
        by_contra h; apply hx₁; rw [Lp.eq_zero_iff_ae_eq_zero]
        filter_upwards [hae_iter] with u hvu; by_contra hu; exact h ⟨u, hu, hvu⟩
      refine ⟨x₂ u₀ / x₁ u₀, Lp.ext ?_⟩
      filter_upwards [Lp.coeFn_smul (x₂ u₀ / x₁ u₀) x₁, hv_ae] with v hsmul hv
      rw [hsmul, Pi.smul_apply, smul_eq_mul, mul_comm, ← mul_div_assoc,
        ← sub_eq_zero.mp hv, mul_div_cancel_left₀ (x₂ v) hu₀]
  · intro hdep
    rcases eq_or_ne x₁ 0 with rfl | hx₁
    · exact lpWedge_zero_left hp x₂
    · rw [LinearIndependent.pair_iff' hx₁] at hdep; push Not at hdep
      obtain ⟨a, rfl⟩ := hdep
      rw [lpWedge_swap, lpWedge_smul_left, lpWedge_self, smul_zero, neg_zero]

variable (p) in
/-- Gunawan's `2`-norm on `Lp ℝ p (volume : Measure I)` packaged as an `NNorm 2 _`, for
`1 ≤ p < ∞`. -/
def lpGunawanTwoNorm (hp : p ≠ ∞) : NNorm 2 (Lp ℝ p (volume : Measure I)) :=
  NNorm.ofHeadLast (le_refl 2) (fun x ↦ lpGunawanTwoNormFun p (x 0) (x 1))
    (fun x ↦ by
      have hcons : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
      rw [lpGunawanTwoNormFun_eq_zero_iff hp (x 0) (x 1), hcons])
    (fun x π ↦ by
      rcases Fin.eq_zero_or_eq_succ (π 0) with h0 | ⟨j, hj⟩
      · rcases Fin.eq_zero_or_eq_succ (π 1) with h1 | ⟨k, hk⟩
        · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
        · fin_cases k; simp [h0, hk]
      · fin_cases j; rcases Fin.eq_zero_or_eq_succ (π 1) with h1 | ⟨k, hk⟩
        · simp [hj, h1, lpGunawanTwoNormFun_swap]
        · fin_cases k; exact absurd (π.injective (hk.trans hj.symm)) (by decide))
    (fun x c ↦ by
      have h0 :
          (Function.update x ⟨2 - 1, by omega⟩ (c • x ⟨2 - 1, by omega⟩)) 0 = x 0 := by
        simp [Function.update_of_ne]
      have h1 :
          (Function.update x ⟨2 - 1, by omega⟩ (c • x ⟨2 - 1, by omega⟩)) 1 = c • x 1 := by
        simp [show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl]
      rw [h0, h1, lpGunawanTwoNormFun_swap, lpGunawanTwoNormFun_smul_left hp,
        lpGunawanTwoNormFun_swap])
    (fun x y μ ↦ by
      rw [show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
        show (1 : Fin 2) = ⟨0 + 1, by omega⟩ from rfl, nnormCons_zero, nnormCons_succ_mk,
        nnormCons_zero, nnormCons_succ_mk, nnormCons_zero, nnormCons_succ_mk]
      exact lpGunawanTwoNormFun_add_left hp x y (μ 0))

@[simp, grind =]
theorem lpGunawanTwoNorm_apply (hp : p ≠ ∞) (x : Fin 2 → Lp ℝ p (volume : Measure I)) :
    lpGunawanTwoNorm p hp x = lpGunawanTwoNormFun p (x 0) (x 1) := by
  unfold lpGunawanTwoNorm
  exact NNorm.ofHeadLast_apply _ _ _ _ _ _ x

end FiniteExponent

end WedgeProduct

end GunawanTwoNorm

end Papers.arxiv_2106_04394

end
