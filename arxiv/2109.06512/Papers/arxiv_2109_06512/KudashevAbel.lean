module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. I. Suleimanov, A. M. Shavlukov,
   "Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries
   equation", arXiv:2109.06512 (v1), https://arxiv.org/abs/2109.06512, DOI:
   https://doi.org/10.13108/2021-13-2-99. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kudashev ODE, Abel Reduction, and Algebraic First-Integral Structure

This module formalizes Section 2 of B. I. Suleimanov and A. M. Shavlukov, *Integrable Abel
equation and asymptotics of symmetry solutions of Korteweg-de Vries equation*
(`arXiv:2109.06512v1`):

1. **Fold reduction, Kudashev ODE, Abel ODE, and general dilation equation**:
   - The cubic fold equation `IsFoldSol` (`u^3 - t u + x = 0`) and its self-similar reduction
     `IsReducedFoldSol` (`v(z)^3 - v(z) + z = 0`) under `u(t, x) = √t v(x t^(-3/2))`
     (`isFoldSol_sqrt_mul_iff`), together with the fast phase `fastPhase` and Kudashev phase
     variable `kudashevPhaseR`.
   - Kudashev's first-order ODE `IsKudashevODESol` and the equivalent Abel equation of the second
     kind `IsAbelODESol` (`IsAbelODESolℂ` over `ℂ`), proved equivalent under local mutual
     inversion (`isKudashevODESol_iff_isAbelODESol_of_inverse`).
   - The extended ODE `IsGenKudashevODESol` (`IsGenKudashevODESolℂ` over `ℂ`): reduction to
     `r' = r / (3 x)` at `t = 0` (`genKudashevODE_t_zero`,
     `isGenKudashevODESol_zero_const_mul_cbrt`,
     `exists_const_mul_cbrt_of_isGenKudashevODESol_zero`) and dilatation equivalence for `t > 0`
     (`isGenKudashevODESol_dilatation_pos`) and `t ≠ 0` over `ℂ`
     (`isGenKudashevODESolℂ_dilatation`).
2. **Exact hypergeometric first-integral coefficients**:
   - Polynomials and radical functions `coeffA1`–`coeffA11`, `branchSqrt`, `coeffB1`–`coeffB9`,
     `coeffC1`, `coeffC2`, and the hypergeometric quotient `suleimanovFirstIntegral` (alongside the
     verbatim printed form `suleimanovFirstIntegralPrinted` with `a₃(R, 0)` in `b₆` and the
     trailing term of `b₇`).
3. **Algebraic core, positivity on `1 / 3 < R ^ 2`, and Riccati polynomial identity**:
   - Rational reduction of `coeffC1` to `coreCNum / coreCDen`, the conjugate norm identity
     `coeffB2_mul_neg`, and positivity/nonvanishing results for `1 / 3 < R ^ 2`
     (`coeffB2_ne_zero_of_real`, `coreCDen_im_pos_of_real`, `coeffC1_re_pos_of_real`,
     `coreB0_ne_zero_of_real`, `coeffC2_re_pos_of_real`).
   - Exact operator alignment (`suleimanovBDen_eq_two_mul_suleimanovBNum`, `coreCNum_mul_den_eq`,
     `suleimanovANum_mul_coreB0_eq`), the Pfaff conjugation polynomial identity
     `coreA0_pfaff_poly`, and the exact Riccati differential polynomial identity
     `riccati_poly_identity` under standard Lean axioms.

## Main declarations

* `IsFoldSol`, `IsReducedFoldSol`, `isFoldSol_sqrt_mul_iff`, `fastPhase`, `kudashevPhaseR`.
* `kudashevNum`, `kudashevDen`, `abelRHS`, `kudashevDen_eq_abelRHS`, `IsKudashevODESol`,
  `IsAbelODESol`, `IsAbelODESolℂ`, `isKudashevODESol_iff_isAbelODESol_of_inverse`.
* `genKudashevNum`, `genKudashevDen`, `IsGenKudashevODESol`, `IsGenKudashevODESolℂ`,
  `genKudashevODE_t_zero`, `isGenKudashevODESol_zero_const_mul_cbrt`,
  `exists_const_mul_cbrt_of_isGenKudashevODESol_zero`, `isGenKudashevODESol_dilatation_pos`,
  `isGenKudashevODESolℂ_dilatation`.
* `coeffA1`–`coeffA11`, `branchSqrt`, `coeffB1`–`coeffB9`, `coeffC1`, `coeffC2`,
  `suleimanovNumWith`, `suleimanovDenWith`, `suleimanovFirstIntegral`,
  `suleimanovFirstIntegralPrinted`.
* `coreCNum`, `coreCDen`, `coreA0`, `coreB0`, `coeffB2_mul_neg`,
  `coeffC1_eq_coreCNum_div_coreCDen`, `three_mul_pow_four_sub_sq_pos`,
  `coeffC1_mem_slitPlane_of_real`, `coeffC2_norm_identity`, `coeffC2_re_pos_of_real`,
  `suleimanovBDen_eq_two_mul_suleimanovBNum`, `coreCNum_mul_den_eq`,
  `suleimanovANum_mul_coreB0_eq`, `coreA0_pfaff_poly`, `riccati_poly_identity`.

## Source correspondence

* `main.tex` (Section 2, `arXiv:2109.06512v1`):
  - Eq. (2.1), Eq. (2.4): `IsFoldSol`, `IsReducedFoldSol`, `isFoldSol_sqrt_mul_iff`.
  - Eq. (2.2), `R(z)`: `fastPhase`, `kudashevPhaseR`.
  - Eq. (2.5), Eq. (2.6): `IsKudashevODESol`, `IsAbelODESol`,
    `isKudashevODESol_iff_isAbelODESol_of_inverse`.
  - Eq. (2.7), Remark 2.1: `IsGenKudashevODESol`, `genKudashevODE_t_zero`,
    `isGenKudashevODESol_zero_const_mul_cbrt`, `exists_const_mul_cbrt_of_isGenKudashevODESol_zero`,
    `isGenKudashevODESol_dilatation_pos`, `isGenKudashevODESolℂ_dilatation`.
  - Formulae for `a₁`–`a₁₁`, `b₁`–`b₉`, `c₁`, `c₂`, `I`: `coeffA1`–`coeffC2`,
    `suleimanovFirstIntegral`, `suleimanovFirstIntegralPrinted`.

## Formalization notes

In the printed formulas for `b₆` and `b₇`, `a₃` is written without its second argument `z` in
`b₆(R)` and in the last term of `b₇(R, z)`; both `suleimanovFirstIntegral` (using `coeffA3 R z`)
and `suleimanovFirstIntegralPrinted` (using `coeffA3 R 0`) are recorded.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_06512

open scoped Topology

/-! ### 1. Fold Equation, Kudashev ODE, Abel ODE, and Dilations -/

/-- A function `u : ℝ → ℝ → ℝ` solves the cubic fold equation `u(t, x)^3 - t * u(t, x) + x = 0`
on `U : Set (ℝ × ℝ)`. -/
def IsFoldSol (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, u p.1 p.2 ^ 3 - p.1 * u p.1 p.2 + p.2 = 0

lemma IsFoldSol_def (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsFoldSol u U ↔ ∀ p ∈ U, u p.1 p.2 ^ 3 - p.1 * u p.1 p.2 + p.2 = 0 := by rfl

/-- A function `v : ℝ → ℝ` solves the reduced cubic fold equation `v(z)^3 - v(z) + z = 0` on
`V : Set ℝ`. -/
def IsReducedFoldSol (v : ℝ → ℝ) (V : Set ℝ) : Prop :=
  ∀ z ∈ V, v z ^ 3 - v z + z = 0

lemma IsReducedFoldSol_def (v : ℝ → ℝ) (V : Set ℝ) :
    IsReducedFoldSol v V ↔ ∀ z ∈ V, v z ^ 3 - v z + z = 0 := by rfl

/-- Pointwise equivalence between the cubic fold equation at `u = √t * y` (`t > 0`) and the
reduced cubic equation at `z = x * t ^ (-3 / 2 : ℝ)`. -/
lemma fold_sqrt_mul_eq_zero_iff {t x y : ℝ} (ht : 0 < t) :
    (Real.sqrt t * y) ^ 3 - t * (Real.sqrt t * y) + x = 0 ↔
      y ^ 3 - y + x * t ^ (-3 / 2 : ℝ) = 0 := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs_sq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hrpow : t ^ (-3 / 2 : ℝ) = (t * Real.sqrt t)⁻¹ := by
    have h1 : (-3 / 2 : ℝ) = -((1 / 2 : ℝ) * (3 : ℕ)) := by ring
    rw [h1, Real.rpow_neg ht.le, Real.rpow_mul ht.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    congr 1
    calc
      (Real.sqrt t) ^ 3 = (Real.sqrt t) ^ 2 * Real.sqrt t := by ring
      _ = t * Real.sqrt t := by rw [hs_sq]
  have hts_ne : t * Real.sqrt t ≠ 0 := mul_ne_zero ht.ne' hs_pos.ne'
  have hid : (Real.sqrt t * y) ^ 3 - t * (Real.sqrt t * y) + x =
      (t * Real.sqrt t) * (y ^ 3 - y + x * t ^ (-3 / 2 : ℝ)) := by
    rw [hrpow]
    calc
      (Real.sqrt t * y) ^ 3 - t * (Real.sqrt t * y) + x
          = ((Real.sqrt t) ^ 2 * Real.sqrt t) * y ^ 3 - t * Real.sqrt t * y + x := by ring
      _ = (t * Real.sqrt t) * y ^ 3 - (t * Real.sqrt t) * y +
            (t * Real.sqrt t) * (x * (t * Real.sqrt t)⁻¹) := by
          rw [hs_sq, mul_left_comm, mul_inv_cancel₀ hts_ne, mul_one]
      _ = (t * Real.sqrt t) * (y ^ 3 - y + x * (t * Real.sqrt t)⁻¹) := by ring
  rw [hid, mul_eq_zero, or_iff_right hts_ne]

/-- For `t > 0`, `u(t, x) = √t * v(x * t ^ (-3 / 2 : ℝ))` solves the cubic fold equation on `U`
if and only if `v` solves the reduced cubic fold equation on the image of `U` under
`(t, x) ↦ x * t ^ (-3 / 2 : ℝ)`. -/
theorem isFoldSol_sqrt_mul_iff {v : ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : ∀ p ∈ U, 0 < p.1) :
    IsFoldSol (fun t x ↦ Real.sqrt t * v (x * t ^ (-3 / 2 : ℝ))) U ↔
      IsReducedFoldSol v ((fun p : ℝ × ℝ ↦ p.2 * p.1 ^ (-3 / 2 : ℝ)) '' U) := by
  constructor
  · rintro h z ⟨p, hp, rfl⟩; exact (fold_sqrt_mul_eq_zero_iff (hU p hp)).mp (h p hp)
  · intro h p hp; exact (fold_sqrt_mul_eq_zero_iff (hU p hp)).mpr (h _ ⟨p, hp, rfl⟩)

/-- The asymptotic fast phase `Φ(t, x) = t ^ (7 / 4) * f(x * t ^ (-3 / 2)) + f₀(x * t ^ (-3 / 2))`
in the oscillation zone. -/
def fastPhase (f f₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  t ^ (7 / 4 : ℝ) * f (x * t ^ (-3 / 2 : ℝ)) + f₀ (x * t ^ (-3 / 2 : ℝ))

lemma fastPhase_def (f f₀ : ℝ → ℝ) (t x : ℝ) :
    fastPhase f f₀ t x =
      t ^ (7 / 4 : ℝ) * f (x * t ^ (-3 / 2 : ℝ)) + f₀ (x * t ^ (-3 / 2 : ℝ)) := by rfl

/-- Kudashev's dependent variable `R(z) = 7 f(z) / (4 f'(z)) - 3 z / 2` associated with the
leading phase profile `f`. -/
def kudashevPhaseR (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  7 * f z / (4 * deriv f z) - 3 * z / 2

lemma kudashevPhaseR_def (f : ℝ → ℝ) (z : ℝ) :
    kudashevPhaseR f z = 7 * f z / (4 * deriv f z) - 3 * z / 2 := by rfl

/-- Numerator `486 R^4 - 171 R^2 + 9 z R + 5` of Kudashev's ODE (equivalently, the coefficient of
`z'(R)` in the Abel equation). -/
def kudashevNum {K : Type*} [CommRing K] (R z : K) : K :=
  486 * R ^ 4 - 171 * R ^ 2 + 9 * z * R + 5

lemma kudashevNum_def {K : Type*} [CommRing K] (R z : K) :
    kudashevNum R z = 486 * R ^ 4 - 171 * R ^ 2 + 9 * z * R + 5 := by rfl

/-- Factored denominator `9 (54 R^3 - 9 R + z) (2 R + 3 z)` of Kudashev's ODE. -/
def kudashevDen {K : Type*} [CommRing K] (R z : K) : K :=
  9 * (54 * R ^ 3 - 9 * R + z) * (2 * R + 3 * z)

lemma kudashevDen_def {K : Type*} [CommRing K] (R z : K) :
    kudashevDen R z = 9 * (54 * R ^ 3 - 9 * R + z) * (2 * R + 3 * z) := by rfl

/-- Expanded right-hand side `972 R^4 - 162 R^2 + (1458 R^3 - 225 R) z + 27 z^2` of the Abel
equation of the second kind. -/
def abelRHS {K : Type*} [CommRing K] (R z : K) : K :=
  972 * R ^ 4 - 162 * R ^ 2 + (1458 * R ^ 3 - 225 * R) * z + 27 * z ^ 2

lemma abelRHS_def {K : Type*} [CommRing K] (R z : K) :
    abelRHS R z = 972 * R ^ 4 - 162 * R ^ 2 + (1458 * R ^ 3 - 225 * R) * z + 27 * z ^ 2 := by rfl

/-- The factored denominator of Kudashev's ODE equals the expanded right-hand side of the Abel
equation over any commutative ring. -/
theorem kudashevDen_eq_abelRHS {K : Type*} [CommRing K] (R z : K) :
    kudashevDen R z = abelRHS R z := by
  rw [kudashevDen_def, abelRHS_def]; ring

/-- A function `R : ℝ → ℝ` solves Kudashev's ODE on an open set `U : Set ℝ`. -/
def IsKudashevODESol (R : ℝ → ℝ) (U : Set ℝ) : Prop :=
  IsOpen U ∧ ∀ z ∈ U,
    HasDerivAt R (kudashevNum (R z) z / kudashevDen (R z) z) z ∧ kudashevDen (R z) z ≠ 0

lemma IsKudashevODESol_def (R : ℝ → ℝ) (U : Set ℝ) :
    IsKudashevODESol R U ↔
      IsOpen U ∧ ∀ z ∈ U,
        HasDerivAt R (kudashevNum (R z) z / kudashevDen (R z) z) z ∧
          kudashevDen (R z) z ≠ 0 := by rfl

/-- Complex-analytic version of Kudashev's ODE on an open set `U : Set ℂ`. -/
def IsKudashevODESolℂ (R : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ ∀ z ∈ U,
    HasDerivAt R (kudashevNum (R z) z / kudashevDen (R z) z) z ∧ kudashevDen (R z) z ≠ 0

lemma IsKudashevODESolℂ_def (R : ℂ → ℂ) (U : Set ℂ) :
    IsKudashevODESolℂ R U ↔
      IsOpen U ∧ ∀ z ∈ U,
        HasDerivAt R (kudashevNum (R z) z / kudashevDen (R z) z) z ∧
          kudashevDen (R z) z ≠ 0 := by rfl

/-- A function `z : ℝ → ℝ` solves the Abel equation of the second kind on `U : Set ℝ`. -/
def IsAbelODESol (z : ℝ → ℝ) (U : Set ℝ) : Prop :=
  IsOpen U ∧ ∀ R ∈ U,
    DifferentiableAt ℝ z R ∧ kudashevNum R (z R) * deriv z R = abelRHS R (z R)

lemma IsAbelODESol_def (z : ℝ → ℝ) (U : Set ℝ) :
    IsAbelODESol z U ↔
      IsOpen U ∧ ∀ R ∈ U,
        DifferentiableAt ℝ z R ∧ kudashevNum R (z R) * deriv z R = abelRHS R (z R) := by rfl

/-- Complex-analytic version of the Abel equation of the second kind on `U : Set ℂ`. -/
def IsAbelODESolℂ (z : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ ∀ R ∈ U,
    DifferentiableAt ℂ z R ∧ kudashevNum R (z R) * deriv z R = abelRHS R (z R)

lemma IsAbelODESolℂ_def (z : ℂ → ℂ) (U : Set ℂ) :
    IsAbelODESolℂ z U ↔
      IsOpen U ∧ ∀ R ∈ U,
        DifferentiableAt ℂ z R ∧ kudashevNum R (z R) * deriv z R = abelRHS R (z R) := by rfl

/-- If `z` solves the complex Abel equation on `U` and `kudashevNum R (z R) ≠ 0` at `R ∈ U`, then
`z` has derivative `abelRHS R (z R) / kudashevNum R (z R)` at `R`. -/
lemma isAbelODESolℂ_hasDerivAt {z : ℂ → ℂ} {U : Set ℂ} (hz : IsAbelODESolℂ z U) {R : ℂ}
    (hR : R ∈ U) (hNum : kudashevNum R (z R) ≠ 0) :
    HasDerivAt z (abelRHS R (z R) / kudashevNum R (z R)) R := by
  obtain ⟨hdiff, heq⟩ := hz.2 R hR
  have hderiv : deriv z R = abelRHS R (z R) / kudashevNum R (z R) :=
    (eq_div_iff hNum).mpr (by rw [mul_comm, heq])
  rw [← hderiv]
  exact hdiff.hasDerivAt

private lemma strictBetween_of_continuousOn_injOn {f : ℝ → ℝ} {a x b : ℝ}
    (ha : a < x) (hb : x < b) (hf : ContinuousOn f (Set.Icc a b))
    (hinj : Set.InjOn f (Set.Icc a b)) :
    min (f a) (f b) < f x ∧ f x < max (f a) (f b) := by
  have haI : a ∈ Set.Icc a b := ⟨le_rfl, (ha.trans hb).le⟩
  have hbI : b ∈ Set.Icc a b := ⟨(ha.trans hb).le, le_rfl⟩
  have hne : f a ≠ f b := fun h ↦ absurd (hinj haI hbI h) (ha.trans hb).ne
  have hax : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hb.le
  have hxb : Set.Icc x b ⊆ Set.Icc a b := Set.Icc_subset_Icc ha.le le_rfl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      obtain ⟨c, hc, hfc⟩ :=
        intermediate_value_Icc hb.le (hf.mono hxb) ⟨hle, hlt.le⟩
      exact absurd (hinj (hxb hc) haI hfc) (by linarith [hc.1])
    · by_contra hle; push Not at hle
      obtain ⟨c, hc, hfc⟩ :=
        intermediate_value_Icc ha.le (hf.mono hax) ⟨hlt.le, hle⟩
      exact absurd (hinj (hax hc) hbI hfc) (by linarith [hc.2])
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      obtain ⟨c, hc, hfc⟩ :=
        intermediate_value_Icc' ha.le (hf.mono hax) ⟨hle, hgt.le⟩
      exact absurd (hinj (hax hc) hbI hfc) (by linarith [hc.2])
    · by_contra hle; push Not at hle
      obtain ⟨c, hc, hfc⟩ :=
        intermediate_value_Icc' hb.le (hf.mono hxb) ⟨hgt.le, hle⟩
      exact absurd (hinj (hxb hc) haI hfc) (by linarith [hc.1])

private lemma continuousAt_left_inverse_of_isOpen {U V : Set ℝ} {f g : ℝ → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContinuousOn f U)
    (hfg : ∀ x ∈ U, f x ∈ V ∧ g (f x) = x)
    (hgf : ∀ y ∈ V, g y ∈ U ∧ f (g y) = y) :
    ∀ y ∈ V, ContinuousAt g y := by
  intro y hy
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨hxU, hfx⟩ := hgf y hy
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hU (g y) hxU
  set δ : ℝ := min (ε / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hδ₁)
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  set a : ℝ := g y - δ
  set b : ℝ := g y + δ
  have ha_lt : a < g y := sub_lt_self _ hδ_pos
  have hb_gt : g y < b := lt_add_of_pos_right _ hδ_pos
  have hIcc_sub : Set.Icc a b ⊆ U := by
    intro u hu
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδ_lt_δ₁ : δ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁)
    constructor <;> linarith [hu.1, hu.2]
  have hf_Icc : ContinuousOn f (Set.Icc a b) := hf.mono hIcc_sub
  have hinj_Icc : Set.InjOn f (Set.Icc a b) := fun u hu v hv huv ↦ by
    calc u = g (f u) := (hfg u (hIcc_sub hu)).2.symm
      _ = g (f v) := by rw [huv]
      _ = v := (hfg v (hIcc_sub hv)).2
  have hfx_between : min (f a) (f b) < y ∧ y < max (f a) (f b) := by
    rw [← hfx]
    exact strictBetween_of_continuousOn_injOn ha_lt hb_gt hf_Icc hinj_Icc
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.mp (hV.inter isOpen_Ioo) y ⟨hy, hfx_between⟩
  refine ⟨η, hη, fun {y'} hy' ↦ ?_⟩
  obtain ⟨_, hy'Ioo⟩ := hsub hy'
  have hy'Icc : y' ∈ Set.Icc (min (f a) (f b)) (max (f a) (f b)) := ⟨hy'Ioo.1.le, hy'Ioo.2.le⟩
  obtain ⟨x', hx'ab, hfx'⟩ : ∃ x' ∈ Set.Icc a b, f x' = y' := by
    rcases le_total (f a) (f b) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hy'Icc
      exact intermediate_value_Icc (ha_lt.trans hb_gt).le hf_Icc hy'Icc
    · rw [min_eq_right hle, max_eq_left hle] at hy'Icc
      exact intermediate_value_Icc' (ha_lt.trans hb_gt).le hf_Icc hy'Icc
  have hgx' : g y' = x' := by rw [← hfx']; exact (hfg x' (hIcc_sub hx'ab)).2
  rw [hgx', Real.dist_eq, abs_lt]
  constructor <;> linarith [hx'ab.1, hx'ab.2]

/-- Local equivalence between Kudashev's ODE and the Abel equation of the second kind under
mutual inversion on open domains where numerator and denominator do not vanish. -/
theorem isKudashevODESol_iff_isAbelODESol_of_inverse {U V : Set ℝ} {R z : ℝ → ℝ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hRV : ∀ ξ ∈ U, R ξ ∈ V ∧ z (R ξ) = ξ)
    (hzU : ∀ η ∈ V, z η ∈ U ∧ R (z η) = η)
    (hDen : ∀ ξ ∈ U, kudashevDen (R ξ) ξ ≠ 0)
    (hNum : ∀ ξ ∈ U, kudashevNum (R ξ) ξ ≠ 0) :
    IsKudashevODESol R U ↔ IsAbelODESol z V := by
  constructor
  · rintro ⟨_, hR⟩
    refine ⟨hV, fun η hη ↦ ?_⟩
    obtain ⟨hξU, hRξ⟩ := hzU η hη
    have hRcont : ContinuousOn R U := fun ξ hξ ↦ (hR ξ hξ).1.continuousAt.continuousWithinAt
    have hzcont : ContinuousAt z η :=
      continuousAt_left_inverse_of_isOpen hU hV hRcont hRV hzU η hη
    have hderivR : HasDerivAt R
        (kudashevNum (R (z η)) (z η) / kudashevDen (R (z η)) (z η)) (z η) := (hR (z η) hξU).1
    have hderiv_ne : kudashevNum (R (z η)) (z η) / kudashevDen (R (z η)) (z η) ≠ 0 :=
      div_ne_zero (hNum (z η) hξU) (hDen (z η) hξU)
    have hev : ∀ᶠ y in 𝓝 η, R (z y) = y :=
      Filter.eventually_of_mem (hV.mem_nhds hη) (fun y hy ↦ (hzU y hy).2)
    have hderivz : HasDerivAt z
        (kudashevNum (R (z η)) (z η) / kudashevDen (R (z η)) (z η))⁻¹ η :=
      hderivR.of_local_left_inverse hzcont hderiv_ne hev
    refine ⟨hderivz.differentiableAt, ?_⟩
    rw [hderivz.deriv, inv_div, hRξ, ← kudashevDen_eq_abelRHS]
    have hnum_ne : kudashevNum η (z η) ≠ 0 := by simpa [hRξ] using hNum (z η) hξU
    exact mul_div_cancel₀ _ hnum_ne
  · rintro ⟨_, hz⟩
    refine ⟨hU, fun ξ hξ ↦ ?_⟩
    obtain ⟨hηV, hzη⟩ := hRV ξ hξ
    have hzcont : ContinuousOn z V := fun η hη ↦ (hz η hη).1.continuousAt.continuousWithinAt
    have hRcont : ContinuousAt R ξ :=
      continuousAt_left_inverse_of_isOpen hV hU hzcont hzU hRV ξ hξ
    obtain ⟨hzdiff, hzeq⟩ := hz (R ξ) hηV
    have hnum_ne : kudashevNum (R ξ) (z (R ξ)) ≠ 0 := by simpa [hzη] using hNum ξ hξ
    have hden_ne : kudashevDen (R ξ) (z (R ξ)) ≠ 0 := by simpa [hzη] using hDen ξ hξ
    have hderiv_eq : deriv z (R ξ) = abelRHS (R ξ) (z (R ξ)) / kudashevNum (R ξ) (z (R ξ)) :=
      (eq_div_iff hnum_ne).mpr (by rw [mul_comm, hzeq])
    have hderivz : HasDerivAt z (abelRHS (R ξ) (z (R ξ)) / kudashevNum (R ξ) (z (R ξ))) (R ξ) :=
      hderiv_eq ▸ hzdiff.hasDerivAt
    have hderiv_ne : abelRHS (R ξ) (z (R ξ)) / kudashevNum (R ξ) (z (R ξ)) ≠ 0 := by
      rw [← kudashevDen_eq_abelRHS]; exact div_ne_zero hden_ne hnum_ne
    have hev : ∀ᶠ x in 𝓝 ξ, z (R x) = x :=
      Filter.eventually_of_mem (hU.mem_nhds hξ) (fun x hx ↦ (hRV x hx).2)
    have hderivR : HasDerivAt R
        (abelRHS (R ξ) (z (R ξ)) / kudashevNum (R ξ) (z (R ξ)))⁻¹ ξ :=
      hderivz.of_local_left_inverse hRcont hderiv_ne hev
    rw [inv_div, ← kudashevDen_eq_abelRHS, hzη] at hderivR
    exact ⟨hderivR, hDen ξ hξ⟩

/-- Numerator `486 r^4 - 171 t r^2 + 9 x r + 5 t^2` of the time-dependent generalized
Kudashev ODE. -/
def genKudashevNum {K : Type*} [CommRing K] (t r x : K) : K :=
  486 * r ^ 4 - 171 * t * r ^ 2 + 9 * x * r + 5 * t ^ 2

lemma genKudashevNum_def {K : Type*} [CommRing K] (t r x : K) :
    genKudashevNum t r x = 486 * r ^ 4 - 171 * t * r ^ 2 + 9 * x * r + 5 * t ^ 2 := by rfl

/-- Denominator `9 (54 r^3 - 9 t r + x) (2 t r + 3 x)` of the time-dependent generalized
Kudashev ODE. -/
def genKudashevDen {K : Type*} [CommRing K] (t r x : K) : K :=
  9 * (54 * r ^ 3 - 9 * t * r + x) * (2 * t * r + 3 * x)

lemma genKudashevDen_def {K : Type*} [CommRing K] (t r x : K) :
    genKudashevDen t r x = 9 * (54 * r ^ 3 - 9 * t * r + x) * (2 * t * r + 3 * x) := by rfl

/-- A function `r : ℝ → ℝ` solves the `t`-dependent generalized Kudashev ODE on `U : Set ℝ`. -/
def IsGenKudashevODESol (t : ℝ) (r : ℝ → ℝ) (U : Set ℝ) : Prop :=
  IsOpen U ∧ ∀ x ∈ U,
    HasDerivAt r (genKudashevNum t (r x) x / genKudashevDen t (r x) x) x ∧
      genKudashevDen t (r x) x ≠ 0

lemma IsGenKudashevODESol_def (t : ℝ) (r : ℝ → ℝ) (U : Set ℝ) :
    IsGenKudashevODESol t r U ↔
      IsOpen U ∧ ∀ x ∈ U,
        HasDerivAt r (genKudashevNum t (r x) x / genKudashevDen t (r x) x) x ∧
          genKudashevDen t (r x) x ≠ 0 := by rfl

/-- Complex-analytic version of the `t`-dependent generalized Kudashev ODE on `U : Set ℂ`. -/
def IsGenKudashevODESolℂ (t : ℂ) (r : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ ∀ x ∈ U,
    HasDerivAt r (genKudashevNum t (r x) x / genKudashevDen t (r x) x) x ∧
      genKudashevDen t (r x) x ≠ 0

lemma IsGenKudashevODESolℂ_def (t : ℂ) (r : ℂ → ℂ) (U : Set ℂ) :
    IsGenKudashevODESolℂ t r U ↔
      IsOpen U ∧ ∀ x ∈ U,
        HasDerivAt r (genKudashevNum t (r x) x / genKudashevDen t (r x) x) x ∧
          genKudashevDen t (r x) x ≠ 0 := by rfl

/-- At `t = 0`, whenever `x ≠ 0` and `54 r^3 + x ≠ 0`, the generalized Kudashev ODE reduces to
`r' = r / (3 x)`. -/
theorem genKudashevODE_t_zero {K : Type*} [Field K] [CharZero K] {r x : K} (hx : x ≠ 0)
    (hrx : 54 * r ^ 3 + x ≠ 0) :
    genKudashevDen 0 r x ≠ 0 ∧ genKudashevNum 0 r x / genKudashevDen 0 r x = r / (3 * x) := by
  have hnum : genKudashevNum 0 r x = 9 * r * (54 * r ^ 3 + x) := by rw [genKudashevNum_def]; ring
  have hden : genKudashevDen 0 r x = 9 * (54 * r ^ 3 + x) * (3 * x) := by
    rw [genKudashevDen_def]; ring
  have hden_ne : genKudashevDen 0 r x ≠ 0 := by
    rw [hden]; exact mul_ne_zero (mul_ne_zero (by norm_num) hrx) (mul_ne_zero (by norm_num) hx)
  refine ⟨hden_ne, ?_⟩
  rw [hnum, hden]
  field_simp
  rw [mul_div_cancel_right₀ _ (by simpa [mul_comm] using hrx)]

/-- At `t = 0`, every power function `x ↦ C * x ^ (1 / 3 : ℝ)` with `54 C^3 + 1 ≠ 0` solves the
generalized Kudashev ODE on `(0, ∞)`. -/
theorem isGenKudashevODESol_zero_const_mul_cbrt {C : ℝ} (hC : 54 * C ^ 3 + 1 ≠ 0) :
    IsGenKudashevODESol 0 (fun x ↦ C * x ^ (1 / 3 : ℝ)) (Set.Ioi 0) := by
  refine ⟨isOpen_Ioi, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hx
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hcbrt_cube : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hrx : 54 * (C * x ^ (1 / 3 : ℝ)) ^ 3 + x ≠ 0 := by
    have heq : 54 * (C * x ^ (1 / 3 : ℝ)) ^ 3 + x = (54 * C ^ 3 + 1) * x := by
      calc 54 * (C * x ^ (1 / 3 : ℝ)) ^ 3 + x
          = 54 * C ^ 3 * (x ^ (1 / 3 : ℝ)) ^ 3 + x := by ring
        _ = (54 * C ^ 3 + 1) * x := by rw [hcbrt_cube]; ring
    rw [heq]; exact mul_ne_zero hC hx_ne
  obtain ⟨hden_ne, hratio⟩ := genKudashevODE_t_zero hx_ne hrx
  refine ⟨?_, hden_ne⟩
  rw [hratio]
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * x ^ ((1 / 3 : ℝ) - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (Or.inl hx_ne)
  convert hrpow.const_mul C using 1
  rw [show (1 / 3 : ℝ) - 1 = (1 / 3 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add hx_pos,
    Real.rpow_neg_one]
  ring

/-- Conversely, every solution of the `t = 0` generalized Kudashev ODE on an open interval
`(a, b) ⊆ (0, ∞)` has the form `C * x ^ (1 / 3 : ℝ)` with `54 C^3 + 1 ≠ 0`. -/
theorem exists_const_mul_cbrt_of_isGenKudashevODESol_zero {a b : ℝ} {r : ℝ → ℝ}
    (hab : Set.Ioo a b ⊆ Set.Ioi 0) (hr : IsGenKudashevODESol 0 r (Set.Ioo a b)) :
    ∃ C : ℝ, 54 * C ^ 3 + 1 ≠ 0 ∧ ∀ x ∈ Set.Ioo a b, r x = C * x ^ (1 / 3 : ℝ) := by
  by_cases hne : (Set.Ioo a b).Nonempty
  · set g : ℝ → ℝ := fun x ↦ r x * x ^ (-1 / 3 : ℝ)
    have hdiff : DifferentiableOn ℝ g (Set.Ioo a b) := fun x hx ↦ by
      have h1 := (hr.2 x hx).1
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (-1 / 3 : ℝ))
          ((-1 / 3 : ℝ) * x ^ ((-1 / 3 : ℝ) - 1)) x := by
        simpa using (hasDerivAt_id x).rpow_const (Or.inl (hab hx).ne')
      exact (h1.mul h2).differentiableAt.differentiableWithinAt
    have hderiv_zero : Set.EqOn (deriv g) 0 (Set.Ioo a b) := fun x hx ↦ by
      have hx_pos : 0 < x := hab hx
      obtain ⟨h1, hden_ne⟩ := hr.2 x hx
      have hrx : 54 * r x ^ 3 + x ≠ 0 := fun h0 ↦
        hden_ne (by rw [genKudashevDen_def]; simp [h0])
      rw [(genKudashevODE_t_zero hx_pos.ne' hrx).2] at h1
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (-1 / 3 : ℝ))
          ((-1 / 3 : ℝ) * x ^ ((-1 / 3 : ℝ) - 1)) x := by
        simpa using (hasDerivAt_id x).rpow_const (Or.inl hx_pos.ne')
      have hprod := h1.mul h2
      have hzero : (r x / (3 * x)) * x ^ (-1 / 3 : ℝ) +
          r x * ((-1 / 3 : ℝ) * x ^ ((-1 / 3 : ℝ) - 1)) = 0 := by
        rw [show (-1 / 3 : ℝ) - 1 = (-1 / 3 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add hx_pos,
          Real.rpow_neg_one]
        field_simp; ring
      rw [hzero] at hprod
      exact hprod.deriv
    obtain ⟨C, hCeq⟩ :=
      isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv_zero
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_pos : 0 < x₀ := hab hx₀
    have hr_form : ∀ x ∈ Set.Ioo a b, r x = C * x ^ (1 / 3 : ℝ) := fun x hx ↦ by
      have hgx := hCeq x hx
      dsimp only [g] at hgx
      calc r x = (r x * x ^ (-1 / 3 : ℝ)) * x ^ (1 / 3 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add (hab hx), show (-1 / 3 : ℝ) + 1 / 3 = 0 by ring,
              Real.rpow_zero, mul_one]
        _ = C * x ^ (1 / 3 : ℝ) := by rw [hgx]
    have hcbrt : (x₀ ^ (1 / 3 : ℝ)) ^ 3 = x₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀_pos.le]; norm_num
    have hC_ne : 54 * C ^ 3 + 1 ≠ 0 := fun h0 ↦ by
      apply (hr.2 x₀ hx₀).2
      have h54 : 54 * r x₀ ^ 3 + x₀ = 0 := by
        rw [hr_form x₀ hx₀]
        calc 54 * (C * x₀ ^ (1 / 3 : ℝ)) ^ 3 + x₀
            = 54 * C ^ 3 * (x₀ ^ (1 / 3 : ℝ)) ^ 3 + x₀ := by ring
          _ = (54 * C ^ 3 + 1) * x₀ := by rw [hcbrt]; ring
          _ = 0 := by rw [h0, zero_mul]
      rw [genKudashevDen_def]
      calc 9 * (54 * r x₀ ^ 3 - 9 * 0 * r x₀ + x₀) * (2 * 0 * r x₀ + 3 * x₀)
          = 27 * (54 * r x₀ ^ 3 + x₀) * x₀ := by ring
        _ = 0 := by rw [h54]; ring
    exact ⟨C, hC_ne, hr_form⟩
  · refine ⟨0, by norm_num, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

private lemma genKudashev_scaling {K : Type*} [CommRing K] (s R z : K) :
    genKudashevNum (s ^ 2) (s * R) (s ^ 3 * z) = s ^ 4 * kudashevNum R z ∧
      genKudashevDen (s ^ 2) (s * R) (s ^ 3 * z) = s ^ 6 * kudashevDen R z := by
  rw [genKudashevNum_def, genKudashevDen_def, kudashevNum_def, kudashevDen_def]
  constructor <;> ring

/-- For `t > 0`, `r(x) = √t * R(x * t ^ (-3 / 2 : ℝ))` solves the `t`-dependent generalized
Kudashev ODE on `{x | x * t ^ (-3 / 2 : ℝ) ∈ U}` if and only if `R` solves Kudashev's ODE on
`U`. -/
theorem isGenKudashevODESol_dilatation_pos {t : ℝ} (ht : 0 < t) {R : ℝ → ℝ} {U : Set ℝ} :
    IsGenKudashevODESol t (fun x ↦ Real.sqrt t * R (x * t ^ (-3 / 2 : ℝ)))
        ((fun x ↦ x * t ^ (-3 / 2 : ℝ)) ⁻¹' U) ↔
      IsKudashevODESol R U := by
  set s : ℝ := Real.sqrt t
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  have htrpow_pos : t ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by ring, Real.rpow_mul ht.le,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  have htrpow_neg : t ^ (-3 / 2 : ℝ) = (s ^ 3)⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg ht.le, htrpow_pos]
  constructor
  · rintro ⟨hVopen, hr⟩
    have hUeq : U = (fun z : ℝ ↦ z * t ^ (3 / 2 : ℝ)) ⁻¹'
        ((fun x : ℝ ↦ x * t ^ (-3 / 2 : ℝ)) ⁻¹' U) := by
      ext z; simp [Set.mem_preimage, htrpow_neg, htrpow_pos, hs_ne]
    refine ⟨hUeq ▸ hVopen.preimage (continuous_id.mul continuous_const), fun z hz ↦ ?_⟩
    set x : ℝ := s ^ 3 * z
    have hxz : x * t ^ (-3 / 2 : ℝ) = z := by dsimp only [x]; rw [htrpow_neg]; field_simp
    obtain ⟨hr_deriv, hden_ne⟩ := hr x (by simpa [Set.mem_preimage, hxz] using hz)
    obtain ⟨hnum_sc, hden_sc⟩ := genKudashev_scaling s (R z) z
    have hdenR_ne : kudashevDen (R z) z ≠ 0 := fun h0 ↦ hden_ne <| by
      dsimp only; rw [hxz, ← hs_sq, show x = s ^ 3 * z from rfl, hden_sc, h0, mul_zero]
    refine ⟨?_, hdenR_ne⟩
    have hscale_in : HasDerivAt (fun u : ℝ ↦ s ^ 3 * u) (s ^ 3) z := by
      simpa using (hasDerivAt_id z).const_mul (s ^ 3)
    convert (hr_deriv.comp z hscale_in).const_mul s⁻¹ using 1
    · ext u
      change R u = s⁻¹ * (s * R (s ^ 3 * u * t ^ (-3 / 2 : ℝ)))
      rw [show s ^ 3 * u * t ^ (-3 / 2 : ℝ) = u by rw [htrpow_neg]; field_simp]
      field_simp
    · dsimp only
      rw [hxz, ← hs_sq, show x = s ^ 3 * z from rfl, hnum_sc, hden_sc]
      field_simp
  · rintro ⟨hUopen, hR⟩
    refine ⟨hUopen.preimage (continuous_id.mul continuous_const), fun x hx ↦ ?_⟩
    set z : ℝ := x * t ^ (-3 / 2 : ℝ)
    obtain ⟨hRderiv, hden_ne⟩ := hR z hx
    have hx_eq : x = s ^ 3 * z := by dsimp only [z]; rw [htrpow_neg]; field_simp
    obtain ⟨hnum_sc, hden_sc⟩ := genKudashev_scaling s (R z) z
    have hden_t_ne : genKudashevDen t (s * R z) x ≠ 0 := by
      rw [← hs_sq, hx_eq, hden_sc]; exact mul_ne_zero (pow_ne_zero 6 hs_ne) hden_ne
    refine ⟨?_, hden_t_ne⟩
    have hin : HasDerivAt (fun u : ℝ ↦ u * t ^ (-3 / 2 : ℝ)) (t ^ (-3 / 2 : ℝ)) x := by
      simpa using (hasDerivAt_id x).mul_const (t ^ (-3 / 2 : ℝ))
    convert (hRderiv.comp x hin).const_mul s using 1
    · rfl
    · rw [← hs_sq, hx_eq]
      dsimp only
      rw [show s ^ 3 * z * (s ^ 2) ^ (-3 / 2 : ℝ) = z by rw [hs_sq, htrpow_neg]; field_simp,
        hnum_sc, hden_sc, hs_sq, htrpow_neg]
      field_simp

/-- Complex-analytic dilatation equivalence between the `t`-dependent generalized Kudashev ODE
and Kudashev's ODE for `t ≠ 0` and `s ^ 2 = t`. -/
theorem isGenKudashevODESolℂ_dilatation {t s : ℂ} (ht : t ≠ 0) (hs : s ^ 2 = t)
    {R : ℂ → ℂ} {U : Set ℂ} :
    IsGenKudashevODESolℂ t (fun x ↦ s * R (x / s ^ 3)) ((fun x ↦ x / s ^ 3) ⁻¹' U) ↔
      IsKudashevODESolℂ R U := by
  have hs_ne : s ≠ 0 := fun h0 ↦ ht (by rw [← hs, h0]; ring)
  constructor
  · rintro ⟨hVopen, hr⟩
    have hUeq : U = (fun z : ℂ ↦ z * s ^ 3) ⁻¹' ((fun x : ℂ ↦ x / s ^ 3) ⁻¹' U) := by
      ext z; simp [Set.mem_preimage, hs_ne]
    refine ⟨hUeq ▸ hVopen.preimage (continuous_id.mul continuous_const), fun z hz ↦ ?_⟩
    set x : ℂ := s ^ 3 * z
    have hxz : x / s ^ 3 = z := by dsimp only [x]; field_simp
    obtain ⟨hr_deriv, hden_ne⟩ := hr x (by simpa [Set.mem_preimage, hxz] using hz)
    obtain ⟨hnum_sc, hden_sc⟩ := genKudashev_scaling s (R z) z
    have hdenR_ne : kudashevDen (R z) z ≠ 0 := fun h0 ↦ hden_ne <| by
      dsimp only; rw [hxz, ← hs, show x = s ^ 3 * z from rfl, hden_sc, h0, mul_zero]
    refine ⟨?_, hdenR_ne⟩
    have hscale_in : HasDerivAt (fun u : ℂ ↦ s ^ 3 * u) (s ^ 3) z := by
      simpa using (hasDerivAt_id z).const_mul (s ^ 3)
    convert (hr_deriv.comp z hscale_in).const_mul s⁻¹ using 1
    · ext u
      change R u = s⁻¹ * (s * R (s ^ 3 * u / s ^ 3))
      field_simp
    · dsimp only; rw [hxz, ← hs, show x = s ^ 3 * z from rfl, hnum_sc, hden_sc]; field_simp
  · rintro ⟨hUopen, hR⟩
    refine ⟨hUopen.preimage (continuous_id.div_const (s ^ 3)), fun x hx ↦ ?_⟩
    set z : ℂ := x / s ^ 3
    obtain ⟨hRderiv, hden_ne⟩ := hR z hx
    have hx_eq : x = s ^ 3 * z := by dsimp only [z]; field_simp
    obtain ⟨hnum_sc, hden_sc⟩ := genKudashev_scaling s (R z) z
    have hden_t_ne : genKudashevDen t (s * R z) x ≠ 0 := by
      rw [← hs, hx_eq, hden_sc]; exact mul_ne_zero (pow_ne_zero 6 hs_ne) hden_ne
    refine ⟨?_, hden_t_ne⟩
    have hin : HasDerivAt (fun u : ℂ ↦ u / s ^ 3) (1 / s ^ 3) x := by
      simpa using (hasDerivAt_id x).div_const (s ^ 3)
    convert (hRderiv.comp x hin).const_mul s using 1
    · rfl
    · rw [← hs, hx_eq]
      dsimp only
      rw [show s ^ 3 * z / s ^ 3 = z by field_simp, hnum_sc, hden_sc]
      field_simp

/-! ### 2. Exact First-Integral Coefficients `a₁..a₁₁`, `b₁..b₉`, `c₁`, `c₂`, `I` -/

/-- Auxiliary polynomial `a₁(R) = R^2 - 1 / 3`. -/
def coeffA1 (R : ℂ) : ℂ := R ^ 2 - 1 / 3

lemma coeffA1_def (R : ℂ) : coeffA1 R = R ^ 2 - 1 / 3 := by rfl

/-- Auxiliary polynomial `a₂(R) = R^4 - 25/111 R^2 + 1/1332`. -/
def coeffA2 (R : ℂ) : ℂ := R ^ 4 - 25 / 111 * R ^ 2 + 1 / 1332

lemma coeffA2_def (R : ℂ) : coeffA2 R = R ^ 4 - 25 / 111 * R ^ 2 + 1 / 1332 := by rfl

/-- Auxiliary polynomial `a₃(R, z) = R^3 - 2 R / 7 + z / 14`. -/
def coeffA3 (R z : ℂ) : ℂ := R ^ 3 - 2 * R / 7 + z / 14

lemma coeffA3_def (R z : ℂ) : coeffA3 R z = R ^ 3 - 2 * R / 7 + z / 14 := by rfl

/-- Auxiliary polynomial `a₄(R) = R^6 - 55/174 R^4 + 19/1044 R^2 - 1/6264`. -/
def coeffA4 (R : ℂ) : ℂ :=
  R ^ 6 - 55 / 174 * R ^ 4 + 19 / 1044 * R ^ 2 - 1 / 6264

lemma coeffA4_def (R : ℂ) :
    coeffA4 R = R ^ 6 - 55 / 174 * R ^ 4 + 19 / 1044 * R ^ 2 - 1 / 6264 := by rfl

/-- Auxiliary polynomial `a₅(R) = R^6 - 503/3198 R^4 + 25/6396 R^2 - 1/115128`. -/
def coeffA5 (R : ℂ) : ℂ :=
  R ^ 6 - 503 / 3198 * R ^ 4 + 25 / 6396 * R ^ 2 - 1 / 115128

lemma coeffA5_def (R : ℂ) :
    coeffA5 R = R ^ 6 - 503 / 3198 * R ^ 4 + 25 / 6396 * R ^ 2 - 1 / 115128 := by rfl

/-- Auxiliary polynomial `a₆(R) = R^2 (3 R^2 - 1)`. -/
def coeffA6 (R : ℂ) : ℂ := R ^ 2 * (3 * R ^ 2 - 1)

lemma coeffA6_def (R : ℂ) : coeffA6 R = R ^ 2 * (3 * R ^ 2 - 1) := by rfl

/-- Auxiliary polynomial `a₇(R) = -2665/1421 R^6 + 2515/8526 R^4 - 125/17052 R^2 + 5/306936`. -/
def coeffA7 (R : ℂ) : ℂ :=
  -(2665 / 1421) * R ^ 6 + 2515 / 8526 * R ^ 4 - 125 / 17052 * R ^ 2 + 5 / 306936

lemma coeffA7_def (R : ℂ) :
    coeffA7 R =
      -(2665 / 1421) * R ^ 6 + 2515 / 8526 * R ^ 4 - 125 / 17052 * R ^ 2 + 5 / 306936 := by rfl

/-- Principal square-root branch `a₈(R) = (3 R^4 - R^2) ^ (1 / 2)` over `ℂ`. -/
def branchSqrt (R : ℂ) : ℂ := (3 * R ^ 4 - R ^ 2) ^ (1 / 2 : ℂ)

lemma branchSqrt_def (R : ℂ) : branchSqrt R = (3 * R ^ 4 - R ^ 2) ^ (1 / 2 : ℂ) := by rfl

/-- Auxiliary polynomial `a₉(R) = R^2 - 1 / 24`. -/
def coeffA9 (R : ℂ) : ℂ := R ^ 2 - 1 / 24

lemma coeffA9_def (R : ℂ) : coeffA9 R = R ^ 2 - 1 / 24 := by rfl

/-- Auxiliary polynomial `a₁₀(R) = 660 R^4 - 76 R^2 + 1`. -/
def coeffA10 (R : ℂ) : ℂ := 660 * R ^ 4 - 76 * R ^ 2 + 1

lemma coeffA10_def (R : ℂ) : coeffA10 R = 660 * R ^ 4 - 76 * R ^ 2 + 1 := by rfl

/-- Auxiliary polynomial `a₁₁(R) = 1980 R^6 - 888 R^4 + 79 R^2 - 1`. -/
def coeffA11 (R : ℂ) : ℂ := 1980 * R ^ 6 - 888 * R ^ 4 + 79 * R ^ 2 - 1

lemma coeffA11_def (R : ℂ) : coeffA11 R = 1980 * R ^ 6 - 888 * R ^ 4 + 79 * R ^ 2 - 1 := by rfl

/-- Squaring `branchSqrt R` recovers `3 R^4 - R^2` unconditionally over `ℂ`. -/
lemma branchSqrt_sq (R : ℂ) : branchSqrt R ^ 2 = 3 * R ^ 4 - R ^ 2 := by
  rw [branchSqrt_def, show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_ofNat_inv_pow _ 2

/-- Cubing `branchSqrt R` equals `coeffA6 R ^ (3 / 2 : ℂ)` unconditionally over `ℂ`. -/
lemma branchSqrt_pow_three (R : ℂ) : branchSqrt R ^ 3 = coeffA6 R ^ (3 / 2 : ℂ) := by
  rw [branchSqrt_def, coeffA6_def,
    show R ^ 2 * (3 * R ^ 2 - 1) = 3 * R ^ 4 - R ^ 2 by ring,
    show (3 / 2 : ℂ) = (3 : ℕ) * (1 / 2 : ℂ) by norm_num, Complex.cpow_nat_mul]

/-- The algebraic function `b₁(R, z)` parameterized by a choice `s` of `√(3 R^4 - R^2)`. -/
def coeffB1 (R z s : ℂ) : ℂ :=
  2 * Complex.I * (Real.sqrt 15 : ℂ) * s * (3 * R ^ 2 - 1) + 126 * R ^ 4 + 9 * z * R - 36 * R ^ 2

lemma coeffB1_def (R z s : ℂ) :
    coeffB1 R z s =
      2 * Complex.I * (Real.sqrt 15 : ℂ) * s * (3 * R ^ 2 - 1) +
        126 * R ^ 4 + 9 * z * R - 36 * R ^ 2 := by rfl

/-- The algebraic function `b₂(R)` parameterized by `s`. -/
def coeffB2 (R s : ℂ) : ℂ :=
  (Real.sqrt 21 : ℂ) * (31968 * R ^ 6 - 8532 * R ^ 4 + 324 * R ^ 2 - 1) +
    s * (-83160 * R ^ 4 + 9576 * R ^ 2 - 126)

lemma coeffB2_def (R s : ℂ) :
    coeffB2 R s =
      (Real.sqrt 21 : ℂ) * (31968 * R ^ 6 - 8532 * R ^ 4 + 324 * R ^ 2 - 1) +
        s * (-83160 * R ^ 4 + 9576 * R ^ 2 - 126) := by rfl

/-- The algebraic function `b₃(R)` parameterized by `s`. -/
def coeffB3 (R s : ℂ) : ℂ :=
  -(148 / 1155) * (Real.sqrt 21 : ℂ) * coeffA2 R * s * coeffA9 R +
    R ^ 8 - 74 / 165 * R ^ 6 + (79 * R ^ 4 - R ^ 2) / 1980

lemma coeffB3_def (R s : ℂ) :
    coeffB3 R s =
      -(148 / 1155) * (Real.sqrt 21 : ℂ) * coeffA2 R * s * coeffA9 R +
        R ^ 8 - 74 / 165 * R ^ 6 + (79 * R ^ 4 - R ^ 2) / 1980 := by rfl

/-- The algebraic function `b₄(R)`. -/
def coeffB4 (R : ℂ) : ℂ :=
  -(533 / 1421) * Complex.I * (Real.sqrt 35 : ℂ) * coeffA1 R * coeffA5 R + 5 * coeffA4 R * R ^ 2

lemma coeffB4_def (R : ℂ) :
    coeffB4 R =
      -(533 / 1421) * Complex.I * (Real.sqrt 35 : ℂ) * coeffA1 R * coeffA5 R +
        5 * coeffA4 R * R ^ 2 := by rfl

/-- The algebraic function `b₅(R)`. -/
def coeffB5 (R : ℂ) : ℂ :=
  coeffA1 R * R ^ 2 * (3 * Complex.I * (Real.sqrt 35 : ℂ) * coeffA5 R + 4263 * coeffA4 R / 533)

lemma coeffB5_def (R : ℂ) :
    coeffB5 R =
      coeffA1 R * R ^ 2 *
        (3 * Complex.I * (Real.sqrt 35 : ℂ) * coeffA5 R + 4263 * coeffA4 R / 533) := by rfl

/-- Parameterized form of `b₆` taking `a3val` for the `a₃` slot and `s` for `√(3 R^4 - R^2)`. -/
def coeffB6With (R a3val s : ℂ) : ℂ :=
  (Complex.I * (Real.sqrt 35 : ℂ) * s ^ 3 * coeffA10 R +
      19188 * (Real.sqrt 21 : ℂ) * a3val * coeffA5 R * R -
      7308 * Complex.I * (Real.sqrt 15 : ℂ) * coeffA1 R * coeffA4 R * R ^ 2) / 220

lemma coeffB6With_def (R a3val s : ℂ) :
    coeffB6With R a3val s =
      (Complex.I * (Real.sqrt 35 : ℂ) * s ^ 3 * coeffA10 R +
          19188 * (Real.sqrt 21 : ℂ) * a3val * coeffA5 R * R -
          7308 * Complex.I * (Real.sqrt 15 : ℂ) * coeffA1 R * coeffA4 R * R ^ 2) / 220 := by rfl

/-- Corrected `b₆(R, z)` with `a3val = coeffA3 R z`. -/
def coeffB6 (R z s : ℂ) : ℂ := coeffB6With R (coeffA3 R z) s

lemma coeffB6_def (R z s : ℂ) : coeffB6 R z s = coeffB6With R (coeffA3 R z) s := by rfl

/-- Parameterized form of `b₇` taking `a3last` for the trailing `a₃` slot and `s` for
`√(3 R^4 - R^2)`. -/
def coeffB7With (R z a3last s : ℂ) : ℂ :=
  15120 * Complex.I * (Real.sqrt 15 : ℂ) * s ^ 3 * coeffA11 R -
    124338240 * R *
      (Complex.I * (Real.sqrt 15 : ℂ) * coeffA1 R * R *
          ((Real.sqrt 21 : ℂ) * coeffA1 R * coeffA5 R - 1036 * coeffA2 R * s * coeffA9 R / 533) -
        29841 * coeffA3 R z * coeffA4 R * R ^ 2 / 533 +
        7 * (Real.sqrt 21 : ℂ) * a3last * coeffA5 R * s)

lemma coeffB7With_def (R z a3last s : ℂ) :
    coeffB7With R z a3last s =
      15120 * Complex.I * (Real.sqrt 15 : ℂ) * s ^ 3 * coeffA11 R -
        124338240 * R *
          (Complex.I * (Real.sqrt 15 : ℂ) * coeffA1 R * R *
              ((Real.sqrt 21 : ℂ) * coeffA1 R * coeffA5 R -
                1036 * coeffA2 R * s * coeffA9 R / 533) -
            29841 * coeffA3 R z * coeffA4 R * R ^ 2 / 533 +
            7 * (Real.sqrt 21 : ℂ) * a3last * coeffA5 R * s) := by rfl

/-- Corrected `b₇(R, z)` with `a3last = coeffA3 R z`. -/
def coeffB7 (R z s : ℂ) : ℂ := coeffB7With R z (coeffA3 R z) s

lemma coeffB7_def (R z s : ℂ) : coeffB7 R z s = coeffB7With R z (coeffA3 R z) s := by rfl

/-- The algebraic function `b₈(R, z)` parameterized by `s`. -/
def coeffB8 (R z s : ℂ) : ℂ :=
  444 * s / 385 *
    (3 * Complex.I * (Real.sqrt 35 : ℂ) * coeffA1 R ^ 2 * coeffA2 R * coeffA9 R -
      29841 * coeffA3 R z * coeffA4 R * R / 148)

lemma coeffB8_def (R z s : ℂ) :
    coeffB8 R z s =
      444 * s / 385 *
        (3 * Complex.I * (Real.sqrt 35 : ℂ) * coeffA1 R ^ 2 * coeffA2 R * coeffA9 R -
          29841 * coeffA3 R z * coeffA4 R * R / 148) := by rfl

/-- The algebraic function `b₉(R)` parameterized by `s`. -/
def coeffB9 (R s : ℂ) : ℂ :=
  s *
    (-(Real.sqrt 21 : ℂ) * coeffA1 R * coeffA5 R -
      1421 * Complex.I * (Real.sqrt 15 : ℂ) * coeffA4 R * R ^ 2 / 533)

lemma coeffB9_def (R s : ℂ) :
    coeffB9 R s =
      s *
        (-(Real.sqrt 21 : ℂ) * coeffA1 R * coeffA5 R -
          1421 * Complex.I * (Real.sqrt 15 : ℂ) * coeffA4 R * R ^ 2 / 533) := by rfl

/-- The hypergeometric argument `c₁(R, z)` parameterized by `s`. -/
def coeffC1 (R z s : ℂ) : ℂ :=
  -2993760 * Complex.I * (Real.sqrt 15 : ℂ) * coeffA1 R * coeffB3 R s /
    (coeffB1 R z s * coeffB2 R s)

lemma coeffC1_def (R z s : ℂ) :
    coeffC1 R z s =
      -2993760 * Complex.I * (Real.sqrt 15 : ℂ) * coeffA1 R * coeffB3 R s /
        (coeffB1 R z s * coeffB2 R s) := by rfl

/-- The algebraic function `c₂(R)` parameterized by `s`. -/
def coeffC2 (R s : ℂ) : ℂ :=
  s * coeffB4 R +
    coeffA1 R * R ^ 2 *
      ((Real.sqrt 21 : ℂ) * coeffA7 R + Complex.I * (Real.sqrt 15 : ℂ) * coeffA4 R)

lemma coeffC2_def (R s : ℂ) :
    coeffC2 R s =
      s * coeffB4 R +
        coeffA1 R * R ^ 2 *
          ((Real.sqrt 21 : ℂ) * coeffA7 R + Complex.I * (Real.sqrt 15 : ℂ) * coeffA4 R) := by rfl

/-- Numerator of the hypergeometric first integral parameterized by `a3val` and `s`. -/
def suleimanovNumWith (R z a3val s : ℂ) : ℂ :=
  997920 * Complex.I * (Real.sqrt 15 : ℂ) *
    (₂F₁ (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ) (coeffC1 R z s) *
        (coeffA1 R * coeffB6With R a3val s + coeffB8 R z s) +
      12789 / 220 * ₂F₁ (-1 / 6 : ℂ) (5 / 6 : ℂ) (5 / 3 : ℂ) (coeffC1 R z s) *
        coeffA1 R * coeffC2 R s)

lemma suleimanovNumWith_def (R z a3val s : ℂ) :
    suleimanovNumWith R z a3val s =
      997920 * Complex.I * (Real.sqrt 15 : ℂ) *
        (₂F₁ (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ) (coeffC1 R z s) *
            (coeffA1 R * coeffB6With R a3val s + coeffB8 R z s) +
          12789 / 220 * ₂F₁ (-1 / 6 : ℂ) (5 / 6 : ℂ) (5 / 3 : ℂ) (coeffC1 R z s) *
            coeffA1 R * coeffC2 R s) := by rfl

/-- Denominator of the hypergeometric first integral parameterized by `a3last` and `s`. -/
def suleimanovDenWith (R z a3last s : ℂ) : ℂ :=
  coeffC1 R z s ^ (1 / 3 : ℂ) *
    (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) (coeffC1 R z s) * coeffB7With R z a3last s +
      77711400 * ₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) (coeffC1 R z s) * coeffA1 R *
        (coeffB5 R + coeffB9 R s))

lemma suleimanovDenWith_def (R z a3last s : ℂ) :
    suleimanovDenWith R z a3last s =
      coeffC1 R z s ^ (1 / 3 : ℂ) *
        (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) (coeffC1 R z s) * coeffB7With R z a3last s +
          77711400 * ₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) (coeffC1 R z s) * coeffA1 R *
            (coeffB5 R + coeffB9 R s)) := by rfl

/-- Canonical first integral `I(R, z)` of the Abel equation with the full argument `(R, z)` in
`a₃(R, z)` throughout `b₆` and `b₇`. -/
def suleimanovFirstIntegral (R z : ℂ) : ℂ :=
  suleimanovNumWith R z (coeffA3 R z) (branchSqrt R) /
    suleimanovDenWith R z (coeffA3 R z) (branchSqrt R)

lemma suleimanovFirstIntegral_def (R z : ℂ) :
    suleimanovFirstIntegral R z =
      suleimanovNumWith R z (coeffA3 R z) (branchSqrt R) /
        suleimanovDenWith R z (coeffA3 R z) (branchSqrt R) := by rfl

/-- Verbatim printed formula for `I(R, z)` using `a₃(R, 0)` in `b₆` and the trailing term of
`b₇`. -/
def suleimanovFirstIntegralPrinted (R z : ℂ) : ℂ :=
  suleimanovNumWith R z (coeffA3 R 0) (branchSqrt R) /
    suleimanovDenWith R z (coeffA3 R 0) (branchSqrt R)

lemma suleimanovFirstIntegralPrinted_def (R z : ℂ) :
    suleimanovFirstIntegralPrinted R z =
      suleimanovNumWith R z (coeffA3 R 0) (branchSqrt R) /
        suleimanovDenWith R z (coeffA3 R 0) (branchSqrt R) := by rfl

/-! ### 3. Algebraic Core, Real-Domain Positivity, and Riccati Polynomial Identity -/

/-- Numerator `4 (3 R^2 - 1) (i √15 s)` of the simplified hypergeometric argument `c₁`. -/
def coreCNum (R s : ℂ) : ℂ :=
  4 * (3 * R ^ 2 - 1) * (Complex.I * (Real.sqrt 15 : ℂ) * s)

lemma coreCNum_def (R s : ℂ) :
    coreCNum R s = 4 * (3 * R ^ 2 - 1) * (Complex.I * (Real.sqrt 15 : ℂ) * s) := by rfl

/-- Denominator `b₁(R, z)` of the simplified hypergeometric argument `c₁`. -/
def coreCDen (R z s : ℂ) : ℂ := coeffB1 R z s

lemma coreCDen_def (R z s : ℂ) : coreCDen R z s = coeffB1 R z s := by rfl

/-- Reduced numerator coefficient `A₀(R, z)` of the first-integral linear differential operator. -/
def coreA0 (R z s : ℂ) : ℂ :=
  10 * R * (72 * R ^ 4 - 24 * R ^ 2 + 1) + 45 * R ^ 2 * z +
    (2 * R * (1 - 6 * R ^ 2) - 3 * z) * (Complex.I * (Real.sqrt 15 : ℂ) * s)

lemma coreA0_def (R z s : ℂ) :
    coreA0 R z s =
      10 * R * (72 * R ^ 4 - 24 * R ^ 2 + 1) + 45 * R ^ 2 * z +
        (2 * R * (1 - 6 * R ^ 2) - 3 * z) * (Complex.I * (Real.sqrt 15 : ℂ) * s) := by rfl

/-- Reduced derivative coefficient `B₀(R) = -60 R (54 R^4 - 21 R^2 + 1)`. -/
def coreB0 (R : ℂ) : ℂ := -60 * R * (54 * R ^ 4 - 21 * R ^ 2 + 1)

lemma coreB0_def (R : ℂ) : coreB0 R = -60 * R * (54 * R ^ 4 - 21 * R ^ 2 + 1) := by rfl

/-- Numerator coefficient `A_num = K (a₁ b₆ + b₈)` multiplying `₂F₁(-7/6, -1/6; 2/3; c₁)`. -/
def suleimanovANum (R z s : ℂ) : ℂ :=
  997920 * Complex.I * (Real.sqrt 15 : ℂ) * (coeffA1 R * coeffB6 R z s + coeffB8 R z s)

lemma suleimanovANum_def (R z s : ℂ) :
    suleimanovANum R z s =
      997920 * Complex.I * (Real.sqrt 15 : ℂ) * (coeffA1 R * coeffB6 R z s + coeffB8 R z s) := by
  rfl

/-- Numerator coefficient `B_num = K (12789 / 220) (24 / 7) a₁ c₂` multiplying the derivative of
`₂F₁(-7/6, -1/6; 2/3; c₁)`. -/
def suleimanovBNum (R s : ℂ) : ℂ :=
  997920 * Complex.I * (Real.sqrt 15 : ℂ) * (12789 / 220) * (24 / 7) * coeffA1 R * coeffC2 R s

lemma suleimanovBNum_def (R s : ℂ) :
    suleimanovBNum R s =
      997920 * Complex.I * (Real.sqrt 15 : ℂ) * (12789 / 220) * (24 / 7) * coeffA1 R *
        coeffC2 R s := by rfl

/-- Denominator coefficient `B_den = -746029440 a₁ (b₅ + b₉)` multiplying the derivative of
`c₁^(1/3) ₂F₁(-5/6, 1/6; 4/3; c₁)`. -/
def suleimanovBDen (R s : ℂ) : ℂ :=
  -746029440 * coeffA1 R * (coeffB5 R + coeffB9 R s)

lemma suleimanovBDen_def (R s : ℂ) :
    suleimanovBDen R s = -746029440 * coeffA1 R * (coeffB5 R + coeffB9 R s) := by rfl

private lemma sqrt15_sq : ((Real.sqrt 15 : ℝ) : ℂ) ^ 2 = 15 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt21_sq : ((Real.sqrt 21 : ℝ) : ℂ) ^ 2 = 21 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt21_mul_sqrt15 :
    (Real.sqrt 21 : ℂ) * (Real.sqrt 15 : ℂ) = 3 * (Real.sqrt 35 : ℂ) := by
  have h : Real.sqrt 21 * Real.sqrt 15 = 3 * Real.sqrt 35 := by
    rw [← Real.sqrt_mul (by norm_num), show (21 : ℝ) * 15 = 3 ^ 2 * 35 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  exact_mod_cast h

private lemma sqrt35_eq_sqrt21_mul_sqrt15 :
    (Real.sqrt 35 : ℂ) = (Real.sqrt 21 : ℂ) * (Real.sqrt 15 : ℂ) / 3 := by
  rw [sqrt21_mul_sqrt15]; ring

/-- Product of `coeffB2 R s` and its branch-conjugate `coeffB2 R (-s)`. -/
theorem coeffB2_mul_neg {R s : ℂ} (hs : s ^ 2 = 3 * R ^ 4 - R ^ 2) :
    coeffB2 R s * coeffB2 R (-s) = 21 * (1 + 18 * R ^ 2) ^ 6 := by
  rw [coeffB2_def, coeffB2_def]
  have h21 := sqrt21_sq
  linear_combination (31968 * R ^ 6 - 8532 * R ^ 4 + 324 * R ^ 2 - 1) ^ 2 * h21 -
    (-83160 * R ^ 4 + 9576 * R ^ 2 - 126) ^ 2 * hs

/-- Rational cancellation reducing `coeffC1 R z s` to `coreCNum R s / coreCDen R z s`. -/
theorem coeffC1_eq_coreCNum_div_coreCDen {R z s : ℂ} (hs : s ^ 2 = 3 * R ^ 4 - R ^ 2)
    (hb1 : coeffB1 R z s ≠ 0) (hb2 : coeffB2 R s ≠ 0) :
    coeffC1 R z s = coreCNum R s / coreCDen R z s := by
  rw [coeffC1_def, coreCNum_def, coreCDen_def, div_eq_div_iff (mul_ne_zero hb1 hb2) hb1]
  have hid : -2993760 * Complex.I * (Real.sqrt 15 : ℂ) * coeffA1 R * coeffB3 R s =
      4 * (3 * R ^ 2 - 1) * (Complex.I * (Real.sqrt 15 : ℂ) * s) * coeffB2 R s := by
    rw [coeffA1_def, coeffB3_def, coeffA2_def, coeffA9_def, coeffB2_def]
    linear_combination 4 * (3 * R ^ 2 - 1) * Complex.I * (Real.sqrt 15 : ℂ) *
      (83160 * R ^ 4 - 9576 * R ^ 2 + 126) * hs
  rw [hid]; ring

/-- For real `R` with `1 / 3 < R ^ 2`, the discriminant `3 R^4 - R^2` is strictly positive. -/
lemma three_mul_pow_four_sub_sq_pos {R : ℝ} (hR : 1 / 3 < R ^ 2) :
    0 < 3 * R ^ 4 - R ^ 2 := by
  have h1 : 0 < R ^ 2 := by linarith
  have h2 : 0 < 3 * R ^ 2 - 1 := by linarith
  nlinarith

/-- For real `R` with `1 / 3 < R ^ 2`, `3 R^4 - R^2` lies in `Complex.slitPlane`. -/
lemma three_mul_pow_four_sub_sq_mem_slitPlane {R : ℝ} (hR : 1 / 3 < R ^ 2) :
    (3 * (R : ℂ) ^ 4 - (R : ℂ) ^ 2) ∈ Complex.slitPlane := by
  apply Or.inl
  rw [show 3 * (R : ℂ) ^ 4 - (R : ℂ) ^ 2 = ((3 * R ^ 4 - R ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]
  exact three_mul_pow_four_sub_sq_pos hR

/-- For real `R` with `1 / 3 < R ^ 2`, `branchSqrt (R : ℂ)` agrees with the positive real square
root of `3 R^4 - R^2`. -/
lemma branchSqrt_ofReal_eq {R : ℝ} (hR : 1 / 3 < R ^ 2) :
    branchSqrt (R : ℂ) = (Real.sqrt (3 * R ^ 4 - R ^ 2) : ℂ) := by
  have hnn : 0 ≤ 3 * R ^ 4 - R ^ 2 := (three_mul_pow_four_sub_sq_pos hR).le
  rw [branchSqrt_def, Real.sqrt_eq_rpow,
    show 3 * (R : ℂ) ^ 4 - (R : ℂ) ^ 2 = ((3 * R ^ 4 - R ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hnn]

/-- For real `R` with `1 / 3 < R ^ 2`, `coeffB2 (R : ℂ) (branchSqrt (R : ℂ)) ≠ 0`. -/
theorem coeffB2_ne_zero_of_real {R : ℝ} (hR : 1 / 3 < R ^ 2) :
    coeffB2 (R : ℂ) (branchSqrt (R : ℂ)) ≠ 0 := by
  have hprod := coeffB2_mul_neg (branchSqrt_sq (R : ℂ))
  intro h0
  rw [h0, zero_mul] at hprod
  have hne : (21 : ℂ) * (1 + 18 * (R : ℂ) ^ 2) ^ 6 ≠ 0 := by
    have hpos : 0 < 1 + 18 * R ^ 2 := by nlinarith
    rw [show 1 + 18 * (R : ℂ) ^ 2 = ((1 + 18 * R ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr hpos.ne'))
  exact hne hprod.symm

/-- For real `R, z` with `1 / 3 < R ^ 2`, `coreCDen (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))` has
strictly positive imaginary part. -/
theorem coreCDen_im_pos_of_real {R z : ℝ} (hR : 1 / 3 < R ^ 2) :
    0 < (coreCDen (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))).im := by
  rw [coreCDen_def, coeffB1_def, branchSqrt_ofReal_eq hR]
  have hsplit :
      2 * Complex.I * (Real.sqrt 15 : ℂ) * (Real.sqrt (3 * R ^ 4 - R ^ 2) : ℂ) *
          (3 * (R : ℂ) ^ 2 - 1) +
          126 * (R : ℂ) ^ 4 + 9 * (z : ℂ) * (R : ℂ) - 36 * (R : ℂ) ^ 2 =
        ((126 * R ^ 4 + 9 * z * R - 36 * R ^ 2 : ℝ) : ℂ) +
          ((2 * Real.sqrt 15 * Real.sqrt (3 * R ^ 4 - R ^ 2) * (3 * R ^ 2 - 1) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
  rw [hsplit, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
  have hs15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hsrad : 0 < Real.sqrt (3 * R ^ 4 - R ^ 2) :=
    Real.sqrt_pos.mpr (three_mul_pow_four_sub_sq_pos hR)
  have h3R : 0 < 3 * R ^ 2 - 1 := by linarith
  positivity

/-- For real `R, z` with `1 / 3 < R ^ 2`, `coeffB1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) ≠ 0`. -/
lemma coeffB1_ne_zero_of_real {R z : ℝ} (hR : 1 / 3 < R ^ 2) :
    coeffB1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) ≠ 0 := fun h0 ↦ by
  have him := coreCDen_im_pos_of_real (z := z) hR
  rw [coreCDen_def, h0, Complex.zero_im] at him
  exact lt_irrefl 0 him

/-- For real `R, z` with `1 / 3 < R ^ 2`, `coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))` has
strictly positive real part. -/
theorem coeffC1_re_pos_of_real {R z : ℝ} (hR : 1 / 3 < R ^ 2) :
    0 < (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))).re := by
  rw [coeffC1_eq_coreCNum_div_coreCDen (branchSqrt_sq (R : ℂ))
    (coeffB1_ne_zero_of_real hR) (coeffB2_ne_zero_of_real hR)]
  set Y : ℝ := 2 * (3 * R ^ 2 - 1) * Real.sqrt 15 * Real.sqrt (3 * R ^ 4 - R ^ 2)
  set X : ℝ := 126 * R ^ 4 + 9 * z * R - 36 * R ^ 2
  have hY_pos : 0 < Y := by
    have h3R : 0 < 3 * R ^ 2 - 1 := by linarith
    have hs15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
    have hsrad : 0 < Real.sqrt (3 * R ^ 4 - R ^ 2) :=
      Real.sqrt_pos.mpr (three_mul_pow_four_sub_sq_pos hR)
    dsimp only [Y]; positivity
  have hnum_eq : coreCNum (R : ℂ) (branchSqrt (R : ℂ)) = (2 * Y : ℂ) * Complex.I := by
    rw [coreCNum_def, branchSqrt_ofReal_eq hR]; dsimp only [Y]; push_cast; ring
  have hden_eq : coreCDen (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) = (X : ℂ) + (Y : ℂ) * Complex.I := by
    rw [coreCDen_def, coeffB1_def, branchSqrt_ofReal_eq hR]; dsimp only [X, Y]; push_cast; ring
  rw [hnum_eq, hden_eq, Complex.div_re]
  have hnormSq_pos : 0 < Complex.normSq ((X : ℂ) + (Y : ℂ) * Complex.I) := by
    rw [Complex.normSq_add_mul_I]; positivity
  have hre : ((2 * Y : ℂ) * Complex.I).re * ((X : ℂ) + (Y : ℂ) * Complex.I).re /
      Complex.normSq ((X : ℂ) + (Y : ℂ) * Complex.I) +
      ((2 * Y : ℂ) * Complex.I).im * ((X : ℂ) + (Y : ℂ) * Complex.I).im /
      Complex.normSq ((X : ℂ) + (Y : ℂ) * Complex.I) =
      2 * Y ^ 2 / Complex.normSq ((X : ℂ) + (Y : ℂ) * Complex.I) := by
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]; ring
  rw [hre]; positivity

/-- For real `R, z` with `1 / 3 < R ^ 2`, `coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))` lies
in `Complex.slitPlane`. -/
theorem coeffC1_mem_slitPlane_of_real {R z : ℝ} (hR : 1 / 3 < R ^ 2) :
    coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) ∈ Complex.slitPlane :=
  Or.inl (coeffC1_re_pos_of_real hR)

/-- For real `R` with `1 / 3 < R ^ 2`, `coreB0 (R : ℂ) ≠ 0`. -/
theorem coreB0_ne_zero_of_real {R : ℝ} (hR : 1 / 3 < R ^ 2) : coreB0 (R : ℂ) ≠ 0 := by
  rw [coreB0_def, show 54 * (R : ℂ) ^ 4 - 21 * (R : ℂ) ^ 2 + 1 =
      (3 * (R : ℂ) ^ 2 - 1) * (18 * (R : ℂ) ^ 2 - 1) by ring]
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by nlinarith)
  have h3_ne : 3 * (R : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show 3 * (R : ℂ) ^ 2 - 1 = ((3 * R ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h18_ne : 18 * (R : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show 18 * (R : ℂ) ^ 2 - 1 = ((18 * R ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hR_ne) (mul_ne_zero h3_ne h18_ne)

/-- Exact polynomial identity governing the real part of `coeffC2` on `1 / 3 < R ^ 2`. -/
theorem coeffC2_norm_identity (R : ℂ) :
    25 * coeffA6 R * coeffA4 R ^ 2 - 21 * coeffA1 R ^ 2 * coeffA7 R ^ 2 =
      25 / 13458529728 * coeffA1 R * (1 + 18 * R ^ 2) ^ 7 := by
  rw [coeffA6_def, coeffA4_def, coeffA1_def, coeffA7_def]
  ring

private lemma coeffA4_real_pos {R : ℝ} (hR : 1 / 3 < R ^ 2) :
    0 < R ^ 6 - 55 / 174 * R ^ 4 + 19 / 1044 * R ^ 2 - 1 / 6264 := by
  set w : ℝ := R ^ 2 - 1 / 3
  have hw : 0 < w := sub_pos.mpr hR
  rw [show R ^ 6 - 55 / 174 * R ^ 4 + 19 / 1044 * R ^ 2 - 1 / 6264 =
      49 / 6264 + 49 / 348 * w + 119 / 174 * w ^ 2 + w ^ 3 by dsimp only [w]; ring]
  positivity

private lemma coeffA7_real_neg {R : ℝ} (hR : 1 / 3 < R ^ 2) :
    -(2665 / 1421) * R ^ 6 + 2515 / 8526 * R ^ 4 - 125 / 17052 * R ^ 2 + 5 / 306936 < 0 := by
  set w : ℝ := R ^ 2 - 1 / 3
  have hw : 0 < w := sub_pos.mpr hR
  rw [show -(2665 / 1421) * R ^ 6 + 2515 / 8526 * R ^ 4 - 125 / 17052 * R ^ 2 + 5 / 306936 =
      -(245 / 6264 + 455 / 1044 * w + 275 / 174 * w ^ 2 + 2665 / 1421 * w ^ 3) by
      dsimp only [w]; ring]
  linarith [show 0 < 245 / 6264 + 455 / 1044 * w + 275 / 174 * w ^ 2 + 2665 / 1421 * w ^ 3 by
    positivity]

/-- For real `R` with `1 / 3 < R ^ 2`, `coeffC2 (R : ℂ) (branchSqrt (R : ℂ))` has strictly
positive real part. -/
theorem coeffC2_re_pos_of_real {R : ℝ} (hR : 1 / 3 < R ^ 2) :
    0 < (coeffC2 (R : ℂ) (branchSqrt (R : ℂ))).re := by
  rw [coeffC2_def, coeffB4_def, coeffA1_def, coeffA4_def, coeffA5_def, coeffA7_def,
    branchSqrt_ofReal_eq hR]
  set sR : ℝ := Real.sqrt (3 * R ^ 4 - R ^ 2)
  set a1R : ℝ := R ^ 2 - 1 / 3
  set a4R : ℝ := R ^ 6 - 55 / 174 * R ^ 4 + 19 / 1044 * R ^ 2 - 1 / 6264
  set a5R : ℝ := R ^ 6 - 503 / 3198 * R ^ 4 + 25 / 6396 * R ^ 2 - 1 / 115128
  set a7R : ℝ := -(2665 / 1421) * R ^ 6 + 2515 / 8526 * R ^ 4 - 125 / 17052 * R ^ 2 + 5 / 306936
  have hsplit :
      (sR : ℂ) * (-(533 / 1421) * Complex.I * (Real.sqrt 35 : ℂ) * ((R : ℂ) ^ 2 - 1 / 3) *
            ((R : ℂ) ^ 6 - 503 / 3198 * (R : ℂ) ^ 4 + 25 / 6396 * (R : ℂ) ^ 2 - 1 / 115128) +
          5 * ((R : ℂ) ^ 6 - 55 / 174 * (R : ℂ) ^ 4 + 19 / 1044 * (R : ℂ) ^ 2 - 1 / 6264) *
            (R : ℂ) ^ 2) +
        ((R : ℂ) ^ 2 - 1 / 3) * (R : ℂ) ^ 2 *
          ((Real.sqrt 21 : ℂ) *
              (-(2665 / 1421) * (R : ℂ) ^ 6 + 2515 / 8526 * (R : ℂ) ^ 4 -
                125 / 17052 * (R : ℂ) ^ 2 + 5 / 306936) +
            Complex.I * (Real.sqrt 15 : ℂ) *
              ((R : ℂ) ^ 6 - 55 / 174 * (R : ℂ) ^ 4 + 19 / 1044 * (R : ℂ) ^ 2 - 1 / 6264)) =
        ((R ^ 2 * (5 * sR * a4R + Real.sqrt 21 * a1R * a7R) : ℝ) : ℂ) +
          ((-(533 / 1421) * sR * Real.sqrt 35 * a1R * a5R +
              a1R * R ^ 2 * Real.sqrt 15 * a4R : ℝ) : ℂ) * Complex.I := by
    dsimp only [a1R, a4R, a5R, a7R]; push_cast; ring
  rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hsR_pos : 0 < sR := Real.sqrt_pos.mpr (three_mul_pow_four_sub_sq_pos hR)
  have ha1_pos : 0 < a1R := sub_pos.mpr hR
  have ha4_pos : 0 < a4R := coeffA4_real_pos hR
  have ha7_neg : a7R < 0 := coeffA7_real_neg hR
  have hs21_pos : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  have hP_pos : 0 < 5 * sR * a4R := by positivity
  have hQ_pos : 0 < -(Real.sqrt 21 * a1R * a7R) := by
    have : Real.sqrt 21 * a1R * a7R < 0 := mul_neg_of_pos_of_neg (mul_pos hs21_pos ha1_pos) ha7_neg
    linarith
  have hdiff_sq : (5 * sR * a4R) ^ 2 - (-(Real.sqrt 21 * a1R * a7R)) ^ 2 =
      25 / 13458529728 * a1R * (1 + 18 * R ^ 2) ^ 7 := by
    have hsR_sq : sR ^ 2 = 3 * R ^ 4 - R ^ 2 := Real.sq_sqrt (three_mul_pow_four_sub_sq_pos hR).le
    have hs21_sq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
    calc (5 * sR * a4R) ^ 2 - (-(Real.sqrt 21 * a1R * a7R)) ^ 2
        = 25 * sR ^ 2 * a4R ^ 2 - Real.sqrt 21 ^ 2 * a1R ^ 2 * a7R ^ 2 := by ring
      _ = 25 * (3 * R ^ 4 - R ^ 2) * a4R ^ 2 - 21 * a1R ^ 2 * a7R ^ 2 := by rw [hsR_sq, hs21_sq]
      _ = 25 / 13458529728 * a1R * (1 + 18 * R ^ 2) ^ 7 := by dsimp only [a1R, a4R, a7R]; ring
  have hdiff_pos : 0 < (5 * sR * a4R) ^ 2 - (-(Real.sqrt 21 * a1R * a7R)) ^ 2 := by
    rw [hdiff_sq]; positivity
  have hQ_lt_P : -(Real.sqrt 21 * a1R * a7R) < 5 * sR * a4R := by nlinarith
  have hR2_pos : 0 < R ^ 2 := by linarith
  exact mul_pos hR2_pos (by linarith)

/-- For real `R` with `1 / 3 < R ^ 2`, `coeffC2 (R : ℂ) (branchSqrt (R : ℂ)) ≠ 0`. -/
lemma coeffC2_ne_zero_of_real {R : ℝ} (hR : 1 / 3 < R ^ 2) :
    coeffC2 (R : ℂ) (branchSqrt (R : ℂ)) ≠ 0 := fun h0 ↦ by
  have hre := coeffC2_re_pos_of_real hR
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- For real `R` with `1 / 3 < R ^ 2`, `suleimanovBNum (R : ℂ) (branchSqrt (R : ℂ)) ≠ 0`. -/
theorem suleimanovBNum_ne_zero_of_real {R : ℝ} (hR : 1 / 3 < R ^ 2) :
    suleimanovBNum (R : ℂ) (branchSqrt (R : ℂ)) ≠ 0 := by
  rw [suleimanovBNum_def, coeffA1_def]
  have hs15_ne : (Real.sqrt 15 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 15)).ne'
  have ha1_ne : (R : ℂ) ^ 2 - 1 / 3 ≠ 0 := by
    rw [show (R : ℂ) ^ 2 - 1 / 3 = ((R ^ 2 - 1 / 3 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hR).ne'
  have hpre : 997920 * Complex.I * (Real.sqrt 15 : ℂ) * (12789 / 220) * (24 / 7) *
      ((R : ℂ) ^ 2 - 1 / 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      hs15_ne) (by norm_num)) (by norm_num)) ha1_ne
  exact mul_ne_zero hpre (coeffC2_ne_zero_of_real hR)

/-- Operator alignment identity `B_den = 2 * B_num`. -/
theorem suleimanovBDen_eq_two_mul_suleimanovBNum {R s : ℂ} :
    suleimanovBDen R s = 2 * suleimanovBNum R s := by
  rw [suleimanovBDen_def, suleimanovBNum_def, coeffB5_def, coeffB9_def, coeffC2_def, coeffB4_def,
    coeffA1_def, coeffA4_def, coeffA5_def, coeffA7_def, sqrt35_eq_sqrt21_mul_sqrt15]
  ring_nf
  simp only [Complex.I_sq, sqrt15_sq]
  ring

/-- Operator alignment identity `cN * b₇ + 248676480 * cD * a₁ * (b₅ + b₉) = 2 * cN * A_num`
assuming `s ^ 2 = 3 * R ^ 4 - R ^ 2`. -/
theorem coreCNum_mul_den_eq {R z s : ℂ} (hs : s ^ 2 = 3 * R ^ 4 - R ^ 2) :
    coreCNum R s * coeffB7 R z s +
        248676480 * coreCDen R z s * coeffA1 R * (coeffB5 R + coeffB9 R s) =
      2 * coreCNum R s * suleimanovANum R z s := by
  have hs4 : s ^ 4 = (3 * R ^ 4 - R ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]
  have hs15_3 : (Real.sqrt 15 : ℂ) ^ 3 = 15 * (Real.sqrt 15 : ℂ) := by
    rw [pow_succ, sqrt15_sq]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [coreCNum_def, coeffB7_def, coeffB7With_def, coreCDen_def, coeffB1_def, coeffB5_def,
    coeffB9_def, suleimanovANum_def, coeffB6_def, coeffB6With_def, coeffB8_def,
    coeffA1_def, coeffA2_def, coeffA3_def, coeffA4_def, coeffA5_def, coeffA9_def, coeffA10_def,
    coeffA11_def, sqrt35_eq_sqrt21_mul_sqrt15]
  ring_nf
  simp only [Complex.I_sq, hI3, sqrt15_sq, hs15_3, hs, hs4]
  ring

/-- Operator alignment identity `A_num * B₀ = B_num * A₀` assuming `s ^ 2 = 3 * R ^ 4 - R ^ 2`. -/
theorem suleimanovANum_mul_coreB0_eq {R z s : ℂ} (hs : s ^ 2 = 3 * R ^ 4 - R ^ 2) :
    suleimanovANum R z s * coreB0 R = suleimanovBNum R s * coreA0 R z s := by
  have hs3 : s ^ 3 = s * (3 * R ^ 4 - R ^ 2) := by rw [pow_succ, hs]; ring
  have hs15_3 : (Real.sqrt 15 : ℂ) ^ 3 = 15 * (Real.sqrt 15 : ℂ) := by
    rw [pow_succ, sqrt15_sq]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [suleimanovANum_def, coeffB6_def, coeffB6With_def, coeffB8_def, coreB0_def,
    suleimanovBNum_def, coeffC2_def, coeffB4_def, coreA0_def, coeffA1_def, coeffA2_def,
    coeffA3_def, coeffA4_def, coeffA5_def, coeffA7_def, coeffA9_def, coeffA10_def,
    sqrt35_eq_sqrt21_mul_sqrt15]
  ring_nf
  simp only [Complex.I_sq, hI3, sqrt15_sq, hs15_3, hs, hs3]
  ring

/-- Pfaff conjugation polynomial identity parameterized by `T` satisfying
`T ^ 2 = -15 * (3 * R ^ 4 - R ^ 2)`. -/
theorem coreA0_pfaff_poly_of_sq {R z T : ℂ} (hT : T ^ 2 = -15 * (3 * R ^ 4 - R ^ 2)) :
    (10 * R * (72 * R ^ 4 - 24 * R ^ 2 + 1) + 45 * R ^ 2 * z +
        (2 * R * (1 - 6 * R ^ 2) - 3 * z) * T) *
      (coreB0 R *
          ((2 * (3 * R ^ 2 - 1) * T + 126 * R ^ 4 + 9 * z * R - 36 * R ^ 2) -
            4 * (3 * R ^ 2 - 1) * T) -
        6 * (4 * (3 * R ^ 2 - 1) * T) *
          (10 * R * (72 * R ^ 4 - 24 * R ^ 2 + 1) + 45 * R ^ 2 * z -
            (2 * R * (1 - 6 * R ^ 2) - 3 * z) * T)) =
      coreB0 R * (2 * (3 * R ^ 2 - 1) * T + 126 * R ^ 4 + 9 * z * R - 36 * R ^ 2) *
        (10 * R * (72 * R ^ 4 - 24 * R ^ 2 + 1) + 45 * R ^ 2 * z -
          (2 * R * (1 - 6 * R ^ 2) - 3 * z) * T) := by
  have hT3 : T ^ 3 = T * (-15 * (3 * R ^ 4 - R ^ 2)) := by rw [pow_succ, hT]; ring
  rw [coreB0_def]
  ring_nf
  simp only [hT, hT3]
  ring

/-- Pfaff conjugation polynomial identity for `coreA0`, `coreB0`, `coreCNum`, `coreCDen`
assuming `s ^ 2 = 3 * R ^ 4 - R ^ 2`. -/
theorem coreA0_pfaff_poly {R z s : ℂ} (hs : s ^ 2 = 3 * R ^ 4 - R ^ 2) :
    coreA0 R z s *
        (coreB0 R * (coreCDen R z s - coreCNum R s) - 6 * coreCNum R s * coreA0 R z (-s)) =
      coreB0 R * coreCDen R z s * coreA0 R z (-s) := by
  have hT : (Complex.I * (Real.sqrt 15 : ℂ) * s) ^ 2 = -15 * (3 * R ^ 4 - R ^ 2) := by
    calc (Complex.I * (Real.sqrt 15 : ℂ) * s) ^ 2
        = Complex.I ^ 2 * (Real.sqrt 15 : ℂ) ^ 2 * s ^ 2 := by ring
      _ = -15 * (3 * R ^ 4 - R ^ 2) := by rw [Complex.I_sq, sqrt15_sq, hs]; ring
  have h := coreA0_pfaff_poly_of_sq (R := R) (z := z) hT
  simp only [coreA0_def, coreCDen_def, coeffB1_def, coreCNum_def]
  linear_combination h

/-- Algebraic form of `coreCNum` in terms of `T = i √15 s`. -/
def coreCNumT (R T : ℂ) : ℂ := 4 * (3 * R ^ 2 - 1) * T

lemma coreCNumT_def (R T : ℂ) : coreCNumT R T = 4 * (3 * R ^ 2 - 1) * T := by rfl

/-- Algebraic form of `coreCDen` in terms of `T = i √15 s`. -/
def coreCDenT (R z T : ℂ) : ℂ :=
  2 * (3 * R ^ 2 - 1) * T + 126 * R ^ 4 + 9 * z * R - 36 * R ^ 2

lemma coreCDenT_def (R z T : ℂ) :
    coreCDenT R z T = 2 * (3 * R ^ 2 - 1) * T + 126 * R ^ 4 + 9 * z * R - 36 * R ^ 2 := by rfl

/-- Algebraic form of `coreA0` in terms of `T = i √15 s`. -/
def coreA0T (R z T : ℂ) : ℂ :=
  10 * R * (72 * R ^ 4 - 24 * R ^ 2 + 1) + 45 * R ^ 2 * z + (2 * R * (1 - 6 * R ^ 2) - 3 * z) * T

lemma coreA0T_def (R z T : ℂ) :
    coreA0T R z T =
      10 * R * (72 * R ^ 4 - 24 * R ^ 2 + 1) + 45 * R ^ 2 * z +
        (2 * R * (1 - 6 * R ^ 2) - 3 * z) * T := by rfl

/-- Scaled derivative `R (3 R^2 - 1) kudashevNum(R, z) * (d/dR) coreCNum` along the Abel ODE. -/
def coreCNumDeriv (R z T : ℂ) : ℂ :=
  R * (3 * R ^ 2 - 1) * kudashevNum R z * (24 * R * T) +
    (6 * R ^ 2 - 1) * kudashevNum R z * T * (4 * (3 * R ^ 2 - 1))

lemma coreCNumDeriv_def (R z T : ℂ) :
    coreCNumDeriv R z T =
      R * (3 * R ^ 2 - 1) * kudashevNum R z * (24 * R * T) +
        (6 * R ^ 2 - 1) * kudashevNum R z * T * (4 * (3 * R ^ 2 - 1)) := by rfl

/-- Scaled derivative `R (3 R^2 - 1) kudashevNum(R, z) * (d/dR) coreCDen` along the Abel ODE. -/
def coreCDenDeriv (R z T : ℂ) : ℂ :=
  R * (3 * R ^ 2 - 1) * kudashevNum R z * (12 * R * T + 504 * R ^ 3 + 9 * z - 72 * R) +
    R * (3 * R ^ 2 - 1) * abelRHS R z * (9 * R) +
    (6 * R ^ 2 - 1) * kudashevNum R z * T * (2 * (3 * R ^ 2 - 1))

lemma coreCDenDeriv_def (R z T : ℂ) :
    coreCDenDeriv R z T =
      R * (3 * R ^ 2 - 1) * kudashevNum R z * (12 * R * T + 504 * R ^ 3 + 9 * z - 72 * R) +
        R * (3 * R ^ 2 - 1) * abelRHS R z * (9 * R) +
        (6 * R ^ 2 - 1) * kudashevNum R z * T * (2 * (3 * R ^ 2 - 1)) := by rfl

/-- Scaled derivative `R (3 R^2 - 1) kudashevNum(R, z) * (d/dR) coreA0` along the Abel ODE. -/
def coreA0Deriv (R z T : ℂ) : ℂ :=
  R * (3 * R ^ 2 - 1) * kudashevNum R z *
      (3600 * R ^ 4 - 720 * R ^ 2 + 10 + 90 * R * z + (2 - 36 * R ^ 2) * T) +
    R * (3 * R ^ 2 - 1) * abelRHS R z * (45 * R ^ 2 - 3 * T) +
    (6 * R ^ 2 - 1) * kudashevNum R z * T * (2 * R * (1 - 6 * R ^ 2) - 3 * z)

lemma coreA0Deriv_def (R z T : ℂ) :
    coreA0Deriv R z T =
      R * (3 * R ^ 2 - 1) * kudashevNum R z *
          (3600 * R ^ 4 - 720 * R ^ 2 + 10 + 90 * R * z + (2 - 36 * R ^ 2) * T) +
        R * (3 * R ^ 2 - 1) * abelRHS R z * (45 * R ^ 2 - 3 * T) +
        (6 * R ^ 2 - 1) * kudashevNum R z * T * (2 * R * (1 - 6 * R ^ 2) - 3 * z) := by rfl

/-- Scaled derivative `R (3 R^2 - 1) kudashevNum(R, z) * (d/dR) coreB0` along the Abel ODE. -/
def coreB0Deriv (R z : ℂ) : ℂ :=
  R * (3 * R ^ 2 - 1) * kudashevNum R z * (-16200 * R ^ 4 + 3780 * R ^ 2 - 60)

lemma coreB0Deriv_def (R z : ℂ) :
    coreB0Deriv R z =
      R * (3 * R ^ 2 - 1) * kudashevNum R z * (-16200 * R ^ 4 + 3780 * R ^ 2 - 60) := by rfl

/-- Exact Riccati differential polynomial identity underlying the invariance of
`suleimanovFirstIntegral` along solutions of the Abel ODE. -/
theorem riccati_poly_identity {R z T : ℂ} (hT : T ^ 2 = -15 * (3 * R ^ 4 - R ^ 2)) :
    36 * coreCNumT R T * coreCDenT R z T ^ 2 * (coreCDenT R z T - coreCNumT R T) *
        (coreB0 R * coreA0Deriv R z T - coreA0T R z T * coreB0Deriv R z) +
      (coreCNumDeriv R z T * coreCDenT R z T - coreCNumT R T * coreCDenDeriv R z T) *
        (7 * coreB0 R ^ 2 * coreCDenT R z T ^ 2 -
          36 * coreA0T R z T ^ 2 * coreCNumT R T * (coreCDenT R z T - coreCNumT R T) +
          12 * coreA0T R z T * coreB0 R * coreCDenT R z T *
            (2 * coreCDenT R z T + coreCNumT R T)) = 0 := by
  set Δ : ℂ := -15 * (3 * R ^ 4 - R ^ 2)
  set X : ℂ := 126 * R ^ 4 + 9 * z * R - 36 * R ^ 2
  set cD₁ : ℂ := 2 * (3 * R ^ 2 - 1)
  set cN₁ : ℂ := 4 * (3 * R ^ 2 - 1)
  set A₀₀ : ℂ := 10 * R * (72 * R ^ 4 - 24 * R ^ 2 + 1) + 45 * R ^ 2 * z
  set A₀₁ : ℂ := 2 * R * (1 - 6 * R ^ 2) - 3 * z
  set B₀ : ℂ := coreB0 R
  set dcN₁ : ℂ := R * (3 * R ^ 2 - 1) * kudashevNum R z * (24 * R) +
      (6 * R ^ 2 - 1) * kudashevNum R z * (4 * (3 * R ^ 2 - 1))
  set dcD₀ : ℂ := R * (3 * R ^ 2 - 1) * kudashevNum R z * (504 * R ^ 3 + 9 * z - 72 * R) +
      R * (3 * R ^ 2 - 1) * abelRHS R z * (9 * R)
  set DA₀₀ : ℂ := R * (3 * R ^ 2 - 1) * kudashevNum R z *
      (3600 * R ^ 4 - 720 * R ^ 2 + 10 + 90 * R * z) +
      R * (3 * R ^ 2 - 1) * abelRHS R z * (45 * R ^ 2)
  set DA₀₁ : ℂ := R * (3 * R ^ 2 - 1) * kudashevNum R z * (2 - 36 * R ^ 2) +
      R * (3 * R ^ 2 - 1) * abelRHS R z * (-3) +
      (6 * R ^ 2 - 1) * kudashevNum R z * (2 * R * (1 - 6 * R ^ 2) - 3 * z)
  set DB₀ : ℂ := coreB0Deriv R z
  have hquad : ∀ a0 a1 b0 b1 : ℂ,
      (a0 + a1 * T) * (b0 + b1 * T) = (a0 * b0 + a1 * b1 * Δ) + (a0 * b1 + a1 * b0) * T :=
    fun a0 a1 b0 b1 ↦ by linear_combination a1 * b1 * hT
  have hcN : coreCNumT R T = cN₁ * T := by rw [coreCNumT_def]
  have hcD : coreCDenT R z T = X + cD₁ * T := by rw [coreCDenT_def]; ring
  have hcD_sub : coreCDenT R z T - coreCNumT R T = X - cD₁ * T := by
    rw [coreCDenT_def, coreCNumT_def]; ring
  have hcD_pm : (X + cD₁ * T) * (X - cD₁ * T) = X ^ 2 - cD₁ ^ 2 * Δ := by
    linear_combination -cD₁ ^ 2 * hT
  have hP0 : 36 * coreCNumT R T * coreCDenT R z T ^ 2 * (coreCDenT R z T - coreCNumT R T) =
      (36 * cN₁ * cD₁ * Δ * (X ^ 2 - cD₁ ^ 2 * Δ)) +
        (36 * cN₁ * X * (X ^ 2 - cD₁ ^ 2 * Δ)) * T := by
    rw [hcD_sub, hcN, hcD,
      show 36 * (cN₁ * T) * (X + cD₁ * T) ^ 2 * (X - cD₁ * T) =
        36 * (cN₁ * T) * (X + cD₁ * T) * ((X + cD₁ * T) * (X - cD₁ * T)) by ring, hcD_pm]
    linear_combination 36 * cN₁ * cD₁ * (X ^ 2 - cD₁ ^ 2 * Δ) * hT
  have hQ1 : B₀ * coreA0Deriv R z T - coreA0T R z T * DB₀ =
      (B₀ * DA₀₀ - A₀₀ * DB₀) + (B₀ * DA₀₁ - A₀₁ * DB₀) * T := by
    rw [coreA0Deriv_def, coreA0T_def]; dsimp only [B₀, DA₀₀, DA₀₁, A₀₀, A₀₁, DB₀]; ring
  have hQ2 : coreCNumDeriv R z T * coreCDenT R z T - coreCNumT R T * coreCDenDeriv R z T =
      0 + (dcN₁ * X - cN₁ * dcD₀) * T := by
    rw [coreCNumDeriv_def, coreCDenT_def, coreCNumT_def, coreCDenDeriv_def]
    dsimp only [dcN₁, X, cN₁, dcD₀]; ring
  set q3₀ : ℂ := 7 * B₀ ^ 2 * (X ^ 2 + cD₁ ^ 2 * Δ) -
      36 * (A₀₀ ^ 2 + A₀₁ ^ 2 * Δ) * (-cN₁ * cD₁ * Δ) - 36 * (2 * A₀₀ * A₀₁) * (cN₁ * X) * Δ +
      12 * B₀ * (A₀₀ * (2 * X ^ 2 + 4 * cD₁ ^ 2 * Δ) + A₀₁ * (6 * X * cD₁) * Δ)
  set q3₁ : ℂ := 7 * B₀ ^ 2 * (2 * X * cD₁) - 36 * (A₀₀ ^ 2 + A₀₁ ^ 2 * Δ) * (cN₁ * X) -
      36 * (2 * A₀₀ * A₀₁) * (-cN₁ * cD₁ * Δ) +
      12 * B₀ * (A₀₀ * (6 * X * cD₁) + A₀₁ * (2 * X ^ 2 + 4 * cD₁ ^ 2 * Δ))
  have hcD_sq : coreCDenT R z T ^ 2 = (X ^ 2 + cD₁ ^ 2 * Δ) + (2 * X * cD₁) * T := by
    rw [hcD]; linear_combination cD₁ ^ 2 * hT
  have hA0_sq : coreA0T R z T ^ 2 = (A₀₀ ^ 2 + A₀₁ ^ 2 * Δ) + (2 * A₀₀ * A₀₁) * T := by
    rw [coreA0T_def]; dsimp only [A₀₀, A₀₁]; linear_combination A₀₁ ^ 2 * hT
  have hcNcD : coreCNumT R T * (coreCDenT R z T - coreCNumT R T) =
      (-cN₁ * cD₁ * Δ) + (cN₁ * X) * T := by
    rw [hcD_sub, hcN]; linear_combination -cN₁ * cD₁ * hT
  have hcD_mul : coreCDenT R z T * (2 * coreCDenT R z T + coreCNumT R T) =
      (2 * X ^ 2 + 4 * cD₁ ^ 2 * Δ) + (6 * X * cD₁) * T := by
    rw [hcD, hcN]; linear_combination 4 * cD₁ ^ 2 * hT
  have hA0_eq : coreA0T R z T = A₀₀ + A₀₁ * T := by rw [coreA0T_def]
  have hQ3 :
      7 * B₀ ^ 2 * coreCDenT R z T ^ 2 -
          36 * coreA0T R z T ^ 2 * coreCNumT R T * (coreCDenT R z T - coreCNumT R T) +
          12 * coreA0T R z T * B₀ * coreCDenT R z T * (2 * coreCDenT R z T + coreCNumT R T) =
        q3₀ + q3₁ * T := by
    rw [show 36 * coreA0T R z T ^ 2 * coreCNumT R T * (coreCDenT R z T - coreCNumT R T) =
        36 * (coreA0T R z T ^ 2 * (coreCNumT R T * (coreCDenT R z T - coreCNumT R T))) by ring,
      show 12 * coreA0T R z T * B₀ * coreCDenT R z T * (2 * coreCDenT R z T + coreCNumT R T) =
        12 * B₀ * (coreA0T R z T * (coreCDenT R z T * (2 * coreCDenT R z T + coreCNumT R T))) by
          ring,
      hcD_sq, hcNcD, hA0_sq, hcD_mul, hA0_eq,
      hquad (A₀₀ ^ 2 + A₀₁ ^ 2 * Δ) (2 * A₀₀ * A₀₁) (-cN₁ * cD₁ * Δ) (cN₁ * X),
      hquad A₀₀ A₀₁ (2 * X ^ 2 + 4 * cD₁ ^ 2 * Δ) (6 * X * cD₁)]
    dsimp only [q3₀, q3₁]; ring
  rw [hP0, hQ1, hQ2, hQ3,
    hquad (36 * cN₁ * cD₁ * Δ * (X ^ 2 - cD₁ ^ 2 * Δ)) (36 * cN₁ * X * (X ^ 2 - cD₁ ^ 2 * Δ))
      (B₀ * DA₀₀ - A₀₀ * DB₀) (B₀ * DA₀₁ - A₀₁ * DB₀),
    hquad 0 (dcN₁ * X - cN₁ * dcD₀) q3₀ q3₁]
  set p0₀ : ℂ := 36 * cN₁ * cD₁ * Δ * (X ^ 2 - cD₁ ^ 2 * Δ)
  set p0₁ : ℂ := 36 * cN₁ * X * (X ^ 2 - cD₁ ^ 2 * Δ)
  set q1₀ : ℂ := B₀ * DA₀₀ - A₀₀ * DB₀
  set q1₁ : ℂ := B₀ * DA₀₁ - A₀₁ * DB₀
  set q2₁ : ℂ := dcN₁ * X - cN₁ * dcD₀
  have hzero0 : p0₀ * q1₀ + (p0₁ * q1₁ + q2₁ * q3₁) * Δ = 0 := by
    dsimp only [p0₀, p0₁, q1₀, q1₁, q2₁, q3₁, Δ, X, cD₁, cN₁, A₀₀, A₀₁, B₀, dcN₁, dcD₀, DA₀₀,
      DA₀₁, DB₀, coreB0, coreB0Deriv, kudashevNum, abelRHS]
    ring
  have hzero1 : p0₀ * q1₁ + p0₁ * q1₀ + q2₁ * q3₀ = 0 := by
    dsimp only [p0₀, p0₁, q1₀, q1₁, q2₁, q3₀, Δ, X, cD₁, cN₁, A₀₀, A₀₁, B₀, dcN₁, dcD₀, DA₀₀,
      DA₀₁, DB₀, coreB0, coreB0Deriv, kudashevNum, abelRHS]
    ring
  linear_combination hzero0 + T * hzero1

/-- Riccati differential polynomial identity specialized to `T = i √15 s` with
`s ^ 2 = 3 R^4 - R^2`. -/
theorem riccati_poly_identity_of_sq {R z s : ℂ} (hs : s ^ 2 = 3 * R ^ 4 - R ^ 2) :
    36 * coreCNum R s * coreCDen R z s ^ 2 * (coreCDen R z s - coreCNum R s) *
        (coreB0 R * coreA0Deriv R z (Complex.I * (Real.sqrt 15 : ℂ) * s) -
          coreA0 R z s * coreB0Deriv R z) +
      (coreCNumDeriv R z (Complex.I * (Real.sqrt 15 : ℂ) * s) * coreCDen R z s -
          coreCNum R s * coreCDenDeriv R z (Complex.I * (Real.sqrt 15 : ℂ) * s)) *
        (7 * coreB0 R ^ 2 * coreCDen R z s ^ 2 -
          36 * coreA0 R z s ^ 2 * coreCNum R s * (coreCDen R z s - coreCNum R s) +
          12 * coreA0 R z s * coreB0 R * coreCDen R z s *
            (2 * coreCDen R z s + coreCNum R s)) = 0 := by
  have hT : (Complex.I * (Real.sqrt 15 : ℂ) * s) ^ 2 = -15 * (3 * R ^ 4 - R ^ 2) := by
    calc (Complex.I * (Real.sqrt 15 : ℂ) * s) ^ 2
        = Complex.I ^ 2 * (Real.sqrt 15 : ℂ) ^ 2 * s ^ 2 := by ring
      _ = -15 * (3 * R ^ 4 - R ^ 2) := by rw [Complex.I_sq, sqrt15_sq, hs]; ring
  have h := riccati_poly_identity (R := R) (z := z) hT
  simp only [coreCNumT_def, coreCDenT_def, coreA0T_def] at h
  simp only [coreCNum_def, coreCDen_def, coeffB1_def, coreA0_def]
  linear_combination h

end Papers.arxiv_2109_06512
