module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Caldararu, Yunfan He, Shengyuan Huang, "Moonshine at Landau-Ginzburg points",
arXiv:2107.12405v1, https://arxiv.org/abs/2107.12405 (DOI: https://doi.org/10.1090/proc/16667).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

import PaperLib.NumberTheory.ModularForms.FrickeHypergeometric
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula

/-!
# Modular Forms and Klein's `j`-Invariant Along the Fundamental Domain Boundary Rays

This module establishes the real-analytic geometry of the level-one Eisenstein series `E₄`, `E₆`,
the modular discriminant `Δ`, and Klein's modular invariant `j` along the two vertical boundary rays
of the standard `SL₂(ℤ)` fundamental domain:

* the **square ray** `sqRay y _ = i y` for `y > 1`, terminating at `i` (`j = 1728`), and
* the **hexagonal ray** `hexRay y _ = 1/2 + i y` for `y > √3 / 2`, terminating at `ρ + 1` (`j = 0`).

## Main declarations

* `Papers.arxiv_2107_12405.sqRay`, `Papers.arxiv_2107_12405.hexRay`:
  points on the two vertical boundary rays in `ℍ`.
* `Papers.arxiv_2107_12405.E₄_sqRay_ne_zero`,
  `Papers.arxiv_2107_12405.E₆_sqRay_ne_zero`,
  `Papers.arxiv_2107_12405.E₄_hexRay_ne_zero`,
  `Papers.arxiv_2107_12405.E₆_hexRay_ne_zero`: non-vanishing via the valence formula.
* Real-valuedness (`*.im = 0`) and strict sign properties of `E₄`, `E₆`, `Δ`, and `j` along both
  rays.
* `Papers.arxiv_2107_12405.jSqRay`, `Papers.arxiv_2107_12405.jHexRay`,
  `Papers.arxiv_2107_12405.E₄SqRay`, `Papers.arxiv_2107_12405.E₆SqRay`,
  `Papers.arxiv_2107_12405.E₄HexRay`,
  `Papers.arxiv_2107_12405.E₆HexRay`: real-valued ray functions, together with
  derivatives, strict monotonicity (`StrictMonoOn jSqRay (Set.Ioi 1)` and
  `StrictAntiOn jHexRay (Set.Ioi (Real.sqrt 3 / 2))`), real-analyticity, boundary limits, and
  specialization of the Fricke--Klein hypergeometric identity.

## Source correspondence

* Supporting real-analytic modular boundary infrastructure for `arXiv:2107.12405`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_12405

open Complex Derivative EisensteinSeries Filter Function ModularForm Topology UpperHalfPlane
open scoped Manifold MatrixGroups Modular ModularForm

local notation "𝕢" => Function.Periodic.qParam
local notation "j" => TauCeti.ModularForm.j

/-! ### Parametrization of the square and hexagonal boundary rays -/

/-- Point `i y` on the imaginary axis (the square boundary ray for `y > 1`). -/
def sqRay (y : ℝ) (hy : 0 < y) : ℍ := ⟨(y : ℂ) * Complex.I, by simpa using hy⟩

/-- Point `1 / 2 + i y` on `Re τ = 1 / 2` (the hexagonal boundary ray for `y > √3 / 2`). -/
def hexRay (y : ℝ) (hy : 0 < y) : ℍ := ⟨(1 / 2 : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩

lemma sqRay_def (y : ℝ) (hy : 0 < y) :
    sqRay y hy = ⟨(y : ℂ) * Complex.I, by simpa using hy⟩ := rfl

lemma hexRay_def (y : ℝ) (hy : 0 < y) :
    hexRay y hy = ⟨(1 / 2 : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ := rfl

@[simp] lemma coe_sqRay (y : ℝ) (hy : 0 < y) : (sqRay y hy : ℂ) = (y : ℂ) * Complex.I := rfl

@[simp] lemma coe_hexRay (y : ℝ) (hy : 0 < y) :
    (hexRay y hy : ℂ) = (1 / 2 : ℂ) + (y : ℂ) * Complex.I := rfl

@[simp] lemma sqRay_re (y : ℝ) (hy : 0 < y) : (sqRay y hy).re = 0 := by simp [sqRay]
@[simp] lemma sqRay_im (y : ℝ) (hy : 0 < y) : (sqRay y hy).im = y := by simp [sqRay]
@[simp] lemma hexRay_re (y : ℝ) (hy : 0 < y) : (hexRay y hy).re = 1 / 2 := by simp [hexRay]
@[simp] lemma hexRay_im (y : ℝ) (hy : 0 < y) : (hexRay y hy).im = y := by simp [hexRay]

@[simp] lemma sqRay_one : sqRay 1 zero_lt_one = UpperHalfPlane.I := by ext; simp

@[simp] lemma hexRay_sqrt_three_div_two :
    hexRay (Real.sqrt 3 / 2) (by positivity) = (1 : ℝ) +ᵥ UpperHalfPlane.ρ := by
  apply UpperHalfPlane.ext_re_im
  · norm_num [UpperHalfPlane.re_ρ]
  · simp [UpperHalfPlane.ρ]

/-! ### Part 1: Non-vanishing of `E₄` and `E₆` along the rays -/

private lemma ne_zero_of_orbit_ne_I_of_orbit_ne_ρ {k : ℤ} (hk : k < 12) (f : ModularForm 𝒮ℒ k)
    (hf : (⇑f : ℍ → ℂ) ≠ 0) {z : ℍ}
    (hI : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
      Quotient.mk'' UpperHalfPlane.I)
    (hρ : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
      Quotient.mk'' UpperHalfPlane.ρ) :
    f z ≠ 0 := by
  have hlt : k * TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' z) < 12 := by
    rw [TauCeti.ModularGroup.ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ hI hρ]
    omega
  have hord : TauCeti.orderOfVanishingAt (⇑f) z = 0 := by
    rw [← TauCeti.ModularForm.orderOfVanishingOnOrbit_mk]
    exact TauCeti.ModularForm.orderOfVanishingOnOrbit_eq_zero_of_weight_mul_ellipticOrder_lt_twelve
      f hlt
  exact (TauCeti.orderOfVanishingAt_eq_zero_iff (ModularFormClass.holo f) hf).mp hord

private lemma E₄_coe_ne_zero : (⇑E₄ : ℍ → ℂ) ≠ 0 := fun h ↦
  EisensteinSeries.E_ne_zero (k := 4) (by norm_num) ⟨2, rfl⟩ (DFunLike.coe_injective h)

private lemma E₆_coe_ne_zero : (⇑E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
  EisensteinSeries.E_ne_zero (k := 6) (by norm_num) ⟨3, rfl⟩ (DFunLike.coe_injective h)

private lemma sqRay_mem_fd {y : ℝ} (hy : 1 < y) : sqRay y (by linarith) ∈ 𝒟 := by
  refine ⟨?_, by simp⟩
  rw [coe_sqRay, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
  nlinarith

private lemma hexRay_mem_fd {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    hexRay y (by linarith [Real.sqrt_nonneg 3]) ∈ 𝒟 := by
  refine ⟨?_, by simp⟩
  rw [Complex.normSq_apply, coe_re, coe_im, hexRay_re, hexRay_im]
  have hsq : (Real.sqrt 3 / 2) ^ 2 < y ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
  have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith

private lemma sqRay_orbit_ne_I {y : ℝ} (hy : 1 < y) :
    (Quotient.mk'' (sqRay y (by linarith)) : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
      Quotient.mk'' UpperHalfPlane.I := by
  rw [ne_eq, TauCeti.ModularGroup.orbit_mk_eq_I_iff (sqRay_mem_fd hy)]
  intro h
  have him := congrArg UpperHalfPlane.im h
  simp at him
  linarith

private lemma sqRay_orbit_ne_ρ {y : ℝ} (hy : 1 < y) :
    (Quotient.mk'' (sqRay y (by linarith)) : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
      Quotient.mk'' UpperHalfPlane.ρ := by
  rw [ne_eq, TauCeti.ModularGroup.orbit_mk_eq_ρ_iff (sqRay_mem_fd hy)]
  rintro (h | h) <;>
  · have hre := congrArg UpperHalfPlane.re h
    norm_num [UpperHalfPlane.re_ρ] at hre

private lemma hexRay_orbit_ne_I {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    (Quotient.mk'' (hexRay y (by linarith [Real.sqrt_nonneg 3])) :
        MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
      Quotient.mk'' UpperHalfPlane.I := by
  rw [ne_eq, TauCeti.ModularGroup.orbit_mk_eq_I_iff (hexRay_mem_fd hy)]
  intro h
  have hre := congrArg UpperHalfPlane.re h
  norm_num at hre

private lemma hexRay_orbit_ne_ρ {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    (Quotient.mk'' (hexRay y (by linarith [Real.sqrt_nonneg 3])) :
        MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
      Quotient.mk'' UpperHalfPlane.ρ := by
  rw [ne_eq, TauCeti.ModularGroup.orbit_mk_eq_ρ_iff (hexRay_mem_fd hy)]
  rintro (h | h)
  · have hre := congrArg UpperHalfPlane.re h
    norm_num [UpperHalfPlane.re_ρ] at hre
  · have him := congrArg UpperHalfPlane.im h
    simp only [hexRay_im, vadd_im] at him
    have hρim : (UpperHalfPlane.ρ).im = Real.sqrt 3 / 2 := rfl
    linarith

/-- `E₄` does not vanish on the square boundary ray `i y` for `y > 1`. -/
theorem E₄_sqRay_ne_zero {y : ℝ} (hy : 1 < y) : E₄ (sqRay y (by linarith)) ≠ 0 :=
  ne_zero_of_orbit_ne_I_of_orbit_ne_ρ (by norm_num) E₄ E₄_coe_ne_zero
    (sqRay_orbit_ne_I hy) (sqRay_orbit_ne_ρ hy)

/-- `E₆` does not vanish on the square boundary ray `i y` for `y > 1`. -/
theorem E₆_sqRay_ne_zero {y : ℝ} (hy : 1 < y) : E₆ (sqRay y (by linarith)) ≠ 0 :=
  ne_zero_of_orbit_ne_I_of_orbit_ne_ρ (by norm_num) E₆ E₆_coe_ne_zero
    (sqRay_orbit_ne_I hy) (sqRay_orbit_ne_ρ hy)

/-- `E₄` does not vanish on the hexagonal boundary ray `1/2 + i y` for `y > √3 / 2`. -/
theorem E₄_hexRay_ne_zero {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    E₄ (hexRay y (by linarith [Real.sqrt_nonneg 3])) ≠ 0 :=
  ne_zero_of_orbit_ne_I_of_orbit_ne_ρ (by norm_num) E₄ E₄_coe_ne_zero
    (hexRay_orbit_ne_I hy) (hexRay_orbit_ne_ρ hy)

/-- `E₆` does not vanish on the hexagonal boundary ray `1/2 + i y` for `y > √3 / 2`. -/
theorem E₆_hexRay_ne_zero {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    E₆ (hexRay y (by linarith [Real.sqrt_nonneg 3])) ≠ 0 :=
  ne_zero_of_orbit_ne_I_of_orbit_ne_ρ (by norm_num) E₆ E₆_coe_ne_zero
    (hexRay_orbit_ne_I hy) (hexRay_orbit_ne_ρ hy)

/-! ### Part 2: Real-valuedness and signs along the rays -/

private lemma qParam_sqRay (y : ℝ) (hy : 0 < y) :
    𝕢 1 (sqRay y hy) = (Real.exp (-2 * Real.pi * y) : ℂ) := by
  rw [Function.Periodic.qParam, coe_sqRay, Complex.ofReal_one, div_one]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((y : ℂ) * Complex.I) =
      ((-2 * Real.pi * y : ℝ) : ℂ) := by
    calc
      2 * (Real.pi : ℂ) * Complex.I * ((y : ℂ) * Complex.I)
          = 2 * (Real.pi : ℂ) * (y : ℂ) * (Complex.I * Complex.I) := by ring
      _ = ((-2 * Real.pi * y : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
  rw [hexp, Complex.ofReal_exp]

private lemma qParam_hexRay (y : ℝ) (hy : 0 < y) :
    𝕢 1 (hexRay y hy) = -(Real.exp (-2 * Real.pi * y) : ℂ) := by
  rw [Function.Periodic.qParam, coe_hexRay, Complex.ofReal_one, div_one]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I + ((-2 * Real.pi * y : ℝ) : ℂ) := by
    calc
      2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)
          = (Real.pi : ℂ) * Complex.I +
              2 * (Real.pi : ℂ) * (y : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (Real.pi : ℂ) * Complex.I + ((-2 * Real.pi * y : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]; push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]
  ring

private lemma E_im_eq_zero_of_qParam_im_eq_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {z : ℍ}
    (hz : (𝕢 1 z).im = 0) : (E hk z).im = 0 := by
  set r : ℝ := (𝕢 1 z).re
  have hq : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) = (r : ℂ) := by
    have hq' : 𝕢 1 (z : ℂ) = (r : ℂ) := Complex.ext rfl hz
    simpa [Function.Periodic.qParam] using hq'
  rw [EisensteinSeries.q_expansion_bernoulli hk hk2 z, hq]
  have hsum : (∑' n : ℕ+, (ArithmeticFunction.sigma (k - 1) n : ℂ) * (r : ℂ) ^ (n : ℤ)) =
      ((∑' n : ℕ+, (ArithmeticFunction.sigma (k - 1) n : ℝ) * r ^ (n : ℕ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [zpow_natCast]
    push_cast
    rfl
  rw [hsum]
  have hreal : (1 : ℂ) - ((2 : ℂ) * (k : ℂ) / (bernoulli k : ℂ)) *
      ((∑' n : ℕ+, (ArithmeticFunction.sigma (k - 1) n : ℝ) * r ^ (n : ℕ) : ℝ) : ℂ) =
      (((1 : ℝ) - (2 * (k : ℝ) / (bernoulli k : ℝ)) *
        ∑' n : ℕ+, (ArithmeticFunction.sigma (k - 1) n : ℝ) * r ^ (n : ℕ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, Complex.ofReal_im]

private def rayPt (x₀ y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(x₀ : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩

private def rayRe (F : ℍ → ℂ) (x₀ y : ℝ) : ℝ :=
  if hy : 0 < y then (F (rayPt x₀ y hy)).re else 0

private lemma rayPt_zero {y : ℝ} (hy : 0 < y) : rayPt 0 y hy = sqRay y hy := by
  ext; simp [rayPt, sqRay]

private lemma rayPt_half {y : ℝ} (hy : 0 < y) : rayPt (1 / 2) y hy = hexRay y hy := by
  ext; simp [rayPt, hexRay]

private lemma rayRe_of_pos (F : ℍ → ℂ) (x₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    rayRe F x₀ y = (F (rayPt x₀ y hy)).re :=
  dite_eq_left hy

private lemma pos_on_Ioi_of_continuous_ne_zero_of_eventually_pos {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Set.Ioi a)) (hne : ∀ y ∈ Set.Ioi a, f y ≠ 0)
    (hev : ∀ᶠ y in atTop, 0 < f y) : ∀ y ∈ Set.Ioi a, 0 < f y := by
  intro y hy
  obtain ⟨Y, hY_pos, hY_gt⟩ := (hev.and (eventually_gt_atTop y)).exists
  by_contra! hle
  have hlt : f y < 0 := lt_of_le_of_ne hle (hne y hy)
  have hsub : Set.Icc y Y ⊆ Set.Ioi a := fun t ht ↦ lt_of_lt_of_le hy ht.1
  have himg := intermediate_value_Icc hY_gt.le (hcont.mono hsub)
  obtain ⟨c, hc_mem, hc0⟩ := himg ⟨hlt.le, hY_pos.le⟩
  exact hne c (hsub hc_mem) hc0

private lemma neg_on_Ioi_of_continuous_ne_zero_of_eventually_neg {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Set.Ioi a)) (hne : ∀ y ∈ Set.Ioi a, f y ≠ 0)
    (hev : ∀ᶠ y in atTop, f y < 0) : ∀ y ∈ Set.Ioi a, f y < 0 := by
  have hpos := pos_on_Ioi_of_continuous_ne_zero_of_eventually_pos hcont.neg
    (fun y hy ↦ neg_ne_zero.mpr (hne y hy)) (hev.mono fun _ hy ↦ neg_pos.mpr hy)
  exact fun y hy ↦ neg_pos.mp (hpos y hy)

private lemma continuousOn_rayRe {F : ℍ → ℂ} (hF : MDiff F) (x₀ : ℝ) :
    ContinuousOn (rayRe F x₀) (Set.Ioi 0) := by
  intro y hy
  have hy_pos : 0 < y := hy
  let γ : ℝ → ℂ := fun t ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I
  have hγ_cont : Continuous γ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hFc : ContinuousAt (F ∘ ofComplex) (γ y) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (hF ⟨γ y, by simp [γ, hy_pos]⟩)).continuousAt
  have hcomp : ContinuousAt (fun t : ℝ ↦ (F (ofComplex (γ t))).re) y :=
    Complex.continuous_re.continuousAt.comp (hFc.comp hγ_cont.continuousAt)
  refine hcomp.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_forall fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ht] with
      t ht
    have hpos : 0 < t := ht
    rw [rayRe_of_pos F x₀ hpos, UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [γ, hpos])]
    rfl
  · rw [rayRe_of_pos F x₀ hy_pos, UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [γ, hy_pos])]
    rfl

private lemma tendsto_rayPt_atImInfty (x₀ : ℝ) :
    Tendsto (fun y : ℝ ↦ if hy : 0 < y then rayPt x₀ y hy else UpperHalfPlane.I)
      atTop atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp [rayPt, hy]

private lemma tendsto_E_rayRe {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (x₀ : ℝ) :
    Tendsto (rayRe (⇑(E hk)) x₀) atTop (𝓝 1) := by
  have hlim := (Complex.continuous_re.continuousAt.tendsto.comp
    ((EisensteinSeries.tendsto_E_atImInfty hk hk2).comp (tendsto_rayPt_atImInfty x₀)))
  simp only [Function.comp_def, Complex.one_re] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp [rayRe_of_pos, hy]

private lemma E_sqRay_im_of_pos {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {y : ℝ} (hy : 0 < y) :
    (E hk (sqRay y hy)).im = 0 := by
  refine E_im_eq_zero_of_qParam_im_eq_zero hk hk2 ?_
  rw [qParam_sqRay y hy, Complex.ofReal_im]

private lemma E_hexRay_im_of_pos {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {y : ℝ} (hy : 0 < y) :
    (E hk (hexRay y hy)).im = 0 := by
  refine E_im_eq_zero_of_qParam_im_eq_zero hk hk2 ?_
  rw [qParam_hexRay y hy, Complex.neg_im, Complex.ofReal_im, neg_zero]

private lemma cplx_div_re_of_im_zero {w z : ℂ} (hw : w.im = 0) (hz : z.im = 0) :
    (w / z).re = w.re / z.re := by
  have hw' : w = (w.re : ℂ) := Complex.ext rfl hw
  have hz' : z = (z.re : ℂ) := Complex.ext rfl hz
  conv_lhs => rw [hw', hz', ← Complex.ofReal_div, Complex.ofReal_re]

private lemma cplx_div_im_of_im_zero {w z : ℂ} (hw : w.im = 0) (hz : z.im = 0) :
    (w / z).im = 0 := by
  have hw' : w = (w.re : ℂ) := Complex.ext rfl hw
  have hz' : z = (z.re : ℂ) := Complex.ext rfl hz
  rw [hw', hz', ← Complex.ofReal_div, Complex.ofReal_im]

/-- `E₄` is real-valued on the square boundary ray `i y` for `1 < y`. -/
theorem E₄_sqRay_im {y : ℝ} (hy : 1 < y) : (E₄ (sqRay y (by linarith))).im = 0 :=
  E_sqRay_im_of_pos (by norm_num) ⟨2, rfl⟩ (by linarith)

/-- `E₄` is strictly positive on the square boundary ray `i y` for `1 < y`. -/
theorem E₄_sqRay_re_pos {y : ℝ} (hy : 1 < y) : 0 < (E₄ (sqRay y (by linarith))).re := by
  have hpos := pos_on_Ioi_of_continuous_ne_zero_of_eventually_pos
    ((continuousOn_rayRe (ModularFormClass.holo E₄) 0).mono (Set.Ioi_subset_Ioi zero_le_one))
    (fun t (ht : 1 < t) h0 ↦ by
      rw [rayRe_of_pos _ _ (zero_lt_one.trans ht), rayPt_zero] at h0
      exact E₄_sqRay_ne_zero ht (Complex.ext h0 (E₄_sqRay_im ht)))
    ((tendsto_E_rayRe (k := 4) (by norm_num) ⟨2, rfl⟩ 0).eventually (Ioi_mem_nhds one_pos)) y hy
  rwa [rayRe_of_pos _ _ (zero_lt_one.trans hy), rayPt_zero] at hpos

/-- `E₆` is real-valued on the square boundary ray `i y` for `1 < y`. -/
theorem E₆_sqRay_im {y : ℝ} (hy : 1 < y) : (E₆ (sqRay y (by linarith))).im = 0 :=
  E_sqRay_im_of_pos (by norm_num) ⟨3, rfl⟩ (by linarith)

/-- `E₆` is strictly positive on the square boundary ray `i y` for `1 < y`. -/
theorem E₆_sqRay_re_pos {y : ℝ} (hy : 1 < y) : 0 < (E₆ (sqRay y (by linarith))).re := by
  have hpos := pos_on_Ioi_of_continuous_ne_zero_of_eventually_pos
    ((continuousOn_rayRe (ModularFormClass.holo E₆) 0).mono (Set.Ioi_subset_Ioi zero_le_one))
    (fun t (ht : 1 < t) h0 ↦ by
      rw [rayRe_of_pos _ _ (zero_lt_one.trans ht), rayPt_zero] at h0
      exact E₆_sqRay_ne_zero ht (Complex.ext h0 (E₆_sqRay_im ht)))
    ((tendsto_E_rayRe (k := 6) (by norm_num) ⟨3, rfl⟩ 0).eventually (Ioi_mem_nhds one_pos)) y hy
  rwa [rayRe_of_pos _ _ (zero_lt_one.trans hy), rayPt_zero] at hpos

private lemma discriminant_im_eq_zero_of_E₄_E₆ {z : ℍ} (h4 : (E₄ z).im = 0)
    (h6 : (E₆ z).im = 0) : (discriminant z).im = 0 := by
  have h4' : E₄ z = ((E₄ z).re : ℂ) := Complex.ext rfl h4
  have h6' : E₆ z = ((E₆ z).re : ℂ) := Complex.ext rfl h6
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, h4', h6']
  have hreal : (((E₄ z).re : ℂ) ^ 3 - ((E₆ z).re : ℂ) ^ 2) / (1728 : ℂ) =
      ((((E₄ z).re ^ 3 - (E₆ z).re ^ 2) / 1728 : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, Complex.ofReal_im]

/-- The modular discriminant `Δ` is real-valued on the square boundary ray `i y` for `1 < y`. -/
theorem discriminant_sqRay_im {y : ℝ} (hy : 1 < y) :
    (discriminant (sqRay y (by linarith))).im = 0 :=
  discriminant_im_eq_zero_of_E₄_E₆ (E₄_sqRay_im hy) (E₆_sqRay_im hy)

private lemma discriminant_sqRay_re_pos {y : ℝ} (hy : 1 < y) :
    0 < (discriminant (sqRay y (zero_lt_one.trans hy))).re := by
  have hev : ∀ᶠ t in atTop, 0 < rayRe discriminant 0 t := by
    have hlim := (Complex.continuous_re.continuousAt.tendsto.comp
      (TauCeti.ModularForm.tendsto_discriminant_div_qParam_atImInfty.comp
        (tendsto_rayPt_atImInfty 0)))
    simp only [Function.comp_def, Complex.one_re] at hlim
    filter_upwards [hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop (0 : ℝ)] with t hre ht
    have hq : 𝕢 1 (sqRay t ht) = (Real.exp (-2 * Real.pi * t) : ℂ) := qParam_sqRay t ht
    have him : (discriminant (sqRay t ht)).im = 0 :=
      discriminant_im_eq_zero_of_E₄_E₆
        (E_sqRay_im_of_pos (by norm_num) ⟨2, rfl⟩ ht)
        (E_sqRay_im_of_pos (by norm_num) ⟨3, rfl⟩ ht)
    have hdiv_re : (discriminant (sqRay t ht) / 𝕢 1 (sqRay t ht)).re =
        (discriminant (sqRay t ht)).re / Real.exp (-2 * Real.pi * t) := by
      rw [cplx_div_re_of_im_zero him (by rw [hq, Complex.ofReal_im]), hq, Complex.ofReal_re]
    rw [dite_eq_left ht, rayPt_zero, hdiv_re] at hre
    have hpos_div : 0 < (discriminant (sqRay t ht)).re / Real.exp (-2 * Real.pi * t) := by linarith
    have hmul := (div_pos_iff_of_pos_right (Real.exp_pos (-2 * Real.pi * t))).mp hpos_div
    rwa [rayRe_of_pos _ _ ht, rayPt_zero]
  have hpos := pos_on_Ioi_of_continuous_ne_zero_of_eventually_pos
    ((continuousOn_rayRe CuspForm.discriminant.holo' 0).mono (Set.Ioi_subset_Ioi zero_le_one))
    (fun t (ht : 1 < t) h0 ↦ by
      rw [rayRe_of_pos _ _ (zero_lt_one.trans ht), rayPt_zero] at h0
      exact discriminant_ne_zero (sqRay t _) (Complex.ext h0 (discriminant_sqRay_im ht)))
    hev y hy
  rwa [rayRe_of_pos _ _ (zero_lt_one.trans hy), rayPt_zero] at hpos

/-- Klein's invariant `j` is real-valued on the square boundary ray `i y` for `1 < y`. -/
theorem j_sqRay_im {y : ℝ} (hy : 1 < y) : (j (sqRay y (by linarith))).im = 0 := by
  rw [TauCeti.ModularForm.j_apply]
  refine cplx_div_im_of_im_zero ?_ (discriminant_sqRay_im hy)
  have h4 : E₄ (sqRay y (by linarith)) = ((E₄ (sqRay y (by linarith))).re : ℂ) :=
    Complex.ext rfl (E₄_sqRay_im hy)
  rw [h4, ← Complex.ofReal_pow, Complex.ofReal_im]

private lemma j_sqRay_re_gt {y : ℝ} (hy : 1 < y) :
    1728 < (j (sqRay y (zero_lt_one.trans hy))).re := by
  have hsub := TauCeti.ModularForm.j_sub_1728 (sqRay y (by linarith))
  have h6 : E₆ (sqRay y (by linarith)) = ((E₆ (sqRay y (by linarith))).re : ℂ) :=
    Complex.ext rfl (E₆_sqRay_im hy)
  have hΔ : discriminant (sqRay y (by linarith)) =
      ((discriminant (sqRay y (by linarith))).re : ℂ) :=
    Complex.ext rfl (discriminant_sqRay_im hy)
  have hre : (j (sqRay y (by linarith))).re - 1728 =
      (E₆ (sqRay y (by linarith))).re ^ 2 / (discriminant (sqRay y (by linarith))).re := by
    have := congrArg Complex.re hsub
    rw [Complex.sub_re, show (1728 : ℂ).re = 1728 by norm_num, h6, hΔ, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_re] at this
    exact this
  have hpos : 0 < (E₆ (sqRay y (by linarith))).re ^ 2 / (discriminant (sqRay y (by linarith))).re :=
    div_pos (pow_pos (E₆_sqRay_re_pos hy) 2) (discriminant_sqRay_re_pos hy)
  linarith

/-- `E₄` is real-valued on the hexagonal boundary ray `1/2 + i y` for `y > √3 / 2`. -/
theorem E₄_hexRay_im {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    (E₄ (hexRay y (by linarith [Real.sqrt_nonneg 3]))).im = 0 :=
  E_hexRay_im_of_pos (by norm_num) ⟨2, rfl⟩ (by linarith [Real.sqrt_nonneg 3])

/-- `E₄` is strictly positive on the hexagonal boundary ray `1/2 + i y` for `y > √3 / 2`. -/
theorem E₄_hexRay_re_pos {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    0 < (E₄ (hexRay y (by linarith [Real.sqrt_nonneg 3]))).re := by
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3]
  have hpos := pos_on_Ioi_of_continuous_ne_zero_of_eventually_pos
    ((continuousOn_rayRe (ModularFormClass.holo E₄) (1 / 2)).mono
      (Set.Ioi_subset_Ioi (by positivity)))
    (fun t (ht : Real.sqrt 3 / 2 < t) h0 ↦ by
      rw [rayRe_of_pos _ _ (by linarith [Real.sqrt_nonneg 3]), rayPt_half] at h0
      exact E₄_hexRay_ne_zero ht (Complex.ext h0 (E₄_hexRay_im ht)))
    ((tendsto_E_rayRe (k := 4) (by norm_num) ⟨2, rfl⟩ (1 / 2)).eventually
      (Ioi_mem_nhds one_pos)) y hy
  rwa [rayRe_of_pos _ _ hy0, rayPt_half] at hpos

/-- `E₆` is real-valued on the hexagonal boundary ray `1/2 + i y` for `y > √3 / 2`. -/
theorem E₆_hexRay_im {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    (E₆ (hexRay y (by linarith [Real.sqrt_nonneg 3]))).im = 0 :=
  E_hexRay_im_of_pos (by norm_num) ⟨3, rfl⟩ (by linarith [Real.sqrt_nonneg 3])

/-- `E₆` is strictly positive on the hexagonal boundary ray `1/2 + i y` for `y > √3 / 2`. -/
theorem E₆_hexRay_re_pos {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    0 < (E₆ (hexRay y (by linarith [Real.sqrt_nonneg 3]))).re := by
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3]
  have hpos := pos_on_Ioi_of_continuous_ne_zero_of_eventually_pos
    ((continuousOn_rayRe (ModularFormClass.holo E₆) (1 / 2)).mono
      (Set.Ioi_subset_Ioi (by positivity)))
    (fun t (ht : Real.sqrt 3 / 2 < t) h0 ↦ by
      rw [rayRe_of_pos _ _ (by linarith [Real.sqrt_nonneg 3]), rayPt_half] at h0
      exact E₆_hexRay_ne_zero ht (Complex.ext h0 (E₆_hexRay_im ht)))
    ((tendsto_E_rayRe (k := 6) (by norm_num) ⟨3, rfl⟩ (1 / 2)).eventually
      (Ioi_mem_nhds one_pos)) y hy
  rwa [rayRe_of_pos _ _ hy0, rayPt_half] at hpos

/-- The modular discriminant `Δ` is real-valued on the hexagonal ray `1/2 + i y` for
`y > √3 / 2`. -/
theorem discriminant_hexRay_im {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    (discriminant (hexRay y (by linarith [Real.sqrt_nonneg 3]))).im = 0 :=
  discriminant_im_eq_zero_of_E₄_E₆ (E₄_hexRay_im hy) (E₆_hexRay_im hy)

private lemma discriminant_hexRay_re_neg {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    (discriminant (hexRay y ((by positivity : 0 < Real.sqrt 3 / 2).trans hy))).re < 0 := by
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3]
  have hev : ∀ᶠ t in atTop, rayRe discriminant (1 / 2) t < 0 := by
    have hlim := (Complex.continuous_re.continuousAt.tendsto.comp
      (TauCeti.ModularForm.tendsto_discriminant_div_qParam_atImInfty.comp
        (tendsto_rayPt_atImInfty (1 / 2))))
    simp only [Function.comp_def, Complex.one_re] at hlim
    filter_upwards [hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop (0 : ℝ)] with t hre ht
    have hq : 𝕢 1 (hexRay t ht) = -(Real.exp (-2 * Real.pi * t) : ℂ) := qParam_hexRay t ht
    have him : (discriminant (hexRay t ht)).im = 0 :=
      discriminant_im_eq_zero_of_E₄_E₆
        (E_hexRay_im_of_pos (by norm_num) ⟨2, rfl⟩ ht)
        (E_hexRay_im_of_pos (by norm_num) ⟨3, rfl⟩ ht)
    have hdiv_re : (discriminant (hexRay t ht) / 𝕢 1 (hexRay t ht)).re =
        -(discriminant (hexRay t ht)).re / Real.exp (-2 * Real.pi * t) := by
      rw [cplx_div_re_of_im_zero him (by rw [hq, Complex.neg_im, Complex.ofReal_im, neg_zero]),
        hq, Complex.neg_re, Complex.ofReal_re, div_neg, neg_div]
    rw [dite_eq_left ht, rayPt_half, hdiv_re] at hre
    have hpos_div : 0 < -(discriminant (hexRay t ht)).re / Real.exp (-2 * Real.pi * t) := by
      linarith
    have hmul := (div_pos_iff_of_pos_right (Real.exp_pos (-2 * Real.pi * t))).mp hpos_div
    rw [rayRe_of_pos _ _ ht, rayPt_half]
    linarith
  have hneg := neg_on_Ioi_of_continuous_ne_zero_of_eventually_neg
    ((continuousOn_rayRe CuspForm.discriminant.holo' (1 / 2)).mono
      (Set.Ioi_subset_Ioi (by positivity)))
    (fun t (ht : Real.sqrt 3 / 2 < t) h0 ↦ by
      rw [rayRe_of_pos _ _ (by linarith [Real.sqrt_nonneg 3]), rayPt_half] at h0
      exact discriminant_ne_zero (hexRay t _) (Complex.ext h0 (discriminant_hexRay_im ht)))
    hev y hy
  rwa [rayRe_of_pos _ _ hy0, rayPt_half] at hneg

/-- Klein's invariant `j` is real-valued on the hexagonal ray `1/2 + i y` for `y > √3 / 2`. -/
theorem j_hexRay_im {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    (j (hexRay y (by linarith [Real.sqrt_nonneg 3]))).im = 0 := by
  rw [TauCeti.ModularForm.j_apply]
  refine cplx_div_im_of_im_zero ?_ (discriminant_hexRay_im hy)
  have h4 : E₄ (hexRay y (by linarith [Real.sqrt_nonneg 3])) =
      ((E₄ (hexRay y (by linarith [Real.sqrt_nonneg 3]))).re : ℂ) :=
    Complex.ext rfl (E₄_hexRay_im hy)
  rw [h4, ← Complex.ofReal_pow, Complex.ofReal_im]

private lemma j_hexRay_re_neg {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    (j (hexRay y ((by positivity : 0 < Real.sqrt 3 / 2).trans hy))).re < 0 := by
  have hj := TauCeti.ModularForm.j_apply (hexRay y (by linarith [Real.sqrt_nonneg 3]))
  have h4 : E₄ (hexRay y (by linarith [Real.sqrt_nonneg 3])) =
      ((E₄ (hexRay y (by linarith [Real.sqrt_nonneg 3]))).re : ℂ) :=
    Complex.ext rfl (E₄_hexRay_im hy)
  have hΔ : discriminant (hexRay y (by linarith [Real.sqrt_nonneg 3])) =
      ((discriminant (hexRay y (by linarith [Real.sqrt_nonneg 3]))).re : ℂ) :=
    Complex.ext rfl (discriminant_hexRay_im hy)
  have hre : (j (hexRay y (by linarith [Real.sqrt_nonneg 3]))).re =
      (E₄ (hexRay y (by linarith [Real.sqrt_nonneg 3]))).re ^ 3 /
        (discriminant (hexRay y (by linarith [Real.sqrt_nonneg 3]))).re := by
    have := congrArg Complex.re hj
    rw [h4, hΔ, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re] at this
    exact this
  rw [hre]
  exact div_neg_of_pos_of_neg (pow_pos (E₄_hexRay_re_pos hy) 3) (discriminant_hexRay_re_neg hy)

/-! ### Part 3: Real ray functions, derivatives, monotonicity, analyticity, and limits -/

/-- Real-valued restriction of `j` to the square ray `y ↦ i y`. -/
def jSqRay (y : ℝ) : ℝ :=
  if hy : 0 < y then (j (sqRay y hy)).re else 0

/-- Real-valued restriction of `j` to the hexagonal ray `y ↦ 1/2 + i y`. -/
def jHexRay (y : ℝ) : ℝ :=
  if hy : 0 < y then (j (hexRay y hy)).re else 0

/-- Real-valued restriction of `E₄` to the square ray `y ↦ i y`. -/
def E₄SqRay (y : ℝ) : ℝ :=
  if hy : 0 < y then (E₄ (sqRay y hy)).re else 0

/-- Real-valued restriction of `E₆` to the square ray `y ↦ i y`. -/
def E₆SqRay (y : ℝ) : ℝ :=
  if hy : 0 < y then (E₆ (sqRay y hy)).re else 0

/-- Real-valued restriction of `E₄` to the hexagonal ray `y ↦ 1/2 + i y`. -/
def E₄HexRay (y : ℝ) : ℝ :=
  if hy : 0 < y then (E₄ (hexRay y hy)).re else 0

/-- Real-valued restriction of `E₆` to the hexagonal ray `y ↦ 1/2 + i y`. -/
def E₆HexRay (y : ℝ) : ℝ :=
  if hy : 0 < y then (E₆ (hexRay y hy)).re else 0

lemma jSqRay_def (y : ℝ) : jSqRay y = if hy : 0 < y then (j (sqRay y hy)).re else 0 := rfl

lemma jHexRay_def (y : ℝ) : jHexRay y = if hy : 0 < y then (j (hexRay y hy)).re else 0 := rfl

lemma E₄SqRay_def (y : ℝ) : E₄SqRay y = if hy : 0 < y then (E₄ (sqRay y hy)).re else 0 := rfl

lemma E₆SqRay_def (y : ℝ) : E₆SqRay y = if hy : 0 < y then (E₆ (sqRay y hy)).re else 0 := rfl

lemma E₄HexRay_def (y : ℝ) : E₄HexRay y = if hy : 0 < y then (E₄ (hexRay y hy)).re else 0 := rfl

lemma E₆HexRay_def (y : ℝ) : E₆HexRay y = if hy : 0 < y then (E₆ (hexRay y hy)).re else 0 := rfl

@[simp]
lemma jSqRay_of_pos {y : ℝ} (hy : 0 < y) : jSqRay y = (j (sqRay y hy)).re := dite_eq_left hy

@[simp]
lemma jHexRay_of_pos {y : ℝ} (hy : 0 < y) : jHexRay y = (j (hexRay y hy)).re := dite_eq_left hy

/-- Along the square boundary ray `y > 1`, `1728 < jSqRay y`. -/
theorem jSqRay_gt {y : ℝ} (hy : 1 < y) : 1728 < jSqRay y := by
  rw [jSqRay_of_pos (zero_lt_one.trans hy)]; exact j_sqRay_re_gt hy

/-- Along the hexagonal boundary ray `y > √3 / 2`, `jHexRay y < 0`. -/
theorem jHexRay_neg {y : ℝ} (hy : Real.sqrt 3 / 2 < y) : jHexRay y < 0 := by
  rw [jHexRay_of_pos ((by positivity : 0 < Real.sqrt 3 / 2).trans hy)]; exact j_hexRay_re_neg hy

@[simp]
lemma E₄SqRay_of_pos {y : ℝ} (hy : 0 < y) : E₄SqRay y = (E₄ (sqRay y hy)).re := dite_eq_left hy

@[simp]
lemma E₆SqRay_of_pos {y : ℝ} (hy : 0 < y) : E₆SqRay y = (E₆ (sqRay y hy)).re := dite_eq_left hy

@[simp]
lemma E₄HexRay_of_pos {y : ℝ} (hy : 0 < y) : E₄HexRay y = (E₄ (hexRay y hy)).re := dite_eq_left hy

@[simp]
lemma E₆HexRay_of_pos {y : ℝ} (hy : 0 < y) : E₆HexRay y = (E₆ (hexRay y hy)).re := dite_eq_left hy

private lemma normalizedDerivOfComplex_discriminant_faber_polynomial :
    D discriminant = EisensteinSeries.E2 * discriminant := by
  ext z
  have hev : discriminant ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] fun w ↦ ModularForm.eta w ^ 24 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with w hw
    simp [discriminant, ofComplex_apply_of_im_pos hw]
  have hlog := logDeriv_eta_eq_E2 z
  rw [logDeriv_apply, div_eq_iff (eta_ne_zero z.2)] at hlog
  simp only [normalizedDerivOfComplex, Pi.mul_apply, hev.deriv_eq, discriminant]
  rw [deriv_fun_pow (differentiableAt_eta_of_mem_upperHalfPlaneSet z.2) 24, hlog]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  ring

private lemma normalizedDerivOfComplex_j :
    D j = fun τ ↦ -(E₄ τ ^ 2 * E₆ τ) / discriminant τ := by
  have hΔhol : MDiff discriminant := CuspForm.discriminant.holo'
  have hj : j * discriminant = ⇑E₄ ^ 3 := by
    ext τ
    simp [TauCeti.ModularForm.j_apply, div_mul_cancel₀ _ (discriminant_ne_zero τ)]
  have hD := congrArg D hj
  rw [normalizedDerivOfComplex_mul _ _ TauCeti.ModularForm.j_mdifferentiable hΔhol,
    normalizedDerivOfComplex_pow (⇑E₄) 3 (ModularFormClass.holo E₄),
    normalizedDerivOfComplex_discriminant_faber_polynomial, normalizedDerivOfComplex_E₄] at hD
  ext τ
  have hτ := congrFun hD τ
  have h3 : ((3 : ℕ) : ℍ → ℂ) τ = 3 := rfl
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.sub_apply, h3,
    smul_eq_mul, TauCeti.ModularForm.j_apply] at hτ
  have hΔ := discriminant_ne_zero τ
  field_simp [hΔ] at hτ ⊢
  linear_combination hτ

private lemma hasDerivAt_rayRe {F : ℍ → ℂ} (hF : MDiff F) (x₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (rayRe F x₀)
      ((2 * Real.pi * Complex.I * D F (rayPt x₀ y hy)) * Complex.I).re y := by
  let γ : ℝ → ℂ := fun t ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I
  have hγ : HasDerivAt γ Complex.I y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℝ) y := (hasDerivAt_id y).ofReal_comp
    have h2 : HasDerivAt γ (0 + ((1 : ℝ) : ℂ) * Complex.I) y :=
      (hasDerivAt_const y (x₀ : ℂ)).add (h1.mul_const Complex.I)
    simpa [γ] using h2
  have hFc : HasDerivAt (F ∘ ofComplex) (2 * Real.pi * Complex.I * D F (rayPt x₀ y hy)) (γ y) := by
    have hd : DifferentiableAt ℂ (F ∘ ofComplex) (γ y) :=
      UpperHalfPlane.mdifferentiableAt_iff.mp (hF (rayPt x₀ y hy))
    refine hd.hasDerivAt.congr_deriv ?_
    simp only [normalizedDerivOfComplex]
    have hcoe : (rayPt x₀ y hy : ℂ) = γ y := rfl
    rw [hcoe]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcomp : HasDerivAt (fun t : ℝ ↦ (F (ofComplex (γ t))).re)
      ((2 * Real.pi * Complex.I * D F (rayPt x₀ y hy)) * Complex.I).re y := by
    have hs := hFc.scomp y hγ
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hs
    simpa [Function.comp_def, Complex.reCLM_apply, smul_eq_mul, mul_comm] using hre
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hy] with t ht
  rw [rayRe_of_pos F x₀ ht, UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [γ, ht])]
  rfl

private lemma re_two_pi_I_mul_D_j_mul_I {τ : ℍ} (h4_ne : E₄ τ ≠ 0) (h4_im : (E₄ τ).im = 0)
    (h6_im : (E₆ τ).im = 0) (hj_im : (j τ).im = 0) :
    ((2 * Real.pi * Complex.I * D j τ) * Complex.I).re =
      2 * Real.pi * ((E₆ τ).re / (E₄ τ).re) * (j τ).re := by
  have hDj : D j τ = -(E₆ τ / E₄ τ) * j τ := by
    rw [congrFun normalizedDerivOfComplex_j τ, TauCeti.ModularForm.j_apply]
    field_simp [h4_ne, discriminant_ne_zero τ]
  have hj' : j τ = ((j τ).re : ℂ) := Complex.ext rfl hj_im
  have h4' : E₄ τ = ((E₄ τ).re : ℂ) := Complex.ext rfl h4_im
  have h6' : E₆ τ = ((E₆ τ).re : ℂ) := Complex.ext rfl h6_im
  conv_lhs => rw [hDj, hj', h4', h6']
  have hprod : (2 * (Real.pi : ℂ) * Complex.I *
      (-(((E₆ τ).re : ℂ) / ((E₄ τ).re : ℂ)) * ((j τ).re : ℂ))) * Complex.I =
      ((2 * Real.pi * ((E₆ τ).re / (E₄ τ).re) * (j τ).re : ℝ) : ℂ) := by
    calc
      (2 * (Real.pi : ℂ) * Complex.I *
          (-(((E₆ τ).re : ℂ) / ((E₄ τ).re : ℂ)) * ((j τ).re : ℂ))) * Complex.I
          = -(2 * (Real.pi : ℂ) * (((E₆ τ).re : ℂ) / ((E₄ τ).re : ℂ)) * ((j τ).re : ℂ)) *
              (Complex.I * Complex.I) := by ring
      _ = ((2 * Real.pi * ((E₆ τ).re / (E₄ τ).re) * (j τ).re : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]; push_cast; ring
  rw [hprod, Complex.ofReal_re]

/-- Derivative formula for `jSqRay` along `(1, ∞)`. -/
theorem hasDerivAt_jSqRay {y : ℝ} (hy : 1 < y) :
    HasDerivAt jSqRay (2 * Real.pi * (E₆SqRay y / E₄SqRay y) * jSqRay y) y := by
  have hy0 : 0 < y := by linarith
  have h0 := hasDerivAt_rayRe TauCeti.ModularForm.j_mdifferentiable 0 hy0
  have heq : rayRe j 0 = jSqRay := by
    funext t
    by_cases ht : 0 < t
    · rw [rayRe_of_pos _ _ ht, rayPt_zero, jSqRay_of_pos ht]
    · simp [rayRe, jSqRay, ht]
  rw [heq] at h0
  refine h0.congr_deriv ?_
  rw [rayPt_zero, re_two_pi_I_mul_D_j_mul_I (E₄_sqRay_ne_zero hy) (E₄_sqRay_im hy)
    (E₆_sqRay_im hy) (j_sqRay_im hy), E₆SqRay_of_pos hy0, E₄SqRay_of_pos hy0, jSqRay_of_pos hy0]

/-- Derivative formula for `jHexRay` along `(√3 / 2, ∞)`. -/
theorem hasDerivAt_jHexRay {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    HasDerivAt jHexRay (2 * Real.pi * (E₆HexRay y / E₄HexRay y) * jHexRay y) y := by
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3]
  have h0 := hasDerivAt_rayRe TauCeti.ModularForm.j_mdifferentiable (1 / 2) hy0
  have heq : rayRe j (1 / 2) = jHexRay := by
    funext t
    by_cases ht : 0 < t
    · rw [rayRe_of_pos _ _ ht, rayPt_half, jHexRay_of_pos ht]
    · simp [rayRe, jHexRay, ht]
  rw [heq] at h0
  refine h0.congr_deriv ?_
  rw [rayPt_half, re_two_pi_I_mul_D_j_mul_I (E₄_hexRay_ne_zero hy) (E₄_hexRay_im hy)
    (E₆_hexRay_im hy) (j_hexRay_im hy), E₆HexRay_of_pos hy0, E₄HexRay_of_pos hy0,
    jHexRay_of_pos hy0]

/-- The derivative of `jSqRay` is strictly positive for `1 < y`. -/
theorem deriv_jSqRay_pos {y : ℝ} (hy : 1 < y) : 0 < deriv jSqRay y := by
  rw [(hasDerivAt_jSqRay hy).deriv]
  have hy0 : 0 < y := by linarith
  have h4 : 0 < E₄SqRay y := by simpa [E₄SqRay_of_pos hy0] using E₄_sqRay_re_pos hy
  have h6 : 0 < E₆SqRay y := by simpa [E₆SqRay_of_pos hy0] using E₆_sqRay_re_pos hy
  have hj : 0 < jSqRay y := lt_trans (by norm_num) (jSqRay_gt hy)
  positivity

/-- The derivative of `jHexRay` is strictly negative for `√3 / 2 < y`. -/
theorem deriv_jHexRay_neg {y : ℝ} (hy : Real.sqrt 3 / 2 < y) : deriv jHexRay y < 0 := by
  rw [(hasDerivAt_jHexRay hy).deriv]
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3]
  have h4 : 0 < E₄HexRay y := by simpa [E₄HexRay_of_pos hy0] using E₄_hexRay_re_pos hy
  have h6 : 0 < E₆HexRay y := by simpa [E₆HexRay_of_pos hy0] using E₆_hexRay_re_pos hy
  exact mul_neg_of_pos_of_neg (by positivity) (jHexRay_neg hy)

/-- `jSqRay` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_jSqRay : StrictMonoOn jSqRay (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun y hy ↦ (hasDerivAt_jSqRay hy).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [interior_Ioi] at hy
  exact deriv_jSqRay_pos hy

/-- `jHexRay` is strictly decreasing on `(√3 / 2, ∞)`. -/
theorem strictAntiOn_jHexRay : StrictAntiOn jHexRay (Set.Ioi (Real.sqrt 3 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (Real.sqrt 3 / 2))
    (fun y hy ↦ (hasDerivAt_jHexRay hy).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [interior_Ioi] at hy
  exact deriv_jHexRay_neg hy

private lemma analyticAt_rayRe {F : ℍ → ℂ} (hF : MDiff F) (x₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    AnalyticAt ℝ (rayRe F x₀) y := by
  let γ : ℝ → ℂ := fun t ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I
  have hγ_an : AnalyticAt ℝ γ y :=
    analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const)
  have hF_an : AnalyticAt ℝ (F ∘ ofComplex) (γ y) :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hF).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds (by simp [γ, hy]))).restrictScalars
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ (F (ofComplex (γ t))).re) y :=
    (Complex.reCLM.analyticAt _).comp (hF_an.comp hγ_an)
  refine hcomp.congr ?_
  filter_upwards [lt_mem_nhds hy] with t ht
  rw [rayRe_of_pos F x₀ ht, UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [γ, ht])]
  rfl

/-- `jSqRay` is real-analytic on `(1, ∞)`. -/
theorem analyticOnNhd_jSqRay : AnalyticOnNhd ℝ jSqRay (Set.Ioi 1) := by
  intro y hy
  have hy0 : 0 < y := zero_lt_one.trans hy
  refine (analyticAt_rayRe TauCeti.ModularForm.j_mdifferentiable 0 hy0).congr ?_
  filter_upwards [lt_mem_nhds hy0] with t ht
  rw [rayRe_of_pos _ _ ht, rayPt_zero, jSqRay_of_pos ht]

/-- `jHexRay` is real-analytic on `(√3 / 2, ∞)`. -/
theorem analyticOnNhd_jHexRay : AnalyticOnNhd ℝ jHexRay (Set.Ioi (Real.sqrt 3 / 2)) := by
  intro y hy
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3, hy.out]
  refine (analyticAt_rayRe TauCeti.ModularForm.j_mdifferentiable (1 / 2) hy0).congr ?_
  filter_upwards [lt_mem_nhds hy0] with t ht
  rw [rayRe_of_pos _ _ ht, rayPt_half, jHexRay_of_pos ht]

/-- `E₄SqRay` is real-analytic on `(1, ∞)`. -/
theorem analyticOnNhd_E₄SqRay : AnalyticOnNhd ℝ E₄SqRay (Set.Ioi 1) := by
  intro y hy
  have hy0 : 0 < y := zero_lt_one.trans hy
  refine (analyticAt_rayRe (ModularFormClass.holo E₄) 0 hy0).congr ?_
  filter_upwards [lt_mem_nhds hy0] with t ht
  rw [rayRe_of_pos _ _ ht, rayPt_zero, E₄SqRay_of_pos ht]

/-- `E₄HexRay` is real-analytic on `(√3 / 2, ∞)`. -/
theorem analyticOnNhd_E₄HexRay : AnalyticOnNhd ℝ E₄HexRay (Set.Ioi (Real.sqrt 3 / 2)) := by
  intro y hy
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3, hy.out]
  refine (analyticAt_rayRe (ModularFormClass.holo E₄) (1 / 2) hy0).congr ?_
  filter_upwards [lt_mem_nhds hy0] with t ht
  rw [rayRe_of_pos _ _ ht, rayPt_half, E₄HexRay_of_pos ht]

/-- Right-hand limit `jSqRay y → 1728` as `y → 1⁺`. -/
theorem tendsto_jSqRay_one_right :
    Tendsto jSqRay (nhdsWithin 1 (Set.Ioi 1)) (nhds 1728) := by
  have hcont : ContinuousAt jSqRay 1 := by
    have h0 := (continuousOn_rayRe TauCeti.ModularForm.j_mdifferentiable 0) 1 zero_lt_one
    have hcont' : ContinuousAt (rayRe j 0) 1 := h0.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    refine hcont'.congr ?_
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht
    rw [rayRe_of_pos _ _ ht, rayPt_zero, jSqRay_of_pos ht]
  have hval : jSqRay 1 = 1728 := by
    rw [jSqRay_of_pos zero_lt_one, sqRay_one, TauCeti.ModularForm.j_I]
    norm_num
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Limit `jSqRay y → +∞` as `y → +∞`. -/
theorem tendsto_jSqRay_atTop : Tendsto jSqRay atTop atTop := by
  have hlim : Tendsto (fun y : ℝ ↦ Real.exp (-2 * Real.pi * y) * jSqRay y) atTop (𝓝 1) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp
      (TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty.comp (tendsto_rayPt_atImInfty 0))
    simp only [Function.comp_def, Complex.one_re] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [dite_eq_left hy0, rayPt_zero, qParam_sqRay y hy0]
    have hj : j (sqRay y hy0) = ((j (sqRay y hy0)).re : ℂ) := Complex.ext rfl (j_sqRay_im hy)
    rw [hj, ← Complex.ofReal_mul, Complex.ofReal_re, jSqRay_of_pos hy0]
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (2 * Real.pi * y)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  refine (hlim.pos_mul_atTop zero_lt_one hexp).congr fun y ↦ ?_
  calc
    Real.exp (-2 * Real.pi * y) * jSqRay y * Real.exp (2 * Real.pi * y)
        = (Real.exp (-2 * Real.pi * y) * Real.exp (2 * Real.pi * y)) * jSqRay y := by ring
    _ = jSqRay y := by rw [← Real.exp_add]; simp

/-- Right-hand limit `jHexRay y → 0` as `y → (√3 / 2)⁺`. -/
theorem tendsto_jHexRay_sqrt_three_div_two :
    Tendsto jHexRay (nhdsWithin (Real.sqrt 3 / 2) (Set.Ioi (Real.sqrt 3 / 2))) (nhds 0) := by
  have hpos0 : 0 < Real.sqrt 3 / 2 := by positivity
  have hcont : ContinuousAt jHexRay (Real.sqrt 3 / 2) := by
    have h0 := (continuousOn_rayRe TauCeti.ModularForm.j_mdifferentiable (1 / 2))
      (Real.sqrt 3 / 2) hpos0
    have hcont' : ContinuousAt (rayRe j (1 / 2)) (Real.sqrt 3 / 2) :=
      h0.continuousAt (isOpen_Ioi.mem_nhds hpos0)
    refine hcont'.congr ?_
    filter_upwards [lt_mem_nhds hpos0] with t ht
    rw [rayRe_of_pos _ _ ht, rayPt_half, jHexRay_of_pos ht]
  have hval : jHexRay (Real.sqrt 3 / 2) = 0 := by
    rw [jHexRay_of_pos hpos0, hexRay_sqrt_three_div_two, ← modular_T_smul,
      TauCeti.ModularForm.j_smul_SL2Z, TauCeti.ModularForm.j_ρ, Complex.zero_re]
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Limit `jHexRay y → -∞` as `y → +∞`. -/
theorem tendsto_jHexRay_atTop : Tendsto jHexRay atTop atBot := by
  have hlim : Tendsto (fun y : ℝ ↦ Real.exp (-2 * Real.pi * y) * (-jHexRay y)) atTop (𝓝 1) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp
      (TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty.comp (tendsto_rayPt_atImInfty (1 / 2)))
    simp only [Function.comp_def, Complex.one_re] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.sqrt 3 / 2)] with y hy
    have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3]
    rw [dite_eq_left hy0, rayPt_half, qParam_hexRay y hy0]
    have hj : j (hexRay y hy0) = ((j (hexRay y hy0)).re : ℂ) :=
      Complex.ext rfl (j_hexRay_im hy)
    rw [hj, neg_mul, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re, jHexRay_of_pos hy0]
    ring
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (2 * Real.pi * y)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  have hneg : Tendsto (fun y : ℝ ↦ -jHexRay y) atTop atTop := by
    refine (hlim.pos_mul_atTop zero_lt_one hexp).congr fun y ↦ ?_
    calc
      Real.exp (-2 * Real.pi * y) * (-jHexRay y) * Real.exp (2 * Real.pi * y)
          = (Real.exp (-2 * Real.pi * y) * Real.exp (2 * Real.pi * y)) * (-jHexRay y) := by ring
      _ = -jHexRay y := by rw [← Real.exp_add]; simp
  exact Filter.tendsto_neg_atTop_iff.mp hneg

private lemma E₆_re_sq_div_E₄_re_cube {τ : ℍ} (h4_ne : E₄ τ ≠ 0) (h4_im : (E₄ τ).im = 0)
    (h6_im : (E₆ τ).im = 0) (hj_im : (j τ).im = 0) :
    (E₆ τ).re ^ 2 / (E₄ τ).re ^ 3 = 1 - 1728 / (j τ).re := by
  have h4 : E₄ τ = ((E₄ τ).re : ℂ) := Complex.ext rfl h4_im
  have h6 : E₆ τ = ((E₆ τ).re : ℂ) := Complex.ext rfl h6_im
  have hj : j τ = ((j τ).re : ℂ) := Complex.ext rfl hj_im
  have hΔ : (1728 : ℂ) * discriminant τ = E₄ τ ^ 3 - E₆ τ ^ 2 := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hc : (1728 : ℂ) / j τ = 1 - E₆ τ ^ 2 / E₄ τ ^ 3 := by
    rw [TauCeti.ModularForm.j_apply]
    field_simp [discriminant_ne_zero τ, h4_ne]
    linear_combination hΔ
  rw [h4, h6, hj] at hc
  have hreal : (((E₆ τ).re ^ 2 / (E₄ τ).re ^ 3 : ℝ) : ℂ) =
      ((1 - 1728 / (j τ).re : ℝ) : ℂ) := by
    push_cast
    linear_combination hc
  exact Complex.ofReal_injective hreal

/-- Algebraic relation `E₆(i y)^2 / E₄(i y)^3 = 1 - 1728 / j(i y)` along the square ray. -/
theorem E₆SqRay_sq_div_E₄SqRay_cube {y : ℝ} (hy : 1 < y) :
    E₆SqRay y ^ 2 / E₄SqRay y ^ 3 = 1 - 1728 / jSqRay y := by
  have hy0 : 0 < y := by linarith
  rw [E₆SqRay_of_pos hy0, E₄SqRay_of_pos hy0, jSqRay_of_pos hy0]
  exact E₆_re_sq_div_E₄_re_cube (E₄_sqRay_ne_zero hy) (E₄_sqRay_im hy)
    (E₆_sqRay_im hy) (j_sqRay_im hy)

/-- Algebraic relation `E₆(1/2 + i y)^2 / E₄(1/2 + i y)^3 = 1 - 1728 / j(1/2 + i y)` along the
hexagonal ray. -/
theorem E₆HexRay_sq_div_E₄HexRay_cube {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    E₆HexRay y ^ 2 / E₄HexRay y ^ 3 = 1 - 1728 / jHexRay y := by
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3]
  rw [E₆HexRay_of_pos hy0, E₄HexRay_of_pos hy0, jHexRay_of_pos hy0]
  exact E₆_re_sq_div_E₄_re_cube (E₄_hexRay_ne_zero hy) (E₄_hexRay_im hy)
    (E₆_hexRay_im hy) (j_hexRay_im hy)

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hp (r : ℝ) : Complex.ofReal ((_root_.ascPochhammer ℝ n).eval r) =
      (_root_.ascPochhammer ℂ n).eval (r : ℂ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [_root_.ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, ih]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, hp]

private lemma fricke_ray_specialization {τ : ℍ} (hj_im : (j τ).im = 0) (h4_im : (E₄ τ).im = 0)
    (hpow4 : (ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ)) ^ 4 = E₄ τ) :
    (E₄ τ).re = (ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (1728 / (j τ).re)) ^ 4 := by
  have hj : j τ = ((j τ).re : ℂ) := Complex.ext rfl hj_im
  have h4 : E₄ τ = ((E₄ τ).re : ℂ) := Complex.ext rfl h4_im
  have hF : ((ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (1728 / (j τ).re) : ℝ) : ℂ) =
      ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 ((1728 : ℂ) / j τ) := by
    rw [ofReal_ordinaryHypergeometric, hj]
    push_cast
    rfl
  have hcast : ((ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (1728 / (j τ).re) ^ 4 : ℝ) : ℂ) =
      ((E₄ τ).re : ℂ) := by
    conv_lhs => rw [Complex.ofReal_pow, hF, hpow4, h4]
  exact (Complex.ofReal_injective hcast).symm

/-- Specialization of the Fricke--Klein hypergeometric identity to large heights on the square
ray: `E₄(i y) = ₂F₁(1/12, 5/12; 1; 1728 / j(i y))^4`. -/
theorem exists_gt_E₄SqRay_eq_ordinaryHypergeometric :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ < y →
      1728 / jSqRay y < 1 ∧
        E₄SqRay y = (ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (1728 / jSqRay y)) ^ 4 := by
  obtain ⟨Y, hY⟩ := exists_im_gt_ordinaryHypergeometric_eq_E₄_cpow
  refine ⟨max Y 1, le_max_right _ _, fun y hy ↦ ?_⟩
  have hy1 : 1 < y := lt_of_le_of_lt (le_max_right _ _) hy
  have hyY : Y < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hy0 : 0 < y := zero_lt_one.trans hy1
  obtain ⟨_, _, _, hpow4⟩ := hY (sqRay y hy0) (by simpa using hyY)
  have hj_gt : 1728 < jSqRay y := jSqRay_gt hy1
  refine ⟨(div_lt_one (by linarith)).mpr hj_gt, ?_⟩
  rw [E₄SqRay_of_pos hy0, jSqRay_of_pos hy0]
  exact fricke_ray_specialization (j_sqRay_im hy1) (E₄_sqRay_im hy1) hpow4

/-- Specialization of the Fricke--Klein hypergeometric identity to large heights on the hexagonal
ray: `E₄(1/2 + i y) = ₂F₁(1/12, 5/12; 1; 1728 / j(1/2 + i y))^4`. -/
theorem exists_gt_E₄HexRay_eq_ordinaryHypergeometric :
    ∃ Y₀ : ℝ, Real.sqrt 3 / 2 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ < y →
      |1728 / jHexRay y| < 1 ∧
        E₄HexRay y = (ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (1728 / jHexRay y)) ^ 4 := by
  obtain ⟨Y, hY⟩ := exists_im_gt_ordinaryHypergeometric_eq_E₄_cpow
  refine ⟨max Y (Real.sqrt 3 / 2), le_max_right _ _, fun y hy ↦ ?_⟩
  have hy_hex : Real.sqrt 3 / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy
  have hyY : Y < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3]
  obtain ⟨_, hnorm, _, hpow4⟩ := hY (hexRay y hy0) (by simpa using hyY)
  have hj : j (hexRay y hy0) = ((jHexRay y : ℝ) : ℂ) := by
    rw [jHexRay_of_pos hy0]
    exact Complex.ext rfl (j_hexRay_im hy_hex)
  have harg : (1728 : ℂ) / j (hexRay y hy0) = ((1728 / jHexRay y : ℝ) : ℂ) := by
    rw [hj]; push_cast; rfl
  refine ⟨?_, ?_⟩
  · rw [harg, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  · rw [E₄HexRay_of_pos hy0, jHexRay_of_pos hy0]
    exact fricke_ray_specialization (j_hexRay_im hy_hex) (E₄_hexRay_im hy_hex) hpow4

end Papers.arxiv_2107_12405

end
