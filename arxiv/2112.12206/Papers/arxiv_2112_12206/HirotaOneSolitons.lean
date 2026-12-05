module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Cen, Francisco Correa, Andreas Fring,
   Takanobu Taira, "Stability in integrable nonlocal nonlinear equations", arXiv:2112.12206
   (v1), https://arxiv.org/abs/2112.12206, DOI: https://doi.org/10.1016/j.physleta.2022.128060.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2112_12206.HirotaHamiltonian
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Nonlocal Hirota One-Soliton Solutions, Blow-Up Times, and NLS Regularity

Formalization of Section 2.2 (introductory part, lines 158–182) of Julia Cen, Francisco Correa,
Andreas Fring, and Takanobu Taira, *Stability in integrable nonlocal nonlinear equations*
(`arXiv:2112.12206v1`), covering:

* Tau functions, general standard (`q_st^(1)`) and nonstandard (`q_nonst^(1)`) one-soliton
  solutions of the nonlocal Hirota PDE (`κ = -1`), and the inverse-scattering parameter
  correspondence (`liTianOneSoliton`) with Li and Tian.
* Simplified one-solitons (`q_st,s^(1)`, `q_nonst,s^(1)`), exact parameter specializations,
  nonlocal Hirota PDE solutions on the non-singular locus, origin singularity of `q_st,s^(1)`,
  rogue-wave blow-up times `t_s = (4n + 1)π / (2 δ μ³)`, and global `δ = 0` nonlocal NLS
  regularity.

## Main declarations

* `tauFunc`, `hirotaOneSolitonSt`, `hirotaOneSolitonNonst`,
  `hirotaResidual_hirotaOneSolitonSt`, `hirotaResidual_hirotaOneSolitonNonst`.
* `liTianOneSoliton`, `liTianOneSoliton_eq_hirotaOneSolitonNonst`,
  `hirotaResidual_liTianOneSoliton`.
* `hirotaOneSolitonStSimp`, `hirotaOneSolitonNonstSimp`, `hirotaOneSolitonSt_spec_eq`,
  `hirotaOneSolitonNonst_spec_eq`, `hirotaResidual_hirotaOneSolitonStSimp`,
  `hirotaResidual_hirotaOneSolitonNonstSimp`,
  `hirotaResidual_hirotaOneSolitonNonstSimp_of_cos_ne_zero`.
* `hirotaOneSolitonStSimp_zero_zero`, `tendsto_norm_hirotaOneSolitonStSimp_zero`,
  `tendsto_norm_hirotaOneSolitonStSimp_time_zero`,
  `cosh_hirotaOneSolitonNonstSimp_zero_eq_zero_iff`,
  `cosh_hirotaOneSolitonNonstSimp_blowup_time`, `tendsto_norm_hirotaOneSolitonNonstSimp_blowup`,
  `contDiff_hirotaOneSolitonNonstSimp_nls`, `isHirotaSol_hirotaOneSolitonNonstSimp_nls`.

## Source correspondence

* `NonlocalStability.tex` (`arXiv:2112.12206v1`, lines 158–182):
  - Section 2.2, `\label{sol2}` & eqs. (171)–(173): `tauFunc`, `hirotaOneSolitonSt`,
    `hirotaOneSolitonNonst`, `hirotaResidual_hirotaOneSolitonSt`,
    `hirotaResidual_hirotaOneSolitonNonst`, `liTianOneSoliton`,
    `liTianOneSoliton_eq_hirotaOneSolitonNonst`.
  - Section 2.2, `\label{simplesol}` & line 181: `hirotaOneSolitonStSimp`,
    `hirotaOneSolitonNonstSimp`, `hirotaOneSolitonSt_spec_eq`, `hirotaOneSolitonNonst_spec_eq`,
    `tendsto_norm_hirotaOneSolitonStSimp_zero`, `tendsto_norm_hirotaOneSolitonStSimp_time_zero`,
    `tendsto_norm_hirotaOneSolitonNonstSimp_blowup`, `contDiff_hirotaOneSolitonNonstSimp_nls`,
    `isHirotaSol_hirotaOneSolitonNonstSimp_nls`.

## Formalization Notes

None.
-/

noncomputable section

public section

namespace Papers.arxiv_2112_12206

open scoped ComplexConjugate Topology
open Filter

/-! ### Tau functions, general one-solitons, and inverse-scattering correspondence -/

/-- Tau function `τ_{μ,γ}(x, t) = exp(μ x + μ² (i α - i δ μ) t + γ)` for the nonlocal Hirota
equation (`κ = -1`). -/
@[expose] def tauFunc (α δ : ℝ) (μ γ : ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (μ * (x : ℂ) + μ ^ 2 * (Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * μ) *
    (t : ℂ) + γ)

/-- Definitional unfolding of `tauFunc`. -/
theorem tauFunc_def (α δ : ℝ) (μ γ : ℂ) (x t : ℝ) :
    tauFunc α δ μ γ x t = Complex.exp (μ * (x : ℂ) +
      μ ^ 2 * (Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * μ) * (t : ℂ) + γ) :=
  rfl

/-- General standard one-soliton `q_st^(1)` for the nonlocal Hirota equation (`κ = -1`). -/
@[expose] def hirotaOneSolitonSt (α δ : ℝ) (lam μ γ : ℂ) (x t : ℝ) : ℂ :=
  lam * (μ - starRingEnd ℂ μ) ^ 2 * tauFunc α δ μ γ x t /
    ((μ - starRingEnd ℂ μ) ^ 2 +
      (‖lam‖ ^ 2 : ℂ) * tauFunc α δ μ γ x t * parityConj (tauFunc α δ μ γ) x t)

/-- Definitional unfolding of `hirotaOneSolitonSt`. -/
theorem hirotaOneSolitonSt_def (α δ : ℝ) (lam μ γ : ℂ) (x t : ℝ) :
    hirotaOneSolitonSt α δ lam μ γ x t =
      lam * (μ - starRingEnd ℂ μ) ^ 2 * tauFunc α δ μ γ x t /
        ((μ - starRingEnd ℂ μ) ^ 2 +
          (‖lam‖ ^ 2 : ℂ) * tauFunc α δ μ γ x t * parityConj (tauFunc α δ μ γ) x t) :=
  rfl

/-- General nonstandard one-soliton `q_nonst^(1)` for the nonlocal Hirota equation (`κ = -1`). -/
@[expose] def hirotaOneSolitonNonst (α δ μ ν γ θ x t : ℝ) : ℂ :=
  ((μ + ν : ℝ) : ℂ) * tauFunc α δ (μ : ℂ) (Complex.I * (γ : ℂ)) x t /
    (1 + tauFunc α δ (μ : ℂ) (Complex.I * (γ : ℂ)) x t *
      parityConj (tauFunc α δ ((-ν : ℝ) : ℂ) (-Complex.I * (θ : ℂ))) x t)

/-- Definitional unfolding of `hirotaOneSolitonNonst`. -/
theorem hirotaOneSolitonNonst_def (α δ μ ν γ θ x t : ℝ) :
    hirotaOneSolitonNonst α δ μ ν γ θ x t =
      ((μ + ν : ℝ) : ℂ) * tauFunc α δ (μ : ℂ) (Complex.I * (γ : ℂ)) x t /
        (1 + tauFunc α δ (μ : ℂ) (Complex.I * (γ : ℂ)) x t *
          parityConj (tauFunc α δ ((-ν : ℝ) : ℂ) (-Complex.I * (θ : ℂ))) x t) :=
  rfl

private lemma hasDerivAt_cexp_affine (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (a * (y : ℂ) + b))
      (a * Complex.exp (a * (x : ℂ) + b)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  convert ((h1.const_mul a).add_const b).cexp using 1; ring

private lemma hasDerivAt_tauFunc_space (α δ : ℝ) (μ γ : ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ tauFunc α δ μ γ y t) (μ * tauFunc α δ μ γ x t) x := by
  have heq : (fun y : ℝ ↦ tauFunc α δ μ γ y t) = fun y : ℝ ↦ Complex.exp (μ * (y : ℂ) +
      (μ ^ 2 * (Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * μ) * (t : ℂ) + γ)) :=
    funext fun y ↦ by rw [tauFunc_def, add_assoc]
  rw [heq]; convert hasDerivAt_cexp_affine μ _ x using 2; rw [tauFunc_def, add_assoc]

private lemma hasDerivAt_tauFunc_time (α δ : ℝ) (μ γ : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ tauFunc α δ μ γ x s)
      (μ ^ 2 * (Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * μ) * tauFunc α δ μ γ x t) t := by
  have heq : (fun s : ℝ ↦ tauFunc α δ μ γ x s) = fun s : ℝ ↦ Complex.exp
      ((μ ^ 2 * (Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * μ)) * (s : ℂ) +
        (μ * (x : ℂ) + γ)) :=
    funext fun s ↦ by rw [tauFunc_def]; ring_nf
  rw [heq]; convert hasDerivAt_cexp_affine _ _ t using 2; rw [tauFunc_def]; ring_nf

private lemma parityConj_tauFunc_eq (α δ : ℝ) (μ γ : ℂ) (x t : ℝ) :
    parityConj (tauFunc α δ μ γ) x t =
      Complex.exp (-starRingEnd ℂ μ * (x : ℂ) + (starRingEnd ℂ μ) ^ 2 *
        (-Complex.I * (α : ℂ) + Complex.I * (δ : ℂ) * starRingEnd ℂ μ) * (t : ℂ) +
        starRingEnd ℂ γ) := by
  rw [parityConj_def, tauFunc_def, ← Complex.exp_conj]; congr 1
  simp only [map_add, map_mul, map_sub, map_pow, map_neg, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]
  ring

private lemma hasDerivAt_parityConj_tauFunc_space (α δ : ℝ) (μ γ : ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ parityConj (tauFunc α δ μ γ) y t)
      ((-starRingEnd ℂ μ) * parityConj (tauFunc α δ μ γ) x t) x := by
  have heq : (fun y : ℝ ↦ parityConj (tauFunc α δ μ γ) y t) = fun y : ℝ ↦ Complex.exp
      ((-starRingEnd ℂ μ) * (y : ℂ) + ((starRingEnd ℂ μ) ^ 2 *
        (-Complex.I * (α : ℂ) + Complex.I * (δ : ℂ) * starRingEnd ℂ μ) * (t : ℂ) +
        starRingEnd ℂ γ)) :=
    funext fun y ↦ by rw [parityConj_tauFunc_eq, add_assoc]
  rw [heq]; convert hasDerivAt_cexp_affine (-starRingEnd ℂ μ) _ x using 2
  rw [parityConj_tauFunc_eq, add_assoc]

private lemma hasDerivAt_parityConj_tauFunc_time (α δ : ℝ) (μ γ : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ parityConj (tauFunc α δ μ γ) x s)
      ((-starRingEnd ℂ μ) ^ 2 * (-Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * (-starRingEnd ℂ μ)) *
        parityConj (tauFunc α δ μ γ) x t) t := by
  have heq : (fun s : ℝ ↦ parityConj (tauFunc α δ μ γ) x s) = fun s : ℝ ↦ Complex.exp
      (((-starRingEnd ℂ μ) ^ 2 * (-Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) *
        (-starRingEnd ℂ μ))) * (s : ℂ) + (-starRingEnd ℂ μ * (x : ℂ) + starRingEnd ℂ γ)) :=
    funext fun s ↦ by rw [parityConj_tauFunc_eq]; ring_nf
  rw [heq]; convert hasDerivAt_cexp_affine _ _ t using 2; rw [parityConj_tauFunc_eq]; ring_nf

private lemma hirotaResidual_tau_ratio (α δ : ℝ) (a b c0 c1 cq cr : ℂ)
    (hc : cq * cr = c0 * c1 * (a + b) ^ 2) (p r q : ℝ → ℝ → ℂ) (x t : ℝ)
    (hp_x : ∀ y s, HasDerivAt (fun z ↦ p z s) (a * p y s) y)
    (hr_x : ∀ y s, HasDerivAt (fun z ↦ r z s) (b * r y s) y)
    (hp_t : ∀ y s, HasDerivAt (fun w ↦ p y w)
      (a ^ 2 * (Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * a) * p y s) s)
    (hr_t : ∀ y s, HasDerivAt (fun w ↦ r y w)
      (b ^ 2 * (-Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * b) * r y s) s)
    (hD : c0 + c1 * p x t * r x t ≠ 0)
    (hq : ∀ y s, q y s = cq * p y s / (c0 + c1 * p y s * r y s))
    (hconj : parityConj q x t = cr * r x t / (c0 + c1 * p x t * r x t)) :
    hirotaResidual α δ (-1) q x t = 0 := by
  let u : ℝ → ℝ → ℂ := fun y s ↦ c1 * p y s * r y s
  let D : ℝ → ℝ → ℂ := fun y s ↦ c0 + u y s
  have hu_x : ∀ y s, HasDerivAt (fun z ↦ u z s) ((a + b) * u y s) y := fun y s ↦
    (((hp_x y s).const_mul c1).mul (hr_x y s)).congr_deriv (by dsimp only [u]; ring)
  have hD_x : ∀ y s, HasDerivAt (fun z ↦ D z s) ((a + b) * u y s) y := fun y s ↦ by
    simpa [D] using (hu_x y s).const_add c0
  have hD_t : HasDerivAt (fun w ↦ D x w)
      ((a ^ 2 * (Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * a) +
        b ^ 2 * (-Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * b)) * u x t) t :=
    ((((hp_t x t).const_mul c1).mul (hr_t x t)).const_add c0).congr_deriv
      (by dsimp only [u]; ring)
  have hdt : dtC q x t = cq * p x t *
      ((a ^ 2 * (Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * a)) * c0 -
        (b ^ 2 * (-Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * b)) * u x t) / D x t ^ 2 := by
    rw [dtC_def, show (fun w ↦ q x w) = fun w ↦ cq * p x w / D x w from funext (hq x)]
    refine (((hp_t x t).const_mul cq).div hD_t hD).deriv.trans ?_
    dsimp only [D]; ring
  let N1 : ℂ → ℂ := fun v ↦ a * c0 - b * v
  let N2 : ℂ → ℂ := fun v ↦ a ^ 2 * c0 ^ 2 - (a ^ 2 + 4 * a * b + b ^ 2) * c0 * v + b ^ 2 * v ^ 2
  let N3 : ℂ → ℂ := fun v ↦
    (a * N2 v + (a + b) * v * (-(a ^ 2 + 4 * a * b + b ^ 2) * c0 + 2 * b ^ 2 * v)) *
      (c0 + v) - 3 * (a + b) * v * N2 v
  let Q1 : ℝ → ℂ := fun y ↦ cq * p y t * N1 (u y t) / D y t ^ 2
  let Q2 : ℝ → ℂ := fun y ↦ cq * p y t * N2 (u y t) / D y t ^ 3
  have hopen : IsOpen {y : ℝ | D y t ≠ 0} :=
    isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun y ↦ (hD_x y t).continuousAt)
  have hdx1_on : ∀ y, D y t ≠ 0 → dxC q y t = Q1 y := fun y hy ↦ by
    rw [dxC_def, show (fun z ↦ q z t) = fun z ↦ cq * p z t / D z t from funext fun z ↦ hq z t]
    refine (((hp_x y t).const_mul cq).div (hD_x y t) hy).deriv.trans ?_
    dsimp only [Q1, N1, D]; ring
  have hQ2 : ∀ y, D y t ≠ 0 → HasDerivAt Q1 (Q2 y) y := fun y hy ↦ by
    have hN1 : HasDerivAt (fun z ↦ cq * p z t * N1 (u z t))
        (cq * p y t * (a * N1 (u y t) - b * (a + b) * u y t)) y :=
      (((hp_x y t).const_mul cq).mul
        ((hasDerivAt_const y (a * c0)).sub ((hu_x y t).const_mul b))).congr_deriv
        (by simp only [Pi.sub_apply]; dsimp only [N1]; ring)
    have hD2 : HasDerivAt (fun z ↦ D z t ^ 2) (2 * D y t * ((a + b) * u y t)) y :=
      ((hD_x y t).pow 2).congr_deriv (by ring)
    refine (hN1.div hD2 (pow_ne_zero 2 hy)).congr_deriv ?_
    dsimp only [Q2, N2, N1, D]
    have hpow4 : D y t ^ 4 ≠ 0 := pow_ne_zero 4 hy
    field_simp [hy, hpow4]; ring
  have hdx2_on : ∀ y, D y t ≠ 0 → dxC2 q y t = Q2 y := fun y hy ↦ by
    have hev : (fun z ↦ dxC q z t) =ᶠ[nhds y] Q1 :=
      Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ hdx1_on z hz
    rw [dxC2_def, dxC_def, hev.deriv_eq, (hQ2 y hy).deriv]
  have hQ3 : HasDerivAt Q2 (cq * p x t * N3 (u x t) / D x t ^ 4) x := by
    have h1 : HasDerivAt N2
        (-(a ^ 2 + 4 * a * b + b ^ 2) * c0 + 2 * b ^ 2 * u x t) (u x t) := by
      refine (((hasDerivAt_const (u x t) (a ^ 2 * c0 ^ 2)).sub
        ((hasDerivAt_id (u x t)).const_mul ((a ^ 2 + 4 * a * b + b ^ 2) * c0))).add
        ((hasDerivAt_pow 2 (u x t)).const_mul (b ^ 2))).congr_deriv ?_
      simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring
    have hN2d : HasDerivAt (fun z ↦ N2 (u z t))
        ((a + b) * u x t * (-(a ^ 2 + 4 * a * b + b ^ 2) * c0 + 2 * b ^ 2 * u x t)) x := by
      refine (h1.comp x (hu_x x t)).congr_deriv ?_
      ring
    have hD3 : HasDerivAt (fun z ↦ D z t ^ 3) (3 * D x t ^ 2 * ((a + b) * u x t)) x :=
      ((hD_x x t).pow 3).congr_deriv (by simp only [Nat.reduceSub, Nat.cast_ofNat])
    refine ((((hp_x x t).const_mul cq).mul hN2d).div hD3 (pow_ne_zero 3 hD)).congr_deriv ?_
    simp only [Pi.mul_apply]; dsimp only [N3, D]
    have hpow6 : D x t ^ 6 ≠ 0 := pow_ne_zero 6 hD
    field_simp [hD, hpow6]
  have hdx3 : dxC3 q x t = cq * p x t * N3 (u x t) / D x t ^ 4 := by
    have hev : (fun z ↦ dxC2 q z t) =ᶠ[nhds x] Q2 :=
      Filter.eventually_of_mem (hopen.mem_nhds hD) fun z hz ↦ hdx2_on z hz
    rw [dxC3_def, dxC_def, hev.deriv_eq, hQ3.deriv]
  have hdt_I : Complex.I * dtC q x t = cq * p x t *
      (-(a ^ 2 * ((α : ℂ) - (δ : ℂ) * a)) * c0 -
        b ^ 2 * ((α : ℂ) + (δ : ℂ) * b) * u x t) / D x t ^ 2 := by
    rw [hdt, mul_div_assoc']
    have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
    congr 1; linear_combination cq * p x t * (a ^ 2 * ((α : ℂ) - (δ : ℂ) * a) * c0 +
      b ^ 2 * ((α : ℂ) + (δ : ℂ) * b) * u x t) * hIsq
  have hq_val : q x t = cq * p x t / D x t := hq x t
  have hconj_val : parityConj q x t = cr * r x t / D x t := hconj
  rw [hirotaResidual_def, hdt_I, hdx1_on x hD, hdx2_on x hD, hdx3, hq_val, hconj_val]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  have hD' : D x t ≠ 0 := hD
  apply mul_right_cancel₀ (pow_ne_zero 4 hD')
  rw [zero_mul]
  dsimp only [Q1, Q2, N1, N2, N3]
  field_simp [hD']
  dsimp only [D, u]
  linear_combination
    (2 * (α : ℂ) * cq * p x t ^ 2 * r x t * (c0 + c1 * p x t * r x t) -
      6 * (δ : ℂ) * cq * p x t ^ 2 * r x t * (a * c0 - b * (c1 * p x t * r x t))) * hc

/-- `hirotaOneSolitonSt` solves the nonlocal Hirota PDE (`κ = -1`) wherever its denominator is
nonzero. -/
theorem hirotaResidual_hirotaOneSolitonSt (α δ : ℝ) (lam μ γ : ℂ) (x t : ℝ)
    (hden : (μ - starRingEnd ℂ μ) ^ 2 +
      (‖lam‖ ^ 2 : ℂ) * tauFunc α δ μ γ x t * parityConj (tauFunc α δ μ γ) x t ≠ 0) :
    hirotaResidual α δ (-1) (hirotaOneSolitonSt α δ lam μ γ) x t = 0 := by
  have hconj : parityConj (hirotaOneSolitonSt α δ lam μ γ) x t =
      starRingEnd ℂ lam * (μ - starRingEnd ℂ μ) ^ 2 * parityConj (tauFunc α δ μ γ) x t /
        ((μ - starRingEnd ℂ μ) ^ 2 +
          (‖lam‖ ^ 2 : ℂ) * tauFunc α δ μ γ x t * parityConj (tauFunc α δ μ γ) x t) := by
    rw [parityConj_def, hirotaOneSolitonSt_def]
    simp only [map_div₀, map_mul, map_add, map_pow, map_sub, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hpc : starRingEnd ℂ (tauFunc α δ μ γ (-x) t) = parityConj (tauFunc α δ μ γ) x t := by
      rw [parityConj_def]
    have hpc2 : starRingEnd ℂ (parityConj (tauFunc α δ μ γ) (-x) t) = tauFunc α δ μ γ x t := by
      rw [parityConj_def]; simp
    have hd2 : (starRingEnd ℂ μ - μ) ^ 2 = (μ - starRingEnd ℂ μ) ^ 2 := by ring
    rw [hpc, hpc2, hd2]
    ring
  have hnorm : (‖lam‖ ^ 2 : ℂ) = lam * starRingEnd ℂ lam := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  refine hirotaResidual_tau_ratio α δ μ (-starRingEnd ℂ μ) ((μ - starRingEnd ℂ μ) ^ 2)
    (‖lam‖ ^ 2 : ℂ) (lam * (μ - starRingEnd ℂ μ) ^ 2)
    (starRingEnd ℂ lam * (μ - starRingEnd ℂ μ) ^ 2) ?_
    (tauFunc α δ μ γ) (parityConj (tauFunc α δ μ γ)) (hirotaOneSolitonSt α δ lam μ γ) x t
    (hasDerivAt_tauFunc_space α δ μ γ)
    (hasDerivAt_parityConj_tauFunc_space α δ μ γ)
    (hasDerivAt_tauFunc_time α δ μ γ)
    (hasDerivAt_parityConj_tauFunc_time α δ μ γ)
    ?_ (fun y s ↦ by rw [hirotaOneSolitonSt_def]) ?_
  · rw [hnorm]; ring
  · simpa [mul_assoc] using hden
  · simpa [mul_assoc] using hconj

/-- `hirotaOneSolitonNonst` solves the nonlocal Hirota PDE (`κ = -1`) wherever its denominator is
nonzero. -/
theorem hirotaResidual_hirotaOneSolitonNonst (α δ μ ν γ θ x t : ℝ)
    (hden : 1 + tauFunc α δ (μ : ℂ) (Complex.I * (γ : ℂ)) x t *
      parityConj (tauFunc α δ ((-ν : ℝ) : ℂ) (-Complex.I * (θ : ℂ))) x t ≠ 0) :
    hirotaResidual α δ (-1) (hirotaOneSolitonNonst α δ μ ν γ θ) x t = 0 := by
  let p : ℝ → ℝ → ℂ := tauFunc α δ (μ : ℂ) (Complex.I * (γ : ℂ))
  let r : ℝ → ℝ → ℂ := parityConj (tauFunc α δ ((-ν : ℝ) : ℂ) (-Complex.I * (θ : ℂ)))
  have hconj : parityConj (hirotaOneSolitonNonst α δ μ ν γ θ) x t =
      ((μ + ν : ℝ) : ℂ) * r x t / (1 + p x t * r x t) := by
    have hp_inv : starRingEnd ℂ (p (-x) t) = (p x t)⁻¹ := by
      dsimp only [p]
      rw [tauFunc_def, tauFunc_def, ← Complex.exp_conj, ← Complex.exp_neg]
      congr 1
      simp only [map_add, map_mul, map_sub, map_pow, map_neg, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg]
      ring
    have hr_inv : starRingEnd ℂ (r (-x) t) = (r x t)⁻¹ := by
      dsimp only [r]
      rw [parityConj_def, Complex.conj_conj, tauFunc_def, parityConj_tauFunc_eq, ← Complex.exp_neg]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    have hp_ne : p x t ≠ 0 := by dsimp only [p]; rw [tauFunc_def]; exact Complex.exp_ne_zero _
    have hr_ne : r x t ≠ 0 := by
      dsimp only [r]; rw [parityConj_tauFunc_eq]; exact Complex.exp_ne_zero _
    rw [parityConj_def, hirotaOneSolitonNonst_def]
    simp only [map_div₀, map_mul, map_add, map_one, Complex.conj_ofReal]
    change ((μ + ν : ℝ) : ℂ) * starRingEnd ℂ (p (-x) t) /
        (1 + starRingEnd ℂ (p (-x) t) * starRingEnd ℂ (r (-x) t)) =
      ((μ + ν : ℝ) : ℂ) * r x t / (1 + p x t * r x t)
    rw [hp_inv, hr_inv]
    field_simp [hp_ne, hr_ne]
    ring
  have hr_x : ∀ y s, HasDerivAt (fun z ↦ r z s) ((ν : ℂ) * r y s) y := fun y s ↦ by
    simpa [r, Complex.conj_ofReal, Complex.ofReal_neg] using
      hasDerivAt_parityConj_tauFunc_space α δ ((-ν : ℝ) : ℂ) (-Complex.I * (θ : ℂ)) y s
  have hr_t : ∀ y s, HasDerivAt (fun w ↦ r y w)
      ((ν : ℂ) ^ 2 * (-Complex.I * (α : ℂ) - Complex.I * (δ : ℂ) * (ν : ℂ)) * r y s) s :=
    fun y s ↦ by
      simpa [r, Complex.conj_ofReal, Complex.ofReal_neg] using
        hasDerivAt_parityConj_tauFunc_time α δ ((-ν : ℝ) : ℂ) (-Complex.I * (θ : ℂ)) y s
  refine hirotaResidual_tau_ratio α δ (μ : ℂ) (ν : ℂ) 1 1
    ((μ + ν : ℝ) : ℂ) ((μ + ν : ℝ) : ℂ) ?_ p r (hirotaOneSolitonNonst α δ μ ν γ θ) x t
    (hasDerivAt_tauFunc_space α δ (μ : ℂ) (Complex.I * (γ : ℂ)))
    hr_x
    (hasDerivAt_tauFunc_time α δ (μ : ℂ) (Complex.I * (γ : ℂ)))
    hr_t
    ?_ (fun y s ↦ by rw [hirotaOneSolitonNonst_def]; simp [p, r]) ?_
  · push_cast; ring
  · simpa [p, r] using hden
  · simpa [p, r] using hconj

/-- Inverse-scattering one-soliton expression from Li and Tian (eq. (7.15) therein), written in
parameters `(α, β, η₁, \bar{η}₁, θ₁, \bar{θ}₁)`. -/
@[expose] def liTianOneSoliton (α β η₁ ηBar₁ θ₁ θBar₁ x t : ℝ) : ℂ :=
  (-2 * ((η₁ : ℂ) - ηBar₁) *
    Complex.exp (2 * (η₁ : ℂ) * x + 4 * Complex.I * α * η₁ ^ 2 * t -
      8 * Complex.I * β * η₁ ^ 3 * t - Complex.I * θ₁)) /
    (1 - Complex.exp (2 * ((η₁ : ℂ) - ηBar₁) * x +
      4 * Complex.I * α * (η₁ ^ 2 - ηBar₁ ^ 2) * t -
      8 * Complex.I * β * (η₁ ^ 3 - ηBar₁ ^ 3) * t -
      Complex.I * (θ₁ + θBar₁)))

/-- Definitional unfolding of `liTianOneSoliton`. -/
theorem liTianOneSoliton_def (α β η₁ ηBar₁ θ₁ θBar₁ x t : ℝ) :
    liTianOneSoliton α β η₁ ηBar₁ θ₁ θBar₁ x t =
      (-2 * ((η₁ : ℂ) - ηBar₁) *
        Complex.exp (2 * (η₁ : ℂ) * x + 4 * Complex.I * α * η₁ ^ 2 * t -
          8 * Complex.I * β * η₁ ^ 3 * t - Complex.I * θ₁)) /
        (1 - Complex.exp (2 * ((η₁ : ℂ) - ηBar₁) * x +
          4 * Complex.I * α * (η₁ ^ 2 - ηBar₁ ^ 2) * t -
          8 * Complex.I * β * (η₁ ^ 3 - ηBar₁ ^ 3) * t -
          Complex.I * (θ₁ + θBar₁))) :=
  rfl

/-- Exact parameter correspondence (`arXiv:2112.12206v1`, line 173): under `β = δ`, `η₁ = μ / 2`,
`\bar{η}₁ = -ν / 2`, `θ₁ = -γ + π`, and `\bar{θ}₁ = -θ`, `liTianOneSoliton` converts verbatim
into `hirotaOneSolitonNonst`. -/
theorem liTianOneSoliton_eq_hirotaOneSolitonNonst (α δ μ ν γ θ x t : ℝ) :
    liTianOneSoliton α δ (μ / 2) (-ν / 2) (-γ + Real.pi) (-θ) x t =
      hirotaOneSolitonNonst α δ μ ν γ θ x t := by
  rw [liTianOneSoliton_def, hirotaOneSolitonNonst_def, tauFunc_def, parityConj_tauFunc_eq]
  have hpi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [Complex.exp_neg, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hnum : Complex.exp (2 * ((μ / 2 : ℝ) : ℂ) * x +
      4 * Complex.I * α * ((μ / 2 : ℝ) : ℂ) ^ 2 * t -
      8 * Complex.I * δ * ((μ / 2 : ℝ) : ℂ) ^ 3 * t -
      Complex.I * ((-γ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp ((μ : ℂ) * x + (μ : ℂ) ^ 2 * (Complex.I * α - Complex.I * δ * μ) * t +
        Complex.I * γ) := by
    rw [show 2 * ((μ / 2 : ℝ) : ℂ) * x + 4 * Complex.I * α * ((μ / 2 : ℝ) : ℂ) ^ 2 * t -
        8 * Complex.I * δ * ((μ / 2 : ℝ) : ℂ) ^ 3 * t - Complex.I * ((-γ + Real.pi : ℝ) : ℂ) =
        ((μ : ℂ) * x + (μ : ℂ) ^ 2 * (Complex.I * α - Complex.I * δ * μ) * t + Complex.I * γ) +
          -(Complex.I * (Real.pi : ℂ)) by push_cast; ring,
      Complex.exp_add, hpi]
    ring
  have hden : Complex.exp (2 * (((μ / 2 : ℝ) : ℂ) - ((-ν / 2 : ℝ) : ℂ)) * x +
      4 * Complex.I * α * (((μ / 2 : ℝ) : ℂ) ^ 2 - ((-ν / 2 : ℝ) : ℂ) ^ 2) * t -
      8 * Complex.I * δ * (((μ / 2 : ℝ) : ℂ) ^ 3 - ((-ν / 2 : ℝ) : ℂ) ^ 3) * t -
      Complex.I * (((-γ + Real.pi : ℝ) : ℂ) + ((-θ : ℝ) : ℂ))) =
      -(Complex.exp ((μ : ℂ) * x + (μ : ℂ) ^ 2 * (Complex.I * α - Complex.I * δ * μ) * t +
          Complex.I * γ) *
        Complex.exp (-starRingEnd ℂ ((-ν : ℝ) : ℂ) * x +
          (starRingEnd ℂ ((-ν : ℝ) : ℂ)) ^ 2 *
            (-Complex.I * α + Complex.I * δ * starRingEnd ℂ ((-ν : ℝ) : ℂ)) * t +
          starRingEnd ℂ (-Complex.I * (θ : ℂ)))) := by
    rw [← Complex.exp_add, show 2 * (((μ / 2 : ℝ) : ℂ) - ((-ν / 2 : ℝ) : ℂ)) * x +
        4 * Complex.I * α * (((μ / 2 : ℝ) : ℂ) ^ 2 - ((-ν / 2 : ℝ) : ℂ) ^ 2) * t -
        8 * Complex.I * δ * (((μ / 2 : ℝ) : ℂ) ^ 3 - ((-ν / 2 : ℝ) : ℂ) ^ 3) * t -
        Complex.I * (((-γ + Real.pi : ℝ) : ℂ) + ((-θ : ℝ) : ℂ)) =
        (((μ : ℂ) * x + (μ : ℂ) ^ 2 * (Complex.I * α - Complex.I * δ * μ) * t + Complex.I * γ) +
          (-starRingEnd ℂ ((-ν : ℝ) : ℂ) * x + (starRingEnd ℂ ((-ν : ℝ) : ℂ)) ^ 2 *
            (-Complex.I * α + Complex.I * δ * starRingEnd ℂ ((-ν : ℝ) : ℂ)) * t +
            starRingEnd ℂ (-Complex.I * (θ : ℂ)))) +
          -(Complex.I * (Real.pi : ℂ)) by
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
        push_cast; ring,
      Complex.exp_add, hpi]
    ring
  rw [hnum, hden]; push_cast; ring

/-- `liTianOneSoliton` under the line-173 parameter identification solves the nonlocal Hirota PDE
wherever its denominator is nonzero. -/
theorem hirotaResidual_liTianOneSoliton (α δ μ ν γ θ x t : ℝ)
    (hden : 1 + tauFunc α δ (μ : ℂ) (Complex.I * (γ : ℂ)) x t *
      parityConj (tauFunc α δ ((-ν : ℝ) : ℂ) (-Complex.I * (θ : ℂ))) x t ≠ 0) :
    hirotaResidual α δ (-1)
      (liTianOneSoliton α δ (μ / 2) (-ν / 2) (-γ + Real.pi) (-θ)) x t = 0 := by
  have heq : liTianOneSoliton α δ (μ / 2) (-ν / 2) (-γ + Real.pi) (-θ) =
      hirotaOneSolitonNonst α δ μ ν γ θ :=
    funext₂ (liTianOneSoliton_eq_hirotaOneSolitonNonst α δ μ ν γ θ)
  rw [heq]
  exact hirotaResidual_hirotaOneSolitonNonst α δ μ ν γ θ x t hden

/-! ### Simplified one-solitons, blow-up times, and nonlocal NLS regularity -/

/-- Simplified standard one-soliton `q_{st,s}^{(1)} = μ e^{-i α μ² t} csc[μ (x + i δ μ² t)]`. -/
@[expose] def hirotaOneSolitonStSimp (α δ μ x t : ℝ) : ℂ :=
  (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
    Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)))

/-- Definitional unfolding of `hirotaOneSolitonStSimp`. -/
theorem hirotaOneSolitonStSimp_def (α δ μ x t : ℝ) :
    hirotaOneSolitonStSimp α δ μ x t =
      (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) :=
  rfl

/-- Simplified nonstandard one-soliton
`q_{nonst,s}^{(1)} = μ e^{i α μ² t} sech[μ (x - i δ μ² t)]`. -/
@[expose] def hirotaOneSolitonNonstSimp (α δ μ x t : ℝ) : ℂ :=
  (μ : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
    Complex.sech ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)))

/-- Definitional unfolding of `hirotaOneSolitonNonstSimp`. -/
theorem hirotaOneSolitonNonstSimp_def (α δ μ x t : ℝ) :
    hirotaOneSolitonNonstSimp α δ μ x t =
      (μ : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.sech ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) :=
  rfl

/-- Coordinate-form rewrite of `hirotaOneSolitonNonstSimp` in terms of `coordZ`. -/
theorem hirotaOneSolitonNonstSimp_eq_ansatz (α δ μ x t : ℝ) :
    hirotaOneSolitonNonstSimp α δ μ x t =
      (μ : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.sech ((μ : ℂ) * coordZ δ μ x t) := by
  rw [hirotaOneSolitonNonstSimp_def, coordZ_def]

private lemma hirotaOneSolitonSt_spec_den_aux (α δ μ x t : ℝ) :
    (Complex.I * (μ : ℂ) - starRingEnd ℂ (Complex.I * (μ : ℂ))) ^ 2 +
      (‖-2 * Complex.I * (μ : ℂ)‖ ^ 2 : ℂ) *
        tauFunc α δ (Complex.I * (μ : ℂ)) 0 x t *
        parityConj (tauFunc α δ (Complex.I * (μ : ℂ)) 0) x t =
      4 * (μ : ℂ) ^ 2 *
        (Complex.exp (Complex.I * ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 *
          (t : ℂ)))) *
        (Complex.exp (Complex.I * ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 *
          (t : ℂ)))) -
          Complex.exp (-(Complex.I * ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 *
          (t : ℂ))))))) ∧
    (Complex.I * (μ : ℂ) - starRingEnd ℂ (Complex.I * (μ : ℂ))) ^ 2 = -4 * (μ : ℂ) ^ 2 ∧
    tauFunc α δ (Complex.I * (μ : ℂ)) 0 x t =
      Complex.exp (-Complex.I * α * μ ^ 2 * t) *
        Complex.exp (Complex.I * ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 *
          (t : ℂ)))) := by
  set w : ℂ := (μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  rw [tauFunc_def, parityConj_tauFunc_eq]
  have hdiff2 : (Complex.I * (μ : ℂ) - starRingEnd ℂ (Complex.I * (μ : ℂ))) ^ 2 =
      -4 * (μ : ℂ) ^ 2 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf; simp only [Complex.I_sq]; ring
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; norm_num
  have htau : Complex.exp (Complex.I * (μ : ℂ) * x + (Complex.I * (μ : ℂ)) ^ 2 *
      (Complex.I * α - Complex.I * δ * (Complex.I * μ)) * t + 0) =
      Complex.exp (-Complex.I * α * μ ^ 2 * t) * Complex.exp (Complex.I * w) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [w]
    ring_nf; simp only [Complex.I_sq, hI3, hI4]; ring
  have htauc : Complex.exp (-starRingEnd ℂ (Complex.I * (μ : ℂ)) * x +
      (starRingEnd ℂ (Complex.I * (μ : ℂ))) ^ 2 *
        (-Complex.I * α + Complex.I * δ * starRingEnd ℂ (Complex.I * μ)) * t +
      starRingEnd ℂ 0) =
      Complex.exp (Complex.I * α * μ ^ 2 * t) * Complex.exp (Complex.I * w) := by
    rw [← Complex.exp_add]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_zero]; dsimp only [w]
    ring_nf; simp only [Complex.I_sq, hI3, hI4]; ring
  have hnorm : (‖-2 * Complex.I * (μ : ℂ)‖ ^ 2 : ℂ) = 4 * (μ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring_nf; simp only [Complex.I_sq]; ring
  have hEE : Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hew2 : Complex.exp (Complex.I * w) * Complex.exp (-(Complex.I * w)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine ⟨?_, hdiff2, htau⟩
  rw [hdiff2, hnorm, htau, htauc]
  linear_combination 4 * (μ : ℂ) ^ 2 * Complex.exp (Complex.I * w) ^ 2 * hEE +
    4 * (μ : ℂ) ^ 2 * hew2

private lemma complex_sin_eq_exp_sub (w : ℂ) :
    Complex.sin w = (Complex.exp (Complex.I * w) - Complex.exp (-(Complex.I * w))) /
      (2 * Complex.I) := by
  rw [Complex.sin]; field_simp [Complex.I_ne_zero]
  rw [show -(w * Complex.I) = -(Complex.I * w) by ring, show w * Complex.I = Complex.I * w by ring]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Exact specialization of `hirotaOneSolitonSt` to `hirotaOneSolitonStSimp` under
`μ ↦ i μ`, `γ ↦ 0`, `λ ↦ -2 i μ`. -/
theorem hirotaOneSolitonSt_spec_eq (α δ μ x t : ℝ) :
    hirotaOneSolitonSt α δ (-2 * Complex.I * (μ : ℂ)) (Complex.I * (μ : ℂ)) 0 x t =
      hirotaOneSolitonStSimp α δ μ x t := by
  rw [hirotaOneSolitonSt_def, hirotaOneSolitonStSimp_def, Complex.csc_def]
  let w : ℂ := (μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  obtain ⟨hden, hdiff2, htau⟩ := hirotaOneSolitonSt_spec_den_aux α δ μ x t
  change (-2 * Complex.I * (μ : ℂ)) *
      (Complex.I * (μ : ℂ) - starRingEnd ℂ (Complex.I * (μ : ℂ))) ^ 2 *
      tauFunc α δ (Complex.I * (μ : ℂ)) 0 x t / _ =
      (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) * (Complex.sin w)⁻¹
  rw [hden, hdiff2, htau, complex_sin_eq_exp_sub w]
  dsimp only [w]
  by_cases hμ : (μ : ℂ) = 0
  · simp [hμ]
  · by_cases hsw : Complex.exp (Complex.I * ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) *
        (μ : ℂ) ^ 2 * (t : ℂ)))) - Complex.exp (-(Complex.I * ((μ : ℂ) * ((x : ℂ) +
        Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))))) = 0
    · simp [hsw]
    · field_simp [hμ, Complex.exp_ne_zero _, hsw]

/-- Exact specialization of `hirotaOneSolitonNonst` to `hirotaOneSolitonNonstSimp` under
`γ = θ = 0` and `ν = μ`. -/
theorem hirotaOneSolitonNonst_spec_eq (α δ μ x t : ℝ) :
    hirotaOneSolitonNonst α δ μ μ 0 0 x t = hirotaOneSolitonNonstSimp α δ μ x t := by
  rw [hirotaOneSolitonNonst_def, hirotaOneSolitonNonstSimp_def, tauFunc_def, parityConj_tauFunc_eq,
    Complex.sech_def, Complex.cosh]
  set w : ℂ := (μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  have h1 : Complex.exp ((μ : ℂ) * x + (μ : ℂ) ^ 2 * (Complex.I * α - Complex.I * δ * μ) * t +
      Complex.I * (0 : ℝ)) = Complex.exp (Complex.I * α * μ ^ 2 * t) * Complex.exp w := by
    rw [← Complex.exp_add]; congr 1; dsimp only [w]; simp; ring
  have h2 : Complex.exp (-starRingEnd ℂ ((-μ : ℝ) : ℂ) * x +
      (starRingEnd ℂ ((-μ : ℝ) : ℂ)) ^ 2 *
        (-Complex.I * α + Complex.I * δ * starRingEnd ℂ ((-μ : ℝ) : ℂ)) * t +
      starRingEnd ℂ (-Complex.I * ((0 : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * α * μ ^ 2 * t) * Complex.exp w := by
    rw [← Complex.exp_add]; congr 1; dsimp only [w]; simp; ring
  have hEE : Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hew : Complex.exp w * Complex.exp (-w) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h1, h2]
  have hden : 1 + Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) * Complex.exp w *
      (Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) * Complex.exp w) =
      Complex.exp w * (Complex.exp w + Complex.exp (-w)) := by
    linear_combination Complex.exp w ^ 2 * hEE - hew
  rw [hden]; push_cast
  by_cases hc : Complex.exp w + Complex.exp (-w) = 0
  · simp [hc]
  · field_simp [Complex.exp_ne_zero _, hc]; ring

/-- `hirotaOneSolitonStSimp` solves the nonlocal Hirota PDE (`κ = -1`) wherever
`sin(μ (x + i δ μ² t)) ≠ 0`. -/
theorem hirotaResidual_hirotaOneSolitonStSimp (α δ μ x t : ℝ)
    (hsin : Complex.sin ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) ≠
      0) :
    hirotaResidual α δ (-1) (hirotaOneSolitonStSimp α δ μ) x t = 0 := by
  rw [show hirotaOneSolitonStSimp α δ μ =
      hirotaOneSolitonSt α δ (-2 * Complex.I * (μ : ℂ)) (Complex.I * (μ : ℂ)) 0 from
    funext₂ fun y s ↦ (hirotaOneSolitonSt_spec_eq α δ μ y s).symm]
  refine hirotaResidual_hirotaOneSolitonSt α δ _ _ 0 x t ?_
  let w : ℂ := (μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  have hμ : (μ : ℂ) ≠ 0 := fun h0 ↦
    hsin (by change Complex.sin w = 0; dsimp only [w]; rw [h0, zero_mul, Complex.sin_zero])
  have hsw : Complex.exp (Complex.I * w) - Complex.exp (-(Complex.I * w)) ≠ 0 := fun h0 ↦
    hsin (by rw [complex_sin_eq_exp_sub w, h0, zero_div])
  rw [(hirotaOneSolitonSt_spec_den_aux α δ μ x t).1]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hμ))
    (mul_ne_zero (Complex.exp_ne_zero _) hsw)

/-- `hirotaOneSolitonNonstSimp` solves the nonlocal Hirota PDE (`κ = -1`) wherever
`cosh(μ (x - i δ μ² t)) ≠ 0`. -/
theorem hirotaResidual_hirotaOneSolitonNonstSimp (α δ μ x t : ℝ)
    (hcosh : Complex.cosh ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) ≠
      0) :
    hirotaResidual α δ (-1) (hirotaOneSolitonNonstSimp α δ μ) x t = 0 := by
  rw [show hirotaOneSolitonNonstSimp α δ μ = hirotaOneSolitonNonst α δ μ μ 0 0 from
    funext₂ fun y s ↦ (hirotaOneSolitonNonst_spec_eq α δ μ y s).symm]
  refine hirotaResidual_hirotaOneSolitonNonst α δ μ μ 0 0 x t ?_
  rw [tauFunc_def, parityConj_tauFunc_eq]
  set w : ℂ := (μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  have harg : (μ : ℂ) * x + (μ : ℂ) ^ 2 * (Complex.I * α - Complex.I * δ * μ) * t +
      Complex.I * (0 : ℝ) + (-starRingEnd ℂ ((-μ : ℝ) : ℂ) * x +
      (starRingEnd ℂ ((-μ : ℝ) : ℂ)) ^ 2 *
        (-Complex.I * α + Complex.I * δ * starRingEnd ℂ ((-μ : ℝ) : ℂ)) * t +
      starRingEnd ℂ (-Complex.I * ((0 : ℝ) : ℂ))) = 2 * w := by
    simp; dsimp only [w]; ring
  rw [← Complex.exp_add, harg]
  intro h0; apply hcosh; rw [Complex.cosh]
  have hew : Complex.exp w * Complex.exp (-w) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp (2 * w) = Complex.exp w * Complex.exp w := by
    rw [← Complex.exp_add, two_mul]
  have hsum : Complex.exp w + Complex.exp (-w) = (Complex.exp w)⁻¹ * (1 + Complex.exp (2 * w)) := by
    field_simp [Complex.exp_ne_zero _]; rw [mul_comm w 2, h2, mul_add, hew]; ring
  rw [hsum, h0, mul_zero, zero_div]

/-- `hirotaOneSolitonNonstSimp` solves the nonlocal Hirota PDE for all `x : ℝ` at any time `t`
satisfying `Real.cos (δ * μ ^ 3 * t) ≠ 0`. -/
theorem hirotaResidual_hirotaOneSolitonNonstSimp_of_cos_ne_zero (α δ μ x t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    hirotaResidual α δ (-1) (hirotaOneSolitonNonstSimp α δ μ) x t = 0 := by
  refine hirotaResidual_hirotaOneSolitonNonstSimp α δ μ x t
    (Complex.cosh_ne_zero_of_cos_im_ne_zero ?_)
  have heq : (μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
      ((μ * x : ℝ) : ℂ) + ((-(δ * μ ^ 3 * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have him : ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))).im =
      -(δ * μ ^ 3 * t) := by
    rw [heq]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]; ring
  simpa [him, Real.cos_neg] using hcos

/-- At the origin `(x, t) = (0, 0)`, the `csc` denominator of `hirotaOneSolitonStSimp` vanishes
(`arXiv:2112.12206v1`, line 181). -/
theorem hirotaOneSolitonStSimp_zero_zero (α δ μ : ℝ) :
    Complex.sin ((μ : ℂ) * ((0 : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (0 : ℝ))) = 0 ∧
      hirotaOneSolitonStSimp α δ μ 0 0 = 0 := by
  rw [hirotaOneSolitonStSimp_def, Complex.csc_def]
  simp

/-- For `μ ≠ 0`, `hirotaOneSolitonStSimp` blows up as `x → 0` along `t = 0`. -/
theorem tendsto_norm_hirotaOneSolitonStSimp_zero (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (fun x : ℝ ↦ ‖hirotaOneSolitonStSimp α δ μ x 0‖) (𝓝[≠] 0) atTop := by
  have hnorm : (fun x : ℝ ↦ ‖hirotaOneSolitonStSimp α δ μ x 0‖) =
      fun x : ℝ ↦ |μ| * (|Real.sin (μ * x)|)⁻¹ := by
    ext x; rw [hirotaOneSolitonStSimp_def, Complex.csc_def]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_inv]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hlin : Tendsto (fun x : ℝ ↦ μ * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ ↦ μ * x) := continuous_const.mul continuous_id
      have ht : Tendsto (fun x : ℝ ↦ μ * x) (𝓝 0) (𝓝 0) := by
        simpa [mul_zero] using (hcont.continuousAt (x := 0)).tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact mul_ne_zero hμ hx
  have hsin_gt : Tendsto (fun y : ℝ ↦ |Real.sin y|) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun y : ℝ ↦ |Real.sin y|) (𝓝 0) (𝓝 0) := by
        simpa using (Real.continuous_sin.abs.continuousAt (x := 0)).tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds
        (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩),
        self_mem_nhdsWithin] with y hy hne
      rw [Set.mem_Ioi, abs_pos]
      rcases (Set.mem_compl_singleton_iff.mp hne).lt_or_gt with hlt | hgt
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt hy.1).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt hy.2).ne'
  exact (hsin_gt.comp hlin).inv_tendsto_nhdsGT_zero.const_mul_atTop (abs_pos.mpr hμ)

/-- For `x = 0`, `δ ≠ 0`, and `μ ≠ 0`, `hirotaOneSolitonStSimp` is singular at `t_s = 0` with
`‖hirotaOneSolitonStSimp α δ μ 0 t‖ → ∞` as `t → 0` (`arXiv:2112.12206v1`, line 181). -/
theorem tendsto_norm_hirotaOneSolitonStSimp_time_zero (α : ℝ) {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖hirotaOneSolitonStSimp α δ μ 0 t‖) (𝓝[≠] 0) atTop := by
  have hden : δ * μ ^ 3 ≠ 0 := mul_ne_zero hδ (pow_ne_zero 3 hμ)
  have hnorm : (fun t : ℝ ↦ ‖hirotaOneSolitonStSimp α δ μ 0 t‖) =
      fun t : ℝ ↦ |μ| * (|Real.sinh (δ * μ ^ 3 * t)|)⁻¹ := by
    ext t; rw [hirotaOneSolitonStSimp_def, Complex.csc_def]
    have hpeq : Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
        Complex.exp (((-(α * μ ^ 2 * t) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
    have harg : (μ : ℂ) * ((0 : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
        ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.ofReal_zero, hpeq, harg, Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_mul,
      norm_mul, Complex.norm_exp_ofReal_mul_I _, mul_one, norm_inv, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [hnorm]
  have hsinh_gt : Tendsto (fun t : ℝ ↦ |Real.sinh (δ * μ ^ 3 * t)|) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ |Real.sinh (δ * μ ^ 3 * t)|) :=
        Real.continuous_sinh.abs.comp (continuous_const.mul continuous_id)
      have ht : Tendsto (fun t : ℝ ↦ |Real.sinh (δ * μ ^ 3 * t)|) (𝓝 0) (𝓝 0) := by
        simpa using (hcont.continuousAt (x := 0)).tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_Ioi, abs_pos]
      intro hs0
      have h0 : δ * μ ^ 3 * t = 0 :=
        Real.sinh_strictMono.injective (by simpa [Real.sinh_zero] using hs0)
      exact ht ((mul_eq_zero.mp h0).resolve_left hden)
  exact hsinh_gt.inv_tendsto_nhdsGT_zero.const_mul_atTop (abs_pos.mpr hμ)

private lemma complex_cosh_I_mul (z : ℂ) : Complex.cosh (Complex.I * z) = Complex.cos z := by
  rw [Complex.cosh, Complex.cos, mul_comm Complex.I z, mul_comm (-z) Complex.I]; congr 1; ring_nf

/-- Zero-locus characterization of `hirotaOneSolitonNonstSimp` at `x = 0`:
`cosh(-i δ μ³ t) = 0 ↔ ∃ k : ℤ, δ * μ³ * t = (2 * k + 1) * π / 2`. -/
theorem cosh_hirotaOneSolitonNonstSimp_zero_eq_zero_iff (δ μ t : ℝ) :
    Complex.cosh ((μ : ℂ) * ((0 : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) = 0 ↔
      ∃ k : ℤ, δ * μ ^ 3 * t = (2 * k + 1) * Real.pi / 2 := by
  rw [show (μ : ℂ) * ((0 : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
      -(Complex.I * ((δ * μ ^ 3 * t : ℝ) : ℂ)) by push_cast; ring,
    Complex.cosh_neg, complex_cosh_I_mul, ← Complex.ofReal_cos, Complex.ofReal_eq_zero,
    Real.cos_eq_zero_iff]

/-- The denominator `cosh` of `hirotaOneSolitonNonstSimp` vanishes at `x = 0` and
`t_s = (4n + 1) π / (2 δ μ³)` for all `n : ℤ` when `δ ≠ 0` and `μ ≠ 0`. -/
theorem cosh_hirotaOneSolitonNonstSimp_blowup_time {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ ≠ 0)
    (n : ℤ) :
    let t_s : ℝ := (4 * n + 1) * Real.pi / (2 * δ * μ ^ 3)
    Complex.cosh ((μ : ℂ) * ((0 : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t_s : ℂ))) = 0 := by
  intro t_s; rw [cosh_hirotaOneSolitonNonstSimp_zero_eq_zero_iff]
  refine ⟨2 * n, ?_⟩; dsimp only [t_s]
  field_simp [mul_ne_zero hδ (pow_ne_zero 3 hμ)]; push_cast; ring

/-- The complementary sequence `t_s = (4n + 3) π / (2 δ μ³)` also vanishes `cosh` at `x = 0`. -/
theorem cosh_hirotaOneSolitonNonstSimp_blowup_time_three {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ ≠ 0)
    (n : ℤ) :
    let t_s : ℝ := (4 * n + 3) * Real.pi / (2 * δ * μ ^ 3)
    Complex.cosh ((μ : ℂ) * ((0 : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t_s : ℂ))) = 0 := by
  intro t_s; rw [cosh_hirotaOneSolitonNonstSimp_zero_eq_zero_iff]
  refine ⟨2 * n + 1, ?_⟩; dsimp only [t_s]
  field_simp [mul_ne_zero hδ (pow_ne_zero 3 hμ)]; push_cast; ring

private lemma tendsto_norm_hirotaOneSolitonNonstSimp_odd_half_pi (α : ℝ) {δ μ : ℝ}
    (hδ : δ ≠ 0) (hμ : μ ≠ 0) (k : ℤ) :
    let t_s : ℝ := (2 * k + 1) * Real.pi / (2 * δ * μ ^ 3)
    Tendsto (fun t : ℝ ↦ ‖hirotaOneSolitonNonstSimp α δ μ 0 t‖) (𝓝[≠] t_s) atTop := by
  intro t_s
  have hden : δ * μ ^ 3 ≠ 0 := mul_ne_zero hδ (pow_ne_zero 3 hμ)
  have hnorm : (fun t : ℝ ↦ ‖hirotaOneSolitonNonstSimp α δ μ 0 t‖) =
      fun t : ℝ ↦ |μ| * (|Real.cos (δ * μ ^ 3 * t)|)⁻¹ := by
    ext t; rw [hirotaOneSolitonNonstSimp_def, Complex.sech_def, Complex.ofReal_zero]
    have harg : (μ : ℂ) * ((0 : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
        -(Complex.I * ((δ * μ ^ 3 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [harg, Complex.cosh_neg, complex_cosh_I_mul, ← Complex.ofReal_cos, norm_mul, norm_mul,
      show Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
        Complex.exp (((α * μ ^ 2 * t : ℝ) : ℂ) * Complex.I) from by congr 1; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I _, mul_one, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  rw [hnorm]
  have hy_ts : δ * μ ^ 3 * t_s = (2 * k + 1) * Real.pi / 2 := by
    dsimp only [t_s]; field_simp [hden]
  have hcos_gt : Tendsto (fun t : ℝ ↦ |Real.cos (δ * μ ^ 3 * t)|) (𝓝[≠] t_s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ |Real.cos (δ * μ ^ 3 * t)|) :=
        Real.continuous_cos.abs.comp (continuous_const.mul continuous_id)
      have h0 : |Real.cos (δ * μ ^ 3 * t_s)| = 0 := by
        rw [hy_ts, Real.cos_eq_zero_iff.mpr ⟨k, rfl⟩, abs_zero]
      have ht : Tendsto (fun t : ℝ ↦ |Real.cos (δ * μ ^ 3 * t)|) (𝓝 t_s) (𝓝 0) := by
        simpa [h0] using (hcont.continuousAt (x := t_s)).tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds t_s (div_pos Real.pi_pos (abs_pos.mpr hden))),
        self_mem_nhdsWithin] with t ht hne
      rw [Set.mem_Ioi, abs_pos]; intro hcos0
      obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcos0
      have hmk : m ≠ k := fun heq ↦ by
        subst heq; exact hne (mul_left_cancel₀ hden (by linarith))
      have hge1 : (1 : ℝ) ≤ |(m - k : ℤ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmk)
      have hdist : Real.pi ≤ |δ * μ ^ 3| * dist t t_s := by
        rw [Real.dist_eq, ← abs_mul, show (δ * μ ^ 3) * (t - t_s) =
            ((m - k : ℤ) : ℝ) * Real.pi by rw [mul_sub, hm, hy_ts]; push_cast; ring,
          abs_mul, abs_of_pos Real.pi_pos]
        exact le_mul_of_one_le_left Real.pi_pos.le (by simpa using hge1)
      have hlt : |δ * μ ^ 3| * dist t t_s < Real.pi := by
        calc |δ * μ ^ 3| * dist t t_s < |δ * μ ^ 3| * (Real.pi / |δ * μ ^ 3|) :=
            mul_lt_mul_of_pos_left (Metric.mem_ball.mp ht) (abs_pos.mpr hden)
          _ = Real.pi := mul_div_cancel₀ Real.pi (abs_ne_zero.mpr hden)
      linarith
  exact hcos_gt.inv_tendsto_nhdsGT_zero.const_mul_atTop (abs_pos.mpr hμ)

/-- Rogue-wave blow-up (`arXiv:2112.12206v1`, line 181): for `δ ≠ 0`, `μ ≠ 0`, and every `n : ℤ`,
`‖hirotaOneSolitonNonstSimp α δ μ 0 t‖ → ∞` as `t → (4n + 1) π / (2 δ μ³)` (`t ≠ t_s`). -/
theorem tendsto_norm_hirotaOneSolitonNonstSimp_blowup (α : ℝ) {δ μ : ℝ}
    (hδ : δ ≠ 0) (hμ : μ ≠ 0) (n : ℤ) :
    let t_s : ℝ := (4 * n + 1) * Real.pi / (2 * δ * μ ^ 3)
    Tendsto (fun t : ℝ ↦ ‖hirotaOneSolitonNonstSimp α δ μ 0 t‖) (𝓝[≠] t_s) atTop := by
  have h := tendsto_norm_hirotaOneSolitonNonstSimp_odd_half_pi α hδ hμ (2 * n)
  have hts : (2 * ((2 * n : ℤ) : ℝ) + 1) * Real.pi / (2 * δ * μ ^ 3) =
      (4 * (n : ℝ) + 1) * Real.pi / (2 * δ * μ ^ 3) := by
    push_cast; ring
  dsimp only
  rw [← hts]
  exact h

/-- For `δ = 0` (the nonlocal NLS reduction), `hirotaOneSolitonNonstSimp α 0 μ` is smooth (`C^∞`)
on all of `ℝ × ℝ`. -/
theorem contDiff_hirotaOneSolitonNonstSimp_nls (α μ : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ hirotaOneSolitonNonstSimp α 0 μ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ hirotaOneSolitonNonstSimp α 0 μ p.1 p.2) =
      fun p : ℝ × ℝ ↦ (μ : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (p.2 : ℂ)) *
        ((Real.sech (μ * p.1) : ℝ) : ℂ) := by
    ext p
    rw [hirotaOneSolitonNonstSimp_def, Complex.ofReal_sech]
    simp
  rw [heq]
  have hphase : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (p.2 : ℂ))) :=
    ContDiff.cexp (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))))
  have hsech : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ((Real.sech (μ * p.1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sech.comp (contDiff_const.mul contDiff_fst))
  exact (contDiff_const.mul hphase).mul hsech

/-- For `δ = 0`, `hirotaOneSolitonNonstSimp α 0 μ` solves the nonlocal NLS equation
(`IsHirotaSol α 0 (-1)`) globally on `ℝ × ℝ`. -/
theorem isHirotaSol_hirotaOneSolitonNonstSimp_nls (α μ : ℝ) :
    IsHirotaSol α 0 (-1) (hirotaOneSolitonNonstSimp α 0 μ) := by
  intro x t
  exact hirotaResidual_hirotaOneSolitonNonstSimp_of_cos_ne_zero α 0 μ x t (by simp)

end Papers.arxiv_2112_12206

end

end
