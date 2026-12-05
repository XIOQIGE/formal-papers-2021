module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem YeŞiltaŞ, "Spin 1/2 Particle Dynamics
   Near Reissner-Nordstrom Black Holes: Extremal and Non-Extremal Cases", arXiv:2107.09503 (v1),
   https://arxiv.org/abs/2107.09503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2107_09503.DiracRadialSystem
public import Papers.arxiv_2107_09503.ReissnerNordstromMetric

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Extremal Reissner–Nordström Dirac Solutions: Bessel and Heun Cases

Formalizes Section 3.2 Cases 1 & 2 (`(z31)`–`(kk)`, lines 351–460) of YeŞiltaŞ
(`arXiv:2107.09503v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Extremal metric `(z31)` (`extremalLambda`) and matching to `rnLambda`.
2. Case 1 `(z32)–(vp)`: `ExtremalCaseOneUODE`, `ExtremalCaseOneODE`, interior `J_ν`, exterior
   `I_ν`/`K_ν`, failure of `J_ν` outside the horizon, `(vp)`, and `(z35)–(z36)` quantization.
3. Case 2 `(z37)–(kk)`: `ExtremalCaseTwoZ37ODE`, `ExtremalCaseTwoZ38ODE`, `muTrue`,
   `heunPotentialNumerator`, `ExtremalCaseTwoHeunRepairedODE`, `(fii)`, `(z444)–(z447)`, `(kk)`,
   repaired `(z44)` (`k = 1`, `k = 0`) and elementary `(z37)` lifts to `RadialPhi1ODE`, and
   non-vacuity.
-/

public section
noncomputable section
namespace Papers.arxiv_2107_09503
open Filter Set Topology
open scoped ContDiff

/-! ### 1. Extremal Metric Function `(z31)` -/

/-- Extremal Reissner–Nordström radial metric function `λ(r) = (1 - M / r) ^ 2` (`(z31)`). -/
def extremalLambda (M r : ℝ) : ℝ := (1 - M / r) ^ 2
theorem extremalLambda_def (M : ℝ) : extremalLambda M = fun r ↦ (1 - M / r) ^ 2 := by rfl
@[simp, grind =]
theorem extremalLambda_apply (M r : ℝ) : extremalLambda M r = (1 - M / r) ^ 2 := by rfl

/-- Matching `rnLambda` at the extremal charge `|Q| = M`. -/
theorem rnLambda_eq_extremalLambda {M Q r : ℝ} (hQM : |Q| = M) (hr : r ≠ 0) :
    rnLambda M Q r = extremalLambda M r := by rw [rnLambda_extremal hQM hr, extremalLambda_apply]

/-- Positivity of `extremalLambda M r` off `r = 0` and `r = M`. -/
theorem extremalLambda_pos {M r : ℝ} (hr : r ≠ 0) (hrM : r ≠ M) : 0 < extremalLambda M r := by
  rw [extremalLambda_apply]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hrM (by field_simp at h; linarith))

/-- Square root `√(λ(r)) = 1 - M / r` for `0 < r` and `M ≤ r`. -/
theorem sqrt_extremalLambda_of_le {M r : ℝ} (hr : 0 < r) (hMr : M ≤ r) :
    Real.sqrt (extremalLambda M r) = 1 - M / r := by
  rw [extremalLambda_apply, Real.sqrt_sq (sub_nonneg.mpr ((div_le_one hr).mpr hMr))]

/-- Square root `√(λ(r)) = M / r - 1` for `0 < r` and `r ≤ M`. -/
theorem sqrt_extremalLambda_of_ge {M r : ℝ} (hr : 0 < r) (hrM : r ≤ M) :
    Real.sqrt (extremalLambda M r) = M / r - 1 := by
  rw [extremalLambda_apply, show (1 - M / r) ^ 2 = (M / r - 1) ^ 2 by ring,
    Real.sqrt_sq (sub_nonneg.mpr ((one_le_div hr).mpr hrM))]

/-- First derivative of `extremalLambda M` at `r ≠ 0`. -/
theorem hasDerivAt_extremalLambda {M r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (extremalLambda M) (2 * M * (r - M) / r ^ 3) r :=
  extremalLambda_def M ▸ (((hasDerivAt_const r (1 : ℝ)).fun_sub
    ((hasDerivAt_const r M).fun_div (hasDerivAt_id' r) hr)).fun_pow 2).congr_deriv
    (by norm_num; field_simp)

/-- Formula for `deriv (extremalLambda M) r` at `r ≠ 0`. -/
theorem deriv_extremalLambda {M r : ℝ} (hr : r ≠ 0) :
    deriv (extremalLambda M) r = 2 * M * (r - M) / r ^ 3 := (hasDerivAt_extremalLambda hr).deriv

/-- Smoothness (`ContDiffAt`) of `extremalLambda M` at any `r ≠ 0`. -/
theorem contDiffAt_extremalLambda {M r : ℝ} (hr : r ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (extremalLambda M) r :=
  extremalLambda_def M ▸ (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr)).pow 2

/-! ### 2. Section 3.2 Case 1: Bessel and Modified Bessel Solutions `(z32)–(vp)` -/

/-- Repaired ODE `(z32)` for general `U` (from `RadialPhi1ODE` scaled by `r² / (M - r)` for
`r > M`, restoring `-(M - r) φ₁''`). -/
def ExtremalCaseOneUODE (M m k : ℝ) (U φ₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  -(M - r) * deriv (deriv φ₁) r + (M / r + (M - r) * deriv U r / U r) * deriv φ₁ r +
    (k / r + (k ^ 2 + r ^ 2 * (2 * m - U r) * U r) / (M - r) + k * deriv U r / U r) * φ₁ r = 0
theorem extremalCaseOneUODE_def (M m k : ℝ) (U φ₁ : ℝ → ℝ) (r : ℝ) :
    ExtremalCaseOneUODE M m k U φ₁ r = (-(M - r) * deriv (deriv φ₁) r + (M / r + (M - r) *
      deriv U r / U r) * deriv φ₁ r + (k / r + (k ^ 2 + r ^ 2 * (2 * m - U r) * U r) / (M - r) +
      k * deriv U r / U r) * φ₁ r = 0) := by rfl

/-- Repaired ODE `(z33)` at `U(r) = C₁ / r`. -/
def ExtremalCaseOneODE (M m k C₁ : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  -(M - r) * deriv (deriv φ₁) r + deriv φ₁ r +
    (k ^ 2 + 2 * C₁ * m * r - C₁ ^ 2) / (M - r) * φ₁ r = 0
theorem extremalCaseOneODE_def (M m k C₁ : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) :
    ExtremalCaseOneODE M m k C₁ φ₁ r = (-(M - r) * deriv (deriv φ₁) r + deriv φ₁ r +
      (k ^ 2 + 2 * C₁ * m * r - C₁ ^ 2) / (M - r) * φ₁ r = 0) := by rfl

/-- For `0 < r`, `M < r`, and `U r ≠ 0`, `ExtremalCaseOneUODE` is equivalent to `RadialPhi1ODE`
(line 357 mis-cites `(z11)` rather than the ungauged `φ₁` equation). -/
theorem extremalCaseOneODE_iff_radialPhi1ODE {M m k r : ℝ} {U φ₁ : ℝ → ℝ}
    (hr : 0 < r) (hMr : M < r) (hU : U r ≠ 0) :
    ExtremalCaseOneUODE M m k U φ₁ r ↔ RadialPhi1ODE (extremalLambda M) U m k φ₁ r := by
  have hr0 := hr.ne'; have hMr0 : M - r ≠ 0 := sub_ne_zero.mpr hMr.ne
  rw [extremalCaseOneUODE_def, radialPhi1ODE_def, sqrt_extremalLambda_of_le hr hMr.le,
    extremalLambda_apply, deriv_extremalLambda hr0, one_sub_div hr0]
  exact Iff.trans (mul_eq_zero_iff_left (div_ne_zero hMr0 (pow_ne_zero 2 hr0))).symm
    (Eq.to_iff (congrArg (· = 0) (by field_simp; ring)))

private lemma deriv_const_div_id {C₁ r : ℝ} (hr : r ≠ 0) :
    deriv (fun s : ℝ ↦ C₁ / s) r = -C₁ / r ^ 2 :=
  (((hasDerivAt_const r C₁).fun_div (hasDerivAt_id' r) hr).congr_deriv (by ring)).deriv

/-- Substituting `U(s) = C₁ / s` (`C₁ ≠ 0`) into `ExtremalCaseOneUODE` yields repaired `(z33)`. -/
theorem extremalCaseOneUODE_at_inv {M m k C₁ r : ℝ} {φ₁ : ℝ → ℝ}
    (hr : r ≠ 0) (hrM : r ≠ M) (hC₁ : C₁ ≠ 0) :
    ExtremalCaseOneUODE M m k (fun s ↦ C₁ / s) φ₁ r ↔ ExtremalCaseOneODE M m k C₁ φ₁ r := by
  have hMr0 : M - r ≠ 0 := sub_ne_zero.mpr hrM.symm
  rw [extremalCaseOneUODE_def, extremalCaseOneODE_def, deriv_const_div_id hr]
  exact Eq.to_iff (congrArg (· = 0) (by field_simp; ring))

/-- Algebraic rearrangement of repaired `(z33)` into `(r - M) φ₁'' + φ₁' + ... = 0`. -/
theorem extremalCaseOneODE_eq_sub_form {M m k C₁ r : ℝ} {φ₁ : ℝ → ℝ} (hrM : r ≠ M) :
    ExtremalCaseOneODE M m k C₁ φ₁ r ↔ (r - M) * deriv (deriv φ₁) r + deriv φ₁ r +
      (-2 * C₁ * m + (C₁ ^ 2 - k ^ 2 - 2 * C₁ * m * M) / (r - M)) * φ₁ r = 0 := by
  have h1 := sub_ne_zero.mpr hrM; have h2 := sub_ne_zero.mpr hrM.symm
  rw [extremalCaseOneODE_def]; exact Eq.to_iff (congrArg (· = 0) (by field_simp; ring))

/-- Because `k √λ` cancels identically at `U(s) = C₁ / s`, `ExtremalCaseOneODE` is equivalent to
`RadialPhi1ODE` for **both** `0 < r < M` and `M < r`. -/
theorem extremalCaseOneODE_iff_radialPhi1ODE_inv {M m k C₁ r : ℝ} {φ₁ : ℝ → ℝ}
    (hr : 0 < r) (hrM : r ≠ M) (hC₁ : C₁ ≠ 0) :
    ExtremalCaseOneODE M m k C₁ φ₁ r ↔
      RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k φ₁ r := by
  have hr0 := hr.ne'; have hMr0 : M - r ≠ 0 := sub_ne_zero.mpr hrM.symm
  rw [extremalCaseOneODE_def, radialPhi1ODE_def, extremalLambda_apply, deriv_const_div_id hr0,
    deriv_extremalLambda hr0, one_sub_div hr0]
  exact Iff.trans (mul_eq_zero_iff_left (div_ne_zero hMr0 (pow_ne_zero 2 hr0))).symm
    (Eq.to_iff (congrArg (· = 0) (by field_simp; ring)))

private lemma deriv2_comp {f u : ℝ → ℝ} {r : ℝ}
    (hf_nhd : ∀ᶠ y in 𝓝 (u r), DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (deriv f) (u r))
    (hu_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ u s) (hu' : DifferentiableAt ℝ (deriv u) r) :
    DifferentiableAt ℝ (deriv (fun s ↦ f (u s))) r ∧
      deriv (fun s ↦ f (u s)) r = deriv f (u r) * deriv u r ∧
      deriv (deriv (fun s ↦ f (u s))) r =
        deriv (deriv f) (u r) * (deriv u r) ^ 2 + deriv f (u r) * deriv (deriv u) r := by
  have hu0 := hu_nhd.self_of_nhds
  have hev : deriv (fun s ↦ f (u s)) =ᶠ[𝓝 r] fun s ↦ deriv f (u s) * deriv u s :=
    ((hu0.continuousAt.eventually hf_nhd).and hu_nhd).mono fun _ ⟨hfs, hus⟩ ↦
      (hfs.hasDerivAt.comp _ hus.hasDerivAt).deriv
  have hd2 : HasDerivAt (deriv (fun s ↦ f (u s)))
      (deriv (deriv f) (u r) * deriv u r ^ 2 + deriv f (u r) * deriv (deriv u) r) r :=
    hev.hasDerivAt_iff.mpr
      (((hf'.hasDerivAt.comp r hu0.hasDerivAt).mul hu'.hasDerivAt).congr_deriv
        (by dsimp only [Function.comp_apply]; ring))
  exact ⟨hd2.differentiableAt, (hf_nhd.self_of_nhds.hasDerivAt.comp r hu0.hasDerivAt).deriv,
    hd2.deriv⟩

private lemma bessel_c2_of {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) (hg : DifferentiableAt ℝ g x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (deriv f) x :=
  ⟨hf.mono fun _ h ↦ h.differentiableAt,
    (hg.hasDerivAt.congr_of_eventuallyEq (hf.mono fun _ h ↦ h.deriv)).differentiableAt⟩

private lemma besselJ_c2_at_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (Real.besselJ ν) y) ∧
      DifferentiableAt ℝ (deriv (Real.besselJ ν)) x :=
  bessel_c2_of ((eventually_gt_nhds hx).mono fun _ hy ↦ Real.hasDerivAt_besselJ_div ν hy)
    (((Real.hasDerivAt_besselJ_div (ν - 1) hx).differentiableAt.fun_sub
      (Real.hasDerivAt_besselJ_div (ν + 1) hx).differentiableAt).div_const 2)

private lemma sqrt_aff_c2 {L : ℝ → ℝ} {A a r : ℝ} (hA : 0 < A) (hLr : 0 < L r)
    (hL : ∀ s, HasDerivAt L a s) : let u : ℝ → ℝ := fun s ↦ A * Real.sqrt (L s)
    0 < u r ∧ (∀ᶠ s in 𝓝 r, DifferentiableAt ℝ u s) ∧ DifferentiableAt ℝ (deriv u) r ∧
      deriv u r = A * a / (2 * Real.sqrt (L r)) ∧
      deriv (deriv u) r = -A * a ^ 2 / (4 * L r * Real.sqrt (L r)) := by
  intro u; have hpos := (hL r).continuousAt.eventually (Ioi_mem_nhds hLr)
  have hdiff : ∀ s, 0 < L s → HasDerivAt u (A * a / (2 * Real.sqrt (L s))) s := fun s hs ↦
    (((hL s).sqrt hs.ne').const_mul A).congr_deriv (by ring)
  have hd2 : HasDerivAt (deriv u) (-A * a ^ 2 / (4 * L r * Real.sqrt (L r))) r :=
    (((hasDerivAt_const r (A * a)).fun_div (((hL r).sqrt hLr.ne').const_mul 2)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hLr).ne')).congr_of_eventuallyEq
      (hpos.mono fun _ hs ↦ (hdiff _ hs).deriv)).congr_deriv (by
        field_simp [(Real.sqrt_pos.mpr hLr).ne']; rw [Real.sq_sqrt hLr.le]; ring)
  exact ⟨mul_pos hA (Real.sqrt_pos.mpr hLr), hpos.mono fun _ hs ↦ (hdiff _ hs).differentiableAt,
    hd2.differentiableAt, (hdiff r hLr).deriv, hd2.deriv⟩

private lemma rpow_quarter_sq_eq_sqrt {a : ℝ} (ha : 0 ≤ a) :
    (a ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt a := by
  rw [← Real.rpow_two a, ← Real.rpow_mul ha, show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
    Real.sqrt_eq_rpow]

private lemma sq_neg_two_sqrt {a : ℝ} (ha : 0 ≤ a) : (-2 * Real.sqrt a) ^ 2 = 4 * a := by
  rw [mul_pow, neg_sq, Real.sq_sqrt ha]; ring

private lemma aff_bessel_lhs_eq {M m k C₁ r ν c σ : ℝ} {f φ₁ : ℝ → ℝ}
    (hσ : σ ^ 2 = 1) (hLr : 0 < σ * (r - M)) (hCm : 0 < C₁ * m)
    (hev : φ₁ =ᶠ[𝓝 r] fun s ↦ c * f (2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (σ * (s - M))))
    (hf_c2 : ∀ {x : ℝ}, 0 < x →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (deriv f) x) :
    let x := 2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (σ * (r - M));
    -(M - r) * deriv (deriv φ₁) r + deriv φ₁ r +
        (k ^ 2 + 2 * C₁ * m * r - C₁ ^ 2) / (M - r) * φ₁ r =
      (4 * (r - M))⁻¹ * c *
        (x ^ 2 * deriv (deriv f) x + x * deriv f x - (σ * x ^ 2 + ν ^ 2) * f x) +
        ((4 * (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M) - ν ^ 2) / (4 * (M - r))) * (c * f x) := by
  intro x
  obtain ⟨hu_pos, hu_nhd, hu', hdu, hd2u⟩ := sqrt_aff_c2 (L := fun s ↦ σ * (s - M)) (a := σ)
    (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith : 0 < 2 * C₁ * m))) hLr
    fun s ↦ (((hasDerivAt_id' s).sub_const M).const_mul σ).congr_deriv (by ring)
  set u : ℝ → ℝ := fun s ↦ 2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (σ * (s - M))
  obtain ⟨hf_nhd, hf'⟩ := hf_c2 hu_pos; obtain ⟨hg', hc1, hc2⟩ := deriv2_comp hf_nhd hf' hu_nhd hu'
  have hdn : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (fun t ↦ f (u t)) s :=
    ((hu_nhd.self_of_nhds.continuousAt.eventually hf_nhd).and hu_nhd).mono
      fun _ ⟨hfs, hus⟩ ↦ hfs.comp _ hus
  have hev_d : deriv φ₁ =ᶠ[𝓝 r] fun s ↦ c * deriv (fun t ↦ f (u t)) s :=
    (hev.eventuallyEq_nhds.and hdn).mono fun _ ⟨hs, hds⟩ ↦ by
      rw [hs.deriv_eq, deriv_const_mul c hds]
  have hrM0 : r - M ≠ 0 := right_ne_zero_of_mul hLr.ne'
  have hMr0 : M - r ≠ 0 := fun h ↦ hrM0 (by linarith); have hs0 := (Real.sqrt_pos.mpr hLr).ne'
  rw [hev.deriv_eq, deriv_const_mul c hdn.self_of_nhds, hc1, hev_d.deriv_eq,
    deriv_const_mul c hg', hc2, hev.self_of_nhds, hdu, hd2u]; dsimp only [x, u]
  set F0 := f (2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (σ * (r - M)))
  set D1 := deriv f (2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (σ * (r - M)))
  set D2 := deriv (deriv f) (2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (σ * (r - M)))
  set S := Real.sqrt (σ * (r - M)); set R := Real.sqrt (2 * C₁ * m)
  have hS2 : S ^ 2 = σ * (r - M) := Real.sq_sqrt hLr.le
  have hR2 : R ^ 2 = 2 * C₁ * m := Real.sq_sqrt (by linarith)
  have hS3 : S ^ 3 = σ * (r - M) * S := by rw [pow_succ, hS2]
  have hS4 : S ^ 4 = (r - M) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hS2, mul_pow, hσ, one_mul]
  field_simp; ring_nf; simp only [hS4, hS3, hS2, hR2, hσ]; ring

private lemma besselJ_ansatz_lhs_eq {M m k C₁ N r σ : ℝ} (hσ : σ ^ 2 = 1) (hLr : 0 < σ * (r - M))
    (hCm : 0 < C₁ * m) (hnu : 0 ≤ -C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)
    (hev_sgn : ∀ᶠ s in 𝓝 r, 0 ≤ σ * (s - M)) :
    let ν := -2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)
    let c := N * Real.Gamma (1 + ν); let x := 2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (σ * (r - M))
    let φ₁ : ℝ → ℝ := fun s ↦ N * Real.besselJ ν (2 * Real.sqrt (2 * C₁ * m) *
      (M ^ 2 - 2 * M * s + s ^ 2) ^ (1 / 4 : ℝ)) * Real.Gamma (1 + ν);
    -(M - r) * deriv (deriv φ₁) r + deriv φ₁ r + (k ^ 2 + 2 * C₁ * m * r - C₁ ^ 2) / (M - r) *
        φ₁ r = (4 * (r - M))⁻¹ * c * (-(1 + σ) * x ^ 2 * Real.besselJ ν x) ∧
      φ₁ r = c * Real.besselJ ν x := by
  intro ν c x φ₁
  have hev : φ₁ =ᶠ[𝓝 r]
      fun s ↦ c * Real.besselJ ν (2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (σ * (s - M))) :=
    hev_sgn.mono fun s hs ↦ by
      dsimp only [φ₁, c]; rw [show M ^ 2 - 2 * M * s + s ^ 2 = (σ * (s - M)) ^ 2 by
        linear_combination (s - M) ^ 2 * hσ.symm, rpow_quarter_sq_eq_sqrt hs]; ring
  have hx := mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith : 0 < 2 * C₁ * m)))
    (Real.sqrt_pos.mpr hLr)
  have hlhs := aff_bessel_lhs_eq (M := M) (m := m) (k := k) (C₁ := C₁) (r := r) (ν := ν) (c := c)
    hσ hLr hCm hev (fun hx ↦ besselJ_c2_at_pos ν hx)
  refine ⟨?_, hev.self_of_nhds⟩
  rw [hlhs, show (4 * (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M) - ν ^ 2) / (4 * (M - r)) *
    (c * Real.besselJ ν x) = 0 by rw [sq_neg_two_sqrt hnu, sub_self, zero_div, zero_mul],
    add_zero]
  linear_combination (4 * (r - M))⁻¹ * c * Real.sq_mul_deriv_deriv_besselJ_add ν hx

/-- Inside the extremal horizon (`0 < r < M`), the Bessel `J` ansatz `(z34)` solves both
`ExtremalCaseOneODE` and `RadialPhi1ODE`. -/
theorem extremalCaseOne_besselJ_solves_interior {M m k C₁ N r : ℝ}
    (hr : 0 < r) (hrM : r < M) (hCm : 0 < C₁ * m) (hnu : 0 ≤ -C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M) :
    let ν := -2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)
    let φ₁ : ℝ → ℝ := fun s ↦ N * Real.besselJ ν (2 * Real.sqrt (2 * C₁ * m) *
      (M ^ 2 - 2 * M * s + s ^ 2) ^ (1 / 4 : ℝ)) * Real.Gamma (1 + ν)
    ExtremalCaseOneODE M m k C₁ φ₁ r ∧
      RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k φ₁ r := by
  intro ν φ₁
  obtain ⟨hlhs, _⟩ := besselJ_ansatz_lhs_eq (M := M) (m := m) (k := k) (C₁ := C₁) (N := N) (r := r)
    (σ := -1) (by norm_num) (by linarith) hCm hnu
    ((eventually_lt_nhds hrM).mono fun _ _ ↦ by linarith)
  have hcase1 : ExtremalCaseOneODE M m k C₁ φ₁ r := by rw [extremalCaseOneODE_def, hlhs]; ring
  exact ⟨hcase1, (extremalCaseOneODE_iff_radialPhi1ODE_inv hr hrM.ne
    (left_ne_zero_of_mul hCm.ne')).mp hcase1⟩

private lemma modBessel_solves_exterior {M m k C₁ r ν : ℝ} {f : ℝ → ℝ}
    (hr : 0 < r) (hMr : M < r) (hCm : 0 < C₁ * m)
    (hnu2 : ν ^ 2 = 4 * (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M))
    (hf_c2 : ∀ {x : ℝ}, 0 < x →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (deriv f) x)
    (hf_ode : ∀ {x : ℝ}, 0 < x → x ^ 2 * deriv (deriv f) x + x * deriv f x - (x ^ 2 + ν ^ 2) *
      f x = 0) :
    let φ₁ : ℝ → ℝ := fun s ↦ f (2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (s - M))
    ExtremalCaseOneUODE M m k (fun s ↦ C₁ / s) φ₁ r ∧
      RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k φ₁ r := by
  intro φ₁; have hC₁ := left_ne_zero_of_mul hCm.ne'
  have hx := mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith : 0 < 2 * C₁ * m)))
    (Real.sqrt_pos.mpr (sub_pos.mpr hMr))
  have hlhs := aff_bessel_lhs_eq (M := M) (m := m) (k := k) (C₁ := C₁) (r := r) (ν := ν) (c := 1)
    (σ := 1) (φ₁ := φ₁) (one_pow 2) (by linarith) hCm
    (Eventually.of_forall fun s ↦ by dsimp only [φ₁]; simp only [one_mul]) hf_c2
  have hcase1 : ExtremalCaseOneODE M m k C₁ φ₁ r := by
    rw [extremalCaseOneODE_def, hlhs]; simp only [one_mul] at *; rw [hf_ode hx, hnu2]; ring
  exact ⟨(extremalCaseOneUODE_at_inv hr.ne' hMr.ne' hC₁).mpr hcase1,
    (extremalCaseOneODE_iff_radialPhi1ODE_inv hr hMr.ne' hC₁).mp hcase1⟩

/-- Outside the horizon (`M < r`), `I_ν` solves `ExtremalCaseOneUODE` and `RadialPhi1ODE`. -/
theorem extremalCaseOne_besselI_solves_exterior {M m k C₁ r : ℝ}
    (hr : 0 < r) (hMr : M < r) (hCm : 0 < C₁ * m) (hnu : 0 ≤ -C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M) :
    let ν := -2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)
    let φ₁ : ℝ → ℝ := fun s ↦ Real.besselI ν (2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (s - M))
    ExtremalCaseOneUODE M m k (fun s ↦ C₁ / s) φ₁ r ∧
      RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k φ₁ r :=
  modBessel_solves_exterior hr hMr hCm (sq_neg_two_sqrt hnu)
    (fun hx ↦ bessel_c2_of ((eventually_gt_nhds hx).mono fun _ hy ↦
      Real.hasDerivAt_besselI_div _ hy.ne')
      (((Real.hasDerivAt_besselI_div _ hx.ne').differentiableAt.fun_add
        (Real.hasDerivAt_besselI_div _ hx.ne').differentiableAt).div_const 2))
    (fun hx ↦ Real.sq_mul_deriv_deriv_besselI_sub _ hx.ne')

/-- Outside the horizon (`M < r`), `K_ν` solves `ExtremalCaseOneUODE` and `RadialPhi1ODE`. -/
theorem extremalCaseOne_besselK_solves_exterior {M m k C₁ r : ℝ}
    (hr : 0 < r) (hMr : M < r) (hCm : 0 < C₁ * m) (hnu : 0 ≤ -C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M) :
    let ν := -2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)
    let φ₁ : ℝ → ℝ := fun s ↦ Real.besselK ν (2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (s - M))
    ExtremalCaseOneUODE M m k (fun s ↦ C₁ / s) φ₁ r ∧
      RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k φ₁ r :=
  modBessel_solves_exterior hr hMr hCm (sq_neg_two_sqrt hnu)
    (fun hx ↦ bessel_c2_of ((eventually_gt_nhds hx).mono fun _ hy ↦ Real.hasDerivAt_besselK _ hy)
      ((((Real.hasDerivAt_besselK _ hx).differentiableAt.fun_add
        (Real.hasDerivAt_besselK _ hx).differentiableAt).fun_neg).div_const 2))
    (fun hx ↦ Real.sq_mul_deriv_deriv_besselK_sub _ hx)

/-- Outside the extremal horizon (`M < r`), the Bessel `J` ansatz `(z34)` fails `RadialPhi1ODE`
whenever `φ₁ r ≠ 0` (leaving residual `-4 C₁ m φ₁(r)` in `ExtremalCaseOneODE`). -/
theorem extremalCaseOne_besselJ_fails_exterior {M m k C₁ N r : ℝ}
    (hr : 0 < r) (hMr : M < r) (hCm : 0 < C₁ * m) (hnu : 0 ≤ -C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)
    (hne : N * Real.besselJ (-2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M))
        (2 * Real.sqrt (2 * C₁ * m) * (M ^ 2 - 2 * M * r + r ^ 2) ^ (1 / 4 : ℝ)) *
        Real.Gamma (1 - 2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)) ≠ 0) :
    ¬ RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k (fun s ↦ N * Real.besselJ
      (-2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)) (2 * Real.sqrt (2 * C₁ * m) *
      (M ^ 2 - 2 * M * s + s ^ 2) ^ (1 / 4 : ℝ)) * Real.Gamma
      (1 - 2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M))) r := by
  set ν := -2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)
  have hgam : 1 - 2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M) = 1 + ν := by dsimp [ν]; ring
  simp only [hgam] at hne ⊢
  obtain ⟨hlhs, hval_eq⟩ := besselJ_ansatz_lhs_eq (M := M) (m := m) (k := k) (C₁ := C₁) (N := N)
    (r := r) (σ := 1) (one_pow 2) (by linarith) hCm hnu
    ((eventually_gt_nhds hMr).mono fun _ _ ↦ by linarith)
  set x := 2 * Real.sqrt (2 * C₁ * m) * Real.sqrt (1 * (r - M))
  have hx2 : x ^ 2 = 8 * C₁ * m * (r - M) := by
    dsimp only [x]; rw [one_mul, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (sub_pos.mpr hMr).le]; ring
  have hC₁ := left_ne_zero_of_mul hCm.ne'; have hm0 := right_ne_zero_of_mul hCm.ne'
  intro hrad; have hcase := (extremalCaseOneODE_iff_radialPhi1ODE_inv hr hMr.ne' hC₁).mpr hrad
  rw [extremalCaseOneODE_def, hlhs, hx2] at hcase
  have hzero : -4 * C₁ * m * (N * Real.Gamma (1 + ν) * Real.besselJ ν x) = 0 := by
    dsimp only [ν]; rw [← hcase]; field_simp [(sub_pos.mpr hMr).ne']; ring
  have hcne : N * Real.Gamma (1 + ν) * Real.besselJ ν x ≠ 0 := by
    dsimp only [ν]; rw [← hval_eq]; exact hne
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hC₁) hm0) hcne hzero

/-- Electrostatic potential `(vp)` for extremal Case 1:
`φ(r) = -(m + E) / e - C₁ M / (e r²) + (C₁ + m M) / (e r)`. -/
def extremalCaseOnePhi (C₁ E e m M r : ℝ) : ℝ :=
  -(m + E) / e - C₁ * M / (e * r ^ 2) + (C₁ + m * M) / (e * r)
theorem extremalCaseOnePhi_def (C₁ E e m M : ℝ) : extremalCaseOnePhi C₁ E e m M =
    fun r ↦ -(m + E) / e - C₁ * M / (e * r ^ 2) + (C₁ + m * M) / (e * r) := by rfl
@[simp, grind =]
theorem extremalCaseOnePhi_apply (C₁ E e m M r : ℝ) : extremalCaseOnePhi C₁ E e m M r =
    -(m + E) / e - C₁ * M / (e * r ^ 2) + (C₁ + m * M) / (e * r) := by rfl

/-- Outside the horizon (`0 < r`, `M < r`, `e ≠ 0`), `(vp)` yields `diracU = C₁ / r`. -/
theorem diracU_extremalCaseOnePhi {C₁ E e m M r : ℝ} (hr : 0 < r) (hMr : M < r) (he : e ≠ 0) :
    diracU E e m (extremalCaseOnePhi C₁ E e m M) (extremalLambda M) r = C₁ / r := by
  have hr0 := hr.ne'; have hMr0 : r - M ≠ 0 := sub_ne_zero.mpr hMr.ne'
  rw [diracU_apply, extremalCaseOnePhi_apply, sqrt_extremalLambda_of_le hr hMr.le]; field_simp; ring

/-- Energy quantization equivalence `(z35)–(z36)` restoring `n ≤ 0` and `n² ≤ 4 k² + 4 m² M²`. -/
theorem extremalCaseOne_energy_iff {E k m M n : ℝ} (hdisc : 0 ≤ -E ^ 2 + k ^ 2 + 2 * E * m * M) :
    n = -2 * Real.sqrt (-E ^ 2 + k ^ 2 + 2 * E * m * M) ↔
      n ≤ 0 ∧ n ^ 2 ≤ 4 * k ^ 2 + 4 * m ^ 2 * M ^ 2 ∧
        (E = (2 * m * M + Real.sqrt (4 * k ^ 2 + 4 * m ^ 2 * M ^ 2 - n ^ 2)) / 2 ∨
          E = (2 * m * M - Real.sqrt (4 * k ^ 2 + 4 * m ^ 2 * M ^ 2 - n ^ 2)) / 2) := by
  refine ⟨fun hn ↦ ?_, fun ⟨hn0, hnb, hE⟩ ↦ ?_⟩
  · have hn2 := hn ▸ sq_neg_two_sqrt hdisc
    have hsq := Real.sq_sqrt (show 0 ≤ 4 * k ^ 2 + 4 * m ^ 2 * M ^ 2 - n ^ 2 by
      linarith [sq_nonneg (2 * E - 2 * m * M)])
    have hfac : (2 * E - 2 * m * M - Real.sqrt (4 * k ^ 2 + 4 * m ^ 2 * M ^ 2 - n ^ 2)) *
        (2 * E - 2 * m * M + Real.sqrt (4 * k ^ 2 + 4 * m ^ 2 * M ^ 2 - n ^ 2)) = 0 := by
      nlinarith
    exact ⟨by rw [hn]; linarith [Real.sqrt_nonneg (-E ^ 2 + k ^ 2 + 2 * E * m * M)],
      by linarith [sq_nonneg (2 * E - 2 * m * M)], (mul_eq_zero.mp hfac).elim
        (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))⟩
  · have hs := Real.sq_sqrt (sub_nonneg.mpr hnb)
    have hn2 : (-n) ^ 2 = (2 * Real.sqrt (-E ^ 2 + k ^ 2 + 2 * E * m * M)) ^ 2 := by
      rw [neg_sq, mul_pow, Real.sq_sqrt hdisc]; rcases hE with rfl | rfl <;> nlinarith
    linarith [(sq_eq_sq₀ (neg_nonneg.mpr hn0) (by positivity)).mp hn2]

/-! ### 3. Section 3.2 Case 2: Heun Polynomials and Elementary Solutions `(z37)–(kk)` -/

/-- Transformed radial ODE `(z37)` under the coordinate inversion `z = M / r` (`0 < z < 1`). -/
def ExtremalCaseTwoZ37ODE (M m k : ℝ) (V ψ : ℝ → ℝ) (z : ℝ) : Prop :=
  -(z ^ 4 * (z - 1) ^ 2 / M ^ 2) * deriv (deriv ψ) z + (-(z - 1) * z ^ 3 * (3 * z - 2) / M ^ 2 +
      (z - 1) ^ 2 * z ^ 4 * deriv V z / (M ^ 2 * V z)) * deriv ψ z + (k * z ^ 2 * (-1 + k + z) /
      M ^ 2 + 2 * m * V z - V z ^ 2 - k * (z - 1) * z ^ 3 * deriv V z / (M ^ 2 * V z)) * ψ z = 0
theorem extremalCaseTwoZ37ODE_def (M m k : ℝ) (V ψ : ℝ → ℝ) (z : ℝ) :
    ExtremalCaseTwoZ37ODE M m k V ψ z = (-(z ^ 4 * (z - 1) ^ 2 / M ^ 2) * deriv (deriv ψ) z +
      (-(z - 1) * z ^ 3 * (3 * z - 2) / M ^ 2 + (z - 1) ^ 2 * z ^ 4 * deriv V z / (M ^ 2 * V z)) *
        deriv ψ z + (k * z ^ 2 * (-1 + k + z) / M ^ 2 + 2 * m * V z - V z ^ 2 -
        k * (z - 1) * z ^ 3 * deriv V z / (M ^ 2 * V z)) * ψ z = 0) := by rfl

private lemma extremalCaseTwoZ37ODE_congr {M m k z : ℝ} {V ψ₁ ψ₂ : ℝ → ℝ}
    (hψ : ψ₁ =ᶠ[𝓝 z] ψ₂) :
    ExtremalCaseTwoZ37ODE M m k V ψ₁ z ↔ ExtremalCaseTwoZ37ODE M m k V ψ₂ z := by
  have hd : deriv ψ₁ =ᶠ[𝓝 z] deriv ψ₂ := hψ.eventuallyEq_nhds.mono fun _ h ↦ h.deriv_eq
  rw [extremalCaseTwoZ37ODE_def, extremalCaseTwoZ37ODE_def, hψ.self_of_nhds, hψ.deriv_eq,
    hd.deriv_eq]

private lemma extremal_z37_iff_radialPhi1ODE_of_diff {M m k z : ℝ} {U φ₁ V ψ : ℝ → ℝ}
    (hM : 0 < M) (hz : z ∈ Ioo 0 1) (hV_ne : V z ≠ 0) (hV : DifferentiableAt ℝ V z)
    (hψ_nhd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ ψ y) (hψ' : DifferentiableAt ℝ (deriv ψ) z)
    (hUV : U =ᶠ[𝓝 (M / z)] fun s ↦ V (M / s)) (hφψ : φ₁ =ᶠ[𝓝 (M / z)] fun s ↦ ψ (M / s)) :
    ExtremalCaseTwoZ37ODE M m k V ψ z ↔ RadialPhi1ODE (extremalLambda M) U m k φ₁ (M / z) := by
  have hz0 := hz.1.ne'; have hr := div_pos hM hz.1; have hr0 := hr.ne'
  have hMr : M < M / z := (lt_div_iff₀ hz.1).mpr (by nlinarith [hz.2])
  have hu_at : M / (M / z) = z := by field_simp
  have hd_u : ∀ s ≠ 0, HasDerivAt (fun t : ℝ ↦ M / t) (-M / s ^ 2) s := fun s hs ↦
    ((hasDerivAt_const s M).fun_div (hasDerivAt_id' s) hs).congr_deriv (by ring)
  have hev_u' := (eventually_ne_nhds hr0).mono fun s hs ↦ (hd_u s hs).deriv
  have hu'_hd : HasDerivAt (fun s : ℝ ↦ -M / s ^ 2) (2 * z ^ 3 / M ^ 2) (M / z) :=
    ((hasDerivAt_const (M / z) (-M)).fun_div ((hasDerivAt_id' (M / z)).fun_pow 2)
      (pow_ne_zero 2 hr0)).congr_deriv (by norm_num; field_simp)
  have hd_uz : HasDerivAt (fun s : ℝ ↦ M / s) (-(z ^ 2 / M)) (M / z) :=
    (hd_u (M / z) hr0).congr_deriv (by field_simp [hM.ne', hz0])
  have hcomp := deriv2_comp (f := ψ) (u := fun s ↦ M / s)
    (hu_at.symm ▸ hψ_nhd) (hu_at.symm ▸ hψ')
    ((eventually_ne_nhds hr0).mono fun s hs ↦ (hd_u s hs).differentiableAt)
    (hu'_hd.congr_of_eventuallyEq hev_u').differentiableAt
  have hV' : HasDerivAt V (deriv V z) (M / (M / z)) := by rw [hu_at]; exact hV.hasDerivAt
  have hU_d : deriv U (M / z) = deriv V z * -(z ^ 2 / M) := by
    rw [hUV.deriv_eq]; exact (hV'.comp (M / z) hd_uz).deriv
  have hev_d : deriv φ₁ =ᶠ[𝓝 (M / z)] fun s ↦ deriv (fun t ↦ ψ (M / t)) s :=
    hφψ.eventuallyEq_nhds.mono fun _ hs ↦ hs.deriv_eq
  rw [extremalCaseTwoZ37ODE_def, radialPhi1ODE_def, hφψ.self_of_nhds, hUV.self_of_nhds]
  dsimp only; rw [hU_d, hφψ.deriv_eq, hcomp.2.1, hev_d.deriv_eq, hcomp.2.2, hd_uz.deriv,
    (hu'_hd.congr_of_eventuallyEq hev_u').deriv, hu_at,
    show Real.sqrt (extremalLambda M (M / z)) = 1 - z from by
      rw [sqrt_extremalLambda_of_le hr hMr.le]; field_simp,
    extremalLambda_apply, deriv_extremalLambda hr0]
  exact Eq.to_iff (congrArg (· = 0) (by field_simp [hM.ne', hz0, hV_ne]; ring))

/-- Coordinate inversion equivalence `(z37) ↔ RadialPhi1ODE` for `0 < M`, `z ∈ (0, 1)`, and
`V z ≠ 0`. -/
theorem extremal_z37_iff_radialPhi1ODE {M m k z : ℝ} {U φ₁ V ψ : ℝ → ℝ}
    (hM : 0 < M) (hz : z ∈ Ioo 0 1) (hV_ne : V z ≠ 0) (hV : DifferentiableAt ℝ V z)
    (hψ : ContDiffAt ℝ 2 ψ z) (hUV : U =ᶠ[𝓝 (M / z)] fun s ↦ V (M / s))
    (hφψ : φ₁ =ᶠ[𝓝 (M / z)] fun s ↦ ψ (M / s)) :
    ExtremalCaseTwoZ37ODE M m k V ψ z ↔ RadialPhi1ODE (extremalLambda M) U m k φ₁ (M / z) :=
  extremal_z37_iff_radialPhi1ODE_of_diff hM hz hV_ne hV
    (hψ.eventually_differentiableAt (by norm_num)) hψ.differentiableAt_deriv_two hUV hφψ

/-- Exponentially gauged ODE `(z38)` for `Y` under `φ₁(z) = exp(∫ μ) Y(z)`. -/
def ExtremalCaseTwoZ38ODE (M m k : ℝ) (V μ Y : ℝ → ℝ) (z : ℝ) : Prop :=
  deriv (deriv Y) z + (1 / (z - 1) + 2 / z + 2 * μ z - deriv V z / V z) * deriv Y z +
    ((k - k ^ 2 - k * z) / ((z - 1) ^ 2 * z ^ 2) - (2 * m * M ^ 2 * V z - M ^ 2 * V z ^ 2) /
      ((z - 1) ^ 2 * z ^ 4) + μ z / (z - 1) + 2 * μ z / z + μ z ^ 2 +
      k * deriv V z / (z * (z - 1) * V z) - μ z * deriv V z / V z + deriv μ z) * Y z = 0
theorem extremalCaseTwoZ38ODE_def (M m k : ℝ) (V μ Y : ℝ → ℝ) (z : ℝ) :
    ExtremalCaseTwoZ38ODE M m k V μ Y z = (deriv (deriv Y) z + (1 / (z - 1) + 2 / z + 2 * μ z -
      deriv V z / V z) * deriv Y z + ((k - k ^ 2 - k * z) / ((z - 1) ^ 2 * z ^ 2) -
      (2 * m * M ^ 2 * V z - M ^ 2 * V z ^ 2) / ((z - 1) ^ 2 * z ^ 4) + μ z / (z - 1) +
      2 * μ z / z + μ z ^ 2 + k * deriv V z / (z * (z - 1) * V z) - μ z * deriv V z / V z +
      deriv μ z) * Y z = 0) := by rfl

private lemma deriv2_mul_of_nhd {A v : ℝ → ℝ} {r : ℝ}
    (hA_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ A s) (hA' : DifferentiableAt ℝ (deriv A) r)
    (hv_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ v s) (hv' : DifferentiableAt ℝ (deriv v) r) :
    DifferentiableAt ℝ (deriv (fun s ↦ A s * v s)) r ∧
      deriv (fun s ↦ A s * v s) r = deriv A r * v r + A r * deriv v r ∧
      deriv (deriv (fun s ↦ A s * v s)) r =
        deriv (deriv A) r * v r + 2 * deriv A r * deriv v r + A r * deriv (deriv v) r := by
  have h2 : HasDerivAt (fun s ↦ deriv A s * v s + A s * deriv v s)
      (deriv (deriv A) r * v r + 2 * deriv A r * deriv v r + A r * deriv (deriv v) r) r :=
    ((hA'.hasDerivAt.fun_mul hv_nhd.self_of_nhds.hasDerivAt).fun_add
      (hA_nhd.self_of_nhds.hasDerivAt.fun_mul hv'.hasDerivAt)).congr_deriv (by ring)
  have heq : deriv (fun s ↦ A s * v s) =ᶠ[𝓝 r] fun s ↦ deriv A s * v s + A s * deriv v s :=
    (hA_nhd.and hv_nhd).mono fun _ ⟨hAs, hvs⟩ ↦ (hAs.hasDerivAt.fun_mul hvs.hasDerivAt).deriv
  have hd2 := heq.hasDerivAt_iff.mpr h2
  exact ⟨hd2.differentiableAt,
    (hA_nhd.self_of_nhds.hasDerivAt.fun_mul hv_nhd.self_of_nhds.hasDerivAt).deriv, hd2.deriv⟩

/-- Gauge equivalence `(z38) ↔ (z37)` for `ψ(s) = exp(g(s)) * Y(s)` with `g' = μ` on `𝓝 z`. -/
theorem extremal_z38_iff_z37 {M m k z : ℝ} {V μ g Y : ℝ → ℝ}
    (hM : M ≠ 0) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hV_ne : V z ≠ 0)
    (hμ : DifferentiableAt ℝ μ z) (hY : ContDiffAt ℝ 2 Y z)
    (hg : ∀ᶠ s in 𝓝 z, HasDerivAt g (μ s) s) :
    ExtremalCaseTwoZ38ODE M m k V μ Y z ↔
      ExtremalCaseTwoZ37ODE M m k V (fun s ↦ Real.exp (g s) * Y s) z := by
  have hE1 : HasDerivAt (fun s ↦ Real.exp (g s)) (μ z * Real.exp (g z)) z := by
    simpa [mul_comm] using hg.self_of_nhds.exp
  have hE2 : HasDerivAt (deriv (fun s ↦ Real.exp (g s)))
      ((deriv μ z + μ z ^ 2) * Real.exp (g z)) z :=
    ((hμ.hasDerivAt.fun_mul hE1).congr_deriv (by ring)).congr_of_eventuallyEq
      (hg.mono fun _ hs ↦ by simpa [mul_comm] using hs.exp.deriv)
  obtain ⟨_, hY1, hY2⟩ := deriv2_mul_of_nhd (hg.mono fun _ hs ↦ hs.exp.differentiableAt)
    hE2.differentiableAt (hY.eventually_differentiableAt (by norm_num))
    hY.differentiableAt_deriv_two
  have hz1_0 := sub_ne_zero.mpr hz1
  have hfac : -(z ^ 4 * (z - 1) ^ 2 / M ^ 2) * Real.exp (g z) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero 4 hz0)
      (pow_ne_zero 2 hz1_0)) (pow_ne_zero 2 hM))) (Real.exp_ne_zero _)
  rw [extremalCaseTwoZ38ODE_def, extremalCaseTwoZ37ODE_def, hY1, hY2, hE1.deriv, hE2.deriv]
  exact (mul_eq_zero_iff_right hfac).symm.trans (Eq.to_iff (congrArg (· = 0)
    (by field_simp [hV_ne]; ring)))

/-- Repaired gauge weight `(z39)` restoring `1 / 2` on `ϵ / (z - a)` and `+ V'(z) / (2 V(z))`. -/
def muTrue (ϵ δ γ a : ℝ) (V : ℝ → ℝ) (z : ℝ) : ℝ :=
  ϵ / (2 * (z - a)) + (2 - γ + z * (γ - 3 + δ)) / (2 * z * (z - 1)) + deriv V z / (2 * V z)
theorem muTrue_def (ϵ δ γ a : ℝ) (V : ℝ → ℝ) : muTrue ϵ δ γ a V = fun z ↦
    ϵ / (2 * (z - a)) + (2 - γ + z * (γ - 3 + δ)) / (2 * z * (z - 1)) +
      deriv V z / (2 * V z) := by rfl
@[simp, grind =] theorem muTrue_apply (ϵ δ γ a : ℝ) (V : ℝ → ℝ) (z : ℝ) :
    muTrue ϵ δ γ a V z = ϵ / (2 * (z - a)) +
      (2 - γ + z * (γ - 3 + δ)) / (2 * z * (z - 1)) + deriv V z / (2 * V z) := by rfl

/-- Repaired `V`-independent quartic numerator in `(z40)/(z43)`, restoring the omitted `z²` term
and removing the stray `+ ϵ (2 γ + δ)` term. -/
def heunPotentialNumerator (k ϵ δ γ a z : ℝ) : ℝ :=
  4 * a ^ 2 * k * (1 - k) + a ^ 2 * γ * (γ - 2) + z ^ 4 * (γ - 3 + δ + ϵ) * (1 + γ + δ + ϵ) +
    z * (-8 * a * k - 4 * a ^ 2 * k + 8 * a * k ^ 2 - 2 * a ^ 2 * (-2 + γ * (-2 + γ + δ)) -
      2 * a * γ * (-2 + γ + ϵ)) + z ^ 2 * (a ^ 2 * δ ^ 2 + 2 * a ^ 2 * δ * γ - 2 * a ^ 2 * δ +
      a ^ 2 * γ ^ 2 - 2 * a ^ 2 * γ - 3 * a ^ 2 + 2 * a * δ * ϵ + 4 * a * δ * γ + 4 * a * ϵ * γ +
      4 * a * γ ^ 2 - 8 * a * γ + 8 * a * k - 8 * a + ϵ ^ 2 + 2 * ϵ * γ - 2 * ϵ + γ ^ 2 -
      2 * γ - 4 * k ^ 2 + 4 * k) + z ^ 3 * (4 - 4 * k - 2 * (γ + ϵ) * (-2 + γ + δ + ϵ) -
      2 * a * (-3 + γ ^ 2 + δ * (-2 + δ + ϵ) + γ * (-2 + 2 * δ + ϵ)))
theorem heunPotentialNumerator_def (k ϵ δ γ a z : ℝ) : heunPotentialNumerator k ϵ δ γ a z =
    4 * a ^ 2 * k * (1 - k) + a ^ 2 * γ * (γ - 2) + z ^ 4 * (γ - 3 + δ + ϵ) * (1 + γ + δ + ϵ) +
      z * (-8 * a * k - 4 * a ^ 2 * k + 8 * a * k ^ 2 - 2 * a ^ 2 * (-2 + γ * (-2 + γ + δ)) -
        2 * a * γ * (-2 + γ + ϵ)) + z ^ 2 * (a ^ 2 * δ ^ 2 + 2 * a ^ 2 * δ * γ - 2 * a ^ 2 * δ +
        a ^ 2 * γ ^ 2 - 2 * a ^ 2 * γ - 3 * a ^ 2 + 2 * a * δ * ϵ + 4 * a * δ * γ +
        4 * a * ϵ * γ + 4 * a * γ ^ 2 - 8 * a * γ + 8 * a * k - 8 * a + ϵ ^ 2 + 2 * ϵ * γ -
        2 * ϵ + γ ^ 2 - 2 * γ - 4 * k ^ 2 + 4 * k) + z ^ 3 * (4 - 4 * k - 2 * (γ + ϵ) *
        (-2 + γ + δ + ϵ) - 2 * a * (-3 + γ ^ 2 + δ * (-2 + δ + ϵ) + γ * (-2 + 2 * δ + ϵ))) := by
  rfl

/-- Repaired Heun-type equation `(z40)` with restored `heunPotentialNumerator`. -/
def ExtremalCaseTwoHeunRepairedODE (M m k ϵ δ γ a : ℝ) (V Y : ℝ → ℝ) (z : ℝ) : Prop :=
  deriv (deriv Y) z + (δ / (z - 1) + γ / z + ϵ / (z - a)) * deriv Y z +
    (-(2 * m * M ^ 2 * V z) / (z ^ 4 * (z - 1) ^ 2) + M ^ 2 * V z ^ 2 / (z ^ 4 * (z - 1) ^ 2) +
      (-2 + 2 * k + 3 * z) * deriv V z / (2 * z * (z - 1) * V z) -
      3 * deriv V z ^ 2 / (4 * V z ^ 2) + deriv (deriv V) z / (2 * V z) +
      heunPotentialNumerator k ϵ δ γ a z / (4 * (a - z) ^ 2 * (z - 1) ^ 2 * z ^ 2)) * Y z = 0
theorem extremalCaseTwoHeunRepairedODE_def (M m k ϵ δ γ a : ℝ) (V Y : ℝ → ℝ) (z : ℝ) :
    ExtremalCaseTwoHeunRepairedODE M m k ϵ δ γ a V Y z =
      (deriv (deriv Y) z + (δ / (z - 1) + γ / z + ϵ / (z - a)) * deriv Y z +
        (-(2 * m * M ^ 2 * V z) / (z ^ 4 * (z - 1) ^ 2) + M ^ 2 * V z ^ 2 / (z ^ 4 * (z - 1) ^ 2) +
          (-2 + 2 * k + 3 * z) * deriv V z / (2 * z * (z - 1) * V z) - 3 * deriv V z ^ 2 /
          (4 * V z ^ 2) + deriv (deriv V) z / (2 * V z) + heunPotentialNumerator k ϵ δ γ a z /
          (4 * (a - z) ^ 2 * (z - 1) ^ 2 * z ^ 2)) * Y z = 0) := by rfl

private lemma hasDerivAt_muTrue {ϵ δ γ a z : ℝ} {V : ℝ → ℝ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hza : z ≠ a) (hV_ne : V z ≠ 0) (hV : ContDiffAt ℝ 2 V z) :
    HasDerivAt (muTrue ϵ δ γ a V) (-ϵ / (2 * (z - a) ^ 2) +
      ((γ - 3 + δ) * (2 * z * (z - 1)) - (2 - γ + z * (γ - 3 + δ)) * (4 * z - 2)) /
        (2 * z * (z - 1)) ^ 2 + (deriv (deriv V) z * V z - deriv V z ^ 2) / (2 * V z ^ 2)) z := by
  rw [muTrue_def]; have hz1_0 := sub_ne_zero.mpr hz1; have hza_0 := sub_ne_zero.mpr hza
  exact ((((hasDerivAt_const z ϵ).fun_div (((hasDerivAt_id' z).sub_const a).const_mul 2)
    (mul_ne_zero two_ne_zero hza_0)).fun_add
    ((((hasDerivAt_id' z).mul_const (γ - 3 + δ)).const_add (2 - γ)).fun_div
      (((hasDerivAt_id' z).const_mul 2).fun_mul ((hasDerivAt_id' z).sub_const 1))
      (mul_ne_zero (mul_ne_zero two_ne_zero hz0) hz1_0))).fun_add
    (hV.differentiableAt_deriv_two.hasDerivAt.fun_div
      ((hV.differentiableAt (by norm_num)).hasDerivAt.const_mul 2)
      (mul_ne_zero two_ne_zero hV_ne))).congr_deriv (by field_simp; ring)

/-- Under `μ = muTrue ϵ δ γ a V`, `(z38)` reduces identically to repaired `(z40)`. -/
theorem extremal_heun_reduction_repaired {M m k ϵ δ γ a z : ℝ} {V Y : ℝ → ℝ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hza : z ≠ a) (hV_ne : V z ≠ 0) (hV : ContDiffAt ℝ 2 V z) :
    ExtremalCaseTwoZ38ODE M m k V (muTrue ϵ δ γ a V) Y z ↔
      ExtremalCaseTwoHeunRepairedODE M m k ϵ δ γ a V Y z := by
  have hz1_0 := sub_ne_zero.mpr hz1; have hza_0 := sub_ne_zero.mpr hza
  have haz_0 := sub_ne_zero.mpr hza.symm
  rw [extremalCaseTwoZ38ODE_def, extremalCaseTwoHeunRepairedODE_def,
    (hasDerivAt_muTrue hz0 hz1 hza hV_ne hV).deriv, muTrue_apply, heunPotentialNumerator_def]
  refine Eq.to_iff (congrArg (· = 0) ?_); congr 1
  · congr 2; field_simp [hz0, hz1_0, hza_0, haz_0, hV_ne]; ring
  · congr 1; field_simp [hz0, hz1_0, hza_0, haz_0, hV_ne]; ring

/-- Electrostatic potential `(fii)` for extremal Case 2: `φ(z) = -(E - m + m z) / e`. -/
def extremalCaseTwoPhi (E e m z : ℝ) : ℝ := -(E - m + m * z) / e
theorem extremalCaseTwoPhi_def (E e m : ℝ) :
    extremalCaseTwoPhi E e m = fun z ↦ -(E - m + m * z) / e := by rfl
@[simp, grind =] theorem extremalCaseTwoPhi_apply (E e m z : ℝ) :
    extremalCaseTwoPhi E e m z = -(E - m + m * z) / e := by rfl

/-- Outside the horizon (`0 < r`, `M < r`, `e ≠ 0`), `(fii)` yields `diracU = 2 m` (`(z42)`). -/
theorem diracU_extremalCaseTwoPhi {E e m M r : ℝ} (hr : 0 < r) (hMr : M < r) (he : e ≠ 0) :
    diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M) r = 2 * m := by
  rw [diracU_apply, extremalCaseTwoPhi_apply, sqrt_extremalLambda_of_le hr hMr.le]
  field_simp [hr.ne', sub_ne_zero.mpr hMr.ne']; ring

private lemma diracU_extremalCaseTwoPhi_eventuallyEq {E e m M z : ℝ}
    (hM : 0 < M) (he : e ≠ 0) (hz : z ∈ Ioo 0 1) :
    diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M) =ᶠ[𝓝 (M / z)]
      fun s ↦ (fun _ : ℝ ↦ 2 * m) (M / s) :=
  have hMr : M < M / z := (lt_div_iff₀ hz.1).mpr (by nlinarith [hz.2])
  Eventually.mono (Ioi_mem_nhds hMr) fun _ hs ↦ diracU_extremalCaseTwoPhi (hM.trans hs) hs he

/-- Exact Heun parameter matching `(z444)–(z447)` against `(z43)` for all `z ∉ {0, 1, a}`. -/
theorem heunParams_match_z43 {k a z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hza : z ≠ a) :
    let q := 2 * (1 - k - 2 * k * a + 2 * k ^ 2 * a); let δ := 1 - 2 * k; let ϵ := (2 : ℝ)
    let γ := -2 * (k - 1); let β := (1 : ℝ); let α := 3 + 4 * k * (k - 2)
    heunPotentialNumerator k ϵ δ γ a z / (4 * (a - z) ^ 2 * (z - 1) ^ 2 * z ^ 2) -
      (α * β * z - q) / (z * (z - 1) * (z - a)) = 0 := by
  dsimp only; rw [heunPotentialNumerator_def]
  field_simp [hz0, sub_ne_zero.mpr hz1, sub_ne_zero.mpr hza, sub_ne_zero.mpr hza.symm]; ring

/-- Fuchsian condition `(kk)`: `ϵ = α + β - γ - δ + 1 ↔ k = 0 ∨ k = 1`. -/
theorem fuchsian_condition_iff (k : ℝ) :
    (2 : ℝ) = (3 + 4 * k * (k - 2)) + 1 - (-2 * (k - 1)) - (1 - 2 * k) + 1 ↔ k = 0 ∨ k = 1 :=
  ⟨fun h ↦ (mul_eq_zero.mp (show 4 * k * (k - 1) = 0 by linarith)).elim
    (fun hk ↦ Or.inl (by linarith)) (fun hk ↦ Or.inr (sub_eq_zero.mp hk)),
    by rintro (rfl | rfl) <;> norm_num⟩

/-- Repaired Heun equation `(z44)` matching `(z444)–(z447)` and `(z43)` (restoring
`+ 2 (1 - k) / z`, `(3 + 4 k (k - 2)) z`, and denominator `z (z - 1) (z - a)`). -/
def ExtremalCaseTwoHeunZ44ODE (k a : ℝ) (Y : ℝ → ℝ) (z : ℝ) : Prop :=
  deriv (deriv Y) z + ((1 - 2 * k) / (z - 1) + 2 * (1 - k) / z + 2 / (z - a)) * deriv Y z +
    (((3 + 4 * k * (k - 2)) * z - 2 + 2 * k + 4 * k * a - 4 * k ^ 2 * a) /
      (z * (z - 1) * (z - a))) * Y z = 0
theorem extremalCaseTwoHeunZ44ODE_def (k a : ℝ) (Y : ℝ → ℝ) (z : ℝ) :
    ExtremalCaseTwoHeunZ44ODE k a Y z = (deriv (deriv Y) z + ((1 - 2 * k) / (z - 1) +
      2 * (1 - k) / z + 2 / (z - a)) * deriv Y z + (((3 + 4 * k * (k - 2)) * z - 2 + 2 * k +
      4 * k * a - 4 * k ^ 2 * a) / (z * (z - 1) * (z - a))) * Y z = 0) := by rfl

/-- Equivalence between repaired `(z44)` and repaired `(z40)` at `V(z) = 2 m` with the
`(z444)–(z447)` Heun parameters for all `z ∉ {0, 1, a}`. -/
theorem extremalCaseTwoHeunZ44ODE_iff_repairedODE {M m k a z : ℝ} {Y : ℝ → ℝ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hza : z ≠ a) :
    ExtremalCaseTwoHeunZ44ODE k a Y z ↔
      ExtremalCaseTwoHeunRepairedODE M m k 2 (1 - 2 * k) (-2 * (k - 1)) a
        (fun _ ↦ 2 * m) Y z := by
  have hm := sub_eq_zero.mp (heunParams_match_z43 (k := k) (a := a) hz0 hz1 hza)
  rw [extremalCaseTwoHeunZ44ODE_def, extremalCaseTwoHeunRepairedODE_def,
    show (deriv fun _ : ℝ ↦ 2 * m) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
    deriv_const, hm]
  exact Eq.to_iff (congrArg (· = 0) (by ring))

/-- At `k = 1, a = 0`, the class-V Heun polynomial solution `(z46)–(pz)` solves `(z44)` for all
`z ≠ 0, 1`. -/
theorem extremalCaseTwo_heun_k_one_sol {a₁ a₂ z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    let Y₁ : ℝ → ℝ := fun s ↦ (s - 0)⁻¹ * (a₁ * (s - 2) * s + a₂ * (s - 1) ^ 2)
    ExtremalCaseTwoHeunZ44ODE 1 0 Y₁ z := by
  intro Y₁; have hz1_0 := sub_ne_zero.mpr hz1
  have hd1 : ∀ s ≠ 0, HasDerivAt Y₁ (a₁ + a₂ * (1 - 1 / s ^ 2)) s := fun s hs ↦
    (((((hasDerivAt_id' s).sub_const 2).const_mul a₁).fun_add
      ((((hasDerivAt_id' s).sub_const 2).fun_add (hasDerivAt_inv hs)).const_mul a₂)).congr_deriv
        (by field_simp; ring)).congr_of_eventuallyEq
      ((eventually_ne_nhds hs).mono fun _ _ ↦ by dsimp only [Y₁]; field_simp; ring)
  have hd2 : HasDerivAt (fun s : ℝ ↦ a₁ + a₂ * (1 - 1 / s ^ 2)) (2 * a₂ / z ^ 3) z :=
    ((((((hasDerivAt_const z (1 : ℝ)).fun_div (hasDerivAt_pow 2 z) (pow_ne_zero 2 hz0))).const_sub
      (1 : ℝ)).const_mul a₂).const_add a₁).congr_deriv (by field_simp; ring)
  rw [extremalCaseTwoHeunZ44ODE_def, (hd2.congr_of_eventuallyEq
    ((eventually_ne_nhds hz0).mono fun s hs ↦ (hd1 s hs).deriv)).deriv, (hd1 z hz0).deriv]
  dsimp only [Y₁]; simp only [sub_zero, inv_eq_one_div]; field_simp [hz0, hz1_0]; ring

/-- At `k = 0, a = 1`, `(z46)–(pz)` `Y₁(z) = (z - 1)⁻¹ * (a₁ + a₂)` solves both repaired `(z44)`
and repaired `(z40)` at `V(z) = 2 m` for all `z ≠ 0, 1`. -/
theorem extremalCaseTwo_heun_k_zero_sol {M m a₁ a₂ z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ExtremalCaseTwoHeunZ44ODE 0 1 (fun s ↦ (s - 1)⁻¹ * (a₁ + a₂)) z ∧
      ExtremalCaseTwoHeunRepairedODE M m 0 2 1 2 1 (fun _ ↦ 2 * m)
        (fun s ↦ (s - 1)⁻¹ * (a₁ + a₂)) z := by
  have hz1_0 := sub_ne_zero.mpr hz1
  have h1 : ∀ s ≠ 1, HasDerivAt (fun t : ℝ ↦ (t - 1)⁻¹ * (a₁ + a₂))
      (-(a₁ + a₂) / (s - 1) ^ 2) s := fun s hs ↦
    ((((hasDerivAt_id' s).sub_const 1).inv (sub_ne_zero.mpr hs)).mul_const
      (a₁ + a₂)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s : ℝ ↦ -(a₁ + a₂) / (s - 1) ^ 2) (2 * (a₁ + a₂) / (z - 1) ^ 3) z :=
    ((hasDerivAt_const z (-(a₁ + a₂))).fun_div (((hasDerivAt_id' z).sub_const 1).fun_pow 2)
      (pow_ne_zero 2 hz1_0)).congr_deriv (by field_simp; ring)
  have h0 : ExtremalCaseTwoHeunZ44ODE 0 1 (fun s ↦ (s - 1)⁻¹ * (a₁ + a₂)) z := by
    rw [extremalCaseTwoHeunZ44ODE_def, (hd2.congr_of_eventuallyEq
      ((eventually_ne_nhds hz1).mono fun s hs ↦ (h1 s hs).deriv)).deriv, (h1 z hz1).deriv]
    simp only [inv_eq_one_div]; field_simp [hz0, hz1_0]; ring
  refine ⟨h0, ?_⟩
  have hrep := (extremalCaseTwoHeunZ44ODE_iff_repairedODE (M := M) (m := m) hz0 hz1 hz1).mp h0
  simpa only [show (1 - 2 * (0 : ℝ)) = 1 by norm_num,
    show (-2 * ((0 : ℝ) - 1)) = 2 by norm_num] using hrep

/-- For `M ≠ 0`, `m ≠ 0`, `z ∈ (0, 1)`, and `Y` of class `C²` at `z`, repaired `(z44)` at
`k = 1, a = 0` is equivalent to `(z37)` at `V(z) = 2 m` for `ψ(s) = (1 - s)⁻¹ * Y(s)`. -/
theorem extremalCaseTwo_heun_k_one_iff_z37 {M m z : ℝ} {Y : ℝ → ℝ}
    (hM : M ≠ 0) (hm : m ≠ 0) (hz : z ∈ Ioo 0 1) (hY : ContDiffAt ℝ 2 Y z) :
    ExtremalCaseTwoHeunZ44ODE 1 0 Y z ↔
      ExtremalCaseTwoZ37ODE M m 1 (fun _ ↦ 2 * m) (fun s ↦ (1 - s)⁻¹ * Y s) z := by
  have hz0 := hz.1.ne'; have hz1 := hz.2.ne
  have hm2 : (fun _ : ℝ ↦ 2 * m) z ≠ 0 := mul_ne_zero two_ne_zero hm
  set μ := muTrue 2 (-1) 0 0 (fun _ ↦ 2 * m)
  have hμ : DifferentiableAt ℝ μ z :=
    (hasDerivAt_muTrue hz0 hz1 hz0 hm2 contDiffAt_const).differentiableAt
  have hg : ∀ᶠ s in 𝓝 z, HasDerivAt (fun t ↦ -Real.log (1 - t)) (μ s) s := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs
    have h1s := sub_pos.mpr hs.2
    have hlog : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 / (1 - s)) s :=
      ((((hasDerivAt_id' s).const_sub (1 : ℝ)).congr_deriv (by ring) :
        HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s).log h1s.ne').neg.congr_deriv
        (by field_simp [h1s.ne'])
    refine hlog.congr_deriv ?_
    dsimp only [μ]; rw [muTrue_apply, deriv_const]
    field_simp [hs.1.ne', sub_ne_zero.mpr hs.2.ne, h1s.ne']; ring
  have h1 := extremalCaseTwoHeunZ44ODE_iff_repairedODE (M := M) (m := m) (k := 1) (a := 0)
    (Y := Y) hz0 hz1 hz0
  rw [show (1 - 2 * (1 : ℝ)) = -1 by norm_num,
    show (-2 * ((1 : ℝ) - 1)) = 0 by norm_num] at h1
  have h2 := (extremal_heun_reduction_repaired (M := M) (m := m) (k := 1) (ϵ := 2) (δ := -1)
    (γ := 0) (a := 0) (V := fun _ ↦ 2 * m) (Y := Y) hz0 hz1 hz0 hm2 contDiffAt_const).symm
  have h3 := extremal_z38_iff_z37 (m := m) (k := 1) (V := fun _ ↦ 2 * m) hM hz0 hz1 hm2 hμ hY hg
  have h4 : ExtremalCaseTwoZ37ODE M m 1 (fun _ ↦ 2 * m)
        (fun s ↦ Real.exp (-Real.log (1 - s)) * Y s) z ↔
      ExtremalCaseTwoZ37ODE M m 1 (fun _ ↦ 2 * m) (fun s ↦ (1 - s)⁻¹ * Y s) z :=
    extremalCaseTwoZ37ODE_congr <| Eventually.mono (isOpen_Ioo.mem_nhds hz) fun s hs ↦ by
      dsimp only; rw [Real.exp_neg, Real.exp_log (sub_pos.mpr hs.2)]
  exact h1.trans (h2.trans (h3.trans h4))

/-- For `0 < M`, `e ≠ 0`, `m ≠ 0`, and `z ∈ (0, 1)`, the class-V `k = 1, a = 0` Heun solution
lifts via `(z38) → (z37) → RadialPhi1ODE` to a solution of the extremal radial Dirac ODE at
`r = M / z` with `U(r) = 2 m` (`(fii)`). -/
theorem extremalCaseTwo_heun_k_one_solves_radialPhi1ODE {M m E e a₁ a₂ z : ℝ}
    (hM : 0 < M) (he : e ≠ 0) (hm : m ≠ 0) (hz : z ∈ Ioo 0 1) :
    let ψ : ℝ → ℝ :=
      fun s ↦ (1 - s)⁻¹ * s⁻¹ * (a₁ * (s - 2) * s + a₂ * (s - 1) ^ 2)
    ExtremalCaseTwoZ37ODE M m 1 (fun _ ↦ 2 * m) ψ z ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M)) m 1
        (fun r ↦ ψ (M / r)) (M / z) := by
  intro ψ
  let Y₁ : ℝ → ℝ := fun s ↦ (s - 0)⁻¹ * (a₁ * (s - 2) * s + a₂ * (s - 1) ^ 2)
  have hz0 := hz.1.ne'; have hz1 := hz.2.ne; have h1z0 := (sub_pos.mpr hz.2).ne'
  have hP : ContDiffAt ℝ 2 (fun s ↦ a₁ * (s - 2) * s + a₂ * (s - 1) ^ 2) z :=
    ((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).mul contDiffAt_id).add
      (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow 2))
  have hY₁ : ContDiffAt ℝ 2 Y₁ z :=
    ((contDiffAt_id.sub contDiffAt_const).inv (by simpa using hz0)).mul hP
  have hz37 : ExtremalCaseTwoZ37ODE M m 1 (fun _ ↦ 2 * m) ψ z := by
    have hraw := (extremalCaseTwo_heun_k_one_iff_z37 hM.ne' hm hz hY₁).mp
      (extremalCaseTwo_heun_k_one_sol hz0 hz1)
    simpa only [Y₁, ψ, sub_zero, mul_assoc] using hraw
  have hψ : ContDiffAt ℝ 2 ψ z :=
    (((contDiffAt_const.sub contDiffAt_id).inv h1z0).mul (contDiffAt_id.inv hz0)).mul hP
  exact ⟨hz37, (extremal_z37_iff_radialPhi1ODE (V := fun _ ↦ 2 * m) hM hz
    (mul_ne_zero two_ne_zero hm) (differentiableAt_const (2 * m)) hψ
    (diracU_extremalCaseTwoPhi_eventuallyEq hM he hz) EventuallyEq.rfl).mp hz37⟩

/-- For `M ≠ 0`, `m ≠ 0`, `z ∈ (0, 1)`, and `Y` of class `C²` at `z`, repaired `(z44)` at
`k = 0, a = 1` is equivalent to `(z37)` at `V(z) = 2 m` for `ψ(s) = (1 - s) * Y(s)`. -/
theorem extremalCaseTwo_heun_k_zero_iff_z37 {M m z : ℝ} {Y : ℝ → ℝ}
    (hM : M ≠ 0) (hm : m ≠ 0) (hz : z ∈ Ioo 0 1) (hY : ContDiffAt ℝ 2 Y z) :
    ExtremalCaseTwoHeunZ44ODE 0 1 Y z ↔
      ExtremalCaseTwoZ37ODE M m 0 (fun _ ↦ 2 * m) (fun s ↦ (1 - s) * Y s) z := by
  have hz0 := hz.1.ne'; have hz1 := hz.2.ne
  have hm2 : (fun _ : ℝ ↦ 2 * m) z ≠ 0 := mul_ne_zero two_ne_zero hm
  set μ := muTrue 2 1 2 1 (fun _ ↦ 2 * m)
  have hμ : DifferentiableAt ℝ μ z :=
    (hasDerivAt_muTrue hz0 hz1 hz1 hm2 contDiffAt_const).differentiableAt
  have hg : ∀ᶠ s in 𝓝 z, HasDerivAt (fun t ↦ Real.log (1 - t)) (μ s) s := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs
    have h1s := sub_pos.mpr hs.2
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (1 / (s - 1)) s :=
      ((((hasDerivAt_id' s).const_sub (1 : ℝ)).congr_deriv (by ring) :
        HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s).log h1s.ne').congr_deriv
        (by field_simp [h1s.ne', sub_ne_zero.mpr hs.2.ne]; ring)
    refine hlog.congr_deriv ?_
    dsimp only [μ]; rw [muTrue_apply, deriv_const]
    field_simp [hs.1.ne', sub_ne_zero.mpr hs.2.ne]; ring
  have h1 := extremalCaseTwoHeunZ44ODE_iff_repairedODE (M := M) (m := m) (k := 0) (a := 1)
    (Y := Y) hz0 hz1 hz1
  rw [show (1 - 2 * (0 : ℝ)) = 1 by norm_num,
    show (-2 * ((0 : ℝ) - 1)) = 2 by norm_num] at h1
  have h2 := (extremal_heun_reduction_repaired (M := M) (m := m) (k := 0) (ϵ := 2) (δ := 1)
    (γ := 2) (a := 1) (V := fun _ ↦ 2 * m) (Y := Y) hz0 hz1 hz1 hm2 contDiffAt_const).symm
  have h3 := extremal_z38_iff_z37 (m := m) (k := 0) (V := fun _ ↦ 2 * m) hM hz0 hz1 hm2 hμ hY hg
  have h4 : ExtremalCaseTwoZ37ODE M m 0 (fun _ ↦ 2 * m)
        (fun s ↦ Real.exp (Real.log (1 - s)) * Y s) z ↔
      ExtremalCaseTwoZ37ODE M m 0 (fun _ ↦ 2 * m) (fun s ↦ (1 - s) * Y s) z :=
    extremalCaseTwoZ37ODE_congr <| Eventually.mono (isOpen_Ioo.mem_nhds hz) fun s hs ↦ by
      dsimp only; rw [Real.exp_log (sub_pos.mpr hs.2)]
  exact h1.trans (h2.trans (h3.trans h4))

/-- For `0 < M`, `e ≠ 0`, `m ≠ 0`, and `z ∈ (0, 1)`, the class-V `k = 0, a = 1` Heun solution
`Y₁(s) = (s - 1)⁻¹ * (a₁ + a₂)` gauges via `exp(∫ μ) = 1 - s` to the constant `-(a₁ + a₂)` and
lifts to `RadialPhi1ODE` at `r = M / z` with `U(r) = 2 m` (`(fii)`). -/
theorem extremalCaseTwo_heun_k_zero_solves_radialPhi1ODE {M m E e a₁ a₂ z : ℝ}
    (hM : 0 < M) (he : e ≠ 0) (hm : m ≠ 0) (hz : z ∈ Ioo 0 1) :
    let Y₁ : ℝ → ℝ := fun s ↦ (s - 1)⁻¹ * (a₁ + a₂)
    ExtremalCaseTwoZ37ODE M m 0 (fun _ ↦ 2 * m) (fun s ↦ (1 - s) * Y₁ s) z ∧
      ExtremalCaseTwoZ37ODE M m 0 (fun _ ↦ 2 * m) (fun _ ↦ -(a₁ + a₂)) z ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M)) m 0
        (fun r ↦ (1 - M / r) * Y₁ (M / r)) (M / z) ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M)) m 0
        (fun _ ↦ -(a₁ + a₂)) (M / z) := by
  intro Y₁
  have hz0 := hz.1.ne'; have hz1 := hz.2.ne
  have hm2 : (fun _ : ℝ ↦ 2 * m) z ≠ 0 := mul_ne_zero two_ne_zero hm
  have hY₁ : ContDiffAt ℝ 2 Y₁ z :=
    ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hz1)).mul contDiffAt_const
  have hz37_1 : ExtremalCaseTwoZ37ODE M m 0 (fun _ ↦ 2 * m) (fun s ↦ (1 - s) * Y₁ s) z :=
    (extremalCaseTwo_heun_k_zero_iff_z37 hM.ne' hm hz hY₁).mp
      (extremalCaseTwo_heun_k_zero_sol (M := M) (m := m) hz0 hz1).1
  have hev_z : (fun s ↦ (1 - s) * Y₁ s) =ᶠ[𝓝 z] fun _ ↦ -(a₁ + a₂) :=
    Eventually.mono (isOpen_Ioo.mem_nhds hz) fun s hs ↦ by
      dsimp only [Y₁]; field_simp [sub_ne_zero.mpr hs.2.ne]; ring
  have hz37_2 : ExtremalCaseTwoZ37ODE M m 0 (fun _ ↦ 2 * m) (fun _ ↦ -(a₁ + a₂)) z :=
    (extremalCaseTwoZ37ODE_congr hev_z).mp hz37_1
  have hUV := diracU_extremalCaseTwoPhi_eventuallyEq (E := E) (e := e) (m := m) hM he hz
  have hψ1 : ContDiffAt ℝ 2 (fun s ↦ (1 - s) * Y₁ s) z :=
    (contDiffAt_const.sub contDiffAt_id).mul hY₁
  exact ⟨hz37_1, hz37_2,
    (extremal_z37_iff_radialPhi1ODE hM hz hm2 (differentiableAt_const (2 * m)) hψ1 hUV
      EventuallyEq.rfl).mp hz37_1,
    (extremal_z37_iff_radialPhi1ODE hM hz hm2 (differentiableAt_const (2 * m)) contDiffAt_const hUV
      EventuallyEq.rfl).mp hz37_2⟩

private lemma elem_branch_derivs {k z : ℝ} (hz : z ∈ Ioo 0 1) :
    let ψ₁ : ℝ → ℝ := fun s ↦ ((1 - s) / s) ^ k
    (∀ᶠ s in 𝓝 z, DifferentiableAt ℝ ψ₁ s) ∧ DifferentiableAt ℝ (deriv ψ₁) z ∧
      deriv ψ₁ z = (-k / (z * (1 - z))) * ψ₁ z ∧
      deriv (deriv ψ₁) z = (k * (1 - 2 * z + k) / (z ^ 2 * (1 - z) ^ 2)) * ψ₁ z := by
  intro ψ₁; have hmem := isOpen_Ioo.mem_nhds hz
  have h1m : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := fun s ↦
    ((hasDerivAt_id' s).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hdiff : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ₁ ((-k / (s * (1 - s))) * ψ₁ s) s := fun s hs ↦ by
    have hus : 0 < (1 - s) / s := div_pos (sub_pos.mpr hs.2) hs.1
    refine (((h1m s).fun_div (hasDerivAt_id' s) hs.1.ne').rpow_const
      (Or.inl hus.ne')).congr_deriv ?_
    change _ = (-k / (s * (1 - s))) * ((1 - s) / s) ^ k
    rw [Real.rpow_sub_one hus.ne']; field_simp [hs.1.ne', (sub_pos.mpr hs.2).ne']; ring
  have hc : HasDerivAt (fun s : ℝ ↦ -k / (s * (1 - s))) (k * (1 - 2 * z) / (z * (1 - z)) ^ 2) z :=
    ((hasDerivAt_const z (-k)).fun_div ((hasDerivAt_id' z).fun_mul (h1m z))
      (mul_ne_zero hz.1.ne' (sub_pos.mpr hz.2).ne')).congr_deriv
      (by field_simp [hz.1.ne', (sub_pos.mpr hz.2).ne']; ring)
  have hd2 : HasDerivAt (deriv ψ₁) ((k * (1 - 2 * z + k) / (z ^ 2 * (1 - z) ^ 2)) * ψ₁ z) z :=
    ((hc.fun_mul (hdiff z hz)).congr_of_eventuallyEq
      (Eventually.mono hmem fun s hs ↦ (hdiff s hs).deriv)).congr_deriv
      (by field_simp [hz.1.ne', (sub_pos.mpr hz.2).ne'])
  exact ⟨Eventually.mono hmem fun s hs ↦ (hdiff s hs).differentiableAt, hd2.differentiableAt,
    (hdiff z hz).deriv, hd2.deriv⟩

/-- Elementary branch 1: for `M ≠ 0`, `m ≠ 0`, arbitrary `k : ℝ`, and `z ∈ (0, 1)`,
`ψ₁(z) = ((1 - z) / z) ^ k` solves `(z37)` at `V = 2 m`. -/
theorem extremalCaseTwo_z37_elem_sol_one {M m k z : ℝ}
    (hM : M ≠ 0) (hm : m ≠ 0) (hz : z ∈ Ioo 0 1) :
    ExtremalCaseTwoZ37ODE M m k (fun _ ↦ 2 * m) (fun s ↦ ((1 - s) / s) ^ k) z := by
  obtain ⟨_, _, hd1, hd2⟩ := elem_branch_derivs (k := k) hz
  rw [extremalCaseTwoZ37ODE_def, hd1, hd2]
  field_simp [hM, hz.1.ne', (sub_pos.mpr hz.2).ne', mul_ne_zero two_ne_zero hm]
  rw [deriv_const]; ring

private lemma elem_branch2_g_hasDerivAt {k z : ℝ} (hz : z ∈ Ioo 0 1) :
    let g : ℝ → ℝ := fun s ↦ s ^ (2 * k - 2) / (1 - s) ^ (2 * k + 1)
    HasDerivAt g ((2 * k - 2 + 3 * z) / (z * (1 - z)) * g z) z := by
  intro g; have hz0 := hz.1.ne'; have h1z0 := (sub_pos.mpr hz.2).ne'
  refine (((hasDerivAt_id' z).rpow_const (p := 2 * k - 2) (Or.inl hz0)).fun_div
    ((((hasDerivAt_id' z).const_sub (1 : ℝ)).congr_deriv (by ring) :
      HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) z).rpow_const (p := 2 * k + 1) (Or.inl h1z0))
    (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _).ne').congr_deriv ?_
  rw [Real.rpow_sub_one hz0, Real.rpow_sub_one h1z0]; dsimp only [g]; field_simp; ring

/-- Elementary branch 2: for `M ≠ 0`, `m ≠ 0`, arbitrary `k : ℝ`, `z ∈ (0, 1)`, and any
antiderivative `F` with `F'(s) = s ^ (2 k - 2) / (1 - s) ^ (2 k + 1)` on `𝓝 z`,
`((1 - z) / z) ^ k * F(z)` solves `(z37)` at `V = 2 m`. -/
theorem extremalCaseTwo_z37_elem_sol_two {M m k z : ℝ} {F : ℝ → ℝ}
    (hM : M ≠ 0) (hm : m ≠ 0) (hz : z ∈ Ioo 0 1)
    (hF : ∀ᶠ s in 𝓝 z, HasDerivAt F (s ^ (2 * k - 2) / (1 - s) ^ (2 * k + 1)) s) :
    ExtremalCaseTwoZ37ODE M m k (fun _ ↦ 2 * m) (fun s ↦ ((1 - s) / s) ^ k * F s) z := by
  set g : ℝ → ℝ := fun s ↦ s ^ (2 * k - 2) / (1 - s) ^ (2 * k + 1)
  obtain ⟨hψ_nhd, hψ', hd1, hd2⟩ := elem_branch_derivs (k := k) hz
  have hz0 := hz.1.ne'; have h1z0 := (sub_pos.mpr hz.2).ne'
  have hg_hd := elem_branch2_g_hasDerivAt (k := k) hz
  have hevF : deriv F =ᶠ[𝓝 z] g := hF.mono fun _ hs ↦ hs.deriv
  obtain ⟨_, hP1, hP2⟩ := deriv2_mul_of_nhd hψ_nhd hψ'
    (hF.mono fun _ hs ↦ hs.differentiableAt) (hg_hd.congr_of_eventuallyEq hevF).differentiableAt
  rw [extremalCaseTwoZ37ODE_def, hP1, hP2, hd1, hd2, hF.self_of_nhds.deriv,
    (hg_hd.congr_of_eventuallyEq hevF).deriv]; dsimp only [g]
  field_simp [hM, hz0, h1z0, mul_ne_zero two_ne_zero hm]; rw [deriv_const]; ring

/-- At `k = 0`, arbitrary constant functions solve `(z37)` at `V = 2 m`
(`M ≠ 0`, `m ≠ 0`, `z ≠ 0, 1`). -/
theorem extremalCaseTwo_z37_const_sol_at_zero (M m c z : ℝ)
    (hM : M ≠ 0) (hm : m ≠ 0) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ExtremalCaseTwoZ37ODE M m 0 (fun _ ↦ 2 * m) (fun _ ↦ c) z := by
  have hm2 : (fun _ : ℝ ↦ 2 * m) z ≠ 0 := mul_ne_zero two_ne_zero hm
  have hz38 : ExtremalCaseTwoZ38ODE M m 0 (fun _ ↦ 2 * m) (fun _ ↦ 0) (fun _ ↦ c) z := by
    rw [extremalCaseTwoZ38ODE_def, show (deriv fun _ : ℝ ↦ c) = fun _ ↦ 0 from
      funext fun _ ↦ deriv_const _ _]
    field_simp [hM, hz0, sub_ne_zero.mpr hz1, hm2]; simp only [deriv_const]; ring
  have h38 := (extremal_z38_iff_z37 (V := fun _ ↦ 2 * m) (μ := fun _ ↦ 0) (g := fun _ ↦ 0)
    (Y := fun _ ↦ c) hM hz0 hz1 hm2 (differentiableAt_const (0 : ℝ)) contDiffAt_const
    (Eventually.of_forall fun s ↦ hasDerivAt_const s (0 : ℝ))).mp hz38
  simpa only [Real.exp_zero, one_mul] using h38

/-- Elementary branch 1 lift: for `0 < M`, `e ≠ 0`, `m ≠ 0`, arbitrary `k : ℝ`, and `z ∈ (0, 1)`,
`ψ₁(s) = ((1 - s) / s) ^ k` solves `(z37)` at `V = 2 m` and lifts to `RadialPhi1ODE` at
`r = M / z` with `U(r) = 2 m` (`(fii)`), where `ψ₁(M / r) = ((r - M) / M) ^ k`. -/
theorem extremalCaseTwo_elem_one_solves_radialPhi1ODE {M m k E e z : ℝ}
    (hM : 0 < M) (he : e ≠ 0) (hm : m ≠ 0) (hz : z ∈ Ioo 0 1) :
    let ψ₁ : ℝ → ℝ := fun s ↦ ((1 - s) / s) ^ k
    ExtremalCaseTwoZ37ODE M m k (fun _ ↦ 2 * m) ψ₁ z ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M)) m k
        (fun r ↦ ψ₁ (M / r)) (M / z) ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M)) m k
        (fun r ↦ ((r - M) / M) ^ k) (M / z) := by
  intro ψ₁
  have hm2 : (fun _ : ℝ ↦ 2 * m) z ≠ 0 := mul_ne_zero two_ne_zero hm
  have hz37 := extremalCaseTwo_z37_elem_sol_one (m := m) (k := k) hM.ne' hm hz
  obtain ⟨hψ_nhd, hψ', _, _⟩ := elem_branch_derivs (k := k) hz
  have hUV := diracU_extremalCaseTwoPhi_eventuallyEq (E := E) (e := e) (m := m) hM he hz
  have hr0 : M / z ≠ 0 := (div_pos hM hz.1).ne'
  have hev_simp : (fun r ↦ ((r - M) / M) ^ k) =ᶠ[𝓝 (M / z)] fun r ↦ ψ₁ (M / r) :=
    (eventually_ne_nhds hr0).mono fun r hr ↦ by
      dsimp only [ψ₁]; rw [show (1 - M / r) / (M / r) = (r - M) / M by field_simp [hM.ne', hr]]
  exact ⟨hz37,
    (extremal_z37_iff_radialPhi1ODE_of_diff hM hz hm2 (differentiableAt_const (2 * m)) hψ_nhd hψ'
      hUV EventuallyEq.rfl).mp hz37,
    (extremal_z37_iff_radialPhi1ODE_of_diff hM hz hm2 (differentiableAt_const (2 * m)) hψ_nhd hψ'
      hUV hev_simp).mp hz37⟩

/-- Elementary branch 2 lift: for `0 < M`, `e ≠ 0`, `m ≠ 0`, arbitrary `k : ℝ`, `z ∈ (0, 1)`, and
any antiderivative `F` with `F'(s) = s ^ (2 k - 2) / (1 - s) ^ (2 k + 1)` on `𝓝 z`,
`ψ(s) = ((1 - s) / s) ^ k * F(s)` solves `(z37)` at `V = 2 m` and lifts to `RadialPhi1ODE` at
`r = M / z` with `U(r) = 2 m` (`(fii)`). -/
theorem extremalCaseTwo_elem_two_solves_radialPhi1ODE {M m k E e z : ℝ} {F : ℝ → ℝ}
    (hM : 0 < M) (he : e ≠ 0) (hm : m ≠ 0) (hz : z ∈ Ioo 0 1)
    (hF : ∀ᶠ s in 𝓝 z, HasDerivAt F (s ^ (2 * k - 2) / (1 - s) ^ (2 * k + 1)) s) :
    let ψ : ℝ → ℝ := fun s ↦ ((1 - s) / s) ^ k * F s
    ExtremalCaseTwoZ37ODE M m k (fun _ ↦ 2 * m) ψ z ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M)) m k
        (fun r ↦ ψ (M / r)) (M / z) ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M)) m k
        (fun r ↦ ((r - M) / M) ^ k * F (M / r)) (M / z) := by
  intro ψ
  have hm2 : (fun _ : ℝ ↦ 2 * m) z ≠ 0 := mul_ne_zero two_ne_zero hm
  have hz37 := extremalCaseTwo_z37_elem_sol_two (m := m) (k := k) hM.ne' hm hz hF
  obtain ⟨hψ₁_nhd, hψ₁', _, _⟩ := elem_branch_derivs (k := k) hz
  have hF_nhd : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ F s := hF.mono fun _ h ↦ h.differentiableAt
  have hF' : DifferentiableAt ℝ (deriv F) z :=
    ((elem_branch2_g_hasDerivAt (k := k) hz).congr_of_eventuallyEq
      (hF.mono fun _ h ↦ h.deriv)).differentiableAt
  have hψ_nhd : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ ψ s :=
    (hψ₁_nhd.and hF_nhd).mono fun _ ⟨h1, h2⟩ ↦ h1.mul h2
  obtain ⟨hψ', _, _⟩ := deriv2_mul_of_nhd hψ₁_nhd hψ₁' hF_nhd hF'
  have hUV := diracU_extremalCaseTwoPhi_eventuallyEq (E := E) (e := e) (m := m) hM he hz
  have hr0 : M / z ≠ 0 := (div_pos hM hz.1).ne'
  have hev_simp : (fun r ↦ ((r - M) / M) ^ k * F (M / r)) =ᶠ[𝓝 (M / z)] fun r ↦ ψ (M / r) :=
    (eventually_ne_nhds hr0).mono fun r hr ↦ by
      dsimp only [ψ]; rw [show (1 - M / r) / (M / r) = (r - M) / M by field_simp [hM.ne', hr]]
  exact ⟨hz37,
    (extremal_z37_iff_radialPhi1ODE_of_diff hM hz hm2 (differentiableAt_const (2 * m)) hψ_nhd hψ'
      hUV EventuallyEq.rfl).mp hz37,
    (extremal_z37_iff_radialPhi1ODE_of_diff hM hz hm2 (differentiableAt_const (2 * m)) hψ_nhd hψ'
      hUV hev_simp).mp hz37⟩

/-! ### 4. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness exhibiting concrete nonzero parameters for Case 1 (`0 < r < M` and
`M < r`, including nonzero `J_ν`, `I_ν`, `K_ν`, and potential `(vp)`) and Case 2 (`k = 1`,
`k = 0`, and `k = 2`, including repaired `(z44)` and `RadialPhi1ODE` lifts). -/
theorem extremalBesselAndHeun_nonvacuous_witness :
    ∃ (M m k C₁ N E e r₁ r₂ z : ℝ),
      let ν := -2 * Real.sqrt (-C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M)
      let A := 2 * Real.sqrt (2 * C₁ * m);
      0 < M ∧ 0 < r₁ ∧ r₁ < M ∧ M < r₂ ∧ 0 < C₁ * m ∧ 0 ≤ -C₁ ^ 2 + k ^ 2 + 2 * C₁ * m * M ∧
      e ≠ 0 ∧ z ∈ Ioo 0 1 ∧
      N * Real.besselJ ν (A * (M ^ 2 - 2 * M * r₁ + r₁ ^ 2) ^ (1 / 4 : ℝ)) *
        Real.Gamma (1 + ν) ≠ 0 ∧
      RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k
        (fun s ↦ N * Real.besselJ ν (A * (M ^ 2 - 2 * M * s + s ^ 2) ^ (1 / 4 : ℝ)) *
          Real.Gamma (1 + ν)) r₁ ∧
      Real.besselI ν (A * Real.sqrt (r₂ - M)) ≠ 0 ∧
      Real.besselK ν (A * Real.sqrt (r₂ - M)) ≠ 0 ∧
      RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k
        (fun s ↦ Real.besselI ν (A * Real.sqrt (s - M))) r₂ ∧
      RadialPhi1ODE (extremalLambda M) (fun s ↦ C₁ / s) m k
        (fun s ↦ Real.besselK ν (A * Real.sqrt (s - M))) r₂ ∧
      diracU E e m (extremalCaseOnePhi C₁ E e m M) (extremalLambda M) r₂ = C₁ / r₂ ∧
      ExtremalCaseTwoHeunZ44ODE 1 0 (fun s ↦ (s - 0)⁻¹ * (1 * (s - 2) * s + 1 * (s - 1) ^ 2)) z ∧
      ExtremalCaseTwoHeunZ44ODE 0 1 (fun s ↦ (s - 1)⁻¹ * 1) z ∧
      ExtremalCaseTwoZ37ODE M m 0 (fun _ ↦ 2 * m) (fun _ ↦ 1) z ∧
      ExtremalCaseTwoZ37ODE M m 2 (fun _ ↦ 2 * m) (fun s ↦ ((1 - s) / s) ^ (2 : ℝ)) z ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M)) m 1
        (fun r ↦ (1 - M / r)⁻¹ * (M / r)⁻¹ *
          (1 * (M / r - 2) * (M / r) + 1 * (M / r - 1) ^ 2)) (M / z) ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M)) m 0
        (fun _ ↦ (-1 : ℝ)) (M / z) ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (fun s ↦ extremalCaseTwoPhi E e m (M / s)) (extremalLambda M)) m 2
        (fun r ↦ ((1 - M / r) / (M / r)) ^ (2 : ℝ)) (M / z) := by
  have hrad : -(2 : ℝ) ^ 2 + 1 ^ 2 + 2 * 2 * (1 / 16) * (49 / 4) = 1 / 16 := by norm_num
  have hsq16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨49 / 4, 1 / 16, 1, 2, 1, 1, 1, 12, 53 / 4, 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_, (extremalCaseOne_besselJ_solves_interior ?_ ?_ ?_ ?_).2,
    (Real.besselI_pos (by rw [hrad, hsq16]; norm_num) (by positivity)).ne',
    (Real.besselK_pos _ (by positivity)).ne',
    (extremalCaseOne_besselI_solves_exterior ?_ ?_ ?_ ?_).2,
    (extremalCaseOne_besselK_solves_exterior ?_ ?_ ?_ ?_).2,
    diracU_extremalCaseOnePhi ?_ ?_ ?_, extremalCaseTwo_heun_k_one_sol ?_ ?_,
    by simpa only [add_zero] using
      (extremalCaseTwo_heun_k_zero_sol (M := 49 / 4) (m := 1 / 16) (a₁ := 1) (a₂ := 0)
        (by norm_num) (by norm_num)).1,
    extremalCaseTwo_z37_const_sol_at_zero _ _ _ _ ?_ ?_ ?_ ?_,
    extremalCaseTwo_z37_elem_sol_one ?_ ?_ ⟨?_, ?_⟩,
    (extremalCaseTwo_heun_k_one_solves_radialPhi1ODE (M := 49 / 4) (m := 1 / 16) (E := 1)
      (e := 1) (a₁ := 1) (a₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩).2,
    by simpa only [show -(1 + 0 : ℝ) = -1 by norm_num] using
      (extremalCaseTwo_heun_k_zero_solves_radialPhi1ODE (M := 49 / 4) (m := 1 / 16) (E := 1)
        (e := 1) (a₁ := 1) (a₂ := 0) (by norm_num) (by norm_num) (by norm_num)
        ⟨by norm_num, by norm_num⟩).2.2.2,
    (extremalCaseTwo_elem_one_solves_radialPhi1ODE (M := 49 / 4) (m := 1 / 16) (k := 2) (E := 1)
      (e := 1) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩).2.1⟩ <;>
    try (norm_num; done)
  have hA : 2 * Real.sqrt (2 * 2 * (1 / 16 : ℝ)) = 1 := by
    rw [show (2 * 2 * (1 / 16 : ℝ)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hq : ((49 / 4 : ℝ) ^ 2 - 2 * (49 / 4) * 12 + 12 ^ 2) ^ (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (49 / 4 : ℝ) ^ 2 - 2 * (49 / 4) * 12 + 12 ^ 2 = (49 / 4 - 12 : ℝ) ^ 2 by ring,
      rpow_quarter_sq_eq_sqrt (by norm_num), show (49 / 4 - 12 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hrad, hA, hq, hsq16, show 1 + -2 * (1 / 4 : ℝ) = 1 / 2 by norm_num,
    show (-2 * (1 / 4 : ℝ)) = -1 / 2 by norm_num, show (1 * (1 / 2 : ℝ)) = 1 / 2 by norm_num,
    Real.besselJ_neg_one_half (by norm_num)]
  exact mul_ne_zero (mul_ne_zero one_ne_zero (mul_pos (by positivity)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩)).ne')
    (Real.Gamma_pos_of_pos (by norm_num)).ne'

end Papers.arxiv_2107_09503
end
