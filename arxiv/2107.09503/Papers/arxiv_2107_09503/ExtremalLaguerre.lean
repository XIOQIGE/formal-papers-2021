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

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Papers.arxiv_2107_09503.ExtremalBesselAndHeun

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Extremal Reissner–Nordström Dirac Solutions: Case 3 Laguerre Functions

Formalizes Section 3.2 Case 3 (`(464)–(ff)`) of YeŞiltaŞ (`arXiv:2107.09503v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): `(z11)` reduction, `(z50)` Kummer /
Laguerre solutions, true `(z11)` pole-cancellation locus (`k = 0`, `C₂² - 2 C₂ m = -1 / (4 M²)`),
repaired `(C2)` / `(ff)`, and ungauged `RadialPhi1ODE` lifts.
-/

public section
noncomputable section

open Filter Polynomial Set Topology
open scoped ContDiff

namespace Papers.arxiv_2107_09503

private lemma deriv2_mul_nhd {E : Type*} [NormedCommRing E] [NormedAlgebra ℝ E] {A v : ℝ → E}
    {r : ℝ} (hA : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ A s) (hA' : DifferentiableAt ℝ (deriv A) r)
    (hv : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ v s) (hv' : DifferentiableAt ℝ (deriv v) r) :
    deriv (fun s ↦ A s * v s) r = deriv A r * v r + A r * deriv v r ∧
      deriv (deriv (fun s ↦ A s * v s)) r =
        deriv (deriv A) r * v r + 2 * deriv A r * deriv v r + A r * deriv (deriv v) r :=
  ⟨(hA.self_of_nhds.hasDerivAt.mul hv.self_of_nhds.hasDerivAt).deriv,
    (((hA'.hasDerivAt.mul hv.self_of_nhds.hasDerivAt).add (hA.self_of_nhds.hasDerivAt.mul
      hv'.hasDerivAt)).congr_deriv (by ring) |>.congr_of_eventuallyEq
      ((hA.and hv).mono fun _ ⟨hAs, hvs⟩ ↦ (hAs.hasDerivAt.mul hvs.hasDerivAt).deriv)).deriv⟩

private lemma genLaguerre_eval_kummer_ode {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (α : K) (N : ℕ) (z : K) :
    (∀ w : K, DifferentiableAt K (fun x ↦ (genLaguerre K α N).eval x) w) ∧
      (∀ w : K, DifferentiableAt K (deriv fun x ↦ (genLaguerre K α N).eval x) w) ∧
      z * deriv (deriv fun x ↦ (genLaguerre K α N).eval x) z + (α + 1 - z) *
        deriv (fun x ↦ (genLaguerre K α N).eval x) z - (-(N : K)) *
        (genLaguerre K α N).eval z = 0 := by
  let P := genLaguerre K α N
  have hd1 : deriv (fun x : K ↦ P.eval x) = fun x ↦ P.derivative.eval x :=
    funext fun x ↦ (P.hasDerivAt x).deriv
  refine ⟨fun w ↦ (P.hasDerivAt w).differentiableAt,
    fun w ↦ by rw [hd1]; exact (P.derivative.hasDerivAt w).differentiableAt, ?_⟩
  rw [show deriv (deriv fun x : K ↦ P.eval x) z = P.derivative.derivative.eval z by
    rw [hd1]; exact (P.derivative.hasDerivAt z).deriv, congrFun hd1 z]
  have h := congrArg (eval z) (genLaguerre_ode K α N)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] at h; linear_combination h

private lemma kummer_twist_alg {K : Type*} [Field K] [CharZero K]
    {r u f df d2f p β a A₀ B₀ C₀ : K} (hr : r ≠ 0)
    (hode : (β * r) * d2f + (2 * p + 1 - β * r) * df - a * f = 0) :
    let c := (1 - β) / 2
    r * (((-p / r ^ 2 + (p / r + c) ^ 2) * u) * f + 2 * ((p / r + c) * u) * (β * df) +
        u * (β ^ 2 * d2f)) +
      (1 - r) * (((p / r + c) * u) * f + u * (β * df)) + (A₀ * r + B₀ + C₀ / r) * (u * f) =
      u * ((A₀ + (β ^ 2 - 1) / 4) * r + (B₀ + 1 / 2 + β * (a - p - 1 / 2)) +
        (C₀ + p ^ 2) / r) * f := by
  intro c; apply sub_eq_zero.mp; trans u * β * ((β * r) * d2f + (2 * p + 1 - β * r) * df - a * f)
  · dsimp only [c]; field_simp [hr, two_ne_zero, (by norm_num : (4 : K) ≠ 0)]; ring
  · rw [hode, mul_zero]

private lemma rpow_exp_kummer_step {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    [CharZero K] {r : ℝ} {p β a A₀ B₀ C₀ : K} {u : ℝ → K} {f : K → K} (hr : 0 < r)
    (hode : (β * algebraMap ℝ K r) * deriv (deriv f) (β * algebraMap ℝ K r) +
      (2 * p + 1 - β * algebraMap ℝ K r) * deriv f (β * algebraMap ℝ K r) -
      a * f (β * algebraMap ℝ K r) = 0)
    (hu : ∀ s : ℝ, 0 < s → HasDerivAt u ((p / algebraMap ℝ K s + (1 - β) / 2) * u s) s)
    (hf : ∀ z : K, DifferentiableAt K f z) (hf' : ∀ z : K, DifferentiableAt K (deriv f) z) :
    algebraMap ℝ K r * deriv (deriv (fun s ↦ u s * f (β * algebraMap ℝ K s))) r +
        (1 - algebraMap ℝ K r) * deriv (fun s ↦ u s * f (β * algebraMap ℝ K s)) r +
        (A₀ * algebraMap ℝ K r + B₀ + C₀ / algebraMap ℝ K r) *
          (u r * f (β * algebraMap ℝ K r)) =
      u r * ((A₀ + (β ^ 2 - 1) / 4) * algebraMap ℝ K r +
        (B₀ + 1 / 2 + β * (a - p - 1 / 2)) + (C₀ + p ^ 2) / algebraMap ℝ K r) *
        f (β * algebraMap ℝ K r) := by
  have hrK : algebraMap ℝ K r ≠ 0 := by simpa using (algebraMap ℝ K).injective.ne hr.ne'
  have halg : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ algebraMap ℝ K t) 1 s := fun s ↦ by
    simpa [Algebra.algebraMap_eq_smul_one] using (hasDerivAt_id' s).smul_const (1 : K)
  have hc : HasDerivAt (fun s ↦ p / algebraMap ℝ K s + (1 - β) / 2) (-p / algebraMap ℝ K r ^ 2)
      r := (((hasDerivAt_const r p).div (halg r) hrK).add_const _).congr_deriv (by simp)
  have hu' : HasDerivAt (deriv u)
      ((-p / algebraMap ℝ K r ^ 2 + (p / algebraMap ℝ K r + (1 - β) / 2) ^ 2) * u r) r :=
    ((hc.mul (hu r hr)).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hr)
      fun _ hs ↦ (hu _ hs).deriv)).congr_deriv (by ring)
  have hv : ∀ s : ℝ, HasDerivAt (fun t ↦ f (β * algebraMap ℝ K t))
      (β * deriv f (β * algebraMap ℝ K s)) s := fun s ↦
    ((hf _).hasDerivAt.scomp s (((halg s).const_mul β).congr_deriv (mul_one β))).congr_deriv
      (smul_eq_mul _ _)
  have hv' : HasDerivAt (deriv fun t ↦ f (β * algebraMap ℝ K t))
      (β ^ 2 * deriv (deriv f) (β * algebraMap ℝ K r)) r :=
    ((((hf' _).hasDerivAt.scomp r (((halg r).const_mul β).congr_deriv (mul_one β))).const_mul
      β).congr_deriv (by simp [smul_eq_mul]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hv s).deriv)
  obtain ⟨h1, h2⟩ := deriv2_mul_nhd (eventually_of_mem (isOpen_Ioi.mem_nhds hr)
      fun _ hs ↦ (hu _ hs).differentiableAt) hu'.differentiableAt
    (Eventually.of_forall fun s ↦ (hv s).differentiableAt) hv'.differentiableAt
  rw [h1, h2, (hu r hr).deriv, hu'.deriv, (hv r).deriv, hv'.deriv]
  exact kummer_twist_alg hrK hode

private lemma rpow_exp_kummerODE_lhs_real {p β a A₀ B₀ C₀ r : ℝ} {f : ℝ → ℝ} (hr : 0 < r)
    (hf : ∀ x : ℝ, DifferentiableAt ℝ f x) (hf' : ∀ x : ℝ, DifferentiableAt ℝ (deriv f) x)
    (hode : (β * r) * deriv (deriv f) (β * r) + (2 * p + 1 - β * r) * deriv f (β * r) -
      a * f (β * r) = 0) :
    let Y : ℝ → ℝ := fun s ↦ s ^ p * Real.exp ((1 - β) * s / 2) * f (β * s)
    r * deriv (deriv Y) r + (1 - r) * deriv Y r + (A₀ * r + B₀ + C₀ / r) * Y r =
      r ^ p * Real.exp ((1 - β) * r / 2) * ((A₀ + (β ^ 2 - 1) / 4) * r +
        (B₀ + 1 / 2 + β * (a - p - 1 / 2)) + (C₀ + p ^ 2) / r) * f (β * r) :=
  rpow_exp_kummer_step (K := ℝ) hr hode (fun s hs ↦ by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).mul
      ((((hasDerivAt_id' s).const_mul (1 - β)).div_const 2).exp)).congr_deriv ?_
    change _ = (p / s + (1 - β) / 2) * (s ^ p * Real.exp ((1 - β) * s / 2))
    rw [Real.rpow_sub_one hs.ne']; field_simp [hs.ne']) hf hf'

private lemma rpow_exp_kummerODE_lhs_complex {p β a A₀ B₀ C₀ : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hf : ∀ z : ℂ, DifferentiableAt ℂ f z)
    (hf' : ∀ z : ℂ, DifferentiableAt ℂ (deriv f) z)
    (hode : (β * (r : ℂ)) * deriv (deriv f) (β * (r : ℂ)) +
      (2 * p + 1 - β * (r : ℂ)) * deriv f (β * (r : ℂ)) - a * f (β * (r : ℂ)) = 0) :
    let Y : ℝ → ℂ := fun s ↦ (s : ℂ) ^ p * Complex.exp ((1 - β) * (s : ℂ) / 2) * f (β * (s : ℂ))
    (r : ℂ) * deriv (deriv Y) r + (1 - (r : ℂ)) * deriv Y r +
        (A₀ * (r : ℂ) + B₀ + C₀ / (r : ℂ)) * Y r =
      (r : ℂ) ^ p * Complex.exp ((1 - β) * (r : ℂ) / 2) * ((A₀ + (β ^ 2 - 1) / 4) * (r : ℂ) +
        (B₀ + 1 / 2 + β * (a - p - 1 / 2)) + (C₀ + p ^ 2) / (r : ℂ)) * f (β * (r : ℂ)) :=
  rpow_exp_kummer_step (K := ℂ) hr hode (fun s hs ↦ by
    have hsC := Complex.ofReal_ne_zero.mpr hs.ne'
    refine ((((hasDerivAt_id' (s : ℂ)).cpow_const (Or.inl (by simp [hs]))).comp_ofReal).mul
      (((((hasDerivAt_id' _).const_mul (1 - β)).div_const 2).cexp).comp_ofReal)).congr_deriv ?_
    change _ = (p / (s : ℂ) + (1 - β) / 2) * ((s : ℂ) ^ p * Complex.exp ((1 - β) * (s : ℂ) / 2))
    rw [Complex.cpow_sub _ _ hsC, Complex.cpow_one]; field_simp [hsC]) hf hf'

/-! ### 1. Exact `(z11)` Reduction Under `(466)–(467)` -/

/-- Case 3 exponential-power radial ansatz `φ̄₁(r) = e^{-r/2} r^{3/2} (r - M)⁻¹ Y(r)`. -/
def caseThreeExtremalAnsatz (M : ℝ) (Y : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (-r / 2) * r ^ (3 / 2 : ℝ) / (r - M) * Y r
theorem caseThreeExtremalAnsatz_def (M : ℝ) (Y : ℝ → ℝ) : caseThreeExtremalAnsatz M Y =
    fun r ↦ Real.exp (-r / 2) * r ^ (3 / 2 : ℝ) / (r - M) * Y r := by rfl
@[simp, grind =] theorem caseThreeExtremalAnsatz_apply (M : ℝ) (Y : ℝ → ℝ) (r : ℝ) :
    caseThreeExtremalAnsatz M Y r = Real.exp (-r / 2) * r ^ (3 / 2 : ℝ) / (r - M) * Y r := by rfl

/-- True Case 3 ODE for `Y` induced by `GaugePhi1ODE` at `λ(r) = (1 - M / r)²`, `U = C₂`. -/
def ExtremalCaseThreeTrueYODE (M m k C₂ : ℝ) (Y : ℝ → ℝ) (r : ℝ) : Prop :=
  r * deriv (deriv Y) r + (1 - r) * deriv Y r +
    ((C₂ ^ 2 - 2 * C₂ * m + 1 / 4) * r + (2 * C₂ ^ 2 * M - 4 * C₂ * M * m - 1 / 2) - 1 / r -
      M * (-4 * C₂ ^ 2 * M ^ 2 + 8 * C₂ * M ^ 2 * m + 4 * k ^ 2 - 1) / (4 * (r - M) ^ 2) -
      (-12 * C₂ ^ 2 * M ^ 2 + 24 * C₂ * M ^ 2 * m + 4 * k ^ 2 - 4 * k - 3) / (4 * (r - M))) *
      Y r = 0
@[simp, grind =] theorem extremalCaseThreeTrueYODE_iff (M m k C₂ : ℝ) (Y : ℝ → ℝ) (r : ℝ) :
    ExtremalCaseThreeTrueYODE M m k C₂ Y r ↔ r * deriv (deriv Y) r + (1 - r) * deriv Y r +
      ((C₂ ^ 2 - 2 * C₂ * m + 1 / 4) * r + (2 * C₂ ^ 2 * M - 4 * C₂ * M * m - 1 / 2) - 1 / r -
        M * (-4 * C₂ ^ 2 * M ^ 2 + 8 * C₂ * M ^ 2 * m + 4 * k ^ 2 - 1) / (4 * (r - M) ^ 2) -
        (-12 * C₂ ^ 2 * M ^ 2 + 24 * C₂ * M ^ 2 * m + 4 * k ^ 2 - 4 * k - 3) / (4 * (r - M))) *
        Y r = 0 := by rfl

private lemma deriv_deriv_extremalLambda {M r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (extremalLambda M)) r = 2 * M * (3 * M - 2 * r) / r ^ 4 :=
  (((((hasDerivAt_id' r).sub_const M).const_mul (2 * M)).div (hasDerivAt_pow 3 r)
    (pow_ne_zero 3 hr)).congr_deriv (by field_simp [hr]; ring) |>.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_ne.mem_nhds hr) fun _ hs ↦ deriv_extremalLambda hs)).deriv

/-- Exact equivalence `GaugePhi1ODE ↔ ExtremalCaseThreeTrueYODE` for `0 < M < r`, `C₂ ≠ 0`,
`ContDiffAt ℝ 2 Y r`. -/
theorem extremal_z11_caseThree_iff {M m k C₂ r : ℝ} {Y : ℝ → ℝ}
    (hM : 0 < M) (hMr : M < r) (hC₂ : C₂ ≠ 0) (hY : ContDiffAt ℝ 2 Y r) :
    GaugePhi1ODE (extremalLambda M) (fun _ ↦ C₂) m k (caseThreeExtremalAnsatz M Y) r ↔
      ExtremalCaseThreeTrueYODE M m k C₂ Y r := by
  let A : ℝ → ℝ := fun s ↦ Real.exp (-s / 2) * s ^ (3 / 2 : ℝ) / (s - M)
  have hr := hM.trans hMr; have hrM0 : r - M ≠ 0 := (sub_pos.mpr hMr).ne'
  have hA : ∀ s > M, HasDerivAt A ((-1 / 2 + 3 / (2 * s) - 1 / (s - M)) * A s) s := fun s hsM ↦ by
    have hs := hM.trans hsM; have hsM0 : s - M ≠ 0 := (sub_pos.mpr hsM).ne'
    have he : HasDerivAt (fun t ↦ Real.exp (-t / 2)) (-1 / 2 * Real.exp (-s / 2)) s := by
      simpa [mul_comm] using (((hasDerivAt_id' s).neg).div_const 2).exp
    refine ((he.mul (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))).div
      ((hasDerivAt_id' s).sub_const M) hsM0).congr_deriv ?_
    dsimp only [A, Pi.mul_apply]; rw [Real.rpow_sub_one hs.ne']; field_simp [hs.ne', hsM0]
  have hc : HasDerivAt (fun s ↦ -1 / 2 + 3 / (2 * s) - 1 / (s - M))
      (-3 / (2 * r ^ 2) + 1 / (r - M) ^ 2) r :=
    (((hasDerivAt_const r (-1 / 2 : ℝ)).add ((hasDerivAt_const r (3 : ℝ)).div
      ((hasDerivAt_id' r).const_mul 2) (by positivity))).sub ((hasDerivAt_const r (1 : ℝ)).div
      ((hasDerivAt_id' r).sub_const M) hrM0)).congr_deriv (by field_simp [hr.ne', hrM0]; ring)
  have hA' : HasDerivAt (deriv A) ((-3 / (2 * r ^ 2) + 1 / (r - M) ^ 2 +
      (-1 / 2 + 3 / (2 * r) - 1 / (r - M)) ^ 2) * A r) r :=
    ((hc.mul (hA r hMr)).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hMr)
      fun _ hs ↦ (hA _ hs).deriv)).congr_deriv (by ring)
  obtain ⟨hP1, hP2⟩ := deriv2_mul_nhd (eventually_of_mem (isOpen_Ioi.mem_nhds hMr)
      fun _ hs ↦ (hA _ hs).differentiableAt) hA'.differentiableAt
    (hY.eventually_differentiableAt (by norm_num)) hY.differentiableAt_deriv_two
  have hlam_pos := extremalLambda_pos hr.ne' hMr.ne'
  change GaugePhi1ODE (extremalLambda M) (fun _ ↦ C₂) m k (fun s ↦ A s * Y s) r ↔ _
  rw [gaugePhi1ODE_def, extremalCaseThreeTrueYODE_iff]
  rw [and_iff_right hr.ne', and_iff_right hlam_pos, and_iff_right hC₂,
    hP1, hP2, (hA r hMr).deriv, hA'.deriv, sqrt_extremalLambda_of_le hr hMr.le,
    extremalLambda_apply, deriv_extremalLambda hr.ne', deriv_deriv_extremalLambda hr.ne',
    deriv_const', deriv_const]
  exact (Eq.to_iff (congrArg (· = 0) (by field_simp [hr.ne', hrM0]; ring))).trans
    (mul_eq_zero.trans (or_iff_right (show -(r - M) ^ 2 * A r / r ^ 3 ≠ 0 from div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hrM0)) (div_pos (mul_pos (Real.exp_pos _)
      (Real.rpow_pos_of_pos hr _)) (sub_pos.mpr hMr)).ne') (pow_ne_zero 3 hr.ne'))))

/-! ### 2. Repaired Printed `(z50)` ODE and Its Kummer / Laguerre Solutions -/

/-- Repaired printed `(z50)` radial ODE over `ℝ`. -/
def PrintedZ50ODE (M m C₂ : ℝ) (Y : ℝ → ℝ) (r : ℝ) : Prop :=
  r * deriv (deriv Y) r + (1 - r) * deriv Y r +
    (1 / 2 * (-1 + 4 * C₂ ^ 2 * m - 8 * C₂ * m * M) - 3 / (4 * r) +
      1 / 4 * (1 + 4 * C₂ ^ 2 - 8 * C₂ * m) * r) * Y r = 0
@[simp, grind =] theorem printedZ50ODE_iff (M m C₂ : ℝ) (Y : ℝ → ℝ) (r : ℝ) :
    PrintedZ50ODE M m C₂ Y r ↔ r * deriv (deriv Y) r + (1 - r) * deriv Y r +
      (1 / 2 * (-1 + 4 * C₂ ^ 2 * m - 8 * C₂ * m * M) - 3 / (4 * r) +
        1 / 4 * (1 + 4 * C₂ ^ 2 - 8 * C₂ * m) * r) * Y r = 0 := by rfl

/-- Complexified printed `(z50)` radial ODE for `Y : ℝ → ℂ`. -/
def PrintedZ50ODE_complex (M m C₂ : ℝ) (Y : ℝ → ℂ) (r : ℝ) : Prop :=
  (r : ℂ) * deriv (deriv Y) r + (1 - (r : ℂ)) * deriv Y r +
    (1 / 2 * (-1 + 4 * (C₂ : ℂ) ^ 2 * (m : ℂ) - 8 * (C₂ : ℂ) * (m : ℂ) * (M : ℂ)) -
      3 / (4 * (r : ℂ)) + 1 / 4 * (1 + 4 * (C₂ : ℂ) ^ 2 - 8 * (C₂ : ℂ) * (m : ℂ)) * (r : ℂ)) *
      Y r = 0
@[simp, grind =] theorem printedZ50ODE_complex_iff (M m C₂ : ℝ) (Y : ℝ → ℂ) (r : ℝ) :
    PrintedZ50ODE_complex M m C₂ Y r ↔ (r : ℂ) * deriv (deriv Y) r + (1 - (r : ℂ)) * deriv Y r +
      (1 / 2 * (-1 + 4 * (C₂ : ℂ) ^ 2 * (m : ℂ) - 8 * (C₂ : ℂ) * (m : ℂ) * (M : ℂ)) -
        3 / (4 * (r : ℂ)) + 1 / 4 * (1 + 4 * (C₂ : ℂ) ^ 2 - 8 * (C₂ : ℂ) * (m : ℂ)) *
        (r : ℂ)) * Y r = 0 := by rfl

private lemma sqrt3_add_one_nat_ne_zero (j : ℕ) : (1 + (Real.sqrt 3 : ℂ)) + (j : ℂ) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h
  simp at hre; linarith [Real.sqrt_nonneg 3, Nat.cast_nonneg (α := ℝ) j]

private lemma realParam_beta_spec {C₂ m : ℝ} (hC₂ : 0 < C₂) (hCm : C₂ < 2 * m) :
    let β_L : ℝ := -2 * Real.sqrt C₂ * Real.sqrt (2 * m - C₂)
    β_L ≠ 0 ∧ β_L ^ 2 = -4 * C₂ * (C₂ - 2 * m) := by
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hC₂).ne')
    (Real.sqrt_pos.mpr (sub_pos.mpr hCm)).ne', ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hC₂.le, Real.sq_sqrt (sub_pos.mpr hCm).le]; ring

private lemma printedZ50ODE_complex_of_kummer {M m C₂ r : ℝ} {β_L a : ℂ} {f : ℂ → ℂ}
    (hr : 0 < r) (hβ : β_L ≠ 0) (hβ2 : β_L ^ 2 = -4 * (C₂ : ℂ) * ((C₂ : ℂ) - 2 * (m : ℂ)))
    (ha : -(1 + (Real.sqrt 3 : ℂ)) / 2 +
      (2 * (C₂ : ℂ) ^ 2 * (m : ℂ) - 4 * (C₂ : ℂ) * (m : ℂ) * (M : ℂ)) / β_L = -a)
    (hf : ∀ z : ℂ, DifferentiableAt ℂ f z) (hf' : ∀ z : ℂ, DifferentiableAt ℂ (deriv f) z)
    (hode : (β_L * (r : ℂ)) * deriv (deriv f) (β_L * (r : ℂ)) +
      (2 * (Real.sqrt 3 / 2 : ℂ) + 1 - β_L * (r : ℂ)) * deriv f (β_L * (r : ℂ)) -
      a * f (β_L * (r : ℂ)) = 0) :
    PrintedZ50ODE_complex M m C₂ (fun s : ℝ ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
      Complex.exp ((1 - β_L) * (s : ℂ) / 2) * f (β_L * (s : ℂ))) r := by
  let A₀ : ℂ := 1 / 4 * (1 + 4 * (C₂ : ℂ) ^ 2 - 8 * (C₂ : ℂ) * (m : ℂ))
  let B₀ : ℂ := 1 / 2 * (-1 + 4 * (C₂ : ℂ) ^ 2 * (m : ℂ) - 8 * (C₂ : ℂ) * (m : ℂ) * (M : ℂ))
  rw [printedZ50ODE_complex_iff, show B₀ - 3 / (4 * (r : ℂ)) + A₀ * (r : ℂ) = A₀ * (r : ℂ) +
      B₀ + -(3 / 4 : ℂ) / (r : ℂ) by (field_simp [Complex.ofReal_ne_zero.mpr hr.ne']; ring),
    rpow_exp_kummerODE_lhs_complex (p := (Real.sqrt 3 / 2 : ℂ)) (β := β_L) (a := a)
      (A₀ := A₀) (B₀ := B₀) (C₀ := -(3 / 4 : ℂ)) hr hf hf' hode,
    show A₀ + (β_L ^ 2 - 1) / 4 = 0 by linear_combination hβ2 / 4,
    show B₀ + 1 / 2 + β_L * (a - (Real.sqrt 3 / 2 : ℂ) - 1 / 2) = 0 by
      dsimp only [B₀]; field_simp [hβ] at ha ⊢; linear_combination ha,
    show -(3 / 4 : ℂ) + (Real.sqrt 3 / 2 : ℂ) ^ 2 = 0 by
      rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num]; ring

/-- `Complex.kummerM` solution of `PrintedZ50ODE_complex` (`β_L ≠ 0`, `β_L² = -4 C₂ (C₂ - 2 m)`). -/
theorem printedZ50ODE_complex_kummerM_sol {M m C₂ r : ℝ} {β_L : ℂ} (hr : 0 < r) (hβ : β_L ≠ 0)
    (hβ2 : β_L ^ 2 = -4 * (C₂ : ℂ) * ((C₂ : ℂ) - 2 * (m : ℂ))) :
    let n_true : ℂ := -(1 + (Real.sqrt 3 : ℂ)) / 2 +
      (2 * (C₂ : ℂ) ^ 2 * (m : ℂ) - 4 * (C₂ : ℂ) * (m : ℂ) * (M : ℂ)) / β_L
    PrintedZ50ODE_complex M m C₂ (fun s : ℝ ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
      Complex.exp ((1 - β_L) * (s : ℂ) / 2) *
        Complex.kummerM (-n_true) (1 + (Real.sqrt 3 : ℂ)) (β_L * (s : ℂ))) r := by
  intro n_true; have han := Complex.analyticOnNhd_kummerM (-n_true) sqrt3_add_one_nat_ne_zero
  exact printedZ50ODE_complex_of_kummer
    (f := Complex.kummerM (-n_true) (1 + (Real.sqrt 3 : ℂ))) hr hβ hβ2 (neg_neg n_true).symm
    (fun z ↦ (han z trivial).differentiableAt) (fun z ↦ (han.deriv z trivial).differentiableAt)
    (by rw [show 2 * (Real.sqrt 3 / 2 : ℂ) + 1 = 1 + (Real.sqrt 3 : ℂ) by ring]
        exact Complex.kummerM_ode (-n_true) sqrt3_add_one_nat_ne_zero _)

/-- Imaginary `β_L = 2 i √C₂ √(C₂ - 2 m)` solution of `PrintedZ50ODE_complex`
(`0 < C₂`, `2 m < C₂`). -/
theorem printedZ50ODE_complex_kummerM_sol_imag {M m C₂ r : ℝ}
    (hr : 0 < r) (hC₂ : 0 < C₂) (hCm : 2 * m < C₂) :
    let β_L : ℂ := 2 * Complex.I * (Real.sqrt C₂ : ℂ) * (Real.sqrt (C₂ - 2 * m) : ℂ)
    let n_true : ℂ := -(1 + (Real.sqrt 3 : ℂ)) / 2 +
      (2 * (C₂ : ℂ) ^ 2 * (m : ℂ) - 4 * (C₂ : ℂ) * (m : ℂ) * (M : ℂ)) / β_L
    PrintedZ50ODE_complex M m C₂ (fun s : ℝ ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
      Complex.exp ((1 - β_L) * (s : ℂ) / 2) *
        Complex.kummerM (-n_true) (1 + (Real.sqrt 3 : ℂ)) (β_L * (s : ℂ))) r := by
  intro β_L n_true; refine printedZ50ODE_complex_kummerM_sol hr (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    hC₂).ne')) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hCm)).ne')) ?_
  dsimp only [β_L]; rw [mul_pow, mul_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt hC₂.le, ← Complex.ofReal_pow, Real.sq_sqrt (sub_pos.mpr hCm).le]; push_cast; ring

/-- Real `β_L = -2 √C₂ √(2 m - C₂)` solution of `PrintedZ50ODE_complex` (`0 < C₂ < 2 m`). -/
theorem printedZ50ODE_complex_kummerM_sol_realParam {M m C₂ r : ℝ}
    (hr : 0 < r) (hC₂ : 0 < C₂) (hCm : C₂ < 2 * m) :
    let β_L : ℝ := -2 * Real.sqrt C₂ * Real.sqrt (2 * m - C₂)
    let n_true : ℂ := -(1 + (Real.sqrt 3 : ℂ)) / 2 +
      (2 * (C₂ : ℂ) ^ 2 * (m : ℂ) - 4 * (C₂ : ℂ) * (m : ℂ) * (M : ℂ)) / (β_L : ℂ)
    PrintedZ50ODE_complex M m C₂ (fun s : ℝ ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
      Complex.exp ((1 - (β_L : ℂ)) * (s : ℂ) / 2) *
        Complex.kummerM (-n_true) (1 + (Real.sqrt 3 : ℂ)) ((β_L : ℂ) * (s : ℂ))) r :=
  let ⟨hβR, hβ2⟩ := realParam_beta_spec hC₂ hCm
  printedZ50ODE_complex_kummerM_sol hr (Complex.ofReal_ne_zero.mpr hβR) (by exact_mod_cast hβ2)

/-- Polynomial `genLaguerre ℂ (√3) N` solution of `PrintedZ50ODE_complex` at `n_true = N`. -/
theorem printedZ50ODE_complex_genLaguerre_sol {M m C₂ r : ℝ} {β_L : ℂ} {N : ℕ}
    (hr : 0 < r) (hβ : β_L ≠ 0) (hβ2 : β_L ^ 2 = -4 * (C₂ : ℂ) * ((C₂ : ℂ) - 2 * (m : ℂ)))
    (hn : -(1 + (Real.sqrt 3 : ℂ)) / 2 +
      (2 * (C₂ : ℂ) ^ 2 * (m : ℂ) - 4 * (C₂ : ℂ) * (m : ℂ) * (M : ℂ)) / β_L = (N : ℂ)) :
    PrintedZ50ODE_complex M m C₂ (fun s : ℝ ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
      Complex.exp ((1 - β_L) * (s : ℂ) / 2) *
        (genLaguerre ℂ (Real.sqrt 3 : ℂ) N).eval (β_L * (s : ℂ))) r := by
  obtain ⟨hf, hf', hode⟩ := genLaguerre_eval_kummer_ode (Real.sqrt 3 : ℂ) N (β_L * (r : ℂ))
  exact printedZ50ODE_complex_of_kummer (f := fun z ↦ (genLaguerre ℂ (Real.sqrt 3 : ℂ) N).eval z)
    (a := -(N : ℂ)) hr hβ hβ2 (by rw [hn, neg_neg]) hf hf'
    (by rw [show 2 * (Real.sqrt 3 / 2 : ℂ) + 1 = (Real.sqrt 3 : ℂ) + 1 by ring]; exact hode)

/-- Real `Polynomial.genLaguerre ℝ (Real.sqrt 3) N` solution of real `PrintedZ50ODE`. -/
theorem printedZ50ODE_genLaguerre_sol {M m C₂ β_L r : ℝ} {N : ℕ}
    (hr : 0 < r) (hβ : β_L ≠ 0) (hβ2 : β_L ^ 2 = -4 * C₂ * (C₂ - 2 * m))
    (hn : -(1 + Real.sqrt 3) / 2 + (2 * C₂ ^ 2 * m - 4 * C₂ * m * M) / β_L = (N : ℝ)) :
    PrintedZ50ODE M m C₂ (fun s : ℝ ↦ s ^ (Real.sqrt 3 / 2 : ℝ) *
      Real.exp ((1 - β_L) * s / 2) * (genLaguerre ℝ (Real.sqrt 3) N).eval (β_L * s)) r := by
  obtain ⟨hf, hf', hode⟩ := genLaguerre_eval_kummer_ode (Real.sqrt 3) N (β_L * r)
  let A₀ := 1 / 4 * (1 + 4 * C₂ ^ 2 - 8 * C₂ * m)
  let B₀ := 1 / 2 * (-1 + 4 * C₂ ^ 2 * m - 8 * C₂ * m * M)
  rw [printedZ50ODE_iff, show B₀ - 3 / (4 * r) + A₀ * r = A₀ * r + B₀ + -(3 / 4 : ℝ) / r by
      (field_simp [hr.ne']; ring), rpow_exp_kummerODE_lhs_real (p := Real.sqrt 3 / 2) (β := β_L)
      (a := -(N : ℝ)) (A₀ := A₀) (B₀ := B₀) (C₀ := -(3 / 4 : ℝ)) hr hf hf'
      (by rw [show 2 * (Real.sqrt 3 / 2) + 1 = Real.sqrt 3 + 1 by ring]; exact hode),
    show A₀ + (β_L ^ 2 - 1) / 4 = 0 by linear_combination hβ2 / 4,
    show B₀ + 1 / 2 + β_L * (-(N : ℝ) - Real.sqrt 3 / 2 - 1 / 2) = 0 by
      dsimp only [B₀]; field_simp [hβ] at hn ⊢; linarith,
    show -(3 / 4 : ℝ) + (Real.sqrt 3 / 2) ^ 2 = 0 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]; ring

/-- Real `genLaguerre ℝ (√3) N` solution of `PrintedZ50ODE` for `0 < C₂ < 2 m`. -/
theorem printedZ50ODE_genLaguerre_sol_realParam {M m C₂ r : ℝ} {N : ℕ}
    (hr : 0 < r) (hC₂ : 0 < C₂) (hCm : C₂ < 2 * m)
    (hn : -(1 + Real.sqrt 3) / 2 +
      (2 * C₂ ^ 2 * m - 4 * C₂ * m * M) / (-2 * Real.sqrt C₂ * Real.sqrt (2 * m - C₂)) = (N : ℝ)) :
    let β_L : ℝ := -2 * Real.sqrt C₂ * Real.sqrt (2 * m - C₂)
    PrintedZ50ODE M m C₂ (fun s : ℝ ↦ s ^ (Real.sqrt 3 / 2 : ℝ) *
      Real.exp ((1 - β_L) * s / 2) * (genLaguerre ℝ (Real.sqrt 3) N).eval (β_L * s)) r :=
  let ⟨hβ, hβ2⟩ := realParam_beta_spec hC₂ hCm; printedZ50ODE_genLaguerre_sol hr hβ hβ2 hn

/-! ### 3. True `(z11)` Pole-Cancellation Locus (`k = 0`, `C₂² - 2 C₂ m = -1 / (4 M²)`) -/

/-- Complexified pole-free true `(z11)` ODE for `Y : ℝ → ℂ`. -/
def ExtremalCaseThreePoleFreeYODE_complex (M : ℝ) (Y : ℝ → ℂ) (r : ℝ) : Prop :=
  (r : ℂ) * deriv (deriv Y) r + (1 - (r : ℂ)) * deriv Y r +
    ((1 / 4 - 1 / (4 * (M : ℂ) ^ 2)) * (r : ℂ) + (-1 / (2 * (M : ℂ)) - 1 / 2) - 1 / (r : ℂ)) *
      Y r = 0
@[simp, grind =] theorem extremalCaseThreePoleFreeYODE_complex_iff (M : ℝ) (Y : ℝ → ℂ) (r : ℝ) :
    ExtremalCaseThreePoleFreeYODE_complex M Y r ↔ (r : ℂ) * deriv (deriv Y) r +
      (1 - (r : ℂ)) * deriv Y r + ((1 / 4 - 1 / (4 * (M : ℂ) ^ 2)) * (r : ℂ) +
      (-1 / (2 * (M : ℂ)) - 1 / 2) - 1 / (r : ℂ)) * Y r = 0 := by rfl

/-- At `k = 0` and `C₂² - 2 C₂ m = -1 / (4 M²)`, both `(r - M)⁻²` and `(r - M)⁻¹` coefficients in
`ExtremalCaseThreeTrueYODE` vanish identically, leaving the pole-free confluent ODE. -/
theorem extremalCaseThree_poles_vanish {M m k C₂ r : ℝ} {Y : ℝ → ℝ}
    (hM : M ≠ 0) (hk : k = 0) (hC : C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2)) :
    (-4 * C₂ ^ 2 * M ^ 2 + 8 * C₂ * M ^ 2 * m + 4 * k ^ 2 - 1 = 0) ∧
      (-12 * C₂ ^ 2 * M ^ 2 + 24 * C₂ * M ^ 2 * m + 4 * k ^ 2 - 4 * k - 3 = 0) ∧
      (ExtremalCaseThreeTrueYODE M m k C₂ Y r ↔
        r * deriv (deriv Y) r + (1 - r) * deriv Y r +
          ((1 / 4 - 1 / (4 * M ^ 2)) * r + (-1 / (2 * M) - 1 / 2) - 1 / r) * Y r = 0) := by
  have hC' : 4 * M ^ 2 * C₂ ^ 2 - 8 * M ^ 2 * C₂ * m + 1 = 0 := by field_simp [hM] at hC; linarith
  have h1 : -4 * C₂ ^ 2 * M ^ 2 + 8 * C₂ * M ^ 2 * m + 4 * k ^ 2 - 1 = 0 := by rw [hk]; linarith
  have h2 : -12 * C₂ ^ 2 * M ^ 2 + 24 * C₂ * M ^ 2 * m + 4 * k ^ 2 - 4 * k - 3 = 0 := by
    rw [hk]; linarith
  refine ⟨h1, h2, ?_⟩
  rw [extremalCaseThreeTrueYODE_iff, h1, h2, mul_zero, zero_div, zero_div, sub_zero, sub_zero,
    show C₂ ^ 2 - 2 * C₂ * m + 1 / 4 = 1 / 4 - 1 / (4 * M ^ 2) by linear_combination hC,
    show 2 * C₂ ^ 2 * M - 4 * C₂ * M * m - 1 / 2 = -1 / (2 * M) - 1 / 2 by
      field_simp [hM]; linarith]

private lemma poleFree_genLaguerre_lhs {M pL bL r : ℝ} {N : ℕ} (hr : 0 < r) :
    r * deriv (deriv (fun s ↦ s ^ pL * Real.exp ((1 - bL) * s / 2) *
        (genLaguerre ℝ (2 * pL) N).eval (bL * s))) r +
      (1 - r) * deriv (fun s ↦ s ^ pL * Real.exp ((1 - bL) * s / 2) *
        (genLaguerre ℝ (2 * pL) N).eval (bL * s)) r +
      ((1 / 4 - 1 / (4 * M ^ 2)) * r + (-1 / (2 * M) - 1 / 2) - 1 / r) *
        (r ^ pL * Real.exp ((1 - bL) * r / 2) * (genLaguerre ℝ (2 * pL) N).eval (bL * r)) =
      r ^ pL * Real.exp ((1 - bL) * r / 2) *
        (((bL ^ 2 - 1 / M ^ 2) / 4 * r + (-1 / (2 * M) - bL * ((N : ℝ) + pL + 1 / 2)) +
          (pL ^ 2 - 1) / r) * (genLaguerre ℝ (2 * pL) N).eval (bL * r)) := by
  obtain ⟨hf, hf', hode⟩ := genLaguerre_eval_kummer_ode (2 * pL) N (bL * r)
  rw [sub_eq_add_neg _ (1 / r), ← neg_div, rpow_exp_kummerODE_lhs_real (p := pL) (β := bL)
    (a := -(N : ℝ)) (A₀ := 1 / 4 - 1 / (4 * M ^ 2)) (B₀ := -1 / (2 * M) - 1 / 2) (C₀ := -1) hr
    hf hf' hode]; ring

/-- Compatible `genLaguerre ℝ (2 * pL) N` solution on the true `(z11)` pole-cancellation locus. -/
theorem extremalCaseThree_poleFree_genLaguerre_sol {M m C₂ pL bL r : ℝ} {N : ℕ}
    (hM : 0 < M) (hMr : M < r) (hC : C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2))
    (hp : pL ^ 2 = 1) (hb : bL ^ 2 = 1 / M ^ 2)
    (hcomp : bL * ((N : ℝ) + pL + 1 / 2) = -1 / (2 * M)) :
    ExtremalCaseThreeTrueYODE M m 0 C₂ (fun s : ℝ ↦
      s ^ pL * Real.exp ((1 - bL) * s / 2) * (genLaguerre ℝ (2 * pL) N).eval (bL * s)) r := by
  rw [(extremalCaseThree_poles_vanish hM.ne' rfl hC).2.2,
    poleFree_genLaguerre_lhs (M := M) (hM.trans hMr), hp, hb, hcomp]; ring

/-- Complete classification: for `0 < M`, `C₂² - 2 C₂ m = -1 / (4 M²)`, and `bL ≠ 0`, a
`genLaguerre ℝ (2 * pL) N` ansatz solves `ExtremalCaseThreeTrueYODE` for all `r > M` iff
`(pL = -1 ∧ bL = 1 / M ∧ N = 0)` or `(pL = -1 ∧ bL = -1 / M ∧ N = 1)`. -/
theorem extremalCaseThree_poleFree_genLaguerre_iff {M m C₂ pL bL : ℝ} {N : ℕ}
    (hM : 0 < M) (hC : C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2)) (hb0 : bL ≠ 0) :
    (∀ r : ℝ, M < r → ExtremalCaseThreeTrueYODE M m 0 C₂ (fun s : ℝ ↦
        s ^ pL * Real.exp ((1 - bL) * s / 2) * (genLaguerre ℝ (2 * pL) N).eval (bL * s)) r) ↔
      ((pL = -1 ∧ bL = 1 / M ∧ N = 0) ∨ (pL = -1 ∧ bL = -1 / M ∧ N = 1)) := by
  constructor
  · intro hall
    let Q : ℝ[X] := C ((bL ^ 2 - 1 / M ^ 2) / 4) * X ^ 2 +
      C (-1 / (2 * M) - bL * ((N : ℝ) + pL + 1 / 2)) * X + C (pL ^ 2 - 1)
    let P : ℝ[X] := (genLaguerre ℝ (2 * pL) N).comp (C bL * X)
    have hPne : P ≠ 0 := fun h0 ↦ genLaguerre_ne_zero ℝ (2 * pL) N <| by
      simpa [P, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hb0] using (by rw [h0, zero_comp] : P.comp (C bL⁻¹ * X) = 0)
    have hQP : Q * P = 0 := by
      by_contra hne
      have hsub : (Finset.range ((Q * P).natDegree + 1)).image (fun i : ℕ ↦ M + (i : ℝ) + 1) ⊆
          (Q * P).roots.toFinset := fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        let r : ℝ := M + (i : ℝ) + 1
        have hr0 : 0 < r := by dsimp [r]; linarith [hM, Nat.cast_nonneg (α := ℝ) i]
        have hode := (extremalCaseThree_poles_vanish hM.ne' rfl hC).2.2.mp
          (hall r (by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) i]))
        rw [poleFree_genLaguerre_lhs hr0] at hode
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_mul,
          show Q.eval r * P.eval r = r * (((bL ^ 2 - 1 / M ^ 2) / 4 * r + (-1 / (2 * M) -
            bL * ((N : ℝ) + pL + 1 / 2)) + (pL ^ 2 - 1) / r) *
            (genLaguerre ℝ (2 * pL) N).eval (bL * r)) by simp [Q, P]; field_simp [hr0.ne'],
          (mul_eq_zero.mp hode).resolve_left
            (mul_pos (Real.rpow_pos_of_pos hr0 pL) (Real.exp_pos _)).ne', mul_zero]
      have hcard := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        Finset.card_range] at hcard; linarith [card_roots' (Q * P)]
    have hcoeff (j : ℕ) := congrArg (·.coeff j) ((mul_eq_zero.mp hQP).resolve_right hPne)
    simp only [Q, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at hcoeff
    have hc2 : (bL ^ 2 - 1 / M ^ 2) / 4 = 0 := by simpa using hcoeff 2
    have hc1 : -1 / (2 * M) - bL * ((N : ℝ) + pL + 1 / 2) = 0 := by simpa using hcoeff 1
    have hc0 : pL ^ 2 - 1 = 0 := by simpa using hcoeff 0
    rcases mul_eq_zero.mp (show (pL - 1) * (pL + 1) = 0 by linear_combination hc0) with hp | hp <;>
      rcases mul_eq_zero.mp (show (bL - 1 / M) * (bL + 1 / M) = 0 by linear_combination 4 * hc2)
        with hb | hb <;>
      simp only [sub_eq_zero, add_eq_zero_iff_eq_neg] at hp hb <;> subst hp hb <;>
      (field_simp [hM.ne'] at hc1; simp only [mul_zero] at hc1)
    · exact absurd (show (N : ℝ) + 2 = 0 by linarith) (by positivity)
    · exact absurd (show (N : ℝ) + 1 = 0 by linarith) (by positivity)
    · exact Or.inl ⟨rfl, rfl, Nat.cast_eq_zero.mp (show (N : ℝ) = 0 by linarith)⟩
    · exact Or.inr ⟨rfl, by ring, Nat.cast_eq_one.mp (show (N : ℝ) = 1 by linarith)⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) r hMr <;>
      exact extremalCaseThree_poleFree_genLaguerre_sol hM hMr hC (by norm_num) (by ring)
        (by field_simp [hM.ne']; ring)

private lemma poleFree_linLaguerre_lift {M m C₂ bL r a₀ b₀ : ℝ} {N : ℕ} {Y φbar₁ : ℝ → ℝ}
    (hM : 0 < M) (hMr : M < r) (hC₂ : C₂ ≠ 0) (hC : C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2))
    (hb : bL ^ 2 = 1 / M ^ 2) (hcomp : bL * ((N : ℝ) + (-1 : ℝ) + 1 / 2) = -1 / (2 * M))
    (hY : ∀ s : ℝ, Y s = s ^ (-1 : ℝ) * Real.exp ((1 - bL) * s / 2) *
      (genLaguerre ℝ (-2) N).eval (bL * s))
    (heval : ∀ s : ℝ, (genLaguerre ℝ (-2) N).eval (bL * s) = a₀ + b₀ * s)
    (hmatch : ∀ s > M, φbar₁ s = caseThreeExtremalAnsatz M Y s) :
    ExtremalCaseThreeTrueYODE M m 0 C₂ Y r ∧ (∀ s > M, φbar₁ s = caseThreeExtremalAnsatz M Y s) ∧
      GaugePhi1ODE (extremalLambda M) (fun _ ↦ C₂) m 0 φbar₁ r := by
  have hY_ode : ExtremalCaseThreeTrueYODE M m 0 C₂ Y r := by
    simpa [show Y = fun s ↦ s ^ (-1 : ℝ) * Real.exp ((1 - bL) * s / 2) *
        (genLaguerre ℝ (-2) N).eval (bL * s) from funext hY,
      show (2 : ℝ) * (-1 : ℝ) = -2 by norm_num] using
      extremalCaseThree_poleFree_genLaguerre_sol hM hMr hC (by norm_num) hb hcomp
  have hY_c2 : ContDiffAt ℝ 2 Y r := (show Y = fun s ↦ s ^ (-1 : ℝ) *
      Real.exp ((1 - bL) * s / 2) * (a₀ + b₀ * s) from funext fun s ↦ by simp [hY, heval]) ▸
    (((contDiffAt_id.rpow contDiffAt_const (hM.trans hMr).ne').mul
      (((contDiffAt_const.mul contDiffAt_id).div_const 2).exp)).mul
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))
  have hev : φbar₁ =ᶠ[𝓝 r] caseThreeExtremalAnsatz M Y :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hMr) hmatch
  have hga := (extremal_z11_caseThree_iff hM hMr hC₂ hY_c2).mpr hY_ode
  rw [gaugePhi1ODE_def] at hga
  rcases hga with ⟨h1, h2, h3, h4⟩
  refine ⟨hY_ode, hmatch, ?_⟩
  rw [gaugePhi1ODE_def]
  exact ⟨h1, h2, h3, by rwa [hev.deriv.deriv_eq, hev.deriv.eq_of_nhds, hev.eq_of_nhds]⟩

/-- Explicit decaying `N = 0` Laguerre branch on the true `(z11)` pole-cancellation locus:
`φ̄₁(r) = r^(1/2) exp(-r / (2 M)) / (r - M)` solves `GaugePhi1ODE` for `0 < M < r`. -/
theorem extremalCaseThree_poleFree_decaying_sol {M m C₂ r : ℝ}
    (hM : 0 < M) (hMr : M < r) (hC₂ : C₂ ≠ 0) (hC : C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2)) :
    let Y : ℝ → ℝ := fun s ↦
      s ^ (-1 : ℝ) * Real.exp ((1 - 1 / M) * s / 2) * (genLaguerre ℝ (-2) 0).eval (s / M)
    let φbar₁ : ℝ → ℝ := fun s ↦ s ^ (1 / 2 : ℝ) * Real.exp (-s / (2 * M)) / (s - M)
    ExtremalCaseThreeTrueYODE M m 0 C₂ Y r ∧ (∀ s > M, φbar₁ s = caseThreeExtremalAnsatz M Y s) ∧
      GaugePhi1ODE (extremalLambda M) (fun _ ↦ C₂) m 0 φbar₁ r :=
  poleFree_linLaguerre_lift (a₀ := 1) (b₀ := 0) (bL := 1 / M) (N := 0) hM hMr hC₂ hC (by ring)
    (by field_simp [hM.ne']; ring) (fun _ ↦ by simp) (fun _ ↦ by simp [genLaguerre_zero])
    fun s hsM ↦ by
      rw [caseThreeExtremalAnsatz_apply, genLaguerre_zero, eval_one, mul_one,
        show (1 / 2 : ℝ) = 3 / 2 + (-1 : ℝ) by norm_num, Real.rpow_add (hM.trans hsM),
        show Real.exp (-s / (2 * M)) = Real.exp (-s / 2) * Real.exp ((1 - 1 / M) * s / 2) by
          rw [← Real.exp_add]; congr 1; ring]; field_simp [(sub_pos.mpr hsM).ne']

/-- Explicit regular `N = 1` Laguerre branch on the true `(z11)` pole-cancellation locus:
`φ̄₁(r) = r^(1/2) exp(r / (2 M)) / M` solves `GaugePhi1ODE` for `0 < M < r`. -/
theorem extremalCaseThree_poleFree_regular_sol {M m C₂ r : ℝ}
    (hM : 0 < M) (hMr : M < r) (hC₂ : C₂ ≠ 0) (hC : C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2)) :
    let Y : ℝ → ℝ := fun s ↦
      s ^ (-1 : ℝ) * Real.exp ((1 + 1 / M) * s / 2) * (genLaguerre ℝ (-2) 1).eval (-s / M)
    let φbar₁ : ℝ → ℝ := fun s ↦ s ^ (1 / 2 : ℝ) * Real.exp (s / (2 * M)) / M
    ExtremalCaseThreeTrueYODE M m 0 C₂ Y r ∧ (∀ s > M, φbar₁ s = caseThreeExtremalAnsatz M Y s) ∧
      GaugePhi1ODE (extremalLambda M) (fun _ ↦ C₂) m 0 φbar₁ r :=
  poleFree_linLaguerre_lift (a₀ := -1) (b₀ := 1 / M) (bL := -1 / M) (N := 1) hM hMr hC₂ hC
    (by ring) (by field_simp [hM.ne']; ring)
    (fun s ↦ by rw [show 1 - -1 / M = 1 + 1 / M by ring, show -1 / M * s = -s / M by ring])
    (fun _ ↦ by simp [genLaguerre_one]; ring) fun s hsM ↦ by
      rw [caseThreeExtremalAnsatz_apply, genLaguerre_one, eval_sub, eval_C, eval_X,
        show (1 / 2 : ℝ) = 3 / 2 + (-1 : ℝ) by norm_num, Real.rpow_add (hM.trans hsM),
        show Real.exp (s / (2 * M)) = Real.exp (-s / 2) * Real.exp ((1 + 1 / M) * s / 2) by
          rw [← Real.exp_add]; congr 1; ring]; field_simp [hM.ne', (sub_pos.mpr hsM).ne']; ring

/-- Non-polynomial `Complex.kummerM 2 3 ((r : ℂ) / M)` solution of the complexified pole-free
true `(z11)` ODE (`0 < M`, `0 < r`). -/
theorem extremalCaseThree_poleFree_complex_kummerM_sol {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    ExtremalCaseThreePoleFreeYODE_complex M (fun s : ℝ ↦ (s : ℂ) *
      Complex.exp ((1 - 1 / (M : ℂ)) * (s : ℂ) / 2) * Complex.kummerM 2 3 ((s : ℂ) / (M : ℂ)))
      r := by
  have hb3 : ∀ n : ℕ, (3 : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast (by positivity : 3 + n ≠ 0)
  have han := Complex.analyticOnNhd_kummerM 2 hb3
  rw [extremalCaseThreePoleFreeYODE_complex_iff, sub_eq_add_neg _ (1 / (r : ℂ)), ← neg_div]
  have hlhs := rpow_exp_kummerODE_lhs_complex (p := (1 : ℂ)) (β := 1 / (M : ℂ)) (a := (2 : ℂ))
    (A₀ := 1 / 4 - 1 / (4 * (M : ℂ) ^ 2)) (B₀ := -1 / (2 * (M : ℂ)) - 1 / 2) (C₀ := -1) hr
    (fun z ↦ (han z trivial).differentiableAt) (fun z ↦ (han.deriv z trivial).differentiableAt)
    (by rw [show 2 * (1 : ℂ) + 1 = 3 by norm_num]; exact Complex.kummerM_ode 2 hb3 _)
  simp_rw [Complex.cpow_one, one_div_mul_eq_div] at hlhs
  rw [hlhs]; field_simp [Complex.ofReal_ne_zero.mpr hM.ne', Complex.ofReal_ne_zero.mpr hr.ne']; ring

/-- Non-polynomial `Real.kummerM 2 3 (r / M)` solution of the real pole-free true `(z11)` ODE and
`GaugePhi1ODE` for `0 < M < r`. -/
theorem extremalCaseThree_poleFree_real_kummerM_sol {M m C₂ r : ℝ}
    (hM : 0 < M) (hMr : M < r) (hC₂ : C₂ ≠ 0) (hC : C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2)) :
    let Y : ℝ → ℝ := fun s ↦ s * Real.exp ((1 - 1 / M) * s / 2) * Real.kummerM 2 3 (s / M)
    ExtremalCaseThreeTrueYODE M m 0 C₂ Y r ∧
      GaugePhi1ODE (extremalLambda M) (fun _ ↦ C₂) m 0 (caseThreeExtremalAnsatz M Y) r := by
  intro Y; have hb3 : ∀ n : ℕ, (3 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hr := hM.trans hMr
  have hsm : ContDiff ℝ 2 (Real.kummerM 2 3) := (Real.contDiff_kummerM 2 hb3).of_le (by simp)
  have hlhs := rpow_exp_kummerODE_lhs_real (p := 1) (β := 1 / M) (a := 2)
    (A₀ := 1 / 4 - 1 / (4 * M ^ 2)) (B₀ := -1 / (2 * M) - 1 / 2) (C₀ := -1) hr
    (hsm.differentiable (by norm_num)) (fun _ ↦ hsm.contDiffAt.differentiableAt_deriv_two)
    (by rw [show 2 * (1 : ℝ) + 1 = 3 by norm_num]; exact Real.kummerM_ode 2 hb3 _)
  simp_rw [Real.rpow_one, one_div_mul_eq_div] at hlhs
  have hY_ode : ExtremalCaseThreeTrueYODE M m 0 C₂ Y r := by
    rw [(extremalCaseThree_poles_vanish hM.ne' rfl hC).2.2, sub_eq_add_neg _ (1 / r), ← neg_div,
      hlhs]; field_simp [hM.ne', hr.ne']; ring
  exact ⟨hY_ode, (extremal_z11_caseThree_iff hM hMr hC₂ ((contDiffAt_id.mul
    (((contDiffAt_const.mul contDiffAt_id).div_const 2).exp)).mul
    (hsm.contDiffAt.comp r (contDiffAt_id.div_const M)))).mpr hY_ode⟩

/-! ### 4. Repaired `(C2)`, Repaired `(ff)`, and Non-Vacuity Witness -/

/-- Repaired `(C2)`: for `C₃² ≤ m²`, `C₂ (C₂ - 2 m) = -C₃² ↔ C₂ = (2 m ± √(4 m² - 4 C₃²)) / 2`. -/
theorem extremal_repaired_C2_iff {C₂ m C₃ : ℝ} (hdisc : C₃ ^ 2 ≤ m ^ 2) :
    C₂ * (C₂ - 2 * m) = -C₃ ^ 2 ↔
      C₂ = (2 * m + Real.sqrt (4 * m ^ 2 - 4 * C₃ ^ 2)) / 2 ∨
        C₂ = (2 * m - Real.sqrt (4 * m ^ 2 - 4 * C₃ ^ 2)) / 2 := by
  have hfac : (2 * C₂ - 2 * m - Real.sqrt (4 * m ^ 2 - 4 * C₃ ^ 2)) * (2 * C₂ - 2 * m +
      Real.sqrt (4 * m ^ 2 - 4 * C₃ ^ 2)) = 4 * (C₂ * (C₂ - 2 * m) + C₃ ^ 2) := by
    linear_combination -(Real.sq_sqrt (show 0 ≤ 4 * m ^ 2 - 4 * C₃ ^ 2 by linarith))
  exact ⟨fun h ↦ (mul_eq_zero.mp (by rw [hfac, h]; ring)).imp (fun _ ↦ by linarith)
    (fun _ ↦ by linarith), fun h ↦ by rcases h with rfl | rfl <;> linarith⟩

/-- Printed `(C2)` (`√(C₃² + 4 m²)`) fails `C₂ (C₂ - 2 m) = -C₃²` whenever `C₃ ≠ 0`. -/
theorem extremal_printed_C2_fails {C₂ m C₃ : ℝ} (hC₃ : C₃ ≠ 0)
    (h : C₂ = (2 * m + Real.sqrt (C₃ ^ 2 + 4 * m ^ 2)) / 2 ∨
      C₂ = (2 * m - Real.sqrt (C₃ ^ 2 + 4 * m ^ 2)) / 2) :
    C₂ * (C₂ - 2 * m) ≠ -C₃ ^ 2 := by
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ C₃ ^ 2 + 4 * m ^ 2)
  intro hbad; exact hC₃ (sq_eq_zero_iff.mp (by rcases h with rfl | rfl <;> linarith))

/-- Repaired Case 3 electrostatic potential `(ff)`: `φ(r) = ((C₂ - m) (1 - M / r) - E) / e`. -/
def extremalCaseThreePhiRepaired (C₂ E e m M r : ℝ) : ℝ := ((C₂ - m) * (1 - M / r) - E) / e
theorem extremalCaseThreePhiRepaired_def (C₂ E e m M : ℝ) :
    extremalCaseThreePhiRepaired C₂ E e m M = fun r ↦ ((C₂ - m) * (1 - M / r) - E) / e := by rfl
@[simp, grind =] theorem extremalCaseThreePhiRepaired_apply (C₂ E e m M r : ℝ) :
    extremalCaseThreePhiRepaired C₂ E e m M r = ((C₂ - m) * (1 - M / r) - E) / e := by rfl

/-- Repaired `(ff)` gives `diracU = C₂` outside the extremal horizon (`0 < r`, `M < r`, `e ≠ 0`). -/
theorem diracU_extremalCaseThreePhiRepaired {C₂ E e m M r : ℝ}
    (hr : 0 < r) (hMr : M < r) (he : e ≠ 0) :
    diracU E e m (extremalCaseThreePhiRepaired C₂ E e m M) (extremalLambda M) r = C₂ := by
  rw [diracU_apply, extremalCaseThreePhiRepaired_apply, sqrt_extremalLambda_of_le hr hMr.le]
  field_simp [he, sub_ne_zero.mpr ((div_lt_one hr).mpr hMr).ne']; ring

/-- Printed `(ff)` gives `diracU = 2 m` outside the horizon (failing `= C₂` unless `C₂ = 2 m`). -/
theorem diracU_extremalCaseThreePhiPrinted {E e m M r : ℝ}
    (hr : 0 < r) (hMr : M < r) (he : e ≠ 0) :
    diracU E e m (fun s ↦ (m * (1 - M / s) - E) / e) (extremalLambda M) r = 2 * m := by
  rw [diracU_apply, sqrt_extremalLambda_of_le hr hMr.le]
  field_simp [he, sub_ne_zero.mpr ((div_lt_one hr).mpr hMr).ne']; ring

private lemma radialPhi1ODE_congr {lam U₁ U₂ φ₁ φ₂ : ℝ → ℝ} {m k r : ℝ}
    (hU : U₁ =ᶠ[𝓝 r] U₂) (hφ : φ₁ =ᶠ[𝓝 r] φ₂) :
    RadialPhi1ODE lam U₁ m k φ₁ r ↔ RadialPhi1ODE lam U₂ m k φ₂ r := by
  rw [radialPhi1ODE_def, radialPhi1ODE_def, hU.eq_of_nhds, hU.deriv_eq,
    hφ.eq_of_nhds, hφ.deriv_eq, hφ.deriv.deriv_eq]

private lemma radialPhi1ODE_constU_iff_repairedPhi {M m k C₂ E e r : ℝ} {ψ : ℝ → ℝ}
    (hM : 0 < M) (hMr : M < r) (he : e ≠ 0) :
    RadialPhi1ODE (extremalLambda M) (fun _ ↦ C₂) m k ψ r ↔
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (extremalCaseThreePhiRepaired C₂ E e m M) (extremalLambda M)) m k ψ r :=
  radialPhi1ODE_congr (eventually_of_mem (isOpen_Ioi.mem_nhds hMr) fun _ hsM ↦
    (diracU_extremalCaseThreePhiRepaired (hM.trans hsM) hsM he).symm) EventuallyEq.rfl

private lemma gaugePhi1ODE_constU_iff_radialPhi1ODE_repairedPhi
    {M m k C₂ E e r : ℝ} {φbar₁ φ₁ : ℝ → ℝ}
    (hM : 0 < M) (hMr : M < r) (hC₂ : C₂ ≠ 0) (he : e ≠ 0)
    (hφbar : ContDiffAt ℝ 2 φbar₁ r) (hmatch : ∀ s > M, φ₁ s = Real.sqrt (1 - M / s) * φbar₁ s) :
    GaugePhi1ODE (extremalLambda M) (fun _ ↦ C₂) m k φbar₁ r ↔
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (extremalCaseThreePhiRepaired C₂ E e m M) (extremalLambda M)) m k φ₁ r := by
  have hr := hM.trans hMr
  have h1Mr : 0 < 1 - M / r := sub_pos.mpr ((div_lt_one hr).mpr hMr)
  have hA_nhd : ∀ᶠ s in 𝓝 r, HasDerivAt (fun t ↦ Real.sqrt (1 - M / t))
      (muGauge (extremalLambda M) (fun _ ↦ C₂) s * Real.sqrt (1 - M / s)) s := by
    filter_upwards [isOpen_Ioi.mem_nhds hMr] with s hsM
    have hs := hM.trans hsM
    have h1Ms : 0 < 1 - M / s := sub_pos.mpr ((div_lt_one hs).mpr hsM)
    have hsq_pos := Real.sqrt_pos.mpr h1Ms
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - M / t) (M / s ^ 2) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub
        ((hasDerivAt_const s M).div (hasDerivAt_id' s) hs.ne')).congr_deriv (by ring))
    refine (hd1.sqrt h1Ms.ne').congr_deriv ?_
    rw [muGauge_apply, deriv_const, extremalLambda_apply, deriv_extremalLambda hs.ne']
    calc (M / s ^ 2) / (2 * Real.sqrt (1 - M / s))
        = (M / s ^ 2) * Real.sqrt (1 - M / s) / (2 * Real.sqrt (1 - M / s) ^ 2) := by
          field_simp [hsq_pos.ne']
      _ = (M / s ^ 2) * Real.sqrt (1 - M / s) / (2 * (1 - M / s)) := by
          rw [Real.sq_sqrt h1Ms.le]
      _ = (2 * (1 - M / s) ^ 2 * 0 + C₂ * (2 * M * (s - M) / s ^ 3)) /
            (4 * C₂ * (1 - M / s) ^ 2) * Real.sqrt (1 - M / s) := by
          field_simp [hs.ne', hC₂, h1Ms.ne']; ring
  have hconst := gaugePhi1ODE_iff_radialPhi1ODE (m := m) (k := k) hr.ne'
    (extremalLambda_pos hr.ne' hMr.ne') hC₂ (Real.sqrt_pos.mpr h1Mr).ne'
    (contDiffAt_extremalLambda hr.ne') contDiffAt_const hφbar hA_nhd
  have hφ_ev : (fun s ↦ Real.sqrt (1 - M / s) * φbar₁ s) =ᶠ[𝓝 r] φ₁ :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hMr) fun s hsM ↦ (hmatch s hsM).symm
  exact hconst.trans ((radialPhi1ODE_constU_iff_repairedPhi hM hMr he).trans
    (radialPhi1ODE_congr EventuallyEq.rfl hφ_ev))

/-- Explicit decaying `N = 0` Laguerre branch on the true `(z11)` pole-cancellation locus lifted
to ungauged `RadialPhi1ODE` with repaired `(ff)`: `φ₁(r) = exp(-r / (2 M)) / √(r - M)` solves
`RadialPhi1ODE` for `0 < M < r`. -/
theorem extremalCaseThree_poleFree_decaying_radialPhi1ODE {M m C₂ E e r : ℝ}
    (hM : 0 < M) (hMr : M < r) (hC₂ : C₂ ≠ 0) (he : e ≠ 0)
    (hC : C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2)) :
    RadialPhi1ODE (extremalLambda M)
      (diracU E e m (extremalCaseThreePhiRepaired C₂ E e m M) (extremalLambda M)) m 0
      (fun s ↦ Real.exp (-s / (2 * M)) / Real.sqrt (s - M)) r := by
  have hr := hM.trans hMr
  have hga := (extremalCaseThree_poleFree_decaying_sol hM hMr hC₂ hC).2.2
  have hφbar : ContDiffAt ℝ 2 (fun s ↦ s ^ (1 / 2 : ℝ) * Real.exp (-s / (2 * M)) / (s - M)) r :=
    ((contDiffAt_id.rpow contDiffAt_const hr.ne').mul
      ((contDiffAt_id.neg.div_const (2 * M)).exp)).div
      (contDiffAt_id.sub contDiffAt_const) (sub_pos.mpr hMr).ne'
  refine (gaugePhi1ODE_constU_iff_radialPhi1ODE_repairedPhi hM hMr hC₂ he hφbar
    fun s hsM ↦ ?_).mp hga
  have hs := hM.trans hsM
  have hsM0 := sub_pos.mpr hsM
  calc Real.exp (-s / (2 * M)) / Real.sqrt (s - M)
      = (Real.sqrt (s - M) / Real.sqrt s) *
          (Real.sqrt s * Real.exp (-s / (2 * M)) / Real.sqrt (s - M) ^ 2) := by
        field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr hsM0).ne']
    _ = Real.sqrt (1 - M / s) * (s ^ (1 / 2 : ℝ) * Real.exp (-s / (2 * M)) / (s - M)) := by
        rw [show 1 - M / s = (s - M) / s by field_simp [hs.ne'], Real.sqrt_div hsM0.le,
          ← Real.sqrt_eq_rpow, Real.sq_sqrt hsM0.le]

/-- Explicit regular `N = 1` Laguerre branch on the true `(z11)` pole-cancellation locus lifted to
ungauged `RadialPhi1ODE` with repaired `(ff)`: `φ₁(r) = √(r - M) exp(r / (2 M)) / M` solves
`RadialPhi1ODE` for `0 < M < r`. -/
theorem extremalCaseThree_poleFree_regular_radialPhi1ODE {M m C₂ E e r : ℝ}
    (hM : 0 < M) (hMr : M < r) (hC₂ : C₂ ≠ 0) (he : e ≠ 0)
    (hC : C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2)) :
    RadialPhi1ODE (extremalLambda M)
      (diracU E e m (extremalCaseThreePhiRepaired C₂ E e m M) (extremalLambda M)) m 0
      (fun s ↦ Real.sqrt (s - M) * Real.exp (s / (2 * M)) / M) r := by
  have hr := hM.trans hMr
  have hga := (extremalCaseThree_poleFree_regular_sol hM hMr hC₂ hC).2.2
  have hφbar : ContDiffAt ℝ 2 (fun s ↦ s ^ (1 / 2 : ℝ) * Real.exp (s / (2 * M)) / M) r :=
    ((contDiffAt_id.rpow contDiffAt_const hr.ne').mul
      ((contDiffAt_id.div_const (2 * M)).exp)).div_const M
  refine (gaugePhi1ODE_constU_iff_radialPhi1ODE_repairedPhi hM hMr hC₂ he hφbar
    fun s hsM ↦ ?_).mp hga
  have hs := hM.trans hsM
  have hsM0 := sub_pos.mpr hsM
  calc Real.sqrt (s - M) * Real.exp (s / (2 * M)) / M
      = (Real.sqrt (s - M) / Real.sqrt s) * (Real.sqrt s * Real.exp (s / (2 * M)) / M) := by
        field_simp [(Real.sqrt_pos.mpr hs).ne', hM.ne']
    _ = Real.sqrt (1 - M / s) * (s ^ (1 / 2 : ℝ) * Real.exp (s / (2 * M)) / M) := by
        rw [show 1 - M / s = (s - M) / s by field_simp [hs.ne'], Real.sqrt_div hsM0.le,
          ← Real.sqrt_eq_rpow]

/-- Non-polynomial `Real.kummerM 2 3 (r / M)` branch on the true `(z11)` pole-cancellation locus
lifted to ungauged `RadialPhi1ODE` with repaired `(ff)`:
`φ₁(r) = r² exp(-r / (2 M)) / √(r - M) * M(2, 3, r / M)` solves `RadialPhi1ODE` for
`0 < M < r`. -/
theorem extremalCaseThree_poleFree_real_kummerM_radialPhi1ODE {M m C₂ E e r : ℝ}
    (hM : 0 < M) (hMr : M < r) (hC₂ : C₂ ≠ 0) (he : e ≠ 0)
    (hC : C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2)) :
    let Y : ℝ → ℝ := fun s ↦ s * Real.exp ((1 - 1 / M) * s / 2) * Real.kummerM 2 3 (s / M)
    let φ₁ : ℝ → ℝ :=
      fun s ↦ s ^ 2 * Real.exp (-s / (2 * M)) / Real.sqrt (s - M) * Real.kummerM 2 3 (s / M)
    (∀ s > M, Real.sqrt (1 - M / s) * caseThreeExtremalAnsatz M Y s = φ₁ s) ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (extremalCaseThreePhiRepaired C₂ E e m M) (extremalLambda M)) m 0 φ₁ r := by
  intro Y φ₁
  have hr := hM.trans hMr
  have hmatch : ∀ s > M, Real.sqrt (1 - M / s) * caseThreeExtremalAnsatz M Y s = φ₁ s := by
    intro s hsM
    have hs := hM.trans hsM
    have hsM0 := sub_pos.mpr hsM
    have hsqrt : Real.sqrt (1 - M / s) = Real.sqrt (s - M) / Real.sqrt s := by
      rw [show 1 - M / s = (s - M) / s by field_simp [hs.ne'], Real.sqrt_div hsM0.le]
    have hrp : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hexp : Real.exp (-s / 2) * Real.exp ((1 - 1 / M) * s / 2) = Real.exp (-s / (2 * M)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hM.ne']; ring
    calc Real.sqrt (1 - M / s) * caseThreeExtremalAnsatz M Y s
        = (Real.sqrt (s - M) / Real.sqrt s) *
            ((Real.exp (-s / 2) * Real.exp ((1 - 1 / M) * s / 2)) *
              (s * (s * Real.sqrt s) / (s - M)) * Real.kummerM 2 3 (s / M)) := by
          rw [caseThreeExtremalAnsatz_apply, hsqrt, hrp]; dsimp only [Y]; ring
      _ = (Real.sqrt (s - M) / Real.sqrt s) * (Real.exp (-s / (2 * M)) *
            (s * (s * Real.sqrt s) / Real.sqrt (s - M) ^ 2) * Real.kummerM 2 3 (s / M)) := by
          rw [hexp, Real.sq_sqrt hsM0.le]
      _ = φ₁ s := by
          dsimp only [φ₁]; field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr hsM0).ne']
  refine ⟨hmatch, ?_⟩
  have hb3 : ∀ n : ℕ, (3 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hsm : ContDiff ℝ 2 (Real.kummerM 2 3) := (Real.contDiff_kummerM 2 hb3).of_le (by simp)
  have hY : ContDiffAt ℝ 2 Y r :=
    (contDiffAt_id.mul (((contDiffAt_const.mul contDiffAt_id).div_const 2).exp)).mul
      (hsm.contDiffAt.comp r (contDiffAt_id.div_const M))
  have hφbar : ContDiffAt ℝ 2 (caseThreeExtremalAnsatz M Y) r := by
    rw [caseThreeExtremalAnsatz_def]
    exact (((contDiffAt_id.neg.div_const 2).exp.mul
      (contDiffAt_id.rpow contDiffAt_const hr.ne')).div
      (contDiffAt_id.sub contDiffAt_const) (sub_pos.mpr hMr).ne').mul hY
  exact (gaugePhi1ODE_constU_iff_radialPhi1ODE_repairedPhi hM hMr hC₂ he hφbar
    fun s hsM ↦ (hmatch s hsM).symm).mp
      (extremalCaseThree_poleFree_real_kummerM_sol hM hMr hC₂ hC).2

/-- Joint non-vacuity witness at `M = 1, m = 5/8, C₂ = 1, C₃ = 1/2, E = 1, e = 1, r = 2` (and
`C₂' = 4, m' = 1`) for `(C2)`, `(ff)`, pole-free Laguerre/Kummer `GaugePhi1ODE` and
`RadialPhi1ODE` lifts, and `PrintedZ50ODE`. -/
theorem extremalLaguerre_nonvacuous_witness :
    ∃ (M m C₂ C₃ E e r : ℝ),
      0 < M ∧ M < r ∧ 0 < m ∧ 0 < C₂ ∧ C₂ < 2 * m ∧ 0 < C₃ ∧ C₃ ^ 2 ≤ m ^ 2 ∧ e ≠ 0 ∧
      C₂ * (C₂ - 2 * m) = -C₃ ^ 2 ∧ C₂ ^ 2 - 2 * C₂ * m = -1 / (4 * M ^ 2) ∧
      diracU E e m (extremalCaseThreePhiRepaired C₂ E e m M) (extremalLambda M) r = C₂ ∧
      r ^ (1 / 2 : ℝ) * Real.exp (-r / (2 * M)) / (r - M) ≠ 0 ∧
      GaugePhi1ODE (extremalLambda M) (fun _ ↦ C₂) m 0
        (fun s ↦ s ^ (1 / 2 : ℝ) * Real.exp (-s / (2 * M)) / (s - M)) r ∧
      r ^ (1 / 2 : ℝ) * Real.exp (r / (2 * M)) / M ≠ 0 ∧
      GaugePhi1ODE (extremalLambda M) (fun _ ↦ C₂) m 0
        (fun s ↦ s ^ (1 / 2 : ℝ) * Real.exp (s / (2 * M)) / M) r ∧
      Real.exp (-r / (2 * M)) / Real.sqrt (r - M) ≠ 0 ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (extremalCaseThreePhiRepaired C₂ E e m M) (extremalLambda M)) m 0
        (fun s ↦ Real.exp (-s / (2 * M)) / Real.sqrt (s - M)) r ∧
      Real.sqrt (r - M) * Real.exp (r / (2 * M)) / M ≠ 0 ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (extremalCaseThreePhiRepaired C₂ E e m M) (extremalLambda M)) m 0
        (fun s ↦ Real.sqrt (s - M) * Real.exp (s / (2 * M)) / M) r ∧
      r ^ 2 * Real.exp (-r / (2 * M)) / Real.sqrt (r - M) * Real.kummerM 2 3 (r / M) ≠ 0 ∧
      RadialPhi1ODE (extremalLambda M)
        (diracU E e m (extremalCaseThreePhiRepaired C₂ E e m M) (extremalLambda M)) m 0
        (fun s ↦ s ^ 2 * Real.exp (-s / (2 * M)) / Real.sqrt (s - M) *
          Real.kummerM 2 3 (s / M)) r ∧
      ExtremalCaseThreePoleFreeYODE_complex M (fun s : ℝ ↦ (s : ℂ) *
        Complex.exp ((1 - 1 / (M : ℂ)) * (s : ℂ) / 2) *
          Complex.kummerM 2 3 ((s : ℂ) / (M : ℂ))) r ∧
      (let β_L : ℝ := -2 * Real.sqrt C₂ * Real.sqrt (2 * m - C₂)
      let n_true : ℂ := -(1 + (Real.sqrt 3 : ℂ)) / 2 +
        (2 * (C₂ : ℂ) ^ 2 * (m : ℂ) - 4 * (C₂ : ℂ) * (m : ℂ) * (M : ℂ)) / (β_L : ℂ)
      PrintedZ50ODE_complex M m C₂ (fun s : ℝ ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
        Complex.exp ((1 - (β_L : ℂ)) * (s : ℂ) / 2) *
          Complex.kummerM (-n_true) (1 + (Real.sqrt 3 : ℂ)) ((β_L : ℂ) * (s : ℂ))) r) ∧
      (let m' : ℝ := 1; let C₂' : ℝ := 4
      let β_L' : ℂ := 2 * Complex.I * (Real.sqrt C₂' : ℂ) * (Real.sqrt (C₂' - 2 * m') : ℂ)
      let n_true' : ℂ := -(1 + (Real.sqrt 3 : ℂ)) / 2 +
        (2 * (C₂' : ℂ) ^ 2 * (m' : ℂ) - 4 * (C₂' : ℂ) * (m' : ℂ) * (M : ℂ)) / β_L'
      PrintedZ50ODE_complex M m' C₂' (fun s : ℝ ↦ (s : ℂ) ^ (Real.sqrt 3 / 2 : ℂ) *
        Complex.exp ((1 - β_L') * (s : ℂ) / 2) *
          Complex.kummerM (-n_true') (1 + (Real.sqrt 3 : ℂ)) (β_L' * (s : ℂ))) r) := by
  refine ⟨1, 5 / 8, 1, 1 / 2, 1, 1, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, one_ne_zero, ?_, ?_,
    diracU_extremalCaseThreePhiRepaired ?_ ?_ one_ne_zero, by positivity,
    (extremalCaseThree_poleFree_decaying_sol ?_ ?_ one_ne_zero ?_).2.2, by positivity,
    (extremalCaseThree_poleFree_regular_sol ?_ ?_ one_ne_zero ?_).2.2,
    div_ne_zero (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (by norm_num)).ne',
    extremalCaseThree_poleFree_decaying_radialPhi1ODE ?_ ?_ one_ne_zero one_ne_zero ?_,
    div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.exp_pos _).ne')
      one_ne_zero,
    extremalCaseThree_poleFree_regular_radialPhi1ODE ?_ ?_ one_ne_zero one_ne_zero ?_,
    mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (Real.exp_pos _).ne')
      (Real.sqrt_pos.mpr (by norm_num)).ne') (Real.kummerM_pos (by norm_num) (by norm_num) _).ne',
    (extremalCaseThree_poleFree_real_kummerM_radialPhi1ODE ?_ ?_ one_ne_zero one_ne_zero ?_).2,
    extremalCaseThree_poleFree_complex_kummerM_sol ?_ ?_,
    printedZ50ODE_complex_kummerM_sol_realParam ?_ ?_ ?_,
    printedZ50ODE_complex_kummerM_sol_imag ?_ ?_ ?_⟩ <;> norm_num

end Papers.arxiv_2107_09503
end
