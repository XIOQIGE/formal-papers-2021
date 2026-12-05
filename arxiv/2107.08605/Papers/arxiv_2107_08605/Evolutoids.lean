module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "The Singular Evolutoids
   Set and the Extended Evolutoids Front", arXiv:2107.08605, https://arxiv.org/abs/2107.08605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08605.Defs
public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Evolutoids, Basic Geometric Properties, and Hedgehog Oriented Areas

This module formalizes Section 2 of Michał Zwierzyński, *The Singular Evolutoids Set and the
Extended Evolutoids Front* (`arXiv:2107.08605`), establishing:

- Special cases ($\alpha = 0, \pi/2, \pi$) and envelope kinematics of the $\alpha$-evolutoid.
- Proposition 2.2 (i)–(iv): asymptotes at finite-order curvature zeros, the singularity criterion
  $\rho' = -\cot\alpha$, the cusp criterion $\rho'' \neq 0$, and absence of inflection/undulation
  points.
- Hedgehog kinematics, curvature in polar-tangential coordinates, the evolutoid support function,
  Cauchy's length formula, and the oriented area formula (bridged to `TauCeti.signedArea`).
- Proposition 2.3 (oriented area decomposition for hedgehog evolutoids) and Corollary 2.4 (the
  sharp evolute/evolutoid area inequality for $1$-hedgehogs with circle equality characterization).

All results are proved under standard Lean axioms.

## Source correspondence

- `Z_SES_and_EEF_2021.tex` Section 2 (``, ``,
  `` (i)–(iv), ``, ``,
  ``, ``, ``, and the
  subsequent corollary for $1$-hedgehogs).
-/

public section

open Filter Topology MeasureTheory EuclideanGeometry
open scoped ContDiff Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2107_08605

/-! ### Section 1: Evolutoid Special Cases and Envelope Kinematics -/

section EnvelopeKinematics

private lemma contDiffAt_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : ℝ} {m n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f s) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (deriv f) s :=
  (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp s (hf.fderiv_right hmn)

private lemma contDiff_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (deriv f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_deriv hf.contDiffAt hmn

private lemma contDiff_deriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  contDiff_deriv hf (by simp)

private noncomputable def coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma contDiffAt_coord {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f s) (i : Fin 2) : ContDiffAt ℝ n (fun u ↦ f u i) s :=
  (coordProj i).contDiff.contDiffAt.comp s hf

/-- The $\pi/2$-evolutoid coincides with the classical planar evolute. -/
theorem evolutoid_pi_div_two_eq_planarEvolute (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    evolutoid (Real.pi / 2) f s = planarEvolute f s := by
  rw [evolutoid_def, radiusOfCurvature_def, Real.sin_pi_div_two, mul_one,
    planarRot_pi_div_two, rot90LI_apply, ← planarUnitNormal_def, planarEvolute_def]

/-- The $0$-evolutoid parameterization recovers the base curve. -/
@[simp]
theorem evolutoid_zero (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    evolutoid 0 f s = f s := by simp [evolutoid_def]

/-- The $\pi$-evolutoid parameterization recovers the base curve. -/
@[simp]
theorem evolutoid_pi (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    evolutoid Real.pi f s = f s := by simp [evolutoid_def]

/-- Every point `evolutoid α f s` lies on the rotated tangent line `evolutoidLine α f s`. -/
theorem evolutoid_mem_evolutoidLine (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    evolutoid α f s ∈ evolutoidLine α f s := by
  rw [mem_evolutoidLine_iff]
  exact ⟨radiusOfCurvature f s * Real.sin α, evolutoid_def α f s⟩

/-- Local `C^n` regularity of signed curvature for a `C^{n+2}` regular planar curve. -/
theorem contDiffAt_planarSignedCurvature {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 2 : ℕ) f s) (hreg : IsRegularAt f s) :
    ContDiffAt ℝ n (planarSignedCurvature f) s := by
  have hreg' : deriv f s ≠ 0 := (isRegularAt_iff f s).mp hreg
  have hfun : planarSignedCurvature f = fun t ↦
      (deriv f t 0 * deriv (deriv f) t 1 - deriv f t 1 * deriv (deriv f) t 0) /
        ‖deriv f t‖ ^ 3 :=
    funext fun t ↦ by rw [planarSignedCurvature_def, planarCross_def]
  rw [hfun]
  have hf1 : ContDiffAt ℝ (n + 1 : ℕ) (deriv f) s := contDiffAt_deriv hf (by norm_cast)
  have hf1n : ContDiffAt ℝ n (deriv f) s := hf1.of_le (by norm_cast; omega)
  have hf2 : ContDiffAt ℝ n (deriv (deriv f)) s := contDiffAt_deriv hf1 (by norm_cast)
  have hnum := ((contDiffAt_coord hf1n 0).mul (contDiffAt_coord hf2 1)).sub
    ((contDiffAt_coord hf1n 1).mul (contDiffAt_coord hf2 0))
  exact hnum.div ((hf1n.norm ℝ hreg').pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg'))

/-- Local `C^n` regularity of the radius of curvature at a non-inflection regular point. -/
theorem contDiffAt_radiusOfCurvature {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 2 : ℕ) f s) (hreg : IsRegularAt f s)
    (hκ : planarSignedCurvature f s ≠ 0) :
    ContDiffAt ℝ n (radiusOfCurvature f) s := by
  have hfun : radiusOfCurvature f = fun t ↦ (planarSignedCurvature f t)⁻¹ :=
    funext fun t ↦ radiusOfCurvature_def f t
  rw [hfun]
  exact (contDiffAt_planarSignedCurvature hf hreg).inv hκ

private lemma hasDerivAt_planarRot_unitTangent {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} (α : ℝ)
    (hf : ContDiffAt ℝ 2 f s) (hunit : IsUnitSpeedAt f s) :
    HasDerivAt (fun u ↦ planarRot α (planarUnitTangent f u))
      (planarSignedCurvature f s • rot90 (planarRot α (planarUnitTangent f s))) s := by
  have ht := hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one hf ((isUnitSpeedAt_iff f s).mp hunit)
  have hcomp := (planarRot α).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s ht
  have hval : (planarRot α).toContinuousLinearMap
      (planarSignedCurvature f s • planarUnitNormal f s) =
      planarSignedCurvature f s • rot90 (planarRot α (planarUnitTangent f s)) := by
    change planarRot α (planarSignedCurvature f s • planarUnitNormal f s) = _
    rw [map_smul, planarUnitNormal_def, planarRot_rot90]
  rw [hval] at hcomp
  exact hcomp

private lemma add_sin_smul_rot90_planarRot (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    v + Real.sin α • rot90 (planarRot α v) = Real.cos α • planarRot α v := by
  rw [planarRot_apply, rot90_add, rot90_smul, rot90_smul, rot90_rot90]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  linear_combination -v i * Real.sin_sq_add_cos_sq α

/-- Envelope derivative formula for the $\alpha$-evolutoid of a unit-speed curve:
`γ_α'(s) = (cos α + ρ'(s) sin α) • planarRot α (t(s))`. In particular, `γ_α'(s)` is tangent to
the rotated tangent line `evolutoidLine α f s`. -/
theorem hasDerivAt_evolutoid {α : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 3 f s) (hunit : IsUnitSpeedAt f s) (hκ : planarSignedCurvature f s ≠ 0) :
    HasDerivAt (evolutoid α f)
      ((Real.cos α + deriv (radiusOfCurvature f) s * Real.sin α) •
        planarRot α (planarUnitTangent f s)) s := by
  have hfun : evolutoid α f = fun u ↦
      f u + (radiusOfCurvature f u * Real.sin α) • planarRot α (planarUnitTangent f u) :=
    funext fun u ↦ evolutoid_def α f u
  rw [hfun]
  have hf1 : HasDerivAt f (planarUnitTangent f s) s := by
    rw [planarUnitTangent_of_norm_deriv_eq_one ((isUnitSpeedAt_iff f s).mp hunit)]
    exact (hf.differentiableAt (by norm_num)).hasDerivAt
  have hρ_diff : DifferentiableAt ℝ (radiusOfCurvature f) s :=
    (contDiffAt_radiusOfCurvature (n := 1) hf hunit.isRegularAt hκ).differentiableAt (by norm_num)
  have hsum := hf1.fun_add ((hρ_diff.hasDerivAt.mul_const (Real.sin α)).fun_smul
    (hasDerivAt_planarRot_unitTangent α (hf.of_le (by norm_num)) hunit))
  have hval : planarUnitTangent f s +
      ((radiusOfCurvature f s * Real.sin α) •
          (planarSignedCurvature f s • rot90 (planarRot α (planarUnitTangent f s))) +
        (deriv (radiusOfCurvature f) s * Real.sin α) • planarRot α (planarUnitTangent f s)) =
      (Real.cos α + deriv (radiusOfCurvature f) s * Real.sin α) •
        planarRot α (planarUnitTangent f s) := by
    rw [smul_smul, radiusOfCurvature_def, mul_right_comm, inv_mul_cancel₀ hκ, one_mul,
      ← add_assoc, add_sin_smul_rot90_planarRot, ← add_smul]
  rw [hval] at hsum
  exact hsum

/-- Derivative formula for the $\alpha$-evolutoid at a unit-speed non-inflection point. -/
theorem deriv_evolutoid {α : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 3 f s) (hunit : IsUnitSpeedAt f s) (hκ : planarSignedCurvature f s ≠ 0) :
    deriv (evolutoid α f) s =
      (Real.cos α + deriv (radiusOfCurvature f) s * Real.sin α) •
        planarRot α (planarUnitTangent f s) :=
  (hasDerivAt_evolutoid hf hunit hκ).deriv

end EnvelopeKinematics

/-! ### Section 2: Geometric Properties of Evolutoids (Proposition 2.2 (i)–(iv)) -/

section Proposition22

private lemma infDist_evolutoidLine_le (α : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hunit : IsUnitSpeedAt f s₀) (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x (evolutoidLine α f s₀) ≤
      |planarCross (planarRot α (planarUnitTangent f s₀)) (x - f s₀)| := by
  have hreg : deriv f s₀ ≠ 0 := (isRegularAt_iff f s₀).mp hunit.isRegularAt
  set u₀ := planarRot α (planarUnitTangent f s₀)
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_planarUnitTangent hreg]
  set y : EuclideanSpace ℝ (Fin 2) := f s₀ + inner ℝ (x - f s₀) u₀ • u₀
  have hy : y ∈ evolutoidLine α f s₀ := (mem_evolutoidLine_iff _ _ _ _).mpr ⟨_, rfl⟩
  calc Metric.infDist x (evolutoidLine α f s₀)
      ≤ dist x y := Metric.infDist_le_dist_of_mem hy
    _ = ‖x - y‖ := dist_eq_norm x y
    _ = ‖inner ℝ (x - f s₀) (rot90 u₀) • rot90 u₀‖ := by
      congr 1
      have hsub : x - y = (x - f s₀) - inner ℝ (x - f s₀) u₀ • u₀ := by
        simp [y, sub_add_eq_sub_sub]
      rw [hsub]
      conv_lhs => lhs; rw [eq_inner_smul_add_rot90_of_norm_eq_one hu₀ (x - f s₀)]
      rw [add_sub_cancel_left]
    _ = |planarCross u₀ (x - f s₀)| := by
      rw [norm_smul, Real.norm_eq_abs, norm_rot90, hu₀, mul_one,
        planarCross_eq_inner_rot90, real_inner_comm]

private lemma contDiff_planarSignedCurvature_of_unitSpeed {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ ∞ f) (hunit : ∀ s, IsUnitSpeedAt f s) :
    ContDiff ℝ ∞ (planarSignedCurvature f) :=
  contDiff_iff_contDiffAt.mpr fun s ↦ contDiffAt_infty.mpr fun _ ↦
    contDiffAt_planarSignedCurvature (hf.of_le (by simp)).contDiffAt (hunit s).isRegularAt

private lemma exists_curvature_bounds_of_finiteOrder {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hunit : ∀ s, IsUnitSpeedAt f s)
    (hzero : HasFiniteOrderCurvatureZeroAt f s₀) :
    ∃ (k : ℕ) (a : ℝ), 1 ≤ k ∧ 0 < a ∧
      ∀ᶠ u in 𝓝 s₀,
        (a / 2) * |u - s₀| ^ k ≤ |planarSignedCurvature f u| ∧
          |planarSignedCurvature f u| ≤ (3 * a / 2) * |u - s₀| ^ k := by
  classical
  set κ := planarSignedCurvature f
  have hzero' := (hasFiniteOrderCurvatureZeroAt_def f s₀).mp hzero
  have hκ_smooth : ContDiff ℝ ∞ κ := contDiff_planarSignedCurvature_of_unitSpeed hf hunit
  have hex : ∃ n : ℕ, iteratedDeriv n κ s₀ ≠ 0 := by
    rcases hzero'.2 with ⟨m, _, hm⟩; exact ⟨m, hm⟩
  set k := Nat.find hex
  have hk_ne : iteratedDeriv k κ s₀ ≠ 0 := Nat.find_spec hex
  have hk_min : ∀ j < k, iteratedDeriv j κ s₀ = 0 := fun j hj ↦
    by_contra fun hne ↦ Nat.find_min hex hj hne
  have hk_pos : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    rw [hk0, iteratedDeriv_zero] at hk_ne
    exact hk_ne hzero'.1
  set c := (k.factorial : ℝ)⁻¹ * iteratedDeriv k κ s₀
  have ha_pos : 0 < |c| := abs_pos.mpr (mul_ne_zero (inv_ne_zero (by positivity)) hk_ne)
  have htaylor : ∀ u : ℝ, taylorWithinEval κ k Set.univ s₀ u = c * (u - s₀) ^ k := by
    intro u
    rw [taylor_within_apply, Finset.sum_eq_single k]
    · rw [iteratedDerivWithin_univ, smul_eq_mul]; simp only [c]; ring
    · intro j hj hjk
      rw [iteratedDerivWithin_univ, hk_min j (by rw [Finset.mem_range] at hj; omega), smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
  have hbound := (taylor_isLittleO_univ (n := k) (x₀ := s₀) (hκ_smooth.of_le (by simp))).bound
    (half_pos ha_pos)
  refine ⟨k, |c|, hk_pos, ha_pos, ?_⟩
  filter_upwards [hbound] with u hu
  rw [htaylor u, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hu
  have h1 : |c * (u - s₀) ^ k| - |κ u| ≤ |κ u - c * (u - s₀) ^ k| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have h2 : |κ u| - |c * (u - s₀) ^ k| ≤ |κ u - c * (u - s₀) ^ k| := abs_sub_abs_le_abs_sub _ _
  rw [abs_mul, abs_pow] at h1 h2
  constructor <;> linarith

/-- A non-degenerate inflection point of a unit-speed smooth curve is a finite-order curvature
zero (specifically of order `1`). -/
theorem hasFiniteOrderCurvatureZeroAt_of_isNonDegenerateInflectionAt
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hf : ContDiffAt ℝ 3 f s₀) (hunit : ∀ᶠ s in 𝓝 s₀, IsUnitSpeedAt f s)
    (hinf : IsNonDegenerateInflectionAt f s₀) :
    HasFiniteOrderCurvatureZeroAt f s₀ := by
  have hinf' := (isNonDegenerateInflectionAt_iff f s₀).mp hinf
  have hunit0 : ‖deriv f s₀‖ = 1 := (isUnitSpeedAt_iff f s₀).mp hunit.self_of_nhds
  have hκ0 : planarSignedCurvature f s₀ = 0 := by
    rw [planarSignedCurvature_of_norm_deriv_eq_one hunit0]
    simpa [iteratedDeriv_succ] using hinf'.2.1
  have hκ_eq : planarSignedCurvature f =ᶠ[𝓝 s₀]
      fun s ↦ planarCross (deriv f s) (deriv (deriv f) s) := by
    filter_upwards [hunit] with s hs
    exact planarSignedCurvature_of_norm_deriv_eq_one ((isUnitSpeedAt_iff f s).mp hs)
  have hf1 : ContDiffAt ℝ 2 (deriv f) s₀ := contDiffAt_deriv hf (by norm_num)
  have hf2 : ContDiffAt ℝ 1 (deriv (deriv f)) s₀ := contDiffAt_deriv hf1 (by norm_num)
  have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f s₀) s₀ := by
    simpa [iteratedDeriv_succ] using (hf1.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (deriv (deriv f)) (iteratedDeriv 3 f s₀) s₀ := by
    simpa [iteratedDeriv_succ] using (hf2.differentiableAt (by norm_num)).hasDerivAt
  have hc10 : HasDerivAt (fun s ↦ deriv f s 0) (iteratedDeriv 2 f s₀ 0) s₀ :=
    (coordProj 0).hasFDerivAt.comp_hasDerivAt s₀ hd1
  have hc11 : HasDerivAt (fun s ↦ deriv f s 1) (iteratedDeriv 2 f s₀ 1) s₀ :=
    (coordProj 1).hasFDerivAt.comp_hasDerivAt s₀ hd1
  have hc20 : HasDerivAt (fun s ↦ deriv (deriv f) s 0) (iteratedDeriv 3 f s₀ 0) s₀ :=
    (coordProj 0).hasFDerivAt.comp_hasDerivAt s₀ hd2
  have hc21 : HasDerivAt (fun s ↦ deriv (deriv f) s 1) (iteratedDeriv 3 f s₀ 1) s₀ :=
    (coordProj 1).hasFDerivAt.comp_hasDerivAt s₀ hd2
  have hmul := (hc10.fun_mul hc21).fun_sub (hc11.fun_mul hc20)
  have hfun : (fun s ↦ planarCross (deriv f s) (deriv (deriv f) s)) =
      fun s ↦ deriv f s 0 * deriv (deriv f) s 1 - deriv f s 1 * deriv (deriv f) s 0 :=
    funext fun s ↦ planarCross_def _ _
  have hval : iteratedDeriv 2 f s₀ 0 * deriv (deriv f) s₀ 1 +
        deriv f s₀ 0 * iteratedDeriv 3 f s₀ 1 -
      (iteratedDeriv 2 f s₀ 1 * deriv (deriv f) s₀ 0 +
        deriv f s₀ 1 * iteratedDeriv 3 f s₀ 0) =
      planarCross (deriv f s₀) (iteratedDeriv 3 f s₀) := by
    rw [planarCross_def]
    simp only [show deriv (deriv f) s₀ = iteratedDeriv 2 f s₀ by simp [iteratedDeriv_succ]]
    ring
  rw [hasFiniteOrderCurvatureZeroAt_def]
  refine ⟨hκ0, 1, le_rfl, ?_⟩
  rw [iteratedDeriv_one, hκ_eq.deriv_eq, hfun, hmul.deriv, hval]
  exact hinf'.2.2

/-- **Proposition 2.2 (i)** (``): If `f` is a smooth unit-speed curve whose
curvature has a finite-order zero at `s₀` (in particular, any non-degenerate inflection point or
finite-order undulation point), then for every $\alpha \in (0, \pi)$ the rotated tangent line
`evolutoidLine α f s₀` is an asymptote of `evolutoid α f` as `s → s₀`. -/
theorem isAsymptoteAt_evolutoidLine_of_finiteOrderCurvatureZero {α : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) (hf : ContDiff ℝ ∞ f)
    (hunit : ∀ s, IsUnitSpeedAt f s) (hzero : HasFiniteOrderCurvatureZeroAt f s₀) :
    IsAsymptoteAt (evolutoidLine α f s₀) (evolutoid α f) s₀ := by
  set κ := planarSignedCurvature f
  have hzero' := (hasFiniteOrderCurvatureZeroAt_def f s₀).mp hzero
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hκ_smooth : ContDiff ℝ ∞ κ := contDiff_planarSignedCurvature_of_unitSpeed hf hunit
  obtain ⟨k, a, hk_pos, ha_pos, hbounds⟩ := exists_curvature_bounds_of_finiteOrder hf hunit hzero
  rw [Metric.eventually_nhds_iff] at hbounds
  obtain ⟨δ, hδ_pos, hδ_bounds⟩ := hbounds
  have hmem : Metric.ball s₀ δ \ {s₀} ∈ 𝓝[≠] s₀ :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds s₀ hδ_pos) _
  rw [isAsymptoteAt_def]
  constructor
  · have hκ_pos_ev : ∀ᶠ s in 𝓝[≠] s₀, 0 < |κ s| := by
      filter_upwards [hmem] with s ⟨hs_ball, hs_ne⟩
      have : 0 < (a / 2) * |s - s₀| ^ k :=
        mul_pos (half_pos ha_pos) (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hs_ne)) k)
      linarith [(hδ_bounds hs_ball).1]
    have hκ_tendsto : Tendsto (fun s ↦ |κ s|) (𝓝[≠] s₀) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, hκ_pos_ev⟩
      have h0 : |κ s₀| = 0 := by simp [κ, hzero'.1]
      exact h0 ▸ hκ_smooth.continuous.abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hdiff_atTop : Tendsto (fun s ↦ |κ s|⁻¹ * Real.sin α - ‖f s‖) (𝓝[≠] s₀) atTop := by
      simpa [sub_eq_add_neg] using
        ((tendsto_inv_nhdsGT_zero.comp hκ_tendsto).atTop_mul_const hsin_pos).atTop_add
          (hf.continuous.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).neg
    refine tendsto_atTop_mono (fun s ↦ ?_) hdiff_atTop
    have hreg_s : deriv f s ≠ 0 := (isRegularAt_iff f s).mp (hunit s).isRegularAt
    have hnorm_vec : ‖(radiusOfCurvature f s * Real.sin α) •
        planarRot α (planarUnitTangent f s)‖ = |κ s|⁻¹ * Real.sin α := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, radiusOfCurvature_def, abs_inv,
        abs_of_pos hsin_pos, LinearIsometryEquiv.norm_map, norm_planarUnitTangent hreg_s, mul_one]
    have htri := norm_sub_norm_le
      ((radiusOfCurvature f s * Real.sin α) • planarRot α (planarUnitTangent f s)) (-f s)
    rw [sub_neg_eq_add, add_comm, ← evolutoid_def, norm_neg, hnorm_vec] at htri
    exact htri
  · set t₀ := planarUnitTangent f s₀
    set u₀ := planarRot α t₀
    set ψ : ℝ → ℝ := fun s ↦ planarCross t₀ (planarUnitTangent f s)
    have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (κ u * planarCross t₀ (planarUnitNormal f u)) u := by
      intro u
      have ht := hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one
        (hf.of_le (by simp)).contDiffAt ((isUnitSpeedAt_iff f u).mp (hunit u))
      have hL := (innerSL ℝ (rot90 t₀)).hasFDerivAt.comp_hasDerivAt u ht
      have hψ_eq : ψ = (innerSL ℝ (rot90 t₀)) ∘ planarUnitTangent f :=
        funext fun w ↦ planarCross_eq_inner_rot90 _ _
      have hval : (innerSL ℝ (rot90 t₀)) (κ u • planarUnitNormal f u) =
          κ u * planarCross t₀ (planarUnitNormal f u) := by
        change inner ℝ (rot90 t₀) (κ u • planarUnitNormal f u) = _
        rw [inner_smul_right, ← planarCross_eq_inner_rot90]
      rw [hψ_eq, ← hval]
      exact hL
    have hψ_bound : ∀ u : ℝ, |deriv ψ u| ≤ |κ u| := by
      intro u
      rw [(hψ_deriv u).deriv, abs_mul]
      have hcs : |planarCross t₀ (planarUnitNormal f u)| ≤ 1 := by
        rw [planarCross_eq_inner_rot90]
        calc |inner ℝ (rot90 t₀) (planarUnitNormal f u)|
            ≤ ‖rot90 t₀‖ * ‖planarUnitNormal f u‖ := abs_real_inner_le_norm _ _
          _ = 1 := by
              rw [norm_rot90,
                norm_planarUnitTangent ((isRegularAt_iff f s₀).mp (hunit s₀).isRegularAt),
                norm_planarUnitNormal ((isRegularAt_iff f u).mp (hunit u).isRegularAt), mul_one]
      calc |κ u| * |planarCross t₀ (planarUnitNormal f u)|
          ≤ |κ u| * 1 := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
        _ = |κ u| := mul_one _
    have hupper : ∀ᶠ s in 𝓝[≠] s₀,
        Metric.infDist (evolutoid α f s) (evolutoidLine α f s₀) ≤
          |planarCross u₀ (f s - f s₀)| + 3 * Real.sin α * |s - s₀| := by
      filter_upwards [hmem] with s ⟨hs_ball, hs_ne⟩
      set r := |s - s₀|
      have hr_pos : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hs_ne)
      have hr_lt : r < δ := by simpa [r, Real.dist_eq] using hs_ball
      have hmvt : ‖ψ s - ψ s₀‖ ≤ ((3 * a / 2) * r ^ k) * ‖s - s₀‖ := by
        refine (convex_closedBall s₀ r).norm_image_sub_le_of_norm_deriv_le
          (fun u _ ↦ (hψ_deriv u).differentiableAt) (fun u hu ↦ ?_)
          (Metric.mem_closedBall_self hr_pos.le) (by simp [Metric.mem_closedBall, Real.dist_eq, r])
        have hu_le : |u - s₀| ≤ r := by simpa [Real.dist_eq] using hu
        have hu_ball : u ∈ Metric.ball s₀ δ := by
          simp only [Metric.mem_ball, Real.dist_eq]; exact lt_of_le_of_lt hu_le hr_lt
        rw [Real.norm_eq_abs]
        calc |deriv ψ u| ≤ |κ u| := hψ_bound u
          _ ≤ (3 * a / 2) * |u - s₀| ^ k := (hδ_bounds hu_ball).2
          _ ≤ (3 * a / 2) * r ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu_le k) (by positivity)
      have hψ0 : ψ s₀ = 0 := planarCross_self t₀
      rw [hψ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hκ_lo : (a / 2) * r ^ k ≤ |κ s| := (hδ_bounds hs_ball).1
      have hκ_pos : 0 < |κ s| := lt_of_lt_of_le (by positivity) hκ_lo
      have hratio : |radiusOfCurvature f s * Real.sin α * ψ s| ≤ 3 * Real.sin α * r := by
        rw [radiusOfCurvature_def, abs_mul, abs_mul, abs_inv, abs_of_pos hsin_pos,
          mul_right_comm, inv_mul_eq_div]
        have hdiv : |ψ s| / |κ s| ≤ 3 * r := by
          rw [div_le_iff₀ hκ_pos]
          calc |ψ s| ≤ (3 * a / 2) * r ^ k * r := hmvt
            _ = 3 * r * ((a / 2) * r ^ k) := by ring
            _ ≤ 3 * r * |κ s| := mul_le_mul_of_nonneg_left hκ_lo (by positivity)
        calc |ψ s| / |κ s| * Real.sin α ≤ 3 * r * Real.sin α :=
              mul_le_mul_of_nonneg_right hdiv hsin_pos.le
          _ = 3 * Real.sin α * r := by ring
      have hcross_eq : planarCross u₀ (evolutoid α f s - f s₀) =
          planarCross u₀ (f s - f s₀) + radiusOfCurvature f s * Real.sin α * ψ s := by
        have hsub : evolutoid α f s - f s₀ = (f s - f s₀) +
            (radiusOfCurvature f s * Real.sin α) • planarRot α (planarUnitTangent f s) := by
          rw [evolutoid_def]; abel
        rw [hsub, planarCross_add_right, planarCross_smul_right, planarCross_planarRot]
      calc Metric.infDist (evolutoid α f s) (evolutoidLine α f s₀)
          ≤ |planarCross u₀ (evolutoid α f s - f s₀)| :=
            infDist_evolutoidLine_le α (hunit s₀) (evolutoid α f s)
        _ ≤ |planarCross u₀ (f s - f s₀)| + |radiusOfCurvature f s * Real.sin α * ψ s| := by
            rw [hcross_eq]; exact abs_add_le _ _
        _ ≤ |planarCross u₀ (f s - f s₀)| + 3 * Real.sin α * |s - s₀| := by linarith
    have hlim : Tendsto
        (fun s ↦ |planarCross u₀ (f s - f s₀)| + 3 * Real.sin α * |s - s₀|) (𝓝[≠] s₀) (𝓝 0) := by
      have hcont : ContinuousAt
          (fun s ↦ |planarCross u₀ (f s - f s₀)| + 3 * Real.sin α * |s - s₀|) s₀ := by
        have hfun : (fun s ↦ |planarCross u₀ (f s - f s₀)|) =
            fun s ↦ |inner ℝ (rot90 u₀) (f s - f s₀)| :=
          funext fun s ↦ by rw [planarCross_eq_inner_rot90]
        exact (hfun ▸ ((innerSL ℝ (rot90 u₀)).continuous.comp
          (hf.continuous.sub continuous_const)).abs.continuousAt).add
          (continuous_const.mul (continuous_id.sub continuous_const).abs).continuousAt
      simpa [planarCross_zero_right] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) hupper hlim

/-- **Proposition 2.2 (ii)** (``): For $\alpha \in (0, \pi)$ and a
unit-speed curve `f` at a non-inflection point `s`, `evolutoid α f` is singular at `s` if and
only if $\rho'(s) = -\cot\alpha$. -/
theorem deriv_evolutoid_eq_zero_iff {α : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) (hf : ContDiffAt ℝ 3 f s) (hunit : IsUnitSpeedAt f s)
    (hκ : planarSignedCurvature f s ≠ 0) :
    deriv (evolutoid α f) s = 0 ↔ deriv (radiusOfCurvature f) s = -Real.cos α / Real.sin α := by
  have hsin_ne : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  have hreg : deriv f s ≠ 0 := (isRegularAt_iff f s).mp hunit.isRegularAt
  have hv_ne : planarRot α (planarUnitTangent f s) ≠ 0 := by
    intro h0
    have hnorm : ‖planarRot α (planarUnitTangent f s)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_planarUnitTangent hreg]
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  rw [deriv_evolutoid hf hunit hκ, smul_eq_zero, or_iff_left hv_ne]
  constructor
  · intro h; rw [eq_div_iff hsin_ne]; linarith
  · intro h; rw [h, div_mul_cancel₀ _ hsin_ne]; ring

private lemma iteratedDeriv_two_evolutoid_eventually {α : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (hf : ContDiffAt ℝ 4 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    iteratedDeriv 2 (evolutoid α f) =ᶠ[𝓝 s] fun u ↦
      (deriv (deriv (radiusOfCurvature f)) u * Real.sin α) •
          planarRot α (planarUnitTangent f u) +
        ((Real.cos α + deriv (radiusOfCurvature f) u * Real.sin α) * planarSignedCurvature f u) •
          rot90 (planarRot α (planarUnitTangent f u)) := by
  have hκ_ev : ∀ᶠ u in 𝓝 s, planarSignedCurvature f u ≠ 0 :=
    (contDiffAt_planarSignedCurvature (n := 2) hf
      hunit.self_of_nhds.isRegularAt).continuousAt.eventually_ne hκ
  have hf_ev : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ 4 f u := hf.eventually (by norm_num)
  have hρ_ev : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ 2 (radiusOfCurvature f) u :=
    (contDiffAt_radiusOfCurvature (n := 2) hf hunit.self_of_nhds.isRegularAt hκ).eventually
      (by norm_num)
  have hd1_ev : deriv (evolutoid α f) =ᶠ[𝓝 s] fun u ↦
      (Real.cos α + deriv (radiusOfCurvature f) u * Real.sin α) •
        planarRot α (planarUnitTangent f u) := by
    filter_upwards [hf_ev, hunit, hκ_ev] with u hfu hu hκu
    exact deriv_evolutoid (hfu.of_le (by norm_num)) hu hκu
  filter_upwards [hd1_ev.eventuallyEq_nhds, hf_ev, hunit, hρ_ev] with u hd1u hfu hu hρu
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1u.deriv_eq]
  have hρ' : DifferentiableAt ℝ (deriv (radiusOfCurvature f)) u :=
    (contDiffAt_deriv hρu (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : HasDerivAt (fun t ↦ Real.cos α + deriv (radiusOfCurvature f) t * Real.sin α)
      (deriv (deriv (radiusOfCurvature f)) u * Real.sin α) u := by
    simpa only [zero_add] using
      (hasDerivAt_const u (Real.cos α)).fun_add (hρ'.hasDerivAt.mul_const (Real.sin α))
  rw [(hg.fun_smul (hasDerivAt_planarRot_unitTangent α (hfu.of_le (by norm_num)) hu)).deriv,
    smul_smul, add_comm]

/-- **Proposition 2.2 (iii)** (``): For $\alpha \in (0, \pi)$ and a
unit-speed curve `f` near a non-inflection point `s`, a singular point `evolutoid α f s` is an
ordinary cusp if and only if $\rho''(s) \neq 0$. -/
theorem isCuspAt_evolutoid_iff {α : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) (hf : ContDiffAt ℝ 5 f s)
    (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) (hsing : deriv (evolutoid α f) s = 0) :
    IsCuspAt (evolutoid α f) s ↔ deriv (deriv (radiusOfCurvature f)) s ≠ 0 := by
  have hunit0 : IsUnitSpeedAt f s := hunit.self_of_nhds
  have hreg0 : deriv f s ≠ 0 := (isRegularAt_iff f s).mp hunit0.isRegularAt
  have hsin_ne : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  set g : ℝ → ℝ := fun u ↦ Real.cos α + deriv (radiusOfCurvature f) u * Real.sin α
  set v : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ planarRot α (planarUnitTangent f u)
  set w : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ rot90 (v u)
  have hg0 : g s = 0 := by
    have hcot := (deriv_evolutoid_eq_zero_iff hα (hf.of_le (by norm_num)) hunit0 hκ).mp hsing
    simp only [g, hcot, div_mul_cancel₀ _ hsin_ne]; ring
  have hd2_ev := iteratedDeriv_two_evolutoid_eventually (α := α) (hf.of_le (by norm_num)) hunit hκ
  have hd2_s : iteratedDeriv 2 (evolutoid α f) s =
      (deriv (deriv (radiusOfCurvature f)) s * Real.sin α) • v s := by
    have h := hd2_ev.self_of_nhds
    change iteratedDeriv 2 (evolutoid α f) s =
      (deriv (deriv (radiusOfCurvature f)) s * Real.sin α) • v s +
        (g s * planarSignedCurvature f s) • w s at h
    rw [h, hg0, zero_mul, zero_smul, add_zero]
  have hρ3 := contDiffAt_radiusOfCurvature (n := 3) hf hunit0.isRegularAt hκ
  have hρ'2 := contDiffAt_deriv hρ3 (m := 2) (by norm_num)
  have hρ''1 := contDiffAt_deriv hρ'2 (m := 1) (by norm_num)
  have hκ1 := contDiffAt_planarSignedCurvature (n := 1) (hf.of_le (by norm_num)) hunit0.isRegularAt
  have hv_deriv : HasDerivAt v (planarSignedCurvature f s • w s) s :=
    hasDerivAt_planarRot_unitTangent α (hf.of_le (by norm_num)) hunit0
  have hw_deriv : HasDerivAt w (-(planarSignedCurvature f s) • v s) s := by
    have h := rot90CLM.hasFDerivAt.comp_hasDerivAt s hv_deriv
    have hfun : (rot90CLM ∘ v) = w := funext fun u ↦ rot90CLM_apply (v u)
    have hval : rot90CLM (planarSignedCurvature f s • w s) =
        -(planarSignedCurvature f s) • v s := by
      rw [rot90CLM_apply, rot90_smul, rot90_rot90, smul_neg, neg_smul]
    rw [hfun, hval] at h; exact h
  have hg_deriv : HasDerivAt g (deriv (deriv (radiusOfCurvature f)) s * Real.sin α) s := by
    simpa only [zero_add] using (hasDerivAt_const s (Real.cos α)).fun_add
      ((hρ'2.differentiableAt (by norm_num)).hasDerivAt.mul_const (Real.sin α))
  have hg'_deriv : HasDerivAt (fun u ↦ deriv (deriv (radiusOfCurvature f)) u * Real.sin α)
      (deriv (deriv (deriv (radiusOfCurvature f))) s * Real.sin α) s :=
    (hρ''1.differentiableAt (by norm_num)).hasDerivAt.mul_const (Real.sin α)
  have hsum := (hg'_deriv.fun_smul hv_deriv).fun_add
    ((hg_deriv.fun_mul (hκ1.differentiableAt (by norm_num)).hasDerivAt).fun_smul hw_deriv)
  have hd3_s : iteratedDeriv 3 (evolutoid α f) s =
      (deriv (deriv (deriv (radiusOfCurvature f))) s * Real.sin α) • v s +
        (2 * (deriv (deriv (radiusOfCurvature f)) s * Real.sin α) *
          planarSignedCurvature f s) • w s := by
    rw [iteratedDeriv_succ, hd2_ev.deriv_eq, hsum.deriv]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hg0]
    ring
  have hnorm_v : ‖v s‖ = 1 := by simp [v, norm_planarUnitTangent hreg0]
  have hcross : planarCross (iteratedDeriv 2 (evolutoid α f) s)
      (iteratedDeriv 3 (evolutoid α f) s) =
      2 * (deriv (deriv (radiusOfCurvature f)) s) ^ 2 * Real.sin α ^ 2 *
        planarSignedCurvature f s := by
    rw [hd2_s, hd3_s, planarCross_add_right, planarCross_smul_left, planarCross_smul_right,
      planarCross_self, mul_zero, mul_zero, zero_add, planarCross_smul_left,
      planarCross_smul_right, planarCross_self_rot90, hnorm_v]
    ring
  rw [isCuspAt_iff, and_iff_right hsing, hcross]
  exact ⟨fun hne h0 ↦ hne (by rw [h0]; ring),
    fun hne ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne))
      (pow_ne_zero 2 hsin_ne)) hκ⟩

/-- **Proposition 2.2 (iv)** (``): At any non-inflection point of a
unit-speed curve `f`, the $\alpha$-evolutoid has neither an inflection point nor an undulation
point. -/
theorem not_isInflectionOrUndulationAt_evolutoid {α : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 4 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    ¬ IsInflectionOrUndulationAt (evolutoid α f) s := by
  intro hinf
  rcases (isInflectionOrUndulationAt_iff (evolutoid α f) s).mp hinf with ⟨hreg, hκ_ev⟩
  have hreg_ev : deriv (evolutoid α f) s ≠ 0 := (isRegularAt_iff _ _).mp hreg
  have hunit0 : IsUnitSpeedAt f s := hunit.self_of_nhds
  set g := Real.cos α + deriv (radiusOfCurvature f) s * Real.sin α
  set v := planarRot α (planarUnitTangent f s)
  have hd1 : deriv (evolutoid α f) s = g • v := deriv_evolutoid (hf.of_le (by norm_num)) hunit0 hκ
  have hg_ne : g ≠ 0 := fun hg0 ↦ hreg_ev (by rw [hd1, hg0, zero_smul])
  have hd2 : deriv (deriv (evolutoid α f)) s =
      (deriv (deriv (radiusOfCurvature f)) s * Real.sin α) • v +
        (g * planarSignedCurvature f s) • rot90 v := by
    simpa [iteratedDeriv_succ, g, v] using
      (iteratedDeriv_two_evolutoid_eventually (α := α) hf hunit hκ).self_of_nhds
  have hnorm_v : ‖v‖ = 1 := by
    simp [v, norm_planarUnitTangent ((isRegularAt_iff f s).mp hunit0.isRegularAt)]
  have hcross : planarCross (deriv (evolutoid α f) s) (deriv (deriv (evolutoid α f)) s) =
      g ^ 2 * planarSignedCurvature f s := by
    rw [hd1, hd2, planarCross_add_right, planarCross_smul_left, planarCross_smul_right,
      planarCross_self, mul_zero, mul_zero, zero_add, planarCross_smul_left,
      planarCross_smul_right, planarCross_self_rot90, hnorm_v]
    ring
  rw [planarSignedCurvature_def, hcross] at hκ_ev
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hg_ne) hκ)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg_ev)) hκ_ev

/-- Corollary of Proposition 2.2 (iv): `evolutoid α f` has no inflection point at `s`. -/
theorem not_isInflectionAt_evolutoid {α : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 4 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) : ¬ IsInflectionAt (evolutoid α f) s :=
  fun h ↦ not_isInflectionOrUndulationAt_evolutoid hf hunit hκ h.isInflectionOrUndulationAt

/-- Corollary of Proposition 2.2 (iv): `evolutoid α f` has no undulation point at `s`. -/
theorem not_isUndulationAt_evolutoid {α : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 4 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) : ¬ IsUndulationAt (evolutoid α f) s :=
  fun h ↦ not_isInflectionOrUndulationAt_evolutoid hf hunit hκ h.isInflectionOrUndulationAt

end Proposition22

/-! ### Section 3: Hedgehog Kinematics, Curvature, and Evolutoid Support Functions -/

section HedgehogKinematics

/-- The polar-tangential tangent vector `hedgehogTangent θ` has unit Euclidean norm. -/
@[simp]
theorem norm_hedgehogTangent (θ : ℝ) : ‖hedgehogTangent θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hedgehogTangent_zero_coord,
    hedgehogTangent_one_coord, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- The polar-tangential inward normal vector `hedgehogNormal θ` has unit Euclidean norm. -/
@[simp]
theorem norm_hedgehogNormal (θ : ℝ) : ‖hedgehogNormal θ‖ = 1 := by
  rw [← rot90_hedgehogTangent, norm_rot90, norm_hedgehogTangent]

/-- Decomposition of `hedgehogCurve p θ` in the moving orthonormal frame
`(hedgehogTangent θ, hedgehogNormal θ)`. -/
theorem hedgehogCurve_eq_frame (p : ℝ → ℝ) (θ : ℝ) :
    hedgehogCurve p θ = (-p θ) • hedgehogNormal θ + deriv p θ • hedgehogTangent θ := by
  ext i; fin_cases i
  · change hedgehogCurve p θ 0 = ((-p θ) • hedgehogNormal θ + deriv p θ • hedgehogTangent θ) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hedgehogCurve_zero_coord,
      hedgehogNormal_zero_coord, hedgehogTangent_zero_coord]; ring
  · change hedgehogCurve p θ 1 = ((-p θ) • hedgehogNormal θ + deriv p θ • hedgehogTangent θ) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hedgehogCurve_one_coord,
      hedgehogNormal_one_coord, hedgehogTangent_one_coord]; ring

/-- Derivative of the polar-tangential hedgehog parameterization:
`f_p'(θ) = ρ_p(θ) • hedgehogTangent θ`. -/
theorem hasDerivAt_hedgehogCurve {p : ℝ → ℝ} {θ : ℝ}
    (hp1 : DifferentiableAt ℝ p θ) (hp2 : DifferentiableAt ℝ (deriv p) θ) :
    HasDerivAt (hedgehogCurve p) (hedgehogRadius p θ • hedgehogTangent θ) θ := by
  have hfun : hedgehogCurve p = fun φ ↦
      (-p φ) • hedgehogNormal φ + deriv p φ • hedgehogTangent φ :=
    funext fun φ ↦ hedgehogCurve_eq_frame p φ
  rw [hfun]
  have hsum := (hp1.hasDerivAt.fun_neg.fun_smul (hasDerivAt_hedgehogNormal θ)).fun_add
    (hp2.hasDerivAt.fun_smul (hasDerivAt_hedgehogTangent θ))
  have hval : (-p θ) • (-hedgehogTangent θ) + (-deriv p θ) • hedgehogNormal θ +
      (deriv p θ • hedgehogNormal θ + deriv (deriv p) θ • hedgehogTangent θ) =
      hedgehogRadius p θ • hedgehogTangent θ := by
    rw [hedgehogRadius_def, smul_neg, neg_smul, neg_neg, neg_smul, add_smul]; abel
  rw [hval] at hsum; exact hsum

/-- `deriv (hedgehogCurve p) θ = hedgehogRadius p θ • hedgehogTangent θ`. -/
theorem deriv_hedgehogCurve {p : ℝ → ℝ} {θ : ℝ}
    (hp1 : DifferentiableAt ℝ p θ) (hp2 : DifferentiableAt ℝ (deriv p) θ) :
    deriv (hedgehogCurve p) θ = hedgehogRadius p θ • hedgehogTangent θ :=
  (hasDerivAt_hedgehogCurve hp1 hp2).deriv

/-- Signed curvature of a `C³` hedgehog curve in terms of its signed radius of curvature:
`κ(θ) = |ρ(θ)|⁻¹`. -/
theorem planarSignedCurvature_hedgehogCurve {p : ℝ → ℝ} {θ : ℝ} (hp : ContDiffAt ℝ 3 p θ) :
    planarSignedCurvature (hedgehogCurve p) θ = |hedgehogRadius p θ|⁻¹ := by
  have hd1_ev : deriv (hedgehogCurve p) =ᶠ[𝓝 θ] fun φ ↦
      hedgehogRadius p φ • hedgehogTangent φ := by
    filter_upwards [hp.eventually (by norm_num)] with φ hφ
    exact deriv_hedgehogCurve (hφ.differentiableAt (by norm_num))
      ((contDiffAt_deriv hφ (m := 2) (by norm_num)).differentiableAt (by norm_num))
  have hρ_diff : DifferentiableAt ℝ (hedgehogRadius p) θ := by
    have hfun : hedgehogRadius p = fun φ ↦ p φ + deriv (deriv p) φ :=
      funext fun φ ↦ hedgehogRadius_def p φ
    rw [hfun]
    exact (hp.differentiableAt (by norm_num)).fun_add
      ((contDiffAt_deriv (contDiffAt_deriv hp (m := 2) (by norm_num)) (m := 1)
        (by norm_num)).differentiableAt (by norm_num))
  have hd2_θ : deriv (deriv (hedgehogCurve p)) θ =
      deriv (hedgehogRadius p) θ • hedgehogTangent θ + hedgehogRadius p θ • hedgehogNormal θ := by
    rw [hd1_ev.deriv_eq, (hρ_diff.hasDerivAt.fun_smul (hasDerivAt_hedgehogTangent θ)).deriv,
      add_comm]
  rw [planarSignedCurvature_def, hd1_ev.self_of_nhds, hd2_θ, planarCross_add_right,
    planarCross_smul_left, planarCross_smul_right, planarCross_self, mul_zero, mul_zero, zero_add,
    planarCross_smul_left, planarCross_smul_right, ← rot90_hedgehogTangent,
    planarCross_self_rot90, norm_hedgehogTangent, one_pow, mul_one, norm_smul,
    norm_hedgehogTangent, mul_one, Real.norm_eq_abs, ← sq, ← sq_abs]
  by_cases h0 : |hedgehogRadius p θ| = 0
  · simp [h0]
  · field_simp [h0]

/-- On the convex locus `0 < hedgehogRadius p θ`, the signed curvature equals
`(hedgehogRadius p θ)⁻¹` (equation `(2.3)` of the paper). -/
theorem planarSignedCurvature_hedgehogCurve_of_pos {p : ℝ → ℝ} {θ : ℝ}
    (hp : ContDiffAt ℝ 3 p θ) (hρ : 0 < hedgehogRadius p θ) :
    planarSignedCurvature (hedgehogCurve p) θ = (hedgehogRadius p θ)⁻¹ := by
  rw [planarSignedCurvature_hedgehogCurve hp, abs_of_pos hρ]

/-- At $\alpha = \pi/2$, the evolutoid support function reduces to $p'(\theta - \pi/2)$. -/
@[simp]
theorem evolutoidSupport_pi_div_two (p : ℝ → ℝ) (θ : ℝ) :
    evolutoidSupport (Real.pi / 2) p θ = deriv p (θ - Real.pi / 2) := by
  simp [evolutoidSupport_def]

private lemma hasDerivAt_evolutoidSupport {p : ℝ → ℝ} {θ : ℝ} (α : ℝ)
    (hp1 : DifferentiableAt ℝ p (θ - α)) (hp2 : DifferentiableAt ℝ (deriv p) (θ - α)) :
    HasDerivAt (evolutoidSupport α p)
      (deriv p (θ - α) * Real.cos α + deriv (deriv p) (θ - α) * Real.sin α) θ := by
  have hfun : evolutoidSupport α p = fun φ ↦
      p (φ - α) * Real.cos α + deriv p (φ - α) * Real.sin α :=
    funext fun φ ↦ evolutoidSupport_def α p φ
  rw [hfun]
  exact ((hp1.hasDerivAt.comp_sub_const θ α).mul_const (Real.cos α)).fun_add
    ((hp2.hasDerivAt.comp_sub_const θ α).mul_const (Real.sin α))

/-- The hedgehog with support function `evolutoidSupport α p` (shifted by `α`) parameterizes the
$\alpha$-evolutoid `hedgehogEvolutoid p α` (verifying ``). -/
theorem hedgehogCurve_evolutoidSupport {p : ℝ → ℝ} {θ : ℝ} (α : ℝ)
    (hp1 : DifferentiableAt ℝ p θ) (hp2 : DifferentiableAt ℝ (deriv p) θ) :
    hedgehogCurve (evolutoidSupport α p) (θ + α) = hedgehogEvolutoid p α θ := by
  have hd : deriv (evolutoidSupport α p) (θ + α) =
      deriv p θ * Real.cos α + deriv (deriv p) θ * Real.sin α := by
    have h := (hasDerivAt_evolutoidSupport α (θ := θ + α) (by simpa using hp1)
      (by simpa using hp2)).deriv
    simpa [add_sub_cancel_right] using h
  ext i; fin_cases i
  · change hedgehogCurve (evolutoidSupport α p) (θ + α) 0 = hedgehogEvolutoid p α θ 0
    rw [hedgehogCurve_zero_coord, evolutoidSupport_def, add_sub_cancel_right, hd,
      hedgehogEvolutoid_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hedgehogCurve_zero_coord, hedgehogRadius_def, hedgehogTangent_zero_coord,
      Real.cos_add, Real.sin_add]
    linear_combination (p θ * Real.cos θ - deriv p θ * Real.sin θ) * Real.sin_sq_add_cos_sq α
  · change hedgehogCurve (evolutoidSupport α p) (θ + α) 1 = hedgehogEvolutoid p α θ 1
    rw [hedgehogCurve_one_coord, evolutoidSupport_def, add_sub_cancel_right, hd,
      hedgehogEvolutoid_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hedgehogCurve_one_coord, hedgehogRadius_def, hedgehogTangent_one_coord,
      Real.cos_add, Real.sin_add]
    linear_combination (p θ * Real.sin θ + deriv p θ * Real.cos θ) * Real.sin_sq_add_cos_sq α

private lemma deriv_shift_mul {p : ℝ → ℝ} {c a : ℝ} (h : ∀ θ, p (θ + c) = a * p θ) (θ : ℝ) :
    deriv p (θ + c) = a * deriv p θ := by
  have hcomp : deriv (fun x ↦ p (x + c)) θ = deriv p (θ + c) := deriv_comp_add_const p c θ
  rw [← hcomp, show (fun x ↦ p (x + c)) = fun x ↦ a * p x from funext h, deriv_const_mul_field]

/-- The $\alpha$-evolutoid support function of a smooth $k$-hedgehog is again a smooth
$k$-hedgehog. -/
theorem isKHedgehog_evolutoidSupport {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) (α : ℝ) :
    IsKHedgehog m (evolutoidSupport α p) := by
  rcases (isKHedgehog_def m p).mp hp with ⟨hm, hsmooth, hanti⟩
  rw [isKHedgehog_def]
  refine ⟨hm, ?_, fun θ ↦ ?_⟩
  · have hfun : evolutoidSupport α p = fun θ ↦
        p (θ - α) * Real.cos α + deriv p (θ - α) * Real.sin α :=
      funext fun θ ↦ evolutoidSupport_def α p θ
    rw [hfun]
    have hshift : ContDiff ℝ ∞ (fun θ : ℝ ↦ θ - α) := contDiff_id.sub contDiff_const
    exact ((hsmooth.comp hshift).mul contDiff_const).add
      (((contDiff_deriv_infty hsmooth).comp hshift).mul contDiff_const)
  · rw [evolutoidSupport_def, evolutoidSupport_def,
      show θ + (m : ℝ) * Real.pi - α = (θ - α) + (m : ℝ) * Real.pi by ring,
      hanti (θ - α), deriv_shift_mul hanti (θ - α)]
    ring

/-- **Cauchy's length formula** (``): for a `C²` $2\pi$-periodic support
function `p`,
$\int_0^{2\pi} \rho(\theta)\,\mathrm{d}\theta = \int_0^{2\pi} p(\theta)\,\mathrm{d}\theta$. -/
theorem integral_hedgehogRadius_eq_integral_support {p : ℝ → ℝ}
    (hp : ContDiff ℝ 2 p) (hper : Function.Periodic p (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), hedgehogRadius p θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ := by
  have hfun : hedgehogRadius p = fun θ ↦ p θ + deriv (deriv p) θ :=
    funext fun θ ↦ hedgehogRadius_def p θ
  rw [hfun]
  have hp1 : ContDiff ℝ 1 (deriv p) := contDiff_deriv hp (m := 1) (by norm_num)
  have hp2 : Continuous (deriv (deriv p)) := (contDiff_deriv hp1 (m := 0) (by norm_num)).continuous
  rw [intervalIntegral.integral_add (hp.continuous.intervalIntegrable _ _)
    (hp2.intervalIntegrable _ _),
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hp1.differentiable (by norm_num) x)
      (hp2.intervalIntegrable _ _)]
  have hper' := hper.deriv 0
  simp only [zero_add] at hper'
  rw [hper', sub_self, add_zero]

end HedgehogKinematics

/-! ### Section 4: Oriented Area, Proposition 2.3, and Corollary 2.4 -/

section OrientedAreaAndHedgehogs

/-- Bridge between `orientedArea` on `EuclideanSpace ℝ (Fin 2)` and `TauCeti.signedArea` on `ℂ`. -/
theorem orientedArea_eq_signedArea {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : ∀ t ∈ Set.uIoc a b, DifferentiableAt ℝ f t) :
    orientedArea f a b =
      TauCeti.signedArea (fun t ↦ (f t 0 : ℂ) + (f t 1 : ℂ) * Complex.I) a b := by
  let e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (coordProj 0) + (Complex.I • Complex.ofRealCLM).comp (coordProj 1)
  have he : ∀ v : EuclideanSpace ℝ (Fin 2), e v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := fun v ↦ by
    change (v 0 : ℂ) + Complex.I * (v 1 : ℂ) = _; ring
  have hderiv : ∀ᵐ t, t ∈ Set.uIoc a b →
      HasDerivAt (fun s ↦ (f s 0 : ℂ) + (f s 1 : ℂ) * Complex.I) (e (deriv f t)) t := by
    filter_upwards with t ht
    have hcomp := e.hasFDerivAt.comp_hasDerivAt t (hf t ht).hasDerivAt
    rwa [show (e ∘ f) = fun s ↦ (f s 0 : ℂ) + (f s 1 : ℂ) * Complex.I from
      funext fun s ↦ he (f s)] at hcomp
  rw [TauCeti.signedArea_eq_of_ae_hasDerivAt hderiv, orientedArea_def, one_div, inv_mul_eq_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only
  rw [he, planarCross_def]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

private lemma planarCross_hedgehogCurve_deriv {p : ℝ → ℝ} {θ : ℝ}
    (hp1 : DifferentiableAt ℝ p θ) (hp2 : DifferentiableAt ℝ (deriv p) θ) :
    planarCross (hedgehogCurve p θ) (deriv (hedgehogCurve p) θ) =
      p θ * (p θ + deriv (deriv p) θ) := by
  rw [hedgehogCurve_eq_frame, deriv_hedgehogCurve hp1 hp2, planarCross_add_left,
    planarCross_smul_left, planarCross_smul_right, planarCross_smul_left, planarCross_smul_right,
    planarCross_self, mul_zero, mul_zero, add_zero, ← rot90_hedgehogTangent,
    planarCross_antisymm (rot90 _), planarCross_self_rot90, norm_hedgehogTangent,
    hedgehogRadius_def]
  ring

private lemma integral_comp_sub_periodic {g : ℝ → ℝ} {T : ℝ}
    (hg : Function.Periodic g T) (a : ℝ) :
    ∫ θ in (0 : ℝ)..T, g (θ - a) = ∫ θ in (0 : ℝ)..T, g θ := by
  rw [intervalIntegral.integral_comp_sub_right g a,
    show T - a = (0 - a) + T by ring]
  simpa only [zero_add] using hg.intervalIntegral_add_eq (0 - a) 0

private lemma orientedArea_hedgehogCurve_of_boundary {p : ℝ → ℝ} {a b : ℝ}
    (hp : ContDiff ℝ 2 p) (hbdy : p b * deriv p b = p a * deriv p a) :
    orientedArea (hedgehogCurve p) a b =
      (1 / 2) * ∫ θ in a..b, (p θ ^ 2 - deriv p θ ^ 2) := by
  have hp1 : ContDiff ℝ 1 (deriv p) := contDiff_deriv hp (m := 1) (by norm_num)
  have hp2 : Continuous (deriv (deriv p)) := (contDiff_deriv hp1 (m := 0) (by norm_num)).continuous
  have hc1 : Continuous (fun θ ↦ p θ ^ 2 - deriv p θ ^ 2) :=
    (hp.continuous.pow 2).sub (hp1.continuous.pow 2)
  have hc2 : Continuous (fun θ ↦ deriv p θ ^ 2 + p θ * deriv (deriv p) θ) :=
    (hp1.continuous.pow 2).add (hp.continuous.mul hp2)
  have hFTC : ∫ θ in a..b, (deriv p θ ^ 2 + p θ * deriv (deriv p) θ) = 0 := by
    have hd : ∀ θ ∈ Set.uIcc a b,
        HasDerivAt (fun φ ↦ p φ * deriv p φ) (deriv p θ ^ 2 + p θ * deriv (deriv p) θ) θ := by
      intro θ _
      have h := (hp.differentiable (by norm_num) θ).hasDerivAt.fun_mul
        (hp1.differentiable (by norm_num) θ).hasDerivAt
      rwa [show deriv p θ * deriv p θ + p θ * deriv (deriv p) θ =
        deriv p θ ^ 2 + p θ * deriv (deriv p) θ by ring] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable a b),
      hbdy, sub_self]
  rw [orientedArea_def]
  congr 1
  have hcongr : ∫ θ in a..b, planarCross (hedgehogCurve p θ) (deriv (hedgehogCurve p) θ) =
      ∫ θ in a..b, ((p θ ^ 2 - deriv p θ ^ 2) + (deriv p θ ^ 2 + p θ * deriv (deriv p) θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [planarCross_hedgehogCurve_deriv (hp.differentiable (by norm_num) θ)
        (hp1.differentiable (by norm_num) θ)]; ring
  rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable a b)
    (hc2.intervalIntegrable a b), hFTC, add_zero]

/-- **Oriented area of a $k$-hedgehog** (``) over
$[0, m\pi] = [0, 2k\pi]$. -/
theorem orientedArea_hedgehogCurve_eq_mul_pi {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    orientedArea (hedgehogCurve p) 0 ((m : ℝ) * Real.pi) =
      (1 / 2) * ∫ θ in (0 : ℝ)..((m : ℝ) * Real.pi), (p θ ^ 2 - deriv p θ ^ 2) := by
  rcases (isKHedgehog_def m p).mp hp with ⟨_, hsmooth, hanti⟩
  have hbdy : p ((m : ℝ) * Real.pi) * deriv p ((m : ℝ) * Real.pi) = p 0 * deriv p 0 := by
    have h1 := hanti 0; have h2 := deriv_shift_mul hanti 0
    simp only [zero_add] at h1 h2; rw [h1, h2]
    have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination (p 0 * deriv p 0) * hsq
  exact orientedArea_hedgehogCurve_of_boundary (hsmooth.of_le (by simp)) hbdy

/-- **Oriented area of a $k$-hedgehog** over one orientable period `[0, hedgehogPeriod m]`. -/
theorem orientedArea_hedgehogCurve {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    orientedArea (hedgehogCurve p) 0 (hedgehogPeriod m) =
      (1 / 2) * ∫ θ in (0 : ℝ)..(hedgehogPeriod m), (p θ ^ 2 - deriv p θ ^ 2) := by
  have hper := hp.periodic
  have h1 := hper 0; have h2 := hper.deriv 0
  simp only [zero_add] at h1 h2
  exact orientedArea_hedgehogCurve_of_boundary (((isKHedgehog_def m p).mp hp).2.1.of_le (by simp))
    (by rw [h1, h2])

private lemma periodic_sq_sub_deriv_sq {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    Function.Periodic (fun θ ↦ p θ ^ 2 - deriv p θ ^ 2) ((m : ℝ) * Real.pi) := by
  have hanti := ((isKHedgehog_def m p).mp hp).2.2
  intro θ; dsimp only
  rw [hanti θ, deriv_shift_mul hanti θ, mul_pow, mul_pow]
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsq, one_mul, one_mul]

private lemma periodic_deriv_sq_sub_deriv2_sq {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    Function.Periodic (fun θ ↦ deriv p θ ^ 2 - deriv (deriv p) θ ^ 2) ((m : ℝ) * Real.pi) := by
  have h1 := deriv_shift_mul ((isKHedgehog_def m p).mp hp).2.2
  intro θ; dsimp only
  rw [h1 θ, deriv_shift_mul h1 θ, mul_pow, mul_pow]
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsq, one_mul, one_mul]

/-- Explicit integral formula for the oriented area of the evolute ($\pi/2$-evolutoid) of a
smooth $k$-hedgehog over $[0, m\pi]$. -/
theorem orientedArea_evoluteSupport {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    orientedArea (hedgehogCurve (evolutoidSupport (Real.pi / 2) p)) 0 ((m : ℝ) * Real.pi) =
      (1 / 2) * ∫ θ in (0 : ℝ)..((m : ℝ) * Real.pi),
        (deriv p θ ^ 2 - deriv (deriv p) θ ^ 2) := by
  have hsmooth := ((isKHedgehog_def m p).mp hp).2.1
  have hp1 : ContDiff ℝ ∞ (deriv p) := contDiff_deriv_infty hsmooth
  rw [orientedArea_hedgehogCurve_eq_mul_pi (isKHedgehog_evolutoidSupport hp (Real.pi / 2))]
  congr 1
  have hcongr : ∀ θ : ℝ,
      evolutoidSupport (Real.pi / 2) p θ ^ 2 - deriv (evolutoidSupport (Real.pi / 2) p) θ ^ 2 =
        deriv p (θ - Real.pi / 2) ^ 2 - deriv (deriv p) (θ - Real.pi / 2) ^ 2 := fun θ ↦ by
    have hd := (hasDerivAt_evolutoidSupport (Real.pi / 2) (θ := θ)
      (hsmooth.differentiable (by simp) _) (hp1.differentiable (by simp) _)).deriv
    simp only [Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two, mul_one, zero_add] at hd
    rw [evolutoidSupport_pi_div_two, hd]
  rw [intervalIntegral.integral_congr fun θ _ ↦ hcongr θ]
  exact integral_comp_sub_periodic (periodic_deriv_sq_sub_deriv2_sq hp) (Real.pi / 2)

/-- **Proposition 2.3** (``), support-function form: For a smooth
$k$-hedgehog `p` ($m = 2k$) and any $\alpha \in \mathbb{R}$,
$\widetilde{A}_{\mathcal{E}_\alpha(\mathcal{C})} = \widetilde{A}_{\mathcal{C}}\cos^2\alpha +
\widetilde{A}_{\mathcal{E}_{\pi/2}(\mathcal{C})}\sin^2\alpha$. -/
theorem orientedArea_evolutoidSupport {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) (α : ℝ) :
    orientedArea (hedgehogCurve (evolutoidSupport α p)) 0 ((m : ℝ) * Real.pi) =
      orientedArea (hedgehogCurve p) 0 ((m : ℝ) * Real.pi) * Real.cos α ^ 2 +
        orientedArea (hedgehogCurve (evolutoidSupport (Real.pi / 2) p)) 0 ((m : ℝ) * Real.pi) *
          Real.sin α ^ 2 := by
  have hsmooth := ((isKHedgehog_def m p).mp hp).2.1
  have hp1 : ContDiff ℝ ∞ (deriv p) := contDiff_deriv_infty hsmooth
  have hp2 : ContDiff ℝ ∞ (deriv (deriv p)) := contDiff_deriv_infty hp1
  rw [orientedArea_hedgehogCurve_eq_mul_pi (isKHedgehog_evolutoidSupport hp α),
    orientedArea_hedgehogCurve_eq_mul_pi hp, orientedArea_evoluteSupport hp]
  have hdecomp : ∀ θ : ℝ,
      evolutoidSupport α p θ ^ 2 - deriv (evolutoidSupport α p) θ ^ 2 =
        (Real.cos α ^ 2 * (p (θ - α) ^ 2 - deriv p (θ - α) ^ 2) +
          Real.sin α ^ 2 * (deriv p (θ - α) ^ 2 - deriv (deriv p) (θ - α) ^ 2)) +
          Real.sin α * Real.cos α *
            (2 * p (θ - α) * deriv p (θ - α) - 2 * deriv p (θ - α) * deriv (deriv p) (θ - α)) :=
    fun θ ↦ by
      rw [evolutoidSupport_def, (hasDerivAt_evolutoidSupport α (θ := θ)
        (hsmooth.differentiable (by simp) _) (hp1.differentiable (by simp) _)).deriv]; ring
  rw [intervalIntegral.integral_congr fun θ _ ↦ hdecomp θ]
  have hc_sub : Continuous (fun θ : ℝ ↦ θ - α) := continuous_id.sub continuous_const
  have hi1 : IntervalIntegrable
      (fun θ ↦ Real.cos α ^ 2 * (p (θ - α) ^ 2 - deriv p (θ - α) ^ 2))
      volume 0 ((m : ℝ) * Real.pi) :=
    (continuous_const.mul (((hsmooth.continuous.comp hc_sub).pow 2).sub
      ((hp1.continuous.comp hc_sub).pow 2))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ ↦ Real.sin α ^ 2 * (deriv p (θ - α) ^ 2 - deriv (deriv p) (θ - α) ^ 2))
      volume 0 ((m : ℝ) * Real.pi) :=
    (continuous_const.mul (((hp1.continuous.comp hc_sub).pow 2).sub
      ((hp2.continuous.comp hc_sub).pow 2))).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun θ ↦ Real.sin α * Real.cos α *
        (2 * p (θ - α) * deriv p (θ - α) - 2 * deriv p (θ - α) * deriv (deriv p) (θ - α)))
      volume 0 ((m : ℝ) * Real.pi) :=
    (continuous_const.mul (((continuous_const.mul (hsmooth.continuous.comp hc_sub)).mul
      (hp1.continuous.comp hc_sub)).sub ((continuous_const.mul (hp1.continuous.comp hc_sub)).mul
        (hp2.continuous.comp hc_sub)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  have hcross_zero :
      ∫ θ in (0 : ℝ)..((m : ℝ) * Real.pi),
        Real.sin α * Real.cos α *
          (2 * p (θ - α) * deriv p (θ - α) - 2 * deriv p (θ - α) * deriv (deriv p) (θ - α)) =
        0 := by
    let F : ℝ → ℝ := fun θ ↦ Real.sin α * Real.cos α * (p (θ - α) ^ 2 - deriv p (θ - α) ^ 2)
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) ((m : ℝ) * Real.pi), HasDerivAt F
        (Real.sin α * Real.cos α *
          (2 * p (θ - α) * deriv p (θ - α) - 2 * deriv p (θ - α) * deriv (deriv p) (θ - α))) θ :=
      fun θ _ ↦ by
        have h1 := ((hsmooth.differentiable (by simp) _).hasDerivAt.comp_sub_const θ α).fun_pow 2
        have h2 := ((hp1.differentiable (by simp) _).hasDerivAt.comp_sub_const θ α).fun_pow 2
        have h3 := (h1.fun_sub h2).const_mul (Real.sin α * Real.cos α)
        rwa [show Real.sin α * Real.cos α *
            (((2 : ℕ) : ℝ) * p (θ - α) ^ (2 - 1) * deriv p (θ - α) -
              ((2 : ℕ) : ℝ) * deriv p (θ - α) ^ (2 - 1) * deriv (deriv p) (θ - α)) =
            Real.sin α * Real.cos α *
              (2 * p (θ - α) * deriv p (θ - α) -
                2 * deriv p (θ - α) * deriv (deriv p) (θ - α)) by norm_num] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi3]
    have hper := periodic_sq_sub_deriv_sq hp (0 - α)
    simp only [F, show (m : ℝ) * Real.pi - α = (0 - α) + (m : ℝ) * Real.pi by ring, hper, sub_self]
  rw [hcross_zero, add_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_comp_sub_periodic (periodic_sq_sub_deriv_sq hp) α,
    integral_comp_sub_periodic (periodic_deriv_sq_sub_deriv2_sq hp) α]
  ring

/-- The oriented area of `hedgehogEvolutoid p α` agrees with that of the shifted support curve
`hedgehogCurve (evolutoidSupport α p)`. -/
theorem orientedArea_hedgehogEvolutoid_eq_evolutoidSupport {m : ℕ} {p : ℝ → ℝ}
    (hp : IsKHedgehog m p) (α : ℝ) :
    orientedArea (hedgehogEvolutoid p α) 0 ((m : ℝ) * Real.pi) =
      orientedArea (hedgehogCurve (evolutoidSupport α p)) 0 ((m : ℝ) * Real.pi) := by
  have hsmooth := ((isKHedgehog_def m p).mp hp).2.1
  have hp1 : ContDiff ℝ ∞ (deriv p) := contDiff_deriv_infty hsmooth
  set q := evolutoidSupport α p
  rcases (isKHedgehog_def m q).mp (isKHedgehog_evolutoidSupport hp α) with ⟨_, hq_smooth, hq_anti⟩
  have hq1 : ContDiff ℝ ∞ (deriv q) := contDiff_deriv_infty hq_smooth
  have hfun : hedgehogEvolutoid p α = fun θ ↦ hedgehogCurve q (θ + α) :=
    funext fun θ ↦ (hedgehogCurve_evolutoidSupport α (hsmooth.differentiable (by simp) θ)
      (hp1.differentiable (by simp) θ)).symm
  have hd : ∀ θ : ℝ, deriv (hedgehogEvolutoid p α) θ = deriv (hedgehogCurve q) (θ + α) :=
    fun θ ↦ by rw [hfun]; exact deriv_comp_add_const (hedgehogCurve q) α θ
  have hper_cross : Function.Periodic
      (fun u ↦ planarCross (hedgehogCurve q u) (deriv (hedgehogCurve q) u))
      ((m : ℝ) * Real.pi) := by
    intro u; dsimp only
    rw [planarCross_hedgehogCurve_deriv (hq_smooth.differentiable (by simp) _)
        (hq1.differentiable (by simp) _),
      planarCross_hedgehogCurve_deriv (hq_smooth.differentiable (by simp) u)
        (hq1.differentiable (by simp) u),
      hq_anti u, deriv_shift_mul (deriv_shift_mul hq_anti) u]
    have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination (q u * (q u + deriv (deriv q) u)) * hsq
  rw [orientedArea_def, orientedArea_def]
  congr 1
  have hcongr : ∫ θ in (0 : ℝ)..((m : ℝ) * Real.pi),
      planarCross (hedgehogEvolutoid p α θ) (deriv (hedgehogEvolutoid p α) θ) =
      ∫ θ in (0 : ℝ)..((m : ℝ) * Real.pi),
        planarCross (hedgehogCurve q (θ - (-α))) (deriv (hedgehogCurve q) (θ - (-α))) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [sub_neg_eq_add, hd θ, congr_fun hfun θ]
  rw [hcongr]
  exact integral_comp_sub_periodic hper_cross (-α)

/-- **Proposition 2.3** (``), evolutoid-curve form:
$\widetilde{A}_{\mathcal{E}_\alpha(\mathcal{C})} = \widetilde{A}_{\mathcal{C}}\cos^2\alpha +
\widetilde{A}_{\mathcal{E}_{\pi/2}(\mathcal{C})}\sin^2\alpha$. -/
theorem orientedArea_hedgehogEvolutoid {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) (α : ℝ) :
    orientedArea (hedgehogEvolutoid p α) 0 ((m : ℝ) * Real.pi) =
      orientedArea (hedgehogCurve p) 0 ((m : ℝ) * Real.pi) * Real.cos α ^ 2 +
        orientedArea (hedgehogEvolutoid p (Real.pi / 2)) 0 ((m : ℝ) * Real.pi) *
          Real.sin α ^ 2 := by
  rw [orientedArea_hedgehogEvolutoid_eq_evolutoidSupport hp α,
    orientedArea_hedgehogEvolutoid_eq_evolutoidSupport hp (Real.pi / 2)]
  exact orientedArea_evolutoidSupport hp α

/-- A hedgehog curve parameterizes a circle (possibly degenerate of radius `0`) if and only if its
support function has the first-harmonic form $p(\theta) = c + a\cos\theta + b\sin\theta$. -/
theorem isCircle_hedgehogCurve_iff {p : ℝ → ℝ} :
    (∃ (center : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      ∀ θ, hedgehogCurve p θ = center + R • (-hedgehogNormal θ)) ↔
      ∃ c a b : ℝ, ∀ θ, p θ = c + a * Real.cos θ + b * Real.sin θ := by
  constructor
  · rintro ⟨center, R, hcirc⟩
    refine ⟨R, center 0, center 1, fun θ ↦ ?_⟩
    have h0 : p θ * Real.cos θ - deriv p θ * Real.sin θ = center 0 + R * Real.cos θ := by
      simpa [hedgehogCurve_zero_coord, hedgehogNormal_zero_coord] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hcirc θ)
    have h1 : p θ * Real.sin θ + deriv p θ * Real.cos θ = center 1 + R * Real.sin θ := by
      simpa [hedgehogCurve_one_coord, hedgehogNormal_one_coord] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hcirc θ)
    linear_combination Real.cos θ * h0 + Real.sin θ * h1 +
      (R - p θ) * Real.sin_sq_add_cos_sq θ
  · rintro ⟨c, a, b, hp⟩
    refine ⟨WithLp.toLp 2 ![a, b], c, fun θ ↦ ?_⟩
    have hdp : deriv p θ = -a * Real.sin θ + b * Real.cos θ := by
      rw [show p = fun φ ↦ c + a * Real.cos φ + b * Real.sin φ from funext hp]
      have h := ((hasDerivAt_const θ c).fun_add
        ((Real.hasDerivAt_cos θ).const_mul a)).fun_add ((Real.hasDerivAt_sin θ).const_mul b)
      rw [h.deriv]; ring
    ext i; fin_cases i
    · change hedgehogCurve p θ 0 = (WithLp.toLp 2 ![a, b] + c • (-hedgehogNormal θ)) 0
      rw [hedgehogCurve_zero_coord, hp θ, hdp]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        hedgehogNormal_zero_coord, Matrix.cons_val_zero, neg_neg]
      linear_combination a * Real.sin_sq_add_cos_sq θ
    · change hedgehogCurve p θ 1 = (WithLp.toLp 2 ![a, b] + c • (-hedgehogNormal θ)) 1
      rw [hedgehogCurve_one_coord, hp θ, hdp]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        hedgehogNormal_one_coord, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
      linear_combination b * Real.sin_sq_add_cos_sq θ

private lemma harmonic_ode_solution {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hode : ∀ θ, deriv (deriv (deriv p)) θ + deriv p θ = 0) :
    ∃ c a b : ℝ, ∀ θ, p θ = c + a * Real.cos θ + b * Real.sin θ := by
  set q := deriv p
  have hq : ContDiff ℝ ∞ q := contDiff_deriv_infty hp
  have hq1 : ContDiff ℝ ∞ (deriv q) := contDiff_deriv_infty hq
  let A : ℝ → ℝ := fun θ ↦ -(q θ * Real.sin θ + deriv q θ * Real.cos θ)
  let B : ℝ → ℝ := fun θ ↦ q θ * Real.cos θ - deriv q θ * Real.sin θ
  have hA_const : ∀ θ, A θ = A 0 := fun θ ↦ is_const_of_deriv_eq_zero
    ((((hq.mul Real.contDiff_sin).add (hq1.mul Real.contDiff_cos)).neg).differentiable (by simp))
    (fun φ ↦ by
      have h1 := (hq.differentiable (by simp) φ).hasDerivAt.fun_mul (Real.hasDerivAt_sin φ)
      have h2 := (hq1.differentiable (by simp) φ).hasDerivAt.fun_mul (Real.hasDerivAt_cos φ)
      rw [(h1.fun_add h2).fun_neg.deriv]
      linear_combination -Real.cos φ * hode φ) θ 0
  have hB_const : ∀ θ, B θ = B 0 := fun θ ↦ is_const_of_deriv_eq_zero
    (((hq.mul Real.contDiff_cos).sub (hq1.mul Real.contDiff_sin)).differentiable (by simp))
    (fun φ ↦ by
      have h1 := (hq.differentiable (by simp) φ).hasDerivAt.fun_mul (Real.hasDerivAt_cos φ)
      have h2 := (hq1.differentiable (by simp) φ).hasDerivAt.fun_mul (Real.hasDerivAt_sin φ)
      rw [(h1.fun_sub h2).deriv]
      linear_combination -Real.sin φ * hode φ) θ 0
  set a := A 0; set b := B 0
  have hq_eq : ∀ θ, deriv p θ = -a * Real.sin θ + b * Real.cos θ := fun θ ↦ by
    have hA := hA_const θ; have hB := hB_const θ
    simp only [A, B, a, b] at hA hB ⊢
    linear_combination -Real.sin θ * hA + Real.cos θ * hB - q θ * Real.sin_sq_add_cos_sq θ
  let r : ℝ → ℝ := fun θ ↦ p θ - (a * Real.cos θ + b * Real.sin θ)
  have hr_const : ∀ θ, r θ = r 0 := fun θ ↦ is_const_of_deriv_eq_zero
    ((hp.sub ((contDiff_const.mul Real.contDiff_cos).add
      (contDiff_const.mul Real.contDiff_sin))).differentiable (by simp))
    (fun φ ↦ by
      rw [((hp.differentiable (by simp) φ).hasDerivAt.fun_sub
        (((Real.hasDerivAt_cos φ).const_mul a).fun_add
          ((Real.hasDerivAt_sin φ).const_mul b))).deriv, hq_eq φ]; ring) θ 0
  refine ⟨r 0, a, b, fun θ ↦ ?_⟩
  have hr := hr_const θ; simp only [r] at hr; linarith

private lemma iteratedDeriv_ofReal_complex {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    ∀ j : ℕ, iteratedDeriv j (fun θ : ℝ ↦ Complex.ofReal (p θ)) =
      fun θ ↦ Complex.ofReal (iteratedDeriv j p θ) := by
  intro j
  induction j with
  | zero => ext θ; simp
  | succ j ih =>
    ext θ
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    have hd : DifferentiableAt ℝ (iteratedDeriv j p) θ :=
      hp.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) θ
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hd.hasDerivAt).deriv

private lemma fourierCoeffOn_twoPi_iteratedDeriv {p : ℝ → ℝ} (hp : IsKHedgehog 2 p)
    (j : ℕ) (n : ℤ) :
    fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos)
        (iteratedDeriv j (fun θ : ℝ ↦ Complex.ofReal (p θ))) n =
      (Complex.I * n) ^ j *
        fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos)
          (fun θ : ℝ ↦ Complex.ofReal (p θ)) n := by
  rcases (isKHedgehog_def 2 p).mp hp with ⟨_, hsmooth, hanti⟩
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hpC_smooth : ContDiff ℝ ∞ (fun θ : ℝ ↦ Complex.ofReal (p θ)) :=
    Complex.ofRealCLM.contDiff.comp hsmooth
  have hpC_per : Function.Periodic (fun θ : ℝ ↦ Complex.ofReal (p θ)) (2 * Real.pi) := fun θ ↦ by
    have h := hanti θ
    have hpow : (-1 : ℝ) ^ (2 : ℕ) = 1 := by norm_num
    simp only [Nat.cast_ofNat, hpow, one_mul] at h
    exact congr_arg Complex.ofReal h
  have h := TauCeti.fourierCoeffOn_iteratedDeriv (T := 2 * Real.pi) (k := j)
    (hpC_smooth.of_le (by simp)) hpC_per 0 n le_rfl
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsimp : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (n : ℂ) := by
    rw [show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; rfl]
    field_simp [hpi]
  rwa [hsimp] at h

private lemma hasSum_evoluteArea_fourier {p : ℝ → ℝ} (hp : IsKHedgehog 2 p) :
    let hpos : (0 : ℝ) < 0 + 2 * Real.pi := lt_add_of_pos_right 0 Real.two_pi_pos
    let c : ℤ → ℂ := fun n ↦ fourierCoeffOn hpos (fun θ : ℝ ↦ Complex.ofReal (p θ)) n
    HasSum (fun n : ℤ ↦ ((n : ℝ) ^ 4 - (n : ℝ) ^ 2) * ‖c n‖ ^ 2)
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (deriv p) θ ^ 2 - deriv p θ ^ 2)) := by
  have hsmooth := ((isKHedgehog_def 2 p).mp hp).2.1
  set hpos : (0 : ℝ) < 0 + 2 * Real.pi := lt_add_of_pos_right 0 Real.two_pi_pos
  set pC : ℝ → ℂ := fun θ ↦ Complex.ofReal (p θ)
  have hpC_smooth : ContDiff ℝ ∞ pC := Complex.ofRealCLM.contDiff.comp hsmooth
  have hmemLp : ∀ j : ℕ,
      MemLp (iteratedDeriv j pC) 2 (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi))) := by
    intro j
    have hcont : ContinuousOn (iteratedDeriv j pC) (Set.uIcc 0 (0 + 2 * Real.pi)) :=
      (hpC_smooth.continuous_iteratedDeriv j (by simp)).continuousOn
    exact (hcont.memLp_top_restrict_of_subset_isCompact isCompact_uIcc measurableSet_Ioc
      (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc)).mono_exponent le_top
  have hsum1 := hasSum_sq_fourierCoeffOn hpos (hmemLp 1)
  have hsum2 := hasSum_sq_fourierCoeffOn hpos (hmemLp 2)
  have hterm1 : (fun n : ℤ ↦ ‖fourierCoeffOn hpos (iteratedDeriv 1 pC) n‖ ^ 2) =
      fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖fourierCoeffOn hpos pC n‖ ^ 2 := by
    ext n
    rw [fourierCoeffOn_twoPi_iteratedDeriv hp 1 n, pow_one, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_intCast, mul_pow, sq_abs]
  have hterm2 : (fun n : ℤ ↦ ‖fourierCoeffOn hpos (iteratedDeriv 2 pC) n‖ ^ 2) =
      fun n : ℤ ↦ (n : ℝ) ^ 4 * ‖fourierCoeffOn hpos pC n‖ ^ 2 := by
    ext n
    rw [fourierCoeffOn_twoPi_iteratedDeriv hp 2 n, norm_mul, norm_pow, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_intCast, mul_pow, ← pow_mul,
      show |(n : ℝ)| ^ (2 * 2) = (n : ℝ) ^ 4 by rw [pow_mul, sq_abs]; ring]
  have hint1 : ((0 + 2 * Real.pi - 0)⁻¹ •
      ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), ‖iteratedDeriv 1 pC θ‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv p θ ^ 2 := by
    simp only [zero_add, sub_zero, smul_eq_mul]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [iteratedDeriv_ofReal_complex hsmooth 1, iteratedDeriv_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
  have hint2 : ((0 + 2 * Real.pi - 0)⁻¹ •
      ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), ‖iteratedDeriv 2 pC θ‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv p) θ ^ 2 := by
    simp only [zero_add, sub_zero, smul_eq_mul]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [iteratedDeriv_ofReal_complex hsmooth 2, iteratedDeriv_succ, iteratedDeriv_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hterm1, hint1] at hsum1; rw [hterm2, hint2] at hsum2
  have hp1 : ContDiff ℝ ∞ (deriv p) := contDiff_deriv_infty hsmooth
  have hp2 : ContDiff ℝ ∞ (deriv (deriv p)) := contDiff_deriv_infty hp1
  have hi1 : IntervalIntegrable (fun θ ↦ deriv p θ ^ 2) volume 0 (2 * Real.pi) :=
    (hp1.continuous.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ deriv (deriv p) θ ^ 2) volume 0 (2 * Real.pi) :=
    (hp2.continuous.pow 2).intervalIntegrable _ _
  convert hsum2.sub hsum1 using 1
  · ext n; ring
  · rw [intervalIntegral.integral_sub hi2 hi1, mul_sub]

private lemma fourier_weight_nonneg (n : ℤ) : 0 ≤ (n : ℝ) ^ 4 - (n : ℝ) ^ 2 := by
  have h : (n : ℝ) ^ 4 - (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by ring
  rw [h]
  rcases eq_or_ne n 0 with rfl | hn0
  · norm_num
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    exact mul_nonneg (sq_nonneg _) (by nlinarith [sq_abs (n : ℝ)])

private lemma fourier_weight_pos {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (hm1 : n ≠ -1) :
    0 < (n : ℝ) ^ 4 - (n : ℝ) ^ 2 := by
  have habs : (2 : ℤ) ≤ |n| := by
    rcases le_or_gt 0 n with hn | hn
    · rw [abs_of_nonneg hn]; omega
    · rw [abs_of_neg hn]; omega
  have habsR : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast habs
  have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
  nlinarith

/-- The oriented area of the evolute of a smooth $1$-hedgehog is non-positive. -/
theorem orientedArea_evolute_oneHedgehog_nonpos {p : ℝ → ℝ} (hp : IsKHedgehog 2 p) :
    orientedArea (hedgehogCurve (evolutoidSupport (Real.pi / 2) p)) 0 (2 * Real.pi) ≤ 0 := by
  have hev := orientedArea_evoluteSupport hp
  simp only [Nat.cast_ofNat] at hev; rw [hev]
  have hnonneg := (hasSum_evoluteArea_fourier hp).nonneg fun n ↦
    mul_nonneg (fourier_weight_nonneg n) (sq_nonneg _)
  have hint := nonneg_of_mul_nonneg_right hnonneg (inv_pos.mpr Real.two_pi_pos)
  have hneg : ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv p θ ^ 2 - deriv (deriv p) θ ^ 2) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (deriv p) θ ^ 2 - deriv p θ ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  linarith

/-- The oriented area of the evolute of a smooth $1$-hedgehog vanishes if and only if its support
function has the first-harmonic form $p(\theta) = c + a\cos\theta + b\sin\theta$. -/
theorem orientedArea_evolute_oneHedgehog_eq_zero_iff {p : ℝ → ℝ} (hp : IsKHedgehog 2 p) :
    orientedArea (hedgehogCurve (evolutoidSupport (Real.pi / 2) p)) 0 (2 * Real.pi) = 0 ↔
      ∃ c a b : ℝ, ∀ θ, p θ = c + a * Real.cos θ + b * Real.sin θ := by
  rcases (isKHedgehog_def 2 p).mp hp with ⟨_, hsmooth, hanti⟩
  have hev := orientedArea_evoluteSupport hp
  simp only [Nat.cast_ofNat] at hev; rw [hev]
  constructor
  · intro hzero
    have hsum := hasSum_evoluteArea_fourier hp
    set hpos : (0 : ℝ) < 0 + 2 * Real.pi := lt_add_of_pos_right 0 Real.two_pi_pos
    set pC : ℝ → ℂ := fun θ ↦ Complex.ofReal (p θ)
    have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (deriv p) θ ^ 2 - deriv p θ ^ 2) = 0 := by
      have hneg : ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv p θ ^ 2 - deriv (deriv p) θ ^ 2) =
          -(∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (deriv p) θ ^ 2 - deriv p θ ^ 2)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun θ _ ↦ by ring
      linarith
    rw [hint0, mul_zero] at hsum
    have hcoeff0 : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → n ≠ -1 → fourierCoeffOn hpos pC n = 0 := by
      intro n h0 h1 hm1
      have hle := hsum.summable.le_tsum n fun k _ ↦
        mul_nonneg (fourier_weight_nonneg k) (sq_nonneg _)
      rw [hsum.tsum_eq] at hle
      have hge := mul_nonneg (fourier_weight_nonneg n) (sq_nonneg ‖fourierCoeffOn hpos pC n‖)
      have hn0 : ((n : ℝ) ^ 4 - (n : ℝ) ^ 2) * ‖fourierCoeffOn hpos pC n‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hn0).resolve_left (fourier_weight_pos h0 h1 hm1).ne'))
    have hpC_smooth : ContDiff ℝ ∞ pC := Complex.ofRealCLM.contDiff.comp hsmooth
    have hpC_per : Function.Periodic pC (2 * Real.pi) := fun θ ↦ by
      have h := hanti θ; have hpow : (-1 : ℝ) ^ (2 : ℕ) = 1 := by norm_num
      simp only [Nat.cast_ofNat, hpow, one_mul] at h
      exact congr_arg Complex.ofReal h
    let hfun : ℝ → ℂ := fun θ ↦ iteratedDeriv 3 pC θ + iteratedDeriv 1 pC θ
    have hfun_coeff : ∀ n : ℤ,
        fourierCoeffOn hpos hfun n = fourierCoeffOn hpos (fun _ ↦ (0 : ℂ)) n := by
      intro n
      rw [show fourierCoeffOn hpos (fun _ ↦ (0 : ℂ)) n = 0 by simp [fourierCoeffOn_eq_integral],
        TauCeti.fourierCoeffOn_add hpos
          ((hpC_smooth.continuous_iteratedDeriv 3 (by simp)).intervalIntegrable _ _)
          ((hpC_smooth.continuous_iteratedDeriv 1 (by simp)).intervalIntegrable _ _),
        fourierCoeffOn_twoPi_iteratedDeriv hp 3 n, fourierCoeffOn_twoPi_iteratedDeriv hp 1 n]
      by_cases h0 : n = 0
      · subst h0; simp
      by_cases h1 : n = 1
      · subst h1; simp [pow_succ]
      by_cases hm1 : n = -1
      · subst hm1; simp [pow_succ]
      rw [hcoeff0 n h0 h1 hm1, mul_zero, mul_zero, add_zero]
    have heq_Icc := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq hpos
      ((hpC_smooth.continuous_iteratedDeriv 3 (by simp)).add
        (hpC_smooth.continuous_iteratedDeriv 1 (by simp))).continuousOn
      continuousOn_const hfun_coeff
    have hfun_per : Function.Periodic hfun (2 * Real.pi) :=
      (hpC_per.iteratedDeriv 3).add (hpC_per.iteratedDeriv 1)
    have hode : ∀ θ : ℝ, deriv (deriv (deriv p)) θ + deriv p θ = 0 := by
      intro θ
      set k : ℤ := ⌊θ / (2 * Real.pi)⌋
      have hk_mem : θ - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (0 + 2 * Real.pi) := by
        rw [zero_add]
        have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        constructor <;> linarith
      have h0 : hfun (θ - (k : ℝ) * (2 * Real.pi)) = 0 := heq_Icc hk_mem
      have hper_k : hfun (θ - (k : ℝ) * (2 * Real.pi)) = hfun θ := by
        conv_rhs => rw [show θ = (θ - (k : ℝ) * (2 * Real.pi)) + k • (2 * Real.pi) by
          simp only [zsmul_eq_mul]; ring]
        exact (hfun_per.zsmul k _).symm
      rw [hper_k] at h0
      have hre := congr_arg Complex.re h0
      dsimp only [hfun, pC] at hre
      rw [iteratedDeriv_ofReal_complex hsmooth 3, iteratedDeriv_ofReal_complex hsmooth 1] at hre
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re, iteratedDeriv_succ,
        iteratedDeriv_zero] at hre
      exact hre
    exact harmonic_ode_solution hsmooth hode
  · rintro ⟨c, a, b, hform⟩
    have hd1 : ∀ θ, deriv p θ = -a * Real.sin θ + b * Real.cos θ := fun θ ↦ by
      rw [show p = fun φ ↦ c + a * Real.cos φ + b * Real.sin φ from funext hform]
      have h := ((hasDerivAt_const θ c).fun_add
        ((Real.hasDerivAt_cos θ).const_mul a)).fun_add ((Real.hasDerivAt_sin θ).const_mul b)
      rw [h.deriv]; ring
    have hd2 : ∀ θ, deriv (deriv p) θ = -a * Real.cos θ - b * Real.sin θ := fun θ ↦ by
      rw [show deriv p = fun φ ↦ -a * Real.sin φ + b * Real.cos φ from funext hd1]
      have h := ((Real.hasDerivAt_sin θ).const_mul (-a)).fun_add
        ((Real.hasDerivAt_cos θ).const_mul b)
      rw [h.deriv]; ring
    have hd3 : ∀ θ, deriv (deriv (deriv p)) θ = -deriv p θ := fun θ ↦ by
      rw [show deriv (deriv p) = fun φ ↦ -a * Real.cos φ - b * Real.sin φ from funext hd2, hd1 θ]
      have h := ((Real.hasDerivAt_cos θ).const_mul (-a)).fun_sub
        ((Real.hasDerivAt_sin θ).const_mul b)
      rw [h.deriv]; ring
    have hp1 : ContDiff ℝ ∞ (deriv p) := contDiff_deriv_infty hsmooth
    have hp2 : ContDiff ℝ ∞ (deriv (deriv p)) := contDiff_deriv_infty hp1
    have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv p θ ^ 2 - deriv (deriv p) θ ^ 2) = 0 := by
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun φ ↦ -(deriv p φ * deriv (deriv p) φ))
            (deriv p θ ^ 2 - deriv (deriv p) θ ^ 2) θ := fun θ _ ↦ by
        have h := ((hp1.differentiable (by simp) θ).hasDerivAt.fun_mul
          (hp2.differentiable (by simp) θ).hasDerivAt).fun_neg
        rwa [show -(deriv (deriv p) θ * deriv (deriv p) θ +
          deriv p θ * deriv (deriv (deriv p)) θ) =
          deriv p θ ^ 2 - deriv (deriv p) θ ^ 2 by rw [hd3 θ]; ring] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((hp1.continuous.pow 2).sub (hp2.continuous.pow 2)).intervalIntegrable _ _)]
      simp [hd1, hd2]
    rw [hint, mul_zero]

/-- Geometric circle equivalence for the vanishing of the evolute oriented area of a
$1$-hedgehog. -/
theorem orientedArea_evolute_oneHedgehog_eq_zero_iff_circle {p : ℝ → ℝ} (hp : IsKHedgehog 2 p) :
    orientedArea (hedgehogCurve (evolutoidSupport (Real.pi / 2) p)) 0 (2 * Real.pi) = 0 ↔
      ∃ (center : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        ∀ θ, hedgehogCurve p θ = center + R • (-hedgehogNormal θ) := by
  rw [orientedArea_evolute_oneHedgehog_eq_zero_iff hp, isCircle_hedgehogCurve_iff]

/-- **Corollary 2.4 (inequality)**: For every smooth $1$-hedgehog `p` and every angle $\alpha$,
$\widetilde{A}_{\mathcal{E}_\alpha(\mathcal{C})} \le \widetilde{A}_{\mathcal{C}}\cos^2\alpha$. -/
theorem orientedArea_evolutoid_oneHedgehog_le {p : ℝ → ℝ} (hp : IsKHedgehog 2 p) (α : ℝ) :
    orientedArea (hedgehogEvolutoid p α) 0 (2 * Real.pi) ≤
      orientedArea (hedgehogCurve p) 0 (2 * Real.pi) * Real.cos α ^ 2 := by
  have hprop := orientedArea_hedgehogEvolutoid hp α
  have hev2 := orientedArea_hedgehogEvolutoid_eq_evolutoidSupport hp (Real.pi / 2)
  simp only [Nat.cast_ofNat] at hprop hev2
  rw [hprop, hev2]
  have hmul := mul_nonpos_of_nonpos_of_nonneg (orientedArea_evolute_oneHedgehog_nonpos hp)
    (sq_nonneg (Real.sin α))
  linarith

/-- **Corollary 2.4 (equality, support-function form)**: For a smooth $1$-hedgehog `p` and
$\alpha \in (0, \pi)$, equality $\widetilde{A}_{\mathcal{E}_\alpha(\mathcal{C})} =
\widetilde{A}_{\mathcal{C}}\cos^2\alpha$ holds if and only if
$p(\theta) = c + a\cos\theta + b\sin\theta$. -/
theorem orientedArea_evolutoid_oneHedgehog_eq_iff {p : ℝ → ℝ} (hp : IsKHedgehog 2 p) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    orientedArea (hedgehogEvolutoid p α) 0 (2 * Real.pi) =
        orientedArea (hedgehogCurve p) 0 (2 * Real.pi) * Real.cos α ^ 2 ↔
      ∃ c a b : ℝ, ∀ θ, p θ = c + a * Real.cos θ + b * Real.sin θ := by
  have hprop := orientedArea_hedgehogEvolutoid hp α
  have hev2 := orientedArea_hedgehogEvolutoid_eq_evolutoidSupport hp (Real.pi / 2)
  simp only [Nat.cast_ofNat] at hprop hev2
  rw [hprop, hev2]
  have hsin_ne : Real.sin α ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  rw [add_eq_left, mul_eq_zero, or_iff_left hsin_ne]
  exact orientedArea_evolute_oneHedgehog_eq_zero_iff hp

/-- **Corollary 2.4 (equality, geometric circle form)**: For a smooth $1$-hedgehog `p` and
$\alpha \in (0, \pi)$, equality $\widetilde{A}_{\mathcal{E}_\alpha(\mathcal{C})} =
\widetilde{A}_{\mathcal{C}}\cos^2\alpha$ holds if and only if `hedgehogCurve p` is a circle. -/
theorem orientedArea_evolutoid_oneHedgehog_eq_iff_circle {p : ℝ → ℝ} (hp : IsKHedgehog 2 p) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    orientedArea (hedgehogEvolutoid p α) 0 (2 * Real.pi) =
        orientedArea (hedgehogCurve p) 0 (2 * Real.pi) * Real.cos α ^ 2 ↔
      ∃ (center : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        ∀ θ, hedgehogCurve p θ = center + R • (-hedgehogNormal θ) := by
  rw [orientedArea_evolutoid_oneHedgehog_eq_iff hp hα, isCircle_hedgehogCurve_iff]

end OrientedAreaAndHedgehogs

end Papers.arxiv_2107_08605
