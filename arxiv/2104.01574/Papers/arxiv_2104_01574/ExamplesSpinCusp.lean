module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Nishimura, "Hyperplane families
   creating envelopes", arXiv:2104.01574, https://arxiv.org/abs/2104.01574, DOI:
   https://doi.org/10.1088/1361-6544/ac61a0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2104_01574.GaugeTheory
public import Papers.arxiv_2104_01574.MirrorOrthotomic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Quintic-cusp spin family (Example 4.1 (4)) and singular images

This module formalizes Example 4.1 (4) from Section 4 of Takashi Nishimura's paper
*Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity 2022), in Lean with
standard Lean axioms.

## Main declarations

* `example4_1_4`: quintic-cusp spun normal family, creativity iff `θ₀ ∈ πℤ`, unique envelope
  `(t^2, t^5)` when `θ₀ ∈ πℤ`, exact `dΘ` fiber coordinate `(-(-1)^k * (2t^2 + 5t^8))/√(4 + 25t^6)`
  of `Ω`, vanishing differentials at `0`, and singular images at `0` for both `Ω : ℝ → T*S¹` and
  `(Ω, supportFn φθ₀ νθ₀) : ℝ → J¹(S¹, ℝ)`.
* `example4_1_4_smooth_non_factorization`: Remark 1.1 (4) smooth non-factorization of `supportFn`
  and `Ω` over `S¹`.
* `example4_1_4_punctured`: punctured-domain uniqueness and blow-up `‖fU(t)‖ → ∞` when `θ₀ ∉ πℤ`.

## Source correspondence

* Uniform spin of affine tangent lines, Example 4.1 (4) (`\label{example1}`): Section 4,
  together with the cross-reference in Remark 1.1 (3) (`\label{remark1}`).

## Formalization notes

* In Example 4.1 (4), the displayed formulas in the source for `θ₀ = 0` print `dγ̃/dt` in the
  cotangent fiber coordinate rather than the `dΘ` coordinate `∓ (2t^2 + 5t^8) / √(4 + 25t^6)`;
  `example4_1_4` verifies the true `dΘ` fiber coordinate and `Theorem1Errata.lean` verifies that
  the printed coordinate fails creator, horizontality, and envelope reconstruction checks.
-/

public section

open Bundle Filter Manifold Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_01574

/-! ### Private coordinate, derivative, uniqueness, and singularity helpers -/

section Helpers

private def toEuc1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ r

private lemma toEuc1_apply (r : ℝ) : toEuc1 r 0 = r := rfl

private lemma toEuc1_coord (t : EuclideanSpace ℝ (Fin 1)) : toEuc1 (t 0) = t := by
  ext i; fin_cases i; rfl

private def amb2 (x y : ℝ) : AmbientSpace 1 := WithLp.toLp 2 ![x, y]

private lemma amb2_eq_smul (x y : ℝ) :
    amb2 x y = x • WithLp.toLp 2 ![1, 0] + y • WithLp.toLp 2 ![0, 1] := by
  ext i; fin_cases i <;> simp [amb2]

private lemma inner_amb2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪amb2 x₁ y₁, amb2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  simp [amb2, PiLp.inner_apply, Fin.sum_univ_two]; ring

private lemma inner_amb2_rotAngle (x₁ y₁ x₂ y₂ θ₀ : ℝ) :
    ⟪amb2 x₁ y₁, rotAngle θ₀ (amb2 x₂ y₂)⟫_ℝ =
      (x₁ * x₂ + y₁ * y₂) * Real.cos θ₀ + (y₁ * x₂ - x₁ * y₂) * Real.sin θ₀ := by
  have hrot : rotAngle θ₀ (amb2 x₂ y₂) =
      amb2 (x₂ * Real.cos θ₀ - y₂ * Real.sin θ₀)
        (x₂ * Real.sin θ₀ + y₂ * Real.cos θ₀) := by
    ext i; fin_cases i <;> simp [amb2]
  rw [hrot, inner_amb2]; ring

private lemma cos_pi_div_two_add (x : ℝ) : Real.cos (Real.pi / 2 + x) = -Real.sin x := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma sin_pi_div_two_add (x : ℝ) : Real.sin (Real.pi / 2 + x) = Real.cos x := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring

private lemma rotAngle_pi_mul_int (k : ℤ) (x : AmbientSpace 1) :
    rotAngle ((k : ℝ) * Real.pi) x = (-1 : ℝ) ^ k • x := by
  ext i; fin_cases i <;> simp [Real.cos_int_mul_pi, Real.sin_int_mul_pi] <;> ring

private lemma unitVecAngle_pi_div_two_add_arctan (a b : ℝ) (hb : 0 < b) :
    (unitVecAngle (Real.pi / 2 + Real.arctan (a / b)) : AmbientSpace 1) =
      (1 / √(b ^ 2 + a ^ 2)) • amb2 (-a) b := by
  have hpos : 0 < √(b ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : √(1 + (a / b) ^ 2) = √(b ^ 2 + a ^ 2) / b := by
    rw [show 1 + (a / b) ^ 2 = (b ^ 2 + a ^ 2) / b ^ 2 by field_simp [hb.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]
  ext i
  fin_cases i
  · change (unitVecAngle (Real.pi / 2 + Real.arctan (a / b)) : AmbientSpace 1) 0 =
      ((1 / √(b ^ 2 + a ^ 2)) • amb2 (-a) b) 0
    rw [coe_unitVecAngle_apply_zero, cos_pi_div_two_add, Real.sin_arctan, hsqrt]
    simp [amb2]; field_simp [hb.ne', hpos.ne']
  · change (unitVecAngle (Real.pi / 2 + Real.arctan (a / b)) : AmbientSpace 1) 1 =
      ((1 / √(b ^ 2 + a ^ 2)) • amb2 (-a) b) 1
    rw [coe_unitVecAngle_apply_one, sin_pi_div_two_add, Real.cos_arctan, hsqrt]
    simp [amb2]; field_simp [hb.ne', hpos.ne']

private lemma contDiff_coord0 :
    ContDiff ℝ ∞ (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff

private lemma contDiff_toEuc1 : ContDiff ℝ ∞ toEuc1 := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (1 : ℝ →L[ℝ] ℝ).smulRight unitTangent1
  have hL : toEuc1 = L := by ext r i; fin_cases i; change r = r * 1; ring
  rw [hL]; exact L.contDiff

private lemma contDiff_amb2 {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun r ↦ amb2 (f r) (g r)) := by
  rw [show (fun r ↦ amb2 (f r) (g r)) =
      fun r ↦ f r • WithLp.toLp 2 ![1, 0] + g r • WithLp.toLp 2 ![0, 1] from
    funext fun r ↦ amb2_eq_smul (f r) (g r)]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

private lemma hasDerivAt_amb2 {f g : ℝ → ℝ} {r df dg : ℝ}
    (hf : HasDerivAt f df r) (hg : HasDerivAt g dg r) :
    HasDerivAt (fun s ↦ amb2 (f s) (g s)) (amb2 df dg) r := by
  rw [show (fun s ↦ amb2 (f s) (g s)) =
      fun s ↦ f s • WithLp.toLp 2 ![1, 0] + g s • WithLp.toLp 2 ![0, 1] from
    funext fun s ↦ amb2_eq_smul (f s) (g s)]
  exact ((hf.smul_const _).add (hg.smul_const _)).congr_deriv (amb2_eq_smul df dg).symm

private lemma contMDiff_coe_unitSphere1 {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {ν : N → UnitSphere 1}
    (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) :
    ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ (fun t ↦ (ν t : AmbientSpace 1)) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  exact contMDiff_coe_sphere.comp hν

private lemma contMDiff_rotQuarter_sphere {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {ν : N → UnitSphere 1}
    (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) :
    ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ (fun t ↦ rotQuarter (ν t : AmbientSpace 1)) :=
  rotQuarter.toContinuousLinearEquiv.contDiff.contMDiff.comp (contMDiff_coe_unitSphere1 hν)

private lemma contMDiff_opens_div_coord0 {U : Opens (EuclideanSpace ℝ (Fin 1))}
    (hU : (U : Set (EuclideanSpace ℝ (Fin 1))) = {t | t 0 ≠ 0})
    {num den : ℝ → ℝ} (hnum : ContDiff ℝ ∞ num) (hden : ContDiff ℝ ∞ den)
    (hden_nz : ∀ r : ℝ, r ≠ 0 → den r ≠ 0) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : U ↦ num (t.1 0) / den (t.1 0)) := by
  have hdiv : ContDiffOn ℝ ∞ (fun r ↦ num r / den r) ({0}ᶜ : Set ℝ) :=
    hnum.contDiffOn.div hden.contDiffOn hden_nz
  exact contMDiffOn_univ.mp
    (hdiv.contMDiffOn.comp (contDiff_coord0.contMDiff.comp contMDiff_subtype_val).contMDiffOn
      fun t _ ↦ by have ht : t.1 ∈ (U : Set _) := t.2; rwa [hU] at ht)

private def tanCoord0 {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] (t : N) (v : TangentSpace (𝓡 1) t) : ℝ :=
  let vE : EuclideanSpace ℝ (Fin 1) := v
  vE 0

private lemma tanCoord0_unitTangent1 {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] (t : N) :
    tanCoord0 t (unitTangent1 : TangentSpace (𝓡 1) t) = 1 := rfl

private lemma mvfderiv_comp_coord0 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {r : ℝ} {d : F} (hg : HasDerivAt g d r)
    (t : EuclideanSpace ℝ (Fin 1)) (ht : t 0 = r) (v : TangentSpace (𝓡 1) t) :
    mvfderiv (𝓡 1) (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) t v =
      (tanCoord0 t v) • d := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  rw [← ht] at hg
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ d).comp p₀) t :=
    hg.hasFDerivAt.comp t p₀.hasFDerivAt
  rw [mvfderiv_eq_fderiv, hfd.fderiv]
  rfl

private lemma mvfderiv_opens_comp_coord0 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens (EuclideanSpace ℝ (Fin 1))} {g : ℝ → F} {t : U} {d : F}
    (hg : HasDerivAt g d (t.1 0)) (v : TangentSpace (𝓡 1) t) :
    mvfderiv (𝓡 1) (fun y : U ↦ g (y.1 0)) t v = (tanCoord0 t v) • d := by
  let vE : TangentSpace (𝓡 1) t.1 := v
  have hcomp : mvfderiv (𝓡 1) (fun y : U ↦ g (y.1 0)) t v =
      mvfderiv (𝓡 1) (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) t.1 vE := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    change mfderiv (𝓡 1) 𝓘(ℝ, F) ((fun y ↦ g (y 0)) ∘ (Subtype.val : U → _)) t v = _
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
    exact (mvfderiv_apply_eq_mfderiv_apply (I := 𝓡 1) (fun y ↦ g (y 0)) t.1 vE).symm
  rw [hcomp]
  exact mvfderiv_comp_coord0 hg t.1 rfl vE

private lemma dense_coord0_ne_zero : Dense {t : EuclideanSpace ℝ (Fin 1) | t 0 ≠ 0} := by
  rw [Metric.dense_iff]
  intro t ε hε
  by_cases ht : t 0 = 0
  · refine ⟨toEuc1 (ε / 2), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le,
        EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, PiLp.sub_apply, toEuc1_apply, ht, sub_zero, Real.norm_eq_abs,
        sq_abs]
      nlinarith
    · change (toEuc1 (ε / 2)) 0 ≠ 0
      simp [toEuc1_apply, (half_pos hε).ne']
  · exact ⟨t, Metric.mem_ball_self hε, ht⟩

private lemma envelope_eq_of_angle_deriv_ne_zero {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {φ : N → AmbientSpace 1}
    {ν : N → UnitSphere 1} {Θ : N → ℝ} (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ)
    (hνΘ : ∀ t : N, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    {f₀ g : N → AmbientSpace 1} (hf₀ : IsEnvelope φ ν f₀) (hg : IsEnvelope φ ν g)
    {t : N} (hΘ_nz : mvfderiv (𝓡 1) Θ t unitTangent1 ≠ 0) : g t = f₀ t := by
  have h1 := fact5_2_envelope_decomp_univ hΘ hνΘ hg t unitTangent1
  have h2 := fact5_2_envelope_decomp_univ hΘ hνΘ hf₀ t unitTangent1
  have hmul : -⟪g t, tauVecAngle (Θ t)⟫_ℝ * mvfderiv (𝓡 1) Θ t unitTangent1 =
      -⟪f₀ t, tauVecAngle (Θ t)⟫_ℝ * mvfderiv (𝓡 1) Θ t unitTangent1 := h1.2.symm.trans h2.2
  have hc := mul_right_cancel₀ hΘ_nz hmul
  have hcoeff : ⟪g t, tauVecAngle (Θ t)⟫_ℝ = ⟪f₀ t, tauVecAngle (Θ t)⟫_ℝ := by linarith
  rw [h1.1, h2.1, hcoeff]

private lemma unique_envelope_of_dense_nonzero_angle_deriv
    {φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1}
    {ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1}
    {Θ : EuclideanSpace ℝ (Fin 1) → ℝ} (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ)
    (hνΘ : ∀ t, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    (hΘ_nz : ∀ t : EuclideanSpace ℝ (Fin 1), t 0 ≠ 0 → mvfderiv (𝓡 1) Θ t unitTangent1 ≠ 0)
    {f₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1} (hf₀ : IsEnvelope φ ν f₀) :
    CreatesUniqueEnvelope φ ν ∧
      ∀ g : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1, IsEnvelope φ ν g → g = f₀ := by
  have huniq : ∀ g : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1, IsEnvelope φ ν g → g = f₀ :=
    fun g hg ↦ Continuous.ext_on dense_coord0_ne_zero hg.smooth_f.continuous
      hf₀.smooth_f.continuous fun t ht ↦
        envelope_eq_of_angle_deriv_ne_zero hΘ hνΘ hf₀ hg (hΘ_nz t ht)
  exact ⟨createsUniqueEnvelope_def.mpr ⟨f₀, hf₀, huniq⟩, huniq⟩

private lemma unique_envelope_opens_of_nonzero_angle_deriv
    {U : Opens (EuclideanSpace ℝ (Fin 1))}
    {φ : U → AmbientSpace 1} {ν : U → UnitSphere 1} {Θ : U → ℝ}
    (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ)
    (hνΘ : ∀ t : U, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    (hΘ_nz : ∀ t : U, mvfderiv (𝓡 1) Θ t unitTangent1 ≠ 0)
    {f₀ : U → AmbientSpace 1} (hf₀ : IsEnvelope φ ν f₀) :
    CreatesUniqueEnvelope φ ν ∧ ∀ g : U → AmbientSpace 1, IsEnvelope φ ν g → g = f₀ := by
  have huniq : ∀ g : U → AmbientSpace 1, IsEnvelope φ ν g → g = f₀ := fun g hg ↦
    funext fun t ↦ envelope_eq_of_angle_deriv_ne_zero hΘ hνΘ hf₀ hg (hΘ_nz t)
  exact ⟨createsUniqueEnvelope_def.mpr ⟨f₀, hf₀, huniq⟩, huniq⟩

private lemma sphere_coe_unitTangent1_eq {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {ν : N → UnitSphere 1} {Θ : N → ℝ} (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ)
    (hνΘ : ∀ t : N, (ν t : AmbientSpace 1) = unitVecAngle (Θ t)) (t : N) :
    (sphereTangentCLE (ν t) (mfderiv (𝓡 1) (𝓡 1) ν t unitTangent1) : AmbientSpace 1) =
      (mvfderiv (𝓡 1) Θ t unitTangent1) • (-tauVecAngle (Θ t)) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  have hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν := by
    have heq : ν = fun y ↦ unitVecAngle (Θ y) := funext fun y ↦ Subtype.ext (hνΘ y)
    rw [heq]; exact contMDiff_unitVecAngle.comp hΘ
  rw [coe_sphereTangentCLE_apply, ← mvfderiv_comp_apply t
    ((contMDiff_coe_sphere (n := 1) (m := ∞) (ν t)).mdifferentiableAt (by simp))
    ((hν t).mdifferentiableAt (by simp)) unitTangent1]
  exact mvfderiv_unitVecAngle_comp isOpen_univ hΘ.contMDiffOn (fun y _ ↦ hνΘ y)
    (Set.mem_univ t) unitTangent1

private lemma bijective_mfderiv_sphere_of_angle_deriv_ne_zero
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {ν : N → UnitSphere 1} {Θ : N → ℝ} (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ)
    (hνΘ : ∀ t : N, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    {t : N} (hderiv : mvfderiv (𝓡 1) Θ t unitTangent1 ≠ 0) :
    Function.Bijective (mfderiv (𝓡 1) (𝓡 1) ν t) := by
  have hval := sphere_coe_unitTangent1_eq hΘ hνΘ t
  have hw₀ : mfderiv (𝓡 1) (𝓡 1) ν t unitTangent1 ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, ZeroMemClass.coe_zero] at hval
    have hn := norm_tauVecAngle (Θ t)
    have htau : -tauVecAngle (Θ t) ≠ 0 := neg_ne_zero.mpr fun ht0 ↦ by
      rw [ht0, norm_zero] at hn; norm_num at hn
    exact smul_ne_zero hderiv htau hval.symm
  let L := mfderiv (𝓡 1) (𝓡 1) ν t
  let u : TangentSpace (𝓡 1) t := unitTangent1
  let u' : TangentSpace (𝓡 1) (ν t) := unitTangent1
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨c, hc⟩ := tangentSpace_one_eq_smul t v; have hcu : v = c • u := hc
    rw [hcu, L.map_smul, smul_eq_zero] at hv
    rw [hcu, hv.resolve_right hw₀, zero_smul]
  have hL_surj : Function.Surjective L := by
    intro w
    let w₀ : TangentSpace (𝓡 1) (ν t) := L u
    obtain ⟨cw, hcw⟩ := tangentSpace_one_eq_smul (ν t) w; have hw_eq : w = cw • u' := hcw
    obtain ⟨c₀, hc₀⟩ := tangentSpace_one_eq_smul (ν t) w₀; have hw₀_eq : w₀ = c₀ • u' := hc₀
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hw₀ (by change w₀ = 0; rw [hw₀_eq, h0, zero_smul])
    refine ⟨(cw / c₀) • u, ?_⟩
    rw [L.map_smul]; change (cw / c₀) • w₀ = _
    rw [hw_eq, hw₀_eq, smul_smul, div_mul_cancel₀ _ hc₀_ne]
  exact ⟨hL_inj, hL_surj⟩

private lemma mfderiv_sphere_eq_zero_of_angle_deriv_eq_zero
    {ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1}
    {Θ : EuclideanSpace ℝ (Fin 1) → ℝ} (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ)
    (hνΘ : ∀ t, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    {t : EuclideanSpace ℝ (Fin 1)} (hderiv : mvfderiv (𝓡 1) Θ t unitTangent1 = 0) :
    mfderiv (𝓡 1) (𝓡 1) ν t = 0 := by
  have hval := sphere_coe_unitTangent1_eq hΘ hνΘ t
  rw [hderiv, zero_smul] at hval
  have hunit : mfderiv (𝓡 1) (𝓡 1) ν t unitTangent1 = 0 :=
    (sphereTangentCLE (ν t)).injective (Subtype.ext (by
      rw [hval, map_zero, ZeroMemClass.coe_zero]))
  ext1 v
  let u : TangentSpace (𝓡 1) t := unitTangent1
  obtain ⟨c, hc⟩ := tangentSpace_one_eq_smul t v; have hcv : v = c • u := hc
  rw [hcv, ContinuousLinearMap.map_smul, hunit, smul_zero, zero_apply]

private lemma sphere_mfderiv_sing_iff_coord0_eq_zero
    {ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1}
    {Θ : EuclideanSpace ℝ (Fin 1) → ℝ} (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ)
    (hνΘ : ∀ t, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    (hΘ_nz : ∀ t, mvfderiv (𝓡 1) Θ t unitTangent1 ≠ 0 ↔ t 0 ≠ 0)
    (t : EuclideanSpace ℝ (Fin 1)) :
    (mfderiv (𝓡 1) (𝓡 1) ν t = 0 ↔ t 0 = 0) ∧
      (Function.Bijective (mfderiv (𝓡 1) (𝓡 1) ν t) ↔ t 0 ≠ 0) := by
  have hbij : t 0 ≠ 0 → Function.Bijective (mfderiv (𝓡 1) (𝓡 1) ν t) := fun ht ↦
    bijective_mfderiv_sphere_of_angle_deriv_ne_zero (ν := ν) hΘ hνΘ ((hΘ_nz t).mpr ht)
  have hzero : t 0 = 0 → mfderiv (𝓡 1) (𝓡 1) ν t = 0 := fun ht ↦
    mfderiv_sphere_eq_zero_of_angle_deriv_eq_zero (ν := ν) hΘ hνΘ
      (by by_contra hne; exact ((hΘ_nz t).mp hne) ht)
  refine ⟨⟨fun hz ↦ by_contra fun ht ↦ ?_, hzero⟩, ⟨fun hb ht ↦ ?_, hbij⟩⟩
  · obtain ⟨v, hv⟩ := (hbij ht).2 unitTangent1
    rw [hz, zero_apply] at hv
    exact zero_ne_one (congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hv)
  · obtain ⟨v, hv⟩ := hb.2 unitTangent1
    rw [hzero ht, zero_apply] at hv
    exact zero_ne_one (congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hv)

private lemma hasDerivAt_div_sqrt {num D : ℝ → ℝ} {r dnum dD : ℝ}
    (hnum : HasDerivAt num dnum r) (hD : HasDerivAt D dD r) (hD_pos : 0 < D r) :
    HasDerivAt (fun s ↦ num s / √(D s))
      ((2 * dnum * D r - num r * dD) / (2 * √(D r) * D r)) r := by
  have hden_pos : 0 < √(D r) := Real.sqrt_pos.mpr hD_pos
  have hden : HasDerivAt (fun s ↦ √(D s)) (dD / (2 * √(D r))) r :=
    ((Real.hasDerivAt_sqrt hD_pos.ne').comp r hD).congr_deriv (by ring)
  refine (hnum.div hden hden_pos.ne').congr_deriv ?_
  have hsq : √(D r) ^ 2 = D r := Real.sq_sqrt hD_pos.le
  rw [show (2 * dnum * D r - num r * dD) / (2 * √(D r) * D r) =
      (2 * dnum * √(D r) ^ 2 - num r * dD) / (2 * √(D r) * √(D r) ^ 2) by rw [hsq]]
  field_simp [hden_pos.ne']

private lemma mfderiv_prod_eq_zero {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {f₁ : N → M₁} {f₂ : N → M₂} {x : N}
    (hf₁ : MDifferentiableAt I I₁ f₁ x) (hf₂ : MDifferentiableAt I I₂ f₂ x)
    (h1 : mfderiv I I₁ f₁ x = 0) (h2 : mfderiv I I₂ f₂ x = 0) :
    mfderiv I (I₁.prod I₂) (fun y ↦ (f₁ y, f₂ y)) x = 0 := by
  ext1 v
  have hprod : MDifferentiableAt I (I₁.prod I₂) (fun y ↦ (f₁ y, f₂ y)) x := hf₁.prodMk hf₂
  have hfst : mfderiv I I₁ f₁ x v = (mfderiv I (I₁.prod I₂) (fun y ↦ (f₁ y, f₂ y)) x v).1 := by
    have hc := mfderiv_comp x ((contMDiff_fst (I := I₁) (J := I₂) (n := ∞)
      (f₁ x, f₂ x)).mdifferentiableAt (by simp)) hprod
    rw [mfderiv_fst] at hc; exact congrArg (fun L : TangentSpace I x →L[ℝ] E₁ ↦ L v) hc
  have hsnd : mfderiv I I₂ f₂ x v = (mfderiv I (I₁.prod I₂) (fun y ↦ (f₁ y, f₂ y)) x v).2 := by
    have hc := mfderiv_comp x ((contMDiff_snd (I := I₁) (J := I₂) (n := ∞)
      (f₁ x, f₂ x)).mdifferentiableAt (by simp)) hprod
    rw [mfderiv_snd] at hc; exact congrArg (fun L : TangentSpace I x →L[ℝ] E₂ ↦ L v) hc
  apply Prod.ext
  · rw [← hfst, h1]; rfl
  · rw [← hsnd, h2]; rfl

private lemma punctured_unique_and_blowup
    {U : Opens (EuclideanSpace ℝ (Fin 1))}
    (hU : (U : Set (EuclideanSpace ℝ (Fin 1))) = {t : EuclideanSpace ℝ (Fin 1) | t 0 ≠ 0})
    {φ : U → AmbientSpace 1} {ν : U → UnitSphere 1} {Θ : U → ℝ}
    (hφ : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ)
    (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ)
    (hνΘ : ∀ t : U, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    (hΘ_nz : ∀ t : U, mvfderiv (𝓡 1) Θ t unitTangent1 ≠ 0)
    {a b : ℝ → ℝ} {L : ℝ}
    (ha_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : U ↦ a (t.1 0)))
    (hderiv : ∀ t : U, ∀ v : TangentSpace (𝓡 1) t,
      mvfderiv (𝓡 1) (supportFn φ ν) t v = a (t.1 0) * mvfderiv (𝓡 1) Θ t v)
    (hmul : ∀ r : ℝ, r ≠ 0 → r * a r = b r)
    (hb_lim : Filter.Tendsto b (𝓝[≠] 0) (𝓝 L)) :
    (∀ t : U, Function.Bijective (mfderiv (𝓡 1) (𝓡 1) ν t)) ∧
      CreatesUniqueEnvelope φ ν ∧
      (L ≠ 0 → ∀ fU : U → AmbientSpace 1, IsEnvelope φ ν fU →
        Filter.Tendsto (fun t : U ↦ ‖fU t‖)
          (Filter.comap (Subtype.val : U → EuclideanSpace ℝ (Fin 1)) (𝓝 0)) Filter.atTop ∧
        ∀ g : ℝ → ℝ, (∀ (r : ℝ) (hmem : toEuc1 r ∈ U),
          g r = ‖fU ⟨toEuc1 r, hmem⟩‖) → Filter.Tendsto g (𝓝[≠] 0) Filter.atTop) := by
  have hν_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ ν := by
    have heq : ν = fun y ↦ unitVecAngle (Θ y) := funext fun y ↦ Subtype.ext (hνΘ y)
    rw [heq]; exact contMDiff_unitVecAngle.comp hΘ
  have hbij : ∀ t : U, Function.Bijective (mfderiv (𝓡 1) (𝓡 1) ν t) := fun t ↦
    bijective_mfderiv_sphere_of_angle_deriv_ne_zero (ν := ν) hΘ hνΘ (hΘ_nz t)
  have hfU₀ := lemma5_1_gauge_envelope_univ (ν := ν) hφ hν_smooth hΘ ha_smooth hνΘ hderiv
  obtain ⟨huniq, _⟩ := unique_envelope_opens_of_nonzero_angle_deriv (ν := ν) hΘ hνΘ hΘ_nz hfU₀
  refine ⟨hbij, huniq, fun hL fU hfU ↦ ?_⟩
  have ha_le : ∀ t : U, |a (t.1 0)| ≤ ‖fU t‖ := fun t ↦ by
    have hfd := (fact5_2_envelope_decomp_univ (ν := ν) hΘ hνΘ hfU t unitTangent1).2
    rw [hderiv t unitTangent1] at hfd
    have ha_eq : ⟪fU t, tauVecAngle (Θ t)⟫_ℝ = -a (t.1 0) := by
      have hm := mul_right_cancel₀ (hΘ_nz t) hfd.symm; linarith
    calc |a (t.1 0)| = |⟪fU t, tauVecAngle (Θ t)⟫_ℝ| := by rw [ha_eq, abs_neg]
      _ ≤ ‖fU t‖ * ‖tauVecAngle (Θ t)‖ := abs_real_inner_le_norm _ _
      _ = ‖fU t‖ := by rw [norm_tauVecAngle, mul_one]
  have ha_lim : Filter.Tendsto (fun r : ℝ ↦ |a r|) (𝓝[≠] 0) Filter.atTop := by
    have hinv : Filter.Tendsto (fun r : ℝ ↦ |r|⁻¹) (𝓝[≠] 0) Filter.atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero <|
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (continuous_abs.continuousWithinAt (s := ({0}ᶜ : Set ℝ))
            (x := (0 : ℝ))).tendsto)
          (eventually_nhdsWithin_of_forall fun _ hr ↦ abs_pos.mpr hr)
    refine (Filter.Tendsto.atTop_mul_pos (abs_pos.mpr hL) hinv
      ((continuous_abs.continuousAt (x := L)).tendsto.comp hb_lim)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : r ≠ 0 := hr
    dsimp only [Function.comp_def]
    rw [← hmul r hr', abs_mul, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hr'), one_mul]
  have hcoord : Filter.Tendsto (fun t : U ↦ t.1 0)
      (Filter.comap (Subtype.val : U → EuclideanSpace ℝ (Fin 1)) (𝓝 0)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((contDiff_coord0.continuous.continuousAt (x := 0)).tendsto.congr
        fun _ ↦ rfl).comp tendsto_comap)
      (Filter.Eventually.of_forall fun t ↦ by have ht : t.1 ∈ (U : Set _) := t.2; rwa [hU] at ht)
  refine ⟨tendsto_atTop_mono ha_le (ha_lim.comp hcoord), fun g hg ↦ ?_⟩
  refine tendsto_atTop_mono' (𝓝[≠] 0) ?_ ha_lim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hmem : toEuc1 r ∈ U := by rw [← SetLike.mem_coe, hU]; exact hr
  rw [hg r hmem]
  exact ha_le ⟨toEuc1 r, hmem⟩

private lemma hasDerivAt_zero_of_bound_abs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {y : ℝ → ℝ} {C : ℝ} (hf0 : f 0 = 0) (hy0 : y 0 = 0)
    (hy_deriv : HasDerivAt y 0 0) (hbd : ∀ᶠ s in 𝓝 0, ‖f s‖ ≤ C * |y s|) :
    HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_y : Filter.Tendsto (fun s ↦ C * |slope y 0 s|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 := (hy_deriv.tendsto_slope.abs.const_mul C)
    simpa [mul_zero] using h0
  refine squeeze_zero_norm' ?_ hslope_y
  filter_upwards [nhdsWithin_le_nhds hbd, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
  rw [slope_def_module, slope_def_field, sub_zero, hf0, sub_zero, hy0, sub_zero, norm_smul,
    norm_inv, Real.norm_eq_abs, abs_div]
  calc |s|⁻¹ * ‖f s‖ ≤ |s|⁻¹ * (C * |y s|) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = C * (|y s| / |s|) := by ring

private lemma hasDerivAt_zero_mul_continuousAt {Q : ℝ → ℝ} {L : ℝ}
    (hQ : ContinuousAt Q 0) (hQL : Q 0 = L) :
    HasDerivAt (fun r : ℝ ↦ r * Q r) L 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hQL ▸ hQ.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
  rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hr]

end Helpers

/-! ### Example 4.1 (4): Uniform spin of affine tangent lines to `(t^2, t^5)` -/

section Example4_1_4

private lemma ex4_angle_eq (θ₀ r : ℝ) :
    (unitVecAngle (Real.pi / 2 + θ₀ + Real.arctan (5 * r ^ 3 / 2)) : AmbientSpace 1) =
      rotAngle θ₀ ((1 / √(4 + 25 * r ^ 6)) • amb2 (-5 * r ^ 3) 2) := by
  rw [show Real.pi / 2 + θ₀ + Real.arctan (5 * r ^ 3 / 2) =
      θ₀ + (Real.pi / 2 + Real.arctan (5 * r ^ 3 / 2)) by ring,
    ← rotAngle_unitVecAngle, unitVecAngle_pi_div_two_add_arctan (5 * r ^ 3) 2 (by norm_num),
    show (2 : ℝ) ^ 2 + (5 * r ^ 3) ^ 2 = 4 + 25 * r ^ 6 by ring,
    show -(5 * r ^ 3) = -5 * r ^ 3 by ring]

private lemma ex4_theta_hasDerivAt (θ₀ r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.pi / 2 + θ₀ + Real.arctan (5 * s ^ 3 / 2))
      (30 * r ^ 2 / (4 + 25 * r ^ 6)) r := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ 5 * s ^ 3 / 2) (15 * r ^ 2 / 2) r :=
    (((hasDerivAt_pow 3 r).const_mul 5).div_const 2).congr_deriv (by ring)
  refine (((Real.hasDerivAt_arctan (5 * r ^ 3 / 2)).comp r hpoly).const_add
    (Real.pi / 2 + θ₀)).congr_deriv ?_
  have hpos : (0 : ℝ) < 4 + 25 * r ^ 6 := by positivity
  field_simp [hpos.ne']; ring

private lemma ex4_gamma_eq (θ₀ r αr : ℝ) (v : UnitSphere 1)
    (hv : (v : AmbientSpace 1) =
      rotAngle θ₀ ((1 / √(4 + 25 * r ^ 6)) • amb2 (-5 * r ^ 3) 2)) :
    ⟪amb2 (r ^ 2) (r ^ 5) + αr • rotQuarter (v : AmbientSpace 1), (v : AmbientSpace 1)⟫_ℝ =
      (-3 * r ^ 5 * Real.cos θ₀ - (2 * r ^ 2 + 5 * r ^ 8) * Real.sin θ₀) /
        √(4 + 25 * r ^ 6) := by
  rw [inner_add_left, real_inner_smul_left, inner_rotQuarter_self, mul_zero, add_zero, hv,
    map_smul, real_inner_smul_right, inner_amb2_rotAngle]
  have hpos : (0 : ℝ) < √(4 + 25 * r ^ 6) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']; ring

private lemma ex4_gamma_hasDerivAt (θ₀ r : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (-3 * s ^ 5 * Real.cos θ₀ - (2 * s ^ 2 + 5 * s ^ 8) * Real.sin θ₀) / √(4 + 25 * s ^ 6))
      ((-30 * r ^ 2 * (2 * r ^ 2 + 5 * r ^ 8) * Real.cos θ₀ -
        r * (16 + 110 * r ^ 6 + 625 * r ^ 12) * Real.sin θ₀) /
        (√(4 + 25 * r ^ 6) * (4 + 25 * r ^ 6))) r := by
  have hnum : HasDerivAt
      (fun s : ℝ ↦ -3 * s ^ 5 * Real.cos θ₀ - (2 * s ^ 2 + 5 * s ^ 8) * Real.sin θ₀)
      (-15 * r ^ 4 * Real.cos θ₀ - (4 * r + 40 * r ^ 7) * Real.sin θ₀) r := by
    have h1 := ((hasDerivAt_pow 5 r).const_mul (-3 : ℝ)).mul_const (Real.cos θ₀)
    have h2 := (((hasDerivAt_pow 2 r).const_mul 2).add
      ((hasDerivAt_pow 8 r).const_mul 5)).mul_const (Real.sin θ₀)
    exact (h1.sub h2).congr_deriv (by ring)
  have hD : HasDerivAt (fun s : ℝ ↦ 4 + 25 * s ^ 6) (150 * r ^ 5) r :=
    (((hasDerivAt_pow 6 r).const_mul 25).const_add 4).congr_deriv (by ring)
  refine (hasDerivAt_div_sqrt hnum hD (by positivity)).congr_deriv ?_
  have hpos : (0 : ℝ) < 4 + 25 * r ^ 6 := by positivity
  have hsq : (0 : ℝ) < √(4 + 25 * r ^ 6) := Real.sqrt_pos.mpr hpos
  field_simp [hpos.ne', hsq.ne']; ring

private lemma ex4_theta_contDiff (θ₀ : ℝ) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ Real.pi / 2 + θ₀ + Real.arctan (5 * r ^ 3 / 2)) :=
  contDiff_const.add
    (Real.contDiff_arctan.comp (by fun_prop : ContDiff ℝ ∞ (fun r : ℝ ↦ 5 * r ^ 3 / 2)))

private lemma ex4_b_tendsto (θ₀ : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦
      (-30 * r * (2 * r ^ 2 + 5 * r ^ 8) * Real.cos θ₀ -
        (16 + 110 * r ^ 6 + 625 * r ^ 12) * Real.sin θ₀) / (30 * √(4 + 25 * r ^ 6)))
      (𝓝[≠] 0) (𝓝 (-16 * Real.sin θ₀ / 60)) := by
  have hbc : Continuous (fun r : ℝ ↦
      (-30 * r * (2 * r ^ 2 + 5 * r ^ 8) * Real.cos θ₀ -
        (16 + 110 * r ^ 6 + 625 * r ^ 12) * Real.sin θ₀) / (30 * √(4 + 25 * r ^ 6))) :=
    Continuous.div (by fun_prop) (by fun_prop) fun _ ↦
      mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne'
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb0 : (-30 * (0 : ℝ) * (2 * 0 ^ 2 + 5 * 0 ^ 8) * Real.cos θ₀ -
      (16 + 110 * 0 ^ 6 + 625 * 0 ^ 12) * Real.sin θ₀) / (30 * √(4 + 25 * 0 ^ 6)) =
      -16 * Real.sin θ₀ / 60 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero, zero_sub, h4]; ring
  exact (hb0 ▸ hbc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

private lemma ex4_omega_coord_eq {k : ℤ} {θ₀ : ℝ} (hθ₀ : θ₀ = k * Real.pi)
    {α : ℝ → ℝ}
    {φθ₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1}
    {νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1}
    (hφ : ∀ t, φθ₀ t = WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5] +
      α (t 0) • rotQuarter (νθ₀ t : AmbientSpace 1))
    (hν : ∀ t, νθ₀ t = unitVecAngle (Real.pi / 2 + θ₀ + Real.arctan (5 * (t 0) ^ 3 / 2)))
    (t : EuclideanSpace ℝ (Fin 1)) :
    let f₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2, (x 0) ^ 5]
    let ωv := creatorVecOfEnvelope φθ₀ νθ₀ f₀
    ⟪ωv t, rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ =
      (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6) ∧
    ωv t =
      ((-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6)) •
        rotQuarter (νθ₀ t : AmbientSpace 1) := by
  intro f₀ ωv
  have hν_k : (νθ₀ t : AmbientSpace 1) =
      ((-1 : ℝ) ^ k / √(4 + 25 * (t 0) ^ 6)) • amb2 (-5 * (t 0) ^ 3) 2 := by
    have hr := ex4_angle_eq θ₀ (t 0)
    rw [hθ₀, rotAngle_pi_mul_int, smul_smul, mul_one_div] at hr
    rw [hν t, hθ₀]
    simpa [amb2] using hr
  have hrot_k : rotQuarter (νθ₀ t : AmbientSpace 1) =
      ((-1 : ℝ) ^ k / √(4 + 25 * (t 0) ^ 6)) • amb2 (-2) (-5 * (t 0) ^ 3) := by
    rw [hν_k, map_smul]
    congr 1
    ext i; fin_cases i <;> simp [amb2]
  have hf_dot : ⟪f₀ t, rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ =
      (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6) := by
    rw [hrot_k, real_inner_smul_right,
      show f₀ t = amb2 ((t 0) ^ 2) ((t 0) ^ 5) by ext i; fin_cases i <;> rfl, inner_amb2]
    ring
  have hω_dot : ⟪ωv t, rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ =
      (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6) := by
    change ⟪f₀ t - supportFn φθ₀ νθ₀ t • (νθ₀ t : AmbientSpace 1),
      rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ = _
    rw [inner_sub_left, real_inner_smul_left, inner_self_rotQuarter, mul_zero, sub_zero, hf_dot]
  have hω_perp : ⟪ωv t, (νθ₀ t : AmbientSpace 1)⟫_ℝ = 0 := by
    change ⟪f₀ t - supportFn φθ₀ νθ₀ t • (νθ₀ t : AmbientSpace 1),
      (νθ₀ t : AmbientSpace 1)⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, unitSphere_inner_self, mul_one,
      supportFn_apply, hφ t, inner_add_left, real_inner_smul_left, inner_rotQuarter_self,
      mul_zero, add_zero, sub_self]
  have hω_eq : ωv t = ⟪ωv t, rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ •
      rotQuarter (νθ₀ t : AmbientSpace 1) := by
    have hsq : ((νθ₀ t : AmbientSpace 1) 0) ^ 2 + ((νθ₀ t : AmbientSpace 1) 1) ^ 2 = 1 := by
      have h1 := unitSphere_inner_self (νθ₀ t)
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
      simp only [RCLike.inner_apply, conj_trivial] at h1
      linarith
    have h0 := hω_perp
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
    simp only [RCLike.inner_apply, conj_trivial] at h0
    ext i; fin_cases i
    · change ωv t 0 = (⟪ωv t, rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ •
        rotQuarter (νθ₀ t : AmbientSpace 1)) 0
      rw [PiLp.smul_apply, smul_eq_mul, rotQuarter_apply_zero, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, rotQuarter_apply_zero, rotQuarter_apply_one]
      linear_combination (νθ₀ t : AmbientSpace 1) 0 * h0 + ωv t 0 * hsq.symm
    · change ωv t 1 = (⟪ωv t, rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ •
        rotQuarter (νθ₀ t : AmbientSpace 1)) 1
      rw [PiLp.smul_apply, smul_eq_mul, rotQuarter_apply_one, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, rotQuarter_apply_zero, rotQuarter_apply_one]
      linear_combination (νθ₀ t : AmbientSpace 1) 1 * h0 + ωv t 1 * hsq.symm
  rw [hω_dot] at hω_eq
  exact ⟨hω_dot, hω_eq⟩

private lemma two_le_sqrt_four_add_25_pow_6 (r : ℝ) : 2 ≤ √(4 + 25 * r ^ 6) := by
  have hr6 : 0 ≤ r ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]; positivity
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma abs_le_two_of_sqrt_four_add_25_pow_6_lt_four {r : ℝ}
    (h : √(4 + 25 * r ^ 6) < 4) : |r| ≤ 2 := by
  have hsq : √(4 + 25 * r ^ 6) ^ 2 < 4 ^ 2 := by nlinarith [Real.sqrt_nonneg (4 + 25 * r ^ 6)]
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hr6 : r ^ 6 < 1 := by linarith
  by_contra hlt
  push Not at hlt
  have h6 : (2 : ℝ) ^ 6 < |r| ^ 6 := by gcongr
  have habs6 : |r| ^ 6 = r ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
  linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]

private lemma ex4_singular_image {k : ℤ} {θ₀ : ℝ} (hθ₀ : θ₀ = k * Real.pi)
    {φθ₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1}
    {νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1}
    {Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1)}
    (hν : ∀ t, νθ₀ t = unitVecAngle (Real.pi / 2 + θ₀ + Real.arctan (5 * (t 0) ^ 3 / 2)))
    (hΩ_proj : ∀ t, (Ω t).proj = νθ₀ t)
    (hΩ_amb : ∀ t, cotangentToAmbient (Ω t).proj (Ω t).2 =
      ((-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6)) •
        rotQuarter (νθ₀ t : AmbientSpace 1))
    (hγ_eq : ∀ t, supportFn φθ₀ νθ₀ t =
      (-1 : ℝ) ^ k * (-3 * (t 0) ^ 5) / √(4 + 25 * (t 0) ^ 6))
    (σ : ℝ → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1))
    (hσ_diff : MDifferentiableAt 𝓘(ℝ, ℝ)
      ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) σ 0)
    (hσ0 : σ 0 = Ω 0)
    (hσ_mem : ∀ᶠ s in 𝓝 0, σ s ∈ Set.range Ω) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) σ 0 = 0 ∧
      ∀ z : ℝ → ℝ, DifferentiableAt ℝ z 0 → z 0 = 0 →
        (∀ᶠ s in 𝓝 0, ∃ t, σ s = Ω t ∧ z s = supportFn φθ₀ νθ₀ t) →
        deriv z 0 = 0 := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  let ICot := (𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
  let u : ℝ → AmbientSpace 1 := fun s ↦ ((σ s).proj : AmbientSpace 1)
  let w : ℝ → AmbientSpace 1 := fun s ↦ cotangentToAmbient (σ s).proj (σ s).2
  let y : ℝ → ℝ := fun s ↦ (-1 : ℝ) ^ k * ⟪w s, rotQuarter (u s)⟫_ℝ
  have hproj_sm : ContMDiff ICot (𝓡 1) ∞
      (TotalSpace.proj : TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) → UnitSphere 1) :=
    contMDiff_proj (E := fun x : UnitSphere 1 ↦ TangentSpace (𝓡 1) x →L[ℝ] ℝ)
  have hproj_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s ↦ (σ s).proj) 0 :=
    ((hproj_sm (σ 0)).mdifferentiableAt (by simp)).comp 0 hσ_diff
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, AmbientSpace 1) u 0 :=
    ((contMDiff_coe_sphere (n := 1) (m := ∞) (σ 0).proj).mdifferentiableAt
      (by simp)).comp 0 hproj_md
  have hw_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, AmbientSpace 1) w 0 :=
    ((contMDiff_cotangentToAmbient 1 (σ 0)).mdifferentiableAt (by simp)).comp 0 hσ_diff
  have hu_diff : DifferentiableAt ℝ u 0 := mdifferentiableAt_iff_differentiableAt.mp hu_md
  have hw_diff : DifferentiableAt ℝ w 0 := mdifferentiableAt_iff_differentiableAt.mp hw_md
  have hy_diff : DifferentiableAt ℝ y 0 :=
    (hw_diff.inner ℝ (rotQuarter.toContinuousLinearEquiv.differentiableAt.comp 0 hu_diff)).const_mul
      ((-1 : ℝ) ^ k)
  have hpow_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
  have hν0 : (νθ₀ 0 : AmbientSpace 1) = (-1 : ℝ) ^ k • amb2 0 1 := by
    have hr := ex4_angle_eq θ₀ 0
    rw [hθ₀, rotAngle_pi_mul_int] at hr
    have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hz : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    rw [hν 0, hθ₀, hz, hr]
    ext i; fin_cases i <;> simp [amb2, h4]
  have hu0 : u 0 = (-1 : ℝ) ^ k • amb2 0 1 := by
    change ((σ 0).proj : AmbientSpace 1) = _
    rw [hσ0, hΩ_proj, hν0]
  have hw0 : w 0 = 0 := by
    change cotangentToAmbient (σ 0).proj (σ 0).2 = 0
    rw [hσ0, hΩ_amb 0]
    simp
  have hy0 : y 0 = 0 := by simp [y, hw0]
  have hrot_u0 : ∀ t, (νθ₀ t : AmbientSpace 1) =
      ((-1 : ℝ) ^ k / √(4 + 25 * (t 0) ^ 6)) • amb2 (-5 * (t 0) ^ 3) 2 := fun t ↦ by
    have hr := ex4_angle_eq θ₀ (t 0)
    rw [hθ₀, rotAngle_pi_mul_int, smul_smul, mul_one_div] at hr
    rw [hν t, hθ₀]
    simpa [amb2] using hr
  have hparam : ∀ᶠ s in 𝓝 0,
      ∃ r : ℝ,
        u s = ((-1 : ℝ) ^ k / √(4 + 25 * r ^ 6)) • amb2 (-5 * r ^ 3) 2 ∧
        w s = ((-(-1 : ℝ) ^ k * (2 * r ^ 2 + 5 * r ^ 8)) / √(4 + 25 * r ^ 6)) •
          rotQuarter (u s) ∧
        y s = -(2 * r ^ 2 + 5 * r ^ 8) / √(4 + 25 * r ^ 6) := by
    filter_upwards [hσ_mem] with s ⟨t, ht⟩
    have hu_eq : (νθ₀ t : AmbientSpace 1) = u s := by
      change (νθ₀ t : AmbientSpace 1) = ((σ s).proj : AmbientSpace 1)
      rw [← ht, hΩ_proj]
    have hw_s : w s =
        ((-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6)) •
          rotQuarter (u s) := by
      change cotangentToAmbient (σ s).proj (σ s).2 = _
      rw [← ht, hΩ_amb t, hu_eq]
    refine ⟨t 0, ?_, hw_s, ?_⟩
    · rw [← hu_eq, hrot_u0 t]
    · have hrot_n : ⟪rotQuarter (u s), rotQuarter (u s)⟫_ℝ = 1 := by
        rw [LinearIsometryEquiv.inner_map_map]
        exact unitSphere_inner_self (σ s).proj
      dsimp only [y]
      rw [hw_s, real_inner_smul_left, hrot_n, mul_one]
      have hd : (-1 : ℝ) ^ k * (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) =
          -(2 * (t 0) ^ 2 + 5 * (t 0) ^ 8) := by
        calc (-1 : ℝ) ^ k * (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8))
            = -((-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) := by ring
          _ = -(2 * (t 0) ^ 2 + 5 * (t 0) ^ 8) := by rw [hpow_sq, one_mul]
      rw [mul_div_assoc', hd]
  have hy_nonpos : ∀ᶠ s in 𝓝 0, y s ≤ 0 := by
    filter_upwards [hparam] with s ⟨r, _, _, hy⟩
    rw [hy]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.sqrt_nonneg _)
  have hy_lmax : IsLocalMax y 0 := by
    filter_upwards [hy_nonpos] with s hs
    exact hs.trans_eq hy0.symm
  have hy_deriv : HasDerivAt y 0 0 :=
    hy_diff.hasDerivAt.congr_deriv hy_lmax.deriv_eq_zero
  have hu1_tendsto : Filter.Tendsto (fun s ↦ (-1 : ℝ) ^ k * (u s 1)) (𝓝 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun s ↦ (-1 : ℝ) ^ k * (u s 1)) 0 :=
      (((EuclideanSpace.proj (1 : Fin 2) : AmbientSpace 1 →L[ℝ] ℝ).continuous.continuousAt.comp
        hu_diff.continuousAt).const_mul ((-1 : ℝ) ^ k))
    have hv1 : (-1 : ℝ) ^ k * (u 0 1) = 1 := by
      rw [hu0]
      change (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * 1) = 1
      rw [mul_one, hpow_sq]
    simpa [hv1] using hcont.tendsto
  have hu1_half : ∀ᶠ s in 𝓝 0, (1 / 2 : ℝ) < (-1 : ℝ) ^ k * (u s 1) :=
    hu1_tendsto (Ioi_mem_nhds (by norm_num))
  have hbounds : ∀ᶠ s in 𝓝 0,
      ∃ r : ℝ, |r| ≤ 2 ∧ 2 ≤ √(4 + 25 * r ^ 6) ∧ r ^ 2 ≤ 2 * |y s| ∧
        ‖w s‖ = |y s| ∧ |u s 0| ≤ 10 * |y s| := by
    filter_upwards [hparam, hu1_half] with s ⟨r, hu_s, hw_s, hy_s⟩ hu1
    have hu1_eq : (-1 : ℝ) ^ k * (u s 1) = 2 / √(4 + 25 * r ^ 6) := by
      rw [hu_s]
      calc (-1 : ℝ) ^ k * (((-1 : ℝ) ^ k / √(4 + 25 * r ^ 6)) * 2)
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * 2 / √(4 + 25 * r ^ 6) := by ring
        _ = 2 / √(4 + 25 * r ^ 6) := by rw [hpow_sq, one_mul]
    have hsqrt_ge : 2 ≤ √(4 + 25 * r ^ 6) := two_le_sqrt_four_add_25_pow_6 r
    have hsqrt_pos : 0 < √(4 + 25 * r ^ 6) := by positivity
    have hsqrt_lt : √(4 + 25 * r ^ 6) < 4 := by
      rw [hu1_eq, lt_div_iff₀ hsqrt_pos] at hu1
      linarith
    have hr_le2 : |r| ≤ 2 := abs_le_two_of_sqrt_four_add_25_pow_6_lt_four hsqrt_lt
    have hy_abs : |y s| = (2 * r ^ 2 + 5 * r ^ 8) / √(4 + 25 * r ^ 6) := by
      rw [hy_s, neg_div, abs_neg, abs_of_nonneg (div_nonneg (by positivity) hsqrt_pos.le)]
    have hr2_le : r ^ 2 ≤ 2 * |y s| := by
      rw [hy_abs, mul_div_assoc', le_div_iff₀ hsqrt_pos]
      have h1 : r ^ 2 * √(4 + 25 * r ^ 6) ≤ r ^ 2 * 4 := by gcongr
      have hr8 : 0 ≤ r ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul]; positivity
      linarith
    have hw_norm : ‖w s‖ = |y s| := by
      rw [hw_s, norm_smul, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere, mul_one,
        Real.norm_eq_abs, hy_abs, abs_div, abs_mul, abs_neg, abs_zpow, abs_neg, abs_one,
        one_zpow, one_mul, abs_of_nonneg (by positivity), abs_of_pos hsqrt_pos]
    have hu0_le : |u s 0| ≤ 10 * |y s| := by
      have hu0_abs : |u s 0| = 5 * |r| ^ 3 / √(4 + 25 * r ^ 6) := by
        rw [hu_s]
        change |((-1 : ℝ) ^ k / √(4 + 25 * r ^ 6)) * (-5 * r ^ 3)| = _
        rw [abs_mul, abs_div, abs_zpow, abs_neg, abs_one, one_zpow, abs_of_pos hsqrt_pos,
          abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_pow]
        ring
      have hle1 : |u s 0| ≤ 5 * r ^ 2 := by
        rw [hu0_abs, div_le_iff₀ hsqrt_pos]
        calc 5 * |r| ^ 3 = 5 * (|r| * r ^ 2) := by rw [pow_succ', sq_abs]
          _ ≤ 5 * (2 * r ^ 2) := by gcongr
          _ = (5 * r ^ 2) * 2 := by ring
          _ ≤ (5 * r ^ 2) * √(4 + 25 * r ^ 6) := by gcongr
      linarith
    exact ⟨r, hr_le2, hsqrt_ge, hr2_le, hw_norm, hu0_le⟩
  have hw_deriv : HasDerivAt w 0 0 :=
    hasDerivAt_zero_of_bound_abs (C := 1) hw0 hy0 hy_deriv
      (hbounds.mono fun s ⟨_, _, _, _, hwn, _⟩ ↦ by rw [hwn, one_mul])
  have hu0_val : u 0 0 = 0 := by rw [hu0]; simp [amb2]
  have hu0_deriv : HasDerivAt (fun s ↦ u s 0) 0 0 :=
    hasDerivAt_zero_of_bound_abs (C := 10) hu0_val hy0 hy_deriv
      (hbounds.mono fun s ⟨_, _, _, _, _, hu0_bd⟩ ↦ by simpa [Real.norm_eq_abs] using hu0_bd)
  have hu1_deriv : HasDerivAt (fun s ↦ u s 1) 0 0 := by
    have hdiff0 : DifferentiableAt ℝ (fun s ↦ u s 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : AmbientSpace 1 →L[ℝ] ℝ).differentiableAt.comp 0 hu_diff
    have hdiff1 : DifferentiableAt ℝ (fun s ↦ u s 1) 0 :=
      (EuclideanSpace.proj (1 : Fin 2) : AmbientSpace 1 →L[ℝ] ℝ).differentiableAt.comp 0 hu_diff
    have hsum : HasDerivAt (fun s ↦ (u s 0) ^ 2 + (u s 1) ^ 2) 0 0 := by
      have hconst : (fun s ↦ (u s 0) ^ 2 + (u s 1) ^ 2) = fun _ ↦ (1 : ℝ) := funext fun s ↦ by
        have h1 := unitSphere_inner_self (σ s).proj
        rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
        simp only [RCLike.inner_apply, conj_trivial] at h1
        change u s 0 * u s 0 + u s 1 * u s 1 = 1 at h1
        linarith [sq (u s 0), sq (u s 1)]
      rw [hconst]
      exact hasDerivAt_const 0 (1 : ℝ)
    have hpow := (hu0_deriv.pow 2).add ((hdiff1.hasDerivAt).pow 2)
    have heq := hpow.unique hsum
    have hu1_0 : u 0 1 = (-1 : ℝ) ^ k := by rw [hu0]; simp [amb2]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hu0_val, mul_zero,
      zero_add, hu1_0] at heq
    have hderiv1 : deriv (fun s ↦ u s 1) 0 = 0 :=
      (mul_eq_zero.mp heq).resolve_left (mul_ne_zero (by norm_num) (zpow_ne_zero k (by norm_num)))
    have hd := hdiff1.hasDerivAt
    rw [hderiv1] at hd
    exact hd
  have hu_deriv : HasDerivAt u 0 0 := by
    have hu_eq : u = fun s ↦ amb2 (u s 0) (u s 1) :=
      funext fun s ↦ by ext i; fin_cases i <;> rfl
    have h0 : amb2 (0 : ℝ) 0 = 0 := by ext i; fin_cases i <;> rfl
    rw [hu_eq, ← h0]
    exact hasDerivAt_amb2 hu0_deriv hu1_deriv
  have hproj_mfd : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s ↦ (σ s).proj) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hcomp : mvfderiv (𝓡 1) ((↑) : UnitSphere 1 → AmbientSpace 1) (σ 0).proj
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s ↦ (σ s).proj) 0 v) = 0 := by
      rw [← mvfderiv_comp_apply 0
        ((contMDiff_coe_sphere (n := 1) (m := ∞) (σ 0).proj).mdifferentiableAt (by simp))
        hproj_md v]
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, AmbientSpace 1) u 0 v = 0
      rw [mfderiv_eq_fderiv, hu_deriv.hasFDerivAt.fderiv]
      simp
    exact (sphereTangentCLE (σ 0).proj).injective (Subtype.ext (by
      rw [coe_sphereTangentCLE_apply, hcomp, zero_apply, map_zero, ZeroMemClass.coe_zero]))
  have hw_mfd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, AmbientSpace 1) w 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [mfderiv_eq_fderiv, hw_deriv.hasFDerivAt.fderiv]
    simp
  have hσ_mfd : mfderiv 𝓘(ℝ, ℝ) ICot σ 0 = 0 := by
    let G : UnitSphere 1 × AmbientSpace 1 → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) :=
      fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) p.1 (ambientToCotangent p.1 p.2)
    have hσ_eq : σ = G ∘ fun s ↦ ((σ s).proj, w s) := funext fun s ↦
      TauCeti.CotangentBundle.ext rfl (by simp [G, w])
    have hp0 := mfderiv_prod_eq_zero hproj_md hw_md hproj_mfd hw_mfd
    have hG_md : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, AmbientSpace 1)) ICot G ((σ 0).proj, w 0) :=
      ((contMDiff_ambientToCotangent 1) ((σ 0).proj, w 0)).mdifferentiableAt (by simp)
    rw [hσ_eq, mfderiv_comp 0 hG_md (hproj_md.prodMk hw_md), hp0,
      ContinuousLinearMap.comp_zero]
  refine ⟨hσ_mfd, fun z hz_diff hz0 hz_mem ↦ ?_⟩
  have hz_bound : ∀ᶠ s in 𝓝 0, ‖z s‖ ≤ 24 * |y s| := by
    filter_upwards [hz_mem, hbounds, hu1_half] with s ⟨t₁, ht₁, hz₁⟩
        ⟨_, _, _, _, hwn, _⟩ hu1
    have ht1_u1 : (-1 : ℝ) ^ k * (u s 1) = 2 / √(4 + 25 * (t₁ 0) ^ 6) := by
      change (-1 : ℝ) ^ k * ((σ s).proj : AmbientSpace 1) 1 = _
      rw [ht₁, hΩ_proj, hrot_u0 t₁]
      calc (-1 : ℝ) ^ k * (((-1 : ℝ) ^ k / √(4 + 25 * (t₁ 0) ^ 6)) * 2)
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * 2 / √(4 + 25 * (t₁ 0) ^ 6) := by ring
        _ = 2 / √(4 + 25 * (t₁ 0) ^ 6) := by rw [hpow_sq, one_mul]
    have hsqrt_pos : 0 < √(4 + 25 * (t₁ 0) ^ 6) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_ge : 2 ≤ √(4 + 25 * (t₁ 0) ^ 6) := two_le_sqrt_four_add_25_pow_6 (t₁ 0)
    have hsqrt_lt : √(4 + 25 * (t₁ 0) ^ 6) < 4 := by
      rw [ht1_u1, lt_div_iff₀ hsqrt_pos] at hu1
      linarith
    have ht1_le2 : |t₁ 0| ≤ 2 := abs_le_two_of_sqrt_four_add_25_pow_6_lt_four hsqrt_lt
    have hw_t1 : ‖w s‖ = (2 * (t₁ 0) ^ 2 + 5 * (t₁ 0) ^ 8) / √(4 + 25 * (t₁ 0) ^ 6) := by
      change ‖cotangentToAmbient (σ s).proj (σ s).2‖ = _
      rw [ht₁, hΩ_amb t₁, norm_smul, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere,
        mul_one, Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_zpow, abs_neg, abs_one,
        one_zpow, one_mul, abs_of_nonneg (by positivity), abs_of_pos hsqrt_pos]
    have ht1_sq_le : (t₁ 0) ^ 2 ≤ 2 * ‖w s‖ := by
      rw [hw_t1, mul_div_assoc', le_div_iff₀ hsqrt_pos]
      have h1 : (t₁ 0) ^ 2 * √(4 + 25 * (t₁ 0) ^ 6) ≤ (t₁ 0) ^ 2 * 4 := by gcongr
      have h8 : 0 ≤ (t₁ 0) ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul]; positivity
      linarith
    have hz_s : |z s| = 3 * |t₁ 0| ^ 5 / √(4 + 25 * (t₁ 0) ^ 6) := by
      rw [hz₁, hγ_eq t₁, abs_div, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow,
        abs_of_pos hsqrt_pos]
    have ht1_cube_le : |t₁ 0| ^ 3 ≤ 8 := by
      calc |t₁ 0| ^ 3 ≤ (2 : ℝ) ^ 3 := by gcongr
        _ = 8 := by norm_num
    have hz_bd : |z s| ≤ 24 * ‖w s‖ := by
      have hpow5 : |t₁ 0| ^ 5 = |t₁ 0| ^ 3 * (t₁ 0) ^ 2 := by
        rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, sq_abs]
      calc |z s| = 3 * |t₁ 0| ^ 5 / √(4 + 25 * (t₁ 0) ^ 6) := hz_s
        _ ≤ 3 * |t₁ 0| ^ 5 / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsqrt_ge
        _ = (3 / 2 : ℝ) * (|t₁ 0| ^ 3 * (t₁ 0) ^ 2) := by rw [hpow5]; ring
        _ ≤ (3 / 2 : ℝ) * (8 * (2 * ‖w s‖)) := by gcongr
        _ = 24 * ‖w s‖ := by ring
    change |z s| ≤ 24 * |y s|
    linarith [hwn]
  exact (hasDerivAt_zero_of_bound_abs (C := 24) hz0 hy0 hy_deriv hz_bound).unique
    hz_diff.hasDerivAt |>.symm

/-- Example 4.1 (4) on `ℝ`: the spun quintic-cusp family has `Θ'(r) = 30r^2 / (4 + 25r^6)` with
`0` as unique singular point of `ν_{θ₀}`, is creative (and creates an envelope) iff `θ₀ ∈ πℤ`,
creates the unique envelope `t ↦ (t^2, t^5)` when `θ₀ ∈ πℤ`, and its creator `Ω : ℝ → T*S¹` and
horizontal contactization lift `(Ω, γ̃) : ℝ → J¹(S¹, ℝ)` have exact `dΘ` fiber coordinate
`(-(-1)^k * (2t^2 + 5t^8)) / √(4 + 25t^6)`, vanishing differential at `0`, and singular images at
`0` (no differentiable curve through `0` lying locally in either image can have nonzero derivative
at `0`). -/
theorem example4_1_4 {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (θ₀ : ℝ) :
    let ν₀ : ℝ → AmbientSpace 1 :=
      fun r ↦ (1 / √(4 + 25 * r ^ 6)) • WithLp.toLp 2 ![-5 * r ^ 3, 2]
    let νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun t ↦ unitVecAngle (Real.pi / 2 + θ₀ + Real.arctan (5 * (t 0) ^ 3 / 2))
    let φθ₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5] + α (t 0) • rotQuarter (νθ₀ t : AmbientSpace 1)
    let Θ : ℝ → ℝ := fun r ↦ Real.pi / 2 + θ₀ + Real.arctan (5 * r ^ 3 / 2)
    (∀ r : ℝ, (νθ₀ (WithLp.toLp 2 fun _ ↦ r) : AmbientSpace 1) = rotAngle θ₀ (ν₀ r)) ∧
      (∀ r : ℝ, HasDerivAt Θ (30 * r ^ 2 / (4 + 25 * r ^ 6)) r) ∧
      (∀ t : EuclideanSpace ℝ (Fin 1),
        (mfderiv (𝓡 1) (𝓡 1) νθ₀ t = 0 ↔ t 0 = 0) ∧
        (Function.Bijective (mfderiv (𝓡 1) (𝓡 1) νθ₀ t) ↔ t 0 ≠ 0)) ∧
      (CreatesEnvelope φθ₀ νθ₀ ↔ IsCreative φθ₀ νθ₀) ∧
      (IsCreative φθ₀ νθ₀ ↔ ∃ k : ℤ, θ₀ = k * Real.pi) ∧
      (∀ k : ℤ, θ₀ = k * Real.pi →
        CreatesUniqueEnvelope φθ₀ νθ₀ ∧
          IsEnvelope φθ₀ νθ₀ (fun t ↦ WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5]) ∧
          ∃ Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
            IsCreator φθ₀ νθ₀ Ω ∧
            TauCeti.IsHorizontalMap (𝓡 1)
              (TauCeti.CotangentBundle.liouvilleForm (𝓡 1)
                (UnitSphere 1)).contactization.kerDistribution
              (fun t ↦ (Ω t, supportFn φθ₀ νθ₀ t)) ∧
            (∀ t, ⟪cotangentToAmbient (Ω t).proj (Ω t).2,
              rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ =
                (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6) ∧
              cotangentToAmbient (Ω t).proj (Ω t).2 =
                ((-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6)) •
                  rotQuarter (νθ₀ t : AmbientSpace 1) ∧
              (Ω t).2 (tangentSpaceCast (𝓡 1) (νθ₀ t) (Ω t).proj
                (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
                  ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))))) =
                (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6)) ∧
            mfderiv (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) Ω 0 = 0 ∧
            mfderiv (𝓡 1)
              (((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ))
              (fun t ↦ (Ω t, supportFn φθ₀ νθ₀ t)) 0 = 0 ∧
            (∀ σ : ℝ → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
              MDifferentiableAt 𝓘(ℝ, ℝ)
                ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) σ 0 →
              σ 0 = Ω 0 → (∀ᶠ s in 𝓝 0, σ s ∈ Set.range Ω) →
              mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) σ 0 = 0) ∧
            (∀ τ : ℝ → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) × ℝ,
              MDifferentiableAt 𝓘(ℝ, ℝ)
                (((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) τ 0 →
              τ 0 = (Ω 0, supportFn φθ₀ νθ₀ 0) →
              (∀ᶠ s in 𝓝 0, τ s ∈ Set.range (fun t ↦ (Ω t, supportFn φθ₀ νθ₀ t))) →
              mfderiv 𝓘(ℝ, ℝ)
                (((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ))
                τ 0 = 0)) := by
  intro ν₀ νθ₀ φθ₀ Θ
  have hrot : ∀ r : ℝ, (νθ₀ (WithLp.toLp 2 fun _ ↦ r) : AmbientSpace 1) = rotAngle θ₀ (ν₀ r) :=
    fun r ↦ ex4_angle_eq θ₀ r
  have hΘ_deriv : ∀ r : ℝ, HasDerivAt Θ (30 * r ^ 2 / (4 + 25 * r ^ 6)) r :=
    ex4_theta_hasDerivAt θ₀
  have hΘ_md : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : EuclideanSpace ℝ (Fin 1) ↦ Θ (t 0)) :=
    ((ex4_theta_contDiff θ₀).comp contDiff_coord0).contMDiff
  have hν_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ νθ₀ := contMDiff_unitVecAngle.comp hΘ_md
  have hφ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φθ₀ :=
    ((contDiff_amb2 (contDiff_id.pow 2) (contDiff_id.pow 5)).comp contDiff_coord0).contMDiff.add
      ((hα.comp contDiff_coord0).contMDiff.smul (contMDiff_rotQuarter_sphere hν_smooth))
  have hΘ_mvd : ∀ t : EuclideanSpace ℝ (Fin 1),
      mvfderiv (𝓡 1) (fun y : EuclideanSpace ℝ (Fin 1) ↦ Θ (y 0)) t unitTangent1 =
        30 * (t 0) ^ 2 / (4 + 25 * (t 0) ^ 6) := fun t ↦ by
    rw [mvfderiv_comp_coord0 (hΘ_deriv (t 0)) t rfl unitTangent1,
      tanCoord0_unitTangent1 t, one_smul]
  have hΘ_nz : ∀ t : EuclideanSpace ℝ (Fin 1),
      mvfderiv (𝓡 1) (fun y ↦ Θ (y 0)) t unitTangent1 ≠ 0 ↔ t 0 ≠ 0 := fun t ↦ by
    rw [hΘ_mvd t]; simp [div_eq_zero_iff, (by positivity : (0 : ℝ) < 4 + 25 * (t 0) ^ 6).ne']
  have hsing := sphere_mfderiv_sing_iff_coord0_eq_zero (ν := νθ₀) hΘ_md (fun _ ↦ rfl) hΘ_nz
  have hsupp_eq : supportFn φθ₀ νθ₀ = fun t : EuclideanSpace ℝ (Fin 1) ↦
      (-3 * (t 0) ^ 5 * Real.cos θ₀ - (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8) * Real.sin θ₀) /
        √(4 + 25 * (t 0) ^ 6) := funext fun t ↦ by
    rw [supportFn_apply]
    have hr := hrot (t 0)
    rw [show (WithLp.toLp 2 fun _ ↦ t 0 : EuclideanSpace ℝ (Fin 1)) = t from toEuc1_coord t] at hr
    exact ex4_gamma_eq θ₀ (t 0) (α (t 0)) _ hr
  have hcre_equiv := gauge_theorem1_n1_euclidean hφ_smooth hν_smooth
  have henv_of_mem : ∀ k : ℤ, θ₀ = k * Real.pi →
      CreatesUniqueEnvelope φθ₀ νθ₀ ∧
        IsEnvelope φθ₀ νθ₀ (fun t ↦ WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5]) ∧
        ∃ Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
          IsCreator φθ₀ νθ₀ Ω ∧
          TauCeti.IsHorizontalMap (𝓡 1)
            (TauCeti.CotangentBundle.liouvilleForm (𝓡 1)
              (UnitSphere 1)).contactization.kerDistribution
            (fun t ↦ (Ω t, supportFn φθ₀ νθ₀ t)) ∧
          (∀ t, ⟪cotangentToAmbient (Ω t).proj (Ω t).2,
            rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ =
              (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6) ∧
            cotangentToAmbient (Ω t).proj (Ω t).2 =
              ((-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6)) •
                rotQuarter (νθ₀ t : AmbientSpace 1) ∧
            (Ω t).2 (tangentSpaceCast (𝓡 1) (νθ₀ t) (Ω t).proj
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
                ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))))) =
              (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6)) ∧
          mfderiv (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) Ω 0 = 0 ∧
          mfderiv (𝓡 1)
            (((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ))
            (fun t ↦ (Ω t, supportFn φθ₀ νθ₀ t)) 0 = 0 ∧
          (∀ σ : ℝ → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
            MDifferentiableAt 𝓘(ℝ, ℝ)
              ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) σ 0 →
            σ 0 = Ω 0 → (∀ᶠ s in 𝓝 0, σ s ∈ Set.range Ω) →
            mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) σ 0 = 0) ∧
          (∀ τ : ℝ → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) × ℝ,
            MDifferentiableAt 𝓘(ℝ, ℝ)
              (((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) τ 0 →
            τ 0 = (Ω 0, supportFn φθ₀ νθ₀ 0) →
            (∀ᶠ s in 𝓝 0, τ s ∈ Set.range (fun t ↦ (Ω t, supportFn φθ₀ νθ₀ t))) →
            mfderiv 𝓘(ℝ, ℝ)
              (((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) τ 0 = 0) := by
    intro k hk
    let f₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5]
    have hf₀_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ f₀ :=
      ((contDiff_amb2 (contDiff_id.pow 2) (contDiff_id.pow 5)).comp contDiff_coord0).contMDiff
    have hν_k : ∀ t : EuclideanSpace ℝ (Fin 1),
        (νθ₀ t : AmbientSpace 1) =
          ((-1 : ℝ) ^ k / √(4 + 25 * (t 0) ^ 6)) • amb2 (-5 * (t 0) ^ 3) 2 := fun t ↦ by
      have hr := hrot (t 0)
      rw [show (WithLp.toLp 2 fun _ ↦ t 0 : EuclideanSpace ℝ (Fin 1)) = t from toEuc1_coord t] at hr
      rw [hr, hk, rotAngle_pi_mul_int, smul_smul, mul_one_div]; rfl
    have hf₀_env : IsEnvelope φθ₀ νθ₀ f₀ := by
      refine ⟨fun t ↦ ?_, hf₀_smooth, hν_smooth, fun t v ↦ ?_⟩
      · rw [mem_hyperplane_iff]
        have hsub : f₀ t - φθ₀ t = -(α (t 0)) • rotQuarter (νθ₀ t : AmbientSpace 1) := by
          simp only [f₀, φθ₀, sub_add_cancel_left, neg_smul]
        rw [hsub, real_inner_smul_left, inner_rotQuarter_self, mul_zero]
      · have hd : HasDerivAt (fun r : ℝ ↦ amb2 (r ^ 2) (r ^ 5))
            (amb2 (2 * (t 0)) (5 * (t 0) ^ 4)) (t 0) :=
          hasDerivAt_amb2 (by simpa using hasDerivAt_pow 2 (t 0))
            (by simpa using hasDerivAt_pow 5 (t 0))
        rw [show f₀ = fun y ↦ amb2 ((y 0) ^ 2) ((y 0) ^ 5) from rfl,
          mvfderiv_comp_coord0 hd t rfl v, hν_k t, real_inner_smul_left, real_inner_smul_right,
          inner_amb2]
        ring
    have huniq := (unique_envelope_of_dense_nonzero_angle_deriv (ν := νθ₀) hΘ_md (fun _ ↦ rfl)
      (fun t ht ↦ (hΘ_nz t).mpr ht) hf₀_env).1
    let ωv : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 := creatorVecOfEnvelope φθ₀ νθ₀ f₀
    let Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) :=
      fun t ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (νθ₀ t)
        (ambientToCotangent (νθ₀ t) (ωv t))
    have hΩ_cre : IsCreator φθ₀ νθ₀ Ω := lemma2_10_isCreator hf₀_env
    have hγ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (supportFn φθ₀ νθ₀) :=
      contMDiff_supportFn hφ_smooth hν_smooth
    have hhor := (isCreator_iff_isHorizontalMap_contactization hν_smooth hγ_smooth).mp hΩ_cre |>.2.2
    have hω_coord : ∀ t,
        ⟪ωv t, rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ =
          (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6) ∧
        ωv t =
          ((-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6)) •
            rotQuarter (νθ₀ t : AmbientSpace 1) := fun t ↦
      ex4_omega_coord_eq hk (fun _ ↦ rfl) (fun _ ↦ rfl) t
    have hΩ_amb : ∀ t, cotangentToAmbient (Ω t).proj (Ω t).2 = ωv t := fun t ↦ by
      have hperp : ⟪ωv t, (νθ₀ t : AmbientSpace 1)⟫_ℝ = 0 := by
        rw [(hω_coord t).2, real_inner_smul_left, inner_rotQuarter_self, mul_zero]
      exact cotangentToAmbient_ambientToCotangent hperp
    have hΩ_coords : ∀ t, ⟪cotangentToAmbient (Ω t).proj (Ω t).2,
          rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ =
            (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6) ∧
          cotangentToAmbient (Ω t).proj (Ω t).2 =
            ((-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6)) •
              rotQuarter (νθ₀ t : AmbientSpace 1) ∧
          (Ω t).2 (tangentSpaceCast (𝓡 1) (νθ₀ t) (Ω t).proj
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
              ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))))) =
            (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6) := by
      intro t
      have hw := hω_coord t
      have h1 : ⟪cotangentToAmbient (Ω t).proj (Ω t).2,
          rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ =
          (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6) := by
        rw [hΩ_amb t]; exact hw.1
      have h2 : cotangentToAmbient (Ω t).proj (Ω t).2 =
          ((-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6)) •
            rotQuarter (νθ₀ t : AmbientSpace 1) := by
        rw [hΩ_amb t]; exact hw.2
      have hpush : mvfderiv (𝓡 1) ((↑) : UnitSphere 1 → AmbientSpace 1) (νθ₀ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0)))) =
          rotQuarter (νθ₀ t : AmbientSpace 1) := by
        let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
          TauCeti.finrank_euclideanSpace_fin_succ_fact 1
        have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1)
            ((↑) : UnitSphere 1 → AmbientSpace 1) (unitVecAngle (Θ (t 0))) :=
          (contMDiff_coe_sphere (n := 1) (m := ∞) (unitVecAngle (Θ (t 0)))).mdifferentiableAt
            (by simp)
        have hu : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0)) :=
          (contMDiff_unitVecAngle (Θ (t 0))).mdifferentiableAt (by simp)
        change mvfderiv (𝓡 1) ((↑) : UnitSphere 1 → AmbientSpace 1) (unitVecAngle (Θ (t 0)))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
              ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0)))) = _
        rw [← mvfderiv_comp_apply (Θ (t 0)) hcoe hu ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))),
          mvfderiv_eq_fderiv]
        change fderiv ℝ (fun θ : ℝ ↦ (unitVecAngle θ : AmbientSpace 1)) (Θ (t 0)) 1 = _
        rw [(hasDerivAt_coe_unitVecAngle (Θ (t 0))).hasFDerivAt.fderiv,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul, tauVecAngle_eq_neg_rotQuarter,
          neg_neg]
      have h3 : (Ω t).2 (tangentSpaceCast (𝓡 1) (νθ₀ t) (Ω t).proj
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))))) =
          (-(-1 : ℝ) ^ k * (2 * (t 0) ^ 2 + 5 * (t 0) ^ 8)) / √(4 + 25 * (t 0) ^ 6) := by
        change (ambientToCotangent (νθ₀ t) (ωv t))
            (tangentSpaceCast (𝓡 1) (νθ₀ t) (νθ₀ t)
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
                ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))))) = _
        rw [show tangentSpaceCast (𝓡 1) (νθ₀ t) (νθ₀ t)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
              ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0)))) =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))) from rfl,
          ambientToCotangent_apply, hpush]
        exact hw.1
      exact ⟨h1, h2, h3⟩
    have hγ_mvd0 : mvfderiv (𝓡 1) (supportFn φθ₀ νθ₀) 0 = 0 := by
      ext1 v
      have hd := ex4_gamma_hasDerivAt θ₀ 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
        add_zero, sub_zero, zero_div] at hd
      rw [hsupp_eq, mvfderiv_comp_coord0 hd 0 rfl v, smul_zero, zero_apply]
    have hν0 : mfderiv (𝓡 1) (𝓡 1) νθ₀ 0 = 0 := (hsing 0).1.mpr rfl
    have hωv_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ ωv :=
      hf₀_smooth.sub (hγ_smooth.smul (contMDiff_coe_unitSphere1 hν_smooth))
    have hωv0 : mfderiv (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ωv 0 = 0 := by
      ext1 v
      have h0 : amb2 (0 : ℝ) 0 = 0 := by ext i; fin_cases i <;> rfl
      have hd : HasDerivAt (fun r : ℝ ↦ amb2 (r ^ 2) (r ^ 5)) 0 0 := h0 ▸
        hasDerivAt_amb2 (by simpa using hasDerivAt_pow 2 (0 : ℝ))
          (by simpa using hasDerivAt_pow 5 (0 : ℝ))
      have hf0v : mvfderiv (𝓡 1) f₀ 0 v = 0 := by
        rw [show f₀ = fun y ↦ amb2 ((y 0) ^ 2) ((y 0) ^ 5) from rfl,
          mvfderiv_comp_coord0 hd 0 rfl v, smul_zero]
      have hsm0v : mvfderiv (𝓡 1)
          ((supportFn φθ₀ νθ₀) • fun y ↦ (νθ₀ y : AmbientSpace 1)) 0 v = 0 := by
        rw [mvfderiv_smul ((hγ_smooth 0).mdifferentiableAt (by simp))
            (((contMDiff_coe_unitSphere1 hν_smooth) 0).mdifferentiableAt (by simp)),
          add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        have hγ_val0 : supportFn φθ₀ νθ₀ 0 = 0 := by rw [hsupp_eq]; simp
        have hg0v : mvfderiv (𝓡 1) (supportFn φθ₀ νθ₀) 0 v = 0 := by rw [hγ_mvd0, zero_apply]
        rw [hγ_val0, zero_smul, zero_add, hg0v, zero_smul]
      rw [← mvfderiv_apply_eq_mfderiv_apply,
        show ωv = f₀ - (supportFn φθ₀ νθ₀) • fun y ↦ (νθ₀ y : AmbientSpace 1) from rfl,
        mvfderiv_sub ((hf₀_smooth 0).mdifferentiableAt (by simp))
          (((hγ_smooth 0).mdifferentiableAt (by simp)).smul
            (((contMDiff_coe_unitSphere1 hν_smooth) 0).mdifferentiableAt (by simp))),
        sub_apply, hf0v, hsm0v, sub_zero, zero_apply]; rfl
    have hp0 := mfderiv_prod_eq_zero ((hν_smooth 0).mdifferentiableAt (by simp))
      ((hωv_smooth 0).mdifferentiableAt (by simp)) hν0 hωv0
    have hΩ0 : mfderiv (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) Ω 0 = 0 := by
      let Ψ : UnitSphere 1 × AmbientSpace 1 → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) :=
        fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) p.1
          (ambientToCotangent p.1 p.2)
      rw [show Ω = Ψ ∘ (fun t ↦ (νθ₀ t, ωv t)) from rfl,
        mfderiv_comp 0 (((contMDiff_ambientToCotangent 1) (νθ₀ 0, ωv 0)).mdifferentiableAt
          (by simp))
          (((hν_smooth 0).mdifferentiableAt (by simp)).prodMk
            ((hωv_smooth 0).mdifferentiableAt (by simp))),
        hp0, ContinuousLinearMap.comp_zero]
    have hγ_mf0 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (supportFn φθ₀ νθ₀) 0 = 0 := by
      ext1 v; rw [← mvfderiv_apply_eq_mfderiv_apply, hγ_mvd0, zero_apply, zero_apply]; rfl
    have hγ_k : ∀ t, supportFn φθ₀ νθ₀ t =
        (-1 : ℝ) ^ k * (-3 * (t 0) ^ 5) / √(4 + 25 * (t 0) ^ 6) := fun t ↦ by
      rw [hsupp_eq, hk, Real.cos_int_mul_pi, Real.sin_int_mul_pi]; ring
    have hsing_Ω : ∀ σ : ℝ → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
        MDifferentiableAt 𝓘(ℝ, ℝ)
          ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) σ 0 →
        σ 0 = Ω 0 → (∀ᶠ s in 𝓝 0, σ s ∈ Set.range Ω) →
        mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) σ 0 = 0 :=
      fun σ hσd hσ0 hσm ↦
        (ex4_singular_image hk (fun _ ↦ rfl) (fun _ ↦ rfl) (fun t ↦ (hΩ_coords t).2.1) hγ_k
          σ hσd hσ0 hσm).1
    have hsing_J1 : ∀ τ : ℝ → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) × ℝ,
        MDifferentiableAt 𝓘(ℝ, ℝ)
          (((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) τ 0 →
        τ 0 = (Ω 0, supportFn φθ₀ νθ₀ 0) →
        (∀ᶠ s in 𝓝 0, τ s ∈ Set.range (fun t ↦ (Ω t, supportFn φθ₀ νθ₀ t))) →
        mfderiv 𝓘(ℝ, ℝ)
          (((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) τ 0 = 0 := by
      intro τ hτd hτ0 hτm
      let ICot := (𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      have hfst_sm : ContMDiff (ICot.prod 𝓘(ℝ, ℝ)) ICot ∞
          (Prod.fst : TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) × ℝ → _) := contMDiff_fst
      have hsnd_sm : ContMDiff (ICot.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (Prod.snd : TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) × ℝ → ℝ) := contMDiff_snd
      have hfst_md : MDifferentiableAt 𝓘(ℝ, ℝ) ICot (fun s ↦ (τ s).1) 0 :=
        ((hfst_sm (τ 0)).mdifferentiableAt (by simp)).comp 0 hτd
      have hsnd_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ (τ s).2) 0 :=
        ((hsnd_sm (τ 0)).mdifferentiableAt (by simp)).comp 0 hτd
      have hsing := ex4_singular_image hk (fun _ ↦ rfl) (fun _ ↦ rfl) (fun t ↦ (hΩ_coords t).2.1)
        hγ_k (fun s ↦ (τ s).1) hfst_md (congrArg Prod.fst hτ0)
        (hτm.mono fun s ⟨t, ht⟩ ↦ ⟨t, congrArg Prod.fst ht⟩)
      have hz0 : (τ 0).2 = 0 := by rw [congrArg Prod.snd hτ0, hγ_k 0]; simp
      have hz_deriv : deriv (fun s ↦ (τ s).2) 0 = 0 :=
        hsing.2 (fun s ↦ (τ s).2) (mdifferentiableAt_iff_differentiableAt.mp hsnd_md) hz0
          (hτm.mono fun s ⟨t, ht⟩ ↦ ⟨t, congrArg Prod.fst ht.symm, congrArg Prod.snd ht.symm⟩)
      have hsnd_mfd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ (τ s).2) 0 = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        have hd := (mdifferentiableAt_iff_differentiableAt.mp hsnd_md).hasDerivAt.hasFDerivAt.fderiv
        rw [mfderiv_eq_fderiv, hd]
        simp [hz_deriv]
      exact mfderiv_prod_eq_zero hfst_md hsnd_md hsing.1 hsnd_mfd
    exact ⟨huniq, hf₀_env, Ω, hΩ_cre, hhor, hΩ_coords, hΩ0,
      mfderiv_prod_eq_zero ((hΩ_cre.smooth_Ω 0).mdifferentiableAt (by simp))
        ((hγ_smooth 0).mdifferentiableAt (by simp)) hΩ0 hγ_mf0,
      hsing_Ω, hsing_J1⟩
  have hcre_iff : IsCreative φθ₀ νθ₀ ↔ ∃ k : ℤ, θ₀ = k * Real.pi := by
    constructor
    · intro hcre
      obtain ⟨a, ha_smooth, ha_deriv⟩ :=
        (gauge_theorem1_n1_of_global_lift (ν := νθ₀) hφ_smooth hν_smooth hΘ_md
          (fun _ ↦ rfl)).2.1.mp hcre
      let a_r : ℝ → ℝ := fun r ↦ a (toEuc1 r)
      let b : ℝ → ℝ := fun r ↦
        (-30 * r * (2 * r ^ 2 + 5 * r ^ 8) * Real.cos θ₀ -
          (16 + 110 * r ^ 6 + 625 * r ^ 12) * Real.sin θ₀) / (30 * √(4 + 25 * r ^ 6))
      have heq_mul : ∀ r : ℝ, r ≠ 0 → r * a_r r = b r := fun r hr ↦ by
        have hd := ha_deriv (toEuc1 r) unitTangent1
        rw [hsupp_eq, mvfderiv_comp_coord0 (ex4_gamma_hasDerivAt θ₀ r) (toEuc1 r) rfl unitTangent1,
          tanCoord0_unitTangent1 (toEuc1 r), one_smul, hΘ_mvd (toEuc1 r)] at hd
        have hpos : (0 : ℝ) < 4 + 25 * r ^ 6 := by positivity
        have hsq : (0 : ℝ) < √(4 + 25 * r ^ 6) := Real.sqrt_pos.mpr hpos
        change (-30 * r ^ 2 * (2 * r ^ 2 + 5 * r ^ 8) * Real.cos θ₀ -
            r * (16 + 110 * r ^ 6 + 625 * r ^ 12) * Real.sin θ₀) /
            (√(4 + 25 * r ^ 6) * (4 + 25 * r ^ 6)) =
          a_r r * (30 * r ^ 2 / (4 + 25 * r ^ 6)) at hd
        dsimp only [b]; field_simp [hr, hpos.ne', hsq.ne'] at hd ⊢; linarith
      have ha_cont : ContinuousAt a_r 0 :=
        (ha_smooth.continuous.comp contDiff_toEuc1.continuous).continuousAt
      have hlim_lhs : Filter.Tendsto (fun r : ℝ ↦ r * a_r r) (𝓝[≠] 0) (𝓝 0) := by
        have h : Filter.Tendsto (fun r : ℝ ↦ r * a_r r) (𝓝[≠] 0) (𝓝 (0 * a_r 0)) :=
          ((continuousAt_id (x := (0 : ℝ))).mul ha_cont).tendsto.mono_left nhdsWithin_le_nhds
        simpa [zero_mul] using h
      have hlim_rhs : Filter.Tendsto b (𝓝[≠] 0) (𝓝 (-16 * Real.sin θ₀ / 60)) := ex4_b_tendsto θ₀
      have h0_eq : (0 : ℝ) = -16 * Real.sin θ₀ / 60 :=
        tendsto_nhds_unique
          (hlim_lhs.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ heq_mul r hr)) hlim_rhs
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (by linarith : Real.sin θ₀ = 0)
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, hk⟩
      exact hcre_equiv.mp (henv_of_mem k hk).1.createsEnvelope
  exact ⟨hrot, hΘ_deriv, hsing, hcre_equiv, hcre_iff, henv_of_mem⟩

/-- **Smooth non-factorization in Example 4.1 (4) (Remark 1.1 (4))**: when `θ₀ = k * π`, no
smooth `ξ : S¹ → ℝ` satisfies `supportFn φθ₀ νθ₀ = ξ ∘ νθ₀`, and no smooth `1`-form section
`σ : S¹ → T*S¹` satisfies `Ω = σ ∘ νθ₀` for any creator `Ω` of `(φθ₀, νθ₀)`. -/
theorem example4_1_4_smooth_non_factorization {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) {θ₀ : ℝ} {k : ℤ}
    (hθ₀ : θ₀ = k * Real.pi) :
    let νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun t ↦ unitVecAngle (Real.pi / 2 + θ₀ + Real.arctan (5 * (t 0) ^ 3 / 2))
    let φθ₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5] + α (t 0) • rotQuarter (νθ₀ t : AmbientSpace 1)
    (∀ Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
        IsCreator φθ₀ νθ₀ Ω →
        ¬ ∃ σ : UnitSphere 1 → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
          ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) ∞ σ ∧
          ∀ t, Ω t = σ (νθ₀ t)) ∧
      ¬ ∃ ξ : UnitSphere 1 → ℝ,
        ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ξ ∧ supportFn φθ₀ νθ₀ = ξ ∘ νθ₀ := by
  intro νθ₀ φθ₀
  have hno_sigma :
      ∀ Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
        IsCreator φθ₀ νθ₀ Ω →
        ¬ ∃ σ : UnitSphere 1 → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
          ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) ∞ σ ∧
          ∀ t, Ω t = σ (νθ₀ t) := by
    rintro Ω hΩ ⟨σ, hσ_sm, hσ⟩
    have hex := (example4_1_4 hα θ₀).2.2.2.2.2 k hθ₀
    let f₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5]
    let f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ cotangentToAmbient (Ω t).proj (Ω t).2 +
        supportFn φθ₀ νθ₀ t • (νθ₀ t : AmbientSpace 1)
    have hf_eq : f = f₀ := by
      obtain ⟨g, _, hg_uniq⟩ := createsUniqueEnvelope_def.mp hex.1
      exact (hg_uniq f hΩ.envelope_isEnvelope).trans (hg_uniq f₀ hex.2.1).symm
    let Θ : ℝ → ℝ := fun r ↦ Real.pi / 2 + θ₀ + Real.arctan (5 * r ^ 3 / 2)
    let K : ℝ → ℝ := fun θ ↦
      ⟪cotangentToAmbient (σ (unitVecAngle θ)).proj (σ (unitVecAngle θ)).2,
        rotQuarter (unitVecAngle θ : AmbientSpace 1)⟫_ℝ
    have hK_sm : ContDiff ℝ ∞ K := by
      have hg : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞
          (fun v : UnitSphere 1 ↦ cotangentToAmbient (σ v).proj (σ v).2) :=
        (contMDiff_cotangentToAmbient 1).comp hσ_sm
      exact (contMDiff_iff_contDiff.mp (hg.comp contMDiff_unitVecAngle)).inner ℝ
        (rotQuarter.toContinuousLinearEquiv.contDiff.comp contDiff_coe_unitVecAngle)
    have hψ_eq (r : ℝ) :
        K (Θ r) = (-(-1 : ℝ) ^ k * (2 * r ^ 2 + 5 * r ^ 8)) / √(4 + 25 * r ^ 6) := by
      have hνr : νθ₀ (toEuc1 r) = unitVecAngle (Θ r) := rfl
      have hdot1 : K (Θ r) =
          ⟪cotangentToAmbient (Ω (toEuc1 r)).proj (Ω (toEuc1 r)).2,
            rotQuarter (νθ₀ (toEuc1 r) : AmbientSpace 1)⟫_ℝ := by
        dsimp only [K]
        rw [← hνr, ← hσ (toEuc1 r)]
      have hft := congrArg (fun g : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 ↦
        ⟪g (toEuc1 r), rotQuarter (νθ₀ (toEuc1 r) : AmbientSpace 1)⟫_ℝ) hf_eq
      dsimp only [f] at hft
      rw [inner_add_left, real_inner_smul_left, inner_self_rotQuarter, mul_zero, add_zero] at hft
      have hω_coord := (ex4_omega_coord_eq hθ₀ (α := α) (fun _ ↦ rfl) (fun _ ↦ rfl) (toEuc1 r)).1
      change ⟪f₀ (toEuc1 r) - supportFn φθ₀ νθ₀ (toEuc1 r) • (νθ₀ (toEuc1 r) : AmbientSpace 1),
        rotQuarter (νθ₀ (toEuc1 r) : AmbientSpace 1)⟫_ℝ = _ at hω_coord
      rw [inner_sub_left, real_inner_smul_left, inner_self_rotQuarter, mul_zero, sub_zero]
        at hω_coord
      simpa [toEuc1_apply] using hdot1.trans (hft.trans hω_coord)
    have hderiv_wayA : ∀ r : ℝ,
        deriv (K ∘ Θ) r = r * (deriv K (Θ r) * (30 * r / (4 + 25 * r ^ 6))) := fun r ↦ by
      have hKd := (hK_sm.differentiable (by simp) (Θ r)).hasDerivAt
      have hΘd := ex4_theta_hasDerivAt θ₀ r
      rw [(hKd.comp r hΘd).deriv]
      ring
    have hS_cont : ContinuousAt (fun r : ℝ ↦ deriv K (Θ r) * (30 * r / (4 + 25 * r ^ 6))) 0 := by
      have hdK : Continuous (deriv K) := (hK_sm.continuous_deriv (by simp))
      have hΘc : Continuous Θ := (ex4_theta_contDiff θ₀).continuous
      have hRc : Continuous (fun r : ℝ ↦ 30 * r / (4 + 25 * r ^ 6)) :=
        Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
      exact ((hdK.comp hΘc).mul hRc).continuousAt
    have hS0 : deriv K (Θ 0) * (30 * (0 : ℝ) / (4 + 25 * (0 : ℝ) ^ 6)) = 0 := by simp
    have hd_A : HasDerivAt (deriv (K ∘ Θ)) 0 0 := by
      rw [show deriv (K ∘ Θ) = fun r ↦ r * (deriv K (Θ r) * (30 * r / (4 + 25 * r ^ 6))) from
        funext hderiv_wayA]
      exact hasDerivAt_zero_mul_continuousAt hS_cont hS0
    let Q : ℝ → ℝ := fun r ↦
      (-(-1 : ℝ) ^ k * (2 * (4 + 40 * r ^ 6) * (4 + 25 * r ^ 6) -
        (2 + 5 * r ^ 6) * (150 * r ^ 6))) /
        (2 * √(4 + 25 * r ^ 6) * (4 + 25 * r ^ 6))
    have hderiv_wayB : ∀ r : ℝ, deriv (K ∘ Θ) r = r * Q r := fun r ↦ by
      have hfun : (K ∘ Θ) = fun s ↦
          (-(-1 : ℝ) ^ k * (2 * s ^ 2 + 5 * s ^ 8)) / √(4 + 25 * s ^ 6) := funext hψ_eq
      have hN : HasDerivAt (fun s : ℝ ↦ -(-1 : ℝ) ^ k * (2 * s ^ 2 + 5 * s ^ 8))
          (-(-1 : ℝ) ^ k * (4 * r + 40 * r ^ 7)) r := by
        have h1 := ((hasDerivAt_pow 2 r).const_mul 2).add ((hasDerivAt_pow 8 r).const_mul 5)
        exact (h1.const_mul (-(-1 : ℝ) ^ k)).congr_deriv (by ring)
      have hD : HasDerivAt (fun s : ℝ ↦ 4 + 25 * s ^ 6) (150 * r ^ 5) r :=
        (((hasDerivAt_pow 6 r).const_mul 25).const_add 4).congr_deriv (by ring)
      rw [hfun, (hasDerivAt_div_sqrt hN hD (by positivity)).deriv]
      have hpos : (0 : ℝ) < 4 + 25 * r ^ 6 := by positivity
      have hsq : (0 : ℝ) < √(4 + 25 * r ^ 6) := Real.sqrt_pos.mpr hpos
      dsimp only [Q]; field_simp [hpos.ne', hsq.ne']; ring
    have hQ_cont : ContinuousAt Q 0 :=
      (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦
        mul_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne')
          (by positivity)).continuousAt
    have hQ0 : Q 0 = -(-1 : ℝ) ^ k * 2 := by
      have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      dsimp only [Q]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, sub_zero, h4]
      ring
    have hd_B : HasDerivAt (deriv (K ∘ Θ)) (-(-1 : ℝ) ^ k * 2) 0 := by
      rw [show deriv (K ∘ Θ) = fun r ↦ r * Q r from funext hderiv_wayB]
      exact hasDerivAt_zero_mul_continuousAt hQ_cont hQ0
    have h0_eq := hd_A.unique hd_B
    have hne : -(-1 : ℝ) ^ k * 2 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero k (by norm_num))) (by norm_num)
    exact hne h0_eq.symm
  refine ⟨hno_sigma, ?_⟩
  rintro ⟨ξ, hξ_sm, hξ_eq⟩
  let σ : UnitSphere 1 → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) :=
    fun v ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) v (mvfderiv (𝓡 1) ξ v)
  have hσ_sm : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) ∞ σ := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    intro p₀
    rw [Bundle.contMDiffAt_totalSpace_iff]
    have hproj_tan : ContMDiff (𝓡 1).tangent (𝓡 1) ∞
        (TotalSpace.proj : TangentBundle (𝓡 1) (UnitSphere 1) → UnitSphere 1) :=
      contMDiff_proj (E := TangentSpace (𝓡 1))
    refine ⟨hproj_tan p₀, ?_⟩
    have hval : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
        (fun p : TangentBundle (𝓡 1) (UnitSphere 1) ↦ mvfderiv (𝓡 1) ξ p.1 p.2) :=
      ContMDiff.contMDiff_mvfderiv_apply hξ_sm (by simp)
    exact (hval p₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hν_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ νθ₀ :=
    contMDiff_unitVecAngle.comp (((ex4_theta_contDiff θ₀).comp contDiff_coord0).contMDiff)
  let Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) := σ ∘ νθ₀
  have hΩ_cre : IsCreator φθ₀ νθ₀ Ω := by
    refine ⟨hσ_sm.comp hν_smooth, hν_smooth, hξ_eq ▸ hξ_sm.comp hν_smooth, fun _ ↦ rfl,
      fun x v ↦ ?_⟩
    rw [hξ_eq]
    exact mvfderiv_comp_apply x ((hξ_sm (νθ₀ x)).mdifferentiableAt (by simp))
      ((hν_smooth x).mdifferentiableAt (by simp)) v
  exact hno_sigma Ω hΩ_cre ⟨σ, hσ_sm, fun _ ↦ rfl⟩

/-- Example 4.1 (4) on the punctured open domain `U = ℝ - {0}`: `ν_{θ₀}|_U` is nonsingular
everywhere, `(φ_{θ₀}|_U, ν_{θ₀}|_U)` creates a unique envelope `fU` for every `θ₀`, and
`‖fU(t)‖ → ∞` as `t → 0` whenever `θ₀ ∉ πℤ`. -/
theorem example4_1_4_punctured {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (θ₀ : ℝ) :
    let U : Opens (EuclideanSpace ℝ (Fin 1)) :=
      ⟨{t : EuclideanSpace ℝ (Fin 1) | t 0 ≠ 0},
        isOpen_ne_fun (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const⟩
    let ν₀ : ℝ → AmbientSpace 1 :=
      fun r ↦ (1 / √(4 + 25 * r ^ 6)) • WithLp.toLp 2 ![-5 * r ^ 3, 2]
    let νθ₀ : U → UnitSphere 1 :=
      fun t ↦ unitVecAngle (Real.pi / 2 + θ₀ + Real.arctan (5 * (t.1 0) ^ 3 / 2))
    let φθ₀ : U → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![(t.1 0) ^ 2, (t.1 0) ^ 5] +
        α (t.1 0) • rotQuarter (νθ₀ t : AmbientSpace 1)
    (∀ t : U, (νθ₀ t : AmbientSpace 1) = rotAngle θ₀ (ν₀ (t.1 0))) ∧
      (∀ t : U, Function.Bijective (mfderiv (𝓡 1) (𝓡 1) νθ₀ t)) ∧
      CreatesUniqueEnvelope φθ₀ νθ₀ ∧
      ((∀ k : ℤ, θ₀ ≠ k * Real.pi) →
        ∀ fU : U → AmbientSpace 1, IsEnvelope φθ₀ νθ₀ fU →
          Filter.Tendsto (fun t : U ↦ ‖fU t‖)
            (Filter.comap (Subtype.val : U → EuclideanSpace ℝ (Fin 1)) (𝓝 0)) Filter.atTop ∧
          ∀ g : ℝ → ℝ, (∀ (r : ℝ) (hr : r ≠ 0),
            g r = ‖fU ⟨WithLp.toLp 2 fun _ ↦ r, hr⟩‖) →
            Filter.Tendsto g (𝓝[≠] 0) Filter.atTop) := by
  intro U ν₀ νθ₀ φθ₀
  let Θ : U → ℝ := fun t ↦ Real.pi / 2 + θ₀ + Real.arctan (5 * (t.1 0) ^ 3 / 2)
  have hΘU : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ :=
    ((ex4_theta_contDiff θ₀).comp contDiff_coord0).contMDiff.comp contMDiff_subtype_val
  have hν_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ νθ₀ := contMDiff_unitVecAngle.comp hΘU
  have hφ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φθ₀ :=
    (((contDiff_amb2 (contDiff_id.pow 2) (contDiff_id.pow 5)).comp contDiff_coord0).contMDiff.comp
      contMDiff_subtype_val).add
      (((hα.comp contDiff_coord0).contMDiff.comp contMDiff_subtype_val).smul
        (contMDiff_rotQuarter_sphere hν_smooth))
  have hΘ_nz : ∀ t : U, mvfderiv (𝓡 1) Θ t unitTangent1 ≠ 0 := fun t ↦ by
    rw [mvfderiv_opens_comp_coord0 (ex4_theta_hasDerivAt θ₀ (t.1 0)) unitTangent1,
      tanCoord0_unitTangent1 t, one_smul]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 t.2)) (by positivity)
  let num : ℝ → ℝ := fun r ↦
    -30 * r * (2 * r ^ 2 + 5 * r ^ 8) * Real.cos θ₀ -
      (16 + 110 * r ^ 6 + 625 * r ^ 12) * Real.sin θ₀
  let a : ℝ → ℝ := fun r ↦ num r / (30 * r * √(4 + 25 * r ^ 6))
  let b : ℝ → ℝ := fun r ↦ num r / (30 * √(4 + 25 * r ^ 6))
  have ha_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : U ↦ a (t.1 0)) :=
    contMDiff_opens_div_coord0 rfl (by dsimp only [num]; fun_prop)
      ((by fun_prop : ContDiff ℝ ∞ (fun r : ℝ ↦ 30 * r)).mul
        ((by fun_prop : ContDiff ℝ ∞ (fun r : ℝ ↦ 4 + 25 * r ^ 6)).sqrt fun _ ↦ by positivity))
      fun r hr ↦ mul_ne_zero (mul_ne_zero (by norm_num) hr)
        (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsupp_eq : supportFn φθ₀ νθ₀ = fun t : U ↦
      (-3 * (t.1 0) ^ 5 * Real.cos θ₀ - (2 * (t.1 0) ^ 2 + 5 * (t.1 0) ^ 8) * Real.sin θ₀) /
        √(4 + 25 * (t.1 0) ^ 6) := funext fun t ↦ by
    rw [supportFn_apply]
    exact ex4_gamma_eq θ₀ (t.1 0) (α (t.1 0)) _ (ex4_angle_eq θ₀ (t.1 0))
  have hderiv : ∀ t : U, ∀ v : TangentSpace (𝓡 1) t,
      mvfderiv (𝓡 1) (supportFn φθ₀ νθ₀) t v = a (t.1 0) * mvfderiv (𝓡 1) Θ t v := fun t v ↦ by
    rw [hsupp_eq, mvfderiv_opens_comp_coord0 (ex4_gamma_hasDerivAt θ₀ (t.1 0)) v,
      mvfderiv_opens_comp_coord0 (ex4_theta_hasDerivAt θ₀ (t.1 0)) v, smul_eq_mul, smul_eq_mul]
    have hpos : (0 : ℝ) < 4 + 25 * (t.1 0) ^ 6 := by positivity
    have hsq : (0 : ℝ) < √(4 + 25 * (t.1 0) ^ 6) := Real.sqrt_pos.mpr hpos
    have ht : t.1 0 ≠ 0 := t.2; dsimp only [a, num]; field_simp [ht, hpos.ne', hsq.ne']
  have hmul : ∀ r : ℝ, r ≠ 0 → r * a r = b r := fun r hr ↦ by
    have hsq : (0 : ℝ) < √(4 + 25 * r ^ 6) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [a, b]; field_simp [hr, hsq.ne']
  have hb_lim : Filter.Tendsto b (𝓝[≠] 0) (𝓝 (-16 * Real.sin θ₀ / 60)) := ex4_b_tendsto θ₀
  obtain ⟨hbij, huniq, hblow⟩ := punctured_unique_and_blowup (φ := φθ₀) (ν := νθ₀) rfl
    hφ_smooth hΘU (fun _ ↦ rfl) hΘ_nz ha_smooth hderiv hmul hb_lim
  refine ⟨fun t ↦ ex4_angle_eq θ₀ (t.1 0), hbij, huniq, fun hθ₀ fU hfU ↦ ?_⟩
  have hL : -16 * Real.sin θ₀ / 60 ≠ 0 := div_ne_zero
    (mul_ne_zero (by norm_num) fun h0 ↦ let ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0; hθ₀ k hk.symm)
    (by norm_num)
  have hb := hblow hL fU hfU
  exact ⟨hb.1, fun g hg ↦ hb.2 g fun r hmem ↦ hg r (show r ≠ 0 from hmem)⟩

end Example4_1_4

end Papers.arxiv_2104_01574

end
