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

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Singular spin family (Example 4.1 (3)) and Remark 1.1 (4) non-factorization

This module formalizes Example 4.1 (3) from Section 4 and the non-factorization assertions of
Remark 1.1 (4) from Section 1 of Takashi Nishimura's paper *Hyperplane families creating envelopes*
(`arXiv:2104.01574`, Nonlinearity 2022), in Lean with standard Lean axioms.

## Main declarations

* `example4_1_3`, `example4_1_3_punctured`: cubic-curve spun normal family, creativity iff
  `θ₀ ∈ πℤ`, unique envelope `(t, t^3)` when `θ₀ ∈ πℤ`, and punctured-domain blow-up.
* `example4_1_3_non_factorization`, `remark1_1_4_non_factorization`: creative hyperplane families
  whose support function `γ̃` does not factor as `ξ ∘ ν̃` and whose creator `Ω̃` is not the
  pullback of any `1`-form over `S¹` along `ν̃`.

## Source correspondence

* Remark 1.1 (4) non-factorization over `S^n` (`\label{remark1}`): Section 1.
* Uniform spin of affine tangent lines, Example 4.1 (3) (`\label{example1}`): Section 4.
  (Example 4.1 (1)–(2) are formalized in `ExamplesSpin.lean`, and Example 4.1 (4) in
  `ExamplesSpinCusp.lean`.)
-/

public section

open Bundle Filter Manifold Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_01574

/-! ### Private coordinate, derivative, uniqueness, and limit helpers -/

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

private lemma hasDerivAt_comp_toEuc1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ξ : EuclideanSpace ℝ (Fin 1) → F} (hξ : ContMDiff (𝓡 1) 𝓘(ℝ, F) ∞ ξ) (r : ℝ) :
    HasDerivAt (fun s ↦ ξ (toEuc1 s)) (mvfderiv (𝓡 1) ξ (toEuc1 r) unitTangent1) r := by
  have hdiff : DifferentiableAt ℝ ξ (toEuc1 r) :=
    mdifferentiableAt_iff_differentiableAt.mp ((hξ (toEuc1 r)).mdifferentiableAt (by simp))
  have hto : HasDerivAt toEuc1 unitTangent1 r := by
    rw [show toEuc1 = fun s : ℝ ↦ s • unitTangent1 by
      ext s i; fin_cases i; change s = s * 1; ring]
    simpa using (hasDerivAt_id r).smul_const unitTangent1
  have hc := hdiff.hasFDerivAt.comp_hasDerivAt r hto
  refine hc.congr_deriv ?_
  rw [mvfderiv_eq_fderiv]; rfl

private lemma deriv_comp_toEuc1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ξ : EuclideanSpace ℝ (Fin 1) → F} (hξ : ContMDiff (𝓡 1) 𝓘(ℝ, F) ∞ ξ) (r : ℝ) :
    deriv (fun s ↦ ξ (toEuc1 s)) r = mvfderiv (𝓡 1) ξ (toEuc1 r) unitTangent1 :=
  (hasDerivAt_comp_toEuc1 hξ r).deriv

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

end Helpers

/-! ### Example 4.1 (3) and Remark 1.1 (4) non-factorization -/

section Example4_1_3

private lemma ex3_angle_eq (θ₀ r : ℝ) :
    (unitVecAngle (Real.pi / 2 + θ₀ + Real.arctan (3 * r ^ 2)) : AmbientSpace 1) =
      rotAngle θ₀ ((1 / √(1 + 9 * r ^ 4)) • amb2 (-3 * r ^ 2) 1) := by
  have harg : Real.pi / 2 + θ₀ + Real.arctan (3 * r ^ 2) =
      θ₀ + (Real.pi / 2 + Real.arctan ((3 * r ^ 2) / 1)) := by
    rw [div_one]; ring
  rw [harg, ← rotAngle_unitVecAngle, unitVecAngle_pi_div_two_add_arctan _ 1 zero_lt_one,
    show (1 : ℝ) ^ 2 + (3 * r ^ 2) ^ 2 = 1 + 9 * r ^ 4 by ring,
    show -(3 * r ^ 2) = -3 * r ^ 2 by ring]

private lemma ex3_theta_hasDerivAt (θ₀ r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.pi / 2 + θ₀ + Real.arctan (3 * s ^ 2))
      (6 * r / (1 + 9 * r ^ 4)) r := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * r) r :=
    ((hasDerivAt_pow 2 r).const_mul 3).congr_deriv (by ring)
  refine (((Real.hasDerivAt_arctan (3 * r ^ 2)).comp r hpoly).const_add
    (Real.pi / 2 + θ₀)).congr_deriv ?_
  rw [show 1 + (3 * r ^ 2) ^ 2 = 1 + 9 * r ^ 4 by ring]; ring

private lemma ex3_gamma_eq (θ₀ r αr : ℝ) (v : UnitSphere 1)
    (hv : (v : AmbientSpace 1) =
      rotAngle θ₀ ((1 / √(1 + 9 * r ^ 4)) • amb2 (-3 * r ^ 2) 1)) :
    ⟪amb2 r (r ^ 3) + αr • rotQuarter (v : AmbientSpace 1), (v : AmbientSpace 1)⟫_ℝ =
      (-2 * r ^ 3 * Real.cos θ₀ - (r + 3 * r ^ 5) * Real.sin θ₀) / √(1 + 9 * r ^ 4) := by
  rw [inner_add_left, real_inner_smul_left, inner_rotQuarter_self, mul_zero, add_zero, hv,
    map_smul, real_inner_smul_right, inner_amb2_rotAngle]
  have hpos : (0 : ℝ) < √(1 + 9 * r ^ 4) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']; ring

private lemma ex3_gamma_hasDerivAt (θ₀ r : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (-2 * s ^ 3 * Real.cos θ₀ - (s + 3 * s ^ 5) * Real.sin θ₀) / √(1 + 9 * s ^ 4))
      ((-6 * r ^ 2 * (1 + 3 * r ^ 4) * Real.cos θ₀ -
        (1 + 6 * r ^ 4 + 81 * r ^ 8) * Real.sin θ₀) /
        (√(1 + 9 * r ^ 4) * (1 + 9 * r ^ 4))) r := by
  have hnum : HasDerivAt (fun s : ℝ ↦ -2 * s ^ 3 * Real.cos θ₀ - (s + 3 * s ^ 5) * Real.sin θ₀)
      (-6 * r ^ 2 * Real.cos θ₀ - (1 + 15 * r ^ 4) * Real.sin θ₀) r := by
    have h1 := ((hasDerivAt_pow 3 r).const_mul (-2 : ℝ)).mul_const (Real.cos θ₀)
    have h2 := ((hasDerivAt_id r).add ((hasDerivAt_pow 5 r).const_mul 3)).mul_const (Real.sin θ₀)
    exact (h1.sub h2).congr_deriv (by ring)
  have hD : HasDerivAt (fun s : ℝ ↦ 1 + 9 * s ^ 4) (36 * r ^ 3) r :=
    (((hasDerivAt_pow 4 r).const_mul 9).const_add 1).congr_deriv (by ring)
  refine (hasDerivAt_div_sqrt hnum hD (by positivity)).congr_deriv ?_
  have hpos : (0 : ℝ) < 1 + 9 * r ^ 4 := by positivity
  have hsq : (0 : ℝ) < √(1 + 9 * r ^ 4) := Real.sqrt_pos.mpr hpos
  field_simp [hpos.ne', hsq.ne']; ring

private lemma ex3_theta_contDiff (θ₀ : ℝ) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ Real.pi / 2 + θ₀ + Real.arctan (3 * r ^ 2)) :=
  contDiff_const.add
    (Real.contDiff_arctan.comp (by fun_prop : ContDiff ℝ ∞ (fun r : ℝ ↦ 3 * r ^ 2)))

/-- Example 4.1 (3) on `ℝ`: the spun cubic-tangent family has `Θ'(r) = 6r / (1 + 9r^4)` with `0`
as unique singular point of `ν_{θ₀}`, has `0` as a singular point of `supportFn` iff
`θ₀ ∈ πℤ`, is creative (and creates an envelope) iff `θ₀ ∈ πℤ`, and creates the unique envelope
`t ↦ (t, t^3)` when `θ₀ ∈ πℤ`. -/
theorem example4_1_3 {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (θ₀ : ℝ) :
    let ν₀ : ℝ → AmbientSpace 1 :=
      fun r ↦ (1 / √(1 + 9 * r ^ 4)) • WithLp.toLp 2 ![-3 * r ^ 2, 1]
    let νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun t ↦ unitVecAngle (Real.pi / 2 + θ₀ + Real.arctan (3 * (t 0) ^ 2))
    let φθ₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![t 0, (t 0) ^ 3] + α (t 0) • rotQuarter (νθ₀ t : AmbientSpace 1)
    let Θ : ℝ → ℝ := fun r ↦ Real.pi / 2 + θ₀ + Real.arctan (3 * r ^ 2)
    (∀ r : ℝ, (νθ₀ (WithLp.toLp 2 fun _ ↦ r) : AmbientSpace 1) = rotAngle θ₀ (ν₀ r)) ∧
      (∀ r : ℝ, HasDerivAt Θ (6 * r / (1 + 9 * r ^ 4)) r) ∧
      (∀ t : EuclideanSpace ℝ (Fin 1),
        (mfderiv (𝓡 1) (𝓡 1) νθ₀ t = 0 ↔ t 0 = 0) ∧
        (Function.Bijective (mfderiv (𝓡 1) (𝓡 1) νθ₀ t) ↔ t 0 ≠ 0)) ∧
      (deriv (fun r ↦ supportFn φθ₀ νθ₀ (WithLp.toLp 2 fun _ ↦ r)) 0 = 0 ↔
        ∃ k : ℤ, θ₀ = k * Real.pi) ∧
      (CreatesEnvelope φθ₀ νθ₀ ↔ IsCreative φθ₀ νθ₀) ∧
      (IsCreative φθ₀ νθ₀ ↔ ∃ k : ℤ, θ₀ = k * Real.pi) ∧
      ((∃ k : ℤ, θ₀ = k * Real.pi) →
        CreatesUniqueEnvelope φθ₀ νθ₀ ∧
          IsEnvelope φθ₀ νθ₀ (fun t ↦ WithLp.toLp 2 ![t 0, (t 0) ^ 3])) := by
  intro ν₀ νθ₀ φθ₀ Θ
  have hrot : ∀ r : ℝ, (νθ₀ (WithLp.toLp 2 fun _ ↦ r) : AmbientSpace 1) = rotAngle θ₀ (ν₀ r) :=
    fun r ↦ ex3_angle_eq θ₀ r
  have hΘ_deriv : ∀ r : ℝ, HasDerivAt Θ (6 * r / (1 + 9 * r ^ 4)) r :=
    ex3_theta_hasDerivAt θ₀
  have hΘ_md : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : EuclideanSpace ℝ (Fin 1) ↦ Θ (t 0)) :=
    ((ex3_theta_contDiff θ₀).comp contDiff_coord0).contMDiff
  have hν_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ νθ₀ := contMDiff_unitVecAngle.comp hΘ_md
  have hφ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φθ₀ :=
    ((contDiff_amb2 contDiff_id (contDiff_id.pow 3)).comp contDiff_coord0).contMDiff.add
      ((hα.comp contDiff_coord0).contMDiff.smul (contMDiff_rotQuarter_sphere hν_smooth))
  have hΘ_mvd : ∀ t : EuclideanSpace ℝ (Fin 1),
      mvfderiv (𝓡 1) (fun y : EuclideanSpace ℝ (Fin 1) ↦ Θ (y 0)) t unitTangent1 =
        6 * (t 0) / (1 + 9 * (t 0) ^ 4) := fun t ↦ by
    rw [mvfderiv_comp_coord0 (hΘ_deriv (t 0)) t rfl unitTangent1,
      tanCoord0_unitTangent1 t, one_smul]
  have hΘ_nz : ∀ t : EuclideanSpace ℝ (Fin 1),
      mvfderiv (𝓡 1) (fun y ↦ Θ (y 0)) t unitTangent1 ≠ 0 ↔ t 0 ≠ 0 := fun t ↦ by
    rw [hΘ_mvd t]; simp [div_eq_zero_iff, (by positivity : (0 : ℝ) < 1 + 9 * (t 0) ^ 4).ne']
  have hsing := sphere_mfderiv_sing_iff_coord0_eq_zero (ν := νθ₀) hΘ_md (fun _ ↦ rfl) hΘ_nz
  have hsupp_r : (fun r : ℝ ↦ supportFn φθ₀ νθ₀ (WithLp.toLp 2 fun _ ↦ r)) =
      fun r : ℝ ↦
        (-2 * r ^ 3 * Real.cos θ₀ - (r + 3 * r ^ 5) * Real.sin θ₀) / √(1 + 9 * r ^ 4) :=
    funext fun r ↦ by rw [supportFn_apply]; exact ex3_gamma_eq θ₀ r (α r) _ (hrot r)
  have hγ_sing : deriv (fun r ↦ supportFn φθ₀ νθ₀ (WithLp.toLp 2 fun _ ↦ r)) 0 = 0 ↔
      ∃ k : ℤ, θ₀ = k * Real.pi := by
    rw [hsupp_r, (ex3_gamma_hasDerivAt θ₀ 0).deriv]
    norm_num [Real.sin_eq_zero_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  have hcre_equiv := gauge_theorem1_n1_euclidean hφ_smooth hν_smooth
  have henv_of_mem : (∃ k : ℤ, θ₀ = k * Real.pi) →
      CreatesUniqueEnvelope φθ₀ νθ₀ ∧
        IsEnvelope φθ₀ νθ₀ (fun t ↦ WithLp.toLp 2 ![t 0, (t 0) ^ 3]) := by
    rintro ⟨k, hk⟩
    let f₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![t 0, (t 0) ^ 3]
    have hf₀_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ f₀ :=
      ((contDiff_amb2 contDiff_id (contDiff_id.pow 3)).comp contDiff_coord0).contMDiff
    have hν_k : ∀ t : EuclideanSpace ℝ (Fin 1),
        (νθ₀ t : AmbientSpace 1) =
          ((-1 : ℝ) ^ k / √(1 + 9 * (t 0) ^ 4)) • amb2 (-3 * (t 0) ^ 2) 1 := fun t ↦ by
      have hr := hrot (t 0)
      rw [show (WithLp.toLp 2 fun _ ↦ t 0 : EuclideanSpace ℝ (Fin 1)) = t from toEuc1_coord t] at hr
      rw [hr, hk, rotAngle_pi_mul_int, smul_smul, mul_one_div]; rfl
    have hf₀_env : IsEnvelope φθ₀ νθ₀ f₀ := by
      refine ⟨fun t ↦ ?_, hf₀_smooth, hν_smooth, fun t v ↦ ?_⟩
      · rw [mem_hyperplane_iff]
        have hsub : f₀ t - φθ₀ t = -(α (t 0)) • rotQuarter (νθ₀ t : AmbientSpace 1) := by
          simp only [f₀, φθ₀, sub_add_cancel_left, neg_smul]
        rw [hsub, real_inner_smul_left, inner_rotQuarter_self, mul_zero]
      · have hd : HasDerivAt (fun r : ℝ ↦ amb2 r (r ^ 3)) (amb2 1 (3 * (t 0) ^ 2)) (t 0) :=
          hasDerivAt_amb2 (hasDerivAt_id (t 0)) (by simpa using hasDerivAt_pow 3 (t 0))
        rw [show f₀ = fun y ↦ amb2 (y 0) ((y 0) ^ 3) from rfl,
          mvfderiv_comp_coord0 hd t rfl v, hν_k t, real_inner_smul_left, real_inner_smul_right,
          inner_amb2]
        ring
    exact ⟨(unique_envelope_of_dense_nonzero_angle_deriv (ν := νθ₀) hΘ_md (fun _ ↦ rfl)
      (fun t ht ↦ (hΘ_nz t).mpr ht) hf₀_env).1, hf₀_env⟩
  have hcre_iff : IsCreative φθ₀ νθ₀ ↔ ∃ k : ℤ, θ₀ = k * Real.pi := by
    constructor
    · rw [isCreative_def]; rintro ⟨Ω, hΩ⟩
      let u₀ : TangentSpace (𝓡 1) (toEuc1 0) := unitTangent1
      have hd := hΩ.deriv_eq (toEuc1 0) u₀
      have hν0 : mfderiv (𝓡 1) (𝓡 1) νθ₀ (toEuc1 0) = 0 :=
        (hsing (toEuc1 0)).1.mpr (toEuc1_apply 0)
      rw [hν0, zero_apply, map_zero, map_zero] at hd
      have hmvd : mvfderiv (𝓡 1) (supportFn φθ₀ νθ₀) (toEuc1 0) u₀ =
          deriv (fun r ↦ supportFn φθ₀ νθ₀ (WithLp.toLp 2 fun _ ↦ r)) 0 :=
        (deriv_comp_toEuc1 (contMDiff_supportFn hφ_smooth hν_smooth) 0).symm
      rw [hmvd] at hd; exact hγ_sing.mp hd
    · exact fun hk ↦ hcre_equiv.mp (henv_of_mem hk).1.createsEnvelope
  exact ⟨hrot, hΘ_deriv, hsing, hγ_sing, hcre_equiv, hcre_iff, henv_of_mem⟩

/-- **Remark 1.1 (4) non-factorization via Example 4.1 (3)**: whenever `θ₀ = k * π`, the family
`hyperplaneFamily φθ₀ νθ₀` is creative, yet `νθ₀ 1 = νθ₀ (-1)` while `supportFn` and any
creator `Ω` take distinct values at `±1`, so `supportFn` does not factor as `ξ ∘ νθ₀` for any
`ξ : S¹ → ℝ` and `Ω` does not factor through `νθ₀` as a section / pullback `1`-form over `S¹`. -/
theorem example4_1_3_non_factorization {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) {θ₀ : ℝ} {k : ℤ}
    (hθ₀ : θ₀ = k * Real.pi) :
    let νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun t ↦ unitVecAngle (Real.pi / 2 + θ₀ + Real.arctan (3 * (t 0) ^ 2))
    let φθ₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![t 0, (t 0) ^ 3] + α (t 0) • rotQuarter (νθ₀ t : AmbientSpace 1)
    IsCreative φθ₀ νθ₀ ∧
      (¬ ∃ ξ : UnitSphere 1 → ℝ, supportFn φθ₀ νθ₀ = ξ ∘ νθ₀) ∧
      (∀ Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
        IsCreator φθ₀ νθ₀ Ω →
        ¬ ∃ σ : UnitSphere 1 → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
          ∀ t, Ω t = σ (νθ₀ t)) := by
  intro νθ₀ φθ₀
  have hex := example4_1_3 hα θ₀
  have hcre : IsCreative φθ₀ νθ₀ := hex.2.2.2.2.2.1.mpr ⟨k, hθ₀⟩
  have huniq : CreatesUniqueEnvelope φθ₀ νθ₀ ∧
      IsEnvelope φθ₀ νθ₀ (fun t ↦ WithLp.toLp 2 ![t 0, (t 0) ^ 3]) :=
    hex.2.2.2.2.2.2 ⟨k, hθ₀⟩
  let tPos : EuclideanSpace ℝ (Fin 1) := toEuc1 1
  let tNeg : EuclideanSpace ℝ (Fin 1) := toEuc1 (-1)
  have hν_eq : νθ₀ tPos = νθ₀ tNeg := by
    simp only [νθ₀, tPos, tNeg, toEuc1_apply]
    norm_num
  have hno_xi : ¬ ∃ ξ : UnitSphere 1 → ℝ, supportFn φθ₀ νθ₀ = ξ ∘ νθ₀ := by
    rintro ⟨ξ, hξ⟩
    have hval := congrArg (fun g : EuclideanSpace ℝ (Fin 1) → ℝ ↦ g tPos) hξ
    have hval2 := congrArg (fun g : EuclideanSpace ℝ (Fin 1) → ℝ ↦ g tNeg) hξ
    have heq_supp : supportFn φθ₀ νθ₀ tPos = supportFn φθ₀ νθ₀ tNeg := by
      rw [hval, hval2, Function.comp_apply, Function.comp_apply, hν_eq]
    have hs1 : supportFn φθ₀ νθ₀ tPos = (-1 : ℝ) ^ k * (-2 : ℝ) / √10 := by
      have hr := ex3_gamma_eq θ₀ 1 (α 1) (νθ₀ tPos) (ex3_angle_eq θ₀ 1)
      rw [hθ₀, Real.cos_int_mul_pi, Real.sin_int_mul_pi] at hr
      rw [supportFn_apply]
      have hφ1 : φθ₀ tPos = amb2 1 ((1 : ℝ) ^ 3) + α 1 • rotQuarter (νθ₀ tPos : AmbientSpace 1) :=
        rfl
      rw [hφ1, hr]; norm_num; ring
    have hs2 : supportFn φθ₀ νθ₀ tNeg = (-1 : ℝ) ^ k * (2 : ℝ) / √10 := by
      have hr := ex3_gamma_eq θ₀ (-1) (α (-1)) (νθ₀ tNeg) (ex3_angle_eq θ₀ (-1))
      rw [hθ₀, Real.cos_int_mul_pi, Real.sin_int_mul_pi] at hr
      rw [supportFn_apply]
      have hφ2 : φθ₀ tNeg =
          amb2 (-1) ((-1 : ℝ) ^ 3) + α (-1) • rotQuarter (νθ₀ tNeg : AmbientSpace 1) := rfl
      rw [hφ2, hr]; norm_num; ring
    rw [hs1, hs2] at heq_supp
    have hsqrt_ne : (√(10 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpow_ne : (-1 : ℝ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
    have hmul : (-1 : ℝ) ^ k * (-2 : ℝ) = (-1 : ℝ) ^ k * (2 : ℝ) :=
      mul_right_cancel₀ (inv_ne_zero hsqrt_ne) (by simpa [div_eq_mul_inv] using heq_supp)
    have hnum : (-2 : ℝ) = 2 := mul_left_cancel₀ hpow_ne hmul
    norm_num at hnum
  have hno_sigma :
      ∀ Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
        IsCreator φθ₀ νθ₀ Ω →
        ¬ ∃ σ : UnitSphere 1 → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
          ∀ t, Ω t = σ (νθ₀ t) := by
    rintro Ω hΩ ⟨σ, hσ⟩
    let f₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![t 0, (t 0) ^ 3]
    let f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ cotangentToAmbient (Ω t).proj (Ω t).2 +
        supportFn φθ₀ νθ₀ t • (νθ₀ t : AmbientSpace 1)
    have hf_env : IsEnvelope φθ₀ νθ₀ f := hΩ.envelope_isEnvelope
    have hf_eq : f = f₀ := by
      obtain ⟨g, _, hg_uniq⟩ := createsUniqueEnvelope_def.mp huniq.1
      exact (hg_uniq f hf_env).trans (hg_uniq f₀ huniq.2).symm
    have hΩ_eq : Ω tPos = Ω tNeg := by rw [hσ tPos, hσ tNeg, hν_eq]
    have hf_dot (t : EuclideanSpace ℝ (Fin 1)) :
        ⟪cotangentToAmbient (Ω t).proj (Ω t).2, rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ =
          ⟪f₀ t, rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ := by
      have hft := congrArg (fun g : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 ↦
        ⟪g t, rotQuarter (νθ₀ t : AmbientSpace 1)⟫_ℝ) hf_eq
      dsimp only [f] at hft
      rw [inner_add_left, real_inner_smul_left, inner_self_rotQuarter, mul_zero, add_zero] at hft
      exact hft
    have heq_dot :
        ⟪f₀ tPos, rotQuarter (νθ₀ tPos : AmbientSpace 1)⟫_ℝ =
          ⟪f₀ tNeg, rotQuarter (νθ₀ tNeg : AmbientSpace 1)⟫_ℝ := by
      rw [← hf_dot tPos, ← hf_dot tNeg, hΩ_eq, hν_eq]
    have hrot_pos :
        (νθ₀ tPos : AmbientSpace 1) = ((-1 : ℝ) ^ k / √10) • amb2 (-3) 1 := by
      have hr := ex3_angle_eq θ₀ 1
      rw [hθ₀, rotAngle_pi_mul_int, smul_smul, mul_one_div] at hr
      have hν1 : νθ₀ tPos =
          unitVecAngle (Real.pi / 2 + ↑k * Real.pi + Real.arctan (3 * 1 ^ 2)) := by
        simp [νθ₀, tPos, toEuc1_apply, hθ₀]
      rw [hν1, hr]; norm_num
    have hrot_neg :
        (νθ₀ tNeg : AmbientSpace 1) = ((-1 : ℝ) ^ k / √10) • amb2 (-3) 1 := by
      rw [← hν_eq, hrot_pos]
    have hd1 : ⟪f₀ tPos, rotQuarter (νθ₀ tPos : AmbientSpace 1)⟫_ℝ =
        (-1 : ℝ) ^ k * (-4 : ℝ) / √10 := by
      rw [hrot_pos, map_smul, real_inner_smul_right]
      have hq : rotQuarter (amb2 (-3) 1) = amb2 (-1) (-3) := by
        ext i; fin_cases i <;> simp [amb2]
      rw [hq, show f₀ tPos = amb2 1 1 by ext i; fin_cases i <;> simp [f₀, tPos, toEuc1_apply, amb2],
        inner_amb2]
      ring
    have hd2 : ⟪f₀ tNeg, rotQuarter (νθ₀ tNeg : AmbientSpace 1)⟫_ℝ =
        (-1 : ℝ) ^ k * (4 : ℝ) / √10 := by
      rw [hrot_neg, map_smul, real_inner_smul_right]
      have hq : rotQuarter (amb2 (-3) 1) = amb2 (-1) (-3) := by
        ext i; fin_cases i <;> simp [amb2]
      rw [hq, show f₀ tNeg = amb2 (-1) (-1) by
          ext i; fin_cases i <;> simp [f₀, tNeg, toEuc1_apply, amb2]; norm_num, inner_amb2]
      ring
    rw [hd1, hd2] at heq_dot
    have hsqrt_ne : (√(10 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpow_ne : (-1 : ℝ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
    have hmul : (-1 : ℝ) ^ k * (-4 : ℝ) = (-1 : ℝ) ^ k * (4 : ℝ) :=
      mul_right_cancel₀ (inv_ne_zero hsqrt_ne) (by simpa [div_eq_mul_inv] using heq_dot)
    have hnum : (-4 : ℝ) = 4 := mul_left_cancel₀ hpow_ne hmul
    norm_num at hnum
  exact ⟨hcre, hno_xi, hno_sigma⟩

/-- **Remark 1.1 (4) witness**: there exists a creative planar line family `(φ, ν)` on `ℝ`
whose support function does not factor through `ν` (`¬ ∃ ξ, supportFn φ ν = ξ ∘ ν`) and whose
creators `Ω` do not factor as pullbacks of sections over `S¹` along `ν`. -/
theorem remark1_1_4_non_factorization :
    ∃ (φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1)
      (ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1),
      IsCreative φ ν ∧
      (¬ ∃ ξ : UnitSphere 1 → ℝ, supportFn φ ν = ξ ∘ ν) ∧
      ∀ Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
        IsCreator φ ν Ω →
        ¬ ∃ σ : UnitSphere 1 → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1),
          ∀ t, Ω t = σ (ν t) :=
  ⟨_, _, example4_1_3_non_factorization (α := fun _ ↦ (0 : ℝ)) (θ₀ := 0) contDiff_const
    (k := 0) (by simp)⟩

/-- Example 4.1 (3) on the punctured open domain `U = ℝ - {0}`: `ν_{θ₀}|_U` is nonsingular
everywhere, `(φ_{θ₀}|_U, ν_{θ₀}|_U)` creates a unique envelope `fU` for every `θ₀`, and
`‖fU(t)‖ → ∞` as `t → 0` whenever `θ₀ ∉ πℤ`. -/
theorem example4_1_3_punctured {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (θ₀ : ℝ) :
    let U : Opens (EuclideanSpace ℝ (Fin 1)) :=
      ⟨{t : EuclideanSpace ℝ (Fin 1) | t 0 ≠ 0},
        isOpen_ne_fun (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const⟩
    let ν₀ : ℝ → AmbientSpace 1 :=
      fun r ↦ (1 / √(1 + 9 * r ^ 4)) • WithLp.toLp 2 ![-3 * r ^ 2, 1]
    let νθ₀ : U → UnitSphere 1 :=
      fun t ↦ unitVecAngle (Real.pi / 2 + θ₀ + Real.arctan (3 * (t.1 0) ^ 2))
    let φθ₀ : U → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![t.1 0, (t.1 0) ^ 3] + α (t.1 0) • rotQuarter (νθ₀ t : AmbientSpace 1)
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
  let Θ : U → ℝ := fun t ↦ Real.pi / 2 + θ₀ + Real.arctan (3 * (t.1 0) ^ 2)
  have hΘU : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ :=
    ((ex3_theta_contDiff θ₀).comp contDiff_coord0).contMDiff.comp contMDiff_subtype_val
  have hν_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ νθ₀ := contMDiff_unitVecAngle.comp hΘU
  have hφ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φθ₀ :=
    (((contDiff_amb2 contDiff_id (contDiff_id.pow 3)).comp contDiff_coord0).contMDiff.comp
      contMDiff_subtype_val).add
      (((hα.comp contDiff_coord0).contMDiff.comp contMDiff_subtype_val).smul
        (contMDiff_rotQuarter_sphere hν_smooth))
  have hΘ_nz : ∀ t : U, mvfderiv (𝓡 1) Θ t unitTangent1 ≠ 0 := fun t ↦ by
    rw [mvfderiv_opens_comp_coord0 (ex3_theta_hasDerivAt θ₀ (t.1 0)) unitTangent1,
      tanCoord0_unitTangent1 t, one_smul]
    exact div_ne_zero (mul_ne_zero (by norm_num) t.2) (by positivity)
  let num : ℝ → ℝ := fun r ↦
    -6 * r ^ 2 * (1 + 3 * r ^ 4) * Real.cos θ₀ - (1 + 6 * r ^ 4 + 81 * r ^ 8) * Real.sin θ₀
  let a : ℝ → ℝ := fun r ↦ num r / (6 * r * √(1 + 9 * r ^ 4))
  let b : ℝ → ℝ := fun r ↦ num r / (6 * √(1 + 9 * r ^ 4))
  have ha_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : U ↦ a (t.1 0)) :=
    contMDiff_opens_div_coord0 rfl (by dsimp only [num]; fun_prop)
      ((by fun_prop : ContDiff ℝ ∞ (fun r : ℝ ↦ 6 * r)).mul
        ((by fun_prop : ContDiff ℝ ∞ (fun r : ℝ ↦ 1 + 9 * r ^ 4)).sqrt fun _ ↦ by positivity))
      fun r hr ↦ mul_ne_zero (mul_ne_zero (by norm_num) hr)
        (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsupp_eq : supportFn φθ₀ νθ₀ = fun t : U ↦
      (-2 * (t.1 0) ^ 3 * Real.cos θ₀ - ((t.1 0) + 3 * (t.1 0) ^ 5) * Real.sin θ₀) /
        √(1 + 9 * (t.1 0) ^ 4) := funext fun t ↦ by
    rw [supportFn_apply]
    exact ex3_gamma_eq θ₀ (t.1 0) (α (t.1 0)) _ (ex3_angle_eq θ₀ (t.1 0))
  have hderiv : ∀ t : U, ∀ v : TangentSpace (𝓡 1) t,
      mvfderiv (𝓡 1) (supportFn φθ₀ νθ₀) t v = a (t.1 0) * mvfderiv (𝓡 1) Θ t v := fun t v ↦ by
    rw [hsupp_eq, mvfderiv_opens_comp_coord0 (ex3_gamma_hasDerivAt θ₀ (t.1 0)) v,
      mvfderiv_opens_comp_coord0 (ex3_theta_hasDerivAt θ₀ (t.1 0)) v, smul_eq_mul, smul_eq_mul]
    have hpos : (0 : ℝ) < 1 + 9 * (t.1 0) ^ 4 := by positivity
    have hsq : (0 : ℝ) < √(1 + 9 * (t.1 0) ^ 4) := Real.sqrt_pos.mpr hpos
    have ht : t.1 0 ≠ 0 := t.2; dsimp only [a, num]; field_simp [ht, hpos.ne', hsq.ne']
  have hmul : ∀ r : ℝ, r ≠ 0 → r * a r = b r := fun r hr ↦ by
    have hsq : (0 : ℝ) < √(1 + 9 * r ^ 4) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [a, b]; field_simp [hr, hsq.ne']
  have hb_lim : Filter.Tendsto b (𝓝[≠] 0) (𝓝 (-Real.sin θ₀ / 6)) := by
    have hbc : Continuous b := Continuous.div (by dsimp only [num]; fun_prop)
      (by fun_prop) fun _ ↦ mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne'
    have hb0 : b 0 = -Real.sin θ₀ / 6 := by simp [b, num]
    exact (hb0 ▸ hbc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨hbij, huniq, hblow⟩ := punctured_unique_and_blowup (φ := φθ₀) (ν := νθ₀) rfl
    hφ_smooth hΘU (fun _ ↦ rfl) hΘ_nz ha_smooth hderiv hmul hb_lim
  refine ⟨fun t ↦ ex3_angle_eq θ₀ (t.1 0), hbij, huniq, fun hθ₀ fU hfU ↦ ?_⟩
  have hL : -Real.sin θ₀ / 6 ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr fun h0 ↦ let ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0; hθ₀ k hk.symm)
    (by norm_num)
  have hb := hblow hL fU hfU
  exact ⟨hb.1, fun g hg ↦ hb.2 g fun r hmem ↦ hg r (show r ≠ 0 from hmem)⟩

end Example4_1_3

end Papers.arxiv_2104_01574

end
