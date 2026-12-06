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

public import Papers.arxiv_2104_01574.GaugeTheory
public import Papers.arxiv_2104_01574.MirrorOrthotomic
public import Papers.arxiv_2104_01574.PlaneEnvelopes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Uniform spin of affine tangent lines (Example 4.1 (1)–(2))

This module formalizes Example 4.1 (1)–(2) from Section 4 of Takashi Nishimura's paper
*Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity 2022), analyzing uniform
spin of constant-normal and circular planar line families in Lean with standard Lean axioms.

## Main declarations

* `example4_1_1_createsEnvelope_iff`: existence and creativity equivalence for constant spun normal
  lines along a non-constant horizontal curve (`θ₀ ∈ πℤ`).
* `example4_1_1_envelopes_of_mem_pi_mul_int`: parametrization and uncountability of envelopes when
  `θ₀ ∈ πℤ`.
* `example4_1_1_discriminant_not_mem`, `example4_1_1_discriminant_mem`: explicit computation of the
  classical discriminant `D` and exact comparison with `E₁`- and `E₂`-envelopes.
* `example4_1_2_createsUniqueEnvelope`, `example4_1_2_circle`: unique envelope formula for uniform
  spin of the circle normal, and the concentric circle specialization.

## Source correspondence

* Uniform spin of affine tangent lines, Example 4.1 (1)–(2): Section 4.
  (Part (3) is formalized in `ExamplesSpinSingular.lean` and Part (4) in `ExamplesSpinCusp.lean`.)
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

private lemma cos_pi_div_two_add (x : ℝ) : Real.cos (Real.pi / 2 + x) = -Real.sin x := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma sin_pi_div_two_add (x : ℝ) : Real.sin (Real.pi / 2 + x) = Real.cos x := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring

private lemma neg_one_zpow_sq (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num

private lemma contDiff_coord0 :
    ContDiff ℝ ∞ (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff

private lemma contMDiff_coord0 :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
  contDiff_coord0.contMDiff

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

private lemma exists_deriv_ne_zero_of_not_const {α : ℝ → ℝ}
    (hα : ContDiff ℝ ∞ α) (hnc : ¬ ∃ c : ℝ, ∀ r : ℝ, α r = c) :
    ∃ r₀ : ℝ, deriv α r₀ ≠ 0 := by
  by_contra h; push Not at h
  exact hnc ⟨α 0, fun r ↦ is_const_of_deriv_eq_zero (hα.differentiable (by simp)) h r 0⟩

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

end Helpers

/-! ### Example 4.1 (1): Constant spun normal along a non-constant horizontal curve -/

section Example4_1_1

private lemma ex1_nu_eq (θ₀ : ℝ) :
    (unitVecAngle (Real.pi / 2 + θ₀) : AmbientSpace 1) = amb2 (-Real.sin θ₀) (Real.cos θ₀) := by
  ext i; fin_cases i <;> simp [amb2, cos_pi_div_two_add, sin_pi_div_two_add]

private lemma ex1_F_eq (α : ℝ → ℝ) (θ₀ : ℝ) (X : AmbientSpace 1) (s : ℝ) :
    ⟪X - WithLp.toLp 2 ![α ((WithLp.toLp 2 fun _ ↦ s : EuclideanSpace ℝ (Fin 1)) 0), 0],
        (unitVecAngle (Real.pi / 2 + θ₀) : AmbientSpace 1)⟫_ℝ =
      -(X 0 - α s) * Real.sin θ₀ + X 1 * Real.cos θ₀ := by
  have hsub : X - WithLp.toLp 2 ![α s, 0] = amb2 (X 0 - α s) (X 1) := by
    ext i; fin_cases i <;> simp [amb2]
  rw [ex1_nu_eq θ₀, show (WithLp.toLp 2 fun _ ↦ s : EuclideanSpace ℝ (Fin 1)) 0 = s from rfl,
    hsub, inner_amb2]
  ring

/-- Characterization of existence and creativity of envelopes for the constant spun normal line
family along `(α(t), 0)` when `α` is smooth and non-constant. -/
theorem example4_1_1_createsEnvelope_iff {α : ℝ → ℝ} (hα_smooth : ContDiff ℝ ∞ α)
    (hα_nonconst : ¬ ∃ c : ℝ, ∀ r : ℝ, α r = c) (θ₀ : ℝ) :
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![α (t 0), 0]
    let νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun _ ↦ unitVecAngle (Real.pi / 2 + θ₀)
    (∃ r₀ : ℝ, deriv α r₀ ≠ 0) ∧
      (∀ t : EuclideanSpace ℝ (Fin 1),
        (νθ₀ t : AmbientSpace 1) = rotAngle θ₀ (WithLp.toLp 2 ![0, 1]) ∧
          (νθ₀ t : AmbientSpace 1) = WithLp.toLp 2 ![-Real.sin θ₀, Real.cos θ₀] ∧
          supportFn φ νθ₀ t = -α (t 0) * Real.sin θ₀) ∧
      (CreatesEnvelope φ νθ₀ ↔ IsCreative φ νθ₀) ∧
      (IsCreative φ νθ₀ ↔ ∃ k : ℤ, θ₀ = k * Real.pi) := by
  intro φ νθ₀
  obtain ⟨r₀, hr₀⟩ := exists_deriv_ne_zero_of_not_const hα_smooth hα_nonconst
  have hν_eq : ∀ t : EuclideanSpace ℝ (Fin 1),
      (νθ₀ t : AmbientSpace 1) = rotAngle θ₀ (WithLp.toLp 2 ![0, 1]) ∧
        (νθ₀ t : AmbientSpace 1) = WithLp.toLp 2 ![-Real.sin θ₀, Real.cos θ₀] ∧
        supportFn φ νθ₀ t = -α (t 0) * Real.sin θ₀ := fun t ↦ by
    have h1 : (νθ₀ t : AmbientSpace 1) = rotAngle θ₀ (WithLp.toLp 2 ![0, 1]) := by
      ext i; fin_cases i <;> simp [νθ₀, cos_pi_div_two_add, sin_pi_div_two_add]
    have h2 : (νθ₀ t : AmbientSpace 1) = WithLp.toLp 2 ![-Real.sin θ₀, Real.cos θ₀] :=
      ex1_nu_eq θ₀
    have h3 : supportFn φ νθ₀ t = -α (t 0) * Real.sin θ₀ := by
      rw [supportFn_apply, h2]
      change ⟪amb2 (α (t 0)) 0, amb2 (-Real.sin θ₀) (Real.cos θ₀)⟫_ℝ = -α (t 0) * Real.sin θ₀
      rw [inner_amb2]; ring
    exact ⟨h1, h2, h3⟩
  have hφ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ :=
    ((contDiff_amb2 hα_smooth contDiff_const).comp contDiff_coord0).contMDiff
  have hν_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ νθ₀ := contMDiff_const
  have hcre_equiv := gauge_theorem1_n1_euclidean hφ_smooth hν_smooth
  have hcre_iff : IsCreative φ νθ₀ ↔ ∃ k : ℤ, θ₀ = k * Real.pi := by
    constructor
    · rw [isCreative_def]; rintro ⟨Ω, hΩ⟩
      let u₁ : TangentSpace (𝓡 1) (toEuc1 r₀) := unitTangent1
      have hderiv := hΩ.deriv_eq (toEuc1 r₀) u₁
      have hν0 : mfderiv (𝓡 1) (𝓡 1) νθ₀ (toEuc1 r₀) = 0 := mfderiv_const
      rw [hν0, zero_apply, map_zero, map_zero] at hderiv
      have hsupp : supportFn φ νθ₀ = fun t ↦ -α (t 0) * Real.sin θ₀ :=
        funext fun t ↦ (hν_eq t).2.2
      have hα_d : HasDerivAt (fun r ↦ -α r * Real.sin θ₀) (-deriv α r₀ * Real.sin θ₀) r₀ := by
        simpa using (((hα_smooth.differentiable (by simp)) r₀).hasDerivAt).neg.mul_const
          (Real.sin θ₀)
      have hmvd : mvfderiv (𝓡 1) (supportFn φ νθ₀) (toEuc1 r₀) u₁ =
          -deriv α r₀ * Real.sin θ₀ := by
        rw [hsupp, mvfderiv_comp_coord0 hα_d (toEuc1 r₀) rfl u₁,
          tanCoord0_unitTangent1 (toEuc1 r₀), one_smul]
      rw [hmvd] at hderiv
      have hsin : Real.sin θ₀ = 0 :=
        (mul_eq_zero.mp hderiv).resolve_left (neg_ne_zero.mpr hr₀)
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, hk⟩
      have hsupp : supportFn φ νθ₀ = fun _ ↦ (0 : ℝ) :=
        funext fun t ↦ by rw [(hν_eq t).2.2, hk, Real.sin_int_mul_pi, mul_zero]
      let Ω : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) :=
        fun _ ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
          (unitVecAngle (Real.pi / 2 + θ₀)) 0
      rw [isCreative_def]
      refine ⟨Ω, contMDiff_const, hν_smooth, hsupp ▸ contMDiff_const, fun _ ↦ rfl, fun t v ↦ ?_⟩
      rw [hsupp, mvfderiv_const, zero_apply]; rfl
  exact ⟨⟨r₀, hr₀⟩, hν_eq, hcre_equiv, hcre_iff⟩

/-- When `θ₀ = k * π`, every smooth `β : ℝ → ℝ` produces an envelope along the `X₁`-axis,
every envelope has second coordinate `0` and arises from some smooth `β`, and uncountably many
distinct envelopes exist. -/
theorem example4_1_1_envelopes_of_mem_pi_mul_int (α : ℝ → ℝ) {θ₀ : ℝ} {k : ℤ}
    (hθ₀ : θ₀ = k * Real.pi) :
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![α (t 0), 0]
    let νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun _ ↦ unitVecAngle (Real.pi / 2 + θ₀)
    (∀ β : ℝ → ℝ, ContDiff ℝ ∞ β →
      IsEnvelope φ νθ₀ (fun t ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ k * β (t 0), 0]) ∧
      IsEnvelope φ νθ₀ (fun t ↦ β (t 0) • rotQuarter (νθ₀ t : AmbientSpace 1))) ∧
      (∀ f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1, IsEnvelope φ νθ₀ f →
        (∀ t, f t 1 = 0) ∧
        ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧
          f = fun t ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ k * β (t 0), 0]) ∧
      ¬ Set.Countable {f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 | IsEnvelope φ νθ₀ f} := by
  intro φ νθ₀
  have hν_val : ∀ t, (νθ₀ t : AmbientSpace 1) = amb2 0 ((-1 : ℝ) ^ k) := fun t ↦ by
    rw [show (νθ₀ t : AmbientSpace 1) = amb2 (-Real.sin θ₀) (Real.cos θ₀) from ex1_nu_eq θ₀,
      hθ₀, Real.sin_int_mul_pi, neg_zero, Real.cos_int_mul_pi]
  have hsupp_zero : ∀ t, supportFn φ νθ₀ t = 0 := fun t ↦ by
    rw [supportFn_apply, hν_val t]
    change ⟪amb2 (α (t 0)) 0, amb2 0 ((-1 : ℝ) ^ k)⟫_ℝ = 0
    rw [inner_amb2]; ring
  have hsmooth_ν : ContMDiff (𝓡 1) (𝓡 1) ∞ νθ₀ := contMDiff_const
  have henv_of_x2_zero : ∀ (g : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1),
      ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ g → (∀ t, g t 1 = 0) →
      IsEnvelope φ νθ₀ g := by
    intro g hg_smooth hg1
    refine ⟨fun t ↦ ?_, hg_smooth, hsmooth_ν, fun t v ↦ ?_⟩
    · rw [mem_hyperplane_iff_inner_eq, ← supportFn_apply φ νθ₀ t, hsupp_zero t, hν_val t]
      have hgt : g t = amb2 (g t 0) (g t 1) := by ext i; fin_cases i <;> rfl
      rw [hgt, inner_amb2, hg1 t]; ring
    · have h1_const : (fun y : EuclideanSpace ℝ (Fin 1) ↦ g y 1) = fun _ ↦ (0 : ℝ) :=
        funext hg1
      have hcomp : mvfderiv (𝓡 1) (fun y ↦ g y 1) t v = (mvfderiv (𝓡 1) g t v) 1 :=
        (EuclideanSpace.proj (1 : Fin 2) : AmbientSpace 1 →L[ℝ] ℝ).mvfderiv_comp_apply
          ((hg_smooth t).mdifferentiableAt (by simp)) v
      have hm1 : (mvfderiv (𝓡 1) g t v) 1 = 0 := by
        rw [← hcomp, h1_const, mvfderiv_const, zero_apply]
      have hvec : mvfderiv (𝓡 1) g t v =
          amb2 ((mvfderiv (𝓡 1) g t v) 0) ((mvfderiv (𝓡 1) g t v) 1) := by
        ext i; fin_cases i <;> rfl
      rw [hν_val t, hvec, inner_amb2, hm1]; ring
  have hβ_part : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β →
      IsEnvelope φ νθ₀ (fun t ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ k * β (t 0), 0]) ∧
      IsEnvelope φ νθ₀ (fun t ↦ β (t 0) • rotQuarter (νθ₀ t : AmbientSpace 1)) := by
    intro β hβ
    have hsm1 : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞
        (fun t : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ k * β (t 0), 0]) :=
      ((contDiff_amb2 (contDiff_const.mul hβ) contDiff_const).comp contDiff_coord0).contMDiff
    have hrot_eq : ∀ t, β (t 0) • rotQuarter (νθ₀ t : AmbientSpace 1) =
        WithLp.toLp 2 ![(-1 : ℝ) ^ (k + 1) * β (t 0), 0] := fun t ↦ by
      ext i; fin_cases i <;> simp [hν_val t, amb2, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_comm]
    have hsm2 : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞
        (fun t : EuclideanSpace ℝ (Fin 1) ↦ β (t 0) • rotQuarter (νθ₀ t : AmbientSpace 1)) := by
      rw [funext hrot_eq]
      exact ((contDiff_amb2 (contDiff_const.mul hβ) contDiff_const).comp
        contDiff_coord0).contMDiff
    refine ⟨henv_of_x2_zero _ hsm1 (fun _ ↦ rfl), henv_of_x2_zero _ hsm2 (fun t ↦ ?_)⟩
    rw [hrot_eq t]; rfl
  have hchar : ∀ f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1, IsEnvelope φ νθ₀ f →
      (∀ t, f t 1 = 0) ∧
      ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧
        f = fun t ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ k * β (t 0), 0] := by
    intro f hf
    have hf1 : ∀ t, f t 1 = 0 := fun t ↦ by
      have hi := hf.inner_eq_supportFn t
      have hft : f t = amb2 (f t 0) (f t 1) := by ext i; fin_cases i <;> rfl
      rw [hsupp_zero t, hν_val t, hft, inner_amb2] at hi
      exact (mul_eq_zero.mp (by linarith)).resolve_right (zpow_ne_zero k (by norm_num))
    let β : ℝ → ℝ := fun r ↦ (-1 : ℝ) ^ k * f (toEuc1 r) 0
    have hβ_smooth : ContDiff ℝ ∞ β := contDiff_const.mul
      ((EuclideanSpace.proj (0 : Fin 2) : AmbientSpace 1 →L[ℝ] ℝ).contDiff.comp
        ((contMDiff_iff_contDiff.mp hf.smooth_f).comp contDiff_toEuc1))
    have hf_eq : f = fun t ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ k * β (t 0), 0] := by
      ext t i; fin_cases i
      · change f t 0 = (-1 : ℝ) ^ k * β (t 0)
        simp only [β, toEuc1_coord]
        rw [← mul_assoc, neg_one_zpow_sq k, one_mul]
      · exact hf1 t
    exact ⟨hf1, β, hβ_smooth, hf_eq⟩
  have hunc : ¬ Set.Countable
      {f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 | IsEnvelope φ νθ₀ f} := by
    intro hc
    let S : Set ℝ := (fun f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 ↦
      (-1 : ℝ) ^ k * f 0 0) '' {f | IsEnvelope φ νθ₀ f}
    have hS_vol : MeasureTheory.volume S = 0 := (hc.image _).measure_zero _
    have hS_univ : S = Set.univ := by
      ext c
      simp only [Set.mem_univ, iff_true, S, Set.mem_image]
      refine ⟨fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ k * c, 0],
        (hβ_part (fun _ ↦ c) contDiff_const).1, ?_⟩
      change (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * c) = c
      rw [← mul_assoc, neg_one_zpow_sq k, one_mul]
    rw [hS_univ] at hS_vol
    have hIcc : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≤
        MeasureTheory.volume (Set.univ : Set ℝ) :=
      MeasureTheory.measure_mono (Set.subset_univ _)
    rw [hS_vol, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hIcc
    norm_num at hIcc
  exact ⟨hβ_part, hchar, hunc⟩

/-- Explicit formula for the classical discriminant `D` in Example 4.1 (1) when `θ₀ ∉ πℤ`,
together with its emptiness criterion `D = E₁ = E₂ = ∅ ↔ ∀ t, deriv α t ≠ 0`. -/
theorem example4_1_1_discriminant_not_mem {α : ℝ → ℝ} (hα_smooth : ContDiff ℝ ∞ α)
    {θ₀ : ℝ} (hθ₀ : ∀ k : ℤ, θ₀ ≠ k * Real.pi) :
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![α (t 0), 0]
    let νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun _ ↦ unitVecAngle (Real.pi / 2 + θ₀)
    let D : Set (AmbientSpace 1) :=
      {X : AmbientSpace 1 | ∃ t : ℝ,
        ⟪X - φ (WithLp.toLp 2 fun _ ↦ t),
          (νθ₀ (WithLp.toLp 2 fun _ ↦ t) : AmbientSpace 1)⟫_ℝ = 0 ∧
        deriv (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
          (νθ₀ (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) t = 0}
    let E₁ : Set (AmbientSpace 1) :=
      {X₀ : AmbientSpace 1 | ∃ t₀ : EuclideanSpace ℝ (Fin 1),
        IsPointwiseE1EnvelopeAt φ νθ₀ t₀ X₀}
    let E₂ : Set (AmbientSpace 1) :=
      {X₀ : AmbientSpace 1 | ∃ f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1,
        IsEnvelope φ νθ₀ f ∧ X₀ ∈ Set.range f}
    D = {X : AmbientSpace 1 | ∃ t : ℝ, deriv α t = 0 ∧ X 0 = Real.cot θ₀ * X 1 + α t} ∧
      (D = ∅ ↔ ∀ t : ℝ, deriv α t ≠ 0) ∧
      ((∀ t : ℝ, deriv α t ≠ 0) →
        D = ∅ ∧ E₁ = ∅ ∧ E₂ = ∅ ∧
          (∀ t₀ X₀, ¬ IsPointwiseE1EnvelopeAt φ νθ₀ t₀ X₀) ∧
          ¬ CreatesPointwiseE1Envelope φ νθ₀ ∧ ¬ CreatesEnvelope φ νθ₀) ∧
      ((D = ∅ ∧ E₁ = ∅ ∧ E₂ = ∅) ↔ ∀ t : ℝ, deriv α t ≠ 0) ∧
      ((¬ ∃ c : ℝ, ∀ r : ℝ, α r = c) → ¬ CreatesEnvelope φ νθ₀) := by
  intro φ νθ₀ D E₁ E₂
  have hsin : Real.sin θ₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0; exact hθ₀ k hk.symm
  have hdF : ∀ (X : AmbientSpace 1) (t : ℝ),
      deriv (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
        (νθ₀ (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) t =
        deriv α t * Real.sin θ₀ := fun X t ↦ by
    rw [show (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
        (νθ₀ (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) =
      fun s ↦ -(X 0 - α s) * Real.sin θ₀ + X 1 * Real.cos θ₀ from funext (ex1_F_eq α θ₀ X)]
    have ha := ((hα_smooth.differentiable (by simp)) t).hasDerivAt
    exact (by simpa using (((hasDerivAt_const t (X 0)).sub ha).neg.mul_const
      (Real.sin θ₀)).add_const (X 1 * Real.cos θ₀) :
      HasDerivAt (fun s ↦ -(X 0 - α s) * Real.sin θ₀ + X 1 * Real.cos θ₀)
        (deriv α t * Real.sin θ₀) t).deriv
  have hD_eq : D = {X : AmbientSpace 1 |
      ∃ t : ℝ, deriv α t = 0 ∧ X 0 = Real.cot θ₀ * X 1 + α t} := by
    ext X
    simp only [Set.mem_ofPred_eq, D]
    refine exists_congr fun t ↦ ?_
    rw [ex1_F_eq α θ₀ X t, hdF X t, mul_eq_zero]
    constructor
    · rintro ⟨h1, h2 | hsin0⟩
      · refine ⟨h2, ?_⟩; rw [Real.cot_eq_cos_div_sin]; field_simp [hsin]; linarith
      · exact absurd hsin0 hsin
    · rintro ⟨h2, h1⟩
      refine ⟨?_, Or.inl h2⟩; rw [h1, Real.cot_eq_cos_div_sin]; field_simp [hsin]; ring
  have hD_empty : D = ∅ ↔ ∀ t : ℝ, deriv α t ≠ 0 := by
    rw [hD_eq, Set.eq_empty_iff_forall_notMem]
    exact ⟨fun h t ht ↦ h (amb2 (α t) 0) ⟨t, ht, by simp [amb2]⟩,
      fun h X ⟨t, ht, _⟩ ↦ h t ht⟩
  have hnot_env : (¬ ∃ c : ℝ, ∀ r : ℝ, α r = c) → ¬ CreatesEnvelope φ νθ₀ := by
    intro hnc hcre
    have hiff := example4_1_1_createsEnvelope_iff hα_smooth hnc θ₀
    obtain ⟨k, hk⟩ := hiff.2.2.2.mp (hiff.2.2.1.mp hcre); exact hθ₀ k hk
  have hns_empty : (∀ t : ℝ, deriv α t ≠ 0) →
      D = ∅ ∧ E₁ = ∅ ∧ E₂ = ∅ ∧
        (∀ t₀ X₀, ¬ IsPointwiseE1EnvelopeAt φ νθ₀ t₀ X₀) ∧
        ¬ CreatesPointwiseE1Envelope φ νθ₀ ∧ ¬ CreatesEnvelope φ νθ₀ := by
    intro hns
    have hnc : ¬ ∃ c : ℝ, ∀ r : ℝ, α r = c := by
      rintro ⟨c, hc⟩
      have hc0 : deriv α 0 = 0 := by
        rw [show α = fun _ ↦ c from funext hc, deriv_const]
      exact hns 0 hc0
    have hno_env : ¬ CreatesEnvelope φ νθ₀ := hnot_env hnc
    have hE2 : E₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨f, hf, _⟩ ↦
      hno_env (createsEnvelope_def.mpr ⟨f, hf⟩)
    have hno_e1 : ∀ t₀ X₀, ¬ IsPointwiseE1EnvelopeAt φ νθ₀ t₀ X₀ := by
      intro t₀ X₀ he1
      rw [isPointwiseE1EnvelopeAt_def] at he1
      obtain ⟨X, hX_ev, _⟩ := he1
      have hmem_ne : (𝓝[≠] t₀).NeBot := inferInstance
      obtain ⟨t, ht_mem, ht_ne⟩ := (hX_ev.and self_mem_nhdsWithin).exists
      have h1 : ⟪X t - φ (toEuc1 (t 0)),
          (νθ₀ (toEuc1 (t 0)) : AmbientSpace 1)⟫_ℝ = 0 := by
        simpa [toEuc1_coord] using mem_hyperplane_iff.mp ht_mem.1
      have h2 : ⟪X t - φ (toEuc1 (t₀ 0)),
          (νθ₀ (toEuc1 (t₀ 0)) : AmbientSpace 1)⟫_ℝ = 0 := by
        simpa [toEuc1_coord] using mem_hyperplane_iff.mp ht_mem.2
      dsimp only [φ, νθ₀, toEuc1] at h1 h2
      rw [ex1_F_eq α θ₀ (X t) (t 0)] at h1
      rw [ex1_F_eq α θ₀ (X t) (t₀ 0)] at h2
      have hα_eq : α (t 0) = α (t₀ 0) := by
        have hdiff : (α (t 0) - α (t₀ 0)) * Real.sin θ₀ = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsin)
      have h0_ne : t 0 ≠ t₀ 0 := fun h0 ↦ ht_ne (by ext i; fin_cases i; exact h0)
      rcases lt_or_gt_of_ne h0_ne with hlt | hgt
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope α hlt hα_smooth.continuous.continuousOn
          (hα_smooth.differentiable (by simp)).differentiableOn
        rw [hα_eq.symm, sub_self, zero_div] at hc
        exact hns c hc
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope α hgt hα_smooth.continuous.continuousOn
          (hα_smooth.differentiable (by simp)).differentiableOn
        rw [hα_eq, sub_self, zero_div] at hc
        exact hns c hc
    have hE1 : E₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun X₀ ⟨t₀, h⟩ ↦ hno_e1 t₀ X₀ h
    have hno_cre1 : ¬ CreatesPointwiseE1Envelope φ νθ₀ := by
      rw [createsPointwiseE1Envelope_def]
      intro h
      obtain ⟨X₀, hX₀⟩ := h 0
      exact hno_e1 0 X₀ hX₀
    exact ⟨hD_empty.mpr hns, hE1, hE2, hno_e1, hno_cre1, hno_env⟩
  have hiff_all : (D = ∅ ∧ E₁ = ∅ ∧ E₂ = ∅) ↔ ∀ t : ℝ, deriv α t ≠ 0 :=
    ⟨fun ⟨hD, _, _⟩ ↦ hD_empty.mp hD, fun h ↦
      let ⟨hD, hE1, hE2, _⟩ := hns_empty h; ⟨hD, hE1, hE2⟩⟩
  exact ⟨hD_eq, hD_empty, hns_empty, hiff_all, hnot_env⟩

/-- When `θ₀ = k * π` in Example 4.1 (1), the classical discriminant `D` is the horizontal axis
`{X | X 1 = 0}`, the pointwise `E₁`-envelope set `E₁` equals `D` (and `CreatesPointwiseE1Envelope`
holds) unconditionally, and the image of the `E₂`-envelope `t ↦ ((-1)^k * β(t), 0)` equals `D` if
and only if `β` is surjective. -/
theorem example4_1_1_discriminant_mem (α β : ℝ → ℝ) {θ₀ : ℝ} {k : ℤ} (hθ₀ : θ₀ = k * Real.pi) :
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![α (t 0), 0]
    let νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun _ ↦ unitVecAngle (Real.pi / 2 + θ₀)
    let D : Set (AmbientSpace 1) :=
      {X : AmbientSpace 1 | ∃ t : ℝ,
        ⟪X - φ (WithLp.toLp 2 fun _ ↦ t),
          (νθ₀ (WithLp.toLp 2 fun _ ↦ t) : AmbientSpace 1)⟫_ℝ = 0 ∧
        deriv (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
          (νθ₀ (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) t = 0}
    let E₁ : Set (AmbientSpace 1) :=
      {X₀ : AmbientSpace 1 | ∃ t₀ : EuclideanSpace ℝ (Fin 1),
        IsPointwiseE1EnvelopeAt φ νθ₀ t₀ X₀}
    let f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ k * β (t 0), 0]
    D = {X : AmbientSpace 1 | X 1 = 0} ∧
      E₁ = D ∧
      CreatesPointwiseE1Envelope φ νθ₀ ∧
      (Set.range f = D ↔ Function.Surjective β) := by
  intro φ νθ₀ D E₁ f
  have hF : ∀ (X : AmbientSpace 1) (s : ℝ),
      ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
        (νθ₀ (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ = (-1 : ℝ) ^ k * X 1 := fun X s ↦ by
    rw [ex1_F_eq α θ₀ X s, hθ₀, Real.sin_int_mul_pi, Real.cos_int_mul_pi]; ring
  have hD_eq : D = {X : AmbientSpace 1 | X 1 = 0} := by
    ext X
    simp only [Set.mem_ofPred_eq, D]
    have hd : ∀ t : ℝ, deriv (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
        (νθ₀ (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) t = 0 := fun t ↦ by
      rw [show (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
          (νθ₀ (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) =
        fun _ ↦ (-1 : ℝ) ^ k * X 1 from funext (hF X)]
      exact deriv_const t _
    constructor
    · rintro ⟨t, ht1, _⟩
      rw [hF X t] at ht1
      exact (mul_eq_zero.mp ht1).resolve_left (zpow_ne_zero k (by norm_num))
    · intro hX1; refine ⟨0, ?_, hd 0⟩; rw [hF X 0, hX1, mul_zero]
  have hmem_hp : ∀ (t : EuclideanSpace ℝ (Fin 1)) (X : AmbientSpace 1),
      X ∈ hyperplane (φ t) (νθ₀ t) ↔ X 1 = 0 := fun t X ↦ by
    rw [mem_hyperplane_iff]
    have hFt : ⟪X - φ t, (νθ₀ t : AmbientSpace 1)⟫_ℝ = (-1 : ℝ) ^ k * X 1 := by
      simpa [toEuc1_coord] using hF X (t 0)
    rw [hFt, mul_eq_zero, or_iff_right (zpow_ne_zero k (by norm_num))]
  have hE1_all : ∀ t₀ X₀, IsPointwiseE1EnvelopeAt φ νθ₀ t₀ X₀ ↔ X₀ 1 = 0 := by
    intro t₀ X₀
    rw [isPointwiseE1EnvelopeAt_def]
    constructor
    · rintro ⟨X, hX_ev, hX_lim⟩
      have hp1 : Continuous fun Y : AmbientSpace 1 ↦ Y 1 :=
        (EuclideanSpace.proj (1 : Fin 2) : AmbientSpace 1 →L[ℝ] ℝ).continuous
      have hlim1 : Filter.Tendsto (fun t ↦ X t 1) (𝓝[≠] t₀) (𝓝 (X₀ 1)) :=
        (hp1.continuousAt.tendsto).comp hX_lim
      have hev1 : (fun t ↦ X t 1) =ᶠ[𝓝[≠] t₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hX_ev] with t ht
        exact (hmem_hp t (X t)).mp ht.1
      have hnb : (𝓝[≠] t₀).NeBot := inferInstance
      exact tendsto_nhds_unique (hlim1.congr' hev1) tendsto_const_nhds
    · intro hX0
      refine ⟨fun _ ↦ X₀, Filter.Eventually.of_forall fun t ↦ ?_, tendsto_const_nhds⟩
      exact ⟨(hmem_hp t X₀).mpr hX0, (hmem_hp t₀ X₀).mpr hX0⟩
  have hE1_eq : E₁ = D := by
    rw [hD_eq]
    ext X₀
    simp only [E₁, Set.mem_ofPred_eq, hE1_all, exists_const]
  have hcre1 : CreatesPointwiseE1Envelope φ νθ₀ := by
    rw [createsPointwiseE1Envelope_def]
    intro t₀
    exact ⟨0, (hE1_all t₀ 0).mpr rfl⟩
  have hrange : Set.range f = D ↔ Function.Surjective β := by
    rw [hD_eq]
    constructor
    · intro hr x
      have hmem : amb2 ((-1 : ℝ) ^ k * x) 0 ∈ Set.range f := by rw [hr]; simp [amb2]
      obtain ⟨t, ht⟩ := hmem
      have h0 : (-1 : ℝ) ^ k * β (t 0) = (-1 : ℝ) ^ k * x :=
        congrArg (fun v : AmbientSpace 1 ↦ v 0) ht
      exact ⟨t 0, mul_left_cancel₀ (zpow_ne_zero k (by norm_num)) h0⟩
    · intro hsurj
      ext X
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ rfl, fun hX1 ↦ ?_⟩
      obtain ⟨r, hr⟩ := hsurj ((-1 : ℝ) ^ k * X 0)
      refine ⟨toEuc1 r, ?_⟩
      ext i; fin_cases i
      · change (-1 : ℝ) ^ k * β (toEuc1 r 0) = X 0
        rw [toEuc1_apply, hr, ← mul_assoc, neg_one_zpow_sq k, one_mul]
      · exact hX1.symm
  exact ⟨hD_eq, hE1_eq, hcre1, hrange⟩

end Example4_1_1

/-! ### Example 4.1 (2): Uniform spin of the circle normal and concentric circles -/

section Example4_1_2

/-- For any smooth base curve `φ` and uniform spin angle `θ₀`, rotating the unit circle normal
`t ↦ (cos t, sin t)` by `θ₀` yields a nonsingular Gauss family creating a unique envelope given
explicitly by `γ'(t) R_{π/2}(ν_{θ₀}(t)) + γ(t) ν_{θ₀}(t)`. -/
theorem example4_1_2_createsUniqueEnvelope {φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1}
    (hφ : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ) (θ₀ : ℝ) :
    let νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 := fun t ↦ unitVecAngle (t 0 + θ₀)
    let γ : EuclideanSpace ℝ (Fin 1) → ℝ := supportFn φ νθ₀
    let f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ deriv (fun s ↦ γ (WithLp.toLp 2 fun _ ↦ s)) (t 0) •
          rotQuarter (νθ₀ t : AmbientSpace 1) +
        γ t • (νθ₀ t : AmbientSpace 1)
    (∀ t : EuclideanSpace ℝ (Fin 1),
      (νθ₀ t : AmbientSpace 1) = rotAngle θ₀ (unitVecAngle (t 0) : AmbientSpace 1)) ∧
      (∀ t : EuclideanSpace ℝ (Fin 1), Function.Bijective (mfderiv (𝓡 1) (𝓡 1) νθ₀ t)) ∧
      CreatesUniqueEnvelope φ νθ₀ ∧
      IsEnvelope φ νθ₀ f ∧
      ∀ g : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1, IsEnvelope φ νθ₀ g → g = f := by
  intro νθ₀ γ f
  let Θ : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ t 0 + θ₀
  have hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ := contMDiff_coord0.add contMDiff_const
  have hνΘ : ∀ t, (νθ₀ t : AmbientSpace 1) = unitVecAngle (Θ t) := fun _ ↦ rfl
  have hν_rot : ∀ t : EuclideanSpace ℝ (Fin 1),
      (νθ₀ t : AmbientSpace 1) = rotAngle θ₀ (unitVecAngle (t 0) : AmbientSpace 1) := fun t ↦ by
    rw [rotAngle_unitVecAngle, add_comm]
  have hν_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ νθ₀ := contMDiff_unitVecAngle.comp hΘ
  have hγ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ γ := contMDiff_supportFn hφ hν_smooth
  have hγ_r_smooth : ContDiff ℝ ∞ (fun s : ℝ ↦ γ (toEuc1 s)) :=
    contMDiff_iff_contDiff.mp (hγ_smooth.comp contDiff_toEuc1.contMDiff)
  let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ deriv (fun s ↦ γ (toEuc1 s)) (t 0)
  have ha_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ a :=
    ((contDiff_infty_iff_deriv.mp hγ_r_smooth).2.comp contDiff_coord0).contMDiff
  have hΘ_deriv : ∀ t v, mvfderiv (𝓡 1) Θ t v = tanCoord0 t v := fun t v ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ r + θ₀) 1 (t 0) := (hasDerivAt_id (t 0)).add_const θ₀
    simpa [Θ] using mvfderiv_comp_coord0 hd t rfl v
  have hderiv : ∀ t (v : TangentSpace (𝓡 1) t),
      mvfderiv (𝓡 1) γ t v = a t * mvfderiv (𝓡 1) Θ t v := fun t v ↦ by
    have hd : HasDerivAt (fun s ↦ γ (toEuc1 s)) (a t) (t 0) :=
      ((hγ_r_smooth.differentiable (by simp)) (t 0)).hasDerivAt
    rw [show γ = fun y ↦ γ (toEuc1 (y 0)) from funext fun y ↦ by rw [toEuc1_coord],
      mvfderiv_comp_coord0 hd t rfl v, hΘ_deriv t v, smul_eq_mul, mul_comm]
  have hf_gauge := lemma5_1_gauge_envelope_univ (ν := νθ₀) hφ hν_smooth hΘ ha_smooth hνΘ hderiv
  have hf_eq : (fun t ↦ -(a t) • tauVecAngle (Θ t) + γ t • (νθ₀ t : AmbientSpace 1)) = f := by
    funext t
    simp only [f, a, tauVecAngle_eq_neg_rotQuarter (Θ t), smul_neg, neg_smul, neg_neg, toEuc1]
    rfl
  rw [hf_eq] at hf_gauge
  have hΘ_nz : ∀ t : EuclideanSpace ℝ (Fin 1), mvfderiv (𝓡 1) Θ t unitTangent1 ≠ 0 := fun t ↦ by
    rw [hΘ_deriv t unitTangent1, tanCoord0_unitTangent1 t]; exact one_ne_zero
  have hbij : ∀ t, Function.Bijective (mfderiv (𝓡 1) (𝓡 1) νθ₀ t) := fun t ↦
    bijective_mfderiv_sphere_of_angle_deriv_ne_zero (ν := νθ₀) hΘ hνΘ (hΘ_nz t)
  obtain ⟨huniq, hall⟩ :=
    unique_envelope_of_dense_nonzero_angle_deriv (ν := νθ₀) hΘ hνΘ (fun t _ ↦ hΘ_nz t) hf_gauge
  exact ⟨hν_rot, hbij, huniq, hf_gauge, hall⟩

/-- Specializing Example 4.1 (2) to `φ(t) = (cos t, sin t) + α(t) R_{π/2}(ν_{θ₀}(t))` yields
constant support function `cos θ₀` and unique envelope `t ↦ cos θ₀ • ν_{θ₀}(t)`, whose image is
the circle of radius `|cos θ₀|` centered at the origin. -/
theorem example4_1_2_circle {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (θ₀ : ℝ) :
    let νθ₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 := fun t ↦ unitVecAngle (t 0 + θ₀)
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ (unitVecAngle (t 0) : AmbientSpace 1) +
        α (t 0) • rotQuarter (νθ₀ t : AmbientSpace 1)
    let f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ Real.cos θ₀ • (νθ₀ t : AmbientSpace 1)
    (∀ t, supportFn φ νθ₀ t = Real.cos θ₀) ∧
      CreatesUniqueEnvelope φ νθ₀ ∧
      IsEnvelope φ νθ₀ f ∧
      (∀ g : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1, IsEnvelope φ νθ₀ g → g = f) ∧
      Set.range f = Metric.sphere (0 : AmbientSpace 1) |Real.cos θ₀| := by
  intro νθ₀ φ f
  have hν_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ νθ₀ :=
    contMDiff_unitVecAngle.comp (contMDiff_coord0.add contMDiff_const)
  have hφ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ :=
    (contDiff_coe_unitVecAngle.comp contDiff_coord0).contMDiff.add
      ((hα.comp contDiff_coord0).contMDiff.smul (contMDiff_rotQuarter_sphere hν_smooth))
  have hsupp : ∀ t, supportFn φ νθ₀ t = Real.cos θ₀ := fun t ↦ by
    rw [supportFn_apply, inner_add_left, real_inner_smul_left, inner_rotQuarter_self, mul_zero,
      add_zero, inner_unitVecAngle_unitVecAngle]
    simp [add_sub_cancel_left]
  obtain ⟨_, _, huniq, hf₀, hall⟩ := example4_1_2_createsUniqueEnvelope hφ_smooth θ₀
  have hf_eq : (fun t ↦ deriv (fun s ↦ supportFn φ νθ₀ (WithLp.toLp 2 fun _ ↦ s)) (t 0) •
        rotQuarter (νθ₀ t : AmbientSpace 1) +
      supportFn φ νθ₀ t • (νθ₀ t : AmbientSpace 1)) = f := funext fun t ↦ by
    rw [show (fun s : ℝ ↦ supportFn φ νθ₀ (WithLp.toLp 2 fun _ ↦ s)) = fun _ ↦ Real.cos θ₀ from
      funext fun s ↦ hsupp _, deriv_const, zero_smul, zero_add, hsupp t]
  rw [hf_eq] at hf₀ hall
  have hrange : Set.range f = Metric.sphere (0 : AmbientSpace 1) |Real.cos θ₀| := by
    ext X
    simp only [Set.mem_range, Metric.mem_sphere, dist_zero_right]
    refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ by simp [f, norm_smul, norm_eq_of_mem_sphere], fun hX ↦ ?_⟩
    by_cases hc : Real.cos θ₀ = 0
    · rw [hc, abs_zero, norm_eq_zero] at hX; refine ⟨0, by simp [f, hc, hX]⟩
    · let u : UnitSphere 1 := ⟨(|Real.cos θ₀|)⁻¹ • X, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_abs, hX,
          inv_mul_cancel₀ (abs_pos.mpr hc).ne']⟩
      rcases le_or_gt 0 (Real.cos θ₀) with hge | hlt
      · obtain ⟨θ, hθ⟩ := exists_angle_eq_unitSphere u
        refine ⟨toEuc1 (θ - θ₀), ?_⟩
        change Real.cos θ₀ • (unitVecAngle ((toEuc1 (θ - θ₀)) 0 + θ₀) : AmbientSpace 1) = X
        rw [show (toEuc1 (θ - θ₀)) 0 + θ₀ = θ by simp [toEuc1_apply], hθ,
          show (u : AmbientSpace 1) = (|Real.cos θ₀|)⁻¹ • X from rfl,
          abs_of_nonneg hge, smul_smul, mul_inv_cancel₀ hc, one_smul]
      · obtain ⟨θ, hθ⟩ := exists_angle_eq_unitSphere (-u)
        refine ⟨toEuc1 (θ - θ₀), ?_⟩
        change Real.cos θ₀ • (unitVecAngle ((toEuc1 (θ - θ₀)) 0 + θ₀) : AmbientSpace 1) = X
        rw [show (toEuc1 (θ - θ₀)) 0 + θ₀ = θ by simp [toEuc1_apply], hθ, coe_neg_sphere,
          show (u : AmbientSpace 1) = (|Real.cos θ₀|)⁻¹ • X from rfl,
          abs_of_neg hlt, smul_neg, ← neg_smul, smul_smul,
          show (-Real.cos θ₀ * (-Real.cos θ₀)⁻¹) = 1 by field_simp [hc], one_smul]
  exact ⟨hsupp, huniq, hf₀, hall, hrange⟩

end Example4_1_2

end Papers.arxiv_2104_01574

end
