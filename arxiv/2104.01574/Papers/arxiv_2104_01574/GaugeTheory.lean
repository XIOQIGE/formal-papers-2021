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

public import Papers.arxiv_2104_01574.PlanarRotations

import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Inner

/-!
# Planar gauge-theoretic proof of Theorem 1 (1) and (2)

This module formalizes Section 5 (Appendix) of Takashi Nishimura's paper
*Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity 2022), giving the
planar (`n = 1`) gauge-theoretic proof of Theorem 1 (1) and Theorem 1 (2) in Lean with standard
Lean axioms.

## Main declarations

* `fact5_1_orthonormal_decomp`, `fact5_1_orthonormal_decomp_univ`: orthonormal moving-frame
  decomposition `{tauVecAngle (Θ t), ν t}` in `ℝ²`.
* `fact5_2_envelope_decomp`, `fact5_2_envelope_decomp_univ`: envelope decomposition and support
  derivative identity along a smooth angle lift.
* `lemma5_1_gauge_envelope`, `lemma5_1_gauge_envelope_univ`: local and global construction of a
  planar envelope from `d(supportFn φ ν) = α dΘ`.
* `gauge_theorem1_n1_of_global_lift`, `gauge_theorem1_n1_euclidean`, `gauge_theorem1_n1`:
  gauge-theoretic equivalence of `CreatesEnvelope φ ν` and `IsCreative φ ν` together with the
  representation formula for `n = 1`.

## Source correspondence

* Appendix (Section 5), Facts 5.1–5.2, Lemma 5.1, and planar Theorem 1 (1)–(2): Section 5.
-/

public section

open Bundle Filter Manifold Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_01574

section GaugeTheory

private theorem contMDiff_inner_amb {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f g : N → AmbientSpace 1}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ f)
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ g) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t ↦ ⟪f t, g t⟫_ℝ) :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := AmbientSpace 1)).contDiff.contMDiff.comp
    (hf.prodMk_space hg)

private theorem contMDiffOn_inner_amb {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f g : N → AmbientSpace 1} {U : Set N}
    (hf : ContMDiffOn (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ f U)
    (hg : ContMDiffOn (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ g U) :
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t ↦ ⟪f t, g t⟫_ℝ) U :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := AmbientSpace 1)).contDiff.contMDiff.comp_contMDiffOn
    (hf.prodMk_space hg)

/-- Orthonormal frame decomposition along `U` using `tauVecAngle (Θ t)` and `ν t`. -/
theorem fact5_1_orthonormal_decomp {N : Type*} {ν : N → UnitSphere 1} {U : Set N}
    {Θ : N → ℝ} (hνU : ∀ t ∈ U, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    (h : N → AmbientSpace 1) {t : N} (ht : t ∈ U) :
    h t = ⟪h t, tauVecAngle (Θ t)⟫_ℝ • tauVecAngle (Θ t) +
      ⟪h t, (ν t : AmbientSpace 1)⟫_ℝ • (ν t : AmbientSpace 1) := by
  rw [hνU t ht]
  exact ambientSpace_one_eq_tau_add_unitVecAngle (h t) (Θ t)

/-- Global version of `fact5_1_orthonormal_decomp` when `ν = unitVecAngle ∘ Θ` on `N`. -/
theorem fact5_1_orthonormal_decomp_univ {N : Type*} {ν : N → UnitSphere 1}
    {Θ : N → ℝ} (hν : ∀ t : N, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    (h : N → AmbientSpace 1) (t : N) :
    h t = ⟪h t, tauVecAngle (Θ t)⟫_ℝ • tauVecAngle (Θ t) +
      ⟪h t, (ν t : AmbientSpace 1)⟫_ℝ • (ν t : AmbientSpace 1) :=
  fact5_1_orthonormal_decomp (fun s _ ↦ hν s) h (Set.mem_univ t)

/-- Envelope decomposition and support-function derivative identity along a smooth angle lift. -/
theorem fact5_2_envelope_decomp {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1} {f : N → AmbientSpace 1}
    {U : Set N} {Θ : N → ℝ} (hU : IsOpen U) (hΘ : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ U)
    (hνU : ∀ t ∈ U, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    (hf : IsEnvelope φ ν f) {t : N} (ht : t ∈ U) (v : TangentSpace (𝓡 1) t) :
    f t = ⟪f t, tauVecAngle (Θ t)⟫_ℝ • tauVecAngle (Θ t) +
        supportFn φ ν t • (ν t : AmbientSpace 1) ∧
      mvfderiv (𝓡 1) (supportFn φ ν) t v =
        -⟪f t, tauVecAngle (Θ t)⟫_ℝ * mvfderiv (𝓡 1) Θ t v := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  refine ⟨?_, ?_⟩
  · have hd := fact5_1_orthonormal_decomp hνU f ht
    rwa [hf.inner_eq_supportFn t] at hd
  · have hsupp : supportFn φ ν = fun y ↦ ⟪f y, (ν y : AmbientSpace 1)⟫_ℝ :=
      funext fun y ↦ (hf.inner_eq_supportFn y).symm
    have hfd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1) f t :=
      (hf.smooth_f t).mdifferentiableAt (by simp)
    have hnd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1)
        (fun y ↦ (ν y : AmbientSpace 1)) t :=
      ((contMDiff_coe_sphere.comp hf.smooth_ν) t).mdifferentiableAt (by simp)
    rw [hsupp, TauCeti.mvfderiv_inner_apply hfd hnd v, hf.isGaussMap.orthogonal t v, zero_add,
      mvfderiv_unitVecAngle_comp hU hΘ hνU ht v, real_inner_smul_right, inner_neg_right]
    ring

/-- Global version of `fact5_2_envelope_decomp` when `ν = unitVecAngle ∘ Θ` on `N`. -/
theorem fact5_2_envelope_decomp_univ {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1} {f : N → AmbientSpace 1}
    {Θ : N → ℝ} (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ)
    (hν : ∀ t : N, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    (hf : IsEnvelope φ ν f) (t : N) (v : TangentSpace (𝓡 1) t) :
    f t = ⟪f t, tauVecAngle (Θ t)⟫_ℝ • tauVecAngle (Θ t) +
        supportFn φ ν t • (ν t : AmbientSpace 1) ∧
      mvfderiv (𝓡 1) (supportFn φ ν) t v =
        -⟪f t, tauVecAngle (Θ t)⟫_ℝ * mvfderiv (𝓡 1) Θ t v :=
  fact5_2_envelope_decomp isOpen_univ hΘ.contMDiffOn (fun s _ ↦ hν s) hf (Set.mem_univ t) v

/-- Gauge-theoretic construction of an envelope candidate on `U` from `d(supportFn φ ν) = α dΘ`. -/
theorem lemma5_1_gauge_envelope {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1}
    (hφ : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ) (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν)
    {U : Set N} {Θ α : N → ℝ} (hU : IsOpen U)
    (hΘ : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ U) (hα : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ α U)
    (hνU : ∀ t ∈ U, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    (hderiv : ∀ t ∈ U, ∀ v : TangentSpace (𝓡 1) t,
      mvfderiv (𝓡 1) (supportFn φ ν) t v = α t * mvfderiv (𝓡 1) Θ t v) :
    let g : N → AmbientSpace 1 :=
      fun t ↦ -(α t) • tauVecAngle (Θ t) + supportFn φ ν t • (ν t : AmbientSpace 1)
    ContMDiffOn (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ g U ∧
      (∀ t ∈ U, g t ∈ hyperplane (φ t) (ν t)) ∧
      (∀ t ∈ U, ∀ v : TangentSpace (𝓡 1) t,
        ⟪mvfderiv (𝓡 1) g t v, (ν t : AmbientSpace 1)⟫_ℝ = 0) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  intro g
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ (fun t ↦ (ν t : AmbientSpace 1)) :=
    contMDiff_coe_sphere.comp hν
  have hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν) := contMDiff_supportFn hφ hν
  have hg_smooth : ContMDiffOn (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ g U := by
    have h1 : ContMDiffOn (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞
        (fun t ↦ -(α t) • tauVecAngle (Θ t)) U :=
      (hα.neg).smul (contDiff_tauVecAngle.contMDiff.comp_contMDiffOn hΘ)
    have h2 : ContMDiffOn (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞
        (fun t ↦ supportFn φ ν t • (ν t : AmbientSpace 1)) U :=
      (hγ.smul hcoe).contMDiffOn
    exact h1.add h2
  have hg_mem : ∀ t ∈ U, g t ∈ hyperplane (φ t) (ν t) := by
    intro t ht
    rw [mem_hyperplane_iff_inner_eq]
    dsimp only [g]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hνU t ht,
      inner_tauVecAngle_unitVecAngle, ← hνU t ht, unitSphere_inner_self, mul_zero,
      mul_one, zero_add, supportFn_apply]
  refine ⟨hg_smooth, hg_mem, fun t ht v ↦ ?_⟩
  have hev : (fun y ↦ ⟪g y, (ν y : AmbientSpace 1)⟫_ℝ) =ᶠ[𝓝 t] supportFn φ ν := by
    filter_upwards [hU.mem_nhds ht] with y hy
    simpa only [← supportFn_apply] using mem_hyperplane_iff_inner_eq.mp (hg_mem y hy)
  have hgd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1) g t :=
    (hg_smooth.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp)
  have hnd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1)
      (fun y ↦ (ν y : AmbientSpace 1)) t :=
    (hcoe t).mdifferentiableAt (by simp)
  have h1 := congrArg (fun L : TangentSpace (𝓡 1) t →L[ℝ] ℝ ↦ L v) hev.mvfderiv_eq
  rw [TauCeti.mvfderiv_inner_apply hgd hnd v, mvfderiv_unitVecAngle_comp hU hΘ hνU ht v] at h1
  have h2 : ⟪g t, (mvfderiv (𝓡 1) Θ t v) • (-tauVecAngle (Θ t))⟫_ℝ =
      α t * mvfderiv (𝓡 1) Θ t v := by
    simp only [g, inner_add_left, real_inner_smul_left, real_inner_smul_right, inner_neg_right,
      tauVecAngle_inner_self, hνU t ht, inner_unitVecAngle_tauVecAngle]
    ring
  rw [h2, hderiv t ht v] at h1
  linarith

/-- Global envelope construction when `ν` admits a global smooth angle lift `Θ` and
`d(supportFn φ ν) = α dΘ`. -/
theorem lemma5_1_gauge_envelope_univ {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1}
    (hφ : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ) (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν)
    {Θ α : N → ℝ} (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ) (hα : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ α)
    (hνΘ : ∀ t : N, (ν t : AmbientSpace 1) = unitVecAngle (Θ t))
    (hderiv : ∀ t : N, ∀ v : TangentSpace (𝓡 1) t,
      mvfderiv (𝓡 1) (supportFn φ ν) t v = α t * mvfderiv (𝓡 1) Θ t v) :
    IsEnvelope φ ν
      (fun t ↦ -(α t) • tauVecAngle (Θ t) + supportFn φ ν t • (ν t : AmbientSpace 1)) := by
  have h := lemma5_1_gauge_envelope hφ hν isOpen_univ hΘ.contMDiffOn hα.contMDiffOn
    (fun s _ ↦ hνΘ s) (fun s _ v ↦ hderiv s v)
  refine ⟨fun t ↦ h.2.1 t (Set.mem_univ t),
    ⟨contMDiffOn_univ.mp h.1, hν, fun t v ↦ h.2.2 t (Set.mem_univ t) v⟩⟩

/-- Gauge-theoretic planar theorem when `ν` admits a global smooth angle lift `Θ`: existence of an
envelope, creativity, and `d(supportFn φ ν) = α dΘ` for a smooth `α` are all equivalent, and every
envelope is represented by `⟪f, tauVecAngle ∘ Θ⟫ • tauVecAngle ∘ Θ + supportFn φ ν • ν`. -/
theorem gauge_theorem1_n1_of_global_lift {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1}
    (hφ : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ) (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν)
    {Θ : N → ℝ} (hΘ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ)
    (hνΘ : ∀ t : N, (ν t : AmbientSpace 1) = unitVecAngle (Θ t)) :
    (CreatesEnvelope φ ν ↔ IsCreative φ ν) ∧
      (IsCreative φ ν ↔ ∃ α : N → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ α ∧
        ∀ t : N, ∀ v : TangentSpace (𝓡 1) t,
          mvfderiv (𝓡 1) (supportFn φ ν) t v = α t * mvfderiv (𝓡 1) Θ t v) ∧
      (∀ f : N → AmbientSpace 1, IsEnvelope φ ν f →
        ∀ t : N, f t = ⟪f t, tauVecAngle (Θ t)⟫_ℝ • tauVecAngle (Θ t) +
          supportFn φ ν t • (ν t : AmbientSpace 1)) := by
  have hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν) := contMDiff_supportFn hφ hν
  have hcre_iff : IsCreative φ ν ↔ ∃ α : N → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ α ∧
      ∀ t : N, ∀ v : TangentSpace (𝓡 1) t,
        mvfderiv (𝓡 1) (supportFn φ ν) t v = α t * mvfderiv (𝓡 1) Θ t v := by
    rw [isCreative_iff_ambient hν hγ]
    constructor
    · rintro ⟨ωv, hωv_smooth, hωv_orth, hωv_deriv⟩
      let α : N → ℝ := fun t ↦ -⟪ωv t, tauVecAngle (Θ t)⟫_ℝ
      have hα_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ α :=
        (contMDiff_inner_amb hωv_smooth (contDiff_tauVecAngle.contMDiff.comp hΘ)).neg
      refine ⟨α, hα_smooth, fun t v ↦ ?_⟩
      have hdecomp : ωv t = -(α t) • tauVecAngle (Θ t) := by
        have h := fact5_1_orthonormal_decomp_univ hνΘ ωv t
        rw [hωv_orth t, zero_smul, add_zero] at h
        simpa [α] using h
      rw [hωv_deriv t v, mvfderiv_unitVecAngle_comp isOpen_univ hΘ.contMDiffOn
        (fun s _ ↦ hνΘ s) (Set.mem_univ t) v, hdecomp, real_inner_smul_left,
        real_inner_smul_right, inner_neg_right, tauVecAngle_inner_self]
      ring
    · rintro ⟨α, hα_smooth, hα_deriv⟩
      let ωv : N → AmbientSpace 1 := fun t ↦ -(α t) • tauVecAngle (Θ t)
      have hωv_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ ωv :=
        (hα_smooth.neg).smul (contDiff_tauVecAngle.contMDiff.comp hΘ)
      refine ⟨ωv, hωv_smooth, fun t ↦ ?_, fun t v ↦ ?_⟩
      · simp [ωv, hνΘ t, real_inner_smul_left]
      · rw [mvfderiv_unitVecAngle_comp isOpen_univ hΘ.contMDiffOn
          (fun s _ ↦ hνΘ s) (Set.mem_univ t) v, real_inner_smul_left,
          real_inner_smul_right, inner_neg_right, tauVecAngle_inner_self, hα_deriv t v]
        ring
  have henv_iff : CreatesEnvelope φ ν ↔ IsCreative φ ν := by
    rw [createsEnvelope_def]
    constructor
    · rintro ⟨f, hf⟩
      refine hcre_iff.mpr ⟨fun t ↦ -⟪f t, tauVecAngle (Θ t)⟫_ℝ, ?_, fun t v ↦ ?_⟩
      · exact (contMDiff_inner_amb hf.smooth_f (contDiff_tauVecAngle.contMDiff.comp hΘ)).neg
      · exact (fact5_2_envelope_decomp_univ hΘ hνΘ hf t v).2
    · intro hcre
      obtain ⟨α, hα_smooth, hα_deriv⟩ := hcre_iff.mp hcre
      exact ⟨_, lemma5_1_gauge_envelope_univ hφ hν hΘ hα_smooth hνΘ hα_deriv⟩
  refine ⟨henv_iff, hcre_iff, fun f hf t ↦ ?_⟩
  exact (fact5_2_envelope_decomp_univ hΘ hνΘ hf t 0).1

/-- Gauge-theoretic planar theorem on `EuclideanSpace ℝ (Fin 1)` (unconditional on an explicit
angle lift). -/
theorem gauge_theorem1_n1_euclidean
    {φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1}
    {ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1}
    (hφ : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ) (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) :
    CreatesEnvelope φ ν ↔ IsCreative φ ν := by
  obtain ⟨Θ, hΘ, hνΘ⟩ := exists_global_smooth_angle_lift_euclidean hν
  exact (gauge_theorem1_n1_of_global_lift hφ hν hΘ hνΘ).1

/-- Local-to-global gauge-theoretic proof of Theorem 1 (1) and (2) for `n = 1` on any boundaryless
`1`-manifold `N`. -/
theorem gauge_theorem1_n1 {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1}
    (hφ : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ) (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) :
    (CreatesEnvelope φ ν ↔ IsCreative φ ν) ∧
      ∀ f : N → AmbientSpace 1, IsEnvelope φ ν f →
        ∃ ωv : N → AmbientSpace 1,
          ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ ωv ∧
          (∀ t : N, ⟪ωv t, (ν t : AmbientSpace 1)⟫_ℝ = 0) ∧
          (∀ t : N, ∀ v : TangentSpace (𝓡 1) t,
            mvfderiv (𝓡 1) (supportFn φ ν) t v =
              ⟪ωv t, mvfderiv (𝓡 1) (fun y ↦ (ν y : AmbientSpace 1)) t v⟫_ℝ) ∧
          (∀ t : N, f t = ωv t + supportFn φ ν t • (ν t : AmbientSpace 1)) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ (fun t ↦ (ν t : AmbientSpace 1)) :=
    contMDiff_coe_sphere.comp hν
  have hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν) := contMDiff_supportFn hφ hν
  have hrep : ∀ f : N → AmbientSpace 1, IsEnvelope φ ν f →
      ∃ ωv : N → AmbientSpace 1,
        ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ ωv ∧
        (∀ t : N, ⟪ωv t, (ν t : AmbientSpace 1)⟫_ℝ = 0) ∧
        (∀ t : N, ∀ v : TangentSpace (𝓡 1) t,
          mvfderiv (𝓡 1) (supportFn φ ν) t v =
            ⟪ωv t, mvfderiv (𝓡 1) (fun y ↦ (ν y : AmbientSpace 1)) t v⟫_ℝ) ∧
        (∀ t : N, f t = ωv t + supportFn φ ν t • (ν t : AmbientSpace 1)) := by
    intro f hf
    let ωv : N → AmbientSpace 1 := fun t ↦ f t - supportFn φ ν t • (ν t : AmbientSpace 1)
    have hωv_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ ωv :=
      hf.smooth_f.sub (hγ.smul hcoe)
    refine ⟨ωv, hωv_smooth, fun t ↦ ?_, fun t v ↦ ?_, fun t ↦ ?_⟩
    · simp only [ωv, inner_sub_left, real_inner_smul_left, unitSphere_inner_self, mul_one,
        hf.inner_eq_supportFn t, sub_self]
    · obtain ⟨U, Θ, hU, htU, hΘ, hνU⟩ := exists_smooth_angle_lift hν t
      have hdecomp := fact5_2_envelope_decomp hU hΘ hνU hf htU v
      have hωv_t : ωv t = ⟪f t, tauVecAngle (Θ t)⟫_ℝ • tauVecAngle (Θ t) := by
        dsimp only [ωv]
        conv_lhs => rw [hdecomp.1, add_sub_cancel_right]
      rw [hdecomp.2, hωv_t, mvfderiv_unitVecAngle_comp hU hΘ hνU htU v, real_inner_smul_left,
        real_inner_smul_right, inner_neg_right, tauVecAngle_inner_self]
      ring
    · simp [ωv]
  have hequiv : CreatesEnvelope φ ν ↔ IsCreative φ ν := by
    rw [createsEnvelope_def]
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨ωv, hωv_smooth, hωv_orth, hωv_deriv, _⟩ := hrep f hf
      exact (isCreative_iff_ambient hν hγ).mpr ⟨ωv, hωv_smooth, hωv_orth, hωv_deriv⟩
    · intro hcre
      obtain ⟨ωv, hωv_smooth, hωv_orth, hωv_deriv⟩ := (isCreative_iff_ambient hν hγ).mp hcre
      let g : N → AmbientSpace 1 := fun t ↦ ωv t + supportFn φ ν t • (ν t : AmbientSpace 1)
      have hg_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ g :=
        hωv_smooth.add (hγ.smul hcoe)
      have hg_mem : ∀ t : N, g t ∈ hyperplane (φ t) (ν t) := by
        intro t
        rw [mem_hyperplane_iff_inner_eq]
        dsimp only [g]
        rw [inner_add_left, real_inner_smul_left, hωv_orth t, unitSphere_inner_self,
          mul_one, zero_add, supportFn_apply]
      refine ⟨g, hg_mem, ⟨hg_smooth, hν, fun t₀ v ↦ ?_⟩⟩
      obtain ⟨U, Θ, hU, ht₀U, hΘ, hνU⟩ := exists_smooth_angle_lift hν t₀
      let α : N → ℝ := fun t ↦ -⟪ωv t, tauVecAngle (Θ t)⟫_ℝ
      have hα_smooth : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ α U :=
        (contMDiffOn_inner_amb hωv_smooth.contMDiffOn
          (contDiff_tauVecAngle.contMDiff.comp_contMDiffOn hΘ)).neg
      have hderiv : ∀ t ∈ U, ∀ w : TangentSpace (𝓡 1) t,
          mvfderiv (𝓡 1) (supportFn φ ν) t w = α t * mvfderiv (𝓡 1) Θ t w := by
        intro t ht w
        have hdecomp : ωv t = -(α t) • tauVecAngle (Θ t) := by
          have h := fact5_1_orthonormal_decomp hνU ωv ht
          rw [hωv_orth t, zero_smul, add_zero] at h
          simpa [α] using h
        rw [hωv_deriv t w, mvfderiv_unitVecAngle_comp hU hΘ hνU ht w, hdecomp,
          real_inner_smul_left, real_inner_smul_right, inner_neg_right, tauVecAngle_inner_self]
        ring
      have hlemma := lemma5_1_gauge_envelope hφ hν hU hΘ hα_smooth hνU hderiv
      have hg_eq : g =ᶠ[𝓝 t₀] fun t ↦ -(α t) • tauVecAngle (Θ t) +
          supportFn φ ν t • (ν t : AmbientSpace 1) := by
        filter_upwards [hU.mem_nhds ht₀U] with t ht
        have hdecomp := fact5_1_orthonormal_decomp hνU ωv ht
        rw [hωv_orth t, zero_smul, add_zero] at hdecomp
        dsimp only [g, α]
        rw [neg_neg, ← hdecomp]
      have h1 := congrArg (fun L : TangentSpace (𝓡 1) t₀ →L[ℝ] AmbientSpace 1 ↦ L v)
        hg_eq.mvfderiv_eq
      rw [h1]
      exact hlemma.2.2 t₀ ht₀U v
  exact ⟨hequiv, hrep⟩

end GaugeTheory

end Papers.arxiv_2104_01574

end
