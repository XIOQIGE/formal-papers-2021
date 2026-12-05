module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13248.PermeabilityForms

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Concrete 1D and 2D Domains and Disjoint-Support Smooth Bump Functions

This module constructs the canonical 1D open unit interval `(0, 1)` (`unitInterval1D`) and 2D
open unit square `(0, 1)²` (`unitSquare2D`), proves their slab-boundedness and finite Lebesgue
measure, and constructs nonzero orthogonal smooth compactly supported `[0, 1]`-valued bump
functions in `TauCeti.W1p0` ($H^1_0(\Omega)$) (`arXiv:2110.13248v1`).

## Main declarations

- `unitInterval1D`, `unitSquare2D`: open domains $(0, 1) \subset \mathbb{R}^1$ and
  $(0, 1)^2 \subset \mathbb{R}^2$.
- `instIsSlabBoundedDomainUnitInterval1D`, `instIsSlabBoundedDomainUnitSquare2D`,
  `instIsFiniteMeasureRestrictUnitInterval1D`, `instIsFiniteMeasureRestrictUnitSquare2D`:
  slab-boundedness and finite-measure instances.
- `exists_disjoint_support_w1p0_of_exists_ne`, `exists_disjoint_support_w1p0_unitInterval1D`,
  `exists_disjoint_support_w1p0_unitSquare2D`: existence of nonzero disjoint-support smooth bump
  functions in $H^1_0(\Omega)$ with bounded $L^\infty$ representatives.

## Source correspondence

- Section 2 and Section 4 (`paper1.tex`, lines 185, 550):
  bounded domain $\Omega \subset \mathbb{R}^d$ ($d = 1, 2, 3$) and the computational domain
  $\Omega = [0, 1]^2 \subset \mathbb{R}^2$.

-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

section ConcreteDomains

/-- The 1D open unit interval `(0, 1)` realized as an open subset of `EuclideanSpace ℝ (Fin 1)`. -/
def unitInterval1D : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | x 0 ∈ Ioo (0 : ℝ) 1}, isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous⟩

/-- Defining formula for `unitInterval1D`. -/
theorem unitInterval1D_def :
    unitInterval1D =
      ⟨{x | x 0 ∈ Ioo (0 : ℝ) 1}, isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous⟩ := by
  unfold unitInterval1D
  rfl

@[simp, grind =]
theorem mem_unitInterval1D {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitInterval1D ↔ x 0 ∈ Ioo (0 : ℝ) 1 := by
  rw [unitInterval1D_def]
  rfl

/-- The 2D open unit square `(0, 1)²` realized as an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1},
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)⟩

/-- Defining formula for `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D =
      ⟨{x | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1},
        (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
          (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)⟩ := by
  unfold unitSquare2D
  rfl

@[simp, grind =]
theorem mem_unitSquare2D {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare2D ↔ x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1 := by
  rw [unitSquare2D_def]
  rfl

/-- `unitInterval1D` is trapped in the slab `[0, 1]` along coordinate `0`. -/
instance instIsSlabBoundedDomainUnitInterval1D : IsSlabBoundedDomain unitInterval1D where
  exists_slab := ⟨0, 0, 1, zero_le_one, fun _ hx ↦ Ioo_subset_Icc_self (mem_unitInterval1D.mp hx)⟩

/-- `unitSquare2D` is trapped in the slab `[0, 1]` along coordinate `0`. -/
instance instIsSlabBoundedDomainUnitSquare2D : IsSlabBoundedDomain unitSquare2D where
  exists_slab := ⟨0, 0, 1, zero_le_one, fun _ hx ↦ Ioo_subset_Icc_self (mem_unitSquare2D.mp hx).1⟩

/-- `unitInterval1D` is metrically bounded. -/
theorem isBounded_unitInterval1D :
    Bornology.IsBounded (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 2)).subset
    fun x hx ↦ ?_
  have hx' := mem_unitInterval1D.mp hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  have hx0 : ‖x 0‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hx'.1, hx'.2]
  have hsum : (∑ i : Fin 1, ‖x i‖ ^ 2) ≤ 1 := by simpa using hx0
  calc √(∑ i : Fin 1, ‖x i‖ ^ 2) ≤ √1 := Real.sqrt_le_sqrt hsum
    _ < 2 := by norm_num

/-- `unitSquare2D` is metrically bounded. -/
theorem isBounded_unitSquare2D :
    Bornology.IsBounded (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun x hx ↦ ?_
  have hx' := mem_unitSquare2D.mp hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hx0 : ‖x 0‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hx'.1.1, hx'.1.2]
  have hx1 : ‖x 1‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hx'.2.1, hx'.2.2]
  calc √(‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
    _ < √4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Restricted Lebesgue measure on `unitInterval1D` is finite. -/
instance instIsFiniteMeasureRestrictUnitInterval1D :
    IsFiniteMeasure (volume.restrict (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)))) :=
  isFiniteMeasure_restrict.mpr isBounded_unitInterval1D.measure_lt_top.ne

/-- Restricted Lebesgue measure on `unitSquare2D` is finite. -/
instance instIsFiniteMeasureRestrictUnitSquare2D :
    IsFiniteMeasure (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isFiniteMeasure_restrict.mpr isBounded_unitSquare2D.measure_lt_top.ne

private theorem exists_disjoint_smooth_bumps {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {x₁ x₂ : EuclideanSpace ℝ (Fin (d + 1))}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hne : x₁ ≠ x₂) :
    ∃ φ₁ φ₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ₁ ∧ ContDiff ℝ (⊤ : ℕ∞) φ₂ ∧
      HasCompactSupport φ₁ ∧ HasCompactSupport φ₂ ∧
      tsupport φ₁ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∧
      tsupport φ₂ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∧
      Disjoint (tsupport φ₁) (tsupport φ₂) ∧
      (∀ x, φ₁ x ∈ Icc (0 : ℝ) 1 ∧ φ₂ x ∈ Icc (0 : ℝ) 1) ∧
      φ₁ x₁ = 1 ∧ φ₂ x₂ = 1 := by
  obtain ⟨V₁, V₂, hV₁, hV₂, hx₁V, hx₂V, hdisjV⟩ := t2_separation hne
  obtain ⟨φ₁, hts₁, hcpt₁, hsmooth₁, hrange₁, hφ₁x⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      ((Ω.isOpen.inter hV₁).mem_nhds ⟨hx₁, hx₁V⟩)
  obtain ⟨φ₂, hts₂, hcpt₂, hsmooth₂, hrange₂, hφ₂x⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      ((Ω.isOpen.inter hV₂).mem_nhds ⟨hx₂, hx₂V⟩)
  exact ⟨φ₁, φ₂, hsmooth₁, hsmooth₂, hcpt₁, hcpt₂, hts₁.trans inter_subset_left,
    hts₂.trans inter_subset_left,
    hdisjV.mono (hts₁.trans inter_subset_right) (hts₂.trans inter_subset_right),
    fun x ↦ ⟨hrange₁ (mem_range_self x), hrange₂ (mem_range_self x)⟩, hφ₁x, hφ₂x⟩

private theorem testFunction_valueL_ne_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (ψ : 𝓓(Ω, ℝ)) {x : EuclideanSpace ℝ (Fin (d + 1))} (hxΩ : x ∈ Ω) (hψx : ψ x = 1) :
    TauCeti.W1p0.valueL
      (⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ : TauCeti.W1p0 volume Ω 2) ≠ 0 := by
  intro h0
  rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ] at h0
  have hzero_ae : (ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))] 0 := by
    refine Filter.EventuallyEq.trans
      (Filter.EventuallyEq.symm (TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψ)) ?_
    rw [h0]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
  have heqOn : EqOn (ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) 0
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    Measure.eqOn_open_of_ae_eq hzero_ae Ω.isOpen ψ.contDiff.continuous.continuousOn
      continuousOn_const
  exact one_ne_zero (hψx.symm.trans (heqOn hxΩ))

/-- Any open domain `Ω ⊆ ℝ^{d+1}` containing two distinct points admits two nonzero zero-trace
Sobolev functions `u₁, u₂ ∈ H¹₀(Ω)` represented by smooth compactly supported `[0, 1]`-valued bump
functions `φ₁, φ₂` with disjoint topological supports inside `Ω`. -/
theorem exists_disjoint_support_w1p0_of_exists_ne {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {x₁ x₂ : EuclideanSpace ℝ (Fin (d + 1))}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hne : x₁ ≠ x₂) :
    ∃ (u₁ u₂ : TauCeti.W1p0 volume Ω 2)
      (φ₁ φ₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ),
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      TauCeti.W1p0.valueL u₁ ≠ 0 ∧ TauCeti.W1p0.valueL u₂ ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) φ₁ ∧ ContDiff ℝ (⊤ : ℕ∞) φ₂ ∧
      tsupport φ₁ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∧
      tsupport φ₂ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∧
      Disjoint (tsupport φ₁) (tsupport φ₂) ∧
      (∀ x, φ₁ x ∈ Icc (0 : ℝ) 1 ∧ φ₂ x ∈ Icc (0 : ℝ) 1) ∧
      MemLp φ₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) ∧
      MemLp φ₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) ∧
      (TauCeti.W1p.value u₁.1 : _ → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))] φ₁ ∧
      (TauCeti.W1p.value u₂.1 : _ → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))] φ₂ ∧
      ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL u₂⟫_ℝ = 0 := by
  have hbumps := exists_disjoint_smooth_bumps hx₁ hx₂ hne
  rcases hbumps with ⟨φ₁, φ₂, hsmooth₁, hsmooth₂, hcpt₁, hcpt₂, hts₁Ω, hts₂Ω, hdisj_ts,
    hIcc, hφ₁x, hφ₂x⟩
  let ψ₁ : 𝓓(Ω, ℝ) := ⟨φ₁, hsmooth₁, hcpt₁, hts₁Ω⟩
  let ψ₂ : 𝓓(Ω, ℝ) := ⟨φ₂, hsmooth₂, hcpt₂, hts₂Ω⟩
  let u₁ : TauCeti.W1p0 volume Ω 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ₁, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ₁⟩
  let u₂ : TauCeti.W1p0 volume Ω 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ₂, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ₂⟩
  have hae₁ : (TauCeti.W1p.value u₁.1 : _ → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))] φ₁ :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) ψ₁
  have hae₂ : (TauCeti.W1p.value u₂.1 : _ → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))] φ₂ :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) ψ₂
  have hv₁ : TauCeti.W1p0.valueL u₁ ≠ 0 := testFunction_valueL_ne_zero ψ₁ hx₁ hφ₁x
  have hv₂ : TauCeti.W1p0.valueL u₂ ≠ 0 := testFunction_valueL_ne_zero ψ₂ hx₂ hφ₂x
  have hmem₁ : MemLp φ₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    memLp_top_of_bound hsmooth₁.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hIcc x).1.1]
        exact (hIcc x).1.2)
  have hmem₂ : MemLp φ₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    memLp_top_of_bound hsmooth₂.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hIcc x).2.1]
        exact (hIcc x).2.2)
  have horth : ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL u₂⟫_ℝ = 0 := by
    refine (congrArg₂ (inner ℝ) (TauCeti.W1p0.valueL_apply u₁)
      (TauCeti.W1p0.valueL_apply u₂)).trans ?_
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae₁, hae₂] with x hx₁' hx₂'
    simp only [RCLike.inner_apply, conj_trivial, hx₁', hx₂']
    by_cases hsupp : x ∈ tsupport φ₁
    · simp [image_eq_zero_of_notMem_tsupport (Disjoint.notMem_of_mem_left hdisj_ts hsupp)]
    · simp [image_eq_zero_of_notMem_tsupport hsupp]
  exact ⟨u₁, u₂, φ₁, φ₂, fun h ↦ hv₁ (by rw [h, map_zero]), fun h ↦ hv₂ (by rw [h, map_zero]),
    hv₁, hv₂, hsmooth₁, hsmooth₂, hts₁Ω, hts₂Ω, hdisj_ts, hIcc, hmem₁, hmem₂, hae₁, hae₂, horth⟩

/-- Existence of two nonzero disjoint-support smooth bump functions in `H¹₀((0, 1))` with bounded
`[0, 1]`-valued `L^∞` representatives. -/
theorem exists_disjoint_support_w1p0_unitInterval1D :
    ∃ (u₁ u₂ : TauCeti.W1p0 volume unitInterval1D 2)
      (φ₁ φ₂ : EuclideanSpace ℝ (Fin 1) → ℝ),
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      TauCeti.W1p0.valueL u₁ ≠ 0 ∧ TauCeti.W1p0.valueL u₂ ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) φ₁ ∧ ContDiff ℝ (⊤ : ℕ∞) φ₂ ∧
      tsupport φ₁ ⊆ (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1))) ∧
      tsupport φ₂ ⊆ (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1))) ∧
      Disjoint (tsupport φ₁) (tsupport φ₂) ∧
      (∀ x, φ₁ x ∈ Icc (0 : ℝ) 1 ∧ φ₂ x ∈ Icc (0 : ℝ) 1) ∧
      MemLp φ₁ ⊤ (volume.restrict (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      MemLp φ₂ ⊤ (volume.restrict (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      (TauCeti.W1p.value u₁.1 : _ → ℝ)
        =ᵐ[volume.restrict (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)))] φ₁ ∧
      (TauCeti.W1p.value u₂.1 : _ → ℝ)
        =ᵐ[volume.restrict (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)))] φ₂ ∧
      ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL u₂⟫_ℝ = 0 := by
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ))
  let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 / 4 : ℝ))
  have hx₁ : x₁ ∈ unitInterval1D := by
    simp only [mem_unitInterval1D, x₁]
    norm_num
  have hx₂ : x₂ ∈ unitInterval1D := by
    simp only [mem_unitInterval1D, x₂]
    norm_num
  have hne : x₁ ≠ x₂ := by
    intro h
    have h0 : x₁ 0 = x₂ 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    simp only [x₁, x₂] at h0
    norm_num at h0
  exact exists_disjoint_support_w1p0_of_exists_ne hx₁ hx₂ hne

/-- Existence of two nonzero disjoint-support smooth bump functions in `H¹₀((0, 1)²)` with bounded
`[0, 1]`-valued `L^∞` representatives. -/
theorem exists_disjoint_support_w1p0_unitSquare2D :
    ∃ (u₁ u₂ : TauCeti.W1p0 volume unitSquare2D 2)
      (φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ),
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      TauCeti.W1p0.valueL u₁ ≠ 0 ∧ TauCeti.W1p0.valueL u₂ ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) φ₁ ∧ ContDiff ℝ (⊤ : ℕ∞) φ₂ ∧
      tsupport φ₁ ⊆ (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))) ∧
      tsupport φ₂ ⊆ (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Disjoint (tsupport φ₁) (tsupport φ₂) ∧
      (∀ x, φ₁ x ∈ Icc (0 : ℝ) 1 ∧ φ₂ x ∈ Icc (0 : ℝ) 1) ∧
      MemLp φ₁ ⊤ (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      MemLp φ₂ ⊤ (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (TauCeti.W1p.value u₁.1 : _ → ℝ)
        =ᵐ[volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))] φ₁ ∧
      (TauCeti.W1p.value u₂.1 : _ → ℝ)
        =ᵐ[volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))] φ₂ ∧
      ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL u₂⟫_ℝ = 0 := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 2]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 2]
  have hx₁ : x₁ ∈ unitSquare2D := by
    simp only [mem_unitSquare2D, x₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hx₂ : x₂ ∈ unitSquare2D := by
    simp only [mem_unitSquare2D, x₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hne : x₁ ≠ x₂ := by
    intro h
    have h0 : x₁ 0 = x₂ 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [x₁, x₂, Matrix.cons_val_zero] at h0
    norm_num at h0
  exact exists_disjoint_support_w1p0_of_exists_ne hx₁ hx₂ hne

end ConcreteDomains

end Papers.arxiv_2110_13248
