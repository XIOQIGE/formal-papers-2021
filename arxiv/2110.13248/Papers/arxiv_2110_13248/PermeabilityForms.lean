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

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# High-Contrast Permeability Fields and Coercive Weighted Elliptic Forms

This module develops the measurable high-contrast permeability fields, weighted $L^2(\Omega)$
auxiliary bilinear form $s(u, v) = \int_\Omega \kappa u v$, and weighted elliptic Dirichlet
bilinear form $a(u, v) = \int_\Omega \kappa \nabla u \cdot \nabla v$ on
`TauCeti.W1p0 MeasureTheory.volume Ω 2` ($H^1_0(\Omega)$) with Lax–Milgram Poincaré coercivity
on slab-bounded domains (`arXiv:2110.13248v1`).

## Main declarations

- `IsPermeabilityField`, `IsUniformlyEllipticOn`, `channelPermeability`: two-sided measurable
  permeability contrast classes and concrete constant / high-contrast channel constructors.
- `mulPermeabilityL`, `weightedL2Form`, `isCoercive_weightedL2Form`: bounded multiplication
  operator and coercive symmetric weighted $L^2(\Omega)$ bilinear form.
- `w1p0GradientL`, `weightedDirichletForm`, `IsSlabBoundedDomain`,
  `isCoercive_weightedDirichletForm`: weighted Dirichlet bilinear form on `TauCeti.W1p0` and
  Poincaré coercivity on slab-bounded domains.

## Source correspondence

- Section 2 (`paper1.tex`, lines 185–192, 244–252): bounded domain
  $\Omega \subset \mathbb{R}^d$, positive permeability $\kappa$, and weighted Dirichlet bilinear
  form $\int_\Omega \kappa \nabla u \cdot \nabla v$.
- Section 4 and Section 4.1 (`paper1.tex`, lines 550, 576–616):
  high-contrast strike permeability fields $\kappa$, auxiliary weighted $L^2$ form
  $s(u, v) = \int \tilde{\kappa} u v$, and elliptic bilinear form
  $a(u, v) = \int \kappa \nabla u \cdot \nabla v$.

-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

/-! ### 1. Permeability fields and uniform ellipticity -/

section Permeability

variable {d : ℕ}

/-- A measurable permeability field `κ` on `Ω ⊆ ℝ^{d+1}` with explicit positive lower bound
`κ_min` and finite upper bound `κ_max` almost everywhere on `Ω`. -/
class IsPermeabilityField (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (κ_min κ_max : ℝ) : Prop where
  /-- Almost-everywhere strong measurability of `κ` on `Ω`. -/
  aestronglyMeasurable :
    AEStronglyMeasurable κ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
  /-- Strict positivity of the lower contrast bound. -/
  min_pos : 0 < κ_min
  /-- Ordering between lower and upper contrast bounds. -/
  min_le_max : κ_min ≤ κ_max
  /-- Almost-everywhere containment of `κ x` in `[κ_min, κ_max]` on `Ω`. -/
  ae_mem_Icc :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), κ x ∈ Icc κ_min κ_max

/-- Unparameterized uniform ellipticity of a scalar permeability field `κ` on `Ω`. -/
class IsUniformlyEllipticOn (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : Prop where
  /-- Existence of positive lower and finite upper permeability bounds on `Ω`. -/
  exists_permeability_bounds : ∃ κ_min κ_max : ℝ, IsPermeabilityField Ω κ κ_min κ_max

section BasicPermeability

variable {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
  {κ_min κ_max : ℝ}

@[simp, grind =]
theorem isUniformlyEllipticOn_iff :
    IsUniformlyEllipticOn Ω κ ↔ ∃ κ_min κ_max : ℝ, IsPermeabilityField Ω κ κ_min κ_max :=
  ⟨fun h ↦ h.exists_permeability_bounds, fun h ↦ ⟨h⟩⟩

/-- Any permeability field with explicit bounds `(κ_min, κ_max)` is uniformly elliptic on `Ω`. -/
theorem IsPermeabilityField.isUniformlyEllipticOn
    (h : IsPermeabilityField Ω κ κ_min κ_max) : IsUniformlyEllipticOn Ω κ :=
  ⟨⟨κ_min, κ_max, h⟩⟩

/-- Nonnegativity of the lower permeability bound. -/
theorem IsPermeabilityField.min_nonneg (h : IsPermeabilityField Ω κ κ_min κ_max) : 0 ≤ κ_min :=
  h.min_pos.le

/-- Strict positivity of the upper permeability bound. -/
theorem IsPermeabilityField.max_pos (h : IsPermeabilityField Ω κ κ_min κ_max) : 0 < κ_max :=
  h.min_pos.trans_le h.min_le_max

/-- Nonnegativity of the upper permeability bound. -/
theorem IsPermeabilityField.max_nonneg (h : IsPermeabilityField Ω κ κ_min κ_max) : 0 ≤ κ_max :=
  h.max_pos.le

/-- Almost everywhere on `Ω`, a permeability field is strictly positive. -/
theorem IsPermeabilityField.ae_pos (h : IsPermeabilityField Ω κ κ_min κ_max) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), 0 < κ x :=
  h.ae_mem_Icc.mono fun _ hx ↦ h.min_pos.trans_le hx.1

/-- Almost everywhere on `Ω`, the norm of `κ x` is bounded by `κ_max`. -/
theorem IsPermeabilityField.ae_norm_le (h : IsPermeabilityField Ω κ κ_min κ_max) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), ‖κ x‖ ≤ κ_max :=
  h.ae_mem_Icc.mono fun _ hx ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h.min_pos.le.trans hx.1)]
    exact hx.2

/-- A permeability field belongs to `L^∞(Ω)`. -/
theorem IsPermeabilityField.memLp_top (h : IsPermeabilityField Ω κ κ_min κ_max) :
    MemLp κ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  memLp_top_of_bound h.aestronglyMeasurable κ_max h.ae_norm_le

/-- Restricting a permeability field to an open subdomain `S ⊆ Ω` preserves its bounds. -/
theorem IsPermeabilityField.mono_domain {S : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (h : IsPermeabilityField Ω κ κ_min κ_max) : IsPermeabilityField S κ κ_min κ_max where
  aestronglyMeasurable := h.aestronglyMeasurable.mono_measure (Measure.restrict_mono hS le_rfl)
  min_pos := h.min_pos
  min_le_max := h.min_le_max
  ae_mem_Icc := h.ae_mem_Icc.filter_mono (ae_mono (Measure.restrict_mono hS le_rfl))

/-- Scaling a permeability field by a positive constant `c` scales its bounds by `c`. -/
theorem IsPermeabilityField.const_mul {c : ℝ}
    (h : IsPermeabilityField Ω κ κ_min κ_max) (hc : 0 < c) :
    IsPermeabilityField Ω (fun x ↦ c * κ x) (c * κ_min) (c * κ_max) where
  aestronglyMeasurable := h.aestronglyMeasurable.const_mul c
  min_pos := mul_pos hc h.min_pos
  min_le_max := mul_le_mul_of_nonneg_left h.min_le_max hc.le
  ae_mem_Icc := h.ae_mem_Icc.mono fun _ hx ↦
    ⟨mul_le_mul_of_nonneg_left hx.1 hc.le, mul_le_mul_of_nonneg_left hx.2 hc.le⟩

end BasicPermeability

/-- Any uniformly elliptic permeability field on `Ω` belongs to `L^∞(Ω)`. -/
theorem IsUniformlyEllipticOn.memLp_top {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} [h : IsUniformlyEllipticOn Ω κ] :
    MemLp κ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  obtain ⟨_, _, hκ⟩ := h.exists_permeability_bounds
  exact hκ.memLp_top

/-- Uniform ellipticity restricts from `Ω` to any open subdomain `S ⊆ Ω`. -/
theorem IsUniformlyEllipticOn.mono_domain {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} [h : IsUniformlyEllipticOn Ω κ] :
    IsUniformlyEllipticOn S κ := by
  obtain ⟨_, _, hκ⟩ := h.exists_permeability_bounds
  exact (hκ.mono_domain hS).isUniformlyEllipticOn

/-- Positive scalar rescaling preserves `IsUniformlyEllipticOn`. -/
theorem IsUniformlyEllipticOn.const_mul {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} [h : IsUniformlyEllipticOn Ω κ]
    {c : ℝ} (hc : 0 < c) : IsUniformlyEllipticOn Ω (fun x ↦ c * κ x) := by
  obtain ⟨_, _, hκ⟩ := h.exists_permeability_bounds
  exact (hκ.const_mul hc).isUniformlyEllipticOn

/-- Constant positive permeability `fun _ ↦ c` (`0 < c`) has contrast bounds `(c, c)`. -/
theorem isPermeabilityField_const (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))) {c : ℝ}
    (hc : 0 < c) : IsPermeabilityField Ω (fun _ ↦ c) c c where
  aestronglyMeasurable := aestronglyMeasurable_const
  min_pos := hc
  min_le_max := le_rfl
  ae_mem_Icc := Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- Constant positive permeability `fun _ ↦ c` (`0 < c`) is uniformly elliptic on `Ω`. -/
theorem isUniformlyEllipticOn_const (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))) {c : ℝ}
    (hc : 0 < c) : IsUniformlyEllipticOn Ω (fun _ ↦ c) :=
  (isPermeabilityField_const Ω hc).isUniformlyEllipticOn

/-- Typeclass instance for constant positive permeability `fun _ ↦ c` under `[Fact (0 < c)]`. -/
instance instIsPermeabilityFieldConst (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))) (c : ℝ)
    [hc : Fact (0 < c)] : IsPermeabilityField Ω (fun _ ↦ c) c c :=
  isPermeabilityField_const Ω hc.out

/-- Typeclass instance for uniform ellipticity of `fun _ ↦ c` under `[Fact (0 < c)]`. -/
instance instIsUniformlyEllipticOnConst (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))) (c : ℝ)
    [hc : Fact (0 < c)] : IsUniformlyEllipticOn Ω (fun _ ↦ c) :=
  isUniformlyEllipticOn_const Ω hc.out

/-- Unit constant permeability `fun _ ↦ 1` has contrast bounds `(1, 1)`. -/
instance instIsPermeabilityFieldOne (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
    IsPermeabilityField Ω (fun _ ↦ (1 : ℝ)) 1 1 :=
  isPermeabilityField_const Ω zero_lt_one

/-- Unit constant permeability `fun _ ↦ 1` is uniformly elliptic on every open domain `Ω`. -/
instance instIsUniformlyEllipticOnOne (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
    IsUniformlyEllipticOn Ω (fun _ ↦ (1 : ℝ)) :=
  isUniformlyEllipticOn_const Ω zero_lt_one

/-- Piecewise-measurable high-contrast strike/channel permeability
`Set.piecewise S (fun _ ↦ c_high) (fun _ ↦ c_low)` on measurable `S` with `0 < c_low ≤ c_high`. -/
theorem isPermeabilityField_piecewise (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    {S : Set (EuclideanSpace ℝ (Fin (d + 1)))} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {c_low c_high : ℝ} (hlow : 0 < c_low) (hle : c_low ≤ c_high) :
    IsPermeabilityField Ω (S.piecewise (fun _ ↦ c_high) (fun _ ↦ c_low)) c_low c_high where
  aestronglyMeasurable :=
    (Measurable.piecewise hS measurable_const measurable_const).aestronglyMeasurable
  min_pos := hlow
  min_le_max := hle
  ae_mem_Icc := Filter.Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ S
    · simp [Set.piecewise_eq_of_mem _ _ _ hx, hle]
    · simp [Set.piecewise_eq_of_notMem _ _ _ hx, hle]

/-- Piecewise-measurable high-contrast strike/channel permeability is uniformly elliptic on `Ω`. -/
theorem isUniformlyEllipticOn_piecewise (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    {S : Set (EuclideanSpace ℝ (Fin (d + 1)))} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {c_low c_high : ℝ} (hlow : 0 < c_low) (hle : c_low ≤ c_high) :
    IsUniformlyEllipticOn Ω (S.piecewise (fun _ ↦ c_high) (fun _ ↦ c_low)) :=
  (isPermeabilityField_piecewise Ω hS hlow hle).isUniformlyEllipticOn

/-- Classical high-contrast strike/channel permeability taking value `c_high` on `S` and `c_low`
outside `S`, requiring no external decidability instance. -/
def channelPermeability (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) (c_high c_low : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
  @Set.piecewise _ _ S (fun _ ↦ c_high) (fun _ ↦ c_low) (Classical.decPred (· ∈ S))

/-- Defining formula for `channelPermeability`. -/
theorem channelPermeability_def (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) (c_high c_low : ℝ) :
    channelPermeability S c_high c_low =
      @Set.piecewise _ _ S (fun _ ↦ c_high) (fun _ ↦ c_low) (Classical.decPred (· ∈ S)) := by
  unfold channelPermeability
  rfl

@[simp, grind =]
theorem channelPermeability_of_mem {S : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {c_high c_low : ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ S) :
    channelPermeability S c_high c_low x = c_high := by
  unfold channelPermeability
  exact @Set.piecewise_eq_of_mem _ _ S (fun _ ↦ c_high) (fun _ ↦ c_low)
    (Classical.decPred (· ∈ S)) x hx

@[simp, grind =]
theorem channelPermeability_of_notMem {S : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {c_high c_low : ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∉ S) :
    channelPermeability S c_high c_low x = c_low := by
  unfold channelPermeability
  exact @Set.piecewise_eq_of_notMem _ _ S (fun _ ↦ c_high) (fun _ ↦ c_low)
    (Classical.decPred (· ∈ S)) x hx

/-- `channelPermeability S c_high c_low` is a permeability field on `Ω` for measurable `S`. -/
theorem isPermeabilityField_channelPermeability (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    {S : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hS : MeasurableSet S)
    {c_low c_high : ℝ} (hlow : 0 < c_low) (hle : c_low ≤ c_high) :
    IsPermeabilityField Ω (channelPermeability S c_high c_low) c_low c_high := by
  unfold channelPermeability
  exact @isPermeabilityField_piecewise d Ω S (Classical.decPred (· ∈ S)) hS c_low c_high hlow hle

end Permeability

/-! ### 2. Weighted `L²(Ω)` multiplication operator and auxiliary bilinear form -/

section WeightedL2

variable {d : ℕ}

private def permeabilityLp (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ] :
    Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  (IsUniformlyEllipticOn.memLp_top (Ω := Ω) (κ := κ)).toLp κ

private theorem coeFn_permeabilityLp (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ] :
    (permeabilityLp Ω κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))] κ :=
  (IsUniformlyEllipticOn.memLp_top (Ω := Ω) (κ := κ)).coeFn_toLp

/-- Continuous linear multiplication operator `u ↦ κ u` on `L²(Ω)`. -/
def mulPermeabilityL (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ] :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) ⊤ 2 2 (permeabilityLp Ω κ)

/-- Weighted `L²(Ω)` auxiliary bilinear form `s(u, v) = ∫_Ω κ u v`. -/
def weightedL2Form (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ] :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ] ℝ :=
  (innerSL ℝ
    (E := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))))).comp
      (mulPermeabilityL Ω κ)

section WeightedL2Explicit

variable (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
  (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ]

/-- Almost everywhere on `Ω`, `mulPermeabilityL Ω κ u` acts by pointwise multiplication `κ * u`. -/
theorem coeFn_mulPermeabilityL
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    (mulPermeabilityL Ω κ u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))] fun x ↦ κ x * u x := by
  unfold mulPermeabilityL
  have h1 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).coeFn_holder
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (r := 2) (permeabilityLp Ω κ) u
  filter_upwards [h1, coeFn_permeabilityLp Ω κ] with x hx hκ
  simpa only [ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul, hκ] using hx

/-- Defining formula for `weightedL2Form`. -/
theorem weightedL2Form_def :
    weightedL2Form Ω κ =
      (innerSL ℝ
        (E := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))))).comp
          (mulPermeabilityL Ω κ) := by
  unfold weightedL2Form
  rfl

/-- `weightedL2Form Ω κ u v` equals the `L²(Ω)` inner product `⟪mulPermeabilityL Ω κ u, v⟫_ℝ`. -/
theorem weightedL2Form_eq_inner
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    weightedL2Form Ω κ u v = ⟪mulPermeabilityL Ω κ u, v⟫_ℝ := by
  rw [weightedL2Form_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- Integrability of `x ↦ κ x * u x * v x` on `Ω` for `u, v ∈ L²(Ω)`. -/
theorem integrable_weightedL2Form_integrand
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Integrable (fun x ↦ κ x * u x * v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  ((Lp.memLp (mulPermeabilityL Ω κ u)).integrable_mul (Lp.memLp v)).congr
    ((coeFn_mulPermeabilityL Ω κ u).mono fun x hx ↦ congrArg (· * v x) hx)

@[simp]
theorem weightedL2Form_apply
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    weightedL2Form Ω κ u v =
      ∫ x, κ x * u x * v x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  rw [weightedL2Form_eq_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulPermeabilityL Ω κ u] with x hx
  simp [RCLike.inner_apply, hx, mul_comm]

/-- Symmetry of the weighted `L²(Ω)` bilinear form `s(u, v) = s(v, u)`. -/
theorem weightedL2Form_symm
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    weightedL2Form Ω κ u v = weightedL2Form Ω κ v u := by
  rw [weightedL2Form_apply, weightedL2Form_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

end WeightedL2Explicit

section WeightedL2Bounds

variable {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} [IsUniformlyEllipticOn Ω κ] {κ_min κ_max : ℝ}

/-- Norm bound `‖mulPermeabilityL Ω κ u‖ ≤ κ_max * ‖u‖`. -/
theorem norm_mulPermeabilityL_apply_le (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ‖mulPermeabilityL Ω κ u‖ ≤ κ_max * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (c := κ_max) ?_
  filter_upwards [coeFn_mulPermeabilityL Ω κ u, hκ.ae_norm_le] with x hx hbound
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

/-- Boundedness `|weightedL2Form Ω κ u v| ≤ κ_max * ‖u‖ * ‖v‖` on `L²(Ω)`. -/
theorem abs_weightedL2Form_le (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    |weightedL2Form Ω κ u v| ≤ κ_max * ‖u‖ * ‖v‖ := by
  rw [weightedL2Form_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mulPermeabilityL_apply_le hκ u) (norm_nonneg v))

/-- Lower coercivity bound `κ_min * ‖u‖ ^ 2 ≤ weightedL2Form Ω κ u u` on `L²(Ω)`. -/
theorem mul_norm_sq_le_weightedL2Form_self (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    κ_min * ‖u‖ ^ 2 ≤ weightedL2Form Ω κ u u := by
  have hu_sq : ‖u‖ ^ 2 =
      ∫ x, u x * u x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  rw [hu_sq, ← integral_const_mul, weightedL2Form_apply]
  refine integral_mono_ae (((Lp.memLp u).integrable_mul (Lp.memLp u)).const_mul κ_min)
    (integrable_weightedL2Form_integrand Ω κ u u) ?_
  filter_upwards [hκ.ae_mem_Icc] with x hx
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hx.1 (mul_self_nonneg (u x))

end WeightedL2Bounds

/-- The weighted `L²(Ω)` bilinear form is coercive whenever `κ` is uniformly elliptic on `Ω`. -/
theorem isCoercive_weightedL2Form (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [h : IsUniformlyEllipticOn Ω κ] :
    IsCoercive (weightedL2Form Ω κ) := by
  obtain ⟨κ_min, _, hκ⟩ := h.exists_permeability_bounds
  exact ⟨κ_min, hκ.min_pos, fun u ↦ by
    simpa only [sq, mul_assoc] using mul_norm_sq_le_weightedL2Form_self hκ u⟩

end WeightedL2

/-! ### 3. Weighted Dirichlet bilinear form and slab-bounded Poincaré coercivity -/

section WeightedDirichlet

variable {d : ℕ}

/-- Continuous linear weak-gradient operator from `H¹₀(Ω)` to `L²(Ω; ℝ^{d+1})`. -/
def w1p0GradientL (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin (d + 1))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL

@[simp, grind =]
theorem w1p0GradientL_apply {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (u : TauCeti.W1p0 volume Ω 2) :
    w1p0GradientL Ω u = TauCeti.W1p.gradient u.1 := by
  unfold w1p0GradientL
  simp

private def mulPermeabilityVecL (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ] :
    Lp (EuclideanSpace ℝ (Fin (d + 1))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin (d + 1))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))).holderL
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) ⊤ 2 2 (permeabilityLp Ω κ)

private theorem coeFn_mulPermeabilityVecL (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ]
    (g : Lp (EuclideanSpace ℝ (Fin (d + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    (mulPermeabilityVecL Ω κ g :
        EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))] fun x ↦ κ x • g x := by
  have h1 := (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))).coeFn_holder
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (r := 2) (permeabilityLp Ω κ) g
  filter_upwards [h1, coeFn_permeabilityLp Ω κ] with x hx hκ
  simpa only [mulPermeabilityVecL, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.lsmul_apply, hκ] using hx

/-- Weighted elliptic Dirichlet bilinear form `a(u, v) = ∫_Ω κ ⟪∇u, ∇v⟫` on `H¹₀(Ω)`. -/
def weightedDirichletForm (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ] :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 →L[ℝ] ℝ :=
  ((((innerSL ℝ
    (E := Lp (EuclideanSpace ℝ (Fin (d + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))))).comp
    ((mulPermeabilityVecL Ω κ).comp (w1p0GradientL Ω))).flip).comp (w1p0GradientL Ω)).flip

section WeightedDirichletExplicit

variable (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
  (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ]

private theorem weightedDirichletForm_eq_inner (u v : TauCeti.W1p0 volume Ω 2) :
    weightedDirichletForm Ω κ u v =
      ⟪mulPermeabilityVecL Ω κ (TauCeti.W1p.gradient u.1), TauCeti.W1p.gradient v.1⟫_ℝ := by
  unfold weightedDirichletForm
  simp

/-- Integrability of the weighted Dirichlet integrand `x ↦ κ x * ⟪∇u x, ∇v x⟫_ℝ` on `Ω`. -/
theorem integrable_weightedDirichletForm_integrand (u v : TauCeti.W1p0 volume Ω 2) :
    Integrable (fun x ↦ κ x * ⟪TauCeti.W1p.gradient u.1 x, TauCeti.W1p.gradient v.1 x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  refine (L2.integrable_inner (𝕜 := ℝ)
    (mulPermeabilityVecL Ω κ (TauCeti.W1p.gradient u.1)) (TauCeti.W1p.gradient v.1)).congr ?_
  filter_upwards [coeFn_mulPermeabilityVecL Ω κ (TauCeti.W1p.gradient u.1)] with x hx
  simp only [hx, real_inner_smul_left]

@[simp]
theorem weightedDirichletForm_apply (u v : TauCeti.W1p0 volume Ω 2) :
    weightedDirichletForm Ω κ u v =
      ∫ x, κ x * ⟪TauCeti.W1p.gradient u.1 x, TauCeti.W1p.gradient v.1 x⟫_ℝ
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  rw [weightedDirichletForm_eq_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulPermeabilityVecL Ω κ (TauCeti.W1p.gradient u.1)] with x hx
  simp only [hx, real_inner_smul_left]

/-- Symmetry of the weighted Dirichlet bilinear form `a(u, v) = a(v, u)`. -/
theorem weightedDirichletForm_symm (u v : TauCeti.W1p0 volume Ω 2) :
    weightedDirichletForm Ω κ u v = weightedDirichletForm Ω κ v u :=
  (weightedDirichletForm_apply Ω κ u v).trans <|
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by rw [real_inner_comm])).trans
      (weightedDirichletForm_apply Ω κ v u).symm

end WeightedDirichletExplicit

section WeightedDirichletBounds

variable {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} [IsUniformlyEllipticOn Ω κ] {κ_min κ_max : ℝ}

/-- Gradient Cauchy--Schwarz bound
`|weightedDirichletForm Ω κ u v| ≤ κ_max * ‖∇u‖_{L²} * ‖∇v‖_{L²}`. -/
theorem abs_weightedDirichletForm_le_gradient
    (hκ : IsPermeabilityField Ω κ κ_min κ_max) (u v : TauCeti.W1p0 volume Ω 2) :
    |weightedDirichletForm Ω κ u v| ≤
      κ_max * ‖TauCeti.W1p.gradient u.1‖ * ‖TauCeti.W1p.gradient v.1‖ := by
  rw [weightedDirichletForm_eq_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hmul : ‖mulPermeabilityVecL Ω κ (TauCeti.W1p.gradient u.1)‖ ≤
      κ_max * ‖TauCeti.W1p.gradient u.1‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul (c := κ_max) ?_
    filter_upwards [coeFn_mulPermeabilityVecL Ω κ (TauCeti.W1p.gradient u.1), hκ.ae_norm_le]
      with x hx hbound
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

/-- Upper bound `|weightedDirichletForm Ω κ u v| ≤ κ_max * ‖u‖ * ‖v‖` in the `H¹₀(Ω)` graph norm. -/
theorem abs_weightedDirichletForm_le
    (hκ : IsPermeabilityField Ω κ κ_min κ_max) (u v : TauCeti.W1p0 volume Ω 2) :
    |weightedDirichletForm Ω κ u v| ≤ κ_max * ‖u‖ * ‖v‖ := by
  refine (abs_weightedDirichletForm_le_gradient hκ u v).trans ?_
  have hgu : ‖TauCeti.W1p.gradient u.1‖ ≤ ‖u‖ := TauCeti.W1p.norm_gradient_le u.1
  have hgv : ‖TauCeti.W1p.gradient v.1‖ ≤ ‖v‖ := TauCeti.W1p.norm_gradient_le v.1
  exact mul_le_mul (mul_le_mul_of_nonneg_left hgu hκ.max_nonneg) hgv
    (norm_nonneg _) (mul_nonneg hκ.max_nonneg (norm_nonneg u))

/-- Lower gradient ellipticity bound `κ_min * ‖∇u‖_{L²} ^ 2 ≤ weightedDirichletForm Ω κ u u`. -/
theorem mul_norm_gradient_sq_le_weightedDirichletForm_self
    (hκ : IsPermeabilityField Ω κ κ_min κ_max) (u : TauCeti.W1p0 volume Ω 2) :
    κ_min * ‖TauCeti.W1p.gradient u.1‖ ^ 2 ≤ weightedDirichletForm Ω κ u u := by
  refine le_trans ?_ (weightedDirichletForm_apply Ω κ u u).symm.le
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u.1, ← integral_const_mul]
  refine integral_mono_ae
    (((Lp.memLp (TauCeti.W1p.gradient u.1)).norm.integrable_sq).const_mul κ_min)
    (integrable_weightedDirichletForm_integrand Ω κ u u) ?_
  filter_upwards [hκ.ae_mem_Icc] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)

end WeightedDirichletBounds

/-- Nonnegativity of the diagonal `weightedDirichletForm Ω κ u u`. -/
theorem weightedDirichletForm_self_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [h : IsUniformlyEllipticOn Ω κ]
    (u : TauCeti.W1p0 volume Ω 2) : 0 ≤ weightedDirichletForm Ω κ u u :=
  h.exists_permeability_bounds.elim fun _ h1 ↦ h1.elim fun _ hκ ↦
    (mul_nonneg hκ.min_nonneg (sq_nonneg _)).trans
      (mul_norm_gradient_sq_le_weightedDirichletForm_self hκ u)

/-- Geometric slab-boundedness condition on `Ω ⊆ ℝ^{d+1}`, asserting that all points of `Ω` have
`i`-th coordinate trapped in `[a, b]` (`a ≤ b`). -/
class IsSlabBoundedDomain (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))) : Prop where
  /-- Existence of a coordinate direction `i` and slab endpoints `a ≤ b` containing `Ω`. -/
  exists_slab :
    ∃ (i : Fin (d + 1)) (a b : ℝ),
      a ≤ b ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b

@[simp, grind =]
theorem isSlabBoundedDomain_iff {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} :
    IsSlabBoundedDomain Ω ↔
      ∃ (i : Fin (d + 1)) (a b : ℝ),
        a ≤ b ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b :=
  ⟨fun h ↦ h.exists_slab, fun h ↦ ⟨h⟩⟩

/-- Any open subdomain `S ⊆ Ω` of a slab-bounded domain is slab-bounded. -/
theorem IsSlabBoundedDomain.mono_domain {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    [hΩ : IsSlabBoundedDomain Ω] : IsSlabBoundedDomain S := by
  obtain ⟨i, a, b, hab, hslab⟩ := hΩ.exists_slab
  exact ⟨⟨i, a, b, hab, fun x hx ↦ hslab x (hS hx)⟩⟩

/-- Graph-norm Poincaré inequality on `H¹₀(Ω)` for a domain contained in a slab of width `b - a`. -/
theorem norm_sq_le_one_add_sq_mul_norm_gradient_sq_of_subset_slab
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {i : Fin (d + 1)} {a b : ℝ} (hab : a ≤ b)
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b)
    (u : TauCeti.W1p0 volume Ω 2) :
    ‖u‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
  have hpoinc : ‖TauCeti.W1p.value u.1‖ ≤ (b - a) * ‖TauCeti.W1p.gradient u.1‖ :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hΩ u.2
  have hval_sq : ‖TauCeti.W1p.value u.1‖ ^ 2 ≤ ((b - a) * ‖TauCeti.W1p.gradient u.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hpoinc 2
  have hnorm : ‖u‖ ^ 2 = ‖TauCeti.W1p.value u.1‖ ^ 2 + ‖TauCeti.W1p.gradient u.1‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.1
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  nlinarith

/-- Quantitative Poincaré coercivity of `weightedDirichletForm Ω κ` on a slab-bounded domain:
`(κ_min / (1 + (b - a) ^ 2)) * ‖u‖ ^ 2 ≤ weightedDirichletForm Ω κ u u`. -/
theorem div_mul_norm_sq_le_weightedDirichletForm_self_of_subset_slab
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {i : Fin (d + 1)} {a b : ℝ} (hab : a ≤ b)
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b)
    {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} [IsUniformlyEllipticOn Ω κ] {κ_min κ_max : ℝ}
    (hκ : IsPermeabilityField Ω κ κ_min κ_max) (u : TauCeti.W1p0 volume Ω 2) :
    (κ_min / (1 + (b - a) ^ 2)) * ‖u‖ ^ 2 ≤ weightedDirichletForm Ω κ u u := by
  have hpos : 0 < 1 + (b - a) ^ 2 := by positivity
  calc (κ_min / (1 + (b - a) ^ 2)) * ‖u‖ ^ 2
      ≤ (κ_min / (1 + (b - a) ^ 2)) * ((1 + (b - a) ^ 2) * ‖TauCeti.W1p.gradient u.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (norm_sq_le_one_add_sq_mul_norm_gradient_sq_of_subset_slab hab hΩ u)
          (div_nonneg hκ.min_nonneg hpos.le)
    _ = κ_min * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by field_simp
    _ ≤ weightedDirichletForm Ω κ u u := mul_norm_gradient_sq_le_weightedDirichletForm_self hκ u

/-- **Lax--Milgram Coercivity of the Weighted Dirichlet Form** on any slab-bounded domain `Ω` with
uniformly elliptic permeability `κ`. -/
theorem isCoercive_weightedDirichletForm (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [hΩ : IsSlabBoundedDomain Ω]
    [hκ : IsUniformlyEllipticOn Ω κ] :
    IsCoercive (weightedDirichletForm Ω κ) := by
  obtain ⟨i, a, b, hab, hslab⟩ := hΩ.exists_slab
  obtain ⟨κ_min, _, hfield⟩ := hκ.exists_permeability_bounds
  exact ⟨κ_min / (1 + (b - a) ^ 2), div_pos hfield.min_pos (by positivity), fun u ↦ by
    simpa only [sq, mul_assoc] using
      div_mul_norm_sq_le_weightedDirichletForm_self_of_subset_slab hab hslab hfield u⟩

end WeightedDirichlet

end Papers.arxiv_2110_13248
