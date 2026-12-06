module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, Christina Jones, Jillian
   Reale, Svetlana Tlupova, "A Novel Regularization for Higher Accuracy in the Solution of 3D
   Stokes Flow", arXiv:2108.13330v2, https://arxiv.org/abs/2108.13330v2, DOI:
   https://doi.org/10.2140/involve.2022.15.515. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.StokesBoundaryIntegral.TangentAlignedChart
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2108_13330.SmoothingKernels

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 4 Benchmark Test Surfaces and Regular Domain Geometry

This module formalizes the three implicit benchmark surfaces used in the numerical boundary
integral experiments of Section 4 of J. Thomas Beale, Christina Jones, Jillian Reale, and
Svetlana Tlupova, *"A Novel Regularization for Higher Accuracy in the Solution of 3D Stokes Flow"*
(`Higher_regularization_revised.tex`):

1. **Unit sphere**: $\phi(x_1, x_2, x_3) = x_1^2 + x_2^2 + x_3^2 - 1$.
2. **Ellipsoid**: $\phi(x_1, x_2, x_3) = x_1^2 / a^2 + x_2^2 / b^2 + x_3^2 / c^2 - 1$,
   specialized to the benchmark semi-axes $(a, b, c) = (1, 0.6, 0.4)$.
3. **Four-atom molecular surface**:
   $\phi(\mathbf{x}) = \sum_{k=1}^4 \exp(-\|\mathbf{x} - \mathbf{x}_k\|^2 / r^2) - c$ with regular
   tetrahedral centers $\mathbf{x}_1 = (\sqrt{3}/3, 0, -\sqrt{6}/12)$,
   $\mathbf{x}_{2,3} = (-\sqrt{3}/6, \pm 0.5, -\sqrt{6}/12)$,
   $\mathbf{x}_4 = (0, 0, \sqrt{6}/4)$, radius $r = 0.5$, and threshold $c = 0.6$.

For each surface we prove $C^\infty$ smoothness of the defining function, compute its explicit
Euclidean gradient, prove nonvanishing of the gradient along the zero level set, verify
nonemptiness and boundedness of the interior domain, establish
`TauCeti.PDE.IsBoundedCkHolderDomain k 0` regularity for all $k \ge 1$, compute the outward unit
normal via `TauCeti.PDE.domainOutwardUnitNormal_sublevel`, and verify continuity of the regularized
surface stresslet kernel on each boundary.

## Main declarations

- `Papers.«arxiv-2108.13330».unitSphereLevelSet`,
  `Papers.«arxiv-2108.13330».unitSphereDomain`,
  `Papers.«arxiv-2108.13330».contDiff_unitSphereLevelSet`,
  `Papers.«arxiv-2108.13330».gradient_unitSphereLevelSet`,
  `Papers.«arxiv-2108.13330».gradient_unitSphereLevelSet_ne_zero`,
  `Papers.«arxiv-2108.13330».isBoundedCkHolderDomain_unitSphereDomain`,
  `Papers.«arxiv-2108.13330».domainOutwardUnitNormal_unitSphereDomain`: unit sphere defining
  function, interior domain, gradient, $C^{k,0}$ domain regularity, and outward unit normal.
- `Papers.«arxiv-2108.13330».ellipsoidLevelSet`,
  `Papers.«arxiv-2108.13330».ellipsoidDomain`,
  `Papers.«arxiv-2108.13330».standardEllipsoidLevelSet`,
  `Papers.«arxiv-2108.13330».standardEllipsoidDomain`,
  `Papers.«arxiv-2108.13330».contDiff_ellipsoidLevelSet`,
  `Papers.«arxiv-2108.13330».gradient_ellipsoidLevelSet`,
  `Papers.«arxiv-2108.13330».gradient_ellipsoidLevelSet_ne_zero`,
  `Papers.«arxiv-2108.13330».ellipsoidDomain_subset_ball`,
  `Papers.«arxiv-2108.13330».isBoundedCkHolderDomain_ellipsoidDomain`,
  `Papers.«arxiv-2108.13330».domainOutwardUnitNormal_ellipsoidDomain`,
  `Papers.«arxiv-2108.13330».isBoundedCkHolderDomain_standardEllipsoidDomain`,
  `Papers.«arxiv-2108.13330».domainOutwardUnitNormal_standardEllipsoidDomain`: general and
  benchmark ellipsoid defining functions, interior domains, gradients, boundedness, $C^{k,0}$
  domain regularity, and outward unit normals.
- `Papers.«arxiv-2108.13330».moleculeCenter`,
  `Papers.«arxiv-2108.13330».moleculeLevelSet`,
  `Papers.«arxiv-2108.13330».moleculeDomain`,
  `Papers.«arxiv-2108.13330».norm_sq_moleculeCenter`,
  `Papers.«arxiv-2108.13330».norm_sq_moleculeCenter_sub_ne`,
  `Papers.«arxiv-2108.13330».contDiff_moleculeLevelSet`,
  `Papers.«arxiv-2108.13330».gradient_moleculeLevelSet`,
  `Papers.«arxiv-2108.13330».gradient_moleculeLevelSet_ne_zero`,
  `Papers.«arxiv-2108.13330».moleculeDomain_subset_ball`,
  `Papers.«arxiv-2108.13330».isBoundedCkHolderDomain_moleculeDomain`,
  `Papers.«arxiv-2108.13330».domainOutwardUnitNormal_moleculeDomain`: tetrahedral atom centers,
  four-atom Gaussian level-set function, bounded molecular interior, gradient, critical-point
  exclusion, $C^{k,0}$ domain regularity, and outward unit normal.

## Source correspondence

* `Higher_regularization_revised.tex`:
  - Section 4 (Eq. (16a), unit sphere):
    `Papers.«arxiv-2108.13330».unitSphereLevelSet`,
    `Papers.«arxiv-2108.13330».unitSphereLevelSet_eq_sum_sq`,
    `Papers.«arxiv-2108.13330».unitSphereDomain`,
    `Papers.«arxiv-2108.13330».contDiff_unitSphereLevelSet`,
    `Papers.«arxiv-2108.13330».gradient_unitSphereLevelSet`,
    `Papers.«arxiv-2108.13330».gradient_unitSphereLevelSet_ne_zero`,
    `Papers.«arxiv-2108.13330».isBoundedCkHolderDomain_unitSphereDomain`,
    `Papers.«arxiv-2108.13330».domainOutwardUnitNormal_unitSphereDomain`.
  - Section 4 (Eq. (16b), ellipsoid):
    `Papers.«arxiv-2108.13330».ellipsoidLevelSet`,
    `Papers.«arxiv-2108.13330».ellipsoidDomain`,
    `Papers.«arxiv-2108.13330».standardEllipsoidLevelSet`,
    `Papers.«arxiv-2108.13330».standardEllipsoidDomain`,
    `Papers.«arxiv-2108.13330».contDiff_ellipsoidLevelSet`,
    `Papers.«arxiv-2108.13330».gradient_ellipsoidLevelSet`,
    `Papers.«arxiv-2108.13330».gradient_ellipsoidLevelSet_ne_zero`,
    `Papers.«arxiv-2108.13330».ellipsoidDomain_subset_ball`,
    `Papers.«arxiv-2108.13330».isBoundedCkHolderDomain_ellipsoidDomain`,
    `Papers.«arxiv-2108.13330».domainOutwardUnitNormal_ellipsoidDomain`,
    `Papers.«arxiv-2108.13330».isBoundedCkHolderDomain_standardEllipsoidDomain`,
    `Papers.«arxiv-2108.13330».domainOutwardUnitNormal_standardEllipsoidDomain`.
  - Section 4 (Eq. (16c), four-atom molecular surface):
    `Papers.«arxiv-2108.13330».moleculeCenter`,
    `Papers.«arxiv-2108.13330».moleculeLevelSet`,
    `Papers.«arxiv-2108.13330».moleculeDomain`,
    `Papers.«arxiv-2108.13330».norm_sq_moleculeCenter`,
    `Papers.«arxiv-2108.13330».norm_sq_moleculeCenter_sub_ne`,
    `Papers.«arxiv-2108.13330».contDiff_moleculeLevelSet`,
    `Papers.«arxiv-2108.13330».gradient_moleculeLevelSet`,
    `Papers.«arxiv-2108.13330».gradient_moleculeLevelSet_ne_zero`,
    `Papers.«arxiv-2108.13330».moleculeDomain_subset_ball`,
    `Papers.«arxiv-2108.13330».isBoundedCkHolderDomain_moleculeDomain`,
    `Papers.«arxiv-2108.13330».domainOutwardUnitNormal_moleculeDomain`.

-/

public section

noncomputable section

open InnerProductSpace Metric Set
open scoped ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2108_13330

/-! ### Private Euclidean Coordinate Helpers -/

private lemma norm_sq_euclidean3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_euclidean3 (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma hasFDerivAt_coord3 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt

/-! ### Section 1: Unit Sphere (Section 4, Eq. (16a)) -/

/-- Level-set defining function `φ(x) = ‖x‖ ^ 2 - 1` for the unit sphere in `ℝ³`. -/
def unitSphereLevelSet (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x‖ ^ 2 - 1

/-- Defining formula for `unitSphereLevelSet`. -/
theorem unitSphereLevelSet_def (x : EuclideanSpace ℝ (Fin 3)) :
    unitSphereLevelSet x = ‖x‖ ^ 2 - 1 := (rfl)

@[simp, grind =]
theorem unitSphereLevelSet_zero : unitSphereLevelSet 0 = -1 := by
  simp [unitSphereLevelSet_def]

/-- Cartesian coordinate expansion `unitSphereLevelSet x = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 - 1`. -/
theorem unitSphereLevelSet_eq_sum_sq (x : EuclideanSpace ℝ (Fin 3)) :
    unitSphereLevelSet x = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 - 1 := by
  rw [unitSphereLevelSet_def, norm_sq_euclidean3]

/-- Open unit ball `{x ∈ ℝ³ | unitSphereLevelSet x < 0}` bounded by the unit sphere. -/
def unitSphereDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | unitSphereLevelSet x < 0}

/-- Membership characterization `x ∈ unitSphereDomain ↔ ‖x‖ < 1`. -/
@[simp, grind =]
theorem mem_unitSphereDomain_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitSphereDomain ↔ ‖x‖ < 1 := by
  change ‖x‖ ^ 2 - 1 < 0 ↔ ‖x‖ < 1
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    nlinarith [norm_nonneg x]

/-- `unitSphereDomain` coincides with `Metric.ball 0 1`. -/
theorem unitSphereDomain_eq_ball : unitSphereDomain = Metric.ball 0 1 := by
  ext x
  simp

/-- `unitSphereLevelSet` is infinitely differentiable (`C^∞`) on `ℝ³`. -/
theorem contDiff_unitSphereLevelSet : ContDiff ℝ ∞ unitSphereLevelSet :=
  (contDiff_id.norm_sq ℝ).sub contDiff_const

/-- Explicit Euclidean gradient `∇ unitSphereLevelSet x = (2 : ℝ) • x`. -/
theorem gradient_unitSphereLevelSet (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ unitSphereLevelSet x = (2 : ℝ) • x := by
  have hfn :
      unitSphereLevelSet = fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + (-1) := by
    ext y
    rw [unitSphereLevelSet_def]
    ring
  rw [hfn, TauCeti.gradient_mul_norm_sq_add]

/-- `∇ unitSphereLevelSet x` is nonzero at every point of the zero level set. -/
theorem gradient_unitSphereLevelSet_ne_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hx : unitSphereLevelSet x = 0) : ∇ unitSphereLevelSet x ≠ 0 := by
  rw [gradient_unitSphereLevelSet]
  have hx_ne : x ≠ 0 := by
    intro h0
    subst h0
    simp at hx
  exact smul_ne_zero two_ne_zero hx_ne

/-- Topological frontier of `unitSphereDomain` is `{x | unitSphereLevelSet x = 0}`. -/
theorem frontier_unitSphereDomain :
    frontier unitSphereDomain = {x | unitSphereLevelSet x = 0} :=
  TauCeti.PDE.frontier_sublevel_eq (contDiff_unitSphereLevelSet.of_le (by simp))
    fun _ hz ↦ gradient_unitSphereLevelSet_ne_zero hz

/-- The unit sphere domain is a bounded `C^{k,0}` domain for every `k ≥ 1`. -/
theorem isBoundedCkHolderDomain_unitSphereDomain (k : ℕ) (hk : 1 ≤ k) :
    TauCeti.PDE.IsBoundedCkHolderDomain k 0 unitSphereDomain := by
  have hbdd : Bornology.IsBounded unitSphereDomain :=
    unitSphereDomain_eq_ball ▸ Metric.isBounded_ball
  exact TauCeti.PDE.isBoundedCkHolderDomain_sublevel (by decide : 2 ≤ 3) hk
    (contDiff_unitSphereLevelSet.of_le (by simp))
    ⟨0, by simp⟩
    hbdd
    fun _ hz ↦ gradient_unitSphereLevelSet_ne_zero hz

/-- At every point `x ∈ frontier unitSphereDomain`, the outward unit normal equals `x`. -/
theorem domainOutwardUnitNormal_unitSphereDomain {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier unitSphereDomain) :
    TauCeti.PDE.domainOutwardUnitNormal unitSphereDomain x = x := by
  have hx0 : unitSphereLevelSet x = 0 := by
    rwa [frontier_unitSphereDomain] at hx
  have hnorm_sq : ‖x‖ ^ 2 = 1 := by
    rw [unitSphereLevelSet_def] at hx0
    linarith
  have hnorm : ‖x‖ = 1 := by
    nlinarith [norm_nonneg x]
  rw [unitSphereDomain,
    TauCeti.PDE.domainOutwardUnitNormal_sublevel (by decide : 2 ≤ 3)
      (contDiff_unitSphereLevelSet.of_le (by simp))
      (fun _ hz ↦ gradient_unitSphereLevelSet_ne_zero hz) hx0,
    gradient_unitSphereLevelSet, norm_smul, Real.norm_of_nonneg zero_le_two, hnorm, mul_one,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-! ### Section 2: Ellipsoid (Section 4, Eq. (16b)) -/

/-- Level-set defining function `φ(x) = (x₁ / a) ^ 2 + (x₂ / b) ^ 2 + (x₃ / c) ^ 2 - 1`
for an axis-aligned ellipsoid in `ℝ³` with semi-axes `a, b, c`. -/
def ellipsoidLevelSet (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x.ofLp 0 / a) ^ 2 + (x.ofLp 1 / b) ^ 2 + (x.ofLp 2 / c) ^ 2 - 1

/-- Defining formula for `ellipsoidLevelSet`. -/
theorem ellipsoidLevelSet_def (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidLevelSet a b c x =
      (x.ofLp 0 / a) ^ 2 + (x.ofLp 1 / b) ^ 2 + (x.ofLp 2 / c) ^ 2 - 1 := (rfl)

/-- Quotient-of-squares form `x₁ ^ 2 / a ^ 2 + x₂ ^ 2 / b ^ 2 + x₃ ^ 2 / c ^ 2 - 1`. -/
theorem ellipsoidLevelSet_eq_div_sq (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidLevelSet a b c x =
      x.ofLp 0 ^ 2 / a ^ 2 + x.ofLp 1 ^ 2 / b ^ 2 + x.ofLp 2 ^ 2 / c ^ 2 - 1 := by
  simp only [ellipsoidLevelSet_def, div_pow]

@[simp, grind =]
theorem ellipsoidLevelSet_zero (a b c : ℝ) : ellipsoidLevelSet a b c 0 = -1 := by
  simp [ellipsoidLevelSet_def]

/-- Open ellipsoid interior `{x ∈ ℝ³ | ellipsoidLevelSet a b c x < 0}`. -/
def ellipsoidDomain (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ellipsoidLevelSet a b c x < 0}

/-- Defining formula for `ellipsoidDomain`. -/
theorem ellipsoidDomain_def (a b c : ℝ) :
    ellipsoidDomain a b c = {x | ellipsoidLevelSet a b c x < 0} := (rfl)

/-- Benchmark ellipsoid level-set function with `a = 1`, `b = 0.6 = 3 / 5`, `c = 0.4 = 2 / 5`. -/
def standardEllipsoidLevelSet : EuclideanSpace ℝ (Fin 3) → ℝ :=
  ellipsoidLevelSet 1 (3 / 5) (2 / 5)

/-- Benchmark ellipsoid domain with semi-axes `a = 1`, `b = 3 / 5`, `c = 2 / 5`. -/
def standardEllipsoidDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  ellipsoidDomain 1 (3 / 5) (2 / 5)

/-- Defining formula for `standardEllipsoidDomain`. -/
theorem standardEllipsoidDomain_def :
    standardEllipsoidDomain = {x | ellipsoidLevelSet 1 (3 / 5) (2 / 5) x < 0} := (rfl)

/-- `ellipsoidLevelSet a b c` is infinitely differentiable (`C^∞`) on `ℝ³`. -/
theorem contDiff_ellipsoidLevelSet (a b c : ℝ) : ContDiff ℝ ∞ (ellipsoidLevelSet a b c) := by
  unfold ellipsoidLevelSet
  have h0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((((h0.div_const a).pow 2).add ((h1.div_const b).pow 2)).add
    ((h2.div_const c).pow 2)).sub contDiff_const

/-- Explicit Euclidean gradient of `ellipsoidLevelSet a b c` at `x`:
`∇ φ(x) = (2 x₁ / a², 2 x₂ / b², 2 x₃ / c²)`. -/
theorem gradient_ellipsoidLevelSet (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (ellipsoidLevelSet a b c) x =
      WithLp.toLp 2 ![2 * x.ofLp 0 / a ^ 2, 2 * x.ofLp 1 / b ^ 2, 2 * x.ofLp 2 / c ^ 2] := by
  set g : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![2 * x.ofLp 0 / a ^ 2, 2 * x.ofLp 1 / b ^ 2, 2 * x.ofLp 2 / c ^ 2]
  have hterm : ∀ (i : Fin 3) (r : ℝ),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y.ofLp i / r) ^ 2)
        ((2 * (x.ofLp i / r)) •
          (r⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) x := by
    intro i r
    have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp i / r)
        (r⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
      simpa only [div_eq_mul_inv] using (hasFDerivAt_coord3 i x).mul_const r⁻¹
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y.ofLp i / r) * (y.ofLp i / r))
        ((x.ofLp i / r) • (r⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
          (x.ofLp i / r) • (r⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))
        x :=
      hdiv.mul hdiv
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y.ofLp i / r) ^ 2)
        ((x.ofLp i / r) • (r⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
          (x.ofLp i / r) • (r⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))
        x := by
      simpa only [pow_two] using hmul
    refine hsq.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (ellipsoidLevelSet a b c)
      (((2 * (x.ofLp 0 / a)) •
          (a⁻¹ • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
        (2 * (x.ofLp 1 / b)) •
          (b⁻¹ • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) +
        (2 * (x.ofLp 2 / c)) •
          (c⁻¹ • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) x :=
    (((hterm 0 a).add (hterm 1 b)).add (hterm 2 c)).sub_const 1
  have hdual :
      ((2 * (x.ofLp 0 / a)) •
          (a⁻¹ • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
        (2 * (x.ofLp 1 / b)) •
          (b⁻¹ • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) +
        (2 * (x.ofLp 2 / c)) •
          (c⁻¹ • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) =
      toDual ℝ (EuclideanSpace ℝ (Fin 3)) g := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      toDual_apply_apply, inner_euclidean3, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    change 2 * (x.ofLp 0 / a) * (a⁻¹ * v.ofLp 0) + 2 * (x.ofLp 1 / b) * (b⁻¹ * v.ofLp 1) +
        2 * (x.ofLp 2 / c) * (c⁻¹ * v.ofLp 2) =
      2 * x.ofLp 0 / a ^ 2 * v.ofLp 0 + 2 * x.ofLp 1 / b ^ 2 * v.ofLp 1 +
        2 * x.ofLp 2 / c ^ 2 * v.ofLp 2
    ring
  rw [hdual] at hsum
  rw [hsum.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]

/-- For positive semi-axes `a, b, c > 0`, `∇ (ellipsoidLevelSet a b c) x ≠ 0` along `{φ = 0}`. -/
theorem gradient_ellipsoidLevelSet_ne_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ellipsoidLevelSet a b c x = 0) :
    ∇ (ellipsoidLevelSet a b c) x ≠ 0 := by
  intro hgrad
  rw [gradient_ellipsoidLevelSet] at hgrad
  have h0 : x.ofLp 0 = 0 := by
    have hc0 : 2 * x.ofLp 0 / a ^ 2 = 0 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hgrad
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hc0).resolve_right
      (pow_ne_zero 2 ha.ne'))).resolve_left two_ne_zero
  have h1 : x.ofLp 1 = 0 := by
    have hc1 : 2 * x.ofLp 1 / b ^ 2 = 0 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hgrad
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hc1).resolve_right
      (pow_ne_zero 2 hb.ne'))).resolve_left two_ne_zero
  have h2 : x.ofLp 2 = 0 := by
    have hc2 : 2 * x.ofLp 2 / c ^ 2 = 0 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hgrad
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hc2).resolve_right
      (pow_ne_zero 2 hc.ne'))).resolve_left two_ne_zero
  rw [ellipsoidLevelSet_def, h0, h1, h2] at hx
  norm_num at hx

/-- The origin belongs to `ellipsoidDomain a b c` for all `a, b, c`. -/
theorem zero_mem_ellipsoidDomain (a b c : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ ellipsoidDomain a b c := by
  change ellipsoidLevelSet a b c 0 < 0
  simp

/-- `ellipsoidDomain a b c` is nonempty. -/
theorem nonempty_ellipsoidDomain (a b c : ℝ) : (ellipsoidDomain a b c).Nonempty :=
  ⟨0, zero_mem_ellipsoidDomain a b c⟩

/-- For `a, b, c > 0`, `ellipsoidDomain a b c` is contained in
`Metric.ball 0 (max a (max b c) + 1)`. -/
theorem ellipsoidDomain_subset_ball {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ellipsoidDomain a b c ⊆ Metric.ball 0 (max a (max b c) + 1) := by
  intro x hx
  change ellipsoidLevelSet a b c x < 0 at hx
  rw [ellipsoidLevelSet_eq_div_sq] at hx
  set R : ℝ := max a (max b c)
  have hR_pos : 0 < R := lt_of_lt_of_le ha (le_max_left a (max b c))
  have haR : a ≤ R := le_max_left a (max b c)
  have hbR : b ≤ R := le_trans (le_max_left b c) (le_max_right a (max b c))
  have hcR : c ≤ R := le_trans (le_max_right b c) (le_max_right a (max b c))
  have h0 : x.ofLp 0 ^ 2 / R ^ 2 ≤ x.ofLp 0 ^ 2 / a ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha)
      ((sq_le_sq₀ ha.le hR_pos.le).mpr haR)
  have h1 : x.ofLp 1 ^ 2 / R ^ 2 ≤ x.ofLp 1 ^ 2 / b ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb)
      ((sq_le_sq₀ hb.le hR_pos.le).mpr hbR)
  have h2 : x.ofLp 2 ^ 2 / R ^ 2 ≤ x.ofLp 2 ^ 2 / c ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hc)
      ((sq_le_sq₀ hc.le hR_pos.le).mpr hcR)
  have hsum_div : (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2) / R ^ 2 < 1 := by
    rw [add_div, add_div]
    linarith
  have hnorm_sq : ‖x‖ ^ 2 < R ^ 2 := by
    rw [norm_sq_euclidean3]
    exact (div_lt_one (sq_pos_of_pos hR_pos)).mp hsum_div
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg x]

/-- For `a, b, c > 0`, `ellipsoidDomain a b c` is bounded. -/
theorem isBounded_ellipsoidDomain {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Bornology.IsBounded (ellipsoidDomain a b c) :=
  Metric.isBounded_ball.subset (ellipsoidDomain_subset_ball ha hb hc)

/-- For `a, b, c > 0`, `ellipsoidDomain a b c` is a bounded `C^{k,0}` domain for all `k ≥ 1`. -/
theorem isBoundedCkHolderDomain_ellipsoidDomain {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (k : ℕ) (hk : 1 ≤ k) :
    TauCeti.PDE.IsBoundedCkHolderDomain k 0 (ellipsoidDomain a b c) :=
  TauCeti.PDE.isBoundedCkHolderDomain_sublevel (by decide : 2 ≤ 3) hk
    ((contDiff_ellipsoidLevelSet a b c).of_le (by simp))
    (nonempty_ellipsoidDomain a b c)
    (isBounded_ellipsoidDomain ha hb hc)
    fun _ hz ↦ gradient_ellipsoidLevelSet_ne_zero ha hb hc hz

/-- Outward unit normal on `frontier (ellipsoidDomain a b c)` for `a, b, c > 0`. -/
theorem domainOutwardUnitNormal_ellipsoidDomain {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ frontier (ellipsoidDomain a b c)) :
    TauCeti.PDE.domainOutwardUnitNormal (ellipsoidDomain a b c) x =
      ‖∇ (ellipsoidLevelSet a b c) x‖⁻¹ • ∇ (ellipsoidLevelSet a b c) x := by
  have hfr : frontier (ellipsoidDomain a b c) = {z | ellipsoidLevelSet a b c z = 0} :=
    TauCeti.PDE.frontier_sublevel_eq ((contDiff_ellipsoidLevelSet a b c).of_le (by simp))
      fun _ hz ↦ gradient_ellipsoidLevelSet_ne_zero ha hb hc hz
  have hx0 : ellipsoidLevelSet a b c x = 0 := by
    rwa [hfr] at hx
  exact TauCeti.PDE.domainOutwardUnitNormal_sublevel (by decide : 2 ≤ 3)
    ((contDiff_ellipsoidLevelSet a b c).of_le (by simp))
    (fun _ hz ↦ gradient_ellipsoidLevelSet_ne_zero ha hb hc hz) hx0

/-- The benchmark ellipsoid `(a, b, c) = (1, 3/5, 2/5)` is a bounded `C^{k,0}` domain
for `k ≥ 1`. -/
theorem isBoundedCkHolderDomain_standardEllipsoidDomain (k : ℕ) (hk : 1 ≤ k) :
    TauCeti.PDE.IsBoundedCkHolderDomain k 0 standardEllipsoidDomain :=
  isBoundedCkHolderDomain_ellipsoidDomain one_pos (by norm_num) (by norm_num) k hk

/-- Outward unit normal formula on `frontier standardEllipsoidDomain`. -/
theorem domainOutwardUnitNormal_standardEllipsoidDomain {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier standardEllipsoidDomain) :
    TauCeti.PDE.domainOutwardUnitNormal standardEllipsoidDomain x =
      ‖∇ standardEllipsoidLevelSet x‖⁻¹ • ∇ standardEllipsoidLevelSet x :=
  domainOutwardUnitNormal_ellipsoidDomain one_pos (by norm_num) (by norm_num) hx

/-! ### Section 3: Four-Atom Molecular Surface (Section 4, Eq. (16c)) -/

/-- The four regular tetrahedral atomic centers in `ℝ³`:
- `0 ↦ (√3 / 3, 0, -√6 / 12)`,
- `1 ↦ (-√3 / 6, 1 / 2, -√6 / 12)`,
- `2 ↦ (-√3 / 6, -1 / 2, -√6 / 12)`,
- `3 ↦ (0, 0, √6 / 4)`. -/
def moleculeCenter (j : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  match j with
  | 0 => WithLp.toLp 2 ![Real.sqrt 3 / 3, 0, -Real.sqrt 6 / 12]
  | 1 => WithLp.toLp 2 ![-Real.sqrt 3 / 6, 1 / 2, -Real.sqrt 6 / 12]
  | 2 => WithLp.toLp 2 ![-Real.sqrt 3 / 6, -(1 / 2), -Real.sqrt 6 / 12]
  | 3 => WithLp.toLp 2 ![0, 0, Real.sqrt 6 / 4]

/-- Every tetrahedral center `moleculeCenter j` lies at squared distance `3 / 8` from the origin. -/
theorem norm_sq_moleculeCenter (j : Fin 4) : ‖moleculeCenter j‖ ^ 2 = 3 / 8 := by
  fin_cases j <;>
    simp only [moleculeCenter, norm_sq_euclidean3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring_nf <;>
    simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] <;>
    norm_num

/-- Any two distinct tetrahedral centers `moleculeCenter i` and `moleculeCenter j` (`i ≠ j`)
have unit Euclidean distance `‖moleculeCenter i - moleculeCenter j‖ ^ 2 = 1`. -/
theorem norm_sq_moleculeCenter_sub_ne {i j : Fin 4} (hij : i ≠ j) :
    ‖moleculeCenter i - moleculeCenter j‖ ^ 2 = 1 := by
  fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim |
    (simp only [moleculeCenter, norm_sq_euclidean3, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons];
     ring_nf;
     first | done |
       (simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)];
        norm_num))

/-- Four-atom Gaussian molecular level-set function with `r = 0.5 = 1 / 2` and `c = 0.6 = 3 / 5`:
`φ(x) = ∑ j : Fin 4, exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2) ^ 2) - 3 / 5`. -/
def moleculeLevelSet (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ j : Fin 4, Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2)) - (3 / 5 : ℝ)

/-- Defining formula for `moleculeLevelSet`. -/
theorem moleculeLevelSet_def (x : EuclideanSpace ℝ (Fin 3)) :
    moleculeLevelSet x =
      (∑ j : Fin 4, Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2)) - (3 / 5 : ℝ) :=
  (rfl)

/-- Bounded molecular interior `{x ∈ ℝ³ | 0 < moleculeLevelSet x}` enclosed by the surface
`{x ∈ ℝ³ | moleculeLevelSet x = 0}`. -/
def moleculeDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < moleculeLevelSet x}

/-- Defining formula for `moleculeDomain`. -/
theorem moleculeDomain_def : moleculeDomain = {x | 0 < moleculeLevelSet x} := (rfl)

/-- `moleculeDomain` is the sublevel set `{x | (-moleculeLevelSet x) < 0}`. -/
theorem moleculeDomain_eq_sublevel_neg :
    moleculeDomain = {x | -moleculeLevelSet x < 0} := by
  ext x
  change 0 < moleculeLevelSet x ↔ -moleculeLevelSet x < 0
  exact neg_lt_zero.symm

/-- `moleculeLevelSet` is infinitely differentiable (`C^∞`) on `ℝ³`. -/
theorem contDiff_moleculeLevelSet : ContDiff ℝ ∞ moleculeLevelSet := by
  unfold moleculeLevelSet
  refine (ContDiff.sum fun j _ ↦ ?_).sub contDiff_const
  have hsub : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - moleculeCenter j) :=
    contDiff_id.sub contDiff_const
  exact (((hsub.norm_sq ℝ).neg).div_const ((1 / 2 : ℝ) ^ 2)).exp

/-- Explicit Euclidean gradient of `moleculeLevelSet`:
`∇ φ(x) = ∑ j : Fin 4, (-8 * exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2) ^ 2)) •
(x - moleculeCenter j)`. -/
theorem gradient_moleculeLevelSet (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ moleculeLevelSet x =
      ∑ j : Fin 4,
        (-8 * Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2)) •
          (x - moleculeCenter j) := by
  have hterm : ∀ j : Fin 4,
      HasGradientAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          Real.exp (-‖y - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2))
        ((-8 * Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2)) •
          (x - moleculeCenter j)) x := by
    intro j
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / (1 / 2 : ℝ) ^ 2))
        (-4 * Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2))
        (‖x - moleculeCenter j‖ ^ 2) := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / (1 / 2 : ℝ) ^ 2) (-4)
          (‖x - moleculeCenter j‖ ^ 2) := by
        simpa using ((hasDerivAt_id (‖x - moleculeCenter j‖ ^ 2)).neg.div_const
          ((1 / 2 : ℝ) ^ 2)).congr_deriv (by norm_num : -(1 : ℝ) / (1 / 2 : ℝ) ^ 2 = -4)
      exact hlin.exp.congr_deriv (by ring)
    have hcomp := hd.comp_hasGradientAt (g := fun y ↦ ‖y - moleculeCenter j‖ ^ 2)
      (TauCeti.hasGradientAt_norm_sq_sub (moleculeCenter j) x)
    convert hcomp using 1
    · rfl
    · rw [smul_smul]
      congr 1
      ring
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ∑ j : Fin 4, Real.exp (-‖y - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2))
      (toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (∑ j : Fin 4,
          (-8 * Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2)) •
            (x - moleculeCenter j))) x := by
    have hs := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ (hterm j).hasFDerivAt
    have hfn :
        (∑ j : Fin 4, fun y : EuclideanSpace ℝ (Fin 3) ↦
          Real.exp (-‖y - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2)) =
        fun y : EuclideanSpace ℝ (Fin 3) ↦
          ∑ j : Fin 4, Real.exp (-‖y - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2) := by
      ext y
      simp
    rw [hfn, ← map_sum] at hs
    exact hs
  have hfull : HasGradientAt moleculeLevelSet
      (∑ j : Fin 4,
        (-8 * Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2)) •
          (x - moleculeCenter j)) x := by
    have hsub := (hsum.sub_const (3 / 5 : ℝ)).hasGradientAt
    rw [LinearIsometryEquiv.symm_apply_apply] at hsub
    exact hsub
  exact hfull.gradient

/-- Evaluation of `moleculeLevelSet` at the first atom center `moleculeCenter 0`. -/
theorem moleculeLevelSet_moleculeCenter_zero :
    moleculeLevelSet (moleculeCenter 0) = 2 / 5 + 3 * Real.exp (-4) := by
  rw [moleculeLevelSet_def, Fin.sum_univ_four]
  have h01 : ‖moleculeCenter 0 - moleculeCenter 1‖ ^ 2 = 1 :=
    norm_sq_moleculeCenter_sub_ne (by decide)
  have h02 : ‖moleculeCenter 0 - moleculeCenter 2‖ ^ 2 = 1 :=
    norm_sq_moleculeCenter_sub_ne (by decide)
  have h03 : ‖moleculeCenter 0 - moleculeCenter 3‖ ^ 2 = 1 :=
    norm_sq_moleculeCenter_sub_ne (by decide)
  rw [sub_self, norm_zero, h01, h02, h03]
  norm_num
  ring

/-- The first tetrahedral center `moleculeCenter 0` lies inside `moleculeDomain`. -/
theorem moleculeCenter_zero_mem_moleculeDomain :
    moleculeCenter 0 ∈ moleculeDomain := by
  change 0 < moleculeLevelSet (moleculeCenter 0)
  rw [moleculeLevelSet_moleculeCenter_zero]
  positivity

/-- `moleculeDomain` is nonempty. -/
theorem nonempty_moleculeDomain : moleculeDomain.Nonempty :=
  ⟨moleculeCenter 0, moleculeCenter_zero_mem_moleculeDomain⟩

/-- Every point of `moleculeDomain` lies inside the Euclidean ball `Metric.ball 0 3`. -/
theorem moleculeDomain_subset_ball : moleculeDomain ⊆ Metric.ball 0 3 := by
  intro x hx
  change 0 < moleculeLevelSet x at hx
  by_contra hnot
  rw [mem_ball_zero_iff, not_lt] at hnot
  have hterm : ∀ j : Fin 4,
      Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2) ≤ 1 / 17 := by
    intro j
    have hcj_sq : ‖moleculeCenter j‖ ^ 2 < 1 := by
      rw [norm_sq_moleculeCenter]
      norm_num
    have hcj : ‖moleculeCenter j‖ ≤ 1 := by
      nlinarith [norm_nonneg (moleculeCenter j)]
    have hdist : 2 ≤ ‖x - moleculeCenter j‖ := by
      have htri := norm_sub_norm_le x (moleculeCenter j)
      linarith
    have hexp_le : -‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2 ≤ -16 := by
      have hsq : 4 ≤ ‖x - moleculeCenter j‖ ^ 2 := by nlinarith
      have hquarter : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      rw [hquarter]
      linarith
    have h17 : (17 : ℝ) ≤ Real.exp 16 := by
      have h := Real.add_one_le_exp (16 : ℝ)
      linarith
    calc Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2)
        ≤ Real.exp (-16) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.exp 16)⁻¹ := Real.exp_neg 16
      _ ≤ 1 / 17 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) h17
  have hsum :
      (∑ j : Fin 4, Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2)) ≤ 4 / 17 := by
    rw [Fin.sum_univ_four]
    linarith [hterm 0, hterm 1, hterm 2, hterm 3]
  rw [moleculeLevelSet_def] at hx
  linarith

/-- `moleculeDomain` is bounded. -/
theorem isBounded_moleculeDomain : Bornology.IsBounded moleculeDomain :=
  Metric.isBounded_ball.subset moleculeDomain_subset_ball

private lemma convex_barycenter_variance_four (w : Fin 4 → ℝ) (hw_sum : ∑ j : Fin 4, w j = 1)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : ∑ j : Fin 4, w j • moleculeCenter j = x) :
    ∑ j : Fin 4, w j * ‖x - moleculeCenter j‖ ^ 2 = (1 - ∑ j : Fin 4, w j ^ 2) / 2 := by
  have hexp : ∀ j : Fin 4,
      ‖x - moleculeCenter j‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * ⟪x, moleculeCenter j⟫_ℝ + 3 / 8 := by
    intro j
    rw [norm_sub_sq_real, norm_sq_moleculeCenter]
  have hinner_sum : ∑ j : Fin 4, w j * ⟪x, moleculeCenter j⟫_ℝ = ‖x‖ ^ 2 := by
    have h1 : ⟪x, ∑ j : Fin 4, w j • moleculeCenter j⟫_ℝ = ‖x‖ ^ 2 := by
      rw [hx, real_inner_self_eq_norm_sq]
    rw [inner_sum] at h1
    simpa only [inner_smul_right] using h1
  have hL : ∑ j : Fin 4, w j * ‖x - moleculeCenter j‖ ^ 2 = 3 / 8 - ‖x‖ ^ 2 := by
    simp only [hexp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw_sum, one_mul]
    have h2 : ∑ j : Fin 4, w j * (2 * ⟪x, moleculeCenter j⟫_ℝ) = 2 * ‖x‖ ^ 2 := by
      have hfactor : ∀ j : Fin 4,
          w j * (2 * ⟪x, moleculeCenter j⟫_ℝ) = 2 * (w j * ⟪x, moleculeCenter j⟫_ℝ) := by
        intro j
        ring
      simp_rw [hfactor, ← Finset.mul_sum, hinner_sum]
    rw [h2]
    ring
  have hnorm_x : ‖x‖ ^ 2 = 3 / 8 * ∑ j : Fin 4, w j ^ 2 -
      1 / 8 * ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, w i * w j := by
    have hxx : ‖x‖ ^ 2 = ⟪∑ i : Fin 4, w i • moleculeCenter i,
        ∑ j : Fin 4, w j • moleculeCenter j⟫_ℝ := by
      rw [hx, real_inner_self_eq_norm_sq]
    rw [hxx, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hij_inner : ∀ i j : Fin 4,
        ⟪moleculeCenter i, moleculeCenter j⟫_ℝ = if i = j then 3 / 8 else -(1 / 8) := by
      intro i j
      split_ifs with h
      · subst h
        rw [real_inner_self_eq_norm_sq, norm_sq_moleculeCenter]
      · have hsub := norm_sq_moleculeCenter_sub_ne h
        rw [norm_sub_sq_real, norm_sq_moleculeCenter, norm_sq_moleculeCenter] at hsub
        linarith
    simp_rw [hij_inner, mul_ite, mul_neg]
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Fin.reduceEq, ↓reduceIte]
    ring
  have hcross : ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, w i * w j =
      1 - ∑ j : Fin 4, w j ^ 2 := by
    have hsq : (∑ j : Fin 4, w j) ^ 2 =
        ∑ j : Fin 4, w j ^ 2 + ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, w i * w j := by
      rw [Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      ring
    rw [hw_sum, one_pow] at hsq
    linarith
  rw [hL, hnorm_x, hcross]
  ring

/-- `∇ moleculeLevelSet x` never vanishes along `{x | moleculeLevelSet x = 0}`: if
`∇ moleculeLevelSet x = 0`, then `x` is a convex combination of the four tetrahedral centers,
forcing `moleculeLevelSet x ≥ 4 * exp (-3 / 2) - 3 / 5 > 0`. -/
theorem gradient_moleculeLevelSet_ne_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hx : moleculeLevelSet x = 0) : ∇ moleculeLevelSet x ≠ 0 := by
  intro hgrad
  rw [gradient_moleculeLevelSet] at hgrad
  let e : Fin 4 → ℝ := fun j ↦ Real.exp (-‖x - moleculeCenter j‖ ^ 2 / (1 / 2 : ℝ) ^ 2)
  have he_pos : ∀ j : Fin 4, 0 < e j := fun j ↦ Real.exp_pos _
  let S : ℝ := ∑ j : Fin 4, e j
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ he_pos j) Finset.univ_nonempty
  have hsum_vec : ∑ j : Fin 4, e j • (x - moleculeCenter j) = 0 := by
    have h8 : (-8 : ℝ) • ∑ j : Fin 4, e j • (x - moleculeCenter j) = 0 := by
      rw [Finset.smul_sum]
      refine Eq.trans ?_ hgrad
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
    exact (smul_eq_zero.mp h8).resolve_left (by norm_num)
  have hSx : S • x = ∑ j : Fin 4, e j • moleculeCenter j := by
    have hsplit : ∑ j : Fin 4, e j • (x - moleculeCenter j) =
        (∑ j : Fin 4, e j) • x - ∑ j : Fin 4, e j • moleculeCenter j := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [hsplit, sub_eq_zero] at hsum_vec
    exact hsum_vec
  let w : Fin 4 → ℝ := fun j ↦ e j / S
  have hw_nn : ∀ j : Fin 4, 0 ≤ w j := fun j ↦ div_nonneg (he_pos j).le hS_pos.le
  have hw_sum : ∑ j : Fin 4, w j = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  have hwx : ∑ j : Fin 4, w j • moleculeCenter j = x := by
    have h1 : S • ∑ j : Fin 4, w j • moleculeCenter j = S • x := by
      rw [Finset.smul_sum, hSx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
    exact smul_right_injective _ hS_pos.ne' h1
  have hvar := convex_barycenter_variance_four w hw_sum x hwx
  have hw_sq_ge : 1 / 4 ≤ ∑ j : Fin 4, w j ^ 2 := by
    have h1 := hw_sum
    rw [Fin.sum_univ_four] at h1 ⊢
    nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 0 - w 2), sq_nonneg (w 0 - w 3),
      sq_nonneg (w 1 - w 2), sq_nonneg (w 1 - w 3), sq_nonneg (w 2 - w 3)]
  set dbar : ℝ := ∑ j : Fin 4, w j * ‖x - moleculeCenter j‖ ^ 2
  have hdbar_le : dbar ≤ 3 / 8 := by
    dsimp [dbar]
    linarith
  have he_lin : ∀ j : Fin 4,
      Real.exp (-4 * dbar) * (1 - 4 * (‖x - moleculeCenter j‖ ^ 2 - dbar)) ≤ e j := by
    intro j
    have hej :
        e j = Real.exp (-4 * dbar) * Real.exp (-4 * (‖x - moleculeCenter j‖ ^ 2 - dbar)) := by
      dsimp [e]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hej]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h := Real.add_one_le_exp (-4 * (‖x - moleculeCenter j‖ ^ 2 - dbar))
    linarith
  have hwe_ge : Real.exp (-4 * dbar) ≤ ∑ j : Fin 4, w j * e j := by
    have hsum_le :
        ∑ j : Fin 4, w j * (Real.exp (-4 * dbar) * (1 - 4 * (‖x - moleculeCenter j‖ ^ 2 - dbar))) ≤
          ∑ j : Fin 4, w j * e j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (he_lin j) (hw_nn j)
    have hsum_eval :
        ∑ j : Fin 4, w j * (Real.exp (-4 * dbar) * (1 - 4 * (‖x - moleculeCenter j‖ ^ 2 - dbar))) =
          Real.exp (-4 * dbar) := by
      have hfactor : ∀ j : Fin 4,
          w j * (Real.exp (-4 * dbar) * (1 - 4 * (‖x - moleculeCenter j‖ ^ 2 - dbar))) =
            Real.exp (-4 * dbar) *
              ((1 + 4 * dbar) * w j - 4 * (w j * ‖x - moleculeCenter j‖ ^ 2)) := by
        intro j
        ring
      simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
      change Real.exp (-4 * dbar) * ((1 + 4 * dbar) * 1 - 4 * dbar) = Real.exp (-4 * dbar)
      ring
    linarith
  set Q : ℝ := ∑ j : Fin 4, w j ^ 2
  have hQ_pos : 0 < Q := by
    dsimp [Q]
    linarith
  have hdbar_eq : dbar = (1 - Q) / 2 := hvar
  have hSQ : ∑ j : Fin 4, w j * e j = S * Q := by
    have hterm : ∀ j : Fin 4, w j * e j = S * w j ^ 2 := by
      intro j
      dsimp [w]
      field_simp [hS_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  have hexp_2Q : 2 * Q ≤ Real.exp 1 * Real.exp (-4 * dbar) := by
    have h1 := Real.add_one_le_exp (2 * Q - 1)
    have h2 : Real.exp 1 * Real.exp (-4 * dbar) = Real.exp (2 * Q - 1) := by
      rw [← Real.exp_add, hdbar_eq]
      congr 1
      ring
    linarith
  have hS_exp1 : 2 ≤ S * Real.exp 1 := by
    have hmul : 2 * Q ≤ (S * Real.exp 1) * Q := by
      calc 2 * Q ≤ Real.exp 1 * Real.exp (-4 * dbar) := hexp_2Q
        _ ≤ Real.exp 1 * (S * Q) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
          linarith
        _ = (S * Real.exp 1) * Q := by ring
    exact le_of_mul_le_mul_right hmul hQ_pos
  have hexp_14 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
    have h := Real.add_one_le_exp (-1 / 4 : ℝ)
    linarith
  have hexp_neg1 : (3 / 4 : ℝ) ^ 4 ≤ Real.exp (-1) := by
    calc (3 / 4 : ℝ) ^ 4 ≤ (Real.exp (-1 / 4)) ^ 4 := by gcongr
      _ = Real.exp (4 * (-1 / 4)) := (Real.exp_nat_mul (-1 / 4) 4).symm
      _ = Real.exp (-1) := by norm_num
  have hS_gt : 3 / 5 < S := by
    have hS_ge : 2 * Real.exp (-1) ≤ S := by
      calc 2 * Real.exp (-1) = 2 * (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
        _ ≤ (S * Real.exp 1) * (Real.exp 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hS_exp1 (inv_nonneg.mpr (Real.exp_pos 1).le)
        _ = S := mul_inv_cancel_right₀ (Real.exp_pos 1).ne' S
    have hnum : (3 / 5 : ℝ) < 2 * (3 / 4 : ℝ) ^ 4 := by norm_num
    linarith
  rw [moleculeLevelSet_def] at hx
  change S - 3 / 5 = 0 at hx
  linarith

/-- The four-atom molecular domain is a bounded `C^{k,0}` domain for every `k ≥ 1`. -/
theorem isBoundedCkHolderDomain_moleculeDomain (k : ℕ) (hk : 1 ≤ k) :
    TauCeti.PDE.IsBoundedCkHolderDomain k 0 moleculeDomain := by
  rw [moleculeDomain_eq_sublevel_neg]
  refine TauCeti.PDE.isBoundedCkHolderDomain_sublevel (by decide : 2 ≤ 3) hk
    (contDiff_moleculeLevelSet.neg.of_le (by simp))
    (moleculeDomain_eq_sublevel_neg ▸ nonempty_moleculeDomain)
    (moleculeDomain_eq_sublevel_neg ▸ isBounded_moleculeDomain)
    fun z hz ↦ ?_
  change ∇ (-moleculeLevelSet) z ≠ 0
  rw [TauCeti.gradient_neg, neg_ne_zero]
  exact gradient_moleculeLevelSet_ne_zero (neg_eq_zero.mp hz)

/-- Outward unit normal on `frontier moleculeDomain`: since `moleculeDomain` is the superlevel set
`{x | 0 < moleculeLevelSet x}`, the outward normal points opposite to `∇ moleculeLevelSet x`. -/
theorem domainOutwardUnitNormal_moleculeDomain {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier moleculeDomain) :
    TauCeti.PDE.domainOutwardUnitNormal moleculeDomain x =
      ‖∇ moleculeLevelSet x‖⁻¹ • (-∇ moleculeLevelSet x) := by
  have hreg_neg : ∀ z, -moleculeLevelSet z = 0 → ∇ (-moleculeLevelSet) z ≠ 0 := by
    intro z hz
    rw [TauCeti.gradient_neg, neg_ne_zero]
    exact gradient_moleculeLevelSet_ne_zero (neg_eq_zero.mp hz)
  have hfr : frontier moleculeDomain = {z | -moleculeLevelSet z = 0} := by
    rw [moleculeDomain_eq_sublevel_neg]
    exact TauCeti.PDE.frontier_sublevel_eq (contDiff_moleculeLevelSet.neg.of_le (by simp)) hreg_neg
  have hx0 : -moleculeLevelSet x = 0 := by
    rwa [hfr] at hx
  rw [moleculeDomain_eq_sublevel_neg,
    TauCeti.PDE.domainOutwardUnitNormal_sublevel (by decide : 2 ≤ 3)
      (contDiff_moleculeLevelSet.neg.of_le (by simp)) hreg_neg hx0]
  change ‖∇ (-moleculeLevelSet) x‖⁻¹ • ∇ (-moleculeLevelSet) x = _
  rw [TauCeti.gradient_neg, norm_neg]

/-! ### Section 4: Regularized Stresslet Kernel Continuity on the Benchmark Surfaces -/

/-- For any regularization parameter `δ : ℝ`, the new regularized surface stresslet quotient
kernel `(y, x) ↦ δ⁻¹ ^ 5 * stokesSurfaceProfileNew (‖y - x‖ ^ 2 / δ ^ 2)` is continuous on
`frontier unitSphereDomain ×ˢ frontier unitSphereDomain`. -/
theorem continuousOn_stokesSurfaceProfileNew_kernel_frontier_unitSphere (δ : ℝ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        δ⁻¹ ^ 5 * stokesSurfaceProfileNew (‖p.1 - p.2‖ ^ 2 / δ ^ 2))
      (frontier unitSphereDomain ×ˢ frontier unitSphereDomain) :=
  (contDiff_stokesSurfaceProfileNew_kernel δ).continuous.continuousOn

/-- For any regularization parameter `δ : ℝ`, the new regularized surface stresslet quotient
kernel is continuous on `frontier (ellipsoidDomain a b c) ×ˢ frontier (ellipsoidDomain a b c)`. -/
theorem continuousOn_stokesSurfaceProfileNew_kernel_frontier_ellipsoid (a b c δ : ℝ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        δ⁻¹ ^ 5 * stokesSurfaceProfileNew (‖p.1 - p.2‖ ^ 2 / δ ^ 2))
      (frontier (ellipsoidDomain a b c) ×ˢ frontier (ellipsoidDomain a b c)) :=
  (contDiff_stokesSurfaceProfileNew_kernel δ).continuous.continuousOn

/-- For any regularization parameter `δ : ℝ`, the new regularized surface stresslet quotient
kernel is continuous on `frontier moleculeDomain ×ˢ frontier moleculeDomain`. -/
theorem continuousOn_stokesSurfaceProfileNew_kernel_frontier_molecule (δ : ℝ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        δ⁻¹ ^ 5 * stokesSurfaceProfileNew (‖p.1 - p.2‖ ^ 2 / δ ^ 2))
      (frontier moleculeDomain ×ˢ frontier moleculeDomain) :=
  (contDiff_stokesSurfaceProfileNew_kernel δ).continuous.continuousOn

end Papers.arxiv_2108_13330
