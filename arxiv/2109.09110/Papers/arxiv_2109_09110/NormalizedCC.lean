module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Moczurad, Piotr Zgliczyński,
   "Central configurations on the plane with $N$ heavy and $k$ light bodies", arXiv:2109.09110
   (v1), https://arxiv.org/abs/2109.09110, DOI: https://doi.org/10.1016/j.cnsns.2022.106533.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Normalized Central Configurations, Momentum Conservation, and Center-of-Mass Reduction

This module develops the planar Euclidean geometry, gravitational force and residual operators,
variational characterization of normalized central configurations ($\lambda = 1$, $c = 0$), linear
and angular momentum identities, and center-of-mass reduction eliminating the last body for the
Newtonian $n$-body problem, formalizing Section 2 and Section 3.1.1 of Moczurad and Zgliczyński,
*Central configurations on the plane with $N$ heavy and $k$ light bodies* (`arXiv:2109.09110v1`).

## Main declarations

- `planarVec`, `planarWedge`, `planarRot`, `planarJ`,
  `hasDerivAt_planarRot_zero`, `exists_planarRot_eq_planarVec_norm`: coordinate
  constructor, 2D exterior product, $\mathrm{SO}(2)$ rotations, quarter-turn generator, and polar
  alignment on `EuclideanSpace ℝ (Fin 2)`.
- `gravForce`, `ccVectorField`, `ccResidual`, `ccPotential`:
  Newtonian mutual gravitational force $f_i$, normalized central-configuration vector field $F$,
  mass-weighted residual $R$, and effective potential $V(q) = \frac{1}{2}\|q\|_M^2 + U(q)$.
- `IsNormalizedCC`, `isNormalizedCC_iff_ccVectorField_eq_zero`,
  `isNormalizedCC_iff_ccResidual_eq_zero`, `hasFDerivAt_ccPotential`,
  `isNormalizedCC_iff_fderiv_ccPotential_eq_zero`: normalized central configurations and
  their vector-field, residual, and critical-point characterizations, together with linear-isometry
  and permutation invariances.
- `sum_gravForce_eq_zero`, `sum_ccResidual_eq_sum_smul`,
  `sum_planarWedge_gravForce_eq_zero`, `sum_planarWedge_ccResidual_eq_zero`:
  total force and total planar torque cancellation laws.
- `comLastBody`, `comExtend`, `comExtendCLM`,
  `ccVectorFieldRed`, `ccResidualTilde`, `ccResidualRed`,
  `isNormalizedCC_iff_comReduced`, `isNormalizedCC_comExtend_iff`,
  `ccResidualTilde_last`, `sum_planarWedge_sub_comLastBody_ccResidualRed`:
  center-of-mass elimination of the last body, reduced central-configuration equations, and reduced
  linear and angular momentum identities.
- `twoBodyEqualMass`, `twoBodyPrimaryConfig`,
  `isNormalizedCC_twoBodyPrimaryConfig`: equal-mass two-body primary configuration
  $(-1/2, 0), (1/2, 0)$ as a concrete normalized central configuration, paired with negative
  translation and scaling benchmarks.

## Source correspondence

From `loc-pot-main.tex`:
- `` (Section 2): `gravForce` (``),
  `IsNormalizedCC` (Definition 1, ``), `ccPotential`
  (``), `hasFDerivAt_ccPotential` and
  `isNormalizedCC_iff_fderiv_ccPotential_eq_zero` (``).
- `` and `` (Section 3 and Section 3.1.1):
  `ccVectorField` (``),
  `isNormalizedCC_iff_ccVectorField_eq_zero` (``,
  ``), `sum_gravForce_eq_zero` (``),
  `sum_planarWedge_gravForce_eq_zero` (``),
  `IsNormalizedCC.sum_smul_eq_zero` (``),
  `comLastBody` and `comExtend` (``),
  `ccVectorFieldRed`, `isNormalizedCC_iff_comReduced`, and
  `isNormalizedCC_comExtend_iff` (``, ``,
  ``, ``), `ccResidual` and
  `isNormalizedCC_iff_ccResidual_eq_zero` (``, ``),
  `ccResidualTilde` and `ccResidualRed` (``),
  `ccResidualTilde_last` (``),
  `sum_planarWedge_ccResidual_eq_zero` (``),
  `sum_planarWedge_sub_comLastBody_ccResidualRed` (``).
- `` (Appendix A.8): `twoBodyEqualMass`,
  `twoBodyPrimaryConfig`, `isNormalizedCC_twoBodyPrimaryConfig`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09110

open Dynamics

open scoped InnerProductSpace

/-! ### Planar Euclidean carrier, exterior product, and rotations -/

section PlanarGeometry

/-- Coordinate constructor $(x, y) \in \mathbb{R}^2$ in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

lemma planarVec_def (x y : ℝ) : planarVec x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp, grind =]
lemma planarVec_apply_zero (x y : ℝ) : planarVec x y 0 = x := by rfl

@[simp, grind =]
lemma planarVec_apply_one (x y : ℝ) : planarVec x y 1 = y := by rfl

@[simp, grind =]
lemma planarVec_eta (v : EuclideanSpace ℝ (Fin 2)) : planarVec (v 0) (v 1) = v := by
  ext i; fin_cases i <;> rfl

lemma planarVec_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planarVec x₁ y₁ = planarVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
    by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

@[simp, grind =]
lemma planarVec_zero : planarVec 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma planarVec_add (x₁ y₁ x₂ y₂ : ℝ) :
    planarVec x₁ y₁ + planarVec x₂ y₂ = planarVec (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma planarVec_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planarVec x₁ y₁ - planarVec x₂ y₂ = planarVec (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma planarVec_neg (x y : ℝ) : -planarVec x y = planarVec (-x) (-y) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma planarVec_smul (c x y : ℝ) : c • planarVec x y = planarVec (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl

/-- Euclidean inner product of two planar vectors $(x_1, y_1)$ and $(x_2, y_2)$. -/
@[simp, grind =]
lemma inner_planarVec (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planarVec x₁ y₁, planarVec x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, planarVec_apply_zero, planarVec_apply_zero,
    planarVec_apply_one, planarVec_apply_one, real_inner_eq_re_inner, real_inner_eq_re_inner]
  simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring

/-- Squared Euclidean norm $\| (x, y) \|^2 = x^2 + y^2$ of `planarVec`. -/
lemma norm_sq_planarVec (x y : ℝ) : ‖planarVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, planarVec_apply_zero, planarVec_apply_one]

/-- Euclidean norm $\| (x, y) \| = \sqrt{x^2 + y^2}$ of `planarVec`. -/
lemma norm_planarVec (x y : ℝ) : ‖planarVec x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (planarVec x y)), norm_sq_planarVec]

/-- Two-dimensional exterior (wedge) product $u \wedge v = u_0 v_1 - u_1 v_0$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarWedge (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

lemma planarWedge_def (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge u v = u 0 * v 1 - u 1 * v 0 := by rfl

@[simp, grind =]
lemma planarWedge_self (u : EuclideanSpace ℝ (Fin 2)) : planarWedge u u = 0 := by
  rw [planarWedge_def]; ring

/-- Antisymmetry $u \wedge v = - (v \wedge u)$ of `planarWedge`. -/
lemma planarWedge_swap (u v : EuclideanSpace ℝ (Fin 2)) : planarWedge u v = -planarWedge v u := by
  rw [planarWedge_def, planarWedge_def]; ring

@[simp, grind =]
lemma planarWedge_zero_left (v : EuclideanSpace ℝ (Fin 2)) : planarWedge 0 v = 0 := by
  simp [planarWedge_def]

@[simp, grind =]
lemma planarWedge_zero_right (u : EuclideanSpace ℝ (Fin 2)) : planarWedge u 0 = 0 := by
  simp [planarWedge_def]

@[simp, grind =]
lemma planarWedge_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge (u₁ + u₂) v = planarWedge u₁ v + planarWedge u₂ v := by
  simp only [planarWedge_def, PiLp.add_apply]; ring

@[simp, grind =]
lemma planarWedge_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarWedge u (v₁ + v₂) = planarWedge u v₁ + planarWedge u v₂ := by
  simp only [planarWedge_def, PiLp.add_apply]; ring

@[simp, grind =]
lemma planarWedge_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge (u₁ - u₂) v = planarWedge u₁ v - planarWedge u₂ v := by
  simp only [planarWedge_def, PiLp.sub_apply]; ring

@[simp, grind =]
lemma planarWedge_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarWedge u (v₁ - v₂) = planarWedge u v₁ - planarWedge u v₂ := by
  simp only [planarWedge_def, PiLp.sub_apply]; ring

@[simp, grind =]
lemma planarWedge_neg_left (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge (-u) v = -planarWedge u v := by
  simp only [planarWedge_def, PiLp.neg_apply]; ring

@[simp, grind =]
lemma planarWedge_neg_right (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge u (-v) = -planarWedge u v := by
  simp only [planarWedge_def, PiLp.neg_apply]; ring

@[simp, grind =]
lemma planarWedge_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge (c • u) v = c * planarWedge u v := by
  simp only [planarWedge_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
lemma planarWedge_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge u (c • v) = c * planarWedge u v := by
  simp only [planarWedge_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
lemma planarWedge_planarVec (x₁ y₁ x₂ y₂ : ℝ) :
    planarWedge (planarVec x₁ y₁) (planarVec x₂ y₂) = x₁ * y₂ - y₁ * x₂ := by rfl

lemma planarWedge_sum_left {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge (∑ i ∈ s, f i) v = ∑ i ∈ s, planarWedge (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, planarWedge_add_left, ih, Finset.sum_insert ha]

lemma planarWedge_sum_right {ι : Type*} (s : Finset ι) (u : EuclideanSpace ℝ (Fin 2))
    (f : ι → EuclideanSpace ℝ (Fin 2)) :
    planarWedge u (∑ i ∈ s, f i) = ∑ i ∈ s, planarWedge u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, planarWedge_add_right, ih, Finset.sum_insert ha]

/-- Counterclockwise planar $\mathrm{SO}(2)$ rotation by angle $\theta \in \mathbb{R}$, bundled as
a real linear isometric equivalence on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRot (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v :=
    planarVec (Real.cos θ * v 0 - Real.sin θ * v 1) (Real.sin θ * v 0 + Real.cos θ * v 1)
  map_add' u v := by
    rw [planarVec_add]
    congr 1 <;> simp only [WithLp.ofLp_add, Pi.add_apply] <;> ring
  map_smul' c v := by
    rw [RingHom.id_apply, planarVec_smul]
    congr 1 <;> simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] <;> ring
  invFun v :=
    planarVec (Real.cos θ * v 0 + Real.sin θ * v 1) (-Real.sin θ * v 0 + Real.cos θ * v 1)
  left_inv v := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only; rw [planarVec_apply_zero, planarVec_apply_zero, planarVec_apply_one]
      linear_combination v 0 * Real.cos_sq_add_sin_sq θ
    · dsimp only; rw [planarVec_apply_one, planarVec_apply_zero, planarVec_apply_one]
      linear_combination v 1 * Real.cos_sq_add_sin_sq θ
  right_inv v := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only; rw [planarVec_apply_zero, planarVec_apply_zero, planarVec_apply_one]
      linear_combination v 0 * Real.cos_sq_add_sin_sq θ
    · dsimp only; rw [planarVec_apply_one, planarVec_apply_zero, planarVec_apply_one]
      linear_combination v 1 * Real.cos_sq_add_sin_sq θ
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖planarVec (Real.cos θ * v 0 - Real.sin θ * v 1)
      (Real.sin θ * v 0 + Real.cos θ * v 1)‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_planarVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θ

lemma planarRot_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ v =
      planarVec (Real.cos θ * v 0 - Real.sin θ * v 1) (Real.sin θ * v 0 + Real.cos θ * v 1) := by
  rfl

@[simp, grind =]
lemma planarRot_apply_zero (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := by rfl

@[simp, grind =]
lemma planarRot_apply_one (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := by rfl

@[simp, grind =]
lemma planarRot_zero :
    planarRot 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i; fin_cases i <;> simp

/-- Angle-addition law for planar rotations: rotating by $\theta_1 + \theta_2$ equals rotating by
$\theta_2$ followed by $\theta_1$. -/
theorem planarRot_add (θ₁ θ₂ : ℝ) :
    planarRot (θ₁ + θ₂) = (planarRot θ₂).trans (planarRot θ₁) := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  rw [LinearIsometryEquiv.trans_apply, planarRot_apply, planarRot_apply, planarVec_ext_iff]
  simp only [planarRot_apply_zero, planarRot_apply_one, Real.cos_add, Real.sin_add]
  exact ⟨by ring, by ring⟩

lemma planarRot_add_apply (θ₁ θ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot (θ₁ + θ₂) v = planarRot θ₁ (planarRot θ₂ v) := by
  rw [planarRot_add, LinearIsometryEquiv.trans_apply]

@[simp, grind =]
lemma planarRot_symm (θ : ℝ) : (planarRot θ).symm = planarRot (-θ) := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq, ← planarRot_add_apply, add_neg_cancel, planarRot_zero]
  rfl

/-- Orientation-preserving invariance of `planarWedge` under `planarRot`. -/
@[simp, grind =]
theorem planarWedge_planarRot (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge (planarRot θ u) (planarRot θ v) = planarWedge u v := by
  rw [planarWedge_def, planarRot_apply_zero, planarRot_apply_one, planarRot_apply_zero,
    planarRot_apply_one, planarWedge_def]
  linear_combination (u 0 * v 1 - u 1 * v 0) * Real.cos_sq_add_sin_sq θ

/-- Infinitesimal generator $J(x, y) = (-y, x)$ of `planarRot` (quarter-turn linear
isometric equivalence). -/
noncomputable def planarJ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := planarVec (-v 1) (v 0)
  map_add' u v := by
    rw [planarVec_add]; congr 1; simp only [WithLp.ofLp_add, Pi.add_apply]; ring
  map_smul' c v := by
    rw [RingHom.id_apply, planarVec_smul]
    congr 1; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
  invFun v := planarVec (v 1) (-v 0)
  left_inv v := by dsimp only; simp
  right_inv v := by dsimp only; simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖planarVec (-v 1) (v 0)‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_planarVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring

lemma planarJ_apply (v : EuclideanSpace ℝ (Fin 2)) : planarJ v = planarVec (-v 1) (v 0) := by rfl

@[simp, grind =]
lemma planarJ_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : planarJ v 0 = -v 1 := by rfl

@[simp, grind =]
lemma planarJ_apply_one (v : EuclideanSpace ℝ (Fin 2)) : planarJ v 1 = v 0 := by rfl

lemma planarRot_pi_div_two : planarRot (Real.pi / 2) = planarJ := by ext v i; fin_cases i <;> simp

/-- Angular derivative $\left.\frac{d}{d\theta}\right|_{\theta = 0} O(\theta) v = J v$ of the
planar rotation action at $\theta = 0$. -/
theorem hasDerivAt_planarRot_zero (v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun θ ↦ planarRot θ v) (planarJ v) 0 := by
  have hf₀ : HasDerivAt (fun θ ↦ Real.cos θ * v 0 - Real.sin θ * v 1) (-v 1) 0 :=
    (((Real.hasDerivAt_cos 0).mul_const (v 0)).sub
      ((Real.hasDerivAt_sin 0).mul_const (v 1))).congr_deriv (by simp)
  have hf₁ : HasDerivAt (fun θ ↦ Real.sin θ * v 0 + Real.cos θ * v 1) (v 0) 0 :=
    (((Real.hasDerivAt_sin 0).mul_const (v 0)).add
      ((Real.hasDerivAt_cos 0).mul_const (v 1))).congr_deriv (by simp)
  have hdecomp : (fun θ ↦ planarRot θ v) = fun θ ↦
      (Real.cos θ * v 0 - Real.sin θ * v 1) • planarVec 1 0 +
        (Real.sin θ * v 0 + Real.cos θ * v 1) • planarVec 0 1 := by
    ext θ i; fin_cases i <;> simp
  rw [hdecomp]
  refine ((hf₀.smul_const (planarVec 1 0)).add (hf₁.smul_const (planarVec 0 1))).congr_deriv ?_
  ext i; fin_cases i <;> simp

/-- Duality $\langle J u, v \rangle = u \wedge v$ between the quarter-turn operator
`planarJ` and `planarWedge`. -/
theorem inner_planarJ_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarJ u, v⟫_ℝ = planarWedge u v := by
  nth_rw 1 [← planarVec_eta v]; rw [planarJ_apply, inner_planarVec, planarWedge_def]; ring

theorem inner_planarJ_right (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, planarJ v⟫_ℝ = planarWedge v u := by
  rw [real_inner_comm, inner_planarJ_left]

/-- Polar alignment: every planar vector $v \in \mathbb{R}^2$ can be rotated onto the nonnegative
first coordinate axis as $(\|v\|, 0)$. -/
theorem exists_planarRot_eq_planarVec_norm (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : ℝ, planarRot θ v = planarVec ‖v‖ 0 := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hnorm : ‖z‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg v)).mp ?_
    rw [Complex.sq_norm, Complex.normSq_mk, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
  have hv0 : v 0 = ‖v‖ * Real.cos (Complex.arg z) := by
    simpa [z, hnorm] using (Complex.norm_mul_cos_arg z).symm
  have hv1 : v 1 = ‖v‖ * Real.sin (Complex.arg z) := by
    simpa [z, hnorm] using (Complex.norm_mul_sin_arg z).symm
  refine ⟨-Complex.arg z, ?_⟩
  rw [planarRot_apply, Real.cos_neg, Real.sin_neg, hv0, hv1, planarVec_ext_iff]
  exact ⟨by linear_combination ‖v‖ * Real.cos_sq_add_sin_sq (Complex.arg z), by ring⟩

end PlanarGeometry

/-! ### Gravitational forces, vector field, residual, potential, and normalized CCs -/

section ForcesAndVectorField

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mutual Newtonian force $f_i(q) = \sum_{j \ne i} \frac{m_i m_j}{\|q_i - q_j\|^3}(q_i - q_j)$
associated with body $i$ (`-∂U/∂q_i`). -/
noncomputable def gravForce (m : Fin n → ℝ) (q : Fin n → E) (i : Fin n) : E :=
  ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q i - q j‖ ^ 3) • (q i - q j)

lemma gravForce_def (m : Fin n → ℝ) (q : Fin n → E) (i : Fin n) :
    gravForce m q i = ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q i - q j‖ ^ 3) • (q i - q j) := by
  rfl

/-- Expressing `gravForce` in terms of the mass-metric Newtonian gradient:
$f_i(q) = - m_i (\nabla_M U(q))_i$. -/
theorem gravForce_eq_neg_smul_newtonianGrad (m : Fin n → ℝ) (q : Fin n → E) (i : Fin n) :
    gravForce m q i = -(m i • newtonianGrad m q i) := by
  rw [gravForce_def, smul_newtonianGrad_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_neg, neg_sub]

/-- Translation invariance of `gravForce`. -/
@[simp]
theorem gravForce_add_const (m : Fin n → ℝ) (q : Fin n → E) (c : E) (i : Fin n) :
    gravForce m (fun j ↦ q j + c) i = gravForce m q i := by
  rw [gravForce_eq_neg_smul_newtonianGrad, newtonianGrad_add_const,
    ← gravForce_eq_neg_smul_newtonianGrad]

/-- Permutation equivariance of `gravForce`. -/
@[simp, grind =]
theorem gravForce_comp_equiv (σ : Fin n ≃ Fin n) (m : Fin n → ℝ) (q : Fin n → E) (i : Fin n) :
    gravForce (m ∘ σ) (q ∘ σ) i = gravForce m q (σ i) := by
  rw [gravForce_eq_neg_smul_newtonianGrad, newtonianGrad_comp_equiv, Function.comp_apply,
    Function.comp_apply, ← gravForce_eq_neg_smul_newtonianGrad]

/-- Normalized central-configuration vector field
$F_i(q) = q_i - \sum_{j \ne i} \frac{m_j}{\|q_i - q_j\|^3}(q_i - q_j) = q_i + (\nabla_M U(q))_i$. -/
noncomputable def ccVectorField (m : Fin n → ℝ) (q : Fin n → E) : Fin n → E :=
  fun i ↦ q i + newtonianGrad m q i

lemma ccVectorField_def (m : Fin n → ℝ) (q : Fin n → E) :
    ccVectorField m q = fun i ↦ q i + newtonianGrad m q i := by rfl

@[simp, grind =]
lemma ccVectorField_apply (m : Fin n → ℝ) (q : Fin n → E) (i : Fin n) :
    ccVectorField m q i = q i + newtonianGrad m q i := by rfl

/-- For $m_i \ne 0$, $F_i(q) = q_i - m_i^{-1} f_i(q)$. -/
theorem ccVectorField_apply_eq_sub_gravForce {m : Fin n → ℝ} (q : Fin n → E) {i : Fin n}
    (hmi : m i ≠ 0) :
    ccVectorField m q i = q i - (m i)⁻¹ • gravForce m q i := by
  rw [ccVectorField_apply, gravForce_eq_neg_smul_newtonianGrad, smul_neg, sub_neg_eq_add,
    inv_smul_smul₀ hmi]

/-- Permutation equivariance of `ccVectorField`. -/
@[simp, grind =]
theorem ccVectorField_comp_equiv (σ : Fin n ≃ Fin n) (m : Fin n → ℝ) (q : Fin n → E) :
    ccVectorField (m ∘ σ) (q ∘ σ) = ccVectorField m q ∘ σ := by
  ext i; rw [ccVectorField_apply, Function.comp_apply, Function.comp_apply, ccVectorField_apply,
    congr_fun (newtonianGrad_comp_equiv σ m q) i, Function.comp_apply]

/-- Translation shift law $F_i(q + c) = F_i(q) + c$ of `ccVectorField`. -/
@[simp]
theorem ccVectorField_add_const (m : Fin n → ℝ) (q : Fin n → E) (c : E) :
    ccVectorField m (fun i ↦ q i + c) = fun i ↦ ccVectorField m q i + c := by
  ext i; rw [ccVectorField_apply, newtonianGrad_add_const, ccVectorField_apply, add_right_comm]

/-- Mass-weighted central-configuration residual $R_i(q) = m_i q_i - f_i(q)$. -/
noncomputable def ccResidual (m : Fin n → ℝ) (q : Fin n → E) : Fin n → E :=
  fun i ↦ m i • q i - gravForce m q i

lemma ccResidual_def (m : Fin n → ℝ) (q : Fin n → E) :
    ccResidual m q = fun i ↦ m i • q i - gravForce m q i := by rfl

@[simp, grind =]
lemma ccResidual_apply (m : Fin n → ℝ) (q : Fin n → E) (i : Fin n) :
    ccResidual m q i = m i • q i - gravForce m q i := by rfl

/-- Pointwise relation $R_i(q) = m_i F_i(q)$ between `ccResidual` and
`ccVectorField`. -/
theorem ccResidual_apply_eq_smul_ccVectorField (m : Fin n → ℝ) (q : Fin n → E) (i : Fin n) :
    ccResidual m q i = m i • ccVectorField m q i := by
  rw [ccResidual_apply, gravForce_eq_neg_smul_newtonianGrad, sub_neg_eq_add, ← smul_add,
    ccVectorField_apply]

lemma ccResidual_eq_smul_ccVectorField (m : Fin n → ℝ) (q : Fin n → E) :
    ccResidual m q = fun i ↦ m i • ccVectorField m q i :=
  funext (ccResidual_apply_eq_smul_ccVectorField m q)

/-- Permutation equivariance of `ccResidual`. -/
@[simp, grind =]
theorem ccResidual_comp_equiv (σ : Fin n ≃ Fin n) (m : Fin n → ℝ) (q : Fin n → E) :
    ccResidual (m ∘ σ) (q ∘ σ) = ccResidual m q ∘ σ := by ext i; simp [gravForce_comp_equiv]

/-- Translation shift law $R_i(q + c) = R_i(q) + m_i c$ of `ccResidual`. -/
@[simp]
theorem ccResidual_add_const (m : Fin n → ℝ) (q : Fin n → E) (c : E) :
    ccResidual m (fun i ↦ q i + c) = fun i ↦ ccResidual m q i + m i • c := by
  ext i; rw [ccResidual_apply, gravForce_add_const, smul_add, ccResidual_apply, sub_add_eq_add_sub,
    add_comm (m i • q i) (m i • c), add_sub_assoc, add_comm (m i • c)]

/-- A configuration $q : \mathrm{Fin}\, n \to E$ is a **normalized central configuration** for mass
vector $m$ if it is collision-free, has center of mass at the origin ($c(m, q) = 0$), and satisfies
the central-configuration equations with scaling multiplier $\lambda = 1$. -/
def IsNormalizedCC (m : Fin n → ℝ) (q : Fin n → E) : Prop :=
  IsCollisionFree q ∧ barycenter m q = 0 ∧ IsCentralConfigWith m q 1

lemma isNormalizedCC_def (m : Fin n → ℝ) (q : Fin n → E) :
    IsNormalizedCC m q = (IsCollisionFree q ∧ barycenter m q = 0 ∧ IsCentralConfigWith m q 1) := by
  rfl

@[simp, grind =]
lemma isNormalizedCC_iff {m : Fin n → ℝ} {q : Fin n → E} :
    IsNormalizedCC m q ↔ IsCollisionFree q ∧ barycenter m q = 0 ∧ IsCentralConfigWith m q 1 := by
  rfl

lemma IsNormalizedCC.isCollisionFree {m : Fin n → ℝ} {q : Fin n → E} (hq : IsNormalizedCC m q) :
    IsCollisionFree q := hq.1

lemma IsNormalizedCC.barycenter_eq_zero {m : Fin n → ℝ} {q : Fin n → E}
    (hq : IsNormalizedCC m q) : barycenter m q = 0 := hq.2.1

lemma IsNormalizedCC.isCentralConfigWith {m : Fin n → ℝ} {q : Fin n → E}
    (hq : IsNormalizedCC m q) : IsCentralConfigWith m q 1 := hq.2.2

/-- **Vector-field characterization** of normalized central configurations: $q$ is a normalized
central configuration if and only if $q$ is collision-free and $F(q) = 0$. -/
theorem isNormalizedCC_iff_ccVectorField_eq_zero {m : Fin n → ℝ} {q : Fin n → E} :
    IsNormalizedCC m q ↔ IsCollisionFree q ∧ ccVectorField m q = 0 := by
  rw [isNormalizedCC_iff, isCentralConfigWith_iff]
  refine ⟨fun ⟨hq, hb, _, hcc⟩ ↦ ⟨hq, funext fun i ↦ ?_⟩, fun ⟨hq, hF⟩ ↦ ?_⟩
  · have hi := hcc i; rw [hb, sub_zero, one_smul, add_comm] at hi; exact hi
  · have hsum : ∑ i, m i • q i = 0 := by
      have h0 : ∑ i, m i • ccVectorField m q i = 0 := by rw [hF]; simp
      simpa only [ccVectorField_apply, smul_add, Finset.sum_add_distrib,
        sum_smul_newtonianGrad, add_zero] using h0
    have hb : barycenter m q = 0 := by rw [barycenter_def, hsum, smul_zero]
    refine ⟨hq, hb, hq, fun i ↦ ?_⟩
    rw [hb, sub_zero, one_smul, add_comm]; exact congr_fun hF i

/-- Vanishing total mass moment $\sum_i m_i q_i = 0$ for any normalized central configuration. -/
theorem IsNormalizedCC.sum_smul_eq_zero {m : Fin n → ℝ} {q : Fin n → E}
    (hq : IsNormalizedCC m q) : ∑ i, m i • q i = 0 := by
  have hF := (isNormalizedCC_iff_ccVectorField_eq_zero.mp hq).2
  have h0 : ∑ i, m i • ccVectorField m q i = 0 := by rw [hF]; simp
  simpa only [ccVectorField_apply, smul_add, Finset.sum_add_distrib,
    sum_smul_newtonianGrad, add_zero] using h0

/-- **Residual characterization** of normalized central configurations for positive masses: $q$ is
a normalized central configuration if and only if $q$ is collision-free and $R(q) = 0$. -/
theorem isNormalizedCC_iff_ccResidual_eq_zero {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → E} :
    IsNormalizedCC m q ↔ IsCollisionFree q ∧ ccResidual m q = 0 := by
  rw [isNormalizedCC_iff_ccVectorField_eq_zero]
  refine and_congr_right fun _ ↦ ?_
  simp only [funext_iff, Pi.zero_apply, ccResidual_apply_eq_smul_ccVectorField, smul_eq_zero]
  exact forall_congr' fun i ↦ (or_iff_right (hm i).ne').symm

/-- Permutation invariance of `IsNormalizedCC`. -/
@[grind =]
theorem isNormalizedCC_comp_equiv_iff (σ : Fin n ≃ Fin n) {m : Fin n → ℝ} {q : Fin n → E} :
    IsNormalizedCC (m ∘ σ) (q ∘ σ) ↔ IsNormalizedCC m q := by
  simp only [isNormalizedCC_iff, isCollisionFree_comp_equiv_iff, barycenter_comp_equiv,
    isCentralConfigWith_comp_equiv_iff]

end ForcesAndVectorField

section LinearIsometryForces

variable {n : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear-isometry equivariance of `gravForce`. -/
@[simp, grind =]
theorem gravForce_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin n → ℝ) (q : Fin n → F)
    (i : Fin n) : gravForce m (ι ∘ q) i = ι (gravForce m q i) := by
  rw [gravForce_eq_neg_smul_newtonianGrad, newtonianGrad_comp_linearIsometry, Function.comp_apply,
    ← map_smul, ← map_neg, ← gravForce_eq_neg_smul_newtonianGrad]

/-- Linear-isometry equivariance of `ccVectorField`. -/
@[simp, grind =]
theorem ccVectorField_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin n → ℝ) (q : Fin n → F) :
    ccVectorField m (ι ∘ q) = ι ∘ ccVectorField m q := by
  ext i; rw [ccVectorField_apply, Function.comp_apply, Function.comp_apply, ccVectorField_apply,
    map_add, congr_fun (newtonianGrad_comp_linearIsometry ι m q) i, Function.comp_apply]

/-- Linear-isometry equivariance of `ccResidual`. -/
@[simp, grind =]
theorem ccResidual_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin n → ℝ) (q : Fin n → F) :
    ccResidual m (ι ∘ q) = ι ∘ ccResidual m q := by ext i; simp [gravForce_comp_linearIsometry]

/-- Linear-isometry invariance of `IsNormalizedCC`. -/
@[grind =]
theorem isNormalizedCC_comp_linearIsometry_iff (ι : F →ₗᵢ[ℝ] E) {m : Fin n → ℝ} {q : Fin n → F} :
    IsNormalizedCC m (ι ∘ q) ↔ IsNormalizedCC m q := by
  simp only [isNormalizedCC_iff, isCollisionFree_comp_linearIsometry_iff,
    barycenter_comp_linearIsometry, map_eq_zero_iff ι ι.injective,
    isCentralConfigWith_comp_linearIsometry_iff]

end LinearIsometryForces

section PlanarRotNormalizedCC

variable {n : ℕ}

/-- Planar $\mathrm{SO}(2)$ rotation invariance of `IsNormalizedCC`. -/
theorem isNormalizedCC_planarRot_iff (θ : ℝ) {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsNormalizedCC m (fun i ↦ planarRot θ (q i)) ↔ IsNormalizedCC m q :=
  isNormalizedCC_comp_linearIsometry_iff (planarRot θ).toLinearIsometry

end PlanarRotNormalizedCC

section PotentialAndCriticalPoints

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Effective central-configuration potential
$V(q) = \frac{1}{2} \sum_i m_i \|q_i\|^2 + \sum_{i < j} \frac{m_i m_j}{\|q_i - q_j\|}$. -/
noncomputable def ccPotential (m : Fin n → ℝ) (q : Fin n → E) : ℝ :=
  (1 / 2) * massNormSq m q + newtonianPotential m q

lemma ccPotential_def (m : Fin n → ℝ) (q : Fin n → E) :
    ccPotential m q = (1 / 2) * massNormSq m q + newtonianPotential m q := by rfl

private lemma massNormSq_comp_equiv (σ : Fin n ≃ Fin n) (m : Fin n → ℝ) (q : Fin n → E) :
    massNormSq (m ∘ σ) (q ∘ σ) = massNormSq m q := by
  rw [massNormSq_eq_sum, massNormSq_eq_sum]
  simpa [Function.comp_apply] using Equiv.sum_comp σ (fun i ↦ m i * ‖q i‖ ^ 2)

omit [InnerProductSpace ℝ E] in
private lemma newtonianPotential_comp_equiv (σ : Fin n ≃ Fin n) (m : Fin n → ℝ) (q : Fin n → E) :
    newtonianPotential (m ∘ σ) (q ∘ σ) = newtonianPotential m q := by
  have hdouble : ∀ (m' : Fin n → ℝ) (q' : Fin n → E),
      2 * newtonianPotential m' q' =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, m' i * m' j / ‖q' i - q' j‖ := by
    intro m' q'
    rw [newtonianPotential_def, two_mul, ← Finset.sum_add_distrib]
    have hsym : ∀ p : Fin n × Fin n,
        m' p.1 * m' p.2 / ‖q' p.1 - q' p.2‖ + m' p.1 * m' p.2 / ‖q' p.1 - q' p.2‖ =
          m' p.1 * m' p.2 / ‖q' p.1 - q' p.2‖ + m' p.2 * m' p.1 / ‖q' p.2 - q' p.1‖ :=
      fun p ↦ by rw [mul_comm (m' p.2), norm_sub_rev (q' p.2)]
    rw [Finset.sum_congr rfl fun p _ ↦ hsym p, Finset.sum_add_distrib, Finset.sum_filter,
      Finset.sum_filter]
    have hswap : (∑ p : Fin n × Fin n,
          if p.1 < p.2 then m' p.2 * m' p.1 / ‖q' p.2 - q' p.1‖ else 0) =
        ∑ p : Fin n × Fin n, if p.2 < p.1 then m' p.1 * m' p.2 / ‖q' p.1 - q' p.2‖ else 0 :=
      Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ (fun _ ↦ rfl)
    rw [hswap, ← Finset.sum_add_distrib]
    have htrich : (∑ p : Fin n × Fin n,
          ((if p.1 < p.2 then m' p.1 * m' p.2 / ‖q' p.1 - q' p.2‖ else 0) +
            if p.2 < p.1 then m' p.1 * m' p.2 / ‖q' p.1 - q' p.2‖ else 0)) =
        ∑ p : Fin n × Fin n, if p.1 ≠ p.2 then m' p.1 * m' p.2 / ‖q' p.1 - q' p.2‖ else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt, ne_of_lt hlt]
      · simp [heq]
      · simp [hgt, lt_asymm hgt, ne_of_gt hgt]
    rw [htrich, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [hdouble, hdouble]
  refine Finset.sum_bij (fun i _ ↦ σ i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun i _ ↦ ⟨σ.symm i, Finset.mem_univ _, σ.apply_symm_apply i⟩) fun i _ ↦ ?_
  refine Finset.sum_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩) fun _ _ ↦ rfl
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact σ.injective.ne hj
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun h ↦ hj (by rw [← h, σ.apply_symm_apply])

/-- Permutation invariance of `ccPotential`. -/
@[simp, grind =]
theorem ccPotential_comp_equiv (σ : Fin n ≃ Fin n) (m : Fin n → ℝ) (q : Fin n → E) :
    ccPotential (m ∘ σ) (q ∘ σ) = ccPotential m q := by
  rw [ccPotential_def, ccPotential_def, massNormSq_comp_equiv, newtonianPotential_comp_equiv]

/-- Pairing identity $\langle F(q), v \rangle_M = \sum_i \langle R_i(q), v_i \rangle$ connecting
the mass-metric inner product of `ccVectorField` with the Euclidean inner product of
`ccResidual`. -/
theorem massInner_ccVectorField_eq_sum_inner_ccResidual (m : Fin n → ℝ) (q v : Fin n → E) :
    massInner m (ccVectorField m q) v = ∑ i, ⟪ccResidual m q i, v i⟫_ℝ := by
  rw [massInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ccResidual_apply_eq_smul_ccVectorField, real_inner_smul_left]

/-- **Fréchet derivative of `ccPotential`** away from collisions: for any collision-free
configuration $q$, $DV(q)(v) = \langle F(q), v \rangle_M = \sum_i \langle R_i(q), v_i \rangle$. -/
theorem hasFDerivAt_ccPotential (m : Fin n → ℝ) {q : Fin n → E} (hq : IsCollisionFree q) :
    HasFDerivAt (ccPotential m) (massInnerSL m (ccVectorField m q)) q := by
  let projE := fun i : Fin n ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i
  have hquad : HasFDerivAt (fun y : Fin n → E ↦ (1 / 2) * massNormSq m y) (massInnerSL m q) q := by
    have hquad_sum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      (((projE i).hasFDerivAt (x := q)).norm_sq).const_mul (m i)
    refine (hquad_sum.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [projE, massNormSq_eq_sum]) |>.congr_fderiv ?_
    ext v
    simp only [projE, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul, massInnerSL_apply, massInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine (hquad.add (hasFDerivAt_newtonianPotential m hq)).congr_fderiv ?_
  ext v
  simp only [add_apply, massInnerSL_apply, ← massInner_add_left]
  rfl

/-- Evaluation of `fderiv ℝ (ccPotential m) q` on direction $v$ at a collision-free $q$. -/
theorem fderiv_ccPotential_apply (m : Fin n → ℝ) {q : Fin n → E} (hq : IsCollisionFree q)
    (v : Fin n → E) :
    fderiv ℝ (ccPotential m) q v = massInner m (ccVectorField m q) v := by
  rw [(hasFDerivAt_ccPotential m hq).fderiv, massInnerSL_apply]

/-- Residual inner-product evaluation of `fderiv ℝ (ccPotential m) q` at a collision-free $q$. -/
theorem fderiv_ccPotential_apply_eq_sum_inner_ccResidual (m : Fin n → ℝ) {q : Fin n → E}
    (hq : IsCollisionFree q) (v : Fin n → E) :
    fderiv ℝ (ccPotential m) q v = ∑ i, ⟪ccResidual m q i, v i⟫_ℝ := by
  rw [fderiv_ccPotential_apply m hq, massInner_ccVectorField_eq_sum_inner_ccResidual]

/-- **Variational characterization** of normalized central configurations for positive masses:
$q$ is a normalized central configuration if and only if $q$ is collision-free and is a critical
point of `ccPotential` ($DV(q) = 0$). -/
theorem isNormalizedCC_iff_fderiv_ccPotential_eq_zero {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → E} :
    IsNormalizedCC m q ↔ IsCollisionFree q ∧ fderiv ℝ (ccPotential m) q = 0 := by
  rw [isNormalizedCC_iff_ccVectorField_eq_zero]
  refine and_congr_right fun hq ↦ ⟨fun hF ↦ ?_, fun hdf ↦ ?_⟩
  · rw [(hasFDerivAt_ccPotential m hq).fderiv, hF]
    ext v
    simp
  · have hv : fderiv ℝ (ccPotential m) q (ccVectorField m q) = 0 := by simp [hdf]
    rw [fderiv_ccPotential_apply m hq, ← massNormSq_def, massNormSq_eq_zero_iff hm] at hv
    exact hv

end PotentialAndCriticalPoints

section LinearIsometryPotentialCC

variable {n : ℕ} {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear-isometry invariance of `ccPotential`. -/
@[simp, grind =]
theorem ccPotential_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin n → ℝ) (q : Fin n → F) :
    ccPotential m (ι ∘ q) = ccPotential m q := by
  rw [ccPotential_def, ccPotential_def, massNormSq_comp_linearIsometry,
    newtonianPotential_comp_linearIsometry]

end LinearIsometryPotentialCC

/-! ### Momentum conservation and center-of-mass reduction -/

section LinearMomentum

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Conservation of linear momentum** (total mutual Newtonian force vanishes):
$\sum_{i=1}^n f_i(q) = 0$. -/
theorem sum_gravForce_eq_zero (m : Fin n → ℝ) (q : Fin n → E) :
    ∑ i, gravForce m q i = 0 := by
  simp only [gravForce_eq_neg_smul_newtonianGrad, Finset.sum_neg_distrib,
    sum_smul_newtonianGrad, neg_zero]

/-- Sum of mass-weighted central-configuration residuals equals the total mass moment:
$\sum_{i=1}^n R_i(q) = \sum_{i=1}^n m_i q_i$. -/
theorem sum_ccResidual_eq_sum_smul (m : Fin n → ℝ) (q : Fin n → E) :
    ∑ i, ccResidual m q i = ∑ i, m i • q i := by
  simp only [ccResidual_apply, Finset.sum_sub_distrib, sum_gravForce_eq_zero, sub_zero]

end LinearMomentum

section AngularMomentum

variable {n : ℕ}

/-- **Conservation of planar angular momentum** (total mutual Newtonian torque vanishes):
$\sum_{i=1}^n f_i(q) \wedge q_i = 0$. -/
theorem sum_planarWedge_gravForce_eq_zero (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∑ i, planarWedge (gravForce m q i) (q i) = 0 := by
  let T : Fin n → Fin n → ℝ :=
    fun i j ↦ planarWedge ((m i * m j / ‖q i - q j‖ ^ 3) • (q i - q j)) (q i)
  have hdiag : ∀ i, T i i = 0 := fun i ↦ by simp [T]
  have hskew : ∀ i j, T j i = -T i j := fun i j ↦ by
    dsimp only [T]
    rw [mul_comm (m j) (m i), norm_sub_rev (q j) (q i), planarWedge_smul_left,
      planarWedge_smul_left, planarWedge_sub_left, planarWedge_sub_left, planarWedge_self,
      planarWedge_self, zero_sub, zero_sub, planarWedge_swap (q i) (q j)]
    ring
  have hsum : (∑ i, planarWedge (gravForce m q i) (q i)) = ∑ i, ∑ j, T i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gravForce_def, planarWedge_sum_left,
      ← Finset.add_sum_erase _ (fun j ↦ T i j) (Finset.mem_univ i), hdiag i, zero_add]
  rw [hsum]
  have hneg : (∑ i, ∑ j, T i j) = -(∑ i, ∑ j, T i j) := by
    calc ∑ i, ∑ j, T i j
        = ∑ j, ∑ i, T i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -T j i :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hskew j i
      _ = -(∑ i, ∑ j, T i j) := by simp only [Finset.sum_neg_distrib]
  linarith

/-- Total planar wedge identity $\sum_{i=1}^n q_i \wedge R_i(q) = 0$ for `ccResidual`. -/
theorem sum_planarWedge_ccResidual_eq_zero (m : Fin n → ℝ)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∑ i, planarWedge (q i) (ccResidual m q i) = 0 := by
  have hcongr : (∑ i, planarWedge (q i) (ccResidual m q i)) =
      ∑ i, planarWedge (gravForce m q i) (q i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ccResidual_apply, planarWedge_sub_right, planarWedge_smul_right, planarWedge_self,
      mul_zero, zero_sub, planarWedge_swap, neg_neg]
  rw [hcongr, sum_planarWedge_gravForce_eq_zero]

end AngularMomentum

section CenterOfMassReduction

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Position $q_{n+1}(q') = - m_{n+1}^{-1} \sum_{i=1}^n m_i q'_i$ of the last body determined by
the zero-barycenter relation $\sum_{i=1}^{n+1} m_i q_i = 0$. -/
noncomputable def comLastBody (m : Fin (n + 1) → ℝ) (q' : Fin n → E) : E :=
  -(m (Fin.last n))⁻¹ • ∑ i : Fin n, m i.castSucc • q' i

lemma comLastBody_def (m : Fin (n + 1) → ℝ) (q' : Fin n → E) :
    comLastBody m q' = -(m (Fin.last n))⁻¹ • ∑ i : Fin n, m i.castSucc • q' i := by rfl

@[simp, grind =]
lemma comLastBody_zero (m : Fin (n + 1) → ℝ) : comLastBody m (0 : Fin n → E) = 0 := by
  simp [comLastBody_def]

lemma comLastBody_add (m : Fin (n + 1) → ℝ) (q₁' q₂' : Fin n → E) :
    comLastBody m (q₁' + q₂') = comLastBody m q₁' + comLastBody m q₂' := by
  simp only [comLastBody_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma comLastBody_smul (m : Fin (n + 1) → ℝ) (c : ℝ) (q' : Fin n → E) :
    comLastBody m (c • q') = c • comLastBody m q' := by
  simp only [comLastBody_def, Pi.smul_apply]
  have hsum : (∑ i : Fin n, m i.castSucc • c • q' i) = c • ∑ i : Fin n, m i.castSucc • q' i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [hsum, smul_comm]

/-- Center-of-mass extension appending `comLastBody m q'` as the last body in
`Fin (n + 1) → E`. -/
noncomputable def comExtend (m : Fin (n + 1) → ℝ) (q' : Fin n → E) : Fin (n + 1) → E :=
  Fin.snoc q' (comLastBody m q')

lemma comExtend_def (m : Fin (n + 1) → ℝ) (q' : Fin n → E) :
    comExtend m q' = Fin.snoc q' (comLastBody m q') := by rfl

@[simp, grind =]
lemma comExtend_castSucc (m : Fin (n + 1) → ℝ) (q' : Fin n → E) (i : Fin n) :
    comExtend m q' i.castSucc = q' i := by simp [comExtend_def]

@[simp, grind =]
lemma comExtend_last (m : Fin (n + 1) → ℝ) (q' : Fin n → E) :
    comExtend m q' (Fin.last n) = comLastBody m q' := by simp [comExtend_def]

@[simp, grind =]
lemma init_comExtend (m : Fin (n + 1) → ℝ) (q' : Fin n → E) :
    Fin.init (comExtend m q') = q' := by simp [comExtend_def]

lemma comExtend_injective (m : Fin (n + 1) → ℝ) :
    Function.Injective (comExtend m : (Fin n → E) → Fin (n + 1) → E) :=
  Function.LeftInverse.injective (init_comExtend m)

@[simp, grind =]
lemma comExtend_zero (m : Fin (n + 1) → ℝ) : comExtend m (0 : Fin n → E) = 0 := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

lemma comExtend_add (m : Fin (n + 1) → ℝ) (q₁' q₂' : Fin n → E) :
    comExtend m (q₁' + q₂') = comExtend m q₁' + comExtend m q₂' := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [comLastBody_add]

lemma comExtend_smul (m : Fin (n + 1) → ℝ) (c : ℝ) (q' : Fin n → E) :
    comExtend m (c • q') = c • comExtend m q' := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [comLastBody_smul]

/-- Continuous linear map bundling `comExtend`. -/
noncomputable def comExtendCLM (m : Fin (n + 1) → ℝ) :
    (Fin n → E) →L[ℝ] (Fin (n + 1) → E) where
  toFun := comExtend m
  map_add' := comExtend_add m
  map_smul' c q' := by simpa using comExtend_smul m c q'
  cont := by
    refine continuous_pi (Fin.lastCases ?_ fun i ↦ ?_)
    · have hc : Continuous (fun q' : Fin n → E ↦
          -(m (Fin.last n))⁻¹ • ∑ i : Fin n, m i.castSucc • q' i) := by fun_prop
      simpa only [comExtend_last, comLastBody_def] using hc
    · simpa only [comExtend_castSucc] using continuous_apply i

@[simp, grind =]
lemma coe_comExtendCLM (m : Fin (n + 1) → ℝ) :
    ⇑(comExtendCLM m : (Fin n → E) →L[ℝ] (Fin (n + 1) → E)) = comExtend m := by rfl

lemma comExtendCLM_apply (m : Fin (n + 1) → ℝ) (q' : Fin n → E) :
    comExtendCLM m q' = comExtend m q' := by rfl

theorem hasFDerivAt_comExtend (m : Fin (n + 1) → ℝ) (q' : Fin n → E) :
    HasFDerivAt (comExtend m) (comExtendCLM m) q' := by
  simpa only [coe_comExtendCLM] using (comExtendCLM m).hasFDerivAt (x := q')

/-- For $m_{n+1} \ne 0$, the center-of-mass extension has vanishing total mass moment
$\sum_{j=1}^{n+1} m_j (\mathrm{comExtend}\, m\, q')_j = 0$. -/
theorem sum_smul_comExtend_eq_zero {m : Fin (n + 1) → ℝ} (hm : m (Fin.last n) ≠ 0)
    (q' : Fin n → E) :
    ∑ j : Fin (n + 1), m j • comExtend m q' j = 0 := by
  rw [Fin.sum_univ_castSucc, comExtend_last, comLastBody_def, neg_smul, smul_neg,
    smul_inv_smul₀ hm]
  simp only [comExtend_castSucc, add_neg_cancel]

/-- For $m_{n+1} \ne 0$, the center-of-mass extension has barycenter at the origin. -/
theorem barycenter_comExtend_eq_zero {m : Fin (n + 1) → ℝ} (hm : m (Fin.last n) ≠ 0)
    (q' : Fin n → E) : barycenter m (comExtend m q') = 0 := by
  rw [barycenter_def, sum_smul_comExtend_eq_zero hm, smul_zero]

/-- Reconstructing any zero-moment configuration $q : \mathrm{Fin}\, (n + 1) \to E$ from its first
$n$ bodies via `comExtend`. -/
theorem comExtend_init_of_sum_smul_eq_zero {m : Fin (n + 1) → ℝ} {q : Fin (n + 1) → E}
    (hsum : ∑ j, m j • q j = 0) (hm : m (Fin.last n) ≠ 0) :
    comExtend m (Fin.init q) = q := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [comExtend_last, comLastBody_def, neg_smul]
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast : m (Fin.last n) • q (Fin.last n) = -∑ i : Fin n, m i.castSucc • Fin.init q i :=
      eq_neg_of_add_eq_zero_right hsum
    have hinv := congr_arg ((m (Fin.last n))⁻¹ • ·) hlast
    rw [inv_smul_smul₀ hm, smul_neg] at hinv; exact hinv.symm
  · simp [Fin.init]

/-- Center-of-mass reduced central-configuration vector field
$F_{\mathrm{red}, i}(q') = F_i(\mathrm{comExtend}\, m\, q')$ for $i \in \mathrm{Fin}\, n$. -/
noncomputable def ccVectorFieldRed (m : Fin (n + 1) → ℝ) (q' : Fin n → E) : Fin n → E :=
  fun i ↦ ccVectorField m (comExtend m q') i.castSucc

lemma ccVectorFieldRed_def (m : Fin (n + 1) → ℝ) (q' : Fin n → E) :
    ccVectorFieldRed m q' = fun i ↦ ccVectorField m (comExtend m q') i.castSucc := by rfl

@[simp, grind =]
lemma ccVectorFieldRed_apply (m : Fin (n + 1) → ℝ) (q' : Fin n → E) (i : Fin n) :
    ccVectorFieldRed m q' i = ccVectorField m (comExtend m q') i.castSucc := by rfl

/-- Full residual $\tilde{R}_j(q') = R_j(\mathrm{comExtend}\, m\, q')$ evaluated along the
center-of-mass extension (`j : Fin (n + 1)`). -/
noncomputable def ccResidualTilde (m : Fin (n + 1) → ℝ) (q' : Fin n → E) : Fin (n + 1) → E :=
  ccResidual m (comExtend m q')

lemma ccResidualTilde_def (m : Fin (n + 1) → ℝ) (q' : Fin n → E) :
    ccResidualTilde m q' = ccResidual m (comExtend m q') := by rfl

@[simp, grind =]
lemma ccResidualTilde_apply (m : Fin (n + 1) → ℝ) (q' : Fin n → E) (j : Fin (n + 1)) :
    ccResidualTilde m q' j = ccResidual m (comExtend m q') j := by rfl

/-- Center-of-mass reduced residual $\tilde{R}_i(q')$ on the first $n$ bodies (`i : Fin n`). -/
noncomputable def ccResidualRed (m : Fin (n + 1) → ℝ) (q' : Fin n → E) : Fin n → E :=
  fun i ↦ ccResidualTilde m q' i.castSucc

lemma ccResidualRed_def (m : Fin (n + 1) → ℝ) (q' : Fin n → E) :
    ccResidualRed m q' = fun i ↦ ccResidualTilde m q' i.castSucc := by rfl

@[simp, grind =]
lemma ccResidualRed_apply (m : Fin (n + 1) → ℝ) (q' : Fin n → E) (i : Fin n) :
    ccResidualRed m q' i = ccResidualTilde m q' i.castSucc := by rfl

theorem ccResidualRed_apply_eq_smul_ccVectorFieldRed (m : Fin (n + 1) → ℝ) (q' : Fin n → E)
    (i : Fin n) : ccResidualRed m q' i = m i.castSucc • ccVectorFieldRed m q' i := by
  rw [ccResidualRed_apply, ccResidualTilde_apply, ccResidual_apply_eq_smul_ccVectorField,
    ccVectorFieldRed_apply]

/-- **Reduced linear-momentum identity**: for $m_{n+1} \ne 0$, the last residual along
`comExtend` equals the negative sum of the first $n$ residuals:
$\tilde{R}_{n+1}(q') = -\sum_{i=1}^n \tilde{R}_i(q')$. -/
theorem ccResidualTilde_last {m : Fin (n + 1) → ℝ} (hm : m (Fin.last n) ≠ 0) (q' : Fin n → E) :
    ccResidualTilde m q' (Fin.last n) = -∑ i : Fin n, ccResidualRed m q' i := by
  have hsum : ∑ j : Fin (n + 1), ccResidualTilde m q' j = 0 := by
    rw [ccResidualTilde_def, sum_ccResidual_eq_sum_smul, sum_smul_comExtend_eq_zero hm]
  rw [Fin.sum_univ_castSucc] at hsum; exact eq_neg_of_add_eq_zero_right hsum

/-- **Center-of-mass reduced criterion on `comExtend`**: for positive masses,
`comExtend m q'` is a normalized central configuration if and only if it is collision-free and
$F_{\mathrm{red}}(q') = 0$. -/
theorem isNormalizedCC_comExtend_iff {m : Fin (n + 1) → ℝ} (hm : ∀ j, 0 < m j) {q' : Fin n → E} :
    IsNormalizedCC m (comExtend m q') ↔
      IsCollisionFree (comExtend m q') ∧ ccVectorFieldRed m q' = 0 := by
  rw [isNormalizedCC_iff_ccVectorField_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun hF ↦ funext fun i ↦ ?_, fun hFred ↦ ?_⟩
  · simpa [ccVectorFieldRed_apply] using congr_fun hF i.castSucc
  · ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hRred : ∀ i : Fin n, ccResidualRed m q' i = 0 := fun i ↦ by
        rw [ccResidualRed_apply_eq_smul_ccVectorFieldRed, hFred, Pi.zero_apply, smul_zero]
      have hRlast : ccResidualTilde m q' (Fin.last n) = 0 := by
        rw [ccResidualTilde_last (hm (Fin.last n)).ne',
          Finset.sum_eq_zero fun i _ ↦ hRred i, neg_zero]
      rw [ccResidualTilde_apply, ccResidual_apply_eq_smul_ccVectorField] at hRlast
      exact (smul_eq_zero.mp hRlast).resolve_left (hm (Fin.last n)).ne'
    · exact congr_fun hFred i

/-- **Equivalence between the full normalized CC system and the center-of-mass reduced system**:
for positive masses, $q : \mathrm{Fin}\, (n + 1) \to E$ is a normalized central configuration if
and only if $q_{n+1} = q_{n+1}(q_1, \dots, q_n)$, $q$ is collision-free, and
$F_{\mathrm{red}}(q_1, \dots, q_n) = 0$. -/
theorem isNormalizedCC_iff_comReduced {m : Fin (n + 1) → ℝ} (hm : ∀ j, 0 < m j)
    {q : Fin (n + 1) → E} :
    IsNormalizedCC m q ↔
      q (Fin.last n) = comLastBody m (Fin.init q) ∧
        IsCollisionFree q ∧ ccVectorFieldRed m (Fin.init q) = 0 := by
  refine ⟨fun hq ↦ ?_, fun ⟨hlast, hcf, hFred⟩ ↦ ?_⟩
  · have hext : comExtend m (Fin.init q) = q :=
      comExtend_init_of_sum_smul_eq_zero hq.sum_smul_eq_zero (hm (Fin.last n)).ne'
    have hred := (isNormalizedCC_comExtend_iff hm).mp (hext.symm ▸ hq)
    refine ⟨?_, hq.isCollisionFree, hred.2⟩
    simpa [comExtend_last] using (congr_fun hext (Fin.last n)).symm
  · have hext : comExtend m (Fin.init q) = q := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [comExtend_last, hlast]
      · simp [Fin.init]
    rw [← hext]; exact (isNormalizedCC_comExtend_iff hm).mpr ⟨hext.symm ▸ hcf, hFred⟩

end CenterOfMassReduction

section LinearIsometryComReduction

variable {n : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =]
lemma comLastBody_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin (n + 1) → ℝ) (q' : Fin n → F) :
    comLastBody m (ι ∘ q') = ι (comLastBody m q') := by simp [comLastBody_def, map_sum, map_smul]

@[simp, grind =]
lemma comExtend_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin (n + 1) → ℝ) (q' : Fin n → F) :
    comExtend m (ι ∘ q') = ι ∘ comExtend m q' := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

@[simp, grind =]
lemma ccVectorFieldRed_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin (n + 1) → ℝ)
    (q' : Fin n → F) : ccVectorFieldRed m (ι ∘ q') = ι ∘ ccVectorFieldRed m q' := by
  ext i
  rw [ccVectorFieldRed_apply, comExtend_comp_linearIsometry, ccVectorField_comp_linearIsometry,
    Function.comp_apply, Function.comp_apply, ccVectorFieldRed_apply]

@[simp, grind =]
lemma ccResidualTilde_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin (n + 1) → ℝ)
    (q' : Fin n → F) : ccResidualTilde m (ι ∘ q') = ι ∘ ccResidualTilde m q' := by
  rw [ccResidualTilde_def, comExtend_comp_linearIsometry, ccResidual_comp_linearIsometry,
    ccResidualTilde_def]

@[simp, grind =]
lemma ccResidualRed_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin (n + 1) → ℝ)
    (q' : Fin n → F) : ccResidualRed m (ι ∘ q') = ι ∘ ccResidualRed m q' := by
  ext i; rw [ccResidualRed_apply, congr_fun (ccResidualTilde_comp_linearIsometry ι m q') i.castSucc,
    Function.comp_apply, Function.comp_apply, ccResidualRed_apply]

end LinearIsometryComReduction

section ReducedAngularMomentum

variable {n : ℕ}

/-- **Reduced planar angular-momentum identity**: for $m_{n+1} \ne 0$ and any reduced planar
configuration $q' : \mathrm{Fin}\, n \to \mathbb{R}^2$,
$\sum_{i=1}^n (q'_i - q_{n+1}(q')) \wedge \tilde{R}_i(q') = 0$. -/
theorem sum_planarWedge_sub_comLastBody_ccResidualRed {m : Fin (n + 1) → ℝ}
    (hm : m (Fin.last n) ≠ 0) (q' : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin n, planarWedge (q' i - comLastBody m q') (ccResidualRed m q' i) = 0 := by
  have h0 := sum_planarWedge_ccResidual_eq_zero m (comExtend m q')
  rw [Fin.sum_univ_castSucc] at h0
  simp only [comExtend_castSucc, comExtend_last, ← ccResidualTilde_apply, ← ccResidualRed_apply,
    ccResidualTilde_last hm, planarWedge_neg_right, planarWedge_sum_right] at h0
  have hsub : (∑ i : Fin n, planarWedge (q' i - comLastBody m q') (ccResidualRed m q' i)) =
      (∑ i : Fin n, planarWedge (q' i) (ccResidualRed m q' i)) +
        -(∑ i : Fin n, planarWedge (comLastBody m q') (ccResidualRed m q' i)) := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ planarWedge_sub_left _ _ _
  rw [hsub, h0]

end ReducedAngularMomentum

/-! ### Equal-mass two-body primary configuration benchmark -/

section TwoBodyBenchmark

/-- Equal two-body mass vector $m = (1/2, 1/2)$ with unit total mass. -/
noncomputable def twoBodyEqualMass : Fin 2 → ℝ := fun _ ↦ 1 / 2

lemma twoBodyEqualMass_def : twoBodyEqualMass = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by rfl

@[simp, grind =]
lemma twoBodyEqualMass_apply (i : Fin 2) : twoBodyEqualMass i = 1 / 2 := by rfl

lemma twoBodyEqualMass_pos (i : Fin 2) : 0 < twoBodyEqualMass i := by norm_num

@[simp, grind =]
lemma totalMass_twoBodyEqualMass : totalMass twoBodyEqualMass = 1 := by
  rw [totalMass_def, Fin.sum_univ_two]; norm_num

/-- Primary planar two-body configuration $q_1 = (-1/2, 0)$, $q_2 = (1/2, 0)$ of unit mutual
distance centered at the origin. -/
noncomputable def twoBodyPrimaryConfig : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![planarVec (-1 / 2) 0, planarVec (1 / 2) 0]

lemma twoBodyPrimaryConfig_def :
    twoBodyPrimaryConfig = ![planarVec (-1 / 2) 0, planarVec (1 / 2) 0] := by rfl

@[simp, grind =]
lemma twoBodyPrimaryConfig_zero : twoBodyPrimaryConfig 0 = planarVec (-1 / 2) 0 := by rfl

@[simp, grind =]
lemma twoBodyPrimaryConfig_one : twoBodyPrimaryConfig 1 = planarVec (1 / 2) 0 := by rfl

theorem isCollisionFree_twoBodyPrimaryConfig : IsCollisionFree twoBodyPrimaryConfig := by
  rw [isCollisionFree_iff]; intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · intro h; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
  · intro h; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
  · exact absurd rfl hij

private lemma erase_zero_fin2 : Finset.univ.erase (0 : Fin 2) = {1} := by
  ext i; fin_cases i <;> simp

private lemma erase_one_fin2 : Finset.univ.erase (1 : Fin 2) = {0} := by
  ext i; fin_cases i <;> simp

/-- **Two-body primary configuration theorem**: the equal-mass configuration
$q_1 = (-1/2, 0)$, $q_2 = (1/2, 0)$ with $m = (1/2, 1/2)$ is a normalized central configuration
($\lambda = 1$, $c = 0$). -/
theorem isNormalizedCC_twoBodyPrimaryConfig :
    IsNormalizedCC twoBodyEqualMass twoBodyPrimaryConfig := by
  refine isNormalizedCC_iff_ccVectorField_eq_zero.mpr ⟨isCollisionFree_twoBodyPrimaryConfig, ?_⟩
  have hnorm01 : ‖twoBodyPrimaryConfig 0 - twoBodyPrimaryConfig 1‖ = 1 := by
    rw [twoBodyPrimaryConfig_zero, twoBodyPrimaryConfig_one, planarVec_sub, norm_planarVec]
    norm_num
  have hnorm10 : ‖twoBodyPrimaryConfig 1 - twoBodyPrimaryConfig 0‖ = 1 := by
    rw [norm_sub_rev, hnorm01]
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [ccVectorField_apply, newtonianGrad_apply, erase_zero_fin2, Finset.sum_singleton, hnorm01,
      twoBodyEqualMass_apply, twoBodyPrimaryConfig_zero, twoBodyPrimaryConfig_one, planarVec_sub,
      planarVec_smul, planarVec_add, Pi.zero_apply, ← planarVec_zero]
    congr 1 <;> norm_num
  · rw [ccVectorField_apply, newtonianGrad_apply, erase_one_fin2, Finset.sum_singleton, hnorm10,
      twoBodyEqualMass_apply, twoBodyPrimaryConfig_zero, twoBodyPrimaryConfig_one, planarVec_sub,
      planarVec_smul, planarVec_add, Pi.zero_apply, ← planarVec_zero]
    congr 1 <;> norm_num

/-- Non-tautology witness (barycenter condition): translating `twoBodyPrimaryConfig` to
$((0, 0), (1, 0))$ preserves collision-freeness and mutual distance $1$, yet violates
`IsNormalizedCC` because its barycenter is $(1/2, 0) \ne 0$. -/
theorem not_isNormalizedCC_twoBodyShiftedConfig :
    ¬ IsNormalizedCC twoBodyEqualMass ![planarVec 0 0, planarVec 1 0] := by
  intro hcc
  have hb := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcc.barycenter_eq_zero
  rw [barycenter_def, totalMass_twoBodyEqualMass, Fin.sum_univ_two] at hb
  norm_num [twoBodyEqualMass_apply] at hb

/-- Non-tautology witness (unit-multiplier normalization): scaling `twoBodyPrimaryConfig` to
$((-1, 0), (1, 0))$ preserves collision-freeness and zero barycenter, yet violates
`IsNormalizedCC` because its multiplier is $\lambda = 1/8 \ne 1$. -/
theorem not_isNormalizedCC_twoBodyUnscaledConfig :
    ¬ IsNormalizedCC twoBodyEqualMass ![planarVec (-1) 0, planarVec 1 0] := by
  intro hcc
  have hF := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
    (congr_fun (isNormalizedCC_iff_ccVectorField_eq_zero.mp hcc).2 0)
  have hnorm : ‖(![planarVec (-1) 0, planarVec 1 0] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 -
      ![planarVec (-1) 0, planarVec 1 0] 1‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, planarVec_sub,
      norm_sq_planarVec]
    norm_num
  rw [ccVectorField_apply, newtonianGrad_apply, erase_zero_fin2, Finset.sum_singleton, hnorm] at hF
  simp only [twoBodyEqualMass_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, planarVec_sub, planarVec_smul, planarVec_add,
    planarVec_apply_zero, Pi.zero_apply, WithLp.ofLp_zero] at hF
  norm_num at hF

end TwoBodyBenchmark

end Papers.arxiv_2109_09110
