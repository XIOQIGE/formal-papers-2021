module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Carlisle, Kyle Hammer, Robert
   Hingtgen, Gabriel Martins, "Skateboard Tricks and Topological Flips", arXiv:2108.06307 (v1),
   https://arxiv.org/abs/2108.06307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Covering.DoubleCover
public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UnitInterval
import TauCeti.LinearAlgebra.Matrix.CrossProduct
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Quaternions, Spatial Rotations, and Covering-Space Lifting

This module formalizes the quaternion model of three-dimensional rotations, the two-sheeted
covering homomorphism from the unit three-sphere to the special orthogonal group, and general
closed-interval path and homotopy lifting for covering maps, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_06307.Sphere3`, `Papers.arxiv_2108_06307.simplyConnectedSpace_sphere3`:
  the unit three-sphere in the real quaternions and its simple connectivity.
* `Papers.arxiv_2108_06307.PureQuat`, `Papers.arxiv_2108_06307.PureQuat.mk`,
  `Papers.arxiv_2108_06307.pureQuatCoordEquiv`,
  `Papers.arxiv_2108_06307.pureQuatIsometry`, `Papers.arxiv_2108_06307.quatI`,
  `Papers.arxiv_2108_06307.quatJ`, `Papers.arxiv_2108_06307.quatK`,
  `Papers.arxiv_2108_06307.iUnit`, `Papers.arxiv_2108_06307.jUnit`,
  `Papers.arxiv_2108_06307.kUnit`: purely imaginary quaternions, coordinate identifications
  with `ℝ³`, and standard imaginary units.
* `Papers.arxiv_2108_06307.quatConjLinear`, `Papers.arxiv_2108_06307.quatConjNonzero`,
  `Papers.arxiv_2108_06307.continuous_quatConjNonzero`,
  `Papers.arxiv_2108_06307.quatConjNonzero_mul`,
  `Papers.arxiv_2108_06307.quatRotationMatrix`,
  `Papers.arxiv_2108_06307.quatRotationMatrix_mulVec`,
  `Papers.arxiv_2108_06307.quatRotationMatrix_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2108_06307.rho`, `Papers.arxiv_2108_06307.continuous_rho`,
  `Papers.arxiv_2108_06307.rho_apply_matrix`, `Papers.arxiv_2108_06307.rho_neg`:
  quaternionic conjugation action, explicit rotation matrix, and the group homomorphism
  `rho : Sphere3 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ`.
* `Papers.arxiv_2108_06307.rodrigues_formula`, `Papers.arxiv_2108_06307.rho_surjective`:
  Rodrigues' axis-angle rotation formula and surjectivity of `rho`.
* `Papers.arxiv_2108_06307.rho_eq_iff`, `Papers.arxiv_2108_06307.rho_preimage_eq_pair`,
  `Papers.arxiv_2108_06307.disjoint_sphere3_ball_neg`,
  `Papers.arxiv_2108_06307.isDoubleCover_rho`, `Papers.arxiv_2108_06307.isCoveringMap_rho`:
  antipodal fiber characterization and double-cover / covering-map structure of `rho`.
* `Papers.arxiv_2108_06307.existsUnique_path_lift_Icc`,
  `Papers.arxiv_2108_06307.existsUnique_homotopy_lift_Icc`:
  unique path lifting and unique homotopy lifting over arbitrary compact intervals `[a, b]`
  for covering maps.

## Source correspondence

* Section 4 (Quaternions and Rotations) of `arXiv:2108.06307v1`:
  - Basic quaternion identities (`quat_star_mul`, `coe_re_eq_add_star`, `im_eq_sub_star`,
    `quat_mul_star_eq_normSq`, `quat_inv_of_ne_zero`, `conj_mem_pureQuat`, `norm_conj_pureQuat`).
  - Conjugation homomorphism (`quatConjLinear`, `quatConjNonzero`, `continuous_quatConjNonzero`,
    `quatConjNonzero_mul`, `quatRotationMatrix`, `quatRotationMatrix_mulVec`,
    `quatRotationMatrix_mem_specialOrthogonalGroup`, `rho`, `continuous_rho`, `rho_apply_matrix`,
    `rho_neg`).
  - Rodrigues' formula (`rodrigues_formula`) and Corollary 1 (`rho_surjective`).
* Section 5 (Lifting Topological Flips to the 3-sphere) of `arXiv:2108.06307v1`:
  - Lemma 1 (`rho_eq_iff`, `rho_preimage_eq_pair`) and Proposition 1 (`isDoubleCover_rho`,
    `isCoveringMap_rho`, `disjoint_sphere3_ball_neg`).
  - Theorem 2 (`existsUnique_path_lift_Icc`) and Theorem 3 (`existsUnique_homotopy_lift_Icc`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set Topology
open scoped InnerProductSpace RealInnerProductSpace unitInterval

namespace Papers.arxiv_2108_06307

/-! ### The unit three-sphere and purely imaginary quaternions -/

/-- The unit three-sphere `S³` inside the real quaternion algebra `ℍ`. -/
abbrev Sphere3 : Type := Metric.sphere (0 : Quaternion ℝ) 1

/-- The unit three-sphere `S³` is simply connected, as `Module.rank ℝ (Quaternion ℝ) = 4 > 2`. -/
theorem simplyConnectedSpace_sphere3 : SimplyConnectedSpace Sphere3 :=
  TauCeti.simplyConnectedSpace_sphere (by rw [Quaternion.rank_eq_four]; norm_num) 0 zero_le_one

/-- Every point of `Sphere3` has quaternion norm `1`. -/
theorem norm_coe_sphere3 (q : Sphere3) : ‖(q : Quaternion ℝ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp q.2

/-- Every point of `Sphere3` has quaternion norm-square `1`. -/
@[scoped simp]
theorem normSq_coe_sphere3 (q : Sphere3) : Quaternion.normSq (q : Quaternion ℝ) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_coe_sphere3, mul_one]

/-- Every point of `Sphere3` is nonzero in `Quaternion ℝ`. -/
theorem coe_sphere3_ne_zero (q : Sphere3) : (q : Quaternion ℝ) ≠ 0 :=
  ne_zero_of_mem_unit_sphere q

/-- For a unit quaternion `q : Sphere3`, its multiplicative inverse equals its conjugate
`star q`. -/
theorem inv_coe_sphere3 (q : Sphere3) : (q : Quaternion ℝ)⁻¹ = star (q : Quaternion ℝ) := by
  rw [Quaternion.inv_def, normSq_coe_sphere3, inv_one, one_smul]

/-- Coercion from `Sphere3` to `Quaternion ℝ` commutes with negation. -/
@[scoped simp]
theorem coe_neg_sphere3 (q : Sphere3) : ((-q : Sphere3) : Quaternion ℝ) = -(q : Quaternion ℝ) :=
  rfl

/-- The subspace of purely imaginary real quaternions, i.e., the kernel of `re`. -/
abbrev PureQuat : Type := LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))

/-- Every purely imaginary quaternion has vanishing real part. -/
@[scoped simp]
theorem re_coe_pureQuat (v : PureQuat) : (v : Quaternion ℝ).re = 0 :=
  v.2

/-- Extensionality for purely imaginary quaternions by their three imaginary components. -/
@[scoped ext]
theorem PureQuat.ext {u v : PureQuat}
    (hi : (u : Quaternion ℝ).imI = (v : Quaternion ℝ).imI)
    (hj : (u : Quaternion ℝ).imJ = (v : Quaternion ℝ).imJ)
    (hk : (u : Quaternion ℝ).imK = (v : Quaternion ℝ).imK) : u = v :=
  Subtype.ext (Quaternion.ext _ _ (u.2.trans v.2.symm) hi hj hk)

/-- Construct a purely imaginary quaternion `x i + y j + z k`. -/
def PureQuat.mk (x y z : ℝ) : PureQuat :=
  ⟨⟨0, x, y, z⟩, rfl⟩

/-- The underlying quaternion of `PureQuat.mk x y z` is `⟨0, x, y, z⟩`. -/
@[simp]
theorem coe_pureQuat_mk (x y z : ℝ) : (PureQuat.mk x y z : Quaternion ℝ) = ⟨0, x, y, z⟩ :=
  rfl

/-- Linear equivalence identifying `PureQuat` with `Fin 3 → ℝ`. -/
def pureQuatCoordEquiv : PureQuat ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![(v : Quaternion ℝ).imI, (v : Quaternion ℝ).imJ, (v : Quaternion ℝ).imK]
  invFun x := PureQuat.mk (x 0) (x 1) (x 2)
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv v := by ext <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

/-- Forward evaluation of `pureQuatCoordEquiv`. -/
@[simp]
theorem pureQuatCoordEquiv_apply (v : PureQuat) :
    pureQuatCoordEquiv v =
      ![(v : Quaternion ℝ).imI, (v : Quaternion ℝ).imJ, (v : Quaternion ℝ).imK] :=
  rfl

/-- Inverse evaluation of `pureQuatCoordEquiv`. -/
@[simp]
theorem pureQuatCoordEquiv_symm_apply (x : Fin 3 → ℝ) :
    pureQuatCoordEquiv.symm x = PureQuat.mk (x 0) (x 1) (x 2) :=
  rfl

/-- Linear isometry equivalence identifying `PureQuat` with `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def pureQuatIsometry : PureQuat ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv := pureQuatCoordEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  norm_map' v := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, PiLp.inner_apply, Fin.sum_univ_three]
    simp_rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq]
    change √((v : Quaternion ℝ).imI ^ 2 + (v : Quaternion ℝ).imJ ^ 2 +
        (v : Quaternion ℝ).imK ^ 2) = √⟪(v : Quaternion ℝ), (v : Quaternion ℝ)⟫_ℝ
    rw [Quaternion.inner_self, Quaternion.normSq_def', re_coe_pureQuat v]
    congr 1
    ring

/-- Forward evaluation of `pureQuatIsometry`. -/
@[simp]
theorem pureQuatIsometry_apply (v : PureQuat) :
    pureQuatIsometry v =
      !₂[(v : Quaternion ℝ).imI, (v : Quaternion ℝ).imJ, (v : Quaternion ℝ).imK] :=
  rfl

/-- Inverse evaluation of `pureQuatIsometry`. -/
@[simp]
theorem pureQuatIsometry_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    pureQuatIsometry.symm x = PureQuat.mk (x 0) (x 1) (x 2) :=
  rfl

/-- The real inner product on `PureQuat` agrees with the Euclidean dot product of coordinates. -/
theorem pureQuat_inner_eq_dotProduct (u v : PureQuat) :
    ⟪u, v⟫_ℝ = pureQuatCoordEquiv u ⬝ᵥ pureQuatCoordEquiv v := by
  change ((u : Quaternion ℝ) * star (v : Quaternion ℝ)).re = _
  simp [dotProduct, Fin.sum_univ_three]

/-- Standard imaginary unit `i` in `PureQuat`. -/
def quatI : PureQuat := PureQuat.mk 1 0 0

@[simp]
theorem coe_quatI : (quatI : Quaternion ℝ) = ⟨0, 1, 0, 0⟩ := rfl

/-- Standard imaginary unit `j` in `PureQuat`. -/
def quatJ : PureQuat := PureQuat.mk 0 1 0

@[simp]
theorem coe_quatJ : (quatJ : Quaternion ℝ) = ⟨0, 0, 1, 0⟩ := rfl

/-- Standard imaginary unit `k` in `PureQuat`. -/
def quatK : PureQuat := PureQuat.mk 0 0 1

@[simp]
theorem coe_quatK : (quatK : Quaternion ℝ) = ⟨0, 0, 0, 1⟩ := rfl

/-- Standard unit quaternion `i` in `Sphere3`. -/
def iUnit : Sphere3 :=
  ⟨(quatI : Quaternion ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, Quaternion.inner_self,
      Quaternion.normSq_def']
    simp [quatI]⟩

@[simp]
theorem coe_iUnit : (iUnit : Quaternion ℝ) = ⟨0, 1, 0, 0⟩ := rfl

/-- Standard unit quaternion `j` in `Sphere3`. -/
def jUnit : Sphere3 :=
  ⟨(quatJ : Quaternion ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, Quaternion.inner_self,
      Quaternion.normSq_def']
    simp [quatJ]⟩

@[simp]
theorem coe_jUnit : (jUnit : Quaternion ℝ) = ⟨0, 0, 1, 0⟩ := rfl

/-- Standard unit quaternion `k` in `Sphere3`. -/
def kUnit : Sphere3 :=
  ⟨(quatK : Quaternion ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, Quaternion.inner_self,
      Quaternion.normSq_def']
    simp [quatK]⟩

@[simp]
theorem coe_kUnit : (kUnit : Quaternion ℝ) = ⟨0, 0, 0, 1⟩ := rfl

/-! ### Basic quaternion identities and conjugation on pure quaternions -/

/-- Quaternion conjugation reverses the order of multiplication. -/
theorem quat_star_mul (p q : Quaternion ℝ) : star (p * q) = star q * star p :=
  star_mul p q

/-- The scalar part of a quaternion in terms of the quaternion and its conjugate. -/
theorem coe_re_eq_add_star (q : Quaternion ℝ) : (q.re : Quaternion ℝ) = (q + star q) / 2 := by
  have h2 : (2 : Quaternion ℝ) = ((2 : ℝ) : Quaternion ℝ) := rfl
  rw [Quaternion.self_add_star', h2, ← Quaternion.coe_div, mul_div_cancel_left₀ _ two_ne_zero]

/-- The imaginary part of a quaternion in terms of the quaternion and its conjugate. -/
theorem im_eq_sub_star (q : Quaternion ℝ) : q.im = (q - star q) / 2 := by
  have h2 : (2 : Quaternion ℝ) = ((2 : ℝ) : Quaternion ℝ) := rfl
  rw [h2, div_eq_mul_inv, ← Quaternion.coe_inv, Quaternion.mul_coe_eq_smul]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp <;> ring

/-- Product of a quaternion with its conjugate equals its norm-square. -/
theorem quat_mul_star_eq_normSq (q : Quaternion ℝ) :
    q * star q = ((Quaternion.normSq q : ℝ) : Quaternion ℝ) :=
  Quaternion.self_mul_star q

/-- Multiplicative inverse of a nonzero quaternion in terms of its norm-square and conjugate. -/
theorem quat_inv_of_ne_zero (q : Quaternion ℝ) (hq : q ≠ 0) :
    q⁻¹ = (Quaternion.normSq q)⁻¹ • star q := by
  apply mul_left_cancel₀ hq
  rw [mul_inv_cancel₀ hq, Algebra.mul_smul_comm, Quaternion.self_mul_star, Quaternion.smul_coe,
    inv_mul_cancel₀ (Quaternion.normSq_ne_zero.mpr hq), Quaternion.coe_one]

/-- Conjugating a purely imaginary quaternion by `q` and `star q` yields a pure quaternion. -/
theorem conj_star_mem_pureQuat (q : Quaternion ℝ) (v : PureQuat) :
    q * (v : Quaternion ℝ) * star q ∈ LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) := by
  change (q * (v : Quaternion ℝ) * star q).re = 0
  rw [← Quaternion.star_eq_neg]
  simp [quat_star_mul, mul_assoc, Quaternion.star_eq_neg.mpr v.2]

/-- Conjugating a purely imaginary quaternion by a nonzero quaternion `q` yields a pure
quaternion. -/
theorem conj_mem_pureQuat {q : Quaternion ℝ} (hq : q ≠ 0) (v : PureQuat) :
    q * (v : Quaternion ℝ) * q⁻¹ ∈ LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) := by
  rw [quat_inv_of_ne_zero q hq, Algebra.mul_smul_comm]
  exact Submodule.smul_mem _ _ (conj_star_mem_pureQuat q v)

/-- Conjugation by a nonzero quaternion preserves the norm of a purely imaginary quaternion. -/
theorem norm_conj_pureQuat {q : Quaternion ℝ} (hq : q ≠ 0) (v : PureQuat) :
    ‖q * (v : Quaternion ℝ) * q⁻¹‖ = ‖(v : Quaternion ℝ)‖ := by
  rw [norm_mul, norm_mul, norm_inv, mul_right_comm ‖q‖,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_mul]

/-! ### Conjugation action, explicit rotation matrix, and homomorphism `rho` -/

/-- The `ℝ`-linear map on `ℝ³` given by `v ↦ q * v * star q` on purely imaginary quaternions. -/
def quatConjLinear (q : Quaternion ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := pureQuatCoordEquiv
    ⟨q * (pureQuatCoordEquiv.symm v : Quaternion ℝ) * star q,
      conj_star_mem_pureQuat q (pureQuatCoordEquiv.symm v)⟩
  map_add' u v := by
    rw [← pureQuatCoordEquiv.map_add]
    congr 1
    apply PureQuat.ext <;> simp [PureQuat.mk] <;> ring
  map_smul' r v := by
    rw [RingHom.id_apply, ← pureQuatCoordEquiv.map_smul]
    congr 1
    apply PureQuat.ext <;> simp [PureQuat.mk] <;> ring

/-- The `ℝ`-linear map on `ℝ³` given by conjugation `v ↦ q * v * q⁻¹` for `q ≠ 0`. -/
noncomputable def quatConjNonzero (q : Quaternion ℝ) (hq : q ≠ 0) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := pureQuatCoordEquiv
    ⟨q * (pureQuatCoordEquiv.symm v : Quaternion ℝ) * q⁻¹,
      conj_mem_pureQuat hq (pureQuatCoordEquiv.symm v)⟩
  map_add' u v := by
    rw [← pureQuatCoordEquiv.map_add]
    congr 1
    apply PureQuat.ext <;> simp [PureQuat.mk] <;> ring
  map_smul' r v := by
    rw [RingHom.id_apply, ← pureQuatCoordEquiv.map_smul]
    congr 1
    apply PureQuat.ext <;> simp [PureQuat.mk] <;> ring

/-- For nonzero `q`, `quatConjNonzero q hq` scales `quatConjLinear q` by `(normSq q)⁻¹`. -/
theorem quatConjNonzero_eq_smul_quatConjLinear (q : Quaternion ℝ) (hq : q ≠ 0) :
    quatConjNonzero q hq = (Quaternion.normSq q)⁻¹ • quatConjLinear q := by
  refine LinearMap.ext fun v ↦ ?_
  dsimp only [quatConjNonzero, quatConjLinear, LinearMap.smul_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [← pureQuatCoordEquiv.map_smul]
  congr 1
  apply Subtype.ext
  change q * (pureQuatCoordEquiv.symm v : Quaternion ℝ) * q⁻¹ =
    (Quaternion.normSq q)⁻¹ • (q * (pureQuatCoordEquiv.symm v : Quaternion ℝ) * star q)
  rw [quat_inv_of_ne_zero q hq, Algebra.mul_smul_comm]

/-- Conjugation by nonzero quaternions respects multiplication. -/
theorem quatConjNonzero_mul {p q : Quaternion ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    quatConjNonzero (p * q) (mul_ne_zero hp hq) =
      (quatConjNonzero p hp).comp (quatConjNonzero q hq) := by
  refine LinearMap.ext fun v ↦ ?_
  dsimp only [quatConjNonzero, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine congrArg pureQuatCoordEquiv (Subtype.ext ?_)
  dsimp only
  rw [pureQuatCoordEquiv.symm_apply_apply]
  dsimp only
  simp [_root_.mul_inv_rev, mul_assoc]

/-- Continuity of the conjugation linear map on nonzero quaternions into continuous linear maps. -/
theorem continuous_quatConjNonzero :
    Continuous fun q : {q : Quaternion ℝ // q ≠ 0} ↦
      (quatConjNonzero q.1 q.2).toContinuousLinearMap := by
  have hlin : Continuous fun q : Quaternion ℝ ↦
      (fun i j ↦ LinearMap.toMatrix' (quatConjLinear q) i j) := by
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    have hconj : Continuous fun q : Quaternion ℝ ↦
        q * (pureQuatCoordEquiv.symm (Pi.single j 1) : Quaternion ℝ) * star q :=
      (continuous_id.mul continuous_const).mul continuous_star
    let coord : Quaternion ℝ → Fin 3 → ℝ := fun q ↦
      pureQuatCoordEquiv ⟨q * (pureQuatCoordEquiv.symm (Pi.single j 1) : Quaternion ℝ) * star q,
        conj_star_mem_pureQuat q _⟩
    have hcoord : Continuous coord := by
      rw [continuous_pi_iff]
      intro k
      fin_cases k
      · exact Quaternion.continuous_imI.comp hconj
      · exact Quaternion.continuous_imJ.comp hconj
      · exact Quaternion.continuous_imK.comp hconj
    have heq : (fun q : Quaternion ℝ ↦ LinearMap.toMatrix' (quatConjLinear q) i j) =
        fun q ↦ coord q i :=
      funext fun q ↦ LinearMap.toMatrix'_apply (quatConjLinear q) i j
    rw [heq]
    exact (continuous_apply i).comp hcoord
  have hmat : Continuous fun q : {q : Quaternion ℝ // q ≠ 0} ↦
      LinearMap.toMatrix' (quatConjNonzero q.1 q.2) := by
    have heq : (fun q : {q : Quaternion ℝ // q ≠ 0} ↦
        LinearMap.toMatrix' (quatConjNonzero q.1 q.2)) =
        fun q : {q : Quaternion ℝ // q ≠ 0} ↦
          (Quaternion.normSq q.1)⁻¹ • LinearMap.toMatrix' (quatConjLinear q.1) := by
      ext q i j
      rw [quatConjNonzero_eq_smul_quatConjLinear q.1 q.2, map_smul]
    rw [heq]
    exact ((Quaternion.continuous_normSq.comp continuous_subtype_val).inv₀
      (fun q ↦ Quaternion.normSq_ne_zero.mpr q.2)).smul (hlin.comp continuous_subtype_val)
  let equivL : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
    LinearMap.toContinuousLinearMap.comp Matrix.toLin'.toLinearMap
  have hcomp : (fun q : {q : Quaternion ℝ // q ≠ 0} ↦
      (quatConjNonzero q.1 q.2).toContinuousLinearMap) =
      ⇑equivL ∘ fun q : {q : Quaternion ℝ // q ≠ 0} ↦
        LinearMap.toMatrix' (quatConjNonzero q.1 q.2) := by
    ext q x
    simp [equivL]
  rw [hcomp]
  exact equivL.continuous_of_finiteDimensional.comp hmat

/-- Explicit `3 × 3` rotation matrix associated to a quaternion `q`. -/
def quatRotationMatrix (q : Quaternion ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 - 2 * (q.imJ ^ 2 + q.imK ^ 2),
        2 * (q.imI * q.imJ - q.imK * q.re),
        2 * (q.imI * q.imK + q.re * q.imJ)],
      ![2 * (q.imI * q.imJ + q.imK * q.re),
        1 - 2 * (q.imI ^ 2 + q.imK ^ 2),
        2 * (q.imJ * q.imK - q.imI * q.re)],
      ![2 * (q.imI * q.imK - q.imJ * q.re),
        2 * (q.imJ * q.imK + q.re * q.imI),
        1 - 2 * (q.imI ^ 2 + q.imJ ^ 2)]]

/-- For a unit quaternion `q : Sphere3`, multiplying `quatRotationMatrix q` by the coordinates of
a pure quaternion `v` agrees with conjugation `q * v * q⁻¹`. -/
theorem quatRotationMatrix_mulVec (q : Sphere3) (v : PureQuat) :
    quatRotationMatrix q *ᵥ pureQuatCoordEquiv v =
      pureQuatCoordEquiv
        ⟨(q : Quaternion ℝ) * (v : Quaternion ℝ) * (q : Quaternion ℝ)⁻¹,
          conj_mem_pureQuat (coe_sphere3_ne_zero q) v⟩ := by
  have hq : (q : Quaternion ℝ).re ^ 2 + (q : Quaternion ℝ).imI ^ 2 +
      (q : Quaternion ℝ).imJ ^ 2 + (q : Quaternion ℝ).imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def'] using normSq_coe_sphere3 q
  ext i
  fin_cases i
  · simp only [pureQuatCoordEquiv_apply]
    rw [inv_coe_sphere3 q]
    dsimp only [quatRotationMatrix]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination -(v : Quaternion ℝ).imI * hq
  · simp only [pureQuatCoordEquiv_apply]
    rw [inv_coe_sphere3 q]
    dsimp only [quatRotationMatrix]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination -(v : Quaternion ℝ).imJ * hq
  · simp only [pureQuatCoordEquiv_apply]
    rw [inv_coe_sphere3 q]
    dsimp only [quatRotationMatrix]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination -(v : Quaternion ℝ).imK * hq

private lemma pureQuat_mul_eq (u w : PureQuat) :
    (u : Quaternion ℝ) * (w : Quaternion ℝ) =
      (-(pureQuatCoordEquiv u ⬝ᵥ pureQuatCoordEquiv w) : ℝ) +
        (pureQuatCoordEquiv.symm (pureQuatCoordEquiv u ⨯₃ pureQuatCoordEquiv w) :
          Quaternion ℝ) := by
  ext <;> simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- For every unit quaternion `q : Sphere3`, `quatRotationMatrix q` lies in `SO(3)`. -/
theorem quatRotationMatrix_mem_specialOrthogonalGroup (q : Sphere3) :
    quatRotationMatrix q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hq0 : (q : Quaternion ℝ) ≠ 0 := coe_sphere3_ne_zero q
  let conjP : PureQuat → PureQuat := fun v ↦
    ⟨(q : Quaternion ℝ) * (v : Quaternion ℝ) * (q : Quaternion ℝ)⁻¹, conj_mem_pureQuat hq0 v⟩
  have hmul : ∀ v : PureQuat, quatRotationMatrix q *ᵥ pureQuatCoordEquiv v =
      pureQuatCoordEquiv (conjP v) := fun v ↦ quatRotationMatrix_mulVec q v
  have hdot : ∀ u w : PureQuat,
      pureQuatCoordEquiv (conjP u) ⬝ᵥ pureQuatCoordEquiv (conjP w) =
        pureQuatCoordEquiv u ⬝ᵥ pureQuatCoordEquiv w := by
    intro u w
    rw [← pureQuat_inner_eq_dotProduct, ← pureQuat_inner_eq_dotProduct]
    have h1 : 4 * ⟪conjP u, conjP w⟫_ℝ = ‖conjP u + conjP w‖ ^ 2 - ‖conjP u - conjP w‖ ^ 2 := by
      linarith [norm_add_sq_real (conjP u) (conjP w), norm_sub_sq_real (conjP u) (conjP w)]
    have h2 : 4 * ⟪u, w⟫_ℝ = ‖u + w‖ ^ 2 - ‖u - w‖ ^ 2 := by
      linarith [norm_add_sq_real u w, norm_sub_sq_real u w]
    have hadd : ‖conjP u + conjP w‖ = ‖u + w‖ := by
      change ‖((conjP u + conjP w : PureQuat) : Quaternion ℝ)‖ =
        ‖((u + w : PureQuat) : Quaternion ℝ)‖
      have heq : ((conjP u + conjP w : PureQuat) : Quaternion ℝ) =
          (q : Quaternion ℝ) * ((u + w : PureQuat) : Quaternion ℝ) * (q : Quaternion ℝ)⁻¹ := by
        simp [conjP, mul_add, add_mul]
      rw [heq, norm_conj_pureQuat hq0 (u + w)]
    have hsub : ‖conjP u - conjP w‖ = ‖u - w‖ := by
      change ‖((conjP u - conjP w : PureQuat) : Quaternion ℝ)‖ =
        ‖((u - w : PureQuat) : Quaternion ℝ)‖
      have heq : ((conjP u - conjP w : PureQuat) : Quaternion ℝ) =
          (q : Quaternion ℝ) * ((u - w : PureQuat) : Quaternion ℝ) * (q : Quaternion ℝ)⁻¹ := by
        simp [conjP, mul_sub, sub_mul]
      rw [heq, norm_conj_pureQuat hq0 (u - w)]
    rw [hadd, hsub] at h1
    linarith
  have horth : quatRotationMatrix q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec]
    intro x y
    have hx : x = pureQuatCoordEquiv (pureQuatCoordEquiv.symm x) :=
      (pureQuatCoordEquiv.apply_symm_apply x).symm
    have hy : y = pureQuatCoordEquiv (pureQuatCoordEquiv.symm y) :=
      (pureQuatCoordEquiv.apply_symm_apply y).symm
    rw [hx, hy, hmul, hmul, hdot]
  have hcross : ∀ x y : Fin 3 → ℝ,
      quatRotationMatrix q *ᵥ (x ⨯₃ y) =
        (quatRotationMatrix q *ᵥ x) ⨯₃ (quatRotationMatrix q *ᵥ y) := by
    intro x y
    let u := pureQuatCoordEquiv.symm x
    let w := pureQuatCoordEquiv.symm y
    have hx : x = pureQuatCoordEquiv u := (pureQuatCoordEquiv.apply_symm_apply x).symm
    have hy : y = pureQuatCoordEquiv w := (pureQuatCoordEquiv.apply_symm_apply y).symm
    rw [hx, hy, hmul u, hmul w]
    have hprod : ((conjP u : Quaternion ℝ) * (conjP w : Quaternion ℝ)) =
        (q : Quaternion ℝ) * ((u : Quaternion ℝ) * (w : Quaternion ℝ)) *
          (q : Quaternion ℝ)⁻¹ := by
      simp only [conjP, mul_assoc]
      rw [← mul_assoc (q : Quaternion ℝ)⁻¹ (q : Quaternion ℝ), inv_mul_cancel₀ hq0, one_mul]
    rw [pureQuat_mul_eq u w, pureQuat_mul_eq (conjP u) (conjP w), mul_add, add_mul] at hprod
    have hreal : ∀ r : ℝ, (q : Quaternion ℝ) * (r : Quaternion ℝ) * (q : Quaternion ℝ)⁻¹ =
        (r : Quaternion ℝ) := fun r ↦ by
      rw [← Quaternion.coe_commutes, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
    have hreal1 := hreal (-(pureQuatCoordEquiv u ⬝ᵥ pureQuatCoordEquiv w))
    rw [hreal1] at hprod
    have him : (pureQuatCoordEquiv.symm (pureQuatCoordEquiv (conjP u) ⨯₃
        pureQuatCoordEquiv (conjP w)) : Quaternion ℝ) =
        (q : Quaternion ℝ) *
          (pureQuatCoordEquiv.symm (pureQuatCoordEquiv u ⨯₃ pureQuatCoordEquiv w) :
            Quaternion ℝ) * (q : Quaternion ℝ)⁻¹ := by
      have hsub := congrArg (· - ((-(pureQuatCoordEquiv u ⬝ᵥ pureQuatCoordEquiv w) : ℝ) :
          Quaternion ℝ)) hprod
      rw [hdot u w, add_sub_cancel_left, add_sub_cancel_left] at hsub
      exact hsub
    have hcoe : pureQuatCoordEquiv.symm
        (pureQuatCoordEquiv (conjP u) ⨯₃ pureQuatCoordEquiv (conjP w)) =
        conjP (pureQuatCoordEquiv.symm (pureQuatCoordEquiv u ⨯₃ pureQuatCoordEquiv w)) :=
      Subtype.ext him
    have hmul_uw := hmul (pureQuatCoordEquiv.symm (pureQuatCoordEquiv u ⨯₃ pureQuatCoordEquiv w))
    rw [pureQuatCoordEquiv.apply_symm_apply] at hmul_uw
    rw [hmul_uw, ← hcoe, pureQuatCoordEquiv.apply_symm_apply]
  exact ⟨horth, Matrix.det_eq_one_of_mulVec_cross
    (Matrix.UnitaryGroup.det_isUnit ⟨_, horth⟩) hcross⟩

/-- The double-cover group homomorphism `rho : Sphere3 →* SO(3)` acting on `ℝ³` by
`v ↦ q * v * q⁻¹`. -/
def rho : Sphere3 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun q := ⟨quatRotationMatrix q, quatRotationMatrix_mem_specialOrthogonalGroup q⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    rcases i with ⟨i, hi_lt⟩
    rcases j with ⟨j, hj_lt⟩
    interval_cases i <;> interval_cases j <;>
      dsimp only [quatRotationMatrix, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, OneMemClass.coe_one, Matrix.one_apply] <;>
      norm_num
  map_mul' p q := by
    apply Subtype.ext
    refine Matrix.ext_of_mulVec_single fun i ↦ ?_
    let v := pureQuatCoordEquiv.symm (Pi.single i 1)
    have hv : Pi.single i (1 : ℝ) = pureQuatCoordEquiv v :=
      (pureQuatCoordEquiv.apply_symm_apply _).symm
    rw [hv]
    change quatRotationMatrix (p * q) *ᵥ pureQuatCoordEquiv v =
      (quatRotationMatrix p * quatRotationMatrix q) *ᵥ pureQuatCoordEquiv v
    have hpq : quatRotationMatrix (p * q) *ᵥ pureQuatCoordEquiv v =
        pureQuatCoordEquiv
          ⟨((p * q : Sphere3) : Quaternion ℝ) * (v : Quaternion ℝ) *
              ((p * q : Sphere3) : Quaternion ℝ)⁻¹,
            conj_mem_pureQuat (coe_sphere3_ne_zero (p * q)) v⟩ :=
      quatRotationMatrix_mulVec (p * q) v
    rw [hpq, ← Matrix.mulVec_mulVec, quatRotationMatrix_mulVec q v, quatRotationMatrix_mulVec p]
    congr 1
    ext <;> simp [_root_.mul_inv_rev, mul_assoc]

/-- The underlying `3 × 3` matrix of `rho q` is `quatRotationMatrix q`. -/
@[simp]
theorem rho_apply_matrix (q : Sphere3) :
    (rho q : Matrix (Fin 3) (Fin 3) ℝ) = quatRotationMatrix q :=
  rfl

/-- Action of `rho q` on `pureQuatCoordEquiv v` equals conjugation `q * v * q⁻¹`. -/
theorem rho_mulVec (q : Sphere3) (v : PureQuat) :
    (rho q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv v =
      pureQuatCoordEquiv
        ⟨(q : Quaternion ℝ) * (v : Quaternion ℝ) * (q : Quaternion ℝ)⁻¹,
          conj_mem_pureQuat (coe_sphere3_ne_zero q) v⟩ :=
  quatRotationMatrix_mulVec q v

/-- The homomorphism `rho : Sphere3 →* SO(3)` is continuous. -/
theorem continuous_rho : Continuous rho := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  have hre : Continuous fun q : Sphere3 ↦ (q : Quaternion ℝ).re :=
    Quaternion.continuous_re.comp continuous_subtype_val
  have hi : Continuous fun q : Sphere3 ↦ (q : Quaternion ℝ).imI :=
    Quaternion.continuous_imI.comp continuous_subtype_val
  have hj : Continuous fun q : Sphere3 ↦ (q : Quaternion ℝ).imJ :=
    Quaternion.continuous_imJ.comp continuous_subtype_val
  have hk : Continuous fun q : Sphere3 ↦ (q : Quaternion ℝ).imK :=
    Quaternion.continuous_imK.comp continuous_subtype_val
  rcases i with ⟨i, hi_lt⟩
  rcases j with ⟨j, hj_lt⟩
  interval_cases i <;> interval_cases j <;>
    dsimp only [Function.comp_def, rho_apply_matrix, quatRotationMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

/-- Antipodal unit quaternions `q` and `-q` induce the same spatial rotation under `rho`. -/
@[simp]
theorem rho_neg (q : Sphere3) : rho (-q) = rho q := by
  apply Subtype.ext
  ext i j
  dsimp only [rho_apply_matrix, quatRotationMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-! ### Rodrigues' formula and surjectivity of `rho` -/

/-- Unit quaternion `cos θ + sin θ • u` associated to a unit axis `u : PureQuat` and angle `θ`. -/
noncomputable def unitQuatAxisAngle (u : PureQuat) (hu : ‖(u : Quaternion ℝ)‖ = 1) (θ : ℝ) :
    Sphere3 :=
  ⟨(Real.cos θ : Quaternion ℝ) + Real.sin θ • (u : Quaternion ℝ), by
    have hu_sq : (u : Quaternion ℝ).imI ^ 2 + (u : Quaternion ℝ).imJ ^ 2 +
        (u : Quaternion ℝ).imK ^ 2 = 1 := by
      have hnorm : Quaternion.normSq (u : Quaternion ℝ) = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, hu, mul_one]
      simpa [Quaternion.normSq_def', re_coe_pureQuat u] using hnorm
    have hnsq : Quaternion.normSq ((Real.cos θ : Quaternion ℝ) + Real.sin θ • (u : Quaternion ℝ)) =
        1 := by
      rw [Quaternion.normSq_def']
      simp only [Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, re_coe_pureQuat u,
        Quaternion.imI_add, Quaternion.imI_coe, zero_add, Quaternion.imI_smul, smul_eq_mul,
        Quaternion.imJ_add, Quaternion.imJ_coe, Quaternion.imJ_smul,
        Quaternion.imK_add, Quaternion.imK_coe, Quaternion.imK_smul]
      calc
        (Real.cos θ + Real.sin θ * 0) ^ 2 + (Real.sin θ * (u : Quaternion ℝ).imI) ^ 2 +
            (Real.sin θ * (u : Quaternion ℝ).imJ) ^ 2 +
            (Real.sin θ * (u : Quaternion ℝ).imK) ^ 2
          = Real.cos θ ^ 2 + Real.sin θ ^ 2 * ((u : Quaternion ℝ).imI ^ 2 +
              (u : Quaternion ℝ).imJ ^ 2 + (u : Quaternion ℝ).imK ^ 2) := by ring
        _ = Real.cos θ ^ 2 + Real.sin θ ^ 2 * 1 := by rw [hu_sq]
        _ = 1 := by rw [mul_one, Real.cos_sq_add_sin_sq]
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, Quaternion.inner_self, hnsq,
      Real.sqrt_one]⟩

/-- **Rodrigues' rotation formula**: conjugating a pure quaternion `v` by `cos θ + sin θ • u`
(for a unit imaginary quaternion `u`) rotates `v` by angle `2 * θ` around `u`. -/
theorem rodrigues_formula (u : PureQuat) (hu : ‖(u : Quaternion ℝ)‖ = 1) (θ : ℝ)
    (v : PureQuat) :
    let q : Sphere3 := unitQuatAxisAngle u hu θ
    pureQuatCoordEquiv
        ⟨(q : Quaternion ℝ) * (v : Quaternion ℝ) * (q : Quaternion ℝ)⁻¹,
          conj_mem_pureQuat (coe_sphere3_ne_zero q) v⟩ =
      Real.cos (2 * θ) • (pureQuatCoordEquiv v - ⟪v, u⟫_ℝ • pureQuatCoordEquiv u) +
        Real.sin (2 * θ) • (pureQuatCoordEquiv u ⨯₃ pureQuatCoordEquiv v) +
        ⟪v, u⟫_ℝ • pureQuatCoordEquiv u := by
  intro q
  have hu_sq : (u : Quaternion ℝ).imI ^ 2 + (u : Quaternion ℝ).imJ ^ 2 +
      (u : Quaternion ℝ).imK ^ 2 = 1 := by
    have hnorm : Quaternion.normSq (u : Quaternion ℝ) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hu, mul_one]
    simpa [Quaternion.normSq_def', re_coe_pureQuat u] using hnorm
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [pureQuat_inner_eq_dotProduct]
  ext i
  rcases i with ⟨i, hi_lt⟩
  interval_cases i
  · simp only [pureQuatCoordEquiv_apply, Fin.zero_eta, Matrix.cons_val_zero]
    rw [inv_coe_sphere3 q]
    dsimp only [q, unitQuatAxisAngle]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cross_apply,
      dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, re_coe_pureQuat u,
      re_coe_pureQuat v,
      Quaternion.imI_add, Quaternion.imI_coe, zero_add, Quaternion.imI_smul,
      Quaternion.imJ_add, Quaternion.imJ_coe, Quaternion.imJ_smul,
      Quaternion.imK_add, Quaternion.imK_coe, Quaternion.imK_smul,
      Real.cos_two_mul, Real.sin_two_mul]
    linear_combination
      (2 * (u : Quaternion ℝ).imI * ((u : Quaternion ℝ).imI * (v : Quaternion ℝ).imI +
        (u : Quaternion ℝ).imJ * (v : Quaternion ℝ).imJ +
        (u : Quaternion ℝ).imK * (v : Quaternion ℝ).imK) -
        (v : Quaternion ℝ).imI) * hcs -
      (Real.sin θ ^ 2 * (v : Quaternion ℝ).imI) * hu_sq
  · simp only [pureQuatCoordEquiv_apply, Fin.mk_one, Matrix.cons_val_one]
    rw [inv_coe_sphere3 q]
    dsimp only [q, unitQuatAxisAngle]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cross_apply,
      dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, re_coe_pureQuat u,
      re_coe_pureQuat v,
      Quaternion.imI_add, Quaternion.imI_coe, zero_add, Quaternion.imI_smul,
      Quaternion.imJ_add, Quaternion.imJ_coe, Quaternion.imJ_smul,
      Quaternion.imK_add, Quaternion.imK_coe, Quaternion.imK_smul,
      Real.cos_two_mul, Real.sin_two_mul]
    linear_combination
      (2 * (u : Quaternion ℝ).imJ * ((u : Quaternion ℝ).imI * (v : Quaternion ℝ).imI +
        (u : Quaternion ℝ).imJ * (v : Quaternion ℝ).imJ +
        (u : Quaternion ℝ).imK * (v : Quaternion ℝ).imK) -
        (v : Quaternion ℝ).imJ) * hcs -
      (Real.sin θ ^ 2 * (v : Quaternion ℝ).imJ) * hu_sq
  · simp only [pureQuatCoordEquiv_apply, Fin.reduceFinMk, Matrix.cons_val]
    rw [inv_coe_sphere3 q]
    dsimp only [q, unitQuatAxisAngle]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cross_apply,
      dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, re_coe_pureQuat u,
      re_coe_pureQuat v,
      Quaternion.imI_add, Quaternion.imI_coe, zero_add, Quaternion.imI_smul,
      Quaternion.imJ_add, Quaternion.imJ_coe, Quaternion.imJ_smul,
      Quaternion.imK_add, Quaternion.imK_coe, Quaternion.imK_smul,
      Real.cos_two_mul, Real.sin_two_mul]
    linear_combination
      (2 * (u : Quaternion ℝ).imK * ((u : Quaternion ℝ).imI * (v : Quaternion ℝ).imI +
        (u : Quaternion ℝ).imJ * (v : Quaternion ℝ).imJ +
        (u : Quaternion ℝ).imK * (v : Quaternion ℝ).imK) -
        (v : Quaternion ℝ).imK) * hcs -
      (Real.sin θ ^ 2 * (v : Quaternion ℝ).imK) * hu_sq

private lemma det_sub_one_eq_zero_of_mem_so3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : (M - 1).det = 0 := by
  have horth : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM.1
  have hdet : M.det = 1 := hM.2
  have hprod : (M - 1) * Mᵀ = -(M - 1)ᵀ := by
    rw [sub_mul, one_mul, horth, Matrix.transpose_sub, Matrix.transpose_one, neg_sub]
  have hdet_eq : ((M - 1) * Mᵀ).det = (-(M - 1)ᵀ).det := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_transpose, hdet, mul_one, Matrix.det_neg, Fintype.card_fin,
    Matrix.det_transpose] at hdet_eq
  linarith

private lemma exists_unit_fixed_vec_of_mem_so3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ M *ᵥ u = u := by
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (det_sub_one_eq_zero_of_mem_so3 hM)
  have hM_w : M *ᵥ w = w :=
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hw)
  have hpos : 0 < w ⬝ᵥ w := by
    have hnonneg : 0 ≤ w ⬝ᵥ w := by
      simp only [dotProduct, Fin.sum_univ_three, ← sq]
      positivity
    refine lt_of_le_of_ne hnonneg fun heq ↦ hw0 ?_
    have h0 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using heq.symm
    ext i
    fin_cases i <;> dsimp <;> exact eq_zero_of_pow_eq_zero (n := 2) (by nlinarith)
  let r : ℝ := √(w ⬝ᵥ w)
  refine ⟨r⁻¹ • w, ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [Matrix.mulVec_smul, hM_w]

private lemma exists_orthonormal_pair_perp {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    ∃ e₁ e₂ : Fin 3 → ℝ, e₁ ⬝ᵥ e₁ = 1 ∧ u ⬝ᵥ e₁ = 0 ∧ e₂ = u ⨯₃ e₁ ∧
      e₂ ⬝ᵥ e₂ = 1 ∧ u ⬝ᵥ e₂ = 0 ∧ e₁ ⬝ᵥ e₂ = 0 ∧ u ⨯₃ e₂ = -e₁ := by
  have hex : ∃ w₁ : Fin 3 → ℝ, u ⬝ᵥ w₁ = 0 ∧ 0 < w₁ ⬝ᵥ w₁ := by
    by_cases h0 : u ⨯₃ Pi.single 0 1 = 0
    · refine ⟨u ⨯₃ Pi.single 1 1, dot_self_cross _ _, ?_⟩
      have h1 : (u ⨯₃ Pi.single 1 (1 : ℝ)) ⬝ᵥ (u ⨯₃ Pi.single 1 1) = u 0 ^ 2 + u 2 ^ 2 := by
        simp [cross_apply, dotProduct, Fin.sum_univ_three]
        ring
      have h0' : u 1 = 0 ∧ u 2 = 0 := by
        have hcomp1 := congrFun h0 1
        have hcomp2 := congrFun h0 2
        simp [cross_apply] at hcomp1 hcomp2
        exact ⟨by linarith, by linarith⟩
      have hu0 : u 0 ^ 2 = 1 := by
        have hdot : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three, sq] using hu
        rw [h0'.1, h0'.2] at hdot
        linarith
      rw [h1]
      linarith [sq_nonneg (u 2)]
    · refine ⟨u ⨯₃ Pi.single 0 1, dot_self_cross _ _, ?_⟩
      have hnonneg : 0 ≤ (u ⨯₃ Pi.single 0 (1 : ℝ)) ⬝ᵥ (u ⨯₃ Pi.single 0 1) := by
        simp only [dotProduct, Fin.sum_univ_three, ← sq]
        positivity
      refine lt_of_le_of_ne hnonneg fun heq ↦ h0 ?_
      have h1 : (u ⨯₃ Pi.single 0 (1 : ℝ)) ⬝ᵥ (u ⨯₃ Pi.single 0 1) = u 1 ^ 2 + u 2 ^ 2 := by
        simp [cross_apply, dotProduct, Fin.sum_univ_three]
        ring
      rw [← heq] at h1
      ext i
      fin_cases i <;> simp [cross_apply] <;> nlinarith
  obtain ⟨w₁, huw₁, hw₁⟩ := hex
  let r : ℝ := √(w₁ ⬝ᵥ w₁)
  let e₁ : Fin 3 → ℝ := r⁻¹ • w₁
  have he₁_norm : e₁ ⬝ᵥ e₁ = 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hw₁.le, inv_mul_cancel₀ hw₁.ne']
  have hue₁ : u ⬝ᵥ e₁ = 0 := by
    simp [e₁, dotProduct_smul, smul_eq_mul, huw₁]
  let e₂ : Fin 3 → ℝ := u ⨯₃ e₁
  have hue₂ : u ⬝ᵥ e₂ = 0 := dot_self_cross u e₁
  have he₁e₂ : e₁ ⬝ᵥ e₂ = 0 := dot_cross_self u e₁
  have he₂_norm : e₂ ⬝ᵥ e₂ = 1 := by
    rw [cross_dot_cross, hu, he₁_norm, hue₁]
    norm_num
  have hcross2 : u ⨯₃ e₂ = -e₁ := by
    rw [show e₂ = u ⨯₃ e₁ from rfl, cross_cross_eq_smul_sub_smul', hue₁, hu, one_smul,
      zero_smul, zero_sub]
  exact ⟨e₁, e₂, he₁_norm, hue₁, rfl, he₂_norm, hue₂, he₁e₂, hcross2⟩

private lemma orthonormal_basis_expansion {e₁ e₂ u : Fin 3 → ℝ}
    (he₁ : e₁ ⬝ᵥ e₁ = 1) (he₂ : e₂ ⬝ᵥ e₂ = 1) (hu : u ⬝ᵥ u = 1)
    (h12 : e₁ ⬝ᵥ e₂ = 0) (h1u : e₁ ⬝ᵥ u = 0) (h2u : e₂ ⬝ᵥ u = 0) (x : Fin 3 → ℝ) :
    x = (x ⬝ᵥ e₁) • e₁ + (x ⬝ᵥ e₂) • e₂ + (x ⬝ᵥ u) • u := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e₁, e₂, u]
  have hBBt : B * Bᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] at he₁ he₂ hu h12 h1u h2u ⊢ <;>
      linarith
  have hBtB : Bᵀ * B = 1 := mul_eq_one_comm.mp hBBt
  have hx : (Bᵀ * B) *ᵥ x = x := by rw [hBtB, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec] at hx
  ext i
  have hxi := congrFun hx i
  fin_cases i <;>
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hxi ⊢ <;>
    linarith

private lemma exists_angle_of_sq_add_sq_eq_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hs_sq : 1 - c ^ 2 = s ^ 2 := by linarith
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [Real.sin_arccos, hs_sq, Real.sqrt_sq hs]
  · push Not at hs
    refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hc1 hc2]
    · have hneg : √((-s) ^ 2) = -s := Real.sqrt_sq (by linarith)
      rw [Real.sin_neg, Real.sin_arccos, hs_sq, show s ^ 2 = (-s) ^ 2 by ring, hneg, neg_neg]

/-- **Surjectivity of `rho`**: every special orthogonal `3 × 3` matrix is the rotation image
`rho q` of some unit quaternion `q : Sphere3`. -/
theorem rho_surjective : Function.Surjective rho := by
  intro A
  let M : Matrix (Fin 3) (Fin 3) ℝ := A
  obtain ⟨u, hu_norm, hMu⟩ := exists_unit_fixed_vec_of_mem_so3 A.2
  obtain ⟨e₁, e₂, he₁_norm, hue₁, he₂_def, he₂_norm, hue₂, he₁e₂, hcross2⟩ :=
    exists_orthonormal_pair_perp hu_norm
  have he₁u : e₁ ⬝ᵥ u = 0 := dotProduct_comm u e₁ ▸ hue₁
  have he₂u : e₂ ⬝ᵥ u = 0 := dotProduct_comm u e₂ ▸ hue₂
  have horth : ∀ x y : Fin 3 → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y :=
    Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp A.2.1
  have hMe₁_u : (M *ᵥ e₁) ⬝ᵥ u = 0 := by
    calc
      (M *ᵥ e₁) ⬝ᵥ u = (M *ᵥ e₁) ⬝ᵥ (M *ᵥ u) := by rw [hMu]
      _ = e₁ ⬝ᵥ u := horth e₁ u
      _ = 0 := he₁u
  let c : ℝ := (M *ᵥ e₁) ⬝ᵥ e₁
  let s : ℝ := (M *ᵥ e₁) ⬝ᵥ e₂
  have hMe₁_exp : M *ᵥ e₁ = c • e₁ + s • e₂ := by
    have hexp := orthonormal_basis_expansion he₁_norm he₂_norm hu_norm he₁e₂ he₁u he₂u (M *ᵥ e₁)
    simpa [c, s, hMe₁_u] using hexp
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hnorm1 : (M *ᵥ e₁) ⬝ᵥ (M *ᵥ e₁) = 1 := (horth e₁ e₁).trans he₁_norm
    rw [hMe₁_exp] at hnorm1
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      he₁_norm, he₂_norm, he₁e₂, dotProduct_comm e₂ e₁] at hnorm1
    linarith
  have hMe₂_exp : M *ᵥ e₂ = -s • e₁ + c • e₂ := by
    have hcrossA := Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup A.2 u e₁
    change (M *ᵥ u) ⨯₃ (M *ᵥ e₁) = M *ᵥ (u ⨯₃ e₁) at hcrossA
    rw [he₂_def, ← hcrossA, hMu, hMe₁_exp, map_add, map_smul, map_smul, ← he₂_def, hcross2]
    ext i
    simp
    ring
  obtain ⟨φ, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one hcs
  let θ : ℝ := φ / 2
  have h2θ : 2 * θ = φ := mul_div_cancel₀ φ two_ne_zero
  let uQ : PureQuat := pureQuatCoordEquiv.symm u
  have huQ_norm : ‖(uQ : Quaternion ℝ)‖ = 1 := by
    have hnsq : Quaternion.normSq (uQ : Quaternion ℝ) = 1 := by
      rw [Quaternion.normSq_def']
      simpa [uQ, dotProduct, Fin.sum_univ_three, sq] using hu_norm
    rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, hnsq, Real.sqrt_one]
  let q : Sphere3 := unitQuatAxisAngle uQ huQ_norm θ
  refine ⟨q, Subtype.ext (Matrix.ext_of_mulVec_single fun i ↦ ?_)⟩
  have hrod : ∀ x : Fin 3 → ℝ, (rho q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x =
      c • (x - (x ⬝ᵥ u) • u) + s • (u ⨯₃ x) + (x ⬝ᵥ u) • u := by
    intro x
    let v := pureQuatCoordEquiv.symm x
    have hx : x = pureQuatCoordEquiv v := (pureQuatCoordEquiv.apply_symm_apply x).symm
    rw [hx, rho_mulVec, rodrigues_formula uQ huQ_norm θ v, h2θ, hcos, hsin,
      pureQuat_inner_eq_dotProduct, pureQuatCoordEquiv.apply_symm_apply]
    simp only [uQ, pureQuatCoordEquiv.apply_symm_apply]
  have hact_u : (rho q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u = M *ᵥ u := by
    rw [hrod u, hu_norm, one_smul, sub_self, smul_zero, cross_self, smul_zero, add_zero, zero_add,
      hMu]
  have hact_e₁ : (rho q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e₁ = M *ᵥ e₁ := by
    simp only [hrod e₁, he₁u, zero_smul, sub_zero, add_zero, ← he₂_def, hMe₁_exp]
  have hact_e₂ : (rho q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e₂ = M *ᵥ e₂ := by
    simp only [hrod e₂, he₂u, zero_smul, sub_zero, add_zero, hcross2, smul_neg, hMe₂_exp]
    module
  have hexp := orthonormal_basis_expansion he₁_norm he₂_norm hu_norm he₁e₂ he₁u he₂u
    (Pi.single i 1)
  rw [hexp]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hact_e₁, hact_e₂, hact_u]
  rfl

/-! ### Fibers and double-cover property of `rho` -/

/-- Two unit quaternions induce the same spatial rotation under `rho` if and only if they are
equal or antipodal. -/
theorem rho_eq_iff (p q : Sphere3) : rho p = rho q ↔ p = q ∨ p = -q := by
  refine ⟨fun hpq ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ rfl) (fun h2 ↦ h2 ▸ rho_neg q)⟩
  let r : Sphere3 := q⁻¹ * p
  have hr_one : rho r = 1 := by
    rw [map_mul, map_inv, hpq, inv_mul_cancel]
  have hcomm : ∀ v : PureQuat,
      (r : Quaternion ℝ) * (v : Quaternion ℝ) = (v : Quaternion ℝ) * (r : Quaternion ℝ) := by
    intro v
    have hv := rho_mulVec r v
    rw [hr_one, OneMemClass.coe_one, Matrix.one_mulVec] at hv
    have hv' := pureQuatCoordEquiv.injective hv.symm
    have hqeq : (r : Quaternion ℝ) * (v : Quaternion ℝ) * (r : Quaternion ℝ)⁻¹ =
        (v : Quaternion ℝ) := congrArg Subtype.val hv'
    calc
      (r : Quaternion ℝ) * (v : Quaternion ℝ)
        = (r : Quaternion ℝ) * (v : Quaternion ℝ) *
            ((r : Quaternion ℝ)⁻¹ * (r : Quaternion ℝ)) := by
          rw [inv_mul_cancel₀ (coe_sphere3_ne_zero r), mul_one]
      _ = ((r : Quaternion ℝ) * (v : Quaternion ℝ) * (r : Quaternion ℝ)⁻¹) *
            (r : Quaternion ℝ) := by rw [← mul_assoc _ _ (r : Quaternion ℝ)]
      _ = (v : Quaternion ℝ) * (r : Quaternion ℝ) := by rw [hqeq]
  have hi := hcomm quatI
  have hj := hcomm quatJ
  have himI : (r : Quaternion ℝ).imI = 0 := by
    have hk := congrArg QuaternionAlgebra.imK hj
    simp [quatJ] at hk
    linarith
  have himJ : (r : Quaternion ℝ).imJ = 0 := by
    have hk := congrArg QuaternionAlgebra.imK hi
    simp [quatI] at hk
    linarith
  have himK : (r : Quaternion ℝ).imK = 0 := by
    have hj' := congrArg QuaternionAlgebra.imJ hi
    simp [quatI] at hj'
    linarith
  have hre_sq : (r : Quaternion ℝ).re ^ 2 = 1 := by
    have hnorm := normSq_coe_sphere3 r
    rw [Quaternion.normSq_def', himI, himJ, himK] at hnorm
    linarith
  rcases sq_eq_one_iff.mp hre_sq with hre | hre
  · left
    have hr1 : r = 1 := by
      ext <;> simp [hre, himI, himJ, himK]
    calc
      p = q * (q⁻¹ * p) := (mul_inv_cancel_left q p).symm
      _ = q * r := rfl
      _ = q := by rw [hr1, mul_one]
  · right
    have hrneg : r = -1 := by
      ext <;> simp [hre, himI, himJ, himK]
    calc
      p = q * (q⁻¹ * p) := (mul_inv_cancel_left q p).symm
      _ = q * r := rfl
      _ = -q := by rw [hrneg, mul_neg_one]

/-- The preimage of `{rho q}` under `rho` is the antipodal pair `{q, -q}`. -/
theorem rho_preimage_eq_pair (q : Sphere3) : rho ⁻¹' {rho q} = {q, -q} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, rho_eq_iff]

/-- The unit open balls of radius `1` around antipodal points `q₀` and `-q₀` in `Sphere3` are
disjoint. -/
theorem disjoint_sphere3_ball_neg (q₀ : Sphere3) :
    Disjoint {q : Sphere3 | ‖(q : Quaternion ℝ) - q₀‖ < 1}
      {q : Sphere3 | ‖(q : Quaternion ℝ) - (-q₀)‖ < 1} := by
  rw [Set.disjoint_left]
  intro q hq1 hq2
  have h1 : ‖(q : Quaternion ℝ) - (q₀ : Quaternion ℝ)‖ < 1 := hq1
  have h2 : ‖(q : Quaternion ℝ) - -(q₀ : Quaternion ℝ)‖ < 1 := hq2
  have htwo : (2 : ℝ) ≤ ‖(q : Quaternion ℝ) - (q₀ : Quaternion ℝ)‖ +
      ‖(q : Quaternion ℝ) - -(q₀ : Quaternion ℝ)‖ := by
    calc
      (2 : ℝ) = 2 * ‖(q₀ : Quaternion ℝ)‖ := by rw [norm_coe_sphere3, mul_one]
      _ = ‖(2 : ℝ) • (q₀ : Quaternion ℝ)‖ := by
          rw [norm_smul, Real.norm_ofNat]
      _ = ‖((q₀ : Quaternion ℝ) - (q : Quaternion ℝ)) +
            ((q : Quaternion ℝ) - -(q₀ : Quaternion ℝ))‖ := by
          congr 1
          rw [two_smul]
          abel
      _ ≤ ‖(q₀ : Quaternion ℝ) - (q : Quaternion ℝ)‖ +
            ‖(q : Quaternion ℝ) - -(q₀ : Quaternion ℝ)‖ := norm_add_le _ _
      _ = ‖(q : Quaternion ℝ) - (q₀ : Quaternion ℝ)‖ +
            ‖(q : Quaternion ℝ) - -(q₀ : Quaternion ℝ)‖ := by rw [norm_sub_rev]
  linarith

private noncomputable def negSphere3Homeomorph : Sphere3 ≃ₜ Sphere3 where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

private lemma negSphere3Homeomorph_involutive : ∀ q : Sphere3,
    negSphere3Homeomorph (negSphere3Homeomorph q) = q :=
  neg_neg

private lemma negSphere3Homeomorph_free : ∀ q : Sphere3, negSphere3Homeomorph q ≠ q :=
  fun q h ↦ by
    have h1 : -(q : Quaternion ℝ) = (q : Quaternion ℝ) := congrArg Subtype.val h
    have h2 : (2 : ℝ) • (q : Quaternion ℝ) = 0 := by
      rw [two_smul]
      calc
        (q : Quaternion ℝ) + (q : Quaternion ℝ)
          = -(q : Quaternion ℝ) + (q : Quaternion ℝ) := by rw [h1]
        _ = 0 := neg_add_cancel _
    have h3 := congrArg norm h2
    rw [norm_smul, Real.norm_ofNat, norm_coe_sphere3, mul_one, norm_zero] at h3
    norm_num at h3

/-- The map `rho : Sphere3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ` is a two-sheeted covering
map (`IsDoubleCover`). -/
theorem isDoubleCover_rho : IsDoubleCover rho := by
  have hdc := Homeomorph.isDoubleCover_orbitRelQuotient_zpowers
    negSphere3Homeomorph_involutive negSphere3Homeomorph_free
  let Γ := Subgroup.zpowers negSphere3Homeomorph
  let Q := MulAction.orbitRel.Quotient Γ Sphere3
  have hwelldef : ∀ p q : Sphere3, MulAction.orbitRel Γ Sphere3 p q → rho p = rho q := by
    rintro p q ⟨γ, rfl⟩
    rcases (Homeomorph.mem_zpowers_iff_eq_one_or_eq negSphere3Homeomorph_involutive).mp γ.2 with
      h1 | hneg
    · simp [MulAction.subgroup_smul_def, h1]
    · change rho (γ • q) = rho q
      rw [MulAction.subgroup_smul_def, hneg]
      exact rho_neg q
  let f : Q → Matrix.specialOrthogonalGroup (Fin 3) ℝ := Quotient.lift rho hwelldef
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ let ⟨q, hq⟩ := rho_surjective y; ⟨Quotient.mk _ q, hq⟩⟩
    induction a using Quotient.inductionOn with | h p =>
    induction b using Quotient.inductionOn with | h q =>
    rcases (rho_eq_iff p q).mp hab with rfl | rfl
    · rfl
    · exact Quotient.sound ⟨⟨negSphere3Homeomorph, Subgroup.mem_zpowers _⟩, rfl⟩
  let e : Q ≃ Matrix.specialOrthogonalGroup (Fin 3) ℝ := Equiv.ofBijective f hbij
  have he : Continuous e := continuous_quot_lift _ continuous_rho
  have _ : CompactSpace Sphere3 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have _ : CompactSpace Q := by
    rw [← isCompact_univ_iff, ← (Quotient.mk_surjective).range_eq]
    exact isCompact_range isQuotientMap_quotient_mk'.continuous
  let homeo : Q ≃ₜ Matrix.specialOrthogonalGroup (Fin 3) ℝ := he.homeoOfEquivCompactToT2
  have hcomp : homeo ∘ Quotient.mk (MulAction.orbitRel Γ Sphere3) = rho :=
    funext fun _ ↦ rfl
  rw [← hcomp]
  exact hdc.homeomorph_comp homeo

/-- The map `rho : Sphere3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ` is a covering map. -/
theorem isCoveringMap_rho : IsCoveringMap rho :=
  isDoubleCover_rho.isCoveringMap

/-! ### General closed-interval path and homotopy lifting -/

/-- **Unique path lifting on `[a, b]`**: for any covering map `π : E → B`, any continuous path
`c : Set.Icc a b → B` with `a ≤ b` starting at `p`, and any point `x ∈ π ⁻¹' {p}`, there exists
a unique continuous lift `γ : Set.Icc a b → E` such that `π ∘ γ = c` and `γ a = x`. -/
theorem existsUnique_path_lift_Icc {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {π : E → B} (hπ : IsCoveringMap π) {a b : ℝ} (hab : a ≤ b)
    (c : C(Set.Icc a b, B)) {p : B} (hc : c ⟨a, left_mem_Icc.mpr hab⟩ = p)
    (x : E) (hx : x ∈ π ⁻¹' {p}) :
    ∃! γ : C(Set.Icc a b, E), π ∘ γ = c ∧ γ ⟨a, left_mem_Icc.mpr hab⟩ = x := by
  have hpx : π x = p := hx
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨ContinuousMap.const _ x, ⟨funext fun t ↦ ?_, rfl⟩, fun γ' ⟨_, hstart⟩ ↦ ?_⟩
    · have ht : t = ⟨a, left_mem_Icc.mpr le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
      rw [ht]
      change π ((ContinuousMap.const (Set.Icc a a) x) ⟨a, left_mem_Icc.mpr le_rfl⟩) =
        c ⟨a, left_mem_Icc.mpr le_rfl⟩
      rw [ContinuousMap.const_apply, hpx, hc]
    · ext t
      have ht : t = ⟨a, left_mem_Icc.mpr le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
      rw [ht, hstart, ContinuousMap.const_apply]
  · let φ : Set.Icc a b ≃ₜ I := iccHomeoI a b hab_lt
    let φC : C(Set.Icc a b, I) := ⟨φ, φ.continuous⟩
    let φSymmC : C(I, Set.Icc a b) := ⟨φ.symm, φ.symm.continuous⟩
    have hφa : φ ⟨a, left_mem_Icc.mpr hab⟩ = 0 := by
      ext
      simp [φ]
    have hφ0 : φ.symm 0 = ⟨a, left_mem_Icc.mpr hab⟩ := by
      ext
      simp [φ]
    let c₀ : C(I, B) := c.comp φSymmC
    have hc₀ : c₀ 0 = π x := by
      change c (φ.symm 0) = π x
      rw [hφ0, hc, hpx]
    let γ₀ : C(I, E) := hπ.liftPath c₀ x hc₀
    refine ⟨γ₀.comp φC, ⟨?_, ?_⟩, fun γ' ⟨hcomp, hstart⟩ ↦ ?_⟩
    · ext t
      change π (γ₀ (φ t)) = c t
      have h1 := congr_fun (hπ.liftPath_lifts c₀ x hc₀) (φ t)
      simpa [c₀, φSymmC] using h1
    · change γ₀ (φ ⟨a, left_mem_Icc.mpr hab⟩) = x
      rw [hφa, hπ.liftPath_zero]
    · have hγ' : γ'.comp φSymmC = γ₀ := by
        rw [hπ.eq_liftPath_iff' hc₀]
        refine ⟨?_, ?_⟩
        · ext u
          change π (γ' (φ.symm u)) = c (φ.symm u)
          exact congr_fun hcomp (φ.symm u)
        · change γ' (φ.symm 0) = x
          rw [hφ0, hstart]
      ext t
      have hval := DFunLike.congr_fun hγ' (φ t)
      simpa [φSymmC, φC] using hval

/-- **Unique homotopy lifting on `[0, 1] × [a, b]`**: for any covering map `π : E → B`, any
continuous homotopy `H : I × Set.Icc a b → B` with `a ≤ b` satisfying `H (s, a) = p` for all
`s ∈ I`, and any point `x ∈ π ⁻¹' {p}`, there exists a unique continuous homotopy
`Htilde : I × Set.Icc a b → E` such that `π ∘ Htilde = H` and `Htilde (s, a) = x` for all
`s ∈ I`. -/
theorem existsUnique_homotopy_lift_Icc {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {π : E → B} (hπ : IsCoveringMap π) {a b : ℝ} (hab : a ≤ b)
    (H : C(I × Set.Icc a b, B)) {p : B}
    (hH : ∀ s : I, H (s, ⟨a, left_mem_Icc.mpr hab⟩) = p)
    (x : E) (hx : x ∈ π ⁻¹' {p}) :
    ∃! Htilde : C(I × Set.Icc a b, E),
      π ∘ Htilde = H ∧ ∀ s : I, Htilde (s, ⟨a, left_mem_Icc.mpr hab⟩) = x := by
  have hpx : π x = p := hx
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨ContinuousMap.const _ x, ⟨funext fun ⟨s, t⟩ ↦ ?_, fun _ ↦ rfl⟩,
      fun H' ⟨_, hstart⟩ ↦ ?_⟩
    · have ht : t = ⟨a, left_mem_Icc.mpr le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
      rw [ht]
      change π ((ContinuousMap.const (I × Set.Icc a a) x) (s, ⟨a, left_mem_Icc.mpr le_rfl⟩)) =
        H (s, ⟨a, left_mem_Icc.mpr le_rfl⟩)
      rw [ContinuousMap.const_apply, hpx, hH s]
    · ext ⟨s, t⟩
      have ht : t = ⟨a, left_mem_Icc.mpr le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
      rw [ht, hstart s, ContinuousMap.const_apply]
  · let φ : Set.Icc a b ≃ₜ I := iccHomeoI a b hab_lt
    let φC : C(Set.Icc a b, I) := ⟨φ, φ.continuous⟩
    let φSymmC : C(I, Set.Icc a b) := ⟨φ.symm, φ.symm.continuous⟩
    have hφa : φ ⟨a, left_mem_Icc.mpr hab⟩ = 0 := by
      ext
      simp [φ]
    have hφ0 : φ.symm 0 = ⟨a, left_mem_Icc.mpr hab⟩ := by
      ext
      simp [φ]
    let H₀ : C(I × I, B) :=
      H.comp (ContinuousMap.snd.prodMk (φSymmC.comp ContinuousMap.fst))
    let f : C(I, E) := ContinuousMap.const I x
    have hH₀ : ∀ s : I, H₀ (0, s) = π (f s) := by
      intro s
      change H (s, φ.symm 0) = π x
      rw [hφ0, hH s, hpx]
    let G : C(I × I, E) := hπ.liftHomotopy H₀ f hH₀
    let Htilde : C(I × Set.Icc a b, E) :=
      G.comp ((φC.comp ContinuousMap.snd).prodMk ContinuousMap.fst)
    refine ⟨Htilde, ⟨?_, ?_⟩, fun H' ⟨hcomp, hstart⟩ ↦ ?_⟩
    · ext ⟨s, t⟩
      change π (G (φ t, s)) = H (s, t)
      have h1 := congr_fun (hπ.liftHomotopy_lifts H₀ f hH₀) (φ t, s)
      change π (G (φ t, s)) = H₀ (φ t, s) at h1
      simpa [H₀, φSymmC] using h1
    · intro s
      change G (φ ⟨a, left_mem_Icc.mpr hab⟩, s) = x
      rw [hφa, hπ.liftHomotopy_zero]
      rfl
    · let G' : C(I × I, E) :=
        H'.comp (ContinuousMap.snd.prodMk (φSymmC.comp ContinuousMap.fst))
      have hG' : G' = G := by
        rw [hπ.eq_liftHomotopy_iff' hH₀]
        refine ⟨?_, ?_⟩
        · ext ⟨u, s⟩
          change π (H' (s, φ.symm u)) = H (s, φ.symm u)
          exact congr_fun hcomp (s, φ.symm u)
        · intro s
          change H' (s, φ.symm 0) = x
          rw [hφ0, hstart s]
      ext ⟨s, t⟩
      have hval := DFunLike.congr_fun hG' (φ t, s)
      simpa [G', Htilde, φSymmC, φC] using hval

end Papers.arxiv_2108_06307
