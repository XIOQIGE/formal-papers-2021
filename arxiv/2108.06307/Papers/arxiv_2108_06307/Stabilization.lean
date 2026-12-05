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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Papers.arxiv_2108_06307.Framework
public import Papers.arxiv_2108_06307.Quaternions
public import Papers.arxiv_2108_06307.Homotopies

import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Stabilizing Rotations in SO(3)

This module formalizes the first part of Section 9 (``) of *Skateboard
Tricks and Topological Flips* (`arXiv:2108.06307v1`) under standard Lean axioms: adapted
orthonormal quaternion coordinates, the orthogonal and parallel circles $\Gamma^\perp_{\mathbf{u}}$,
$\Gamma^\parallel_{\mathbf{u}}$ on $S^3$ and $C^\perp_{\mathbf{u}}$, $C^\parallel_{\mathbf{u}}$ in
$\mathrm{SO}(3)$, the deformation retraction $F$ of $D_{\mathbf{u}} = S^3 \setminus
\Gamma^\perp_{\mathbf{u}}$ onto $\Gamma^\parallel_{\mathbf{u}}$, continuous angle lifting on
$\Gamma^\parallel_{\mathbf{u}}$, and the stabilization proposition (`stabilize_rotation_curve`).

## Main declarations

* `Papers.arxiv_2108_06307.quatImPure`, `Papers.arxiv_2108_06307.OrthoBasis3`,
  `Papers.arxiv_2108_06307.quatAxisCoord`: orthonormal frames $\beta_{\mathbf{u}} =
  (\mathbf{a}, \mathbf{b}, \mathbf{u})$ of $\mathbb{R}^3$ and adapted isometric coordinates on
  $\mathbb{H}$.
* `Papers.arxiv_2108_06307.perpCircleS3`, `Papers.arxiv_2108_06307.parallelCircleS3`,
  `Papers.arxiv_2108_06307.perpCircleSO3`, `Papers.arxiv_2108_06307.parallelCircleSO3`,
  `Papers.arxiv_2108_06307.retractDomainS3`: great circles in $S^3$, their projections to
  $\mathrm{SO}(3)$, and the open retraction domain $D_{\mathbf{u}}$.
* `Papers.arxiv_2108_06307.retractScale`, `Papers.arxiv_2108_06307.deformRetract`:
  the deformation retraction of $D_{\mathbf{u}}$ onto $\Gamma^\parallel_{\mathbf{u}}$.
* `Papers.arxiv_2108_06307.parallelCircleHomeomorphAngle`,
  `Papers.arxiv_2108_06307.exists_continuous_angle_of_mem_parallelCircleS3`: continuous angle
  lifting on $\Gamma^\parallel_{\mathbf{u}}$ via `AddCircle.isCoveringMap_coe`.
* `Papers.arxiv_2108_06307.constAngVelSO3`, `Papers.arxiv_2108_06307.constAngVelRot`,
  `Papers.arxiv_2108_06307.constAngVelRot_in_basis`,
  `Papers.arxiv_2108_06307.stabilize_rotation_curve`,
  `Papers.arxiv_2108_06307.prop4_proof_step_factor_two_witness`: constant-angular-velocity
  curves $S_{a, \varphi}$ in basis $\beta_{\mathbf{u}}$, the stabilization proposition, and the
  witness for the factor-of-2 proof discrepancy.

## Source correspondence

* Section 9 (``):
  - Circles $C^\perp_{\mathbf{u}}$, $C^\parallel_{\mathbf{u}}$, $\Gamma^\perp_{\mathbf{u}}$,
    $\Gamma^\parallel_{\mathbf{u}}$ and basis $\beta_{\mathbf{u}}$: `OrthoBasis3`,
    `quatAxisCoord`, `perpCircleS3`, `parallelCircleS3`, `perpCircleSO3`, `parallelCircleSO3`,
    `retractDomainS3`.
  - Deformation retraction $F$ and rescaling factor $n(s, q)$: `retractScale`, `deformRetract`.
  - Stabilization proposition: `constAngVelRot`, `constAngVelRot_in_basis`,
    `stabilize_rotation_curve`.

## Formalization Notes

* Proof of the stabilization proposition (`arXiv:2108.06307v1`, Section 9, line 766): the final
  sentence writes $a = a_0 / 2$ and $\varphi = \varphi_0 / 2$ for lift angle $\theta(t) =
  a_0 t + \varphi_0$; by Rodrigues' formula the rotation angle doubles the quaternion half-angle
  (up to orientation sign $\varepsilon = (\mathbf{u} \times \mathbf{a}) \cdot \mathbf{b} \in
  \{\pm 1\}$), giving $a = 2 \varepsilon a_0$ and $\varphi \equiv 2 \varepsilon \varphi_0
  \pmod{2\pi}$ (`prop4_proof_step_factor_two_witness`). The proposition statement itself holds
  as written.
-/

@[expose] public section

namespace Papers.arxiv_2108_06307

noncomputable section

open Matrix Real Set Topology
open scoped InnerProductSpace RealInnerProductSpace unitInterval

/-! ### Orthonormal Axis Coordinates and Adapted Circles -/

/-- Extract the purely imaginary part of a quaternion as an element of `PureQuat`. -/
def quatImPure (q : Quaternion ℝ) : PureQuat := PureQuat.mk q.imI q.imJ q.imK

@[simp]
theorem coe_quatImPure (q : Quaternion ℝ) :
    (quatImPure q : Quaternion ℝ) = ⟨0, q.imI, q.imJ, q.imK⟩ := rfl

@[simp]
theorem quatImPure_pureQuat (v : PureQuat) : quatImPure (v : Quaternion ℝ) = v := by
  ext <;> simp [quatImPure]

@[simp]
theorem quatImPure_add (p q : Quaternion ℝ) :
    quatImPure (p + q) = quatImPure p + quatImPure q := by ext <;> simp [quatImPure]

@[simp]
theorem quatImPure_smul (r : ℝ) (q : Quaternion ℝ) :
    quatImPure (r • q) = r • quatImPure q := by ext <;> simp [quatImPure]

@[simp]
theorem quatImPure_coe_real (r : ℝ) : quatImPure (r : Quaternion ℝ) = 0 := by
  ext <;> simp [quatImPure]

/-- Decomposition of any quaternion into its real part and purely imaginary part. -/
theorem eq_re_add_quatImPure (q : Quaternion ℝ) :
    q = (q.re : Quaternion ℝ) + (quatImPure q : Quaternion ℝ) := by ext <;> simp [quatImPure]

/-- An orthonormal basis `(a, b, u)` of `ℝ³`, represented as purely imaginary quaternions. -/
@[ext]
structure OrthoBasis3 where
  /-- First unit vector in the plane perpendicular to `u`. -/
  a : PureQuat
  /-- Second unit vector in the plane perpendicular to `u`. -/
  b : PureQuat
  /-- Unit axis vector `u`. -/
  u : PureQuat
  /-- Unit length of `a`. -/
  a_dot_a : pureQuatCoordEquiv a ⬝ᵥ pureQuatCoordEquiv a = 1
  /-- Unit length of `b`. -/
  b_dot_b : pureQuatCoordEquiv b ⬝ᵥ pureQuatCoordEquiv b = 1
  /-- Unit length of `u`. -/
  u_dot_u : pureQuatCoordEquiv u ⬝ᵥ pureQuatCoordEquiv u = 1
  /-- Orthogonality of `a` and `b`. -/
  a_dot_b : pureQuatCoordEquiv a ⬝ᵥ pureQuatCoordEquiv b = 0
  /-- Orthogonality of `a` and `u`. -/
  a_dot_u : pureQuatCoordEquiv a ⬝ᵥ pureQuatCoordEquiv u = 0
  /-- Orthogonality of `b` and `u`. -/
  b_dot_u : pureQuatCoordEquiv b ⬝ᵥ pureQuatCoordEquiv u = 0

namespace OrthoBasis3

/-- The standard positively oriented orthonormal basis `(i, j, k)` of `ℝ³`. -/
def std : OrthoBasis3 where
  a := quatI
  b := quatJ
  u := quatK
  a_dot_a := by simp [dotProduct, Fin.sum_univ_three]
  b_dot_b := by simp [dotProduct, Fin.sum_univ_three]
  u_dot_u := by simp [dotProduct, Fin.sum_univ_three]
  a_dot_b := by simp [dotProduct, Fin.sum_univ_three]
  a_dot_u := by simp [dotProduct, Fin.sum_univ_three]
  b_dot_u := by simp [dotProduct, Fin.sum_univ_three]

/-- The negatively oriented orthonormal basis `(i, j, -k)` adapted to the shove-it axis `-k`. -/
def wobble : OrthoBasis3 where
  a := quatI
  b := quatJ
  u := -quatK
  a_dot_a := by simp [dotProduct, Fin.sum_univ_three]
  b_dot_b := by simp [dotProduct, Fin.sum_univ_three]
  u_dot_u := by simp [dotProduct, Fin.sum_univ_three]
  a_dot_b := by simp [dotProduct, Fin.sum_univ_three]
  a_dot_u := by simp [dotProduct, Fin.sum_univ_three]
  b_dot_u := by simp [dotProduct, Fin.sum_univ_three]

@[simp] theorem wobble_a : wobble.a = quatI := rfl
@[simp] theorem wobble_b : wobble.b = quatJ := rfl
@[simp] theorem wobble_u : wobble.u = -quatK := rfl

private lemma quat_norm_of_dot_self {v : PureQuat}
    (hv : pureQuatCoordEquiv v ⬝ᵥ pureQuatCoordEquiv v = 1) : ‖(v : Quaternion ℝ)‖ = 1 := by
  rw [norm_eq_sqrt_real_inner]; change √⟪(v : Quaternion ℝ), (v : Quaternion ℝ)⟫_ℝ = 1
  have hinner : ⟪(v : Quaternion ℝ), (v : Quaternion ℝ)⟫_ℝ = 1 := by
    change ⟪v, v⟫_ℝ = 1; rw [pureQuat_inner_eq_dotProduct]; exact hv
  rw [hinner, Real.sqrt_one]

/-- The first basis vector `β.a` has unit quaternion norm. -/
theorem a_quat_norm (β : OrthoBasis3) : ‖(β.a : Quaternion ℝ)‖ = 1 :=
  quat_norm_of_dot_self β.a_dot_a

/-- The second basis vector `β.b` has unit quaternion norm. -/
theorem b_quat_norm (β : OrthoBasis3) : ‖(β.b : Quaternion ℝ)‖ = 1 :=
  quat_norm_of_dot_self β.b_dot_b

/-- The axis vector `β.u` has unit quaternion norm. -/
theorem u_quat_norm (β : OrthoBasis3) : ‖(β.u : Quaternion ℝ)‖ = 1 :=
  quat_norm_of_dot_self β.u_dot_u

/-- A pure quaternion of unit norm has unit coordinate dot product. -/
theorem dot_self_of_quat_norm {v : PureQuat} (hv : ‖(v : Quaternion ℝ)‖ = 1) :
    pureQuatCoordEquiv v ⬝ᵥ pureQuatCoordEquiv v = 1 := by
  rw [← pureQuat_inner_eq_dotProduct]; change ⟪(v : Quaternion ℝ), (v : Quaternion ℝ)⟫_ℝ = 1
  rw [Quaternion.inner_self, Quaternion.normSq_eq_norm_mul_self, hv, mul_one]

/-- Existence of a unit vector in `ℝ³` perpendicular to a given unit vector. -/
theorem exists_perp_unit_vec {u3 : Fin 3 → ℝ} (hu : u3 ⬝ᵥ u3 = 1) :
    ∃ a3 : Fin 3 → ℝ, a3 ⬝ᵥ a3 = 1 ∧ u3 ⬝ᵥ a3 = 0 := by
  have hex : ∃ w₁ : Fin 3 → ℝ, u3 ⬝ᵥ w₁ = 0 ∧ 0 < w₁ ⬝ᵥ w₁ := by
    by_cases h0 : u3 ⨯₃ Pi.single 0 1 = 0
    · refine ⟨u3 ⨯₃ Pi.single 1 1, dot_self_cross _ _, ?_⟩
      have h1 : (u3 ⨯₃ Pi.single 1 (1 : ℝ)) ⬝ᵥ (u3 ⨯₃ Pi.single 1 1) = u3 0 ^ 2 + u3 2 ^ 2 := by
        simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      have h0' : u3 1 = 0 ∧ u3 2 = 0 := by
        have h1' := congrFun h0 1; have h2' := congrFun h0 2
        simp [cross_apply] at h1' h2'; exact ⟨by linarith, by linarith⟩
      have hu0 : u3 0 ^ 2 = 1 := by
        have hdot : u3 0 ^ 2 + u3 1 ^ 2 + u3 2 ^ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three, sq] using hu
        rw [h0'.1, h0'.2] at hdot; linarith
      rw [h1]; linarith [sq_nonneg (u3 2)]
    · refine ⟨u3 ⨯₃ Pi.single 0 1, dot_self_cross _ _, ?_⟩
      have hnonneg : 0 ≤ (u3 ⨯₃ Pi.single 0 (1 : ℝ)) ⬝ᵥ (u3 ⨯₃ Pi.single 0 1) := by
        simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity
      refine lt_of_le_of_ne hnonneg fun heq ↦ h0 ?_
      have h1 : (u3 ⨯₃ Pi.single 0 (1 : ℝ)) ⬝ᵥ (u3 ⨯₃ Pi.single 0 1) = u3 1 ^ 2 + u3 2 ^ 2 := by
        simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [← heq] at h1; ext i; fin_cases i <;> simp [cross_apply] <;> nlinarith
  obtain ⟨w₁, huw₁, hw₁⟩ := hex
  refine ⟨(√(w₁ ⬝ᵥ w₁))⁻¹ • w₁, ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hw₁.le, inv_mul_cancel₀ hw₁.ne']
  · simp [dotProduct_smul, smul_eq_mul, huw₁]

/-- Extend any unit vector `u` in `PureQuat` to an orthonormal basis `(a, b, u)`. -/
def ofUnit (u : PureQuat) (hu : pureQuatCoordEquiv u ⬝ᵥ pureQuatCoordEquiv u = 1) : OrthoBasis3 :=
  let u3 := pureQuatCoordEquiv u
  let a3 := (exists_perp_unit_vec hu).choose
  let ha3 := (exists_perp_unit_vec hu).choose_spec.1
  let hua3 := (exists_perp_unit_vec hu).choose_spec.2
  { a := pureQuatCoordEquiv.symm a3
    b := pureQuatCoordEquiv.symm (u3 ⨯₃ a3)
    u := u
    a_dot_a := ha3
    b_dot_b := by
      rw [pureQuatCoordEquiv.apply_symm_apply, cross_dot_cross,
        show u3 ⬝ᵥ u3 = 1 from hu, ha3, hua3]; norm_num
    u_dot_u := hu
    a_dot_b := dot_cross_self u3 a3
    a_dot_u := by rw [dotProduct_comm]; exact hua3
    b_dot_u := by rw [dotProduct_comm]; exact dot_self_cross u3 a3 }

/-- Change-of-basis matrix whose columns are the coordinates of `β.a`, `β.b`, `β.u` in `ℝ³`. -/
def toMatrix (β : OrthoBasis3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![pureQuatCoordEquiv β.a, pureQuatCoordEquiv β.b, pureQuatCoordEquiv β.u])ᵀ

/-- Orthogonality `β.toMatrixᵀ * β.toMatrix = 1`. -/
theorem toMatrix_transpose_mul_self (β : OrthoBasis3) : β.toMatrixᵀ * β.toMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j
  · simpa [toMatrix, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using β.a_dot_a
  · simpa [toMatrix, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using β.a_dot_b
  · simpa [toMatrix, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using β.a_dot_u
  · simpa [toMatrix, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, mul_comm] using β.a_dot_b
  · simpa [toMatrix, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using β.b_dot_b
  · simpa [toMatrix, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using β.b_dot_u
  · simpa [toMatrix, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, mul_comm] using β.a_dot_u
  · simpa [toMatrix, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, mul_comm] using β.b_dot_u
  · simpa [toMatrix, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using β.u_dot_u

/-- Orthogonality `β.toMatrix * β.toMatrixᵀ = 1`. -/
theorem toMatrix_mul_transpose_self (β : OrthoBasis3) : β.toMatrix * β.toMatrixᵀ = 1 :=
  mul_eq_one_comm.mp β.toMatrix_transpose_mul_self

/-- Orthonormal expansion of any vector `x : Fin 3 → ℝ` in the basis `β`. -/
theorem expansion (β : OrthoBasis3) (x : Fin 3 → ℝ) :
    x = (x ⬝ᵥ pureQuatCoordEquiv β.a) • pureQuatCoordEquiv β.a +
      (x ⬝ᵥ pureQuatCoordEquiv β.b) • pureQuatCoordEquiv β.b +
      (x ⬝ᵥ pureQuatCoordEquiv β.u) • pureQuatCoordEquiv β.u := by
  have hx : (β.toMatrix * β.toMatrixᵀ) *ᵥ x = x := by
    rw [β.toMatrix_mul_transpose_self, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec] at hx; ext i; have hxi := congrFun hx i
  fin_cases i <;> simp [toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hxi ⊢ <;>
    linarith

/-- Action of `β.toMatrix` on standard basis vectors yields the columns `β.a`, `β.b`, `β.u`. -/
theorem toMatrix_mulVec_single (β : OrthoBasis3) (j : Fin 3) : β.toMatrix *ᵥ Pi.single j 1 =
      ![pureQuatCoordEquiv β.a, pureQuatCoordEquiv β.b, pureQuatCoordEquiv β.u] j := by
  fin_cases j <;> ext i <;> fin_cases i <;>
    simp [toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Action of `β.toMatrixᵀ` on the basis vectors yields the standard basis vectors. -/
theorem toMatrix_transpose_mulVec_basis (β : OrthoBasis3) (j : Fin 3) :
    β.toMatrixᵀ *ᵥ ![pureQuatCoordEquiv β.a, pureQuatCoordEquiv β.b, pureQuatCoordEquiv β.u] j =
      Pi.single j 1 := by
  rw [← β.toMatrix_mulVec_single, Matrix.mulVec_mulVec, β.toMatrix_transpose_mul_self,
    Matrix.one_mulVec]

/-- In any orthonormal basis `(a, b, u)` of `ℝ³`, `u × a` equals `b` or `-b`. -/
theorem cross_u_a_eq_or_neg (β : OrthoBasis3) :
    pureQuatCoordEquiv β.u ⨯₃ pureQuatCoordEquiv β.a = pureQuatCoordEquiv β.b ∨
      pureQuatCoordEquiv β.u ⨯₃ pureQuatCoordEquiv β.a = -pureQuatCoordEquiv β.b := by
  let a3 := pureQuatCoordEquiv β.a; let b3 := pureQuatCoordEquiv β.b
  let u3 := pureQuatCoordEquiv β.u
  have hexp : u3 ⨯₃ a3 = ((u3 ⨯₃ a3) ⬝ᵥ b3) • b3 := by
    have h := β.expansion (u3 ⨯₃ a3); dsimp only [a3, b3, u3] at h ⊢
    rw [dotProduct_comm (u3 ⨯₃ a3) a3, dot_cross_self, dotProduct_comm (u3 ⨯₃ a3) u3,
      dot_self_cross, zero_smul, zero_smul, add_zero, zero_add] at h; exact h
  have hnorm : (u3 ⨯₃ a3) ⬝ᵥ (u3 ⨯₃ a3) = 1 := by
    rw [cross_dot_cross, β.u_dot_u, β.a_dot_a, dotProduct_comm u3 a3, β.a_dot_u]; norm_num
  have hc_sq : ((u3 ⨯₃ a3) ⬝ᵥ b3) ^ 2 = 1 := by
    have h1 := hnorm; nth_rw 1 [hexp] at h1; nth_rw 2 [hexp] at h1
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, β.b_dot_b, mul_one, ← sq] at h1
    exact h1
  rcases sq_eq_one_iff.mp hc_sq with hc | hc
  · left; rw [hexp, hc, one_smul]
  · right; rw [hexp, hc, neg_one_smul]

end OrthoBasis3

/-- Isometric coordinate identification `ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)` relative to an
orthonormal basis `β = (a, b, u)`. -/
def quatAxisCoord (β : OrthoBasis3) : Quaternion ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun q := !₂[q.re, pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.a,
    pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.b,
    pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.u]
  invFun x := (x 0 : Quaternion ℝ) + x 1 • (β.a : Quaternion ℝ) +
    x 2 • (β.b : Quaternion ℝ) + x 3 • (β.u : Quaternion ℝ)
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r q := by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring
  left_inv q := by
    have hexp := β.expansion (pureQuatCoordEquiv (quatImPure q))
    have hq_coe : (quatImPure q : Quaternion ℝ) =
        (pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.a) • (β.a : Quaternion ℝ) +
        (pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.b) • (β.b : Quaternion ℝ) +
        (pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.u) • (β.u : Quaternion ℝ) := by
      have h0 := congrFun hexp 0; have h1 := congrFun hexp 1; have h2 := congrFun hexp 2
      simp [quatImPure, dotProduct, Fin.sum_univ_three] at h0 h1 h2
      ext <;> simp [quatImPure] <;> linarith
    change (q.re : Quaternion ℝ) +
      (pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.a) • (β.a : Quaternion ℝ) +
      (pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.b) • (β.b : Quaternion ℝ) +
      (pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.u) • (β.u : Quaternion ℝ) = q
    rw [add_assoc (q.re : Quaternion ℝ), add_assoc (q.re : Quaternion ℝ), ← hq_coe,
      ← eq_re_add_quatImPure q]
  right_inv x := by
    let q : Quaternion ℝ := (x 0 : Quaternion ℝ) + x 1 • (β.a : Quaternion ℝ) +
      x 2 • (β.b : Quaternion ℝ) + x 3 • (β.u : Quaternion ℝ)
    have him : pureQuatCoordEquiv (quatImPure q) = x 1 • pureQuatCoordEquiv β.a +
        x 2 • pureQuatCoordEquiv β.b + x 3 • pureQuatCoordEquiv β.u := by
      ext j; fin_cases j <;> simp [q]
    ext i; fin_cases i
    · simp
    · change pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.a = x 1
      rw [him, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, β.a_dot_a,
        dotProduct_comm (pureQuatCoordEquiv β.b), β.a_dot_b,
        dotProduct_comm (pureQuatCoordEquiv β.u), β.a_dot_u]; ring
    · change pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.b = x 2
      rw [him, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, β.a_dot_b, β.b_dot_b,
        dotProduct_comm (pureQuatCoordEquiv β.u), β.b_dot_u]; ring
    · change pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.u = x 3
      rw [him, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, β.a_dot_u, β.b_dot_u, β.u_dot_u]; ring
  norm_map' q := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, PiLp.inner_apply, Fin.sum_univ_four]
    simp_rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq]
    change √(q.re ^ 2 + (pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.a) ^ 2 +
      (pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.b) ^ 2 +
      (pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.u) ^ 2) = √⟪q, q⟫_ℝ
    apply congrArg Real.sqrt; rw [Quaternion.inner_self, Quaternion.normSq_def']
    let v := pureQuatCoordEquiv (quatImPure q)
    have hv_norm : v ⬝ᵥ v = (v ⬝ᵥ pureQuatCoordEquiv β.a) ^ 2 +
        (v ⬝ᵥ pureQuatCoordEquiv β.b) ^ 2 + (v ⬝ᵥ pureQuatCoordEquiv β.u) ^ 2 := by
      have hexp := β.expansion v
      have h1 : v ⬝ᵥ v = ((v ⬝ᵥ pureQuatCoordEquiv β.a) • pureQuatCoordEquiv β.a +
          (v ⬝ᵥ pureQuatCoordEquiv β.b) • pureQuatCoordEquiv β.b +
          (v ⬝ᵥ pureQuatCoordEquiv β.u) • pureQuatCoordEquiv β.u) ⬝ᵥ v := by rw [← hexp]
      rw [h1]; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_comm (pureQuatCoordEquiv β.a) v, dotProduct_comm (pureQuatCoordEquiv β.b) v,
        dotProduct_comm (pureQuatCoordEquiv β.u) v]; ring
    have hv_sq : v ⬝ᵥ v = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
      simp [v, quatImPure, dotProduct, Fin.sum_univ_three, sq]
    linarith

@[simp]
theorem quatAxisCoord_apply (β : OrthoBasis3) (q : Quaternion ℝ) :
    quatAxisCoord β q = !₂[q.re, pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.a,
      pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.b,
      pureQuatCoordEquiv (quatImPure q) ⬝ᵥ pureQuatCoordEquiv β.u] := rfl

@[simp]
theorem quatAxisCoord_symm_apply (β : OrthoBasis3) (x : EuclideanSpace ℝ (Fin 4)) :
    (quatAxisCoord β).symm x = (x 0 : Quaternion ℝ) + x 1 • (β.a : Quaternion ℝ) +
      x 2 • (β.b : Quaternion ℝ) + x 3 • (β.u : Quaternion ℝ) := rfl

/-- Reconstruction of a quaternion from its `quatAxisCoord β` coordinates. -/
theorem eq_sum_quatAxisCoord (β : OrthoBasis3) (q : Quaternion ℝ) :
    q = (quatAxisCoord β q 0 : Quaternion ℝ) + quatAxisCoord β q 1 • (β.a : Quaternion ℝ) +
      quatAxisCoord β q 2 • (β.b : Quaternion ℝ) + quatAxisCoord β q 3 • (β.u : Quaternion ℝ) :=
  ((quatAxisCoord β).symm_apply_apply q).symm

/-- Quaternion norm-square expressed in the adapted orthonormal coordinates `quatAxisCoord β`. -/
theorem normSq_eq_sum_quatAxisCoord (β : OrthoBasis3) (q : Quaternion ℝ) :
    Quaternion.normSq q = quatAxisCoord β q 0 ^ 2 + quatAxisCoord β q 1 ^ 2 +
      quatAxisCoord β q 2 ^ 2 + quatAxisCoord β q 3 ^ 2 := by
  have hnorm : ‖quatAxisCoord β q‖ ^ 2 = ‖q‖ ^ 2 := by rw [(quatAxisCoord β).norm_map q]
  rw [show ‖q‖ ^ 2 = Quaternion.normSq q from by rw [sq, ← Quaternion.normSq_eq_norm_mul_self],
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm; linarith

/-- Unit-sphere identity in adapted coordinates `quatAxisCoord β`. -/
theorem sphere3_quatAxisCoord_normSq (β : OrthoBasis3) (q : Sphere3) :
    quatAxisCoord β (q : Quaternion ℝ) 0 ^ 2 + quatAxisCoord β (q : Quaternion ℝ) 1 ^ 2 +
      quatAxisCoord β (q : Quaternion ℝ) 2 ^ 2 + quatAxisCoord β (q : Quaternion ℝ) 3 ^ 2 = 1 := by
  rw [← normSq_eq_sum_quatAxisCoord β (q : Quaternion ℝ), normSq_coe_sphere3]

/-- Adapted coordinates of `unitQuatAxisAngle β.u β.u_quat_norm θ` are `(cos θ, 0, 0, sin θ)`. -/
theorem quatAxisCoord_unitQuatAxisAngle (β : OrthoBasis3) (θ : ℝ) :
    quatAxisCoord β (unitQuatAxisAngle β.u β.u_quat_norm θ : Quaternion ℝ) =
      !₂[Real.cos θ, 0, 0, Real.sin θ] := by
  apply (quatAxisCoord β).symm.injective
  rw [(quatAxisCoord β).symm_apply_apply, quatAxisCoord_symm_apply]; simp [coe_unitQuatAxisAngle]

/-- Great circle $\Gamma^\perp_{\mathbf{u}} = S^3 \cap P^\perp_{\mathbf{u}}$ orthogonal to `u`. -/
def perpCircleS3 (u : PureQuat) : Set Sphere3 :=
  {q : Sphere3 | (q : Quaternion ℝ).re = 0 ∧
    pureQuatCoordEquiv (quatImPure (q : Quaternion ℝ)) ⬝ᵥ pureQuatCoordEquiv u = 0}

/-- Great circle $\Gamma^\parallel_{\mathbf{u}} = S^3 \cap P^\parallel_{\mathbf{u}}$ in the
plane spanned by `1` and `u`. -/
def parallelCircleS3 (u : PureQuat) : Set Sphere3 :=
  {q : Sphere3 | ∃ x₀ x₃ : ℝ, (q : Quaternion ℝ) = (x₀ : Quaternion ℝ) + x₃ • (u : Quaternion ℝ)}

/-- The circle $C^\perp_{\mathbf{u}} = \rho(\Gamma^\perp_{\mathbf{u}})$ in $\mathrm{SO}(3)$. -/
def perpCircleSO3 (u : PureQuat) : Set SO3 := rho '' perpCircleS3 u

/-- The circle $C^\parallel_{\mathbf{u}} = \rho(\Gamma^\parallel_{\mathbf{u}})$ in
$\mathrm{SO}(3)$. -/
def parallelCircleSO3 (u : PureQuat) : Set SO3 := rho '' parallelCircleS3 u

/-- Open domain $D_{\mathbf{u}} = S^3 \setminus \Gamma^\perp_{\mathbf{u}}$ where
$x_0^2 + x_3^2 > 0$. -/
def retractDomainS3 (u : PureQuat) : Set Sphere3 := {q : Sphere3 | q ∉ perpCircleS3 u}

/-- Coordinate characterization of $\Gamma^\perp_{\mathbf{u}}$: $x_0^2 + x_3^2 = 0$. -/
theorem mem_perpCircleS3_iff (β : OrthoBasis3) (q : Sphere3) : q ∈ perpCircleS3 β.u ↔
      quatAxisCoord β (q : Quaternion ℝ) 0 ^ 2 + quatAxisCoord β (q : Quaternion ℝ) 3 ^ 2 = 0 := by
  change ((q : Quaternion ℝ).re = 0 ∧
    pureQuatCoordEquiv (quatImPure (q : Quaternion ℝ)) ⬝ᵥ pureQuatCoordEquiv β.u = 0) ↔ _
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]; rfl

/-- Coordinate characterization of $\Gamma^\parallel_{\mathbf{u}}$: $x_1 = 0$ and $x_2 = 0$. -/
theorem mem_parallelCircleS3_iff (β : OrthoBasis3) (q : Sphere3) : q ∈ parallelCircleS3 β.u ↔
      quatAxisCoord β (q : Quaternion ℝ) 1 = 0 ∧ quatAxisCoord β (q : Quaternion ℝ) 2 = 0 := by
  constructor
  · rintro ⟨x₀, x₃, hq⟩
    have hcoord : quatAxisCoord β (q : Quaternion ℝ) = !₂[x₀, 0, 0, x₃] := by
      apply (quatAxisCoord β).symm.injective
      rw [(quatAxisCoord β).symm_apply_apply, quatAxisCoord_symm_apply]; simpa using hq
    rw [hcoord]; simp
  · rintro ⟨hx1, hx2⟩
    refine ⟨quatAxisCoord β (q : Quaternion ℝ) 0, quatAxisCoord β (q : Quaternion ℝ) 3, ?_⟩
    have hsum := eq_sum_quatAxisCoord β (q : Quaternion ℝ)
    rw [hx1, hx2, zero_smul, zero_smul, add_zero, add_zero] at hsum; exact hsum

/-- Coordinate characterization of $D_{\mathbf{u}}$: $x_0^2 + x_3^2 > 0$. -/
theorem mem_retractDomainS3_iff (β : OrthoBasis3) (q : Sphere3) : q ∈ retractDomainS3 β.u ↔
      0 < quatAxisCoord β (q : Quaternion ℝ) 0 ^ 2 + quatAxisCoord β (q : Quaternion ℝ) 3 ^ 2 := by
  change q ∉ perpCircleS3 β.u ↔ _; rw [mem_perpCircleS3_iff β q]
  have hnonneg : 0 ≤ quatAxisCoord β (q : Quaternion ℝ) 0 ^ 2 +
      quatAxisCoord β (q : Quaternion ℝ) 3 ^ 2 := by positivity
  exact ⟨fun hne ↦ lt_of_le_of_ne hnonneg (Ne.symm hne), fun hpos ↦ ne_of_gt hpos⟩

/-- $\Gamma^\perp_{\mathbf{u}}$ is symmetric under antipodal negation. -/
theorem neg_mem_perpCircleS3 {u : PureQuat} {q : Sphere3} (hq : q ∈ perpCircleS3 u) :
    -q ∈ perpCircleS3 u := by
  refine ⟨by simp [hq.1], ?_⟩
  have hneg : quatImPure ((-q : Sphere3) : Quaternion ℝ) = -quatImPure (q : Quaternion ℝ) := by
    ext <;> simp [quatImPure]
  rw [hneg, map_neg, neg_dotProduct, hq.2, neg_zero]

/-- $\Gamma^\parallel_{\mathbf{u}}$ is symmetric under antipodal negation. -/
theorem neg_mem_parallelCircleS3 {u : PureQuat} {q : Sphere3} (hq : q ∈ parallelCircleS3 u) :
    -q ∈ parallelCircleS3 u := by
  rcases hq with ⟨x₀, x₃, hq⟩
  exact ⟨-x₀, -x₃, by simp only [coe_neg_sphere3, hq, Quaternion.coe_neg, neg_smul, neg_add]⟩

private lemma rho_preimage_image_of_neg_mem {S : Set Sphere3}
    (hneg : ∀ q ∈ S, -q ∈ S) : rho ⁻¹' (rho '' S) = S := by
  ext p; simp only [Set.mem_preimage, Set.mem_image, rho_eq_iff]
  exact ⟨fun ⟨q, hq, h⟩ ↦ h.elim (fun h1 ↦ h1 ▸ hq)
      (fun h2 ↦ (neg_eq_iff_eq_neg.mpr h2) ▸ hneg q hq), fun hp ↦ ⟨p, hp, Or.inl rfl⟩⟩

/-- Preimage identity $\rho^{-1}(C^\perp_{\mathbf{u}}) = \Gamma^\perp_{\mathbf{u}}$. -/
theorem rho_preimage_perpCircleSO3 (u : PureQuat) : rho ⁻¹' perpCircleSO3 u = perpCircleS3 u :=
  rho_preimage_image_of_neg_mem (fun _ hq ↦ neg_mem_perpCircleS3 hq)

/-- Preimage identity $\rho^{-1}(C^\parallel_{\mathbf{u}}) = \Gamma^\parallel_{\mathbf{u}}$. -/
theorem rho_preimage_parallelCircleSO3 (u : PureQuat) :
    rho ⁻¹' parallelCircleSO3 u = parallelCircleS3 u :=
  rho_preimage_image_of_neg_mem (fun _ hq ↦ neg_mem_parallelCircleS3 hq)

/-- Membership equivalence $\rho(q) \in C^\perp_{\mathbf{u}} \iff q \in \Gamma^\perp_{\mathbf{u}}$.
-/
theorem rho_mem_perpCircleSO3_iff (u : PureQuat) (q : Sphere3) :
    rho q ∈ perpCircleSO3 u ↔ q ∈ perpCircleS3 u := by
  rw [← Set.mem_preimage, rho_preimage_perpCircleSO3]

/-- Membership equivalence $\rho(q) \in C^\parallel_{\mathbf{u}} \iff
q \in \Gamma^\parallel_{\mathbf{u}}$. -/
theorem rho_mem_parallelCircleSO3_iff (u : PureQuat) (q : Sphere3) :
    rho q ∈ parallelCircleSO3 u ↔ q ∈ parallelCircleS3 u := by
  rw [← Set.mem_preimage, rho_preimage_parallelCircleSO3]

/-- $\Gamma^\parallel_{\mathbf{u}}$ is disjoint from $\Gamma^\perp_{\mathbf{u}}$ and hence lies in
$D_{\mathbf{u}}$. -/
theorem parallelCircleS3_subset_retractDomainS3 (u : PureQuat) :
    parallelCircleS3 u ⊆ retractDomainS3 u := by
  rintro q ⟨x₀, x₃, hq⟩ ⟨hre, him⟩
  have hre' : (q : Quaternion ℝ).re = x₀ := by simp [hq]
  have hx₀ : x₀ = 0 := by linarith
  have hq' : (q : Quaternion ℝ) = x₃ • (u : Quaternion ℝ) := by simpa [hx₀] using hq
  have him' : quatImPure (q : Quaternion ℝ) = x₃ • u := by ext <;> simp [hq']
  rw [him', map_smul, smul_dotProduct, smul_eq_mul] at him
  have hnsq : Quaternion.normSq (q : Quaternion ℝ) = 0 := by
    rw [Quaternion.normSq_def', hre]
    have hdot : (q : Quaternion ℝ).imI ^ 2 + (q : Quaternion ℝ).imJ ^ 2 +
        (q : Quaternion ℝ).imK ^ 2 = 0 := by
      have h0 : pureQuatCoordEquiv (quatImPure (q : Quaternion ℝ)) ⬝ᵥ
          pureQuatCoordEquiv (quatImPure (q : Quaternion ℝ)) = 0 := by
        rw [him', map_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        linear_combination x₃ * him
      simpa [quatImPure, dotProduct, Fin.sum_univ_three, sq] using h0
    rw [add_assoc, add_assoc]; linarith
  linarith [normSq_coe_sphere3 q]

/-- Every axis-angle quaternion $\cos\theta + \sin\theta \mathbf{u}$ belongs to
$\Gamma^\parallel_{\mathbf{u}}$. -/
theorem unitQuatAxisAngle_mem_parallelCircleS3 (u : PureQuat)
    (hu : ‖(u : Quaternion ℝ)‖ = 1) (θ : ℝ) :
    unitQuatAxisAngle u hu θ ∈ parallelCircleS3 u :=
  ⟨Real.cos θ, Real.sin θ, coe_unitQuatAxisAngle u hu θ⟩

/-! ### Deformation Retraction onto `parallelCircleS3` -/

/-- Radial rescaling factor
$n(s, q) = \frac{1 - (1 - s)(x_1^2 + x_2^2)}{x_0^2 + x_3^2}$ in the deformation retraction
of $D_{\mathbf{u}}$ onto $\Gamma^\parallel_{\mathbf{u}}$. -/
def retractScale (β : OrthoBasis3) (s : unitInterval) (q : Sphere3) : ℝ :=
  (1 - (1 - (s : ℝ)) * (quatAxisCoord β (q : Quaternion ℝ) 1 ^ 2 +
    quatAxisCoord β (q : Quaternion ℝ) 2 ^ 2)) /
    (quatAxisCoord β (q : Quaternion ℝ) 0 ^ 2 + quatAxisCoord β (q : Quaternion ℝ) 3 ^ 2)

/-- Definitional formula for `retractScale`. -/
theorem retractScale_def (β : OrthoBasis3) (s : unitInterval) (q : Sphere3) :
    retractScale β s q =
      (1 - (1 - (s : ℝ)) * (quatAxisCoord β (q : Quaternion ℝ) 1 ^ 2 +
        quatAxisCoord β (q : Quaternion ℝ) 2 ^ 2)) /
        (quatAxisCoord β (q : Quaternion ℝ) 0 ^ 2 + quatAxisCoord β (q : Quaternion ℝ) 3 ^ 2) := rfl

/-- Lower bound $1 \le n(s, q)$ on the retraction domain $D_{\mathbf{u}}$. -/
theorem one_le_retractScale (β : OrthoBasis3) (s : unitInterval) {q : Sphere3}
    (hq : q ∈ retractDomainS3 β.u) : 1 ≤ retractScale β s q := by
  have hden := (mem_retractDomainS3_iff β q).mp hq
  have hnorm := sphere3_quatAxisCoord_normSq β q; have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hxy : 0 ≤ quatAxisCoord β (q : Quaternion ℝ) 1 ^ 2 +
      quatAxisCoord β (q : Quaternion ℝ) 2 ^ 2 := by positivity
  rw [retractScale, one_le_div hden]; nlinarith

/-- Positivity $0 < n(s, q)$ on the retraction domain $D_{\mathbf{u}}$. -/
theorem retractScale_pos (β : OrthoBasis3) (s : unitInterval) {q : Sphere3}
    (hq : q ∈ retractDomainS3 β.u) : 0 < retractScale β s q :=
  lt_of_lt_of_le zero_lt_one (one_le_retractScale β s hq)

/-- Unit-sphere norm-square identity for the rescaled quaternion in `deformRetract`. -/
theorem retractQuat_normSq (β : OrthoBasis3) (s : unitInterval) {q : Sphere3}
    (hq : q ∈ retractDomainS3 β.u) :
    (Real.sqrt (retractScale β s q) * quatAxisCoord β (q : Quaternion ℝ) 0) ^ 2 +
      (Real.sqrt (1 - (s : ℝ)) * quatAxisCoord β (q : Quaternion ℝ) 1) ^ 2 +
      (Real.sqrt (1 - (s : ℝ)) * quatAxisCoord β (q : Quaternion ℝ) 2) ^ 2 +
      (Real.sqrt (retractScale β s q) * quatAxisCoord β (q : Quaternion ℝ) 3) ^ 2 = 1 := by
  have hden := ne_of_gt ((mem_retractDomainS3_iff β q).mp hq)
  calc _ = Real.sqrt (retractScale β s q) ^ 2 *
          (quatAxisCoord β (q : Quaternion ℝ) 0 ^ 2 + quatAxisCoord β (q : Quaternion ℝ) 3 ^ 2) +
          Real.sqrt (1 - (s : ℝ)) ^ 2 * (quatAxisCoord β (q : Quaternion ℝ) 1 ^ 2 +
            quatAxisCoord β (q : Quaternion ℝ) 2 ^ 2) := by ring
    _ = retractScale β s q *
          (quatAxisCoord β (q : Quaternion ℝ) 0 ^ 2 + quatAxisCoord β (q : Quaternion ℝ) 3 ^ 2) +
          (1 - (s : ℝ)) * (quatAxisCoord β (q : Quaternion ℝ) 1 ^ 2 +
            quatAxisCoord β (q : Quaternion ℝ) 2 ^ 2) := by
          rw [Real.sq_sqrt (retractScale_pos β s hq).le, Real.sq_sqrt (sub_nonneg.mpr s.2.2)]
    _ = (1 - (1 - (s : ℝ)) * (quatAxisCoord β (q : Quaternion ℝ) 1 ^ 2 +
          quatAxisCoord β (q : Quaternion ℝ) 2 ^ 2)) +
          (1 - (s : ℝ)) * (quatAxisCoord β (q : Quaternion ℝ) 1 ^ 2 +
          quatAxisCoord β (q : Quaternion ℝ) 2 ^ 2) := by rw [retractScale, div_mul_cancel₀ _ hden]
    _ = 1 := by ring

/-- Continuous deformation retraction $F : I \times D_{\mathbf{u}} \to D_{\mathbf{u}}$ onto
$\Gamma^\parallel_{\mathbf{u}}$. -/
def deformRetract (β : OrthoBasis3) :
    C(↥unitInterval × ↥(retractDomainS3 β.u), ↥(retractDomainS3 β.u)) where
  toFun p :=
    ⟨⟨(quatAxisCoord β).symm
      !₂[Real.sqrt (retractScale β p.1 p.2.1) * quatAxisCoord β (p.2.1 : Quaternion ℝ) 0,
         Real.sqrt (1 - (p.1 : ℝ)) * quatAxisCoord β (p.2.1 : Quaternion ℝ) 1,
         Real.sqrt (1 - (p.1 : ℝ)) * quatAxisCoord β (p.2.1 : Quaternion ℝ) 2,
         Real.sqrt (retractScale β p.1 p.2.1) * quatAxisCoord β (p.2.1 : Quaternion ℝ) 3],
      mem_sphere3_of_normSq_eq_one (by
        rw [normSq_eq_sum_quatAxisCoord β, (quatAxisCoord β).apply_symm_apply]
        simpa using retractQuat_normSq β p.1 p.2.2)⟩,
      by
        rw [mem_retractDomainS3_iff β, (quatAxisCoord β).apply_symm_apply]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
        have hden_pos := (mem_retractDomainS3_iff β p.2.1).mp p.2.2
        have hn_pos := retractScale_pos β p.1 p.2.2
        have hsq : (Real.sqrt (retractScale β p.1 p.2.1) *
            quatAxisCoord β (p.2.1 : Quaternion ℝ) 0) ^ 2 +
            (Real.sqrt (retractScale β p.1 p.2.1) * quatAxisCoord β (p.2.1 : Quaternion ℝ) 3) ^ 2 =
            retractScale β p.1 p.2.1 * (quatAxisCoord β (p.2.1 : Quaternion ℝ) 0 ^ 2 +
              quatAxisCoord β (p.2.1 : Quaternion ℝ) 3 ^ 2) := by
          calc _ = Real.sqrt (retractScale β p.1 p.2.1) ^ 2 *
                (quatAxisCoord β (p.2.1 : Quaternion ℝ) 0 ^ 2 +
                  quatAxisCoord β (p.2.1 : Quaternion ℝ) 3 ^ 2) := by ring
            _ = _ := by rw [Real.sq_sqrt hn_pos.le]
        rw [hsq]; exact mul_pos hn_pos hden_pos⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    let coord : ↥unitInterval × ↥(retractDomainS3 β.u) → Fin 4 → ℝ := fun p i ↦
      quatAxisCoord β ((p.2 : Sphere3) : Quaternion ℝ) i
    have hcoord : ∀ i, Continuous (fun p ↦ coord p i) := fun i ↦
      (PiLp.continuous_apply 2 _ i).comp ((quatAxisCoord β).continuous.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    have hn_cont : Continuous (fun p : ↥unitInterval × ↥(retractDomainS3 β.u) ↦
        retractScale β p.1 p.2.1) :=
      Continuous.div (continuous_const.sub ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul
        (((hcoord 1).pow 2).add ((hcoord 2).pow 2)))) (((hcoord 0).pow 2).add ((hcoord 3).pow 2))
        (fun p ↦ ne_of_gt ((mem_retractDomainS3_iff β p.2.1).mp p.2.2))
    have hs_cont : Continuous (fun p : ↥unitInterval × ↥(retractDomainS3 β.u) ↦
        Real.sqrt (1 - (p.1 : ℝ))) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).sqrt
    refine (quatAxisCoord β).symm.continuous.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_))
    fin_cases i
    · exact hn_cont.sqrt.mul (hcoord 0)
    · exact hs_cont.mul (hcoord 1)
    · exact hs_cont.mul (hcoord 2)
    · exact hn_cont.sqrt.mul (hcoord 3)

/-- Continuity of the deformation retraction `deformRetract β`. -/
@[continuity, fun_prop]
theorem continuous_deformRetract (β : OrthoBasis3) : Continuous (deformRetract β) :=
  (deformRetract β).continuous

/-- Adapted coordinates of `deformRetract β (s, q)`. -/
theorem quatAxisCoord_deformRetract (β : OrthoBasis3) (s : unitInterval)
    (q : retractDomainS3 β.u) :
    quatAxisCoord β (((deformRetract β (s, q) : Sphere3)) : Quaternion ℝ) =
      !₂[Real.sqrt (retractScale β s q.1) * quatAxisCoord β (q.1 : Quaternion ℝ) 0,
         Real.sqrt (1 - (s : ℝ)) * quatAxisCoord β (q.1 : Quaternion ℝ) 1,
         Real.sqrt (1 - (s : ℝ)) * quatAxisCoord β (q.1 : Quaternion ℝ) 2,
         Real.sqrt (retractScale β s q.1) * quatAxisCoord β (q.1 : Quaternion ℝ) 3] :=
  (quatAxisCoord β).apply_symm_apply _

/-- At $s = 0$, `deformRetract` is the identity on $D_{\mathbf{u}}$. -/
@[simp]
theorem deformRetract_zero (β : OrthoBasis3) (q : retractDomainS3 β.u) :
    deformRetract β (0, q) = q := by
  ext1; ext1; apply (quatAxisCoord β).injective; rw [quatAxisCoord_deformRetract]
  have hden := ne_of_gt ((mem_retractDomainS3_iff β q.1).mp q.2)
  have hnorm := sphere3_quatAxisCoord_normSq β q.1
  have hn0 : retractScale β 0 q.1 = 1 := by
    rw [retractScale]; simp only [Set.Icc.coe_zero, sub_zero, one_mul]
    rw [div_eq_one_iff_eq hden]; linarith
  ext i; fin_cases i <;> simp [hn0]

/-- At $s = 1$, `deformRetract` maps $D_{\mathbf{u}}$ into $\Gamma^\parallel_{\mathbf{u}}$. -/
theorem deformRetract_one_mem (β : OrthoBasis3) (q : retractDomainS3 β.u) :
    (deformRetract β (1, q) : Sphere3) ∈ parallelCircleS3 β.u := by
  rw [mem_parallelCircleS3_iff β, quatAxisCoord_deformRetract]; simp

/-- `deformRetract` fixes every point of $\Gamma^\parallel_{\mathbf{u}}$ for all $s \in [0, 1]$. -/
theorem deformRetract_eq_self_of_mem (β : OrthoBasis3) (s : unitInterval)
    {q : retractDomainS3 β.u} (hq : (q : Sphere3) ∈ parallelCircleS3 β.u) :
    deformRetract β (s, q) = q := by
  rcases (mem_parallelCircleS3_iff β q.1).mp hq with ⟨hx1, hx2⟩
  have hden1 : quatAxisCoord β (q.1 : Quaternion ℝ) 0 ^ 2 +
      quatAxisCoord β (q.1 : Quaternion ℝ) 3 ^ 2 = 1 := by
    have hnorm := sphere3_quatAxisCoord_normSq β q.1; rw [hx1, hx2] at hnorm; linarith
  have hn1 : retractScale β s q.1 = 1 := by rw [retractScale, hx1, hx2, hden1]; ring
  ext1; ext1; apply (quatAxisCoord β).injective
  rw [quatAxisCoord_deformRetract, hn1, hx1, hx2]
  ext i; fin_cases i
  · simp
  · simpa using hx1.symm
  · simpa using hx2.symm
  · simp

/-! ### Continuous Angle Lifting on $\Gamma^\parallel_{\mathbf{u}}$ -/

private lemma exists_angle_of_sq_add_sq_eq_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hs_sq : 1 - c ^ 2 = s ^ 2 := by linarith
  by_cases hs : 0 ≤ s
  · exact ⟨Real.arccos c, Real.cos_arccos hc1 hc2,
      by rw [Real.sin_arccos, hs_sq, Real.sqrt_sq hs]⟩
  · push Not at hs
    refine ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc1 hc2], ?_⟩
    have hneg : √((-s) ^ 2) = -s := Real.sqrt_sq (by linarith)
    rw [Real.sin_neg, Real.sin_arccos, hs_sq, show s ^ 2 = (-s) ^ 2 by ring, hneg, neg_neg]

/-- For any unit pure quaternion `u` and angle `θ`, `cos θ + sin θ • u` lies on `Sphere3`. -/
theorem angleToParallel_mem (u : PureQuat) (hu : ‖(u : Quaternion ℝ)‖ = 1) (θ : Real.Angle) :
    (Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ) ∈
      Metric.sphere (0 : Quaternion ℝ) 1 := by
  have hu_dot := OrthoBasis3.dot_self_of_quat_norm hu
  refine mem_sphere3_of_normSq_eq_one ?_; rw [Quaternion.normSq_def']
  have him : pureQuatCoordEquiv (quatImPure ((Real.Angle.cos θ : Quaternion ℝ) +
      Real.Angle.sin θ • (u : Quaternion ℝ))) =
      Real.Angle.sin θ • pureQuatCoordEquiv u := by simp [map_smul]
  have hdot : ((Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ)).imI ^ 2 +
      ((Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ)).imJ ^ 2 +
      ((Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ)).imK ^ 2 =
      Real.Angle.sin θ ^ 2 := by
    have h1 : pureQuatCoordEquiv (quatImPure ((Real.Angle.cos θ : Quaternion ℝ) +
        Real.Angle.sin θ • (u : Quaternion ℝ))) ⬝ᵥ
        pureQuatCoordEquiv (quatImPure ((Real.Angle.cos θ : Quaternion ℝ) +
        Real.Angle.sin θ • (u : Quaternion ℝ))) =
        ((Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ)).imI ^ 2 +
        ((Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ)).imJ ^ 2 +
        ((Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ)).imK ^ 2 := by
      simp [quatImPure, dotProduct, Fin.sum_univ_three, sq]
    rw [← h1, him, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu_dot,
      mul_one, ← sq]
  have hre : ((Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ)).re =
      Real.Angle.cos θ := by simp
  rw [hre, add_assoc (Real.Angle.cos θ ^ 2), add_assoc, hdot, Real.Angle.cos_sq_add_sin_sq]

/-- Map sending `θ : Real.Angle` to `cos θ + sin θ • u` on `parallelCircleS3 u`. -/
def angleToParallel (u : PureQuat) (hu : ‖(u : Quaternion ℝ)‖ = 1) (θ : Real.Angle) :
    parallelCircleS3 u :=
  ⟨⟨(Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ),
    angleToParallel_mem u hu θ⟩, Real.Angle.cos θ, Real.Angle.sin θ, rfl⟩

@[simp]
theorem coe_angleToParallel (u : PureQuat) (hu : ‖(u : Quaternion ℝ)‖ = 1)
    (θ : Real.Angle) : ((angleToParallel u hu θ : parallelCircleS3 u) : Quaternion ℝ) =
      (Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ) := rfl

/-- The angle parametrization `angleToParallel u hu : Real.Angle → parallelCircleS3 u` is
bijective. -/
theorem bijective_angleToParallel (u : PureQuat) (hu : ‖(u : Quaternion ℝ)‖ = 1) :
    Function.Bijective (angleToParallel u hu) := by
  have hu_dot := OrthoBasis3.dot_self_of_quat_norm hu
  refine ⟨fun θ₁ θ₂ h ↦ ?_, fun ⟨q, x₀, x₃, hq⟩ ↦ ?_⟩
  · have hq_eq : ((angleToParallel u hu θ₁ : parallelCircleS3 u) : Quaternion ℝ) =
        ((angleToParallel u hu θ₂ : parallelCircleS3 u) : Quaternion ℝ) :=
      congrArg (fun z : parallelCircleS3 u ↦ (z.1 : Quaternion ℝ)) h
    rw [coe_angleToParallel, coe_angleToParallel] at hq_eq
    have hcos : Real.Angle.cos θ₁ = Real.Angle.cos θ₂ := by
      simpa using congrArg (fun z : Quaternion ℝ ↦ z.re) hq_eq
    have him_val : ∀ θ : Real.Angle, pureQuatCoordEquiv (quatImPure
        ((Real.Angle.cos θ : Quaternion ℝ) + Real.Angle.sin θ • (u : Quaternion ℝ))) ⬝ᵥ
        pureQuatCoordEquiv u = Real.Angle.sin θ := by
      intro θ
      have him : pureQuatCoordEquiv (quatImPure ((Real.Angle.cos θ : Quaternion ℝ) +
          Real.Angle.sin θ • (u : Quaternion ℝ))) = Real.Angle.sin θ • pureQuatCoordEquiv u := by
        simp [map_smul]
      rw [him, smul_dotProduct, smul_eq_mul, hu_dot, mul_one]
    have hsin : Real.Angle.sin θ₁ = Real.Angle.sin θ₂ := by
      have him := congrArg (fun z : Quaternion ℝ ↦
        pureQuatCoordEquiv (quatImPure z) ⬝ᵥ pureQuatCoordEquiv u) hq_eq
      rwa [him_val θ₁, him_val θ₂] at him
    induction θ₁ using Real.Angle.induction_on with | h x₁ =>
    induction θ₂ using Real.Angle.induction_on with | h x₂ =>
    rw [Real.Angle.cos_coe, Real.Angle.cos_coe] at hcos
    rw [Real.Angle.sin_coe, Real.Angle.sin_coe] at hsin
    exact Real.Angle.cos_sin_inj hcos hsin
  · have hnsq : x₀ ^ 2 + x₃ ^ 2 = 1 := by
      have h1 := normSq_coe_sphere3 q; rw [Quaternion.normSq_def', hq] at h1
      have him : pureQuatCoordEquiv (quatImPure ((x₀ : Quaternion ℝ) +
          x₃ • (u : Quaternion ℝ))) = x₃ • pureQuatCoordEquiv u := by simp [map_smul]
      have hdot : ((x₀ : Quaternion ℝ) + x₃ • (u : Quaternion ℝ)).imI ^ 2 +
          ((x₀ : Quaternion ℝ) + x₃ • (u : Quaternion ℝ)).imJ ^ 2 +
          ((x₀ : Quaternion ℝ) + x₃ • (u : Quaternion ℝ)).imK ^ 2 = x₃ ^ 2 := by
        have h2 : pureQuatCoordEquiv (quatImPure ((x₀ : Quaternion ℝ) +
            x₃ • (u : Quaternion ℝ))) ⬝ᵥ pureQuatCoordEquiv (quatImPure ((x₀ : Quaternion ℝ) +
            x₃ • (u : Quaternion ℝ))) =
            ((x₀ : Quaternion ℝ) + x₃ • (u : Quaternion ℝ)).imI ^ 2 +
            ((x₀ : Quaternion ℝ) + x₃ • (u : Quaternion ℝ)).imJ ^ 2 +
            ((x₀ : Quaternion ℝ) + x₃ • (u : Quaternion ℝ)).imK ^ 2 := by
          simp [quatImPure, dotProduct, Fin.sum_univ_three, sq]
        rw [← h2, him, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu_dot,
          mul_one, ← sq]
      have hre : ((x₀ : Quaternion ℝ) + x₃ • (u : Quaternion ℝ)).re = x₀ := by simp
      rw [hre, add_assoc (x₀ ^ 2), add_assoc, hdot] at h1; exact h1
    obtain ⟨φ, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one hnsq
    refine ⟨(φ : Real.Angle), Subtype.ext (Subtype.ext ?_)⟩
    rw [coe_angleToParallel, Real.Angle.cos_coe, Real.Angle.sin_coe, hcos, hsin, hq]

/-- Homeomorphism between $\Gamma^\parallel_{\mathbf{u}} \subseteq S^3$ and `Real.Angle`. -/
def parallelCircleHomeomorphAngle (u : PureQuat) (hu : ‖(u : Quaternion ℝ)‖ = 1) :
    parallelCircleS3 u ≃ₜ Real.Angle :=
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * π)
  let e : Real.Angle ≃ parallelCircleS3 u :=
    Equiv.ofBijective (angleToParallel u hu) (bijective_angleToParallel u hu)
  have he : Continuous e := Continuous.subtype_mk (Continuous.subtype_mk
    ((Quaternion.continuous_coe.comp Real.Angle.continuous_cos).add
      (Real.Angle.continuous_sin.smul continuous_const)) _) _
  he.homeoOfEquivCompactToT2.symm

@[simp]
theorem parallelCircleHomeomorphAngle_symm_coe (u : PureQuat)
    (hu : ‖(u : Quaternion ℝ)‖ = 1) (θ : ℝ) :
    ((parallelCircleHomeomorphAngle u hu).symm (θ : Real.Angle) : Sphere3) =
      unitQuatAxisAngle u hu θ := by
  apply Subtype.ext
  change ((angleToParallel u hu (θ : Real.Angle) : parallelCircleS3 u) : Quaternion ℝ) =
      (unitQuatAxisAngle u hu θ : Quaternion ℝ)
  rw [coe_angleToParallel, Real.Angle.cos_coe, Real.Angle.sin_coe, coe_unitQuatAxisAngle]

/-- **Continuous angle lifting on $\Gamma^\parallel_{\mathbf{u}}$**: every continuous curve
$\alpha_1 : C(I, S^3)$ in $\Gamma^\parallel_{\mathbf{u}}$ lifts to a continuous angle
$\theta : C(I, \mathbb{R})$ with $\alpha_1(t) = \cos(\theta(t)) + \sin(\theta(t))\mathbf{u}$. -/
theorem exists_continuous_angle_of_mem_parallelCircleS3 (u : PureQuat)
    (hu : ‖(u : Quaternion ℝ)‖ = 1) (α₁ : C(unitInterval, Sphere3))
    (hα₁ : ∀ t, α₁ t ∈ parallelCircleS3 u) :
    ∃ θ : C(unitInterval, ℝ), ∀ t, α₁ t = unitQuatAxisAngle u hu (θ t) := by
  let e := parallelCircleHomeomorphAngle u hu
  let γ_sub : C(unitInterval, parallelCircleS3 u) :=
    ⟨fun t ↦ ⟨α₁ t, hα₁ t⟩, α₁.continuous.subtype_mk hα₁⟩
  let γ_ang : C(unitInterval, Real.Angle) := (e : C(parallelCircleS3 u, Real.Angle)).comp γ_sub
  have hcov : IsCoveringMap ((↑) : ℝ → Real.Angle) := AddCircle.isCoveringMap_coe (2 * π)
  obtain ⟨θ₀, hθ₀⟩ := Quotient.exists_rep (γ_ang 0)
  let θ : C(unitInterval, ℝ) := hcov.liftPath γ_ang θ₀ hθ₀.symm
  refine ⟨θ, fun t ↦ ?_⟩
  have hlift : (θ t : Real.Angle) = γ_ang t := congrFun (hcov.liftPath_lifts γ_ang θ₀ hθ₀.symm) t
  have hsub : e.symm (θ t : Real.Angle) = γ_sub t := by
    rw [hlift]; exact e.symm_apply_apply (γ_sub t)
  have hsphere : ((e.symm (θ t : Real.Angle) : parallelCircleS3 u) : Sphere3) = α₁ t :=
    congrArg Subtype.val hsub
  rw [parallelCircleHomeomorphAngle_symm_coe u hu (θ t)] at hsphere; exact hsphere.symm

/-! ### Constant-Angular-Velocity Curves and Stabilization Proposition -/

/-- Orthogonal conjugation preserves membership in $\mathrm{SO}(3)$. -/
theorem conj_mem_SO3_of_transpose_mul_self {P M : Matrix (Fin 3) (Fin 3) ℝ}
    (hPtP : Pᵀ * P = 1) (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    P * M * Pᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hPPt : P * Pᵀ = 1 := mul_eq_one_comm.mp hPtP
  have hM_orth : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM.1
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · calc (P * M * Pᵀ) * (P * M * Pᵀ)ᵀ
        = P * M * (Pᵀ * P) * Mᵀ * Pᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
      _ = P * (M * Mᵀ) * Pᵀ := by rw [hPtP, mul_one]; simp only [mul_assoc]
      _ = P * Pᵀ := by rw [hM_orth, mul_one]
      _ = 1 := hPPt
  · have hdetP : P.det * P.det = 1 := by
      calc P.det * P.det = Pᵀ.det * P.det := by rw [Matrix.det_transpose]
        _ = (Pᵀ * P).det := (Matrix.det_mul Pᵀ P).symm
        _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [hPtP]
        _ = 1 := Matrix.det_one
    have hM_det : M.det = 1 := hM.2
    calc (P * M * Pᵀ).det = P.det * M.det * Pᵀ.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (P.det * P.det) * M.det := by rw [Matrix.det_transpose]; ring
      _ = 1 * 1 := by rw [hdetP, hM_det]
      _ = 1 := one_mul 1

/-- Rotation by angle `ψ` around `β.u` expressed in `SO(3)`. -/
def constAngVelSO3 (β : OrthoBasis3) (ψ : ℝ) : SO3 :=
  ⟨β.toMatrix * (rotZ (-ψ) : Matrix (Fin 3) (Fin 3) ℝ) * β.toMatrixᵀ,
    conj_mem_SO3_of_transpose_mul_self β.toMatrix_transpose_mul_self (rotZ (-ψ)).2⟩

/-- Continuity of `constAngVelSO3 β`. -/
@[continuity, fun_prop]
theorem continuous_constAngVelSO3 (β : OrthoBasis3) : Continuous (constAngVelSO3 β) := by
  refine continuous_induced_rng.mpr ?_
  have hrot : Continuous fun ψ : ℝ ↦ (rotZ (-ψ) : Matrix (Fin 3) (Fin 3) ℝ) :=
    continuous_subtype_val.comp (continuous_rotZ.comp continuous_neg)
  exact (continuous_const.matrix_mul hrot).matrix_mul continuous_const

/-- Constant-angular-velocity curve $S_{a,\varphi}(t) \in \mathrm{SO}(3)$ in the orthonormal basis
$\beta_{\mathbf{u}} = (\mathbf{a}, \mathbf{b}, \mathbf{u})$. -/
def constAngVelRot (β : OrthoBasis3) (a φ : ℝ) : C(unitInterval, SO3) where
  toFun t := constAngVelSO3 β (a * t + φ)
  continuous_toFun := (continuous_constAngVelSO3 β).comp (by fun_prop)

@[simp]
theorem constAngVelRot_apply (β : OrthoBasis3) (a φ : ℝ) (t : unitInterval) :
    constAngVelRot β a φ t = constAngVelSO3 β (a * t + φ) := rfl

/-- Matrix representation of `constAngVelRot β a φ t` in the orthonormal basis
$\beta_{\mathbf{u}} = (\mathbf{a}, \mathbf{b}, \mathbf{u})$. -/
theorem constAngVelRot_in_basis (β : OrthoBasis3) (a φ : ℝ) (t : unitInterval) :
    β.toMatrixᵀ * (constAngVelRot β a φ t : Matrix (Fin 3) (Fin 3) ℝ) * β.toMatrix =
      Matrix.of ![![Real.cos (a * t + φ), -Real.sin (a * t + φ), 0],
        ![Real.sin (a * t + φ), Real.cos (a * t + φ), 0], ![0, 0, 1]] := by
  rw [constAngVelRot_apply]
  have hprod : β.toMatrixᵀ * (constAngVelSO3 β (a * t + φ) : Matrix (Fin 3) (Fin 3) ℝ) *
      β.toMatrix = (rotZ (-(a * t + φ)) : Matrix (Fin 3) (Fin 3) ℝ) := by
    calc β.toMatrixᵀ * (β.toMatrix * (rotZ (-(a * t + φ)) : Matrix (Fin 3) (Fin 3) ℝ) *
            β.toMatrixᵀ) * β.toMatrix
        = (β.toMatrixᵀ * β.toMatrix) * (rotZ (-(a * t + φ)) : Matrix (Fin 3) (Fin 3) ℝ) *
            (β.toMatrixᵀ * β.toMatrix) := by simp only [mul_assoc]
      _ = 1 * (rotZ (-(a * t + φ)) : Matrix (Fin 3) (Fin 3) ℝ) * 1 := by
            rw [β.toMatrix_transpose_mul_self]
      _ = (rotZ (-(a * t + φ)) : Matrix (Fin 3) (Fin 3) ℝ) := by rw [one_mul, mul_one]
  rw [hprod]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rotZ_apply, Matrix.of_apply, Real.cos_neg, Real.sin_neg, neg_neg]

private lemma so3_eq_of_mulVec_basis (β : OrthoBasis3) {M N : SO3}
    (ha : (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.a =
      (N : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.a)
    (hb : (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.b =
      (N : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.b)
    (hu : (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.u =
      (N : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.u) : M = N := by
  apply Subtype.ext; refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [β.expansion (Pi.single i 1), Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, ha, hb, hu]

private lemma constAngVelSO3_mulVec_basis (β : OrthoBasis3) (ψ : ℝ) :
    (constAngVelSO3 β ψ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.a =
      Real.cos ψ • pureQuatCoordEquiv β.a + Real.sin ψ • pureQuatCoordEquiv β.b ∧
    (constAngVelSO3 β ψ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.b =
      -Real.sin ψ • pureQuatCoordEquiv β.a + Real.cos ψ • pureQuatCoordEquiv β.b ∧
    (constAngVelSO3 β ψ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.u =
      pureQuatCoordEquiv β.u := by
  have hbase (j : Fin 3) : (constAngVelSO3 β ψ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ![pureQuatCoordEquiv β.a, pureQuatCoordEquiv β.b, pureQuatCoordEquiv β.u] j =
        β.toMatrix *ᵥ ((rotZ (-ψ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1) := by
    change (β.toMatrix * (rotZ (-ψ) : Matrix (Fin 3) (Fin 3) ℝ) * β.toMatrixᵀ) *ᵥ
      ![pureQuatCoordEquiv β.a, pureQuatCoordEquiv β.b, pureQuatCoordEquiv β.u] j = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, β.toMatrix_transpose_mulVec_basis]
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hbase 0
    have hcol : (rotZ (-ψ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 0 1 =
        Real.cos ψ • Pi.single 0 1 + Real.sin ψ • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hcol, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      β.toMatrix_mulVec_single, β.toMatrix_mulVec_single] at h0; exact h0
  · have h1 := hbase 1
    have hcol : (rotZ (-ψ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 1 1 =
        -Real.sin ψ • Pi.single 0 1 + Real.cos ψ • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hcol, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      β.toMatrix_mulVec_single, β.toMatrix_mulVec_single] at h1; exact h1
  · have h2 := hbase 2
    have hcol : (rotZ (-ψ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hcol, β.toMatrix_mulVec_single] at h2; exact h2

private lemma rho_unitQuatAxisAngle_eq_constAngVelSO3 (β : OrthoBasis3) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ ψ : ℝ, rho (unitQuatAxisAngle β.u β.u_quat_norm ψ) = constAngVelSO3 β (2 * ε * ψ) := by
  have hrod_a (ψ : ℝ) : (rho (unitQuatAxisAngle β.u β.u_quat_norm ψ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.a = Real.cos (2 * ψ) •
      pureQuatCoordEquiv β.a + Real.sin (2 * ψ) • (pureQuatCoordEquiv β.u ⨯₃
      pureQuatCoordEquiv β.a) := by
    rw [rho_mulVec, rodrigues_formula β.u β.u_quat_norm ψ β.a, pureQuat_inner_eq_dotProduct,
      β.a_dot_u, zero_smul, sub_zero, add_zero]
  have hrod_b (ψ : ℝ) : (rho (unitQuatAxisAngle β.u β.u_quat_norm ψ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.b = Real.cos (2 * ψ) •
      pureQuatCoordEquiv β.b + Real.sin (2 * ψ) • (pureQuatCoordEquiv β.u ⨯₃
      pureQuatCoordEquiv β.b) := by
    rw [rho_mulVec, rodrigues_formula β.u β.u_quat_norm ψ β.b, pureQuat_inner_eq_dotProduct,
      β.b_dot_u, zero_smul, sub_zero, add_zero]
  have hrod_u (ψ : ℝ) : (rho (unitQuatAxisAngle β.u β.u_quat_norm ψ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatCoordEquiv β.u = pureQuatCoordEquiv β.u := by
    rw [rho_mulVec, rodrigues_formula β.u β.u_quat_norm ψ β.u, pureQuat_inner_eq_dotProduct,
      β.u_dot_u, one_smul, sub_self, smul_zero, cross_self, smul_zero, add_zero, zero_add]
  rcases β.cross_u_a_eq_or_neg with hpos | hneg
  · refine ⟨1, Or.inl rfl, fun ψ ↦ ?_⟩
    have hcb : pureQuatCoordEquiv β.u ⨯₃ pureQuatCoordEquiv β.b = -pureQuatCoordEquiv β.a := by
      rw [← hpos, cross_cross_eq_smul_sub_smul', dotProduct_comm (pureQuatCoordEquiv β.u),
        β.a_dot_u, β.u_dot_u, one_smul, zero_smul, zero_sub]
    have h21 : (2 : ℝ) * 1 * ψ = 2 * ψ := by ring
    obtain ⟨ha, hb, hu⟩ := constAngVelSO3_mulVec_basis β (2 * 1 * ψ)
    rw [h21] at ha hb hu ⊢
    refine so3_eq_of_mulVec_basis β ?_ ?_ ?_
    · rw [hrod_a, hpos, ha]
    · rw [hrod_b, hcb, hb]; module
    · rw [hrod_u, hu]
  · refine ⟨-1, Or.inr rfl, fun ψ ↦ ?_⟩
    have hcb : pureQuatCoordEquiv β.u ⨯₃ pureQuatCoordEquiv β.b = pureQuatCoordEquiv β.a := by
      rw [show pureQuatCoordEquiv β.b = -(pureQuatCoordEquiv β.u ⨯₃ pureQuatCoordEquiv β.a) by
        rw [hneg, neg_neg], LinearMap.map_neg, cross_cross_eq_smul_sub_smul',
        dotProduct_comm (pureQuatCoordEquiv β.u), β.a_dot_u, β.u_dot_u, one_smul, zero_smul,
        zero_sub, neg_neg]
    have h2m1 : (2 : ℝ) * (-1) * ψ = -(2 * ψ) := by ring
    obtain ⟨ha, hb, hu⟩ := constAngVelSO3_mulVec_basis β (2 * (-1) * ψ)
    rw [h2m1] at ha hb hu ⊢; rw [Real.cos_neg, Real.sin_neg] at ha hb
    refine so3_eq_of_mulVec_basis β ?_ ?_ ?_
    · rw [hrod_a, hneg, ha]; module
    · rw [hrod_b, hcb, hb]; module
    · rw [hrod_u, hu]

private lemma constAngVelSO3_add_int_mul_two_pi (β : OrthoBasis3) (ψ : ℝ) (k : ℤ) :
    constAngVelSO3 β (ψ + k * (2 * π)) = constAngVelSO3 β ψ := by
  obtain ⟨ha₁, hb₁, hu₁⟩ := constAngVelSO3_mulVec_basis β (ψ + k * (2 * π))
  obtain ⟨ha₂, hb₂, hu₂⟩ := constAngVelSO3_mulVec_basis β ψ
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] at ha₁ hb₁
  exact so3_eq_of_mulVec_basis β (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm) (hu₁.trans hu₂.symm)

/-- **Stabilization of Rotation Curves**: any continuous curve $A : [0, 1] \to \mathrm{SO}(3)$
with $A(0), A(1) \in C^\parallel_{\mathbf{u}}$ avoiding $C^\perp_{\mathbf{u}}$ is homotopic
relative to $\{0, 1\}$ to $S_{a, \varphi}$ for some $a \in \mathbb{R}$ and
$\varphi \in [0, 2\pi)$. -/
theorem stabilize_rotation_curve (β : OrthoBasis3) (A : C(unitInterval, SO3))
    (h0 : A 0 ∈ parallelCircleSO3 β.u) (h1 : A 1 ∈ parallelCircleSO3 β.u)
    (havoid : ∀ t, A t ∉ perpCircleSO3 β.u) :
    ∃ a φ : ℝ, φ ∈ Set.Ico 0 (2 * π) ∧ A.HomotopicRel (constAngVelRot β a φ) {0, 1} := by
  obtain ⟨q₀, hq₀_par, hq₀_rho⟩ := h0
  let α : C(unitInterval, Sphere3) := isCoveringMap_rho.liftPath A q₀ hq₀_rho.symm
  have hα_lifts : ∀ t, rho (α t) = A t :=
    fun t ↦ congrFun (isCoveringMap_rho.liftPath_lifts A q₀ hq₀_rho.symm) t
  have hα_zero : α 0 ∈ parallelCircleS3 β.u := by
    have hz : α 0 = q₀ := isCoveringMap_rho.liftPath_zero A q₀ hq₀_rho.symm; rwa [hz]
  have hα_one : α 1 ∈ parallelCircleS3 β.u := by
    rw [← rho_mem_parallelCircleSO3_iff, hα_lifts 1]; exact h1
  have hα_dom : ∀ t, α t ∈ retractDomainS3 β.u := fun t ht ↦
    havoid t (by rw [← hα_lifts t, rho_mem_perpCircleSO3_iff]; exact ht)
  let α_dom : C(unitInterval, retractDomainS3 β.u) :=
    ⟨fun t ↦ ⟨α t, hα_dom t⟩, α.continuous.subtype_mk hα_dom⟩
  let α₁ : C(unitInterval, Sphere3) := ⟨fun t ↦ (deformRetract β (1, α_dom t) : Sphere3),
    continuous_subtype_val.comp
      ((deformRetract β).continuous.comp (continuous_const.prodMk α_dom.continuous))⟩
  let A₁ : C(unitInterval, SO3) := ⟨fun t ↦ rho (α₁ t), continuous_rho.comp α₁.continuous⟩
  have hrel₁ : A.HomotopicRel A₁ {0, 1} := by
    refine ⟨{
      toContinuousMap := ⟨fun p ↦ rho (deformRetract β (p.1, α_dom p.2) : Sphere3),
        continuous_rho.comp (continuous_subtype_val.comp ((deformRetract β).continuous.comp
          (continuous_fst.prodMk (α_dom.continuous.comp continuous_snd))))⟩
      map_zero_left := fun t ↦ by simp [α_dom, hα_lifts t]
      map_one_left := fun t ↦ rfl
      prop' := fun s t ht ↦ by
        rcases ht with rfl | ht
        · change rho (deformRetract β (s, α_dom 0) : Sphere3) = A 0
          rw [deformRetract_eq_self_of_mem β s hα_zero]; exact hα_lifts 0
        · rw [Set.mem_singleton_iff] at ht; subst ht
          change rho (deformRetract β (s, α_dom 1) : Sphere3) = A 1
          rw [deformRetract_eq_self_of_mem β s hα_one]; exact hα_lifts 1 }⟩
  obtain ⟨θ, hθ⟩ := exists_continuous_angle_of_mem_parallelCircleS3 β.u β.u_quat_norm α₁
    (fun t ↦ deformRetract_one_mem β (α_dom t))
  let a₀ : ℝ := θ 1 - θ 0; let φ₀ : ℝ := θ 0
  let A₂ : C(unitInterval, SO3) :=
    ⟨fun t ↦ rho (unitQuatAxisAngle β.u β.u_quat_norm (a₀ * t + φ₀)),
      continuous_rho.comp ((continuous_unitQuatAxisAngle β.u β.u_quat_norm).comp (by fun_prop))⟩
  have hrel₂ : A₁.HomotopicRel A₂ {0, 1} := by
    refine ⟨{
      toContinuousMap := ⟨fun p ↦ rho (unitQuatAxisAngle β.u β.u_quat_norm
        ((1 - (p.1 : ℝ)) * θ p.2 + (p.1 : ℝ) * (a₀ * p.2 + φ₀))),
        continuous_rho.comp ((continuous_unitQuatAxisAngle β.u β.u_quat_norm).comp (by fun_prop))⟩
      map_zero_left := fun t ↦ by simp [A₁, hθ t]
      map_one_left := fun t ↦ by simp [A₂]
      prop' := fun s t ht ↦ by
        rcases ht with rfl | ht
        · change rho (unitQuatAxisAngle β.u β.u_quat_norm
            ((1 - (s : ℝ)) * θ 0 + (s : ℝ) * (a₀ * ((0 : unitInterval) : ℝ) + φ₀))) = A₁ 0
          rw [show (1 - (s : ℝ)) * θ 0 + (s : ℝ) * (a₀ * ((0 : unitInterval) : ℝ) + φ₀) =
            θ 0 by simp [φ₀]; ring]; simp [A₁, hθ 0]
        · rw [Set.mem_singleton_iff] at ht; subst ht
          change rho (unitQuatAxisAngle β.u β.u_quat_norm
            ((1 - (s : ℝ)) * θ 1 + (s : ℝ) * (a₀ * ((1 : unitInterval) : ℝ) + φ₀))) = A₁ 1
          rw [show (1 - (s : ℝ)) * θ 1 + (s : ℝ) * (a₀ * ((1 : unitInterval) : ℝ) + φ₀) =
            θ 1 by simp only [Set.Icc.coe_one, mul_one, a₀, φ₀]; ring]; simp [A₁, hθ 1] }⟩
  obtain ⟨ε, _, hε⟩ := rho_unitQuatAxisAngle_eq_constAngVelSO3 β
  let a : ℝ := 2 * ε * a₀; let φ_raw : ℝ := 2 * ε * φ₀; let φ : ℝ := toIcoMod two_pi_pos 0 φ_raw
  have hφ_mem : φ ∈ Set.Ico 0 (2 * π) := by simpa [φ] using toIcoMod_mem_Ico two_pi_pos 0 φ_raw
  have hA₂_eq : A₂ = constAngVelRot β a φ := by
    ext1 t
    change rho (unitQuatAxisAngle β.u β.u_quat_norm (a₀ * t + φ₀)) = constAngVelSO3 β (a * t + φ)
    rw [hε (a₀ * t + φ₀)]
    have hshift : 2 * ε * (a₀ * t + φ₀) = (a * t + φ) + toIcoDiv two_pi_pos 0 φ_raw * (2 * π) := by
      have hdiv := toIcoMod_sub_self two_pi_pos 0 φ_raw
      rw [zsmul_eq_mul] at hdiv; push_cast at hdiv
      dsimp only [φ] at hdiv ⊢; dsimp only [a, φ_raw]; linarith
    rw [hshift, constAngVelSO3_add_int_mul_two_pi]
  rw [hA₂_eq] at hrel₂; exact ⟨a, φ, hφ_mem, hrel₁.trans hrel₂⟩

/-- Explicit witness for the factor-of-2 discrepancy in the proof of the stabilization
proposition (`arXiv:2108.06307v1`, Section 9, line 766). -/
theorem prop4_proof_step_factor_two_witness :
    let β := OrthoBasis3.wobble
    let a₀ : ℝ := π
    let φ₀ : ℝ := 0
    (∀ t : unitInterval, rho (unitQuatAxisAngle β.u β.u_quat_norm (a₀ * t + φ₀)) = shoveIt360 t) ∧
    constAngVelRot β (a₀ / 2) (φ₀ / 2) 1 ≠ shoveIt360 1 ∧
    ¬ shoveIt360.toContinuousMap.HomotopicRel
        (constAngVelRot β (a₀ / 2) (φ₀ / 2)) {0, 1} ∧
    constAngVelRot β (-2 * a₀) 0 = shoveIt360.toContinuousMap := by
  intro β a₀ φ₀
  have hwobble_eq : ∀ ψ : ℝ, (constAngVelSO3 β ψ : Matrix (Fin 3) (Fin 3) ℝ) =
      (rotZ (-ψ) : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro ψ; change β.toMatrix * (rotZ (-ψ) : Matrix (Fin 3) (Fin 3) ℝ) * β.toMatrixᵀ = _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [β, OrthoBasis3.wobble, OrthoBasis3.toMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  have h1 : ∀ t : unitInterval,
      rho (unitQuatAxisAngle β.u β.u_quat_norm (a₀ * t + φ₀)) = shoveIt360 t := by
    intro t
    have hq : unitQuatAxisAngle β.u β.u_quat_norm (a₀ * t + φ₀) =
        mkSphere3 (Real.cos (π * t)) 0 0 (-Real.sin (π * t)) (by
          linear_combination Real.cos_sq_add_sin_sq (π * t)) := by
      apply Subtype.ext; rw [coe_unitQuatAxisAngle, coe_mkSphere3]
      ext <;> simp [β, OrthoBasis3.wobble, a₀, φ₀]
    rw [hq, rho_ZW_halfAngle, shoveIt360_apply]
  have h2 : constAngVelRot β (a₀ / 2) (φ₀ / 2) 1 ≠ shoveIt360 1 := by
    intro heq
    have h00 : (constAngVelRot β (a₀ / 2) (φ₀ / 2) 1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 =
        (shoveIt360 1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 :=
      congr_arg (fun M : SO3 ↦ (M : Matrix (Fin 3) (Fin 3) ℝ) 0 0) heq
    rw [constAngVelRot_apply, hwobble_eq] at h00; simp [a₀, φ₀, Real.cos_pi_div_two] at h00
  have h3 : ¬ shoveIt360.toContinuousMap.HomotopicRel
      (constAngVelRot β (a₀ / 2) (φ₀ / 2)) {0, 1} := by
    rintro ⟨H⟩
    have hz : H (0, 1) = shoveIt360.toContinuousMap 1 := H.map_zero_left 1
    have ho : H (1, 1) = constAngVelRot β (a₀ / 2) (φ₀ / 2) 1 := H.map_one_left 1
    have h_at1 : H (0, 1) = H (1, 1) :=
      (H.eq_fst 0 (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))).trans
        (H.eq_fst 1 (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))).symm
    rw [hz, ho] at h_at1; exact h2 h_at1.symm
  have h4 : constAngVelRot β (-2 * a₀) 0 = shoveIt360.toContinuousMap := by
    ext1 t; apply Subtype.ext; rw [constAngVelRot_apply, hwobble_eq]; simp [a₀, shoveIt360_apply]
  exact ⟨h1, h2, h3, h4⟩

end

end Papers.arxiv_2108_06307
