module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Mark W. Spong,
   "Quadratic Optimization-Based Nonlinear Control for Protein Conformation Prediction",
   arXiv:2104.13147 (v1), https://arxiv.org/abs/2104.13147. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Kinematics, KCM Potentials, and Control-Affine Dynamics for Protein Folding

This module formalizes the mathematical preliminaries, kinematic linkage geometry, kinetostatic
compliance method (KCM) interatomic potentials and spatial force gradients, KCM conformational
difference equation, and nonlinear control-affine system formulation for protein backbone folding
under standard Lean axioms.

## Main definitions and results

* `Vec3`, `Conformation`, `GeneralizedForce`, `maxNorm`, `l1Norm`, `onesVec`: Euclidean state
  and generalized force spaces together with the $\ell_\infty$ and $\ell_1$ norms, the all-ones
  vector, norm equivalence bounds, and the $\ell_1$–$\ell_\infty$ Hölder inequality.
* `skewCrossMatrix`, `axisAngleRotation`, `cumulativeRotation`, `axisVec`, `bodyVec`,
  `peptidePlaneRelVec`, `backboneAtomPos`: Rodrigues axis-angle rotations in $\mathrm{SO}(3)$,
  serial linkage cumulative rotations with $O(N)$ multiplicative recursion, rotated joint axis
  and body vectors, peptide-plane relative vectors, and backbone atom Cartesian coordinates.
* `interatomicDist`, `cartesianElectrostaticPotential`, `cartesianVdwPotential`,
  `cartesianFreeEnergy`, `electrostaticPotential`, `vdwPotential`, `aggregatedFreeEnergy`,
  `electrostaticAtomForce`, `vdwAtomForce`: pairwise Coulombic and Lennard-Jones potentials and
  exact spatial gradient identities $\mathbf{F}_i = -\nabla_{\mathbf{r}_i}\mathcal{G}$.
* `kcmTorque`, `kcmStep`, `kcmIter`, `kcmControlAffineRHS`, `kcmFeedback`, `kcmRefField`:
  KCM joint torque mapping, step-normalized conformational iteration, nonlinear control-affine
  ODE right-hand side, KCM state feedback law, and unit-$\ell_\infty$ KCM reference vector field.

## Source correspondence

* `section/prot_intro.tex` (Notation, lines 76–78) and
  `section/Supp.tex` (Section A, line 48): Euclidean norm,
  maximum norm $|\cdot|_\infty$, vector $1$-norm $|\cdot|_1$, and all-ones vector $\mathbf{e}_M$.
* `section/prot_dynmodel.tex` (Section II-A, lines 12–84,
  `\label{eq:kineProtu}`): 3D axis-angle rotations in $\mathrm{SO}(3)$, cumulative serial-chain
  rotations, axis and body vectors, peptide-plane linear combinations, and backbone coordinates.
* `section/prot_dynmodel.tex` (Section II-B, lines 85–134,
  `\label{eq:freePot}`, `\label{eq:elec}`, `\label{eq:vdw}`, `\label{eq:KCM_alg}`,
  `\label{eq:tau_KCM}`): electrostatic, van der Waals, and aggregated free-energy potentials,
  spatial force gradients, KCM joint torque, and KCM conformational iteration.
* `section/prot_ContProbFormulation.tex` (Section III,
  `\label{eq:KCM_ode}`, `\label{eq:KCM_control}`, `\label{eq:KCM_vecField}`): nonlinear
  control-affine ODE, KCM state feedback control law, and KCM reference vector field.
-/

public section

namespace Papers.arxiv_2104_13147

open scoped Matrix

/-! ### Canonical Euclidean state spaces and finite-dimensional norms -/

/-- Three-dimensional Cartesian Euclidean space $\mathbb{R}^3$ for atomic positions and axes. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
/-- Dihedral-angle conformation space $\mathbb{R}^{2N}$ for $N - 1$ peptide planes. -/
abbrev Conformation (N : ℕ) := EuclideanSpace ℝ (Fin (2 * N))
/-- Generalized rigid-link force and torque space $\mathbb{R}^{6N}$ across peptide planes. -/
abbrev GeneralizedForce (N : ℕ) := EuclideanSpace ℝ (Fin (6 * N))

section Norms
variable {M : ℕ}
/-- Coordinatewise maximum norm $|\mathbf{x}|_\infty = \max_i |x_i|$ on $\mathbb{R}^M$. -/
noncomputable def maxNorm (x : EuclideanSpace ℝ (Fin M)) : ℝ := ‖x.ofLp‖
/-- Definitional expansion of `maxNorm` via `x.ofLp`. -/
theorem maxNorm_def (x : EuclideanSpace ℝ (Fin M)) : maxNorm x = ‖x.ofLp‖ := by rfl
/-- Coordinatewise $\ell_1$ norm $|\mathbf{x}|_1 = \sum_i |x_i|$ on $\mathbb{R}^M$. -/
noncomputable def l1Norm (x : EuclideanSpace ℝ (Fin M)) : ℝ := ∑ i : Fin M, |x i|
/-- Definitional expansion of `l1Norm` as the sum of absolute coordinate values. -/
theorem l1Norm_def (x : EuclideanSpace ℝ (Fin M)) : l1Norm x = ∑ i : Fin M, |x i| := by rfl
/-- The all-ones vector $\mathbf{e}_M = [1, \dots, 1]^\top \in \mathbb{R}^M$. -/
noncomputable def onesVec (M : ℕ) : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (M : ℕ) : onesVec M = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl
/-- Every coordinate of `onesVec M` equals `1`. -/
@[simp, grind =] theorem onesVec_apply (M : ℕ) (i : Fin M) : onesVec M i = 1 := by rfl
/-- The maximum norm of the zero vector vanishes. -/
@[simp, grind =] theorem maxNorm_zero : maxNorm (0 : EuclideanSpace ℝ (Fin M)) = 0 := by
  simp [maxNorm]
/-- The maximum norm is invariant under negation. -/
@[simp, grind =] theorem maxNorm_neg (x : EuclideanSpace ℝ (Fin M)) :
    maxNorm (-x) = maxNorm x := by simp [maxNorm]
/-- The maximum norm is homogeneous with respect to real scalar multiplication. -/
theorem maxNorm_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin M)) :
    maxNorm (c • x) = |c| * maxNorm x := by simp [maxNorm, norm_smul, Real.norm_eq_abs]
/-- Triangle inequality for `maxNorm`. -/
theorem maxNorm_add_le (x y : EuclideanSpace ℝ (Fin M)) :
    maxNorm (x + y) ≤ maxNorm x + maxNorm y := by exact norm_add_le x.ofLp y.ofLp
/-- Reverse triangle inequality for `maxNorm`. -/
theorem abs_sub_maxNorm_le (x y : EuclideanSpace ℝ (Fin M)) :
    |maxNorm x - maxNorm y| ≤ maxNorm (x - y) := by exact abs_norm_sub_norm_le x.ofLp y.ofLp
/-- Each coordinate magnitude is bounded above by `maxNorm`. -/
theorem abs_apply_le_maxNorm (x : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    |x i| ≤ maxNorm x := by simpa [maxNorm, Real.norm_eq_abs] using norm_le_pi_norm x.ofLp i
/-- Upper bound characterization of `maxNorm` for nonnegative thresholds. -/
theorem maxNorm_le_iff {x : EuclideanSpace ℝ (Fin M)} {r : ℝ} (hr : 0 ≤ r) :
    maxNorm x ≤ r ↔ ∀ i : Fin M, |x i| ≤ r := by
  simp only [maxNorm, pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs]

/-- On a positive-dimensional space, `maxNorm` coincides with `Finset.sup'`. -/
theorem maxNorm_eq_sup' (hM : 0 < M) (x : EuclideanSpace ℝ (Fin M)) :
    maxNorm x = Finset.univ.sup'
      (by have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM; exact Finset.univ_nonempty)
      (fun i ↦ |x i|) := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM; exact Finset.univ_nonempty
  apply le_antisymm
  · have h0 : 0 ≤ Finset.univ.sup' hne (fun i ↦ |x i|) :=
      le_trans (abs_nonneg (x ⟨0, hM⟩))
        (Finset.le_sup' (fun i : Fin M ↦ |x i|) (Finset.mem_univ _))
    exact (maxNorm_le_iff h0).mpr fun i ↦
      Finset.le_sup' (fun j : Fin M ↦ |x j|) (Finset.mem_univ i)
  · exact Finset.sup'_le hne (fun i ↦ |x i|) fun i _ ↦ abs_apply_le_maxNorm x i

/-- The maximum norm is always nonnegative. -/
theorem maxNorm_nonneg (x : EuclideanSpace ℝ (Fin M)) : 0 ≤ maxNorm x := by
  exact norm_nonneg x.ofLp
/-- `maxNorm x` vanishes if and only if `x = 0`. -/
@[simp, grind =] theorem maxNorm_eq_zero_iff {x : EuclideanSpace ℝ (Fin M)} :
    maxNorm x = 0 ↔ x = 0 := by rw [maxNorm, norm_eq_zero]; exact WithLp.ofLp_eq_zero 2
/-- `maxNorm x` is strictly positive if and only if `x ≠ 0`. -/
theorem maxNorm_pos_iff {x : EuclideanSpace ℝ (Fin M)} : 0 < maxNorm x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ by simp [hx] at h, fun hx ↦
    lt_of_le_of_ne (maxNorm_nonneg x) (Ne.symm (maxNorm_eq_zero_iff.not.mpr hx))⟩

/-- The maximum norm is bounded above by the Euclidean norm. -/
theorem maxNorm_le_norm (x : EuclideanSpace ℝ (Fin M)) : maxNorm x ≤ ‖x‖ := by
  rw [maxNorm_le_iff (norm_nonneg x)]; intro i; rw [EuclideanSpace.norm_eq]
  apply Real.le_sqrt_of_sq_le
  rw [show |x i| ^ 2 = ‖x i‖ ^ 2 by simp [Real.norm_eq_abs]]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)

/-- The Euclidean norm on $\mathbb{R}^M$ is bounded by $\sqrt{M}\,|\mathbf{x}|_\infty$. -/
theorem norm_le_sqrt_mul_maxNorm (x : EuclideanSpace ℝ (Fin M)) :
    ‖x‖ ≤ Real.sqrt M * maxNorm x := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin M, ‖x i‖ ^ 2 ≤ M * maxNorm x ^ 2 := by
    calc ∑ i : Fin M, ‖x i‖ ^ 2 ≤ ∑ _i : Fin M, maxNorm x ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_maxNorm x i) 2
      _ = M * maxNorm x ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin M, ‖x i‖ ^ 2)
      ≤ Real.sqrt (M * maxNorm x ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt M * maxNorm x := by
        rw [Real.sqrt_mul (Nat.cast_nonneg M), Real.sqrt_sq (maxNorm_nonneg x)]

/-- On a positive-dimensional space, `onesVec M` has unit maximum norm. -/
theorem maxNorm_onesVec (hM : 0 < M) : maxNorm (onesVec M) = 1 := by
  rw [maxNorm_eq_sup' hM]; simp
/-- The Euclidean norm of `onesVec M` equals $\sqrt{M}$. -/
theorem norm_onesVec (M : ℕ) : ‖onesVec M‖ = Real.sqrt M := by rw [EuclideanSpace.norm_eq]; simp

/-- The $\ell_1$ norm of the zero vector vanishes. -/
@[simp, grind =] theorem l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ (Fin M)) = 0 := by
  simp [l1Norm]
/-- The $\ell_1$ norm is invariant under negation. -/
@[simp, grind =] theorem l1Norm_neg (x : EuclideanSpace ℝ (Fin M)) :
    l1Norm (-x) = l1Norm x := by simp [l1Norm]
/-- The $\ell_1$ norm is homogeneous with respect to real scalar multiplication. -/
theorem l1Norm_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin M)) :
    l1Norm (c • x) = |c| * l1Norm x := by simp [l1Norm, abs_mul, Finset.mul_sum]
/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le (x y : EuclideanSpace ℝ (Fin M)) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simpa [l1Norm, Finset.sum_add_distrib] using
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ abs_add_le (x i) (y i)
/-- The $\ell_1$ norm is always nonnegative. -/
theorem l1Norm_nonneg (x : EuclideanSpace ℝ (Fin M)) : 0 ≤ l1Norm x := by
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

/-- Finite-dimensional $\ell_1$–$\ell_\infty$ Hölder bound on inner products. -/
theorem abs_inner_le_l1Norm_mul_maxNorm (x y : EuclideanSpace ℝ (Fin M)) :
    |inner ℝ x y| ≤ l1Norm x * maxNorm y := by
  rw [PiLp.inner_apply]
  calc |∑ i : Fin M, inner ℝ (x i) (y i)|
      ≤ ∑ i : Fin M, |inner ℝ (x i) (y i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin M, |x i| * |y i| := Finset.sum_congr rfl fun i _ ↦ by simp [abs_mul, mul_comm]
    _ ≤ ∑ i : Fin M, |x i| * maxNorm y := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (abs_apply_le_maxNorm y i) (abs_nonneg (x i))
    _ = l1Norm x * maxNorm y := by rw [l1Norm, Finset.sum_mul]

end Norms

/-! ### 3D kinematic linkage and axis-angle rotations in $\mathrm{SO}(3)$ -/

/-- Skew-symmetric $3 \times 3$ cross-product matrix associated with `u : Vec3`. -/
def skewCrossMatrix (u : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -u 2, u 1], ![u 2, 0, -u 0], ![-u 1, u 0, 0]]
/-- Definitional expansion of `skewCrossMatrix`. -/
theorem skewCrossMatrix_def (u : Vec3) :
    skewCrossMatrix u = Matrix.of ![![0, -u 2, u 1], ![u 2, 0, -u 0], ![-u 1, u 0, 0]] := by rfl
/-- `skewCrossMatrix` is skew-symmetric: $[\mathbf{u}]_\times^\top = -[\mathbf{u}]_\times$. -/
theorem skewCrossMatrix_transpose (u : Vec3) : (skewCrossMatrix u)ᵀ = -skewCrossMatrix u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewCrossMatrix]

/-- Rodrigues axis-angle rotation matrix for angle `θ` about axis `u`. -/
noncomputable def axisAngleRotation (θ : ℝ) (u : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin θ • skewCrossMatrix u + (1 - Real.cos θ) • (skewCrossMatrix u * skewCrossMatrix u)
/-- Definitional expansion of `axisAngleRotation`. -/
theorem axisAngleRotation_def (θ : ℝ) (u : Vec3) : axisAngleRotation θ u =
    1 + Real.sin θ • skewCrossMatrix u +
      (1 - Real.cos θ) • (skewCrossMatrix u * skewCrossMatrix u) := by rfl
/-- Zero rotation angle gives the $3 \times 3$ identity matrix. -/
@[simp, grind =] theorem axisAngleRotation_zero (u : Vec3) : axisAngleRotation 0 u = 1 := by
  simp [axisAngleRotation]
/-- Transposing an axis-angle rotation negates the rotation angle. -/
theorem axisAngleRotation_transpose (θ : ℝ) (u : Vec3) :
    (axisAngleRotation θ u)ᵀ = axisAngleRotation (-θ) u := by
  simp [axisAngleRotation, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, skewCrossMatrix_transpose, neg_smul, ← smul_neg]

private theorem vec3_sum_sq_eq_one {u : Vec3} (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have h1 : Real.sqrt (∑ i : Fin 3, ‖u i‖ ^ 2) = 1 := by simpa [EuclideanSpace.norm_eq] using hu
  have h2 : ∑ i : Fin 3, ‖u i‖ ^ 2 = 1 := by
    nlinarith [Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖u i‖)]
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc] using h2

/-- Right orthogonality $R(\theta, \mathbf{u}) R(\theta, \mathbf{u})^\top = I$ for unit axes. -/
theorem axisAngleRotation_mul_transpose_self {u : Vec3} (hu : ‖u‖ = 1) (θ : ℝ) :
    axisAngleRotation θ u * (axisAngleRotation θ u)ᵀ = 1 := by
  have hu2 := vec3_sum_sq_eq_one hu
  rw [axisAngleRotation_transpose]; ext i j
  have hid : (axisAngleRotation θ u * axisAngleRotation (-θ) u) i j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        ((1 - Real.cos θ) ^ 2 * (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2))) *
          (skewCrossMatrix u * skewCrossMatrix u) i j := by
    fin_cases i <;> fin_cases j <;>
      simp [axisAngleRotation, skewCrossMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;> rw [Real.sin_sq] <;> ring
  rw [hid, hu2]; ring
/-- Left orthogonality $R(\theta, \mathbf{u})^\top R(\theta, \mathbf{u}) = I$ for unit axes. -/
theorem axisAngleRotation_transpose_mul_self {u : Vec3} (hu : ‖u‖ = 1) (θ : ℝ) :
    (axisAngleRotation θ u)ᵀ * axisAngleRotation θ u = 1 := by
  simpa [axisAngleRotation_transpose] using axisAngleRotation_mul_transpose_self hu (-θ)
/-- Every axis-angle rotation about a unit vector has determinant `1`. -/
theorem det_axisAngleRotation {u : Vec3} (hu : ‖u‖ = 1) (θ : ℝ) :
    (axisAngleRotation θ u).det = 1 := by
  have hu2 := vec3_sum_sq_eq_one hu
  have hid : (axisAngleRotation θ u).det =
      (1 - (1 - Real.cos θ) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) ^ 2 +
        Real.sin θ ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
    simp [Matrix.det_fin_three, axisAngleRotation, skewCrossMatrix]; ring
  rw [hid, hu2]; linarith [Real.sin_sq_add_cos_sq θ]
/-- Axis-angle rotation about a unit vector belongs to $\mathrm{SO}(3)$. -/
theorem axisAngleRotation_mem_specialOrthogonalGroup {u : Vec3} (hu : ‖u‖ = 1) (θ : ℝ) :
    axisAngleRotation θ u ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨axisAngleRotation_mul_transpose_self hu θ, det_axisAngleRotation hu θ⟩
/-- An axis-angle rotation fixes its rotation axis $\mathbf{u}$. -/
theorem axisAngleRotation_toEuclideanLin_self (θ : ℝ) (u : Vec3) :
    (axisAngleRotation θ u).toEuclideanLin u = u := by
  have hku : (skewCrossMatrix u).toEuclideanLin u = 0 := by
    ext i; fin_cases i <;>
      simp [Matrix.toLpLin_apply, skewCrossMatrix, dotProduct, Fin.sum_univ_three] <;> ring
  simp [axisAngleRotation, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hku]

/-- Any matrix in $\mathrm{SO}(3)$ acts as a Euclidean norm isometry on `Vec3`. -/
theorem norm_toEuclideanLin_of_mem_specialOrthogonalGroup {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Vec3) :
    ‖A.toEuclideanLin v‖ = ‖v‖ := by
  have horth : Aᵀ * A = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp hA).1
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hadj : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
      simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
    have hmul : Aᵀ.toEuclideanLin (A.toEuclideanLin v) = (Aᵀ * A).toEuclideanLin v := by
      ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [← LinearMap.adjoint_inner_left, hadj, hmul, horth]; simp
  nlinarith [norm_nonneg (A.toEuclideanLin v), norm_nonneg v]
/-- Axis-angle rotation about a unit vector preserves Euclidean norms on `Vec3`. -/
theorem norm_axisAngleRotation_toEuclideanLin {u : Vec3} (hu : ‖u‖ = 1) (θ : ℝ) (v : Vec3) :
    ‖(axisAngleRotation θ u).toEuclideanLin v‖ = ‖v‖ :=
  norm_toEuclideanLin_of_mem_specialOrthogonalGroup
    (axisAngleRotation_mem_specialOrthogonalGroup hu θ) v

section Linkage
variable {N : ℕ}

/-- Cumulative serial-linkage rotation in $\mathrm{SO}(3)$ up to joint index `j`. -/
noncomputable def cumulativeRotation (u0 : Fin (2 * N) → Vec3) (θ : Conformation N)
    (j : Fin (2 * N)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (List.ofFn fun r : Fin (j.val + 1) ↦
    axisAngleRotation (θ ⟨r.val, by omega⟩) (u0 ⟨r.val, by omega⟩)).prod
/-- Definitional expansion of `cumulativeRotation`. -/
theorem cumulativeRotation_def (u0 : Fin (2 * N) → Vec3) (θ : Conformation N) (j : Fin (2 * N)) :
    cumulativeRotation u0 θ j = (List.ofFn fun r : Fin (j.val + 1) ↦
      axisAngleRotation (θ ⟨r.val, by omega⟩) (u0 ⟨r.val, by omega⟩)).prod := by rfl
/-- At the zero reference conformation, every cumulative rotation is the identity matrix. -/
@[simp, grind =] theorem cumulativeRotation_zero (u0 : Fin (2 * N) → Vec3) (j : Fin (2 * N)) :
    cumulativeRotation u0 0 j = 1 := by simp [cumulativeRotation, List.ofFn_const]
/-- Base case of `cumulativeRotation` at the first joint `0`. -/
theorem cumulativeRotation_first (u0 : Fin (2 * N) → Vec3) (θ : Conformation N) (h : 0 < 2 * N) :
    cumulativeRotation u0 θ ⟨0, h⟩ = axisAngleRotation (θ ⟨0, h⟩) (u0 ⟨0, h⟩) := by
  simp [cumulativeRotation]
/-- Direct-kinematics step recursion enabling $O(N)$ forward evaluation along the backbone. -/
theorem cumulativeRotation_castSucc_mul (u0 : Fin (2 * N) → Vec3) (θ : Conformation N)
    (j : ℕ) (h : j + 1 < 2 * N) : cumulativeRotation u0 θ ⟨j + 1, h⟩ =
      cumulativeRotation u0 θ ⟨j, by omega⟩ *
        axisAngleRotation (θ ⟨j + 1, h⟩) (u0 ⟨j + 1, h⟩) := by
  simp only [cumulativeRotation]; rw [List.ofFn_succ', List.prod_concat]; rfl
/-- For unit reference joint axes, `cumulativeRotation` lies in $\mathrm{SO}(3)$. -/
theorem cumulativeRotation_mem_specialOrthogonalGroup {u0 : Fin (2 * N) → Vec3}
    (hu0 : ∀ r, ‖u0 r‖ = 1) (θ : Conformation N) (j : Fin (2 * N)) :
    cumulativeRotation u0 θ j ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [cumulativeRotation]; apply Submonoid.list_prod_mem; intro A hA
  rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
  exact axisAngleRotation_mem_specialOrthogonalGroup (hu0 _) _

/-- Rotated joint unit axis vector at conformation `θ`. -/
noncomputable def axisVec (u0 : Fin (2 * N) → Vec3) (θ : Conformation N) (j : Fin (2 * N)) :
    Vec3 := (cumulativeRotation u0 θ j).toEuclideanLin (u0 j)
/-- Definitional expansion of `axisVec`. -/
theorem axisVec_def (u0 : Fin (2 * N) → Vec3) (θ : Conformation N) (j : Fin (2 * N)) :
    axisVec u0 θ j = (cumulativeRotation u0 θ j).toEuclideanLin (u0 j) := by rfl
/-- At zero conformation, `axisVec` recovers the reference axis `u0 j`. -/
@[simp, grind =] theorem axisVec_zero (u0 : Fin (2 * N) → Vec3) (j : Fin (2 * N)) :
    axisVec u0 0 j = u0 j := by simp [axisVec]
/-- When all reference axes have unit norm, every rotated axis vector has unit norm. -/
theorem norm_axisVec {u0 : Fin (2 * N) → Vec3} (hu0 : ∀ r, ‖u0 r‖ = 1)
    (θ : Conformation N) (j : Fin (2 * N)) : ‖axisVec u0 θ j‖ = 1 := by
  rw [axisVec, norm_toEuclideanLin_of_mem_specialOrthogonalGroup
    (cumulativeRotation_mem_specialOrthogonalGroup hu0 θ j), hu0 j]
/-- Rotated peptide-plane body vector at conformation `θ`. -/
noncomputable def bodyVec (u0 b0 : Fin (2 * N) → Vec3) (θ : Conformation N) (j : Fin (2 * N)) :
    Vec3 := (cumulativeRotation u0 θ j).toEuclideanLin (b0 j)
/-- Definitional expansion of `bodyVec`. -/
theorem bodyVec_def (u0 b0 : Fin (2 * N) → Vec3) (θ : Conformation N) (j : Fin (2 * N)) :
    bodyVec u0 b0 θ j = (cumulativeRotation u0 θ j).toEuclideanLin (b0 j) := by rfl
/-- At zero conformation, `bodyVec` recovers the reference body vector `b0 j`. -/
@[simp, grind =] theorem bodyVec_zero (u0 b0 : Fin (2 * N) → Vec3) (j : Fin (2 * N)) :
    bodyVec u0 b0 0 j = b0 j := by simp [bodyVec]
/-- Rigid rotation preserves the Euclidean length of every body vector. -/
theorem norm_bodyVec {u0 : Fin (2 * N) → Vec3} (hu0 : ∀ r, ‖u0 r‖ = 1)
    (b0 : Fin (2 * N) → Vec3) (θ : Conformation N) (j : Fin (2 * N)) :
    ‖bodyVec u0 b0 θ j‖ = ‖b0 j‖ :=
  norm_toEuclideanLin_of_mem_specialOrthogonalGroup
    (cumulativeRotation_mem_specialOrthogonalGroup hu0 θ j) (b0 j)
/-- Relative interatomic vector within the `i`-th peptide plane ($0 \le i < N - 1$). -/
noncomputable def peptidePlaneRelVec (u0 b0 : Fin (2 * N) → Vec3) (k₁ k₂ : ℝ)
    (θ : Conformation N) (i : Fin (N - 1)) : Vec3 :=
  k₁ • bodyVec u0 b0 θ ⟨2 * i.val + 1, by omega⟩ + k₂ • bodyVec u0 b0 θ ⟨2 * i.val + 2, by omega⟩
/-- Definitional expansion of `peptidePlaneRelVec`. -/
theorem peptidePlaneRelVec_def (u0 b0 : Fin (2 * N) → Vec3) (k₁ k₂ : ℝ)
    (θ : Conformation N) (i : Fin (N - 1)) : peptidePlaneRelVec u0 b0 k₁ k₂ θ i =
      k₁ • bodyVec u0 b0 θ ⟨2 * i.val + 1, by omega⟩ +
        k₂ • bodyVec u0 b0 θ ⟨2 * i.val + 2, by omega⟩ := by rfl
/-- At zero conformation, `peptidePlaneRelVec` evaluates on `b0`. -/
@[simp, grind =] theorem peptidePlaneRelVec_zero (u0 b0 : Fin (2 * N) → Vec3)
    (k₁ k₂ : ℝ) (i : Fin (N - 1)) : peptidePlaneRelVec u0 b0 k₁ k₂ 0 i =
      k₁ • b0 ⟨2 * i.val + 1, by omega⟩ + k₂ • b0 ⟨2 * i.val + 2, by omega⟩ := by
  simp [peptidePlaneRelVec]
/-- Cartesian coordinate of the `i`-th backbone atom with the N-terminus at the origin. -/
noncomputable def backboneAtomPos (u0 b0 : Fin (2 * N) → Vec3) (θ : Conformation N)
    (i : Fin (2 * N - 1)) : Vec3 := ∑ j : Fin (i.val + 1), bodyVec u0 b0 θ ⟨j.val, by omega⟩
/-- Definitional expansion of `backboneAtomPos`. -/
theorem backboneAtomPos_def (u0 b0 : Fin (2 * N) → Vec3) (θ : Conformation N)
    (i : Fin (2 * N - 1)) : backboneAtomPos u0 b0 θ i =
      ∑ j : Fin (i.val + 1), bodyVec u0 b0 θ ⟨j.val, by omega⟩ := by rfl
/-- Step recursion for backbone atom Cartesian coordinates. -/
theorem backboneAtomPos_succ (u0 b0 : Fin (2 * N) → Vec3) (θ : Conformation N)
    (i : ℕ) (h : i + 1 < 2 * N - 1) : backboneAtomPos u0 b0 θ ⟨i + 1, h⟩ =
      backboneAtomPos u0 b0 θ ⟨i, by omega⟩ + bodyVec u0 b0 θ ⟨i + 1, by omega⟩ := by
  simp only [backboneAtomPos]; rw [Fin.sum_univ_castSucc]; rfl
end Linkage

/-! ### KCM interatomic potentials, spatial force gradients, and KCM iteration -/

section Potentials

variable {Na : ℕ}

/-- Pairwise Euclidean distance between atoms `i` and `j`. -/
noncomputable def interatomicDist (rPos : Fin Na → Vec3) (i j : Fin Na) : ℝ := ‖rPos i - rPos j‖
/-- Definitional expansion of `interatomicDist`. -/
theorem interatomicDist_def (rPos : Fin Na → Vec3) (i j : Fin Na) :
    interatomicDist rPos i j = ‖rPos i - rPos j‖ := by rfl
/-- Self-distance of an atom vanishes. -/
@[simp, grind =] theorem interatomicDist_self (rPos : Fin Na → Vec3) (i : Fin Na) :
    interatomicDist rPos i i = 0 := by simp [interatomicDist]
/-- Interatomic distance is symmetric in the atom indices. -/
theorem interatomicDist_comm (rPos : Fin Na → Vec3) (i j : Fin Na) :
    interatomicDist rPos i j = interatomicDist rPos j i := by exact norm_sub_rev (rPos i) (rPos j)

/-- Cartesian electrostatic Coulomb potential energy across all distinct atom pairs. -/
noncomputable def cartesianElectrostaticPotential (wElec eps : Matrix (Fin Na) (Fin Na) ℝ)
    (q : Fin Na → ℝ) (rPos : Fin Na → Vec3) : ℝ :=
  ∑ i : Fin Na, ∑ j ∈ Finset.univ.erase i,
    (wElec i j / (4 * Real.pi * eps i j)) * (q i * q j / interatomicDist rPos i j)
/-- Definitional expansion of `cartesianElectrostaticPotential`. -/
theorem cartesianElectrostaticPotential_def (wElec eps : Matrix (Fin Na) (Fin Na) ℝ)
    (q : Fin Na → ℝ) (rPos : Fin Na → Vec3) :
    cartesianElectrostaticPotential wElec eps q rPos = ∑ i : Fin Na, ∑ j ∈ Finset.univ.erase i,
      (wElec i j / (4 * Real.pi * eps i j)) * (q i * q j / interatomicDist rPos i j) := by rfl

/-- Cartesian van der Waals (Lennard-Jones 12-6) potential energy across distinct atom pairs. -/
noncomputable def cartesianVdwPotential (wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ)
    (R : Fin Na → ℝ) (rPos : Fin Na → Vec3) : ℝ :=
  ∑ i : Fin Na, ∑ j ∈ Finset.univ.erase i, wVdw i j * epsWell i j *
    (((R i + R j) / interatomicDist rPos i j) ^ 12 -
      2 * ((R i + R j) / interatomicDist rPos i j) ^ 6)
/-- Definitional expansion of `cartesianVdwPotential`. -/
theorem cartesianVdwPotential_def (wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ)
    (R : Fin Na → ℝ) (rPos : Fin Na → Vec3) :
    cartesianVdwPotential wVdw epsWell R rPos = ∑ i : Fin Na, ∑ j ∈ Finset.univ.erase i,
      wVdw i j * epsWell i j * (((R i + R j) / interatomicDist rPos i j) ^ 12 -
        2 * ((R i + R j) / interatomicDist rPos i j) ^ 6) := by rfl

/-- Cartesian aggregated free energy summing Coulombic and van der Waals potentials. -/
noncomputable def cartesianFreeEnergy (wElec eps wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ)
    (q R : Fin Na → ℝ) (rPos : Fin Na → Vec3) : ℝ :=
  cartesianElectrostaticPotential wElec eps q rPos + cartesianVdwPotential wVdw epsWell R rPos
/-- Definitional expansion of `cartesianFreeEnergy`. -/
theorem cartesianFreeEnergy_def (wElec eps wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ)
    (q R : Fin Na → ℝ) (rPos : Fin Na → Vec3) :
    cartesianFreeEnergy wElec eps wVdw epsWell q R rPos =
      cartesianElectrostaticPotential wElec eps q rPos +
        cartesianVdwPotential wVdw epsWell R rPos := by rfl

/-- Resultant Coulombic force vector on atom `i` under symmetric interaction weights. -/
noncomputable def electrostaticAtomForce (wElec eps : Matrix (Fin Na) (Fin Na) ℝ)
    (q : Fin Na → ℝ) (rPos : Fin Na → Vec3) (i : Fin Na) : Vec3 :=
  ∑ j ∈ Finset.univ.erase i, ((2 * wElec i j / (4 * Real.pi * eps i j)) *
    (q i * q j / interatomicDist rPos i j ^ 3)) • (rPos i - rPos j)
/-- Definitional expansion of `electrostaticAtomForce`. -/
theorem electrostaticAtomForce_def (wElec eps : Matrix (Fin Na) (Fin Na) ℝ)
    (q : Fin Na → ℝ) (rPos : Fin Na → Vec3) (i : Fin Na) :
    electrostaticAtomForce wElec eps q rPos i = ∑ j ∈ Finset.univ.erase i,
      ((2 * wElec i j / (4 * Real.pi * eps i j)) *
        (q i * q j / interatomicDist rPos i j ^ 3)) • (rPos i - rPos j) := by rfl

/-- Resultant van der Waals force vector on atom `i` under symmetric Lennard-Jones weights. -/
noncomputable def vdwAtomForce (wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ)
    (R : Fin Na → ℝ) (rPos : Fin Na → Vec3) (i : Fin Na) : Vec3 :=
  ∑ j ∈ Finset.univ.erase i, ((24 * wVdw i j * epsWell i j / interatomicDist rPos i j ^ 2) *
    (((R i + R j) / interatomicDist rPos i j) ^ 12 -
      ((R i + R j) / interatomicDist rPos i j) ^ 6)) • (rPos i - rPos j)
/-- Definitional expansion of `vdwAtomForce`. -/
theorem vdwAtomForce_def (wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ)
    (R : Fin Na → ℝ) (rPos : Fin Na → Vec3) (i : Fin Na) :
    vdwAtomForce wVdw epsWell R rPos i = ∑ j ∈ Finset.univ.erase i,
      ((24 * wVdw i j * epsWell i j / interatomicDist rPos i j ^ 2) *
        (((R i + R j) / interatomicDist rPos i j) ^ 12 -
          ((R i + R j) / interatomicDist rPos i j) ^ 6)) • (rPos i - rPos j) := by rfl

private theorem hasGradientAt_add {f g : Vec3 → ℝ} {f' g' x : Vec3}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).add (hasGradientAt_iff_hasFDerivAt.mp hg)

private theorem hasGradientAt_sum {ι : Type*} (s : Finset ι) {f : ι → Vec3 → ℝ} {f' : ι → Vec3}
    {x : Vec3} (hf : ∀ j ∈ s, HasGradientAt (f j) (f' j) x) :
    HasGradientAt (fun y ↦ ∑ j ∈ s, f j y) (∑ j ∈ s, f' j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_const x (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasGradientAt_add (hf a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem hasGradientAt_norm_sub {x₀ x : Vec3} (hx : x ≠ x₀) :
    HasGradientAt (fun y : Vec3 ↦ ‖y - x₀‖) (‖x - x₀‖⁻¹ • (x - x₀)) x := by
  have hd : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖x - x₀‖)) (‖x - x₀‖ ^ 2) := by
    simpa [Real.sqrt_sq (le_of_lt hd)] using Real.hasDerivAt_sqrt (ne_of_gt (sq_pos_of_pos hd))
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y : Vec3 ↦ ‖y - x₀‖ ^ 2) (x := x)
    hsqrt (TauCeti.hasGradientAt_norm_sq_sub x₀ x)
  have hfun : (Real.sqrt ∘ fun y : Vec3 ↦ ‖y - x₀‖ ^ 2) = fun y : Vec3 ↦ ‖y - x₀‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg (y - x₀))
  have hvec : (1 / (2 * ‖x - x₀‖)) • ((2 : ℝ) • (x - x₀)) = ‖x - x₀‖⁻¹ • (x - x₀) := by
    rw [smul_smul]; congr 1; field_simp [ne_of_gt hd]
  rw [hfun, hvec] at hcomp; exact hcomp

private theorem hasGradientAt_pairwise_potential (φ : Fin Na → Fin Na → ℝ → ℝ) (ψ : Fin Na → ℝ)
    (rPos : Fin Na → Vec3) (i : Fin Na) (hcol : ∀ j, j ≠ i → rPos i ≠ rPos j)
    (hφ : ∀ j ∈ Finset.univ.erase i, ∀ d, φ j i d = φ i j d)
    (hderiv : ∀ j ∈ Finset.univ.erase i, HasDerivAt (fun d ↦ 2 * φ i j d)
      (-ψ j * interatomicDist rPos i j) (interatomicDist rPos i j)) :
    HasGradientAt (fun ri ↦ ∑ a : Fin Na, ∑ b ∈ Finset.univ.erase a,
      φ a b (interatomicDist (Function.update rPos i ri) a b))
      (-(∑ j ∈ Finset.univ.erase i, ψ j • (rPos i - rPos j))) (rPos i) := by
  have hrew : (fun ri ↦ ∑ a : Fin Na, ∑ b ∈ Finset.univ.erase a,
        φ a b (interatomicDist (Function.update rPos i ri) a b)) =
      fun ri ↦ (∑ j ∈ Finset.univ.erase i, 2 * φ i j ‖ri - rPos j‖) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase a).erase i,
          φ a b (interatomicDist rPos a b) := by
    ext ri; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 : (∑ b ∈ Finset.univ.erase i,
        φ i b (interatomicDist (Function.update rPos i ri) i b)) =
        ∑ j ∈ Finset.univ.erase i, φ i j ‖ri - rPos j‖ :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [interatomicDist, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have h2 : (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase a,
        φ a b (interatomicDist (Function.update rPos i ri) a b)) =
        (∑ a ∈ Finset.univ.erase i, φ i a ‖ri - rPos a‖) +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase a).erase i,
            φ a b (interatomicDist rPos a b) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hai : a ≠ i := (Finset.mem_erase.mp ha).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩)]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b hb ↦ by
        simp [interatomicDist, Function.update_of_ne hai,
          Function.update_of_ne (Finset.mem_erase.mp hb).1])
      simp only [interatomicDist, Function.update_self, Function.update_of_ne hai,
        norm_sub_rev (rPos a) ri]; exact hφ a ha ‖ri - rPos a‖
    rw [h1, h2, ← add_assoc, ← Finset.sum_add_distrib]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hrew]
  have hsum : HasGradientAt (fun ri ↦ ∑ j ∈ Finset.univ.erase i, 2 * φ i j ‖ri - rPos j‖)
      (∑ j ∈ Finset.univ.erase i, (-ψ j) • (rPos i - rPos j)) (rPos i) := by
    refine hasGradientAt_sum (Finset.univ.erase i) fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hd : interatomicDist rPos i j ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hcol j hji))
    have hcomp := HasDerivAt.comp_hasGradientAt (g := fun ri : Vec3 ↦ ‖ri - rPos j‖)
      (x := rPos i) (hderiv j hj) (hasGradientAt_norm_sub (hcol j hji))
    have hvec : (-ψ j * interatomicDist rPos i j) • (‖rPos i - rPos j‖⁻¹ • (rPos i - rPos j)) =
        (-ψ j) • (rPos i - rPos j) := by
      rw [smul_smul]; congr 1
      change (-ψ j * interatomicDist rPos i j) * (interatomicDist rPos i j)⁻¹ = -ψ j
      field_simp [hd]
    rw [Function.comp_def, hvec] at hcomp; exact hcomp
  simpa [Finset.sum_neg_distrib, neg_smul] using
    hasGradientAt_add hsum (hasGradientAt_const (rPos i) _)

/-- Spatial gradient identity for the Cartesian Coulombic potential at non-colliding
configurations with symmetric weights. -/
theorem hasGradientAt_cartesianElectrostaticPotential {wElec eps : Matrix (Fin Na) (Fin Na) ℝ}
    (hw : wElec.IsSymm) (heps : eps.IsSymm) (q : Fin Na → ℝ) {rPos : Fin Na → Vec3} {i : Fin Na}
    (hcol : ∀ j, j ≠ i → rPos i ≠ rPos j) : HasGradientAt
      (fun ri ↦ cartesianElectrostaticPotential wElec eps q (Function.update rPos i ri))
      (-electrostaticAtomForce wElec eps q rPos i) (rPos i) := by
  refine hasGradientAt_pairwise_potential
    (fun a b d ↦ (wElec a b / (4 * Real.pi * eps a b)) * (q a * q b / d))
    (fun j ↦ (2 * wElec i j / (4 * Real.pi * eps i j)) *
      (q i * q j / interatomicDist rPos i j ^ 3))
    rPos i hcol (fun j _ d ↦ by simp only [hw.apply j i, heps.apply j i, mul_comm (q j) (q i)]) ?_
  intro j hj; set d₀ := interatomicDist rPos i j
  have hd : d₀ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hcol j (Finset.mem_erase.mp hj).1))
  let c : ℝ := (2 * wElec i j / (4 * Real.pi * eps i j)) * (q i * q j)
  have h1d := HasDerivAt.const_mul c (hasDerivAt_inv hd)
  have hfun : (fun d : ℝ ↦ c * d⁻¹) = fun d : ℝ ↦
      2 * ((wElec i j / (4 * Real.pi * eps i j)) * (q i * q j / d)) := by ext d; simp [c]; ring
  have hval : c * (-(d₀ ^ 2)⁻¹) =
      -((2 * wElec i j / (4 * Real.pi * eps i j)) * (q i * q j / d₀ ^ 3)) * d₀ := by
    simp only [c]; field_simp [hd]
  rw [hfun, hval] at h1d; exact h1d

/-- Spatial gradient identity for the Cartesian Lennard-Jones potential at non-colliding
configurations with symmetric weights. -/
theorem hasGradientAt_cartesianVdwPotential {wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ}
    (hw : wVdw.IsSymm) (heps : epsWell.IsSymm) (R : Fin Na → ℝ) {rPos : Fin Na → Vec3}
    {i : Fin Na} (hcol : ∀ j, j ≠ i → rPos i ≠ rPos j) : HasGradientAt
      (fun ri ↦ cartesianVdwPotential wVdw epsWell R (Function.update rPos i ri))
      (-vdwAtomForce wVdw epsWell R rPos i) (rPos i) := by
  refine hasGradientAt_pairwise_potential
    (fun a b d ↦ wVdw a b * epsWell a b * (((R a + R b) / d) ^ 12 - 2 * ((R a + R b) / d) ^ 6))
    (fun j ↦ (24 * wVdw i j * epsWell i j / interatomicDist rPos i j ^ 2) *
      (((R i + R j) / interatomicDist rPos i j) ^ 12 -
        ((R i + R j) / interatomicDist rPos i j) ^ 6))
    rPos i hcol (fun j _ d ↦ by simp only [hw.apply j i, heps.apply j i, add_comm (R j) (R i)]) ?_
  intro j hj; set d₀ := interatomicDist rPos i j
  have hd : d₀ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hcol j (Finset.mem_erase.mp hj).1))
  let D := R i + R j
  have hquot : HasDerivAt (fun d : ℝ ↦ D / d) (-D / d₀ ^ 2) d₀ := by
    simpa [div_eq_mul_inv, neg_div] using HasDerivAt.const_mul D (hasDerivAt_inv hd)
  have h12 := (hasDerivAt_pow 12 (D / d₀)).comp d₀ hquot
  have h6 := HasDerivAt.const_mul 2 ((hasDerivAt_pow 6 (D / d₀)).comp d₀ hquot)
  have h1d : HasDerivAt
      (fun d : ℝ ↦ 2 * (wVdw i j * epsWell i j * ((D / d) ^ 12 - 2 * (D / d) ^ 6)))
      ((2 * (wVdw i j * epsWell i j)) * ((12 : ℝ) * (D / d₀) ^ 11 * (-D / d₀ ^ 2) -
        2 * ((6 : ℝ) * (D / d₀) ^ 5 * (-D / d₀ ^ 2)))) d₀ := by
    simpa [Function.comp_def, mul_assoc] using
      HasDerivAt.const_mul (2 * (wVdw i j * epsWell i j)) (h12.sub h6)
  have hval : (2 * (wVdw i j * epsWell i j)) *
      ((12 : ℝ) * (D / d₀) ^ 11 * (-D / d₀ ^ 2) - 2 * ((6 : ℝ) * (D / d₀) ^ 5 * (-D / d₀ ^ 2))) =
      -((24 * wVdw i j * epsWell i j / d₀ ^ 2) * ((D / d₀) ^ 12 - (D / d₀) ^ 6)) * d₀ := by
    field_simp [hd]; ring
  rw [hval] at h1d; exact h1d

/-- Spatial gradient identity for the aggregated Cartesian free energy. -/
theorem hasGradientAt_cartesianFreeEnergy {wElec eps wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ}
    (hwE : wElec.IsSymm) (hepsE : eps.IsSymm) (hwV : wVdw.IsSymm) (hepsV : epsWell.IsSymm)
    (q R : Fin Na → ℝ) {rPos : Fin Na → Vec3} {i : Fin Na} (hcol : ∀ j, j ≠ i → rPos i ≠ rPos j) :
    HasGradientAt
      (fun ri ↦ cartesianFreeEnergy wElec eps wVdw epsWell q R (Function.update rPos i ri))
      (-(electrostaticAtomForce wElec eps q rPos i + vdwAtomForce wVdw epsWell R rPos i))
      (rPos i) := by
  rw [neg_add]; exact hasGradientAt_add
    (hasGradientAt_cartesianElectrostaticPotential hwE hepsE q hcol)
    (hasGradientAt_cartesianVdwPotential hwV hepsV R hcol)

end Potentials

section ConformationPotentials

variable {N Na : ℕ}

/-- Conformation-space electrostatic potential evaluated along atomic kinematics `r`. -/
noncomputable def electrostaticPotential (wElec eps : Matrix (Fin Na) (Fin Na) ℝ)
    (q : Fin Na → ℝ) (r : Fin Na → Conformation N → Vec3) (θ : Conformation N) : ℝ :=
  cartesianElectrostaticPotential wElec eps q (fun i ↦ r i θ)
/-- Definitional expansion of `electrostaticPotential`. -/
theorem electrostaticPotential_def (wElec eps : Matrix (Fin Na) (Fin Na) ℝ) (q : Fin Na → ℝ)
    (r : Fin Na → Conformation N → Vec3) (θ : Conformation N) :
    electrostaticPotential wElec eps q r θ =
      cartesianElectrostaticPotential wElec eps q (fun i ↦ r i θ) := by rfl
/-- Conformation-space van der Waals potential evaluated along atomic kinematics `r`. -/
noncomputable def vdwPotential (wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ)
    (R : Fin Na → ℝ) (r : Fin Na → Conformation N → Vec3) (θ : Conformation N) : ℝ :=
  cartesianVdwPotential wVdw epsWell R (fun i ↦ r i θ)
/-- Definitional expansion of `vdwPotential`. -/
theorem vdwPotential_def (wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ) (R : Fin Na → ℝ)
    (r : Fin Na → Conformation N → Vec3) (θ : Conformation N) : vdwPotential wVdw epsWell R r θ =
      cartesianVdwPotential wVdw epsWell R (fun i ↦ r i θ) := by rfl
/-- Conformation-space aggregated free energy evaluated along atomic kinematics `r`. -/
noncomputable def aggregatedFreeEnergy (wElec eps wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ)
    (q R : Fin Na → ℝ) (r : Fin Na → Conformation N → Vec3) (θ : Conformation N) : ℝ :=
  cartesianFreeEnergy wElec eps wVdw epsWell q R (fun i ↦ r i θ)
/-- Definitional expansion of `aggregatedFreeEnergy`. -/
theorem aggregatedFreeEnergy_def (wElec eps wVdw epsWell : Matrix (Fin Na) (Fin Na) ℝ)
    (q R : Fin Na → ℝ) (r : Fin Na → Conformation N → Vec3) (θ : Conformation N) :
    aggregatedFreeEnergy wElec eps wVdw epsWell q R r θ =
      electrostaticPotential wElec eps q r θ + vdwPotential wVdw epsWell R r θ := by rfl

end ConformationPotentials

/-! ### KCM conformational dynamics, control-affine ODE, feedback, and reference field -/

section KCMDynamics

variable {N : ℕ} (J : Conformation N → Matrix (Fin (6 * N)) (Fin (2 * N)) ℝ)
  (F : Conformation N → GeneralizedForce N)

/-- KCM joint torque vector mapping generalized peptide-plane forces to dihedral joints. -/
noncomputable def kcmTorque (θ : Conformation N) : Conformation N := (J θ)ᵀ.toEuclideanLin (F θ)
/-- Definitional expansion of `kcmTorque`. -/
theorem kcmTorque_def (θ : Conformation N) : kcmTorque J F θ = (J θ)ᵀ.toEuclideanLin (F θ) := by
  rfl
/-- Single-step KCM conformational update normalized by $|\boldsymbol{\tau}|_\infty$. -/
noncomputable def kcmStep (h : ℝ) (θ : Conformation N) : Conformation N :=
  θ + (h / maxNorm (kcmTorque J F θ)) • kcmTorque J F θ
/-- Definitional expansion of `kcmStep`. -/
theorem kcmStep_def (h : ℝ) (θ : Conformation N) :
    kcmStep J F h θ = θ + (h / maxNorm (kcmTorque J F θ)) • kcmTorque J F θ := by rfl
/-- Iterated KCM conformational sequence starting from initial conformation `θ₀`. -/
noncomputable def kcmIter (h : ℝ) (θ₀ : Conformation N) (k : ℕ) : Conformation N :=
  (kcmStep J F h)^[k] θ₀
/-- Definitional expansion of `kcmIter`. -/
theorem kcmIter_def (h : ℝ) (θ₀ : Conformation N) (k : ℕ) :
    kcmIter J F h θ₀ k = (kcmStep J F h)^[k] θ₀ := by rfl
/-- Initial iterate of `kcmIter` equals `θ₀`. -/
@[simp, grind =] theorem kcmIter_zero (h : ℝ) (θ₀ : Conformation N) :
    kcmIter J F h θ₀ 0 = θ₀ := by rfl
/-- Step recurrence for `kcmIter`. -/
@[simp, grind =] theorem kcmIter_succ (h : ℝ) (θ₀ : Conformation N) (k : ℕ) :
    kcmIter J F h θ₀ (k + 1) = kcmStep J F h (kcmIter J F h θ₀ k) := by
  exact Function.iterate_succ_apply' (kcmStep J F h) k θ₀
/-- At any non-equilibrium conformation with $h \ge 0$, the maximum dihedral-angle increment of a
single KCM step equals $h$. -/
theorem maxNorm_kcmStep_sub {h : ℝ} {θ : Conformation N}
    (hh : 0 ≤ h) (hτ : kcmTorque J F θ ≠ 0) : maxNorm (kcmStep J F h θ - θ) = h := by
  have hm : 0 < maxNorm (kcmTorque J F θ) := maxNorm_pos_iff.mpr hτ
  rw [kcmStep, add_sub_cancel_left, maxNorm_smul,
    abs_of_nonneg (div_nonneg hh (le_of_lt hm)), div_mul_cancel₀ h (ne_of_gt hm)]

/-- Nonlinear control-affine right-hand side $\mathcal{J}^\top\mathcal{F} + \mathbf{u}_c$. -/
noncomputable def kcmControlAffineRHS (θ uc : Conformation N) : Conformation N :=
  kcmTorque J F θ + uc
/-- Definitional expansion of `kcmControlAffineRHS`. -/
theorem kcmControlAffineRHS_def (θ uc : Conformation N) :
    kcmControlAffineRHS J F θ uc = kcmTorque J F θ + uc := by rfl
/-- KCM state feedback control law $\mathbf{u}_{\mathrm{KCM}}(\boldsymbol{\theta})$. -/
noncomputable def kcmFeedback (θ : Conformation N) : Conformation N :=
  ((1 - maxNorm (kcmTorque J F θ)) / maxNorm (kcmTorque J F θ)) • kcmTorque J F θ
/-- Definitional expansion of `kcmFeedback`. -/
theorem kcmFeedback_def (θ : Conformation N) : kcmFeedback J F θ =
    ((1 - maxNorm (kcmTorque J F θ)) / maxNorm (kcmTorque J F θ)) • kcmTorque J F θ := by rfl
/-- KCM reference vector field normalized by $|\boldsymbol{\tau}(\boldsymbol{\theta})|_\infty$. -/
noncomputable def kcmRefField (θ : Conformation N) : Conformation N :=
  (maxNorm (kcmTorque J F θ))⁻¹ • kcmTorque J F θ
/-- Definitional expansion of `kcmRefField`. -/
theorem kcmRefField_def (θ : Conformation N) :
    kcmRefField J F θ = (maxNorm (kcmTorque J F θ))⁻¹ • kcmTorque J F θ := by rfl

/-- Decomposition of `kcmFeedback` as `kcmRefField` minus `kcmTorque` for nonzero torque. -/
theorem kcmFeedback_eq_kcmRefField_sub_kcmTorque {θ : Conformation N}
    (hτ : kcmTorque J F θ ≠ 0) : kcmFeedback J F θ = kcmRefField J F θ - kcmTorque J F θ := by
  have hm : maxNorm (kcmTorque J F θ) ≠ 0 := maxNorm_eq_zero_iff.not.mpr hτ
  have hscalar : (1 - maxNorm (kcmTorque J F θ)) / maxNorm (kcmTorque J F θ) =
      (maxNorm (kcmTorque J F θ))⁻¹ - 1 := by rw [sub_div, one_div, div_self hm]
  rw [kcmFeedback, hscalar, sub_smul, one_smul, kcmRefField]
/-- Substituting `kcmFeedback` into `kcmControlAffineRHS` yields `kcmRefField` for nonzero
torque. -/
theorem kcmControlAffineRHS_kcmFeedback {θ : Conformation N} (hτ : kcmTorque J F θ ≠ 0) :
    kcmControlAffineRHS J F θ (kcmFeedback J F θ) = kcmRefField J F θ := by
  rw [kcmControlAffineRHS, kcmFeedback_eq_kcmRefField_sub_kcmTorque J F hτ, add_sub_cancel]
/-- Every KCM step coincides with a forward Euler step of `kcmRefField` of step size `h`. -/
theorem kcmStep_eq_add_smul_kcmRefField (h : ℝ) (θ : Conformation N) :
    kcmStep J F h θ = θ + h • kcmRefField J F θ := by
  rw [kcmStep, kcmRefField, div_eq_mul_inv, mul_smul]
/-- At any non-equilibrium conformation, `kcmRefField` has unit maximum norm. -/
theorem maxNorm_kcmRefField {θ : Conformation N} (hτ : kcmTorque J F θ ≠ 0) :
    maxNorm (kcmRefField J F θ) = 1 := by
  have hm : 0 < maxNorm (kcmTorque J F θ) := maxNorm_pos_iff.mpr hτ
  rw [kcmRefField, maxNorm_smul, abs_of_pos (inv_pos.mpr hm), inv_mul_cancel₀ (ne_of_gt hm)]
/-- Unconditional maximum-norm bound on `kcmRefField`. -/
theorem maxNorm_kcmRefField_le_one (θ : Conformation N) : maxNorm (kcmRefField J F θ) ≤ 1 := by
  by_cases hτ : kcmTorque J F θ = 0
  · simp [kcmRefField, hτ]
  · exact le_of_eq (maxNorm_kcmRefField J F hτ)
/-- Unconditional Euclidean-norm bound on `kcmRefField`. -/
theorem norm_kcmRefField_le (θ : Conformation N) : ‖kcmRefField J F θ‖ ≤ Real.sqrt (2 * N) := by
  calc ‖kcmRefField J F θ‖ ≤ Real.sqrt (2 * N : ℕ) * maxNorm (kcmRefField J F θ) :=
        norm_le_sqrt_mul_maxNorm (kcmRefField J F θ)
    _ ≤ Real.sqrt (2 * N : ℕ) * 1 :=
        mul_le_mul_of_nonneg_left (maxNorm_kcmRefField_le_one J F θ) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * N) := by push_cast; ring

end KCMDynamics

end Papers.arxiv_2104_13147
