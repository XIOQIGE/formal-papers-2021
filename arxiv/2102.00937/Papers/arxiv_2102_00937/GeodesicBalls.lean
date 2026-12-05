module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Felipe Suarez, "Riemannian
   Perspective on Matrix Factorization", arXiv:2102.00937 (v1), https://arxiv.org/abs/2102.00937.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00937.DistancesGeodesics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Principal-Angle Balls, Angle Triangle Inequality, and Geodesic Continuity

This module develops the variational characterization of principal-angle balls
$\mathcal{N}_{[U]}(\phi)$, the maximum principal-angle triangle inequality, compact Hausdorff
topology and continuity of shortest geodesics on $\mathrm{Gr}(m, r)$, and the affine
Grassmannian chart $T(Z) = (U_\perp^\top Z)(U^\top Z)^{-1}$ used in the proof of Lemma 2 of
Kwangjun Ahn and Felipe Suarez, *Riemannian Perspective on Matrix Factorization*
(`arXiv:2102.00937v1`), under standard Lean axioms.

## Main declarations

- **Principal-angle balls and variational characterization**: `geodesicBall`,
  `mem_geodesicBall_iff`, `mem_geodesicBall_iff_forall_colSubspace`, plus counterexamples
  `exists_not_abs_inner_ge_cos_of_mem_geodesicBall` and
  `exists_not_claim_pos_of_mem_geodesicBall`.
- **Angle triangle inequality and geodesic continuity**: `forall_principalAngle_le_add_of_le`,
  `forall_principalAngle_lt_pi_div_two_of_mem_geodesicBall`,
  `GeodesicAlignment.principalAngle_curve_right`, `t2Space_grassmannQuot`,
  `continuous_principalAngle`, `continuousOn_shortestGeodesic`.
- **Orthonormal complement and affine chart norm**: `exists_compl_stiefelElem`,
  `isUnit_transpose_mul_of_lt_pi_div_two`, `spectralNorm_affineChart_eq_tan`.

## Source correspondence

- `main.tex`, lines 215–276 (Section 2.2, Lemma 2 setup and
  variational characterization).

## Formalization notes

- In `arXiv:2102.00937v1` (lines 228–232 and 254–257), the variational characterization in the
  proof of Lemma 2 minimizes $|\langle x, u \rangle|$ over all unit vectors $x \in
  \mathrm{col}([X])$ and $u \in \mathrm{col}([U])$ independently, and the auxiliary Claim asserts
  $\langle u, x \rangle \langle u, y \rangle > 0$ for every unit $u \in \mathrm{col}(U)$. Both
  fail for $r \ge 2$ (witnessed here in rank $2$); the true characterization is
  $\min_{\|x\|_2 = 1} \|U^\top x\|_2 \ge \cos(\phi)$ (`mem_geodesicBall_iff_forall_colSubspace`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2102_00937

/-! ### 1. Principal-Angle Balls and True Variational Characterization -/

section GeodesicBalls

private lemma mul_toEuclideanLin_eq {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- The principal-angle ball $\mathcal{N}_u(\phi) = \{ p \in \mathrm{Gr}(m, r) \mid
\forall i,\; \theta_i(p, u) \le \phi \}$. -/
def geodesicBall {m r : ℕ} (u : GrassmannQuot m r) (φ : ℝ) : Set (GrassmannQuot m r) :=
  {p | ∀ i : Fin r, principalAngle p u i ≤ φ}

theorem geodesicBall_def {m r : ℕ} (u : GrassmannQuot m r) (φ : ℝ) :
    geodesicBall u φ = {p | ∀ i : Fin r, principalAngle p u i ≤ φ} := rfl

@[simp, grind =]
theorem mem_geodesicBall_iff {m r : ℕ} {u p : GrassmannQuot m r} {φ : ℝ} :
    p ∈ geodesicBall u φ ↔ ∀ i : Fin r, principalAngle p u i ≤ φ := Iff.rfl

theorem self_mem_geodesicBall_of_nonneg {m r : ℕ} (u : GrassmannQuot m r) {φ : ℝ} (hφ : 0 ≤ φ) :
    u ∈ geodesicBall u φ := fun i ↦ by
  rw [principalAngle_self]; exact hφ

theorem geodesicBall_mono {m r : ℕ} (u : GrassmannQuot m r) {φ₁ φ₂ : ℝ} (h : φ₁ ≤ φ₂) :
    geodesicBall u φ₁ ⊆ geodesicBall u φ₂ := fun _ hp i ↦ (hp i).trans h

theorem mem_geodesicBall_iff_last {m r : ℕ} (hr : 0 < r) {u p : GrassmannQuot m r} {φ : ℝ} :
    p ∈ geodesicBall u φ ↔ principalAngle p u ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ ≤ φ := by
  refine ⟨fun hp ↦ hp _, fun h i ↦ ?_⟩
  have hi : i ≤ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ :=
    Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt i.2)
  exact (monotone_principalAngle p u hi).trans h

lemma norm_toEuclideanLin_of_isOrthonormalCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (w : EuclideanSpace ℝ (Fin n)) :
    ‖Q.toEuclideanLin w‖ = ‖w‖ := by
  have hsq : ‖Q.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq, hQ]
    simp [Matrix.toEuclideanLin]
  nlinarith [norm_nonneg (Q.toEuclideanLin w), norm_nonneg w]

theorem forall_singularValue_ge_iff_forall_norm_toEuclideanLin {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∀ i : Fin r, c ≤ A.singularValue i) ↔
      ∀ v : EuclideanSpace ℝ (Fin r), c * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
  have hU_orth : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hD.1
  have hV_orth : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hD.2.1
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hD.2.1
  have hsig_norm : ∀ v : EuclideanSpace ℝ (Fin r),
      ‖A.toEuclideanLin v‖ ^ 2 =
        ∑ i : Fin r, (A.singularValue i * (D.Vᵀ.toEuclideanLin v).ofLp i) ^ 2 := fun v ↦ by
    have hA_eq : A.toEuclideanLin v =
        D.U.toEuclideanLin (D.sigmaMatrix.toEuclideanLin (D.Vᵀ.toEuclideanLin v)) := by
      calc A.toEuclideanLin v
          = (D.U * D.sigmaMatrix * D.Vᵀ).toEuclideanLin v := by rw [hD.2.2.2.2, D.eval_def]
        _ = D.U.toEuclideanLin ((D.sigmaMatrix * D.Vᵀ).toEuclideanLin v) := by
            rw [Matrix.mul_assoc, mul_toEuclideanLin_eq]
        _ = D.U.toEuclideanLin (D.sigmaMatrix.toEuclideanLin (D.Vᵀ.toEuclideanLin v)) := by
            rw [mul_toEuclideanLin_eq]
    rw [hA_eq, norm_toEuclideanLin_of_isOrthonormalCols hU_orth, EuclideanSpace.norm_sq_eq]
    let y := D.Vᵀ.toEuclideanLin v
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcoord : (D.sigmaMatrix.toEuclideanLin y).ofLp a =
        A.singularValue a * y.ofLp a := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.FullSVD.sigmaMatrix_apply]
      rw [Finset.sum_eq_single a]
      · have hs : D.s ⟨a.1, Nat.lt_min.mpr ⟨a.2, a.2⟩⟩ = A.singularValue a := by
          rw [hD.singularValues_eq, Matrix.singularValue_def]
        simp [hs]
      · intro b _ hb
        have hne : a.1 ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  have hV_sum_eq : ∀ v : EuclideanSpace ℝ (Fin r),
      ∑ i : Fin r, (D.Vᵀ.toEuclideanLin v).ofLp i ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    rw [← norm_toEuclideanLin_of_isOrthonormalCols hVVt v, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  constructor
  · intro hsv v
    refine (sq_le_sq₀ (mul_nonneg hc (norm_nonneg v)) (norm_nonneg _)).mp ?_
    rw [hsig_norm v, mul_pow, ← hV_sum_eq v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    have hci : c ^ 2 ≤ A.singularValue i ^ 2 :=
      (sq_le_sq₀ hc (Matrix.singularValue_nonneg A i)).mpr (hsv i)
    nlinarith [sq_nonneg ((D.Vᵀ.toEuclideanLin v).ofLp i)]
  · intro hv i
    let v : EuclideanSpace ℝ (Fin r) := D.V.toEuclideanLin (EuclideanSpace.single i 1)
    have hvnorm : ‖v‖ = 1 := by
      rw [norm_toEuclideanLin_of_isOrthonormalCols hV_orth]; simp
    have hVtv : D.Vᵀ.toEuclideanLin v = EuclideanSpace.single i 1 := by
      rw [← mul_toEuclideanLin_eq, show D.Vᵀ * D.V = 1 from hV_orth]
      simp [Matrix.toEuclideanLin]
    have hnormA : ‖A.toEuclideanLin v‖ = A.singularValue i := by
      have hsq : ‖A.toEuclideanLin v‖ ^ 2 = A.singularValue i ^ 2 := by
        rw [hsig_norm v, hVtv, Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      nlinarith [norm_nonneg (A.toEuclideanLin v), Matrix.singularValue_nonneg A i]
    have hle := hv v
    rwa [hvnorm, mul_one, hnormA] at hle

/-- **True variational characterization** of $\mathcal{N}_{[U]}(\phi)$: for $\phi \in [0, \pi / 2]$,
$[X] \in \mathcal{N}_{[U]}(\phi)$ iff $\cos(\phi) \|x\|_2 \le \|U^\top x\|_2$ for all
$x \in \mathrm{col}(X)$. -/
theorem mem_geodesicBall_iff_forall_colSubspace {m r : ℕ} (X U : StiefelElem m r)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi / 2) :
    (⟦X⟧ : GrassmannQuot m r) ∈ geodesicBall (⟦U⟧ : GrassmannQuot m r) φ ↔
      ∀ x : EuclideanSpace ℝ (Fin m), x ∈ (colSubspace X).submodule →
        Real.cos φ * ‖x‖ ≤ ‖U.1ᵀ.toEuclideanLin x‖ := by
  have hcos_nonneg : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hang : (∀ i : Fin r, principalAngle (⟦X⟧ : GrassmannQuot m r) ⟦U⟧ i ≤ φ) ↔
      ∀ i : Fin r, Real.cos φ ≤ (U.1ᵀ * X.1).singularValue i := by
    refine forall_congr' fun i ↦ ?_
    have hc : principalAngle (⟦X⟧ : GrassmannQuot m r) ⟦U⟧ i =
        principalAngle (⟦U⟧ : GrassmannQuot m r) ⟦X⟧ i := principalAngle_comm _ _ i
    rw [hc, ← cos_principalAngle_eq_singularValue U X i]
    constructor
    · intro h
      exact Real.antitoneOn_cos
        ⟨principalAngle_nonneg (⟦U⟧ : GrassmannQuot m r) ⟦X⟧ i,
          (principalAngle_le_pi_div_two (⟦U⟧ : GrassmannQuot m r) ⟦X⟧ i).trans
            (by linarith [Real.pi_pos])⟩
        ⟨hφ0, hφ1.trans (by linarith [Real.pi_pos])⟩ h
    · intro h
      have hst := Real.strictAntiOn_cos.le_iff_ge
        ⟨hφ0, hφ1.trans (by linarith [Real.pi_pos])⟩
        ⟨principalAngle_nonneg (⟦U⟧ : GrassmannQuot m r) ⟦X⟧ i,
          (principalAngle_le_pi_div_two (⟦U⟧ : GrassmannQuot m r) ⟦X⟧ i).trans
            (by linarith [Real.pi_pos])⟩
      exact hst.mp h
  change (∀ i : Fin r, principalAngle (⟦X⟧ : GrassmannQuot m r) ⟦U⟧ i ≤ φ) ↔ _
  rw [hang, forall_singularValue_ge_iff_forall_norm_toEuclideanLin (U.1ᵀ * X.1) hcos_nonneg]
  constructor
  · intro hv x hx
    rcases hx with ⟨v, rfl⟩
    have hv' := hv v
    rw [norm_toEuclideanLin_of_isOrthonormalCols X.2 v, ← mul_toEuclideanLin_eq U.1ᵀ X.1 v]
    exact hv'
  · intro hx v
    have hx' := hx (X.1.toEuclideanLin v) ⟨v, rfl⟩
    rw [norm_toEuclideanLin_of_isOrthonormalCols X.2 v, ← mul_toEuclideanLin_eq U.1ᵀ X.1 v] at hx'
    exact hx'

/-- Counterexample on $\mathrm{Gr}(4, 2)$ showing that for $r \ge 2$ and $\phi \in [0, \pi / 4)$,
$[X] \in \mathcal{N}_{[U]}(\phi)$ does not imply $|\langle x, u \rangle| \ge \cos\phi$ for
arbitrary unit vectors $x \in \mathrm{col}(X)$ and $u \in \mathrm{col}(U)$. -/
theorem exists_not_abs_inner_ge_cos_of_mem_geodesicBall :
    ∃ (U X : StiefelElem 4 2) (x u : EuclideanSpace ℝ (Fin 4)),
      (⟦X⟧ : GrassmannQuot 4 2) ∈ geodesicBall ⟦U⟧ (Real.pi / 6) ∧
      x ∈ (colSubspace X).submodule ∧ u ∈ (colSubspace U).submodule ∧
      ‖x‖ = 1 ∧ ‖u‖ = 1 ∧ |⟪x, u⟫_ℝ| < Real.cos (Real.pi / 6) := by
  let U0 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hU0 : U0ᵀ * U0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U0, Matrix.mul_apply, Fin.sum_univ_four]
  let U : StiefelElem 4 2 := ⟨U0, hU0⟩
  let x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  have hxu : ⟪x, u⟫_ℝ = 0 := by simp [x, u, PiLp.inner_apply, PiLp.single_apply]
  have hx_mem : x ∈ (colSubspace U).submodule :=
    ⟨EuclideanSpace.single 0 1, by
      ext i; fin_cases i <;> simp [U, U0, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply]⟩
  have hu_mem : u ∈ (colSubspace U).submodule :=
    ⟨EuclideanSpace.single 1 1, by
      ext i; fin_cases i <;> simp [U, U0, u, Matrix.toEuclideanLin, Matrix.toLpLin_apply]⟩
  refine ⟨U, U, x, u, self_mem_geodesicBall_of_nonneg ⟦U⟧ (by positivity),
    hx_mem, hu_mem, by simp [x], by simp [u], ?_⟩
  rw [hxu, abs_zero, Real.cos_pi_div_six]; positivity

/-- Counterexample on $\mathrm{Gr}(4, 2)$ showing that for $r \ge 2$ and $\phi \in [0, \pi / 4)$,
having $[X], [Y] \in \mathcal{N}_{[U]}(\phi)$ and unit vectors $x \in \mathrm{col}(X)$,
$y \in \mathrm{col}(Y)$ with $\langle x, y \rangle \ge 0$ does not imply
$\langle u, x \rangle \cdot \langle u, y \rangle > 0$ for every unit vector
$u \in \mathrm{col}(U)$. -/
theorem exists_not_claim_pos_of_mem_geodesicBall :
    ∃ (U X Y : StiefelElem 4 2) (x y u : EuclideanSpace ℝ (Fin 4)),
      (⟦X⟧ : GrassmannQuot 4 2) ∈ geodesicBall ⟦U⟧ (Real.pi / 6) ∧
      (⟦Y⟧ : GrassmannQuot 4 2) ∈ geodesicBall ⟦U⟧ (Real.pi / 6) ∧
      x ∈ (colSubspace X).submodule ∧ y ∈ (colSubspace Y).submodule ∧
      u ∈ (colSubspace U).submodule ∧
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖u‖ = 1 ∧
      0 ≤ ⟪x, y⟫_ℝ ∧ ⟪u, x⟫_ℝ * ⟪u, y⟫_ℝ < 0 := by
  let U0 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hU0 : U0ᵀ * U0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U0, Matrix.mul_apply, Fin.sum_univ_four]
  let U : StiefelElem 4 2 := ⟨U0, hU0⟩
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  have he0_mem : e0 ∈ (colSubspace U).submodule :=
    ⟨EuclideanSpace.single 0 1, by
      ext i; fin_cases i <;> simp [U, U0, e0, Matrix.toEuclideanLin, Matrix.toLpLin_apply]⟩
  have he1_mem : e1 ∈ (colSubspace U).submodule :=
    ⟨EuclideanSpace.single 1 1, by
      ext i; fin_cases i <;> simp [U, U0, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply]⟩
  let x : EuclideanSpace ℝ (Fin 4) := (Real.sqrt 3 / 2) • e0 + (1 / 2 : ℝ) • e1
  let y : EuclideanSpace ℝ (Fin 4) := (Real.sqrt 3 / 2) • e0 - (1 / 2 : ℝ) • e1
  let u : EuclideanSpace ℝ (Fin 4) := e1
  have h00 : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
  have h11 : ⟪e1, e1⟫_ℝ = 1 := by simp [e1]
  have h01 : ⟪e0, e1⟫_ℝ = 0 := by simp [e0, e1, PiLp.inner_apply, PiLp.single_apply]
  have h10 : ⟪e1, e0⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxy : ⟪x, y⟫_ℝ = 1 / 2 := by
    simp only [x, y, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, h00, h01, h10, h11]
    nlinarith
  have hux : ⟪u, x⟫_ℝ = 1 / 2 := by
    simp only [u, x, inner_add_right, inner_smul_right, h10, h11]; norm_num
  have huy : ⟪u, y⟫_ℝ = -(1 / 2) := by
    simp only [u, y, inner_sub_right, inner_smul_right, h10, h11]; norm_num
  have hxnorm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [x, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, h00, h01, h10, h11]
      nlinarith
    nlinarith [norm_nonneg x]
  have hynorm : ‖y‖ = 1 := by
    have hsq : ‖y‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [y, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, h00, h01, h10, h11]
      nlinarith
    nlinarith [norm_nonneg y]
  refine ⟨U, U, U, x, y, u,
    self_mem_geodesicBall_of_nonneg ⟦U⟧ (by positivity),
    self_mem_geodesicBall_of_nonneg ⟦U⟧ (by positivity),
    Submodule.add_mem _ (Submodule.smul_mem _ _ he0_mem) (Submodule.smul_mem _ _ he1_mem),
    Submodule.sub_mem _ (Submodule.smul_mem _ _ he0_mem) (Submodule.smul_mem _ _ he1_mem),
    he1_mem, hxnorm, hynorm, by simp [u, e1], by linarith, by rw [hux, huy]; norm_num⟩

end GeodesicBalls

/-! ### 2. Angle Triangle Inequality, Geodesic Angles, and Continuity -/

section AngleTriangleAndContinuity

/-- Triangle inequality for the maximum principal angle when $\alpha + \beta \le \pi / 2$. -/
theorem forall_principalAngle_le_add_of_le {m r : ℕ} {a b c : GrassmannQuot m r}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : ∀ i : Fin r, principalAngle a b i ≤ α)
    (hbc : ∀ i : Fin r, principalAngle b c i ≤ β) (hsum : α + β ≤ Real.pi / 2) :
    ∀ i : Fin r, principalAngle a c i ≤ α + β := by
  by_cases hpi2 : α + β = Real.pi / 2
  · intro i; exact hpi2 ▸ principalAngle_le_pi_div_two a c i
  have hlt : α + β < Real.pi / 2 := lt_of_le_of_ne hsum hpi2
  have hα_lt : α < Real.pi / 2 := by linarith
  have hβ_lt : β < Real.pi / 2 := by linarith
  have hcos_α_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hcos_β_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt⟩
  have hsin_α_nonneg : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα (by linarith [Real.pi_pos])
  have hsin_β_nonneg : 0 ≤ Real.sin β :=
    Real.sin_nonneg_of_nonneg_of_le_pi hβ (by linarith [Real.pi_pos])
  obtain ⟨A, rfl⟩ := Quotient.exists_rep a
  obtain ⟨B, rfl⟩ := Quotient.exists_rep b
  obtain ⟨C, rfl⟩ := Quotient.exists_rep c
  have hab' : ∀ x : EuclideanSpace ℝ (Fin m), x ∈ (colSubspace A).submodule →
      Real.cos α * ‖x‖ ≤ ‖B.1ᵀ.toEuclideanLin x‖ :=
    (mem_geodesicBall_iff_forall_colSubspace A B hα hα_lt.le).mp hab
  have hbc' : ∀ y : EuclideanSpace ℝ (Fin m), y ∈ (colSubspace B).submodule →
      Real.cos β * ‖y‖ ≤ ‖C.1ᵀ.toEuclideanLin y‖ :=
    (mem_geodesicBall_iff_forall_colSubspace B C hβ hβ_lt.le).mp hbc
  have hcos_sum : Real.cos (α + β) = Real.cos α * Real.cos β - Real.sin α * Real.sin β :=
    Real.cos_add α β
  change (⟦A⟧ : GrassmannQuot m r) ∈ geodesicBall (⟦C⟧ : GrassmannQuot m r) (α + β)
  refine (mem_geodesicBall_iff_forall_colSubspace A C (add_nonneg hα hβ) hsum).mpr fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let u₀ : EuclideanSpace ℝ (Fin r) := B.1ᵀ.toEuclideanLin x
  let u : EuclideanSpace ℝ (Fin m) := B.1.toEuclideanLin u₀
  have hu_mem : u ∈ (colSubspace B).submodule := ⟨u₀, rfl⟩
  have hu_norm_eq : ‖u‖ = ‖u₀‖ := norm_toEuclideanLin_of_isOrthonormalCols B.2 u₀
  have hu_ge : Real.cos α * ‖x‖ ≤ ‖u‖ := hu_norm_eq ▸ hab' x hx
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (mul_pos hcos_α_pos hx_pos) hu_ge
  have hxu_inner : ⟪x, u⟫_ℝ = ‖u‖ ^ 2 := by
    calc ⟪x, u⟫_ℝ
        = ⟪B.1.toEuclideanLin u₀, x⟫_ℝ := real_inner_comm _ _
      _ = ⟪u₀, B.1ᵀ.toEuclideanLin x⟫_ℝ := inner_toEuclideanLin_transpose B.1 u₀ x
      _ = ‖u₀‖ ^ 2 := real_inner_self_eq_norm_sq u₀
      _ = ‖u‖ ^ 2 := by rw [hu_norm_eq]
  let y₀ : EuclideanSpace ℝ (Fin r) := C.1ᵀ.toEuclideanLin u
  let y : EuclideanSpace ℝ (Fin m) := C.1.toEuclideanLin y₀
  have hy_norm_eq : ‖y‖ = ‖y₀‖ := norm_toEuclideanLin_of_isOrthonormalCols C.2 y₀
  have hy_ge : Real.cos β * ‖u‖ ≤ ‖y‖ := hy_norm_eq ▸ hbc' u hu_mem
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (mul_pos hcos_β_pos hu_pos) hy_ge
  have huy_inner : ⟪u, y⟫_ℝ = ‖y‖ ^ 2 := by
    calc ⟪u, y⟫_ℝ
        = ⟪C.1.toEuclideanLin y₀, u⟫_ℝ := real_inner_comm _ _
      _ = ⟪y₀, C.1ᵀ.toEuclideanLin u⟫_ℝ := inner_toEuclideanLin_transpose C.1 y₀ u
      _ = ‖y₀‖ ^ 2 := real_inner_self_eq_norm_sq y₀
      _ = ‖y‖ ^ 2 := by rw [hy_norm_eq]
  let xhat : EuclideanSpace ℝ (Fin m) := (‖x‖⁻¹) • x
  let uhat : EuclideanSpace ℝ (Fin m) := (‖u‖⁻¹) • u
  let yhat : EuclideanSpace ℝ (Fin m) := (‖y‖⁻¹) • y
  have hxhat_norm : ‖xhat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
  have huhat_norm : ‖uhat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have hyhat_norm : ‖yhat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
  have hca : Real.cos α ≤ ⟪xhat, uhat⟫_ℝ := by
    have hinner : ⟪xhat, uhat⟫_ℝ = ‖u‖ / ‖x‖ := by
      simp only [xhat, uhat, inner_smul_left, inner_smul_right, conj_trivial, hxu_inner]
      field_simp [hx_pos.ne', hu_pos.ne']
    rw [hinner, le_div_iff₀ hx_pos]
    exact hu_ge
  have hcb : Real.cos β ≤ ⟪yhat, uhat⟫_ℝ := by
    have hinner : ⟪yhat, uhat⟫_ℝ = ‖y‖ / ‖u‖ := by
      have hyu : ⟪y, u⟫_ℝ = ‖y‖ ^ 2 := (real_inner_comm _ _).trans huy_inner
      simp only [yhat, uhat, inner_smul_left, inner_smul_right, conj_trivial, hyu]
      field_simp [hu_pos.ne', hy_pos.ne']
    rw [hinner, le_div_iff₀ hu_pos]
    exact hy_ge
  have hca_le1 : ⟪xhat, uhat⟫_ℝ ≤ 1 := by
    calc ⟪xhat, uhat⟫_ℝ ≤ ‖xhat‖ * ‖uhat‖ := real_inner_le_norm xhat uhat
      _ = 1 := by rw [hxhat_norm, huhat_norm, mul_one]
  have hcb_le1 : ⟪yhat, uhat⟫_ℝ ≤ 1 := by
    calc ⟪yhat, uhat⟫_ℝ ≤ ‖yhat‖ * ‖uhat‖ := real_inner_le_norm yhat uhat
      _ = 1 := by rw [hyhat_norm, huhat_norm, mul_one]
  let rx := xhat - ⟪xhat, uhat⟫_ℝ • uhat
  let ry := yhat - ⟪yhat, uhat⟫_ℝ • uhat
  have hrx_orth : ⟪rx, uhat⟫_ℝ = 0 := by
    simp only [rx, inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      huhat_norm, one_pow, mul_one, sub_self]
  have hry_orth : ⟪ry, uhat⟫_ℝ = 0 := by
    simp only [ry, inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      huhat_norm, one_pow, mul_one, sub_self]
  have hrx_sq : ‖rx‖ ^ 2 = 1 - ⟪xhat, uhat⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [rx, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, hxhat_norm, huhat_norm, one_pow, mul_one]
    rw [real_inner_comm uhat xhat]
    ring
  have hry_sq : ‖ry‖ ^ 2 = 1 - ⟪yhat, uhat⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [ry, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, hyhat_norm, huhat_norm, one_pow, mul_one]
    rw [real_inner_comm uhat yhat]
    ring
  have hrx_le : ‖rx‖ ≤ Real.sin α := by
    refine (sq_le_sq₀ (norm_nonneg rx) hsin_α_nonneg).mp ?_
    rw [hrx_sq, Real.sin_sq]
    nlinarith [hcos_α_pos, hca, hca_le1]
  have hry_le : ‖ry‖ ≤ Real.sin β := by
    refine (sq_le_sq₀ (norm_nonneg ry) hsin_β_nonneg).mp ?_
    rw [hry_sq, Real.sin_sq]
    nlinarith [hcos_β_pos, hcb, hcb_le1]
  have hxy_hat : Real.cos (α + β) ≤ ⟪xhat, yhat⟫_ℝ := by
    have hsplit : ⟪xhat, yhat⟫_ℝ = ⟪xhat, uhat⟫_ℝ * ⟪yhat, uhat⟫_ℝ + ⟪rx, ry⟫_ℝ := by
      have hx_eq : xhat = rx + ⟪xhat, uhat⟫_ℝ • uhat := by simp [rx]
      have hy_eq : yhat = ry + ⟪yhat, uhat⟫_ℝ • uhat := by simp [ry]
      have hu_ry : ⟪uhat, ry⟫_ℝ = 0 := by rw [real_inner_comm, hry_orth]
      calc ⟪xhat, yhat⟫_ℝ
          = ⟪rx + ⟪xhat, uhat⟫_ℝ • uhat, ry + ⟪yhat, uhat⟫_ℝ • uhat⟫_ℝ := by
            conv_lhs => rw [hx_eq, hy_eq]
        _ = ⟪rx, ry⟫_ℝ + ⟪yhat, uhat⟫_ℝ * ⟪rx, uhat⟫_ℝ +
              ⟪xhat, uhat⟫_ℝ * ⟪uhat, ry⟫_ℝ +
              ⟪xhat, uhat⟫_ℝ * ⟪yhat, uhat⟫_ℝ * ⟪uhat, uhat⟫_ℝ := by
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              conj_trivial]; ring
        _ = ⟪xhat, uhat⟫_ℝ * ⟪yhat, uhat⟫_ℝ + ⟪rx, ry⟫_ℝ := by
            rw [hrx_orth, hu_ry, real_inner_self_eq_norm_sq, huhat_norm]; ring
    have hcs : -⟪rx, ry⟫_ℝ ≤ Real.sin α * Real.sin β :=
      (neg_le_abs _).trans <| (abs_real_inner_le_norm rx ry).trans
        (mul_le_mul hrx_le hry_le (norm_nonneg ry) hsin_α_nonneg)
    have hprod : Real.cos α * Real.cos β ≤ ⟪xhat, uhat⟫_ℝ * ⟪yhat, uhat⟫_ℝ :=
      mul_le_mul hca hcb hcos_β_pos.le (hcos_α_pos.le.trans hca)
    rw [hcos_sum, hsplit]; linarith
  let v₀ : EuclideanSpace ℝ (Fin r) := (‖y‖⁻¹) • y₀
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), ← hy_norm_eq,
      inv_mul_cancel₀ hy_pos.ne']
  have hinner_cx : ⟪C.1ᵀ.toEuclideanLin x, v₀⟫_ℝ = ‖x‖ * ⟪xhat, yhat⟫_ℝ := by
    calc ⟪C.1ᵀ.toEuclideanLin x, v₀⟫_ℝ
        = ⟪v₀, C.1ᵀ.toEuclideanLin x⟫_ℝ := real_inner_comm _ _
      _ = ⟪C.1.toEuclideanLin v₀, x⟫_ℝ := (inner_toEuclideanLin_transpose C.1 v₀ x).symm
      _ = ⟪x, C.1.toEuclideanLin v₀⟫_ℝ := real_inner_comm _ _
      _ = ⟪x, yhat⟫_ℝ := by
          congr 1; simp [v₀, yhat, y, map_smul]
      _ = ‖x‖ * ⟪xhat, yhat⟫_ℝ := by
          have hx_eq : x = ‖x‖ • xhat := by
            simp [xhat, smul_smul, mul_inv_cancel₀ hx_pos.ne']
          conv_lhs => rw [hx_eq, inner_smul_left, conj_trivial]
  calc Real.cos (α + β) * ‖x‖
      ≤ ‖x‖ * ⟪xhat, yhat⟫_ℝ := by linarith [mul_le_mul_of_nonneg_left hxy_hat hx_pos.le]
    _ = ⟪C.1ᵀ.toEuclideanLin x, v₀⟫_ℝ := hinner_cx.symm
    _ ≤ ‖C.1ᵀ.toEuclideanLin x‖ * ‖v₀‖ := real_inner_le_norm _ _
    _ = ‖C.1ᵀ.toEuclideanLin x‖ := by rw [hv₀_norm, mul_one]

/-- If $p, q \in \mathcal{N}_u(\phi)$ with $0 \le \phi < \pi / 4$, then every principal angle
between $p$ and $q$ is at most $2\phi < \pi / 2$. -/
theorem forall_principalAngle_lt_pi_div_two_of_mem_geodesicBall {m r : ℕ}
    {u p q : GrassmannQuot m r} {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 4)
    (hp : p ∈ geodesicBall u φ) (hq : q ∈ geodesicBall u φ) :
    (∀ i : Fin r, principalAngle p q i ≤ 2 * φ) ∧
      (∀ i : Fin r, principalAngle p q i < Real.pi / 2) := by
  have hqu : ∀ i : Fin r, principalAngle u q i ≤ φ := fun i ↦ by
    rw [principalAngle_comm]; exact hq i
  have hle : ∀ i : Fin r, principalAngle p q i ≤ 2 * φ := fun i ↦ by
    have := forall_principalAngle_le_add_of_le hφ0 hφ0 hp hqu (by linarith) i
    linarith
  exact ⟨hle, fun i ↦ (hle i).trans_lt (by linarith)⟩

/-- Right-endpoint principal-angle linearity along `G.curve`:
$\theta_i(q, [G_{\mathrm{p}}(t)]) = (1 - t) \theta_i(p, q)$ for $t \in [0, 1]$. -/
theorem GeodesicAlignment.principalAngle_curve_right {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin r) :
    principalAngle q ⟦G.curve t⟧ i = (1 - t) * principalAngle p q i := by
  let θ := principalAngle p q
  have hΔtX : G.Δpᵀ * G.Xp.1 = 0 := by
    rw [← Matrix.transpose_transpose G.Xp.1, ← Matrix.transpose_mul, G.tangent,
      Matrix.transpose_zero]
  have hXpYp : G.Yp.1ᵀ * G.Xp.1 = Matrix.diagonal (fun k ↦ Real.cos (θ k)) := by
    rw [← Matrix.transpose_transpose G.Xp.1, ← Matrix.transpose_mul, G.align,
      Matrix.diagonal_transpose]
  have hΔtYp : G.Δpᵀ * G.Yp.1 = Matrix.diagonal (fun k ↦ Real.sin (θ k)) := by
    have hYp_eq : G.Yp.1 = G.Xp.1 * Matrix.diagonal (fun k ↦ Real.cos (θ k)) +
        G.Δp * Matrix.diagonal (fun k ↦ Real.sin (θ k)) := by
      have hres := G.residual
      calc G.Yp.1 = G.Xp.1 * (G.Xp.1ᵀ * G.Yp.1) + (1 - G.Xp.1 * G.Xp.1ᵀ) * G.Yp.1 := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
        _ = G.Xp.1 * Matrix.diagonal (fun k ↦ Real.cos (θ k)) +
              G.Δp * Matrix.diagonal (fun k ↦ Real.sin (θ k)) := by
            rw [G.align, hres]
    calc G.Δpᵀ * G.Yp.1
        = G.Δpᵀ * G.Xp.1 * Matrix.diagonal (fun k ↦ Real.cos (θ k)) +
            G.Δpᵀ * G.Δp * Matrix.diagonal (fun k ↦ Real.sin (θ k)) := by
          conv_lhs => rw [hYp_eq]
          rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k ↦ Real.sin (θ k)) := by
          rw [hΔtX, Matrix.zero_mul, zero_add, G.gram_sin]
  have hprod : G.Yp.1ᵀ * (G.curve t).1 = Matrix.diagonal (fun k ↦ Real.cos ((1 - t) * θ k)) := by
    rw [GeodesicAlignment.curve_val, Matrix.mul_add, ← Matrix.mul_assoc, hXpYp,
      ← Matrix.mul_assoc,
      show G.Yp.1ᵀ * G.Δp = (G.Δpᵀ * G.Yp.1)ᵀ by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      hΔtYp, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext k l; by_cases hkl : k = l
    · subst hkl
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, sub_mul, one_mul, Real.cos_sub]
      ring
    · simp [hkl]
  have hanti : Antitone (fun k : Fin r ↦ Real.cos ((1 - t) * θ k)) := fun a b hab ↦
    Real.antitoneOn_cos
      ⟨mul_nonneg (sub_nonneg.mpr ht.2) (principalAngle_nonneg p q a),
        by nlinarith [ht.1, ht.2, principalAngle_le_pi_div_two p q a, Real.pi_pos]⟩
      ⟨mul_nonneg (sub_nonneg.mpr ht.2) (principalAngle_nonneg p q b),
        by nlinarith [ht.1, ht.2, principalAngle_le_pi_div_two p q b, Real.pi_pos]⟩
      (mul_le_mul_of_nonneg_left (monotone_principalAngle p q hab) (sub_nonneg.mpr ht.2))
  have hnonneg : ∀ k : Fin r, 0 ≤ Real.cos ((1 - t) * θ k) := fun k ↦
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [ht.1, ht.2, principalAngle_nonneg p q k, Real.pi_pos],
        by nlinarith [ht.1, ht.2, principalAngle_le_pi_div_two p q k, Real.pi_pos]⟩
  have hsv : (G.Yp.1ᵀ * (G.curve t).1).singularValue i = Real.cos ((1 - t) * θ i) := by
    rw [hprod]
    let C := Matrix.CompactSVD.mk (1 : Matrix (Fin r) (Fin r) ℝ)
      (fun k ↦ Real.cos ((1 - t) * θ k)) (1 : Matrix (Fin r) (Fin r) ℝ)
    have hsvd : C.IsCompactSVD (Matrix.diagonal fun k ↦ Real.cos ((1 - t) * θ k)) :=
      ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, hnonneg, by
        simp [C, Matrix.CompactSVD.eval_def]⟩
    have hord : (C.castRank (min_self r).symm).IsOrderedThinSVD
        (Matrix.diagonal fun k ↦ Real.cos ((1 - t) * θ k)) :=
      ⟨hsvd.castRank (min_self r).symm, fun a b hab ↦ hanti hab⟩
    simpa [Matrix.singularValue_def, C] using
      (hord.singularValues_eq ⟨i.1, (min_self r).symm ▸ i.2⟩).symm
  have hpa : principalAngle q (⟦G.curve t⟧ : GrassmannQuot m r) i =
      principalAngle (⟦G.Yp⟧ : GrassmannQuot m r) ⟦G.curve t⟧ i :=
    congrFun (congrArg (fun u ↦ principalAngle u (⟦G.curve t⟧ : GrassmannQuot m r))
      G.mk_Yp.symm) i
  rw [hpa, principalAngle_mk, hsv]
  exact Real.arccos_cos (mul_nonneg (sub_nonneg.mpr ht.2) (principalAngle_nonneg p q i))
    (by nlinarith [ht.1, ht.2, principalAngle_le_pi_div_two p q i, Real.pi_pos])

/-- If $p, q \in \mathcal{N}_u(\phi)$ with $0 \le \phi < \pi / 4$, then every point along
`G.curve t` ($t \in [0, 1]$) has principal angles to $u$ at most $2\phi < \pi / 2$. -/
theorem forall_principalAngle_curve_le_two_mul_of_mem_geodesicBall {m r : ℕ}
    {u p q : GrassmannQuot m r} {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 4)
    (hp : p ∈ geodesicBall u φ) (hq : q ∈ geodesicBall u φ)
    (G : GeodesicAlignment p q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i : Fin r, principalAngle u ⟦G.curve t⟧ i ≤ 2 * φ) ∧
      (∀ i : Fin r, principalAngle u ⟦G.curve t⟧ i < Real.pi / 2) := by
  have hpq := (forall_principalAngle_lt_pi_div_two_of_mem_geodesicBall hφ0 hφ1 hp hq).1
  have hu_p : ∀ i : Fin r, principalAngle u p i ≤ φ := fun i ↦ by
    rw [principalAngle_comm]; exact hp i
  have hu_q : ∀ i : Fin r, principalAngle u q i ≤ φ := fun i ↦ by
    rw [principalAngle_comm]; exact hq i
  have hle : ∀ i : Fin r, principalAngle u ⟦G.curve t⟧ i ≤ 2 * φ := by
    by_cases ht_half : t ≤ 1 / 2
    · have hpt : ∀ i : Fin r, principalAngle p ⟦G.curve t⟧ i ≤ φ := fun i ↦ by
        rw [G.arcDist_curve_and_speed.1 t ht i]
        nlinarith [ht.1, hpq i, hφ0]
      intro i
      have := forall_principalAngle_le_add_of_le hφ0 hφ0 hu_p hpt (by linarith) i
      linarith
    · have hqt : ∀ i : Fin r, principalAngle q ⟦G.curve t⟧ i ≤ φ := fun i ↦ by
        rw [G.principalAngle_curve_right ht i]
        nlinarith [ht.2, hpq i, hφ0]
      intro i
      have := forall_principalAngle_le_add_of_le hφ0 hφ0 hu_q hqt (by linarith) i
      linarith
  exact ⟨hle, fun i ↦ (hle i).trans_lt (by linarith)⟩

/-! ### 3. Compact Hausdorff Topology and Continuity of `shortestGeodesic` -/

instance t2Space_grassmannQuot (m r : ℕ) : T2Space (GrassmannQuot m r) :=
  ⟨fun {p q} hpq ↦ by
    have hne : projMat p ≠ projMat q := fun h ↦ hpq (projMat_injective h)
    obtain ⟨U, V, hUo, hVo, hpU, hqV, hdisj⟩ := t2_separation hne
    exact ⟨projMat ⁻¹' U, projMat ⁻¹' V, hUo.preimage continuous_projMat,
      hVo.preimage continuous_projMat, hpU, hqV, hdisj.preimage projMat⟩⟩

theorem isClosedEmbedding_projMat (m r : ℕ) :
    Topology.IsClosedEmbedding (projMat (m := m) (r := r)) :=
  continuous_projMat.isClosedEmbedding projMat_injective

instance firstCountableTopology_stiefelElem (m r : ℕ) :
    FirstCountableTopology (StiefelElem m r) := by
  have : FirstCountableTopology (Matrix (Fin m) (Fin r) ℝ) :=
    inferInstanceAs <| FirstCountableTopology (Fin m → Fin r → ℝ)
  exact Topology.IsEmbedding.subtypeVal.firstCountableTopology

instance firstCountableTopology_grassmannQuot (m r : ℕ) :
    FirstCountableTopology (GrassmannQuot m r) := by
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℝ) :=
    inferInstanceAs <| FirstCountableTopology (Fin m → Fin m → ℝ)
  exact (isClosedEmbedding_projMat m r).isEmbedding.firstCountableTopology

theorem continuous_principalAngle {m r : ℕ} (i : Fin r) :
    Continuous (fun p : GrassmannQuot m r × GrassmannQuot m r ↦ principalAngle p.1 p.2 i) := by
  let π : StiefelElem m r × StiefelElem m r → GrassmannQuot m r × GrassmannQuot m r :=
    Prod.map Quotient.mk' Quotient.mk'
  have hπ_cont : Continuous π := continuous_quotient_mk'.prodMap continuous_quotient_mk'
  have hπ_surj : Function.Surjective π := fun ⟨p, q⟩ ↦
    ⟨⟨Quotient.out p, Quotient.out q⟩, Prod.ext (Quotient.out_eq p) (Quotient.out_eq q)⟩
  have hπ_quot : Topology.IsQuotientMap π :=
    (hπ_cont.isClosedMap).isQuotientMap hπ_cont hπ_surj
  rw [hπ_quot.continuous_iff]
  have hcomp : (fun p : GrassmannQuot m r × GrassmannQuot m r ↦ principalAngle p.1 p.2 i) ∘ π =
      fun X : StiefelElem m r × StiefelElem m r ↦
        Real.arccos ((X.1.1ᵀ * X.2.1).singularValue i) := by
    ext ⟨X, Y⟩; rfl
  rw [hcomp]
  have hcont_mat : Continuous fun X : StiefelElem m r × StiefelElem m r ↦ X.1.1ᵀ * X.2.1 :=
    Continuous.matrix_mul
      (Continuous.matrix_transpose (continuous_subtype_val.comp continuous_fst))
      (continuous_subtype_val.comp continuous_snd)
  have hcont_sv : Continuous fun A : Matrix (Fin r) (Fin r) ℝ ↦ A.singularValue i := by
    refine LipschitzWith.continuous (K := 1) fun A B ↦ ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hD1 := Matrix.isOrderedThinSVD_canonicalThinSVD A
    have hD2 := Matrix.isOrderedThinSVD_canonicalThinSVD B
    let i₀ : Fin (min r r) := ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩
    have h1 := hD1.abs_sub_le_frobenius hD2 i₀
    have hs1 : (Matrix.canonicalThinSVD A).s i₀ = A.singularValue i := by
      rw [hD1.singularValues_eq i₀, Matrix.singularValue_def]
    have hs2 : (Matrix.canonicalThinSVD B).s i₀ = B.singularValue i := by
      rw [hD2.singularValues_eq i₀, Matrix.singularValue_def]
    have hnorm : Real.sqrt (∑ a : Fin r, ∑ b : Fin r, (A a b - B a b) ^ 2) = ‖A - B‖ := by
      have hsq : ‖A - B‖ ^ 2 = ∑ a : Fin r, ∑ b : Fin r, (A a b - B a b) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp [sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rwa [hs1, hs2, hnorm] at h1
  exact Real.continuous_arccos.comp (hcont_sv.comp hcont_mat)

/-- Ratio $\sin(t \theta) / \sin(\theta)$ extended continuously by $t$ at $\sin(\theta) = 0$. -/
noncomputable def sincRatio (t θ : ℝ) : ℝ :=
  if Real.sin θ = 0 then t else Real.sin (t * θ) / Real.sin θ

private lemma abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 2 := by
  let g : ℝ → ℝ := fun s ↦ Real.sin s - s
  have hg_diff : ∀ s : ℝ, HasDerivAt g (Real.cos s - 1) s := fun s ↦
    (Real.hasDerivAt_sin s).sub (hasDerivAt_id s)
  have hbound : ∀ s ∈ Set.uIcc (0 : ℝ) x, ‖Real.cos s - 1‖ ≤ |x| ^ 2 / 2 := fun s hs ↦ by
    have hle : |s| ≤ |x| := by
      rcases le_total 0 x with hx | hx
      · rw [Set.uIcc_of_le hx] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg hx]; exact hs.2
      · rw [Set.uIcc_of_ge hx] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos hx]; linarith [hs.1]
    have hcos : |Real.cos s - 1| = 1 - Real.cos s := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one s))]; ring
    have h1cos : 1 - Real.cos s = 2 * Real.sin (s / 2) ^ 2 := by
      have h := Real.cos_two_mul (s / 2)
      have h2 : 2 * (s / 2) = s := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (s / 2)
      linarith
    have hsin_le : |Real.sin (s / 2)| ≤ |s / 2| := Real.abs_sin_le_abs
    have hsq_le : Real.sin (s / 2) ^ 2 ≤ s ^ 2 / 4 := by
      calc Real.sin (s / 2) ^ 2 = |Real.sin (s / 2)| ^ 2 := (sq_abs _).symm
        _ ≤ |s / 2| ^ 2 := sq_le_sq' (by linarith [abs_nonneg (Real.sin (s / 2))]) hsin_le
        _ = (s / 2) ^ 2 := sq_abs _
        _ = s ^ 2 / 4 := by ring
    have hsq_x : |s| ^ 2 ≤ |x| ^ 2 := sq_le_sq' (by linarith [abs_nonneg s, abs_nonneg x]) hle
    rw [Real.norm_eq_abs, hcos, h1cos]
    calc 2 * Real.sin (s / 2) ^ 2 ≤ s ^ 2 / 2 := by linarith
      _ = |s| ^ 2 / 2 := by rw [sq_abs]
      _ ≤ |x| ^ 2 / 2 := div_le_div_of_nonneg_right hsq_x zero_le_two
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun s _ ↦ (hg_diff s).differentiableAt)
    (fun s hs ↦ by
      rw [(hg_diff s).deriv]
      exact hbound s hs)
    (convex_uIcc 0 x) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |Real.sin x - x| ≤ |x| ^ 2 / 2 * |x| := hmvt
    _ = |x| ^ 3 / 2 := by ring

lemma continuousOn_sincRatio :
    ContinuousOn (fun p : ℝ × ℝ ↦ sincRatio p.1 p.2)
      (Set.univ ×ˢ Set.Icc 0 (Real.pi / 2)) := by
  intro ⟨t₀, θ₀⟩ hp
  have hθ0 : 0 ≤ θ₀ := hp.2.1
  have hθ1 : θ₀ ≤ Real.pi / 2 := hp.2.2
  by_cases hpos : 0 < θ₀
  · have hopen : Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi ∈
        nhdsWithin (t₀, θ₀) (Set.univ ×ˢ Set.Icc 0 (Real.pi / 2)) :=
      mem_nhdsWithin_of_mem_nhds
        (IsOpen.mem_nhds (isOpen_univ.prod isOpen_Ioo) ⟨trivial, hpos, by linarith [Real.pi_pos]⟩)
    have hcon_on : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin (p.1 * p.2) / Real.sin p.2)
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi) :=
      (Real.continuous_sin.comp (continuous_fst.mul continuous_snd)).continuousOn.div
        (Real.continuous_sin.comp continuous_snd).continuousOn
        fun p hp' ↦ (Real.sin_pos_of_pos_of_lt_pi hp'.2.1 hp'.2.2).ne'
    have hcon : ContinuousWithinAt (fun p : ℝ × ℝ ↦ Real.sin (p.1 * p.2) / Real.sin p.2)
        (Set.univ ×ˢ Set.Icc 0 (Real.pi / 2)) (t₀, θ₀) :=
      (hcon_on.continuousAt
        (IsOpen.mem_nhds (isOpen_univ.prod isOpen_Ioo)
          ⟨trivial, hpos, by linarith [Real.pi_pos]⟩)).continuousWithinAt
    have heq : (fun p : ℝ × ℝ ↦ sincRatio p.1 p.2) =ᶠ[
        nhdsWithin (t₀, θ₀) (Set.univ ×ˢ Set.Icc 0 (Real.pi / 2))]
        fun p : ℝ × ℝ ↦ Real.sin (p.1 * p.2) / Real.sin p.2 :=
      Filter.eventuallyEq_of_mem hopen fun p hp' ↦ by
        have hne : Real.sin p.2 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hp'.2.1 hp'.2.2).ne'
        simp [sincRatio, hne]
    exact hcon.congr_of_eventuallyEq heq (by
      have hne : Real.sin θ₀ ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])).ne'
      simp [sincRatio, hne])
  · have hθ_eq : θ₀ = 0 := le_antisymm (not_lt.mp hpos) hθ0
    subst hθ_eq
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let C : ℝ := (Real.pi / 4) * ((|t₀| + 1) ^ 3 + (|t₀| + 1)) + 1
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := min (1 / 2) (min (ε / 2) (Real.sqrt (ε / (2 * C))))
    refine ⟨δ, lt_min (by norm_num) (lt_min (half_pos hε)
      (Real.sqrt_pos.mpr (div_pos hε (by positivity)))), fun p hp hdist ↦ ?_⟩
    have hp1 : dist p.1 t₀ < δ := (le_max_left _ _).trans_lt hdist
    have hp2 : dist p.2 0 < δ := (le_max_right _ _).trans_lt hdist
    have hp_t : |p.1 - t₀| < δ := by rwa [Real.dist_eq] at hp1
    have hp_θ : p.2 < δ := by
      have h := Real.dist_eq p.2 0 ▸ hp2
      rwa [sub_zero, abs_of_nonneg hp.2.1] at h
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_eps : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_sq : δ ≤ Real.sqrt (ε / (2 * C)) := (min_le_right _ _).trans (min_le_right _ _)
    have hθ_le_pi2 : p.2 ≤ Real.pi / 2 := hp.2.2
    have hpt_abs : |p.1| ≤ |t₀| + 1 := by
      have h1 : |p.1| - |t₀| ≤ |p.1 - t₀| := abs_sub_abs_le_abs_sub p.1 t₀
      linarith
    have hsinc0 : sincRatio t₀ 0 = t₀ := by simp [sincRatio]
    rw [hsinc0, Real.dist_eq]
    by_cases hsin0 : Real.sin p.2 = 0
    · simp only [sincRatio, hsin0, ↓reduceIte]
      linarith
    · have hθ_pos : 0 < p.2 := lt_of_le_of_ne hp.2.1 fun h ↦ hsin0 (by simp [← h])
      have hsin_ge : (2 / Real.pi) * p.2 ≤ Real.sin p.2 :=
        Real.mul_le_sin hp.2.1 hθ_le_pi2
      have hsin_pos : 0 < Real.sin p.2 :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ_le_pi2.trans_lt (by linarith [Real.pi_pos]))
      have hnum : |Real.sin (p.1 * p.2) - p.1 * Real.sin p.2| ≤
          ((|t₀| + 1) ^ 3 + (|t₀| + 1)) / 2 * p.2 ^ 3 := by
        have h1 := abs_sin_sub_self_le (p.1 * p.2)
        have h2 := abs_sin_sub_self_le p.2
        have hp_abs_pow : |p.1| ^ 3 ≤ (|t₀| + 1) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) hpt_abs 3
        have hmul_abs : |p.1 * (p.2 - Real.sin p.2)| = |p.1| * |Real.sin p.2 - p.2| := by
          rw [abs_mul, abs_sub_comm]
        calc |Real.sin (p.1 * p.2) - p.1 * Real.sin p.2|
            = |(Real.sin (p.1 * p.2) - p.1 * p.2) + p.1 * (p.2 - Real.sin p.2)| := by ring_nf
          _ ≤ |Real.sin (p.1 * p.2) - p.1 * p.2| + |p.1 * (p.2 - Real.sin p.2)| := abs_add_le _ _
          _ = |Real.sin (p.1 * p.2) - p.1 * p.2| + |p.1| * |Real.sin p.2 - p.2| := by
              rw [hmul_abs]
          _ ≤ |p.1 * p.2| ^ 3 / 2 + |p.1| * (|p.2| ^ 3 / 2) := by gcongr
          _ = (|p.1| ^ 3 + |p.1|) / 2 * p.2 ^ 3 := by
              rw [abs_mul, mul_pow, abs_of_nonneg hp.2.1]; ring
          _ ≤ ((|t₀| + 1) ^ 3 + (|t₀| + 1)) / 2 * p.2 ^ 3 := by gcongr
      have hdiv : |Real.sin (p.1 * p.2) / Real.sin p.2 - p.1| ≤ C * p.2 ^ 2 := by
        have heq : Real.sin (p.1 * p.2) / Real.sin p.2 - p.1 =
            (Real.sin (p.1 * p.2) - p.1 * Real.sin p.2) / Real.sin p.2 := by
          field_simp [hsin0]
        rw [heq, abs_div, abs_of_pos hsin_pos]
        calc |Real.sin (p.1 * p.2) - p.1 * Real.sin p.2| / Real.sin p.2
            ≤ (((|t₀| + 1) ^ 3 + (|t₀| + 1)) / 2 * p.2 ^ 3) / ((2 / Real.pi) * p.2) :=
              div_le_div₀ (by positivity) hnum (mul_pos (div_pos two_pos Real.pi_pos) hθ_pos)
                hsin_ge
          _ = (Real.pi / 4) * ((|t₀| + 1) ^ 3 + (|t₀| + 1)) * p.2 ^ 2 := by
              field_simp [hθ_pos.ne', Real.pi_pos.ne']
              ring
          _ ≤ C * p.2 ^ 2 := by
              have hC1 : (Real.pi / 4) * ((|t₀| + 1) ^ 3 + (|t₀| + 1)) ≤ C := by
                dsimp only [C]; linarith
              gcongr
      have hCp2 : C * p.2 ^ 2 < ε / 2 := by
        have hsq : p.2 ^ 2 < δ ^ 2 := by nlinarith [hp.2.1]
        have hδ2 : δ ^ 2 ≤ ε / (2 * C) := by
          calc δ ^ 2 ≤ (Real.sqrt (ε / (2 * C))) ^ 2 := by
                nlinarith [Real.sqrt_nonneg (ε / (2 * C)), hp.2.1]
            _ = ε / (2 * C) := Real.sq_sqrt (by positivity)
        calc C * p.2 ^ 2 < C * δ ^ 2 := mul_lt_mul_of_pos_left hsq hC_pos
          _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hδ2 hC_pos.le
          _ = ε / 2 := by field_simp [hC_pos.ne']
      calc |sincRatio p.1 p.2 - t₀|
          = |(Real.sin (p.1 * p.2) / Real.sin p.2 - p.1) + (p.1 - t₀)| := by
              simp [sincRatio, hsin0]
        _ ≤ |Real.sin (p.1 * p.2) / Real.sin p.2 - p.1| + |p.1 - t₀| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε

/-- Canonical `GeodesicAlignment` constructed from a limiting pair of aligned Stiefel
representatives $(X_\infty, Y_\infty)$ of $(p, q)$. -/
noncomputable def geodesicAlignmentOfLimit {m r : ℕ} {p q : GrassmannQuot m r}
    (Xinf Yinf : StiefelElem m r)
    (hX : (⟦Xinf⟧ : GrassmannQuot m r) = p) (hY : (⟦Yinf⟧ : GrassmannQuot m r) = q)
    (halign : Xinf.1ᵀ * Yinf.1 = Matrix.diagonal (fun i ↦ Real.cos (principalAngle p q i))) :
    GeodesicAlignment p q :=
  let θ := principalAngle p q
  let Rinf : Matrix (Fin m) (Fin r) ℝ := (1 - Xinf.1 * Xinf.1ᵀ) * Yinf.1
  have hRtR_inf : Rinfᵀ * Rinf = Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) := by
    have hidem : (1 - Xinf.1 * Xinf.1ᵀ)ᵀ * (1 - Xinf.1 * Xinf.1ᵀ) = 1 - Xinf.1 * Xinf.1ᵀ := by
      have hsym : (Xinf.1 * Xinf.1ᵀ)ᵀ = Xinf.1 * Xinf.1ᵀ :=
        Matrix.isSymm_orthonormalProjMat Xinf.1
      rw [Matrix.transpose_sub, Matrix.transpose_one, hsym, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Xinf.1ᵀ, Xinf.2,
        Matrix.one_mul]
      abel
    have hYX : Yinf.1ᵀ * Xinf.1 = Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
      calc Yinf.1ᵀ * Xinf.1 = (Xinf.1ᵀ * Yinf.1)ᵀ := by simp [Matrix.transpose_mul]
        _ = Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
            rw [halign, Matrix.diagonal_transpose]
    calc Rinfᵀ * Rinf
        = Yinf.1ᵀ * ((1 - Xinf.1 * Xinf.1ᵀ)ᵀ * (1 - Xinf.1 * Xinf.1ᵀ)) * Yinf.1 := by
          simp only [Rinf, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Yinf.1ᵀ * Yinf.1 - (Yinf.1ᵀ * Xinf.1) * (Xinf.1ᵀ * Yinf.1) := by
          rw [hidem, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = 1 - Matrix.diagonal (fun i ↦ Real.cos (θ i) ^ 2) := by
          rw [Yinf.2, hYX, halign, Matrix.diagonal_mul_diagonal]
          congr 1; ext i j; by_cases hij : i = j
          · subst hij; simp [sq, θ]
          · simp [hij]
      _ = Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [Real.sin_sq]
          · simp [hij]
  have hRinf_zero : ∀ j : Fin r, Real.sin (θ j) = 0 → ∀ i : Fin m, Rinf i j = 0 := by
    intro j hsin i
    have hdiag := congrFun (congrFun hRtR_inf j) j
    rw [Matrix.diagonal_apply_eq, hsin, zero_pow two_ne_zero] at hdiag
    have hsum : ∑ k : Fin m, Rinf k j ^ 2 = 0 := by simpa [Matrix.mul_apply, sq] using hdiag
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i))
  let Δinf : Matrix (Fin m) (Fin r) ℝ :=
    Rinf * Matrix.diagonal (fun i ↦ if Real.sin (θ i) = 0 then 0 else (Real.sin (θ i))⁻¹)
  { Xp := Xinf
    Yp := Yinf
    Δp := Δinf
    mk_Xp := hX
    mk_Yp := hY
    align := halign
    tangent := by
      have hXR : Xinf.1ᵀ * Rinf = 0 := by
        simp only [Rinf, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
          Xinf.2, sub_self]
      dsimp only [Δinf]
      rw [← Matrix.mul_assoc, hXR, Matrix.zero_mul]
    residual := by
      symm
      calc Δinf * Matrix.diagonal (fun i ↦ Real.sin (θ i))
          = Rinf * (Matrix.diagonal (fun i ↦ if Real.sin (θ i) = 0 then 0
              else (Real.sin (θ i))⁻¹) * Matrix.diagonal (fun i ↦ Real.sin (θ i))) := by
            simp only [Δinf, Matrix.mul_assoc]
        _ = Rinf := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply]
            by_cases hsin : Real.sin (θ j) = 0
            · simp [hsin, hRinf_zero j hsin i]
            · rw [Finset.sum_eq_single j]
              · simp [hsin]
              · intro k _ hk; simp [hk]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
    gram_sin := by
      calc Δinfᵀ * Δinf * Matrix.diagonal (fun i ↦ Real.sin (θ i))
          = Matrix.diagonal (fun i ↦ if Real.sin (θ i) = 0 then 0 else (Real.sin (θ i))⁻¹) *
              (Rinfᵀ * Rinf) *
              Matrix.diagonal (fun i ↦ if Real.sin (θ i) = 0 then 0 else (Real.sin (θ i))⁻¹) *
              Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
            simp only [Δinf, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
            rw [hRtR_inf, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal]
            congr 1; ext i; by_cases hs : Real.sin (θ i) = 0
            · simp [hs]
            · simp [hs]; field_simp [hs] }

@[simp, grind =]
theorem geodesicAlignmentOfLimit_Xp {m r : ℕ} {p q : GrassmannQuot m r}
    (Xinf Yinf : StiefelElem m r)
    (hX : (⟦Xinf⟧ : GrassmannQuot m r) = p) (hY : (⟦Yinf⟧ : GrassmannQuot m r) = q)
    (halign : Xinf.1ᵀ * Yinf.1 = Matrix.diagonal (fun i ↦ Real.cos (principalAngle p q i))) :
    (geodesicAlignmentOfLimit Xinf Yinf hX hY halign).Xp = Xinf := rfl

@[simp, grind =]
theorem geodesicAlignmentOfLimit_Yp {m r : ℕ} {p q : GrassmannQuot m r}
    (Xinf Yinf : StiefelElem m r)
    (hX : (⟦Xinf⟧ : GrassmannQuot m r) = p) (hY : (⟦Yinf⟧ : GrassmannQuot m r) = q)
    (halign : Xinf.1ᵀ * Yinf.1 = Matrix.diagonal (fun i ↦ Real.cos (principalAngle p q i))) :
    (geodesicAlignmentOfLimit Xinf Yinf hX hY halign).Yp = Yinf := rfl

lemma geodesicAlignment_curve_val_sinc {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) (t : ℝ) :
    (G.curve t).1 =
      G.Xp.1 * Matrix.diagonal (fun i ↦ Real.cos (t * principalAngle p q i)) +
        ((1 - G.Xp.1 * G.Xp.1ᵀ) * G.Yp.1) *
          Matrix.diagonal (fun i ↦ sincRatio t (principalAngle p q i)) := by
  rw [GeodesicAlignment.curve_val, G.residual]
  congr 1
  rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, sincRatio]
    by_cases hs : Real.sin (principalAngle p q i) = 0
    · simp only [hs, ↓reduceIte]
      have hθ0 : principalAngle p q i = 0 := by
        have hle := Real.mul_le_sin (principalAngle_nonneg p q i)
          (principalAngle_le_pi_div_two p q i)
        linarith [principalAngle_nonneg p q i,
          nonpos_of_mul_nonpos_right (hle.trans_eq hs) (div_pos two_pos Real.pi_pos)]
      simp [hθ0]
    · simp only [hs, ↓reduceIte]; field_simp [hs]
  · simp [hij]

private lemma mul_diagonal_apply {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) (d : Fin r → ℝ)
    (i : Fin m) (j : Fin r) :
    (A * Matrix.diagonal d) i j = A i j * d j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma tendsto_sincRatio_seq {m r : ℕ} {p_seq q_seq : ℕ → GrassmannQuot m r}
    {t_seq : ℕ → ℝ} {p₀ q₀ : GrassmannQuot m r} {t₀ : ℝ}
    (hp_lim : Filter.Tendsto p_seq Filter.atTop (nhds p₀))
    (hq_lim : Filter.Tendsto q_seq Filter.atTop (nhds q₀))
    (ht_lim : Filter.Tendsto t_seq Filter.atTop (nhds t₀)) (i : Fin r) :
    Filter.Tendsto (fun k ↦ sincRatio (t_seq k) (principalAngle (p_seq k) (q_seq k) i))
      Filter.atTop (nhds (sincRatio t₀ (principalAngle p₀ q₀ i))) := by
  have hθ : Filter.Tendsto (fun k ↦ principalAngle (p_seq k) (q_seq k) i) Filter.atTop
      (nhds (principalAngle p₀ q₀ i)) :=
    ((continuous_principalAngle i).continuousAt.tendsto).comp (hp_lim.prodMk_nhds hq_lim)
  let φ : ℕ → ℝ × ℝ := fun k ↦ (t_seq k, principalAngle (p_seq k) (q_seq k) i)
  let x₀ : ℝ × ℝ := (t₀, principalAngle p₀ q₀ i)
  have hpair : Filter.Tendsto φ Filter.atTop (nhds x₀) := ht_lim.prodMk_nhds hθ
  have hmem_pair : ∀ k, φ k ∈ (Set.univ ×ˢ Set.Icc 0 (Real.pi / 2)) := fun k ↦
    ⟨trivial, principalAngle_nonneg _ _ i, principalAngle_le_pi_div_two _ _ i⟩
  have hwithin : Filter.Tendsto φ Filter.atTop
      (nhdsWithin x₀ (Set.univ ×ˢ Set.Icc 0 (Real.pi / 2))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpair, Filter.Eventually.of_forall hmem_pair⟩
  have hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ sincRatio p.1 p.2)
      (Set.univ ×ˢ Set.Icc 0 (Real.pi / 2)) x₀ :=
    continuousOn_sincRatio x₀
      ⟨trivial, principalAngle_nonneg _ _ i, principalAngle_le_pi_div_two _ _ i⟩
  exact Filter.Tendsto.comp (f := φ) (g := fun p : ℝ × ℝ ↦ sincRatio p.1 p.2)
    hcont.tendsto hwithin

private lemma tendsto_proj_ij {m r : ℕ} {Xseq : ℕ → Matrix (Fin m) (Fin r) ℝ}
    {Yseq : ℕ → Matrix (Fin m) (Fin r) ℝ} {X₀ Y₀ : Matrix (Fin m) (Fin r) ℝ}
    (hX : ∀ a b, Filter.Tendsto (fun k ↦ Xseq k a b) Filter.atTop (nhds (X₀ a b)))
    (hY : ∀ a b, Filter.Tendsto (fun k ↦ Yseq k a b) Filter.atTop (nhds (Y₀ a b)))
    (i : Fin m) (j : Fin r) :
    Filter.Tendsto
      (fun k ↦ (((1 : Matrix (Fin m) (Fin m) ℝ) - Xseq k * (Xseq k)ᵀ) * Yseq k) i j)
      Filter.atTop
      (nhds ((((1 : Matrix (Fin m) (Fin m) ℝ) - X₀ * X₀ᵀ) * Y₀) i j)) := by
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
  refine tendsto_finsetSum _ fun x _ ↦ ?_
  refine (tendsto_const_nhds.sub ?_).mul (hY x j)
  exact tendsto_finsetSum _ fun y _ ↦ (hX i y).mul (hX x y)

private lemma tendsto_geodesicAlignment_curve {m r : ℕ} {p_seq q_seq : ℕ → GrassmannQuot m r}
    {t_seq : ℕ → ℝ} {p₀ q₀ : GrassmannQuot m r} {t₀ : ℝ}
    (Gseq : ∀ k, GeodesicAlignment (p_seq k) (q_seq k))
    (Ginf : GeodesicAlignment p₀ q₀)
    {Xinf Yinf : StiefelElem m r}
    (hGX : Ginf.Xp = Xinf) (hGY : Ginf.Yp = Yinf)
    (hp_lim : Filter.Tendsto p_seq Filter.atTop (nhds p₀))
    (hq_lim : Filter.Tendsto q_seq Filter.atTop (nhds q₀))
    (ht_lim : Filter.Tendsto t_seq Filter.atTop (nhds t₀))
    (hXinf_lim : Filter.Tendsto (fun k ↦ (Gseq k).Xp) Filter.atTop (nhds Xinf))
    (hYinf_lim : Filter.Tendsto (fun k ↦ (Gseq k).Yp) Filter.atTop (nhds Yinf)) :
    Filter.Tendsto (fun k ↦ (Gseq k).curve (t_seq k)) Filter.atTop
      (nhds (Ginf.curve t₀)) := by
  have hθ_lim : ∀ i : Fin r,
      Filter.Tendsto (fun k ↦ principalAngle (p_seq k) (q_seq k) i) Filter.atTop
        (nhds (principalAngle p₀ q₀ i)) :=
    fun i ↦ ((continuous_principalAngle i).continuousAt.tendsto).comp (hp_lim.prodMk_nhds hq_lim)
  have hsinc_lim : ∀ i : Fin r,
      Filter.Tendsto (fun k ↦ sincRatio (t_seq k) (principalAngle (p_seq k) (q_seq k) i))
        Filter.atTop (nhds (sincRatio t₀ (principalAngle p₀ q₀ i))) :=
    tendsto_sincRatio_seq hp_lim hq_lim ht_lim
  have hXp_val : Filter.Tendsto (fun k ↦ (Gseq k).Xp.1) Filter.atTop (nhds Xinf.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hXinf_lim
  have hYp_val : Filter.Tendsto (fun k ↦ (Gseq k).Yp.1) Filter.atTop (nhds Yinf.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hYinf_lim
  have hXp_ij : ∀ a b, Filter.Tendsto (fun k ↦ (Gseq k).Xp.1 a b)
      Filter.atTop (nhds (Xinf.1 a b)) := fun a b ↦
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hXp_val) a)) b
  have hYp_ij : ∀ a b, Filter.Tendsto (fun k ↦ (Gseq k).Yp.1 a b)
      Filter.atTop (nhds (Yinf.1 a b)) := fun a b ↦
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hYp_val) a)) b
  have hcurve_lim : Filter.Tendsto (fun k ↦ ((Gseq k).curve (t_seq k)).1)
      Filter.atTop (nhds (Ginf.curve t₀).1) := by
    have heq_sub : (fun k ↦ ((Gseq k).curve (t_seq k)).1) =
        fun k ↦
          (Gseq k).Xp.1 * Matrix.diagonal (fun i ↦
            Real.cos (t_seq k * principalAngle (p_seq k) (q_seq k) i)) +
          ((1 - (Gseq k).Xp.1 * (Gseq k).Xp.1ᵀ) * (Gseq k).Yp.1) *
            Matrix.diagonal (fun i ↦
              sincRatio (t_seq k) (principalAngle (p_seq k) (q_seq k) i)) :=
      funext fun k ↦ geodesicAlignment_curve_val_sinc (Gseq k) (t_seq k)
    rw [heq_sub, geodesicAlignment_curve_val_sinc Ginf t₀, hGX, hGY]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.add_apply, mul_diagonal_apply]
    have hcos_j : Filter.Tendsto
        (fun k ↦ Real.cos (t_seq k * principalAngle (p_seq k) (q_seq k) j))
        Filter.atTop (nhds (Real.cos (t₀ * principalAngle p₀ q₀ j))) :=
      Real.continuous_cos.continuousAt.tendsto.comp (ht_lim.mul (hθ_lim j))
    exact ((hXp_ij i j).mul hcos_j).add ((tendsto_proj_ij hXp_ij hYp_ij i j).mul (hsinc_lim j))
  exact tendsto_subtype_rng.mpr hcurve_lim

theorem continuousOn_shortestGeodesic (m r : ℕ) :
    ContinuousOn
      (fun z : GrassmannQuot m r × GrassmannQuot m r × ℝ ↦
        shortestGeodesic z.1 z.2.1 z.2.2)
      {z : GrassmannQuot m r × GrassmannQuot m r × ℝ |
        (∀ i : Fin r, principalAngle z.1 z.2.1 i < Real.pi / 2) ∧ z.2.2 ∈ Set.Icc 0 1} := by
  intro z hz
  rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]
  intro u hu_within
  obtain ⟨hu_tend, hu_mem_ev⟩ := tendsto_nhdsWithin_iff.mp hu_within
  rw [Filter.eventually_atTop] at hu_mem_ev
  obtain ⟨N₀, hN₀⟩ := hu_mem_ev
  let u' : ℕ → GrassmannQuot m r × GrassmannQuot m r × ℝ := fun k ↦ u (k + N₀)
  have hu'_mem : ∀ k, u' k ∈ {z : GrassmannQuot m r × GrassmannQuot m r × ℝ |
      (∀ i : Fin r, principalAngle z.1 z.2.1 i < Real.pi / 2) ∧ z.2.2 ∈ Set.Icc 0 1} :=
    fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  have hu'_tend : Filter.Tendsto u' Filter.atTop (nhds z) :=
    hu_tend.comp (Filter.tendsto_add_atTop_nat N₀)
  suffices h : Filter.Tendsto
      (fun k ↦ shortestGeodesic (u' k).1 (u' k).2.1 (u' k).2.2)
      Filter.atTop (nhds (shortestGeodesic z.1 z.2.1 z.2.2)) by
    exact (Filter.tendsto_add_atTop_iff_nat N₀).mp h
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨V, hVopen, hVmem, hfreq⟩ := hnot
  obtain ⟨ns, hns, hnotV⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hfreq)
  let Gseq : ∀ n, GeodesicAlignment (u' n).1 (u' n).2.1 :=
    fun n ↦ (nonempty_geodesicAlignment (u' n).1 (u' n).2.1).some
  have hcomp : IsCompact (Set.univ : Set (StiefelElem m r × StiefelElem m r)) := isCompact_univ
  obtain ⟨⟨Xinf, Yinf⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (x := fun k ↦ ((Gseq (ns k)).Xp, (Gseq (ns k)).Yp))
      (fun _ ↦ Set.mem_univ _)
  let sub : ℕ → ℕ := ns ∘ φ
  have hsub_mono : StrictMono sub := hns.comp hφ_mono
  have hu_sub : Filter.Tendsto (u' ∘ sub) Filter.atTop (nhds z) :=
    hu'_tend.comp hsub_mono.tendsto_atTop
  have hp_lim : Filter.Tendsto (fun k ↦ (u' (sub k)).1) Filter.atTop (nhds z.1) :=
    (continuous_fst.continuousAt.tendsto).comp hu_sub
  have hq_lim : Filter.Tendsto (fun k ↦ (u' (sub k)).2.1) Filter.atTop (nhds z.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hu_sub
  have ht_lim : Filter.Tendsto (fun k ↦ (u' (sub k)).2.2) Filter.atTop (nhds z.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hu_sub
  have hXinf_lim : Filter.Tendsto (fun k ↦ (Gseq (sub k)).Xp) Filter.atTop (nhds Xinf) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hYinf_lim : Filter.Tendsto (fun k ↦ (Gseq (sub k)).Yp) Filter.atTop (nhds Yinf) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hXinf_mk : (⟦Xinf⟧ : GrassmannQuot m r) = z.1 := by
    have h1 : Filter.Tendsto (fun k ↦ projMat (⟦(Gseq (sub k)).Xp⟧ : GrassmannQuot m r))
        Filter.atTop (nhds (projMat (⟦Xinf⟧ : GrassmannQuot m r))) :=
      (continuous_projMat (m := m) (r := r)).continuousAt.tendsto.comp
        ((continuous_quotient_mk' (s := grassmannSetoid m r)).continuousAt.tendsto.comp hXinf_lim)
    have h2 : Filter.Tendsto (fun k ↦ projMat (u' (sub k)).1) Filter.atTop (nhds (projMat z.1)) :=
      (continuous_projMat (m := m) (r := r)).continuousAt.tendsto.comp hp_lim
    have heq : (fun k ↦ projMat (⟦(Gseq (sub k)).Xp⟧ : GrassmannQuot m r)) =
        fun k ↦ projMat (u' (sub k)).1 := funext fun k ↦ congrArg projMat (Gseq (sub k)).mk_Xp
    rw [heq] at h1
    exact projMat_injective (tendsto_nhds_unique h1 h2)
  have hYinf_mk : (⟦Yinf⟧ : GrassmannQuot m r) = z.2.1 := by
    have h1 : Filter.Tendsto (fun k ↦ projMat (⟦(Gseq (sub k)).Yp⟧ : GrassmannQuot m r))
        Filter.atTop (nhds (projMat (⟦Yinf⟧ : GrassmannQuot m r))) :=
      (continuous_projMat (m := m) (r := r)).continuousAt.tendsto.comp
        ((continuous_quotient_mk' (s := grassmannSetoid m r)).continuousAt.tendsto.comp hYinf_lim)
    have h2 : Filter.Tendsto (fun k ↦ projMat (u' (sub k)).2.1) Filter.atTop
        (nhds (projMat z.2.1)) :=
      (continuous_projMat (m := m) (r := r)).continuousAt.tendsto.comp hq_lim
    have heq : (fun k ↦ projMat (⟦(Gseq (sub k)).Yp⟧ : GrassmannQuot m r)) =
        fun k ↦ projMat (u' (sub k)).2.1 := funext fun k ↦ congrArg projMat (Gseq (sub k)).mk_Yp
    rw [heq] at h1
    exact projMat_injective (tendsto_nhds_unique h1 h2)
  have hθ_lim : ∀ i : Fin r,
      Filter.Tendsto (fun k ↦ principalAngle (u' (sub k)).1 (u' (sub k)).2.1 i)
        Filter.atTop (nhds (principalAngle z.1 z.2.1 i)) := fun i ↦
    ((continuous_principalAngle i).continuousAt.tendsto).comp (hp_lim.prodMk_nhds hq_lim)
  have halign_inf : Xinf.1ᵀ * Yinf.1 =
      Matrix.diagonal (fun i ↦ Real.cos (principalAngle z.1 z.2.1 i)) := by
    have hcont_mul : Continuous fun p : StiefelElem m r × StiefelElem m r ↦ p.1.1ᵀ * p.2.1 :=
      (continuous_subtype_val.comp continuous_fst).matrix_transpose.matrix_mul
        (continuous_subtype_val.comp continuous_snd)
    have hl : Filter.Tendsto (fun k ↦ (Gseq (sub k)).Xp.1ᵀ * (Gseq (sub k)).Yp.1)
        Filter.atTop (nhds (Xinf.1ᵀ * Yinf.1)) :=
      hcont_mul.continuousAt.tendsto.comp (hXinf_lim.prodMk_nhds hYinf_lim)
    have hr : Filter.Tendsto
        (fun k ↦ Matrix.diagonal (fun i ↦ Real.cos (principalAngle (u' (sub k)).1
          (u' (sub k)).2.1 i)))
        Filter.atTop
        (nhds (Matrix.diagonal (fun i ↦ Real.cos (principalAngle z.1 z.2.1 i)))) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact Real.continuous_cos.continuousAt.tendsto.comp (hθ_lim i)
      · simp [hij]
    have heq : (fun k ↦ (Gseq (sub k)).Xp.1ᵀ * (Gseq (sub k)).Yp.1) =
        fun k ↦ Matrix.diagonal (fun i ↦ Real.cos (principalAngle (u' (sub k)).1
          (u' (sub k)).2.1 i)) :=
      funext fun k ↦ (Gseq (sub k)).align
    rw [heq] at hl
    exact tendsto_nhds_unique hl hr
  let Ginf := geodesicAlignmentOfLimit Xinf Yinf hXinf_mk hYinf_mk halign_inf
  have hst_lim := tendsto_geodesicAlignment_curve (fun k ↦ Gseq (sub k)) Ginf rfl rfl
    hp_lim hq_lim ht_lim hXinf_lim hYinf_lim
  have hq_lim' : Filter.Tendsto
      (fun k ↦ shortestGeodesic (u' (sub k)).1 (u' (sub k)).2.1 (u' (sub k)).2.2)
      Filter.atTop (nhds (shortestGeodesic z.1 z.2.1 z.2.2)) := by
    have heq1 : (fun k ↦ shortestGeodesic (u' (sub k)).1 (u' (sub k)).2.1 (u' (sub k)).2.2) =
        fun k ↦ (⟦(Gseq (sub k)).curve (u' (sub k)).2.2⟧ : GrassmannQuot m r) :=
      funext fun k ↦ shortestGeodesic_eq_mk_curve_of_lt_pi_div_two
        (hu'_mem (sub k)).1 (Gseq (sub k)) (u' (sub k)).2.2
    rw [heq1, shortestGeodesic_eq_mk_curve_of_lt_pi_div_two hz.1 Ginf z.2.2]
    exact (continuous_quotient_mk' (s := grassmannSetoid m r)).continuousAt.tendsto.comp hst_lim
  have hev : ∀ᶠ k in Filter.atTop,
      shortestGeodesic (u' (sub k)).1 (u' (sub k)).2.1 (u' (sub k)).2.2 ∈ V :=
    hq_lim' (hVopen.mem_nhds hVmem)
  obtain ⟨k, hk⟩ := hev.exists
  exact hnotV (φ k) hk

end AngleTriangleAndContinuity

/-! ### 4. Affine Grassmannian Chart Setup -/

section AffineChart

lemma exists_compl_stiefelElem {m r : ℕ} (hr : r ≤ m) (U : StiefelElem m r) :
    ∃ Ucompl : StiefelElem m (m - r),
      U.1ᵀ * Ucompl.1 = 0 ∧ U.1 * U.1ᵀ + Ucompl.1 * Ucompl.1ᵀ = 1 := by
  have hfin : Module.finrank ℝ (colSubspace U).submoduleᗮ = m - r := by
    have htot := Submodule.finrank_add_finrank_orthogonal (colSubspace U).submodule
    rw [(colSubspace U).finrank_submodule, finrank_euclideanSpace, Fintype.card_fin] at htot
    omega
  let b := (stdOrthonormalBasis ℝ (colSubspace U).submoduleᗮ).reindex (finCongr hfin)
  let V : Matrix (Fin m) (Fin (m - r)) ℝ :=
    Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin m)).ofLp i
  have hVtV : Vᵀ * V = 1 := by
    ext j k; rw [Matrix.one_apply]
    have hinner : ∑ i : Fin m, V i j * V i k = ⟪b j, b k⟫_ℝ := by
      rw [Submodule.coe_inner]
      simp only [V, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hinner,
      orthonormal_iff_ite.mp b.orthonormal]
  have hUV : U.1ᵀ * V = 0 := by
    ext k j
    have horth := (b j).2 (U.1.toEuclideanLin (EuclideanSpace.single k 1))
      ⟨EuclideanSpace.single k 1, rfl⟩
    simpa [V, Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using horth
  have hVU : Vᵀ * U.1 = 0 := by
    rw [← Matrix.transpose_transpose U.1, ← Matrix.transpose_mul, hUV, Matrix.transpose_zero]
  let e : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    (Equiv.sumCongr (Equiv.refl (Fin r)) (Equiv.refl (Fin (m - r)))).trans
      ((finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hr)))
  let W : Matrix (Fin m) (Fin m) ℝ := (Matrix.fromCols U.1 V).submatrix id e.symm
  have hWtW : Wᵀ * W = 1 := by
    have hcol : (Matrix.fromCols U.1 V)ᵀ * Matrix.fromCols U.1 V = 1 := by
      ext (a | a) (b | b)
      · have h := congrFun (congrFun U.2 a) b
        simpa [Matrix.mul_apply, Matrix.fromCols_apply_inl, Matrix.one_apply] using h
      · have h := congrFun (congrFun hUV a) b
        simpa [Matrix.mul_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.one_apply] using h
      · have h := congrFun (congrFun hVU a) b
        simpa [Matrix.mul_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.one_apply] using h
      · have h := congrFun (congrFun hVtV a) b
        simpa [Matrix.mul_apply, Matrix.fromCols_apply_inr, Matrix.one_apply] using h
    ext i j
    have hsub : (Wᵀ * W) i j =
        ((Matrix.fromCols U.1 V)ᵀ * Matrix.fromCols U.1 V) (e.symm i) (e.symm j) := by
      simp [W, Matrix.mul_apply]
    rw [hsub, hcol]
    simp [Matrix.one_apply, e.symm.injective.eq_iff]
  have hWWt : W * Wᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr hWtW)
  have hsum : U.1 * U.1ᵀ + V * Vᵀ = 1 := by
    ext i j
    have hij := congrFun (congrFun hWWt i) j
    have hrew : (W * Wᵀ) i j =
        ∑ k : Fin r ⊕ Fin (m - r),
          (Matrix.fromCols U.1 V i k) * (Matrix.fromCols U.1 V j k) := by
      rw [Matrix.mul_apply]
      refine Fintype.sum_equiv e.symm _ _ fun l ↦ ?_
      simp [W]
    rw [hrew, Fintype.sum_sum_type] at hij
    simpa [Matrix.add_apply, Matrix.mul_apply] using hij
  exact ⟨⟨V, hVtV⟩, hUV, hsum⟩

lemma isUnit_transpose_mul_of_lt_pi_div_two {m r : ℕ} (U Z : StiefelElem m r)
    (hlt : ∀ i : Fin r, principalAngle ⟦U⟧ ⟦Z⟧ i < Real.pi / 2) :
    IsUnit (U.1ᵀ * Z.1) := by
  have hpos : ∀ i : Fin r, 0 < (U.1ᵀ * Z.1).singularValue i := fun i ↦ by
    rw [← cos_principalAngle_eq_singularValue U Z i]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [principalAngle_nonneg ⟦U⟧ ⟦Z⟧ i, Real.pi_pos], hlt i⟩
  have hinj : Function.Injective (Matrix.toLin' (U.1ᵀ * Z.1)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    let vE : EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm v
    by_cases hr0 : r = 0
    · subst hr0; ext i; exact i.elim0
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    let last : Fin r := ⟨r - 1, Nat.sub_lt hr_pos zero_lt_one⟩
    have hc : 0 < (U.1ᵀ * Z.1).singularValue last := hpos last
    have hge : ∀ i : Fin r, (U.1ᵀ * Z.1).singularValue last ≤ (U.1ᵀ * Z.1).singularValue i :=
      fun i ↦ (U.1ᵀ * Z.1).singularValue_antitone
        (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt i.2))
    have hnorm := (forall_singularValue_ge_iff_forall_norm_toEuclideanLin (U.1ᵀ * Z.1) hc.le).mp
      hge vE
    have hvE0 : (U.1ᵀ * Z.1).toEuclideanLin vE = 0 := by
      ext i; exact congrFun hv i
    rw [hvE0, norm_zero] at hnorm
    have hvEn : ‖vE‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hnorm hc) (norm_nonneg vE)
    exact congrArg (WithLp.equiv 2 (Fin r → ℝ)) (norm_eq_zero.mp hvEn)
  exact Matrix.mulVec_injective_iff_isUnit.mp fun v₁ v₂ h ↦
    sub_eq_zero.mp (hinj (by simpa [Matrix.mulVec_sub, sub_eq_zero] using h))

lemma spectralNorm_affineChart_eq_tan {m r : ℕ} (hr : 0 < r) (_ : r < m)
    (U : StiefelElem m r) (Ucompl : StiefelElem m (m - r))
    (_ : U.1ᵀ * Ucompl.1 = 0) (hsum : U.1 * U.1ᵀ + Ucompl.1 * Ucompl.1ᵀ = 1)
    (Z : StiefelElem m r) (hlt : ∀ i : Fin r, principalAngle ⟦U⟧ ⟦Z⟧ i < Real.pi / 2) :
    let A := U.1ᵀ * Z.1
    let B := Ucompl.1ᵀ * Z.1
    let T := B * A⁻¹
    let last : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    Matrix.spectralNorm T = Real.tan (principalAngle ⟦U⟧ ⟦Z⟧ last) := by
  intro A B T last
  have hA_unit : IsUnit A := isUnit_transpose_mul_of_lt_pi_div_two U Z hlt
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  have hnorm_split : ∀ w : EuclideanSpace ℝ (Fin r),
      ‖A.toEuclideanLin w‖ ^ 2 + ‖B.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := fun w ↦ by
    have hZ : ‖Z.1.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_toEuclideanLin_of_isOrthonormalCols Z.2 w]
    have hsplit : ‖Z.1.toEuclideanLin w‖ ^ 2 =
        ‖A.toEuclideanLin w‖ ^ 2 + ‖B.toEuclideanLin w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      have hlin : (U.1 * U.1ᵀ + Ucompl.1 * Ucompl.1ᵀ).toEuclideanLin (Z.1.toEuclideanLin w) =
          U.1.toEuclideanLin (A.toEuclideanLin w) +
            Ucompl.1.toEuclideanLin (B.toEuclideanLin w) := by
        ext i
        simp [A, B, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      calc ⟪Z.1.toEuclideanLin w, Z.1.toEuclideanLin w⟫_ℝ
          = ⟪Z.1.toEuclideanLin w, (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin
              (Z.1.toEuclideanLin w)⟫_ℝ := by simp [Matrix.toEuclideanLin]
        _ = ⟪Z.1.toEuclideanLin w, (U.1 * U.1ᵀ + Ucompl.1 * Ucompl.1ᵀ).toEuclideanLin
              (Z.1.toEuclideanLin w)⟫_ℝ := by rw [hsum]
        _ = ⟪Z.1.toEuclideanLin w, U.1.toEuclideanLin (A.toEuclideanLin w) +
              Ucompl.1.toEuclideanLin (B.toEuclideanLin w)⟫_ℝ := by rw [hlin]
        _ = ⟪Z.1.toEuclideanLin w, U.1.toEuclideanLin (A.toEuclideanLin w)⟫_ℝ +
              ⟪Z.1.toEuclideanLin w, Ucompl.1.toEuclideanLin (B.toEuclideanLin w)⟫_ℝ :=
            inner_add_right _ _ _
        _ = ⟪A.toEuclideanLin w, A.toEuclideanLin w⟫_ℝ +
              ⟪B.toEuclideanLin w, B.toEuclideanLin w⟫_ℝ := by
            have h1 : ⟪Z.1.toEuclideanLin w, U.1.toEuclideanLin (A.toEuclideanLin w)⟫_ℝ =
                ⟪A.toEuclideanLin w, A.toEuclideanLin w⟫_ℝ := by
              rw [real_inner_comm, inner_toEuclideanLin_transpose U.1 _ _,
                ← mul_toEuclideanLin_eq U.1ᵀ Z.1 w]
            have h2 : ⟪Z.1.toEuclideanLin w, Ucompl.1.toEuclideanLin (B.toEuclideanLin w)⟫_ℝ =
                ⟪B.toEuclideanLin w, B.toEuclideanLin w⟫_ℝ := by
              rw [real_inner_comm, inner_toEuclideanLin_transpose Ucompl.1 _ _,
                ← mul_toEuclideanLin_eq Ucompl.1ᵀ Z.1 w]
            rw [h1, h2]
    linarith
  have hT_mul : ∀ v : EuclideanSpace ℝ (Fin r),
      T.toEuclideanLin v = B.toEuclideanLin (A⁻¹.toEuclideanLin v) := fun v ↦ by
    simp only [T, mul_toEuclideanLin_eq]
  have hAAinv : ∀ v : EuclideanSpace ℝ (Fin r),
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := fun v ↦ by
    rw [← mul_toEuclideanLin_eq, Matrix.mul_nonsing_inv A hA_det]
    simp [Matrix.toEuclideanLin]
  let θ := principalAngle ⟦U⟧ ⟦Z⟧ last
  have hθ0 : 0 ≤ θ := principalAngle_nonneg _ _ _
  have hθ1 : θ < Real.pi / 2 := hlt last
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have htan_nonneg : 0 ≤ Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsin_nonneg hcos_pos.le
  have hcos_le : ∀ w : EuclideanSpace ℝ (Fin r),
      Real.cos θ * ‖w‖ ≤ ‖A.toEuclideanLin w‖ := by
    refine (forall_singularValue_ge_iff_forall_norm_toEuclideanLin A hcos_pos.le).mp fun i ↦ ?_
    rw [← cos_principalAngle_eq_singularValue U Z i]
    change Real.cos (principalAngle ⟦U⟧ ⟦Z⟧ last) ≤ Real.cos (principalAngle ⟦U⟧ ⟦Z⟧ i)
    exact Real.antitoneOn_cos
      ⟨principalAngle_nonneg _ _ i,
        (principalAngle_le_pi_div_two _ _ i).trans (by linarith [Real.pi_pos])⟩
      ⟨hθ0, hθ1.le.trans (by linarith [Real.pi_pos])⟩
      (monotone_principalAngle ⟦U⟧ ⟦Z⟧ (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt i.2)))
  have hle_tan : Matrix.spectralNorm T ≤ Real.tan θ := by
    rw [Matrix.spectralNorm_le_iff htan_nonneg]
    intro v
    let w := A⁻¹.toEuclideanLin v
    have hAw : A.toEuclideanLin w = v := hAAinv v
    have h1 : Real.cos θ * ‖w‖ ≤ ‖v‖ := hAw ▸ hcos_le w
    have h2 : ‖w‖ ^ 2 = ‖v‖ ^ 2 + ‖T.toEuclideanLin v‖ ^ 2 := by
      have hs := hnorm_split w
      rw [hAw, ← hT_mul v] at hs
      exact hs.symm
    have hsq : ‖T.toEuclideanLin v‖ ^ 2 ≤ (Real.tan θ * ‖v‖) ^ 2 := by
      have hw_le : ‖w‖ ^ 2 ≤ (‖v‖ / Real.cos θ) ^ 2 := by
        refine (sq_le_sq₀ (norm_nonneg w) (div_nonneg (norm_nonneg v) hcos_pos.le)).mpr ?_
        rw [le_div_iff₀ hcos_pos, mul_comm]; exact h1
      have htan_sq : Real.tan θ ^ 2 + 1 = (Real.cos θ)⁻¹ ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        have hsc := Real.sin_sq_add_cos_sq θ
        field_simp [hcos_pos.ne']; linarith
      have hdiv : (‖v‖ / Real.cos θ) ^ 2 = ‖v‖ ^ 2 * (Real.cos θ)⁻¹ ^ 2 := by ring
      rw [hdiv] at hw_le
      nlinarith [htan_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg htan_nonneg (norm_nonneg v))).mp hsq
  have hge_tan : Real.tan θ ≤ Matrix.spectralNorm T := by
    obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
    let w : EuclideanSpace ℝ (Fin r) := D.V.toEuclideanLin (EuclideanSpace.single last 1)
    have hV_orth : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hD.2.1
    have hU_orth : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hD.1
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_toEuclideanLin_of_isOrthonormalCols hV_orth]; simp
    have hAw_norm : ‖A.toEuclideanLin w‖ = Real.cos θ := by
      have hs_eq : A.singularValue last = Real.cos θ :=
        (cos_principalAngle_eq_singularValue U Z last).symm
      have hVtw : D.Vᵀ.toEuclideanLin w = EuclideanSpace.single last 1 := by
        rw [← mul_toEuclideanLin_eq, hV_orth]; simp [Matrix.toEuclideanLin]
      have hA_eq : A.toEuclideanLin w =
          D.U.toEuclideanLin (D.sigmaMatrix.toEuclideanLin (D.Vᵀ.toEuclideanLin w)) := by
        calc A.toEuclideanLin w
            = (D.U * D.sigmaMatrix * D.Vᵀ).toEuclideanLin w := by rw [hD.2.2.2.2, D.eval_def]
          _ = D.U.toEuclideanLin ((D.sigmaMatrix * D.Vᵀ).toEuclideanLin w) := by
              rw [Matrix.mul_assoc, mul_toEuclideanLin_eq]
          _ = D.U.toEuclideanLin (D.sigmaMatrix.toEuclideanLin (D.Vᵀ.toEuclideanLin w)) := by
              rw [mul_toEuclideanLin_eq]
      rw [hA_eq, norm_toEuclideanLin_of_isOrthonormalCols hU_orth, hVtw]
      have hsig_eq : D.sigmaMatrix.toEuclideanLin (EuclideanSpace.single last 1) =
          Real.cos θ • EuclideanSpace.single last 1 := by
        ext i
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.FullSVD.sigmaMatrix_apply, PiLp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single last]
        · by_cases hi : i.1 = last.1
          · have hie : i = last := Fin.ext hi; subst hie
            have hds : D.s ⟨last.1, Nat.lt_min.mpr ⟨last.2, last.2⟩⟩ = Real.cos θ := by
              rw [hD.singularValues_eq, ← Matrix.singularValue_def]; exact hs_eq
            simp [hds]
          · simp [hi, show i ≠ last from fun h ↦ hi (congrArg Fin.val h)]
        · intro b _ hb; simp [hb]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hsig_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hcos_pos]; simp
    let v := A.toEuclideanLin w
    have hAinv_v : A⁻¹.toEuclideanLin v = w := by
      rw [← mul_toEuclideanLin_eq, Matrix.nonsing_inv_mul A hA_det]
      simp [Matrix.toEuclideanLin]
    have hTv_sq : ‖T.toEuclideanLin v‖ ^ 2 = Real.sin θ ^ 2 := by
      have hs := hnorm_split w
      rw [hw_norm, hAw_norm, one_pow] at hs
      rw [hT_mul v, hAinv_v]
      linarith [Real.sin_sq_add_cos_sq θ]
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm T v
    rw [hAw_norm] at hle
    have hTv : ‖T.toEuclideanLin v‖ = Real.sin θ := by
      nlinarith [norm_nonneg (T.toEuclideanLin v), hsin_nonneg]
    rw [hTv] at hle
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
    simpa [mul_comm] using hle
  exact le_antisymm hle_tan hge_tan

end AffineChart

end Papers.arxiv_2102_00937
