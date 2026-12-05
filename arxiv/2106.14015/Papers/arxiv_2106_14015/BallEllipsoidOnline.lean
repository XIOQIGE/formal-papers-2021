module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Besbes, Yuri Fonseca, Ilan Lobel,
   "Contextual Inverse Optimization: Offline and Online Learning", arXiv:2106.14015 (v1),
   https://arxiv.org/abs/2106.14015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14015.Defs
public import PaperLib.Optimization.Conic.EllipsoidCut
public import PaperLib.Analysis.Matrix.AscendingWeyl
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# General Online Contextual Inverse Optimization via Projected Affine Ellipsoids

Unconditional polynomial-time `O(d^3 ln T)` (hence `O(d^4 ln T)`) online learning policy for
contextual inverse optimization (`arXiv:2106.14015v1`, Section 5 and `Proof_Appendix.tex`,
Theorem 4) under standard Lean axioms.

Rather than maintaining homogeneous spherical cones anchored by `PolyCenter`, the policy
`projectedBallEllipsoidsPolicy` tracks an orthonormal frame
`B_t : Fin p → EuclideanSpace ℝ (Fin d)` together with an affine ellipsoid `E(a_t, w_t, Q_t)`
inside the coordinate space `ℝ^p`. Each subspace extension appends the normalized orthogonal
residual `‖r_t‖⁻¹ • r_t` and resets the ellipsoid to the unit ball `B(0, 1) ⊆ ℝ^(p+1)`, which
automatically contains `projCoords B_{t+1} c⋆` for every unit cost `c⋆ ∈ S^(d-1)`. Each shallow
ellipsoid cut at depth `β = -η / √(uᵀ W u)` updates the center and spectral decomposition of
`ellipsoidCutMatrix`, shrinking the determinant by `exp(-1 / (20 p))` while preserving the
smallest-eigenvalue lower bound `(ε / (10 (p + 1)))^2`.

## Main declarations

* `projCoords`, `projVec`: orthonormal frame coordinates and subspace projection.
* `BallEllipsoidState`, `memBallEllipsoid`, `ballEllipsoidProxyCost`, `ballEllipsoidStep`,
  `ballEllipsoidStateOfHistory`, `projectedBallEllipsoidsPolicy`: state, step, and online policy.
* `isFeasibleOnlinePolicy_projectedBallEllipsoidsPolicy`: unconditional feasibility.
* `mem_ballEllipsoids_invariant`: unconditional containment of `c⋆` across all periods.
* `theorem_regret_general_case_repaired`: unconditional `O(d^3 ln T)` and `O(d^4 ln T)` worst-case
  regret bounds for all `n`, `2 ≤ d`, `1 ≤ T`, and any `C₀`.
* `projectedBallEllipsoids_poly_time`: structural step, bounded-dimension (`≤ d`), low-regret
  state-invariance, and `O(d^3 ln T)` spectral-update complexity bounds (independent of `n`).

## Source correspondence

* `OPL_0_main.tex` and `Proof_Appendix.tex` (proof of Theorem 4 /
  `\label{theorem:regret_general_case}`, lines 641–672): repaired affine-ellipsoid formulation
  making the `O(d^4 ln T)` (sharpened here to `O(d^3 ln T)`) universal regret bound unconditional.
-/

public section

namespace Papers.arxiv_2106_14015

open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Orthonormal Subspace Projection and Frame Extension -/

section OrthonormalProjection

/-- Coordinates of `x` along a finite frame `b : Fin p → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def projCoords {d p : ℕ} (b : Fin p → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Fin p → ℝ := fun i ↦ ⟪b i, x⟫_ℝ

theorem projCoords_def {d p : ℕ} (b : Fin p → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : projCoords b x = fun i ↦ ⟪b i, x⟫_ℝ := (rfl)

@[simp, grind =]
theorem projCoords_apply {d p : ℕ} (b : Fin p → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin p) : projCoords b x i = ⟪b i, x⟫_ℝ := (rfl)

/-- Orthogonal projection `∑ i, ⟪b i, x⟫ b i` onto the span of `b`. -/
noncomputable def projVec {d p : ℕ} (b : Fin p → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin p, projCoords b x i • b i

theorem projVec_def {d p : ℕ} (b : Fin p → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : projVec b x = ∑ i : Fin p, projCoords b x i • b i := (rfl)

private lemma inner_basis_projVec {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ b) (x : EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    ⟪b j, projVec b x⟫_ℝ = ⟪b j, x⟫_ℝ := by
  rw [projVec_def, inner_sum]
  calc ∑ i : Fin p, ⟪b j, projCoords b x i • b i⟫_ℝ
      = ∑ i : Fin p, projCoords b x i * ⟪b j, b i⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_right]
    _ = ∑ i : Fin p, (if j = i then projCoords b x i else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(orthonormal_iff_ite.1 hb) j i]
          split_ifs <;> ring
    _ = projCoords b x j := by simp
    _ = ⟪b j, x⟫_ℝ := rfl

private lemma inner_sub_projVec_basis {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ b) (x : EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    ⟪x - projVec b x, b j⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_comm (b j) x, real_inner_comm (b j) (projVec b x),
    inner_basis_projVec hb x j, sub_self]

private lemma inner_sub_projVec_projVec {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ b) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x - projVec b x, projVec b y⟫_ℝ = 0 := by
  rw [show projVec b y = ∑ i : Fin p, projCoords b y i • b i from projVec_def b y, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [real_inner_smul_right, inner_sub_projVec_basis hb x i, mul_zero]

private lemma inner_projVec_left {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪projVec b x, y⟫_ℝ = projCoords b x ⬝ᵥ projCoords b y := by
  rw [projVec_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, projCoords_apply, projCoords_apply]

private lemma inner_projVec_right {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, projVec b y⟫_ℝ = projCoords b x ⬝ᵥ projCoords b y := by
  rw [real_inner_comm, inner_projVec_left y x, dotProduct_comm]

private lemma norm_sq_projVec {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ b) (x : EuclideanSpace ℝ (Fin d)) :
    ‖projVec b x‖ ^ 2 = ∑ i : Fin p, (projCoords b x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_projVec_left x (projVec b x), dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [projCoords_apply b (projVec b x) i, inner_basis_projVec hb x i, ← projCoords_apply, sq]

private lemma norm_sq_sub_projVec_add {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ b) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - projVec b x‖ ^ 2 + ∑ i : Fin p, (projCoords b x i) ^ 2 = ‖x‖ ^ 2 := by
  have hsplit : x = (x - projVec b x) + projVec b x := (sub_add_cancel x (projVec b x)).symm
  conv_rhs => rw [hsplit]
  rw [norm_add_sq_real, inner_sub_projVec_projVec hb x x, mul_zero, add_zero,
    norm_sq_projVec hb x]

private lemma norm_toLp_projCoords_le {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ b) (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (projCoords b x)‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hsq : ∑ i : Fin p, ‖projCoords b x i‖ ^ 2 = ∑ i : Fin p, (projCoords b x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsq]
  linarith [norm_sq_sub_projVec_add hb x, sq_nonneg ‖x - projVec b x‖]

private lemma inner_sum_smul_eq_dotProduct {d p : ℕ}
    (b : Fin p → EuclideanSpace ℝ (Fin d)) (a : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, ∑ i : Fin p, a i • b i⟫_ℝ = projCoords b x ⬝ᵥ a := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, projCoords_apply, real_inner_comm x (b i), mul_comm]

private lemma orthonormal_snoc_unit_residual {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ b) {x : EuclideanSpace ℝ (Fin d)} (hr : x - projVec b x ≠ 0) :
    Orthonormal ℝ (Fin.snoc b (‖x - projVec b x‖⁻¹ • (x - projVec b x))) := by
  set r := x - projVec b x
  set u := ‖r‖⁻¹ • r
  have hnu : ‖u‖ = 1 := by
    have hpos : 0 < ‖r‖ := norm_pos_iff.2 hr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases ?_ ?_ j
    · simp [hnu]
    · intro j'
      have hne : Fin.last p ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
      simp only [Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
      rw [real_inner_smul_left, inner_sub_projVec_basis hb x j', mul_zero]
  · intro i'
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
      rw [real_inner_smul_right, real_inner_comm r (b i'), inner_sub_projVec_basis hb x i',
        mul_zero]
    · intro j'
      simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
      exact (orthonormal_iff_ite.1 hb) i' j'

private lemma rank_lt_of_residual_ne_zero {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ b) {x : EuclideanSpace ℝ (Fin d)} (hr : x - projVec b x ≠ 0) : p < d := by
  have hli := (orthonormal_snoc_unit_residual hb hr).linearIndependent
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
  omega

end OrthonormalProjection

/-! ### 2. Orthogonal Transformations and Ellipsoid-Cut Spectral Helpers -/

section MatrixAlgebra

private lemma dotProduct_transpose_mulVec_self {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQQt : Q * Qᵀ = 1) (x y : Fin m → ℝ) : (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQQt,
    Matrix.one_mulVec]

private lemma norm_toLp_transpose_mulVec {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQQt : Q * Qᵀ = 1) (x : Fin m → ℝ) :
    ‖WithLp.toLp 2 (Qᵀ *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have hsq : ∀ v : Fin m → ℝ, ∑ i : Fin m, ‖v i‖ ^ 2 = v ⬝ᵥ v := fun v ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hsq, hsq, dotProduct_transpose_mulVec_self hQQt]

private lemma unitary_transpose_mul {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self U
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma unitary_mul_transpose {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self U
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma diagonal_inv_of_pos {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal (fun i ↦ (w i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (hw i).ne'

private lemma ellipsoidCut_spectral_mem {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} (hN_pd : N.PosDef)
    {z : Fin m → ℝ} (hz : z ⬝ᵥ (N⁻¹ *ᵥ z) ≤ 1) :
    (hN_pd.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *ᵥ z ∈
      Optimization.ellipsoidSlice (Matrix.diagonal hN_pd.isHermitian.eigenvalues) := by
  set hN := hN_pd.isHermitian
  set V : Matrix (Fin m) (Fin m) ℝ := (hN.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  set w' := hN.eigenvalues
  have hw' : ∀ i, 0 < w' i := fun i ↦ hN_pd.eigenvalues_pos i
  have hVtV : Vᵀ * V = 1 := unitary_transpose_mul hN.eigenvectorUnitary
  have hVVt : V * Vᵀ = 1 := unitary_mul_transpose hN.eigenvectorUnitary
  have hspec : N = V * Matrix.diagonal w' * Vᵀ := by
    have hs := hN.spectral_theorem
    simpa [V, w', Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hNinv : N⁻¹ = V * (Matrix.diagonal w')⁻¹ * Vᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hspec, diagonal_inv_of_pos hw']
    calc (V * Matrix.diagonal w' * Vᵀ) * (V * Matrix.diagonal (fun i ↦ (w' i)⁻¹) * Vᵀ)
        = V * Matrix.diagonal w' * (Vᵀ * V) * Matrix.diagonal (fun i ↦ (w' i)⁻¹) * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal w' * Matrix.diagonal (fun i ↦ (w' i)⁻¹)) * Vᵀ := by
          rw [hVtV, Matrix.mul_one, Matrix.mul_assoc V, Matrix.mul_assoc V]
      _ = V * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal,
            show Matrix.diagonal (fun i ↦ w' i * (w' i)⁻¹) = (1 : Matrix (Fin m) (Fin m) ℝ) from
              by rw [show (fun i ↦ w' i * (w' i)⁻¹) = (fun _ ↦ (1 : ℝ)) from
                funext fun i ↦ mul_inv_cancel₀ (hw' i).ne', Matrix.diagonal_one],
            Matrix.mul_one]
      _ = 1 := hVVt
  rw [Optimization.mem_ellipsoidSlice_iff]
  have hquad : (Vᵀ *ᵥ z) ⬝ᵥ ((Matrix.diagonal w')⁻¹ *ᵥ (Vᵀ *ᵥ z)) = z ⬝ᵥ (N⁻¹ *ᵥ z) := by
    calc (Vᵀ *ᵥ z) ⬝ᵥ ((Matrix.diagonal w')⁻¹ *ᵥ (Vᵀ *ᵥ z))
        = (z ᵥ* V) ⬝ᵥ ((Matrix.diagonal w')⁻¹ *ᵥ (Vᵀ *ᵥ z)) := by rw [Matrix.mulVec_transpose]
      _ = z ⬝ᵥ (V *ᵥ ((Matrix.diagonal w')⁻¹ *ᵥ (Vᵀ *ᵥ z))) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = z ⬝ᵥ ((V * (Matrix.diagonal w')⁻¹ * Vᵀ) *ᵥ z) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = z ⬝ᵥ (N⁻¹ *ᵥ z) := by rw [← hNinv]
  rw [hquad]
  exact hz

private lemma eigenvaluesInc_zero_le_eigenvalues {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (i : Fin m) :
    hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩ ≤ hA.eigenvalues i := by
  rw [Matrix.IsHermitian.eigenvaluesInc_def]
  simp only [Matrix.IsHermitian.eigenvalues]
  refine hA.eigenvalues₀_antitone ?_
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm i
  have hj : j.1 < Fintype.card (Fin m) := j.2
  change j.1 ≤
    (⟨0, by rw [Fintype.card_fin]; exact hm⟩ : Fin (Fintype.card (Fin m))).rev.1
  simp only [Fin.val_rev]
  omega

private lemma le_eigenvaluesInc_zero_of_diagonal_ge {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    {c : ℝ} (hc : ∀ i, c ≤ w i) :
    c ≤ (Matrix.isHermitian_diagonal w).eigenvaluesInc
      ⟨0, by rw [Fintype.card_fin]; exact hm⟩ := by
  let hW := Matrix.isHermitian_diagonal w
  let i0 : Fin (Fintype.card (Fin m)) := ⟨0, by rw [Fintype.card_fin]; exact hm⟩
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let j : Fin m := e i0.rev
  let v := hW.eigenvectorBasis j
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hW.eigenvectorBasis.norm_eq_one j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [dotProduct, Real.norm_eq_abs, sq] using h1
  have heig : hW.eigenvalues j = hW.eigenvaluesInc i0 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    simp only [Matrix.IsHermitian.eigenvalues, j, e, Equiv.symm_apply_apply]
  have hmul : Matrix.diagonal w *ᵥ v.ofLp = hW.eigenvaluesInc i0 • v.ofLp := by
    rw [← heig]; exact hW.mulVec_eigenvectorBasis j
  have hquad : c * (v.ofLp ⬝ᵥ v.ofLp) ≤ v.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ v.ofLp) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : 0 ≤ v.ofLp i * v.ofLp i := mul_self_nonneg _
    nlinarith [hc i]
  simpa [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one] using hquad

private lemma eigenvalues_ge_lower_of_cut {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {u : Fin m → ℝ} (hu : ‖WithLp.toLp 2 u‖ ≤ 1) {ε β : ℝ} (hε : 0 < ε)
    (hq_gt : ε ^ 2 < u ⬝ᵥ (Matrix.diagonal w *ᵥ u)) (hβ1 : -(1 : ℝ) / (2 * m) ≤ β)
    (hβ2 : β ≤ 0) (hw_lo : ∀ i, (ε / (10 * ((m : ℝ) + 1))) ^ 2 ≤ w i) :
    let hN := (Optimization.posDef_ellipsoidCutMatrix hm (Matrix.PosDef.diagonal hw)
      (lt_trans (sq_pos_of_pos hε) hq_gt)
      (by
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
        have hlt : -(1 : ℝ) / m < -(1 : ℝ) / (2 * m) := by
          rw [neg_div, neg_div, neg_lt_neg_iff]
          exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
        exact hlt.trans_le hβ1)
      (by linarith)).isHermitian
    ∀ i : Fin m, (ε / (10 * ((m : ℝ) + 1))) ^ 2 ≤ hN.eigenvalues i := by
  intro hN i
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hβ_lt : -(1 : ℝ) / m < β := by
    have hlt : -(1 : ℝ) / m < -(1 : ℝ) / (2 * m) := by
      rw [neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
    exact hlt.trans_le hβ1
  have hinc : (ε / (10 * ((m : ℝ) + 1))) ^ 2 ≤
      hN.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩ := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have htrace : (Optimization.ellipsoidCutMatrix 1 (Matrix.diagonal w) u β).trace =
          hN.eigenvalues 0 := by
        simpa [Fin.sum_univ_one] using hN.trace_eq_sum_eigenvalues
      have hu0 : (u 0) ^ 2 ≤ 1 := by
        have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 u)]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [Fin.sum_univ_one, Real.norm_eq_abs, sq] using hsq
      have hw0_gt : ε ^ 2 < w 0 := by
        have hq_eq : u ⬝ᵥ (Matrix.diagonal w *ᵥ u) = w 0 * (u 0) ^ 2 := by
          simp [dotProduct, Matrix.mulVec_diagonal]; ring
        rw [hq_eq] at hq_gt
        have hle : w 0 * (u 0) ^ 2 ≤ w 0 * 1 := mul_le_mul_of_nonneg_left hu0 (hw 0).le
        linarith
      have heig0 : hN.eigenvalues 0 = ((1 - β) ^ 2 / 4) * w 0 := by
        rw [← htrace, Optimization.ellipsoidCutMatrix_one]
        simp [Matrix.trace]
      have hfactor : (1 / 4 : ℝ) ≤ (1 - β) ^ 2 / 4 := by nlinarith
      have hmin_ge : (ε / (10 * ((1 : ℕ) + 1 : ℝ))) ^ 2 ≤ hN.eigenvalues 0 := by
        rw [heig0]
        calc (ε / (10 * ((1 : ℕ) + 1 : ℝ))) ^ 2 ≤ (1 / 4 : ℝ) * ε ^ 2 := by
              have : (ε / 20) ^ 2 ≤ ε ^ 2 / 4 := by nlinarith [sq_nonneg ε]
              norm_num at this ⊢; linarith
          _ ≤ ((1 - β) ^ 2 / 4) * w 0 := by nlinarith [hw 0, hw0_gt, hfactor]
      rw [Matrix.IsHermitian.eigenvaluesInc_def]
      have h0 : hN.eigenvalues 0 =
          hN.eigenvalues₀ (⟨0, by rw [Fintype.card_fin]; exact hm⟩ :
            Fin (Fintype.card (Fin 1))).rev := by
        simp only [Matrix.IsHermitian.eigenvalues]
        exact congrArg hN.eigenvalues₀ (Fin.ext (by
          have h1 := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))).symm
            (0 : Fin 1)).isLt
          have h2 := ((⟨0, by rw [Fintype.card_fin]; exact hm⟩ :
            Fin (Fintype.card (Fin 1))).rev).isLt
          simp only [Fintype.card_fin] at h1 h2
          omega))
      exact hmin_ge.trans_eq h0
    · have hm2' : 2 ≤ m := hm2
      have hW := Matrix.PosDef.diagonal hw
      have hq_pos : 0 < u ⬝ᵥ (Matrix.diagonal w *ᵥ u) := lt_trans (sq_pos_of_pos hε) hq_gt
      have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr rfl
        (Optimization.isHermitian_ellipsoidCutMatrix (Matrix.isHermitian_diagonal w) u β) hN
      by_cases hsmall :
          (Matrix.isHermitian_diagonal w).eigenvaluesInc
            ⟨0, by rw [Fintype.card_fin]; exact hm⟩ ≤ (ε / (10 * m)) ^ 2
      · have hpreserve := Optimization.eigenvaluesInc_zero_ellipsoidCutMatrix_ge_of_diag_small
          hm2' hw hu hε hq_gt hβ1 hβ2 hsmall
        have hbase := le_eigenvaluesInc_zero_of_diagonal_ge hm hw_lo
        rw [hcongr] at hpreserve
        exact hbase.trans hpreserve
      · have hbig : (ε / (10 * m)) ^ 2 <
            (Matrix.isHermitian_diagonal w).eigenvaluesInc
              ⟨0, by rw [Fintype.card_fin]; exact hm⟩ := lt_of_not_ge hsmall
        have hmul := Optimization.eigenvaluesInc_zero_ellipsoidCutMatrix_ge_mul hm hW hq_pos
          hβ_lt hβ2
        rw [hcongr] at hmul
        have htel : ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * (ε / (10 * (m : ℝ))) ^ 2 =
            (ε / (10 * ((m : ℝ) + 1))) ^ 2 := by
          field_simp [hm0.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]
        calc (ε / (10 * ((m : ℝ) + 1))) ^ 2
            = ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * (ε / (10 * (m : ℝ))) ^ 2 := htel.symm
          _ ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 *
                (Matrix.isHermitian_diagonal w).eigenvaluesInc
                  ⟨0, by rw [Fintype.card_fin]; exact hm⟩ :=
              mul_le_mul_of_nonneg_left hbig.le (sq_nonneg _)
          _ ≤ hN.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩ := hmul
  exact hinc.trans (eigenvaluesInc_zero_le_eigenvalues hm hN i)

end MatrixAlgebra

/-! ### 3. State, Step, Online Policy, and Feasibility -/

section PolicyDef

/-- State maintained by the projected affine-ellipsoid online algorithm in `ℝ^d`. -/
structure BallEllipsoidState (d : ℕ) where
  /-- Current subspace dimension `p ≤ d`. -/
  rank : ℕ
  /-- Subspace dimension bound `rank ≤ d`. -/
  rank_le : rank ≤ d
  /-- Orthonormal basis of the current `rank`-dimensional subspace. -/
  basis : Fin rank → EuclideanSpace ℝ (Fin d)
  /-- Orthonormality certificate for `basis`. -/
  basis_orthonormal : Orthonormal ℝ basis
  /-- Ellipsoid center `a` in `basis` coordinates. -/
  center : Fin rank → ℝ
  /-- Positive diagonal weights `w` defining semi-axes squared. -/
  weights : Fin rank → ℝ
  /-- Positivity of diagonal weights. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Orthogonal rotation matrix `Q` aligning the ellipsoid axes with `basis`. -/
  rot : Matrix (Fin rank) (Fin rank) ℝ
  /-- Left orthogonality `Qᵀ * Q = 1`. -/
  rot_transpose_mul : rotᵀ * rot = 1
  /-- Right orthogonality `Q * Qᵀ = 1`. -/
  rot_mul_transpose : rot * rotᵀ = 1
  /-- Cumulative number of subspace extensions performed. -/
  subUpdates : ℕ
  /-- Number of ellipsoid updates performed at each rank `p ∈ {0, …, d}`. -/
  ellipsoidUpdates : Fin (d + 1) → ℕ

/-- Initial 0-dimensional state before any subspace extension. -/
def initBallEllipsoidState (d : ℕ) : BallEllipsoidState d where
  rank := 0
  rank_le := Nat.zero_le d
  basis := Fin.elim0
  basis_orthonormal := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  center := 0
  weights := fun _ ↦ 1
  weights_pos := fun i ↦ Fin.elim0 i
  rot := 1
  rot_transpose_mul := by simp
  rot_mul_transpose := by simp
  subUpdates := 0
  ellipsoidUpdates := fun _ ↦ 0

theorem initBallEllipsoidState_rank (d : ℕ) : (initBallEllipsoidState d).rank = 0 := (rfl)

/-- Affine ellipsoid membership in `basis` coordinates:
`rotᵀ *ᵥ (projCoords basis c - center)` belongs to
`Optimization.ellipsoidSlice (Matrix.diagonal weights)`. -/
def memBallEllipsoid {d : ℕ} (s : BallEllipsoidState d)
    (c : EuclideanSpace ℝ (Fin d)) : Prop :=
  s.rotᵀ *ᵥ (projCoords s.basis c - s.center) ∈
    Optimization.ellipsoidSlice (Matrix.diagonal s.weights)

theorem memBallEllipsoid_def {d : ℕ} (s : BallEllipsoidState d)
    (c : EuclideanSpace ℝ (Fin d)) :
    memBallEllipsoid s c = (s.rotᵀ *ᵥ (projCoords s.basis c - s.center) ∈
      Optimization.ellipsoidSlice (Matrix.diagonal s.weights)) := (rfl)

@[simp, grind =]
theorem memBallEllipsoid_iff {d : ℕ} {s : BallEllipsoidState d}
    {c : EuclideanSpace ℝ (Fin d)} :
    memBallEllipsoid s c ↔
      s.rotᵀ *ᵥ (projCoords s.basis c - s.center) ∈
        Optimization.ellipsoidSlice (Matrix.diagonal s.weights) := Iff.rfl

/-- Unit proxy cost vector `c_t^π ∈ S^(d-1)` induced by state `s`. -/
noncomputable def ballEllipsoidProxyCost {d : ℕ} (hd : 2 ≤ d)
    (s : BallEllipsoidState d) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  if h0 : s.rank = 0 then
    ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), mem_sphere_zero_iff_norm.2 (by
      simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, by omega⟩])⟩
  else if ha : s.center = 0 then
    ⟨s.basis ⟨0, Nat.pos_of_ne_zero h0⟩,
      mem_sphere_zero_iff_norm.2 (s.basis_orthonormal.1 _)⟩
  else
    let v : EuclideanSpace ℝ (Fin d) := ∑ i : Fin s.rank, s.center i • s.basis i
    ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
      have hv0 : v ≠ 0 := fun hv ↦ ha <| funext fun i ↦ by
        have hli := s.basis_orthonormal.linearIndependent
        exact (Fintype.linearIndependent_iff.1 hli s.center hv) i
      have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne'])⟩

private lemma inner_effectiveDiff_center_nonpos {n d : ℕ} (hd : 2 ≤ d)
    {s : BallEllipsoidState d} (hrank : 1 ≤ s.rank)
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)}
    (hxPi : xPi ∈ forwardOptSet (ballEllipsoidProxyCost hd s).1 X f) (hxStar : xStar ∈ X) :
    projCoords s.basis (effectiveDiff f xPi xStar) ⬝ᵥ s.center ≤ 0 := by
  by_cases ha : s.center = 0
  · simp [ha]
  · have hne0 : s.rank ≠ 0 := by omega
    have hpi : ⟪effectiveDiff f xPi xStar, (ballEllipsoidProxyCost hd s).1⟫_ℝ ≤ 0 :=
      inner_effectiveDiff_nonpos_of_proxy hxPi hxStar
    let v : EuclideanSpace ℝ (Fin d) := ∑ i : Fin s.rank, s.center i • s.basis i
    have hv0 : v ≠ 0 := fun hv ↦ ha <| funext fun i ↦ by
      have hli := s.basis_orthonormal.linearIndependent
      exact (Fintype.linearIndependent_iff.1 hli s.center hv) i
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hc_eq : (ballEllipsoidProxyCost hd s).1 = ‖v‖⁻¹ • v := by
      dsimp only [ballEllipsoidProxyCost]
      rw [dite_eq_right hne0, dite_eq_right ha]
    rw [hc_eq, real_inner_smul_right] at hpi
    have hv_le : ⟪effectiveDiff f xPi xStar, v⟫_ℝ ≤ 0 :=
      nonpos_of_mul_nonpos_right hpi (inv_pos.2 hpos)
    rwa [← inner_sum_smul_eq_dotProduct s.basis s.center (effectiveDiff f xPi xStar)]

/-- Single-period state update of the projected affine-ellipsoid policy. -/
noncomputable def ballEllipsoidStep {n d : ℕ} (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (2 * d)) (s : BallEllipsoidState d)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n)) : BallEllipsoidState d :=
  let δ := effectiveDiff f xPi xStar
  let r := δ - projVec s.basis δ
  if hr : η < ‖r‖ then
    have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hr; linarith
    have hlt : s.rank < d := rank_lt_of_residual_ne_zero s.basis_orthonormal hr0
    { rank := s.rank + 1
      rank_le := hlt
      basis := Fin.snoc s.basis (‖r‖⁻¹ • r)
      basis_orthonormal := orthonormal_snoc_unit_residual s.basis_orthonormal hr0
      center := 0
      weights := fun _ ↦ 1
      weights_pos := fun _ ↦ one_pos
      rot := 1
      rot_transpose_mul := by simp
      rot_mul_transpose := by simp
      subUpdates := s.subUpdates + 1
      ellipsoidUpdates := s.ellipsoidUpdates }
  else if hrank : s.rank = 0 then
    s
  else
    let W := Matrix.diagonal s.weights
    let g := projCoords s.basis δ
    let u := s.rotᵀ *ᵥ g
    let q := u ⬝ᵥ (W *ᵥ u)
    if hq : ε ^ 2 < q then
      have hm : 1 ≤ s.rank := Nat.pos_of_ne_zero hrank
      have hm0 : (0 : ℝ) < s.rank := by exact_mod_cast hm
      have hq_pos : 0 < q := lt_trans (sq_pos_of_pos hε) hq
      have hsqrt_gt : ε < Real.sqrt q := by
        rw [Real.lt_sqrt hε.le]; exact hq
      let β := -η / Real.sqrt q
      have hη_le_m : η ≤ ε / (2 * (s.rank : ℝ)) := by
        have hdm : (s.rank : ℝ) ≤ d := by exact_mod_cast s.rank_le
        refine hη.trans (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith))
      have hβ1_half : -(1 : ℝ) / (2 * s.rank) ≤ β := by
        dsimp only [β]
        rw [neg_div, neg_div, neg_le_neg_iff]
        calc η / Real.sqrt q ≤ (ε / (2 * (s.rank : ℝ))) / Real.sqrt q :=
              div_le_div_of_nonneg_right hη_le_m (Real.sqrt_nonneg _)
          _ ≤ (ε / (2 * (s.rank : ℝ))) / ε :=
              div_le_div_of_nonneg_left (by positivity) hε hsqrt_gt.le
          _ = 1 / (2 * (s.rank : ℝ)) := by field_simp [hε.ne', hm0.ne']
      have hβ1 : -(1 : ℝ) / s.rank < β := by
        have hlt : -(1 : ℝ) / s.rank < -(1 : ℝ) / (2 * s.rank) := by
          rw [neg_div, neg_div, neg_lt_neg_iff]
          exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
        exact hlt.trans_le hβ1_half
      have hβ2 : β < 1 := by
        have hβ0 : β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη0.le)
          (Real.sqrt_nonneg _)
        linarith
      let N := Optimization.ellipsoidCutMatrix s.rank W u β
      have hN_pd : N.PosDef :=
        Optimization.posDef_ellipsoidCutMatrix hm (Matrix.PosDef.diagonal s.weights_pos)
          hq_pos hβ1 hβ2
      let hN := hN_pd.isHermitian
      let V : Matrix (Fin s.rank) (Fin s.rank) ℝ :=
        (hN.eigenvectorUnitary : Matrix (Fin s.rank) (Fin s.rank) ℝ)
      let cCut := Optimization.ellipsoidCutCenter s.rank W u β
      { rank := s.rank
        rank_le := s.rank_le
        basis := s.basis
        basis_orthonormal := s.basis_orthonormal
        center := s.center + s.rot *ᵥ cCut
        weights := hN.eigenvalues
        weights_pos := fun i ↦ hN_pd.eigenvalues_pos i
        rot := s.rot * V
        rot_transpose_mul := by
          calc (s.rot * V)ᵀ * (s.rot * V)
              = Vᵀ * (s.rotᵀ * s.rot) * V := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = Vᵀ * V := by rw [s.rot_transpose_mul, Matrix.mul_one]
            _ = 1 := unitary_transpose_mul hN.eigenvectorUnitary
        rot_mul_transpose := by
          calc (s.rot * V) * (s.rot * V)ᵀ
              = s.rot * (V * Vᵀ) * s.rotᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = s.rot * s.rotᵀ := by
                rw [unitary_mul_transpose hN.eigenvectorUnitary, Matrix.mul_one]
            _ = 1 := s.rot_mul_transpose
        subUpdates := s.subUpdates
        ellipsoidUpdates := fun p ↦
          if p.1 = s.rank then s.ellipsoidUpdates p + 1 else s.ellipsoidUpdates p }
    else
      s

private noncomputable def statePrefix {n d : ℕ} (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (2 * d)) {t : ℕ}
    (fPast : Fin t → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPiPast xStarPast : Fin t → EuclideanSpace ℝ (Fin n)) :
    (k : ℕ) → k ≤ t → BallEllipsoidState d
  | 0, _ => initBallEllipsoidState d
  | k + 1, hk =>
      let st := statePrefix ε η hε hη0 hη fPast xPiPast xStarPast k (Nat.le_of_succ_le hk)
      let idx : Fin t := ⟨k, hk⟩
      ballEllipsoidStep ε η hε hη0 hη st (fPast idx) (xPiPast idx) (xStarPast idx)

/-- State reconstructed from an online history `h : OnlineHistory n d t`. -/
noncomputable def ballEllipsoidStateOfHistory {n d : ℕ} (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (2 * d)) {t : ℕ} (h : OnlineHistory n d t) : BallEllipsoidState d :=
  statePrefix ε η hε hη0 hη h.pastContext h.pastChosen h.pastOptimal t le_rfl

private noncomputable def forwardOptSelect {n d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (forwardOptSet c X f).Nonempty (Classical.propDecidable _)
    (fun hopt ↦ Classical.choose hopt) (fun _ ↦ 0)

private lemma forwardOptSelect_mem {n d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f) :
    forwardOptSelect c X f ∈ forwardOptSet c X f := by
  dsimp only [forwardOptSelect]
  split_ifs with hopt
  · exact Classical.choose_spec hopt
  · exact absurd (forwardOptSet_nonempty c hX hf) hopt

private lemma step_eps_pos (d T : ℕ) (hd : 2 ≤ d) : 0 < (d : ℝ) / max (T : ℝ) 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hden : 0 < max (T : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact div_pos hd0 hden

private lemma step_eta_pos (T : ℕ) : 0 < 1 / (2 * max (T : ℝ) 1) := by
  have hden : 0 < max (T : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  positivity

private lemma step_eta_le (d T : ℕ) (hd : 2 ≤ d) :
    1 / (2 * max (T : ℝ) 1) ≤ ((d : ℝ) / max (T : ℝ) 1) / (2 * d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hden : 0 < max (T : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine le_of_eq ?_
  field_simp [hd0.ne', hden.ne']

/-- Projected affine-ellipsoid online policy `π_BE` parameterized by horizon `T`. -/
noncomputable def projectedBallEllipsoidsPolicy (n d : ℕ) (hd : 2 ≤ d) (T : ℕ) :
    OnlinePolicy n d :=
  fun _t h ↦
    let s := ballEllipsoidStateOfHistory ((d : ℝ) / max (T : ℝ) 1) (1 / (2 * max (T : ℝ) 1))
      (step_eps_pos d T hd) (step_eta_pos T) (step_eta_le d T hd) h
    forwardOptSelect (ballEllipsoidProxyCost hd s).1 h.currFeasible h.currContext

/-- `projectedBallEllipsoidsPolicy n d hd T` is unconditionally feasible. -/
theorem isFeasibleOnlinePolicy_projectedBallEllipsoidsPolicy (n d : ℕ) (hd : 2 ≤ d) (T : ℕ) :
    IsFeasibleOnlinePolicy (projectedBallEllipsoidsPolicy n d hd T) := by
  rw [isFeasibleOnlinePolicy_iff]
  intro _t h hX hf
  dsimp only [projectedBallEllipsoidsPolicy]
  exact (mem_forwardOptSet_iff.1 (forwardOptSelect_mem _ hX hf)).1

/-- State trace of `projectedBallEllipsoidsPolicy n d hd T` at the start of period `t`. -/
noncomputable def ballEllipsoidTrace {n d : ℕ} (hd : 2 ≤ d) (T : ℕ)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : BallEllipsoidState d :=
  ballEllipsoidStateOfHistory ((d : ℝ) / max (T : ℝ) 1) (1 / (2 * max (T : ℝ) 1))
    (step_eps_pos d T hd) (step_eta_pos T) (step_eta_le d T hd)
    (historyAt (projectedBallEllipsoidsPolicy n d hd T) Xseq fseq xStarSeq t)

private lemma statePrefix_ext {n d : ℕ} (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (2 * d)) {t₁ t₂ : ℕ}
    {f₁ : Fin t₁ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi₁ xStar₁ : Fin t₁ → EuclideanSpace ℝ (Fin n)}
    {f₂ : Fin t₂ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi₂ xStar₂ : Fin t₂ → EuclideanSpace ℝ (Fin n)}
    (k : ℕ) (hk₁ : k ≤ t₁) (hk₂ : k ≤ t₂)
    (hf : ∀ i : ℕ, (hi : i < k) →
      f₁ ⟨i, lt_of_lt_of_le hi hk₁⟩ = f₂ ⟨i, lt_of_lt_of_le hi hk₂⟩)
    (hxPi : ∀ i : ℕ, (hi : i < k) →
      xPi₁ ⟨i, lt_of_lt_of_le hi hk₁⟩ = xPi₂ ⟨i, lt_of_lt_of_le hi hk₂⟩)
    (hxStar : ∀ i : ℕ, (hi : i < k) →
      xStar₁ ⟨i, lt_of_lt_of_le hi hk₁⟩ = xStar₂ ⟨i, lt_of_lt_of_le hi hk₂⟩) :
    statePrefix ε η hε hη0 hη f₁ xPi₁ xStar₁ k hk₁ =
      statePrefix ε η hε hη0 hη f₂ xPi₂ xStar₂ k hk₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [statePrefix]
      rw [ih (Nat.le_of_succ_le hk₁) (Nat.le_of_succ_le hk₂)
        (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hxPi i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hxStar i (Nat.lt_succ_of_lt hi))]
      rw [hf k (Nat.lt_succ_self k), hxPi k (Nat.lt_succ_self k),
        hxStar k (Nat.lt_succ_self k)]

private lemma ballEllipsoidTrace_zero {n d : ℕ} (hd : 2 ≤ d) (T : ℕ)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    ballEllipsoidTrace hd T Xseq fseq xStarSeq 0 = initBallEllipsoidState d := (rfl)

private lemma ballEllipsoidTrace_succ {n d : ℕ} (hd : 2 ≤ d) (T : ℕ)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ballEllipsoidTrace hd T Xseq fseq xStarSeq (t + 1) =
      ballEllipsoidStep ((d : ℝ) / max (T : ℝ) 1) (1 / (2 * max (T : ℝ) 1))
        (step_eps_pos d T hd) (step_eta_pos T) (step_eta_le d T hd)
        (ballEllipsoidTrace hd T Xseq fseq xStarSeq t) (fseq t)
        (playAction (projectedBallEllipsoidsPolicy n d hd T) Xseq fseq xStarSeq t)
        (xStarSeq t) := by
  conv_lhs => dsimp only [ballEllipsoidTrace, ballEllipsoidStateOfHistory, statePrefix]
  have hprev : statePrefix ((d : ℝ) / max (T : ℝ) 1) (1 / (2 * max (T : ℝ) 1))
      (step_eps_pos d T hd) (step_eta_pos T) (step_eta_le d T hd)
      (historyAt (projectedBallEllipsoidsPolicy n d hd T) Xseq fseq xStarSeq (t + 1)).pastContext
      (historyAt (projectedBallEllipsoidsPolicy n d hd T) Xseq fseq xStarSeq (t + 1)).pastChosen
      (historyAt (projectedBallEllipsoidsPolicy n d hd T) Xseq fseq xStarSeq (t + 1)).pastOptimal
      t (Nat.le_succ t) =
      ballEllipsoidTrace hd T Xseq fseq xStarSeq t :=
    statePrefix_ext _ _ _ _ _ t (Nat.le_succ t) le_rfl
      (fun i _ ↦ by simp) (fun i _ ↦ by simp) (fun i _ ↦ by simp)
  rw [hprev, historyAt_pastContext, historyAt_pastChosen, historyAt_pastOptimal]

private lemma playAction_mem_forwardOptSet {n d : ℕ} (hd : 2 ≤ d) (T : ℕ)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) {t : ℕ}
    (hX : IsBoundedCompact n (Xseq t)) (hf : IsUnitLipschitz (fseq t)) :
    playAction (projectedBallEllipsoidsPolicy n d hd T) Xseq fseq xStarSeq t ∈
      forwardOptSet (ballEllipsoidProxyCost hd
        (ballEllipsoidTrace hd T Xseq fseq xStarSeq t)).1 (Xseq t) (fseq t) := by
  rw [playAction_def]
  dsimp only [projectedBallEllipsoidsPolicy]
  simpa [ballEllipsoidTrace] using
    forwardOptSelect_mem (ballEllipsoidProxyCost hd
      (ballEllipsoidTrace hd T Xseq fseq xStarSeq t)).1
      (by simpa using hX) (by simpa using hf)

end PolicyDef

/-! ### 4. Ellipsoid Containment Invariant and Per-Period Regret Bounds -/

section ContainmentAndPeriodRegret

private lemma memBallEllipsoid_init {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    memBallEllipsoid (initBallEllipsoidState d) c := by
  rw [memBallEllipsoid_iff]
  have hz : (initBallEllipsoidState d).rotᵀ *ᵥ
      (projCoords (initBallEllipsoidState d).basis c -
        (initBallEllipsoidState d).center) = 0 := by
    ext i
    have hi : (i : ℕ) < 0 := by rw [← initBallEllipsoidState_rank d]; exact i.isLt
    exact absurd hi (Nat.not_lt_zero _)
  rw [hz]
  exact Optimization.zero_mem_ellipsoidSlice _

private lemma memBallEllipsoid_unit_ball {d p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin d)}
    (hb : Orthonormal ℝ b) (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (1 : Matrix (Fin p) (Fin p) ℝ)ᵀ *ᵥ (projCoords b c.1 - 0) ∈
      Optimization.ellipsoidSlice (Matrix.diagonal (fun _ : Fin p ↦ (1 : ℝ))) := by
  rw [Optimization.mem_ellipsoidSlice_iff, Matrix.transpose_one, Matrix.one_mulVec, sub_zero,
    Matrix.diagonal_one, inv_one, Matrix.one_mulVec, dotProduct]
  have hsq : ∑ i : Fin p, projCoords b c.1 i * projCoords b c.1 i =
      ∑ i : Fin p, (projCoords b c.1 i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsq]
  have hle : ∑ i : Fin p, (projCoords b c.1 i) ^ 2 ≤ ‖c.1‖ ^ 2 := by
    linarith [norm_sq_sub_projVec_add hb c.1, sq_nonneg ‖c.1 - projVec b c.1‖]
  simpa [norm_eq_of_mem_sphere c] using hle

private lemma memBallEllipsoid_step {n d : ℕ} (ε η : ℝ) (hε : 0 < ε) (hη0 : 0 < η)
    (hη : η ≤ ε / (2 * d)) (hd : 2 ≤ d) {s : BallEllipsoidState d}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)}
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hxPi : xPi ∈ forwardOptSet (ballEllipsoidProxyCost hd s).1 X f)
    (hxStar : xStar ∈ forwardOptSet cStar.1 X f) (hmem : memBallEllipsoid s cStar.1) :
    memBallEllipsoid (ballEllipsoidStep ε η hε hη0 hη s f xPi xStar) cStar.1 := by
  dsimp only [ballEllipsoidStep]
  set δ := effectiveDiff f xPi xStar
  set r := δ - projVec s.basis δ
  split_ifs with hr hrank hq
  · rw [memBallEllipsoid_iff]
    exact memBallEllipsoid_unit_ball (orthonormal_snoc_unit_residual s.basis_orthonormal
      (fun h0 ↦ by rw [h0, norm_zero] at hr; linarith)) cStar
  · exact hmem
  · have hm : 1 ≤ s.rank := Nat.pos_of_ne_zero hrank
    have hm0 : (0 : ℝ) < s.rank := by exact_mod_cast hm
    set W := Matrix.diagonal s.weights
    set g := projCoords s.basis δ
    set u := s.rotᵀ *ᵥ g
    set q := u ⬝ᵥ (W *ᵥ u)
    have hq_pos : 0 < q := lt_trans (sq_pos_of_pos hε) hq
    have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.2 hq_pos
    have hsqrt_gt : ε < Real.sqrt q := by rw [Real.lt_sqrt hε.le]; exact hq
    set β := -η / Real.sqrt q
    have hη_le_m : η ≤ ε / (2 * (s.rank : ℝ)) := by
      have hdm : (s.rank : ℝ) ≤ d := by exact_mod_cast s.rank_le
      exact hη.trans (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith))
    have hβ1_half : -(1 : ℝ) / (2 * s.rank) ≤ β := by
      dsimp only [β]
      rw [neg_div, neg_div, neg_le_neg_iff]
      calc η / Real.sqrt q ≤ (ε / (2 * (s.rank : ℝ))) / Real.sqrt q :=
            div_le_div_of_nonneg_right hη_le_m (Real.sqrt_nonneg _)
        _ ≤ (ε / (2 * (s.rank : ℝ))) / ε :=
            div_le_div_of_nonneg_left (by positivity) hε hsqrt_gt.le
        _ = 1 / (2 * (s.rank : ℝ)) := by field_simp [hε.ne', hm0.ne']
    have hβ1 : -(1 : ℝ) / s.rank < β := by
      have hlt : -(1 : ℝ) / s.rank < -(1 : ℝ) / (2 * s.rank) := by
        rw [neg_div, neg_div, neg_lt_neg_iff]
        exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
      exact hlt.trans_le hβ1_half
    have hβ2 : β < 1 := by
      have hβ0 : β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη0.le)
        (Real.sqrt_nonneg _)
      linarith
    have hW : W.PosDef := Matrix.PosDef.diagonal s.weights_pos
    set y := projCoords s.basis cStar.1
    set v := s.rotᵀ *ᵥ (y - s.center)
    have hv_mem : v ∈ Optimization.ellipsoidSlice W := memBallEllipsoid_iff.1 hmem
    have hcut_lhs : β * Real.sqrt q = -η := by
      dsimp only [β]; rw [div_mul_cancel₀ _ hsqrt_pos.ne']
    have huv : u ⬝ᵥ v = g ⬝ᵥ y - g ⬝ᵥ s.center := by
      rw [dotProduct_transpose_mulVec_self s.rot_mul_transpose, dotProduct_sub]
    have hgy : -η ≤ g ⬝ᵥ y := by
      have hδ_pos : 0 ≤ ⟪δ, cStar.1⟫_ℝ :=
        inner_effectiveDiff_nonneg_of_opt (mem_forwardOptSet_iff.1 hxPi).1 hxStar
      have hsplit : ⟪δ, cStar.1⟫_ℝ = ⟪r, cStar.1⟫_ℝ + g ⬝ᵥ y := by
        have hd_eq : δ = r + projVec s.basis δ := (sub_add_cancel δ (projVec s.basis δ)).symm
        conv_lhs => rw [hd_eq]
        rw [inner_add_left, inner_projVec_left δ cStar.1]
      have hrc : ⟪r, cStar.1⟫_ℝ ≤ η := by
        have hr_le : ‖r‖ ≤ η := not_lt.1 hr
        calc ⟪r, cStar.1⟫_ℝ ≤ ‖r‖ * ‖cStar.1‖ := real_inner_le_norm _ _
          _ = ‖r‖ := by rw [norm_eq_of_mem_sphere cStar, mul_one]
          _ ≤ η := hr_le
      linarith
    have hga : g ⬝ᵥ s.center ≤ 0 :=
      inner_effectiveDiff_center_nonpos hd hm hxPi (mem_forwardOptSet_iff.1 hxStar).1
    have hcut : β * Real.sqrt (u ⬝ᵥ (W *ᵥ u)) ≤ u ⬝ᵥ v := by
      change β * Real.sqrt q ≤ u ⬝ᵥ v
      linarith
    have hcut_mem := Optimization.subset_ellipsoidSlice_cut hm hW hq_pos hβ1 hβ2 hv_mem hcut
    have hN_pd := Optimization.posDef_ellipsoidCutMatrix hm hW hq_pos hβ1 hβ2
    have hspec := ellipsoidCut_spectral_mem hN_pd hcut_mem
    rw [memBallEllipsoid_iff]
    have hvec : (s.rot * (hN_pd.isHermitian.eigenvectorUnitary :
        Matrix (Fin s.rank) (Fin s.rank) ℝ))ᵀ *ᵥ
          (y - (s.center + s.rot *ᵥ Optimization.ellipsoidCutCenter s.rank W u β)) =
        (hN_pd.isHermitian.eigenvectorUnitary : Matrix (Fin s.rank) (Fin s.rank) ℝ)ᵀ *ᵥ
          (v - Optimization.ellipsoidCutCenter s.rank W u β) := by
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, s.rot_transpose_mul,
        Matrix.one_mulVec, ← sub_sub, ← Matrix.mulVec_sub]
    rwa [hvec]
  · exact hmem

/-- Unconditional ellipsoid containment invariant: for any true unit cost `cStar ∈ S^(d-1)`
consistent with periods `0, …, t - 1`, `cStar` lies in the projected affine ellipsoid at the
start of period `t`. -/
theorem mem_ballEllipsoids_invariant {n d T : ℕ} (hd : 2 ≤ d)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n))
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {t : ℕ}
    (hvalid : ∀ s < t, IsBoundedCompact n (Xseq s) ∧ IsUnitLipschitz (fseq s) ∧
      xStarSeq s ∈ forwardOptSet cStar.1 (Xseq s) (fseq s)) :
    memBallEllipsoid (ballEllipsoidTrace hd T Xseq fseq xStarSeq t) cStar.1 := by
  induction t with
  | zero => exact memBallEllipsoid_init cStar.1
  | succ t ih =>
      obtain ⟨hX, hf, hxStar⟩ := hvalid t (Nat.lt_succ_self t)
      have hmem := ih fun s hs ↦ hvalid s (Nat.lt_succ_of_lt hs)
      rw [ballEllipsoidTrace_succ]
      exact memBallEllipsoid_step _ _ _ _ _ hd
        (playAction_mem_forwardOptSet hd T Xseq fseq xStarSeq hX hf) hxStar hmem

private lemma period_regret_le_one {n d : ℕ}
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)} (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    (hxPi : xPi ∈ X) (hxStar : xStar ∈ forwardOptSet cStar.1 X f) :
    ⟪f xPi - f xStar, cStar.1⟫_ℝ ≤ 1 := by
  refine (regret_le_inner_effectiveDiff hX hf hxPi hxStar).trans ?_
  calc ⟪effectiveDiff f xPi xStar, cStar.1⟫_ℝ
      ≤ ‖effectiveDiff f xPi xStar‖ * ‖cStar.1‖ := real_inner_le_norm _ _
    _ = ‖effectiveDiff f xPi xStar‖ := by rw [norm_eq_of_mem_sphere cStar, mul_one]
    _ ≤ 1 := norm_effectiveDiff_le_one f xPi xStar

private lemma period_regret_le_eps_add_eta {n d : ℕ} (hd : 2 ≤ d) {ε η : ℝ} (hε : 0 ≤ ε)
    {s : BallEllipsoidState d}
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)} (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    (hxPi : xPi ∈ forwardOptSet (ballEllipsoidProxyCost hd s).1 X f)
    (hxStar : xStar ∈ forwardOptSet cStar.1 X f) (hmem : memBallEllipsoid s cStar.1)
    (hr : ‖effectiveDiff f xPi xStar - projVec s.basis (effectiveDiff f xPi xStar)‖ ≤ η)
    (hlow : s.rank = 0 ∨
      (s.rotᵀ *ᵥ projCoords s.basis (effectiveDiff f xPi xStar)) ⬝ᵥ
        (Matrix.diagonal s.weights *ᵥ
          (s.rotᵀ *ᵥ projCoords s.basis (effectiveDiff f xPi xStar))) ≤ ε ^ 2) :
    ⟪f xPi - f xStar, cStar.1⟫_ℝ ≤ ε + η := by
  refine (regret_le_inner_effectiveDiff hX hf (mem_forwardOptSet_iff.1 hxPi).1 hxStar).trans ?_
  set δ := effectiveDiff f xPi xStar
  set r := δ - projVec s.basis δ
  have hsplit : ⟪δ, cStar.1⟫_ℝ = ⟪r, cStar.1⟫_ℝ + ⟪projVec s.basis δ, cStar.1⟫_ℝ := by
    have hδ : δ = r + projVec s.basis δ := (sub_add_cancel δ (projVec s.basis δ)).symm
    conv_lhs => rw [hδ]
    rw [inner_add_left]
  have hrc : ⟪r, cStar.1⟫_ℝ ≤ η := by
    calc ⟪r, cStar.1⟫_ℝ ≤ ‖r‖ * ‖cStar.1‖ := real_inner_le_norm _ _
      _ = ‖r‖ := by rw [norm_eq_of_mem_sphere cStar, mul_one]
      _ ≤ η := hr
  have hproj : ⟪projVec s.basis δ, cStar.1⟫_ℝ ≤ ε := by
    by_cases hr0 : s.rank = 0
    · have hp0 : projVec s.basis δ = 0 := by
        rw [projVec_def]
        exact Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by omega)
      rw [hp0, inner_zero_left]
      exact hε
    · have hne0 : 1 ≤ s.rank := Nat.pos_of_ne_zero hr0
      have hquad :
          (s.rotᵀ *ᵥ projCoords s.basis δ) ⬝ᵥ
            (Matrix.diagonal s.weights *ᵥ (s.rotᵀ *ᵥ projCoords s.basis δ)) ≤ ε ^ 2 := by
        rcases hlow with h0 | hq
        · exact absurd h0 hr0
        · exact hq
      have hW : (Matrix.diagonal s.weights).PosDef := Matrix.PosDef.diagonal s.weights_pos
      set g := projCoords s.basis δ
      set y := projCoords s.basis cStar.1
      set u := s.rotᵀ *ᵥ g
      set v := s.rotᵀ *ᵥ (y - s.center)
      have hv_mem : v ∈ Optimization.ellipsoidSlice (Matrix.diagonal s.weights) :=
        memBallEllipsoid_iff.1 hmem
      have hsup : u ⬝ᵥ v ≤ Real.sqrt (u ⬝ᵥ (Matrix.diagonal s.weights *ᵥ u)) :=
        (Optimization.support_ellipsoidSlice hW u).2 ⟨v, hv_mem, rfl⟩
      have hsqrt : Real.sqrt (u ⬝ᵥ (Matrix.diagonal s.weights *ᵥ u)) ≤ ε := by
        calc Real.sqrt (u ⬝ᵥ (Matrix.diagonal s.weights *ᵥ u)) ≤ Real.sqrt (ε ^ 2) :=
              Real.sqrt_le_sqrt hquad
          _ = ε := Real.sqrt_sq hε
      have huv_eq : u ⬝ᵥ v = g ⬝ᵥ (y - s.center) :=
        dotProduct_transpose_mulVec_self s.rot_mul_transpose g (y - s.center)
      have hga : g ⬝ᵥ s.center ≤ 0 :=
        inner_effectiveDiff_center_nonpos hd hne0 hxPi (mem_forwardOptSet_iff.1 hxStar).1
      have hgy : g ⬝ᵥ y = g ⬝ᵥ s.center + u ⬝ᵥ v := by
        rw [huv_eq, dotProduct_sub]; ring
      rw [inner_projVec_left δ cStar.1]
      change g ⬝ᵥ y ≤ ε
      linarith [hsup.trans hsqrt]
  linarith

end ContainmentAndPeriodRegret

/-! ### 5. Eigenvalue Bounds, Update Counts, and Repaired Theorem 4 -/

section RegretBounds

private def TraceInv {d T : ℕ} (ε : ℝ) (s : BallEllipsoidState d) : Prop :=
  s.subUpdates = s.rank ∧
  (∀ p : Fin (d + 1), s.rank < p.1 → s.ellipsoidUpdates p = 0) ∧
  (∀ _hm : 1 ≤ s.rank,
    ∏ i : Fin s.rank, s.weights i ≤
      Real.exp (-(s.ellipsoidUpdates ⟨s.rank, Nat.lt_succ_of_le s.rank_le⟩ : ℝ) /
        (20 * (s.rank : ℝ)))) ∧
  (ε < 1 → ∀ i : Fin s.rank, (ε / (10 * ((s.rank : ℝ) + 1))) ^ 2 ≤ s.weights i) ∧
  (1 ≤ ε → (∀ i : Fin s.rank, s.weights i = 1) ∧ ∀ p : Fin (d + 1), s.ellipsoidUpdates p = 0) ∧
  (∀ p : Fin (d + 1), 1 ≤ p.1 →
    (s.ellipsoidUpdates p : ℝ) ≤ 40 * (p.1 : ℝ) ^ 2 * Real.log (20 * max (T : ℝ) 1))

private lemma traceInv_init {d T : ℕ} (ε : ℝ) :
    TraceInv (T := T) ε (initBallEllipsoidState d) := by
  refine ⟨rfl, fun _ _ ↦ rfl, fun hm ↦ absurd hm (by rw [initBallEllipsoidState_rank]; decide),
    fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun _ ↦ rfl⟩, fun p _ ↦ ?_⟩
  have hlog : 0 ≤ Real.log (20 * max (T : ℝ) 1) :=
    Real.log_nonneg (by have := le_max_right (T : ℝ) 1; linarith)
  simp only [initBallEllipsoidState, Nat.cast_zero]
  positivity

private lemma traceInv_step {n d T : ℕ} (hd : 2 ≤ d)
    (hε_eq : ((d : ℝ) / max (T : ℝ) 1) > 0) (hη_pos : 0 < 1 / (2 * max (T : ℝ) 1))
    (hη_le : 1 / (2 * max (T : ℝ) 1) ≤ ((d : ℝ) / max (T : ℝ) 1) / (2 * d))
    {s : BallEllipsoidState d} (hs : TraceInv (T := T) ((d : ℝ) / max (T : ℝ) 1) s)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xPi xStar : EuclideanSpace ℝ (Fin n)) :
    TraceInv (T := T) ((d : ℝ) / max (T : ℝ) 1)
      (ballEllipsoidStep ((d : ℝ) / max (T : ℝ) 1) (1 / (2 * max (T : ℝ) 1))
        hε_eq hη_pos hη_le s f xPi xStar) := by
  set ε := (d : ℝ) / max (T : ℝ) 1
  set η := 1 / (2 * max (T : ℝ) 1)
  set δ := effectiveDiff f xPi xStar
  set r := δ - projVec s.basis δ
  rcases hs with ⟨hsub, habove, hdet, hwlo, hge1, hcnt⟩
  dsimp only [ballEllipsoidStep]
  split_ifs with hr hrank hq
  · have hr0 : r ≠ 0 := norm_pos_iff.1 (hη_pos.trans hr)
    have hlt : s.rank < d := rank_lt_of_residual_ne_zero s.basis_orthonormal hr0
    dsimp only [TraceInv]
    refine ⟨by simpa using hsub, fun p hp ↦ habove p (by omega), fun _ ↦ ?_,
      fun hε1 i ↦ ?_, fun h1ε ↦ ⟨fun _ ↦ rfl, (hge1 h1ε).2⟩, hcnt⟩
    · have hz : s.ellipsoidUpdates ⟨s.rank + 1, Nat.succ_lt_succ hlt⟩ = 0 :=
        habove ⟨s.rank + 1, Nat.succ_lt_succ hlt⟩ (Nat.lt_succ_self s.rank)
      simp [hz]
    · have hle : ε / (10 * ((s.rank : ℝ) + 1 + 1)) ≤ 1 := by
        have hden : 1 ≤ 10 * ((s.rank : ℝ) + 1 + 1) := by
          have : (0 : ℝ) ≤ s.rank := Nat.cast_nonneg _
          linarith
        exact (div_le_one (by linarith)).2 (hε1.le.trans hden)
      have hnn : 0 ≤ ε / (10 * ((s.rank : ℝ) + 1 + 1)) := by positivity
      push_cast
      rw [sq_le_one_iff_abs_le_one, abs_of_nonneg hnn]
      exact hle
  · exact ⟨hsub, habove, hdet, hwlo, hge1, hcnt⟩
  · have hm : 1 ≤ s.rank := Nat.pos_of_ne_zero hrank
    have hm0 : (0 : ℝ) < s.rank := by exact_mod_cast hm
    set W := Matrix.diagonal s.weights
    set g := projCoords s.basis δ
    set u := s.rotᵀ *ᵥ g
    set q := u ⬝ᵥ (W *ᵥ u)
    have hu_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := by
      calc ‖WithLp.toLp 2 u‖ = ‖WithLp.toLp 2 g‖ :=
            norm_toLp_transpose_mulVec s.rot_mul_transpose g
        _ ≤ ‖δ‖ := norm_toLp_projCoords_le s.basis_orthonormal δ
        _ ≤ 1 := norm_effectiveDiff_le_one f xPi xStar
    have hε_lt_1 : ε < 1 := by
      by_contra! h1ε
      have hw1 := (hge1 h1ε).1
      have hW1 : W = 1 := by
        simp [W, show s.weights = fun _ ↦ 1 from funext hw1]
      have hq_le : q ≤ 1 := by
        have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 u)]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        have hdot : u ⬝ᵥ u = ∑ i : Fin s.rank, ‖u i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]
        simpa [q, hW1, hdot] using hsq
      have : (1 : ℝ) ≤ ε ^ 2 := by nlinarith
      linarith
    have hq_pos : 0 < q := lt_trans (sq_pos_of_pos hε_eq) hq
    have hsqrt_gt : ε < Real.sqrt q := by rw [Real.lt_sqrt hε_eq.le]; exact hq
    set β := -η / Real.sqrt q
    have hη_le_m : η ≤ ε / (2 * (s.rank : ℝ)) := by
      have hdm : (s.rank : ℝ) ≤ d := by exact_mod_cast s.rank_le
      exact hη_le.trans (div_le_div_of_nonneg_left hε_eq.le (by positivity) (by linarith))
    have hβ1_half : -(1 : ℝ) / (2 * s.rank) ≤ β := by
      dsimp only [β]
      rw [neg_div, neg_div, neg_le_neg_iff]
      calc η / Real.sqrt q ≤ (ε / (2 * (s.rank : ℝ))) / Real.sqrt q :=
            div_le_div_of_nonneg_right hη_le_m (Real.sqrt_nonneg _)
        _ ≤ (ε / (2 * (s.rank : ℝ))) / ε :=
            div_le_div_of_nonneg_left (by positivity) hε_eq hsqrt_gt.le
        _ = 1 / (2 * (s.rank : ℝ)) := by field_simp [hε_eq.ne', hm0.ne']
    have hβ0 : β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη_pos.le)
      (Real.sqrt_nonneg _)
    have hβ1 : -(1 : ℝ) / s.rank < β := by
      have hlt : -(1 : ℝ) / s.rank < -(1 : ℝ) / (2 * s.rank) := by
        rw [neg_div, neg_div, neg_lt_neg_iff]
        exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
      exact hlt.trans_le hβ1_half
    have hW_pd : W.PosDef := Matrix.PosDef.diagonal s.weights_pos
    have hN_pd := Optimization.posDef_ellipsoidCutMatrix hm hW_pd hq_pos hβ1 (by linarith)
    set hN := hN_pd.isHermitian
    have hdet_new : ∏ i : Fin s.rank, hN.eigenvalues i ≤
        Real.exp (-((s.ellipsoidUpdates ⟨s.rank, Nat.lt_succ_of_le s.rank_le⟩ + 1 : ℕ) : ℝ) /
          (20 * (s.rank : ℝ))) := by
      have hdet_eq : ∏ i : Fin s.rank, hN.eigenvalues i =
          (Optimization.ellipsoidCutMatrix s.rank W u β).det := hN.det_eq_prod_eigenvalues.symm
      have hW_det : W.det = ∏ i : Fin s.rank, s.weights i := Matrix.det_diagonal
      have hcut_det := Optimization.det_ellipsoidCutMatrix_shallow_le hm hW_pd hq_pos
        hβ1_half hβ0
      have hprev := hdet hm
      calc ∏ i : Fin s.rank, hN.eigenvalues i
          = (Optimization.ellipsoidCutMatrix s.rank W u β).det := hdet_eq
        _ ≤ Real.exp (-(1 : ℝ) / (20 * s.rank)) * W.det := hcut_det
        _ ≤ Real.exp (-(1 : ℝ) / (20 * s.rank)) *
              Real.exp (-(s.ellipsoidUpdates ⟨s.rank, Nat.lt_succ_of_le s.rank_le⟩ : ℝ) /
                (20 * (s.rank : ℝ))) := by
            rw [hW_det]
            exact mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
        _ = Real.exp (-((s.ellipsoidUpdates ⟨s.rank, Nat.lt_succ_of_le s.rank_le⟩ + 1 : ℕ) :
              ℝ) / (20 * (s.rank : ℝ))) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
    have hw_new : ∀ i : Fin s.rank,
        (ε / (10 * ((s.rank : ℝ) + 1))) ^ 2 ≤ hN.eigenvalues i :=
      eigenvalues_ge_lower_of_cut hm s.weights_pos hu_norm hε_eq hq hβ1_half hβ0 (hwlo hε_lt_1)
    dsimp only [TraceInv]
    refine ⟨hsub, fun p hp ↦ ?_, fun _ ↦ ?_, fun _ i ↦ hw_new i,
      fun h1ε ↦ absurd h1ε (by linarith), fun p hp ↦ ?_⟩
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (show p.1 ≠ s.rank by omega)]
      exact habove p hp
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]; exact hdet_new
    · by_cases hpr : p.1 = s.rank
      · have hp_eq : p = ⟨s.rank, Nat.lt_succ_of_le s.rank_le⟩ := Fin.ext hpr
        subst hp_eq
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]
        set k' : ℕ := s.ellipsoidUpdates ⟨s.rank, Nat.lt_succ_of_le s.rank_le⟩ + 1
        have hbase_pos : 0 < (ε / (10 * ((s.rank : ℝ) + 1))) ^ 2 := by positivity
        have hpow_le : ((ε / (10 * ((s.rank : ℝ) + 1))) ^ 2) ^ s.rank ≤
            ∏ i : Fin s.rank, hN.eigenvalues i := by
          calc ((ε / (10 * ((s.rank : ℝ) + 1))) ^ 2) ^ s.rank
              = ∏ _i : Fin s.rank, (ε / (10 * ((s.rank : ℝ) + 1))) ^ 2 := by simp
            _ ≤ ∏ i : Fin s.rank, hN.eigenvalues i :=
                Finset.prod_le_prod₀ (fun _ _ ↦ hbase_pos.le) fun i _ ↦ hw_new i
        have hcomb : ((ε / (10 * ((s.rank : ℝ) + 1))) ^ 2) ^ s.rank ≤
            Real.exp (-(k' : ℝ) / (20 * (s.rank : ℝ))) := hpow_le.trans hdet_new
        have hlog_le : Real.log (((ε / (10 * ((s.rank : ℝ) + 1))) ^ 2) ^ s.rank) ≤
            -(k' : ℝ) / (20 * (s.rank : ℝ)) := by
          rw [← Real.log_exp (-(k' : ℝ) / (20 * (s.rank : ℝ)))]
          exact Real.log_le_log (pow_pos hbase_pos _) hcomb
        rw [Real.log_pow, Real.log_pow] at hlog_le
        have hneg_log : -Real.log (ε / (10 * ((s.rank : ℝ) + 1))) =
            Real.log (10 * ((s.rank : ℝ) + 1) / ε) := by
          rw [← Real.log_inv, inv_div]
        have hk_bound : (k' : ℝ) ≤
            40 * (s.rank : ℝ) ^ 2 * Real.log (10 * ((s.rank : ℝ) + 1) / ε) := by
          have h1 : (20 * (s.rank : ℝ)) *
              ((s.rank : ℝ) * (2 * Real.log (ε / (10 * ((s.rank : ℝ) + 1))))) ≤
              (20 * (s.rank : ℝ)) * (-(k' : ℝ) / (20 * (s.rank : ℝ))) :=
            mul_le_mul_of_nonneg_left (by simpa [Nat.cast_ofNat] using hlog_le) (by positivity)
          have h2 : (20 * (s.rank : ℝ)) * (-(k' : ℝ) / (20 * (s.rank : ℝ))) = -(k' : ℝ) := by
            field_simp [hm0.ne']
          rw [h2] at h1
          have h3 : (20 * (s.rank : ℝ)) *
              ((s.rank : ℝ) * (2 * Real.log (ε / (10 * ((s.rank : ℝ) + 1))))) =
              -(40 * (s.rank : ℝ) ^ 2 * Real.log (10 * ((s.rank : ℝ) + 1) / ε)) := by
            rw [← hneg_log]; ring
          linarith
        have hratio : 10 * ((s.rank : ℝ) + 1) / ε ≤ 20 * max (T : ℝ) 1 := by
          have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
          have hdm : (s.rank : ℝ) ≤ d := by exact_mod_cast s.rank_le
          have hm_le_2d : (s.rank : ℝ) + 1 ≤ 2 * d := by
            have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
            linarith
          have hε_eq' : 10 * ((s.rank : ℝ) + 1) / ε =
              10 * ((s.rank : ℝ) + 1) * max (T : ℝ) 1 / (d : ℝ) := by
            dsimp only [ε]; field_simp [hd0.ne']
          rw [hε_eq', div_le_iff₀ hd0]
          have hden0 : 0 ≤ max (T : ℝ) 1 := (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le
          nlinarith
        have hlog_mono : Real.log (10 * ((s.rank : ℝ) + 1) / ε) ≤
            Real.log (20 * max (T : ℝ) 1) :=
          Real.log_le_log (by positivity) hratio
        have h40 : 0 ≤ 40 * (s.rank : ℝ) ^ 2 := by positivity
        exact hk_bound.trans (mul_le_mul_of_nonneg_left hlog_mono h40)
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hpr]; exact hcnt p hp
  · exact ⟨hsub, habove, hdet, hwlo, hge1, hcnt⟩

private lemma traceInv_trace {n d T : ℕ} (hd : 2 ≤ d)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    TraceInv (T := T) ((d : ℝ) / max (T : ℝ) 1)
      (ballEllipsoidTrace hd T Xseq fseq xStarSeq t) := by
  induction t with
  | zero => exact traceInv_init _
  | succ t ih =>
      rw [ballEllipsoidTrace_succ]
      exact traceInv_step hd _ _ _ ih _ _ _

private lemma onlineRegret_projectedBallEllipsoids_le_trace {n d T : ℕ} (hd : 2 ≤ d)
    {cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hvalid : ∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
      xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t)) (k : ℕ) (hk : k ≤ T) :
    ∑ t ∈ Finset.range k,
        ⟪fseq t (playAction (projectedBallEllipsoidsPolicy n d hd T) Xseq fseq xStarSeq t) -
          fseq t (xStarSeq t), cStar.1⟫_ℝ ≤
      (k : ℝ) * ((d : ℝ) / max (T : ℝ) 1 + 1 / (2 * max (T : ℝ) 1)) +
        ((ballEllipsoidTrace hd T Xseq fseq xStarSeq k).subUpdates : ℝ) +
        ∑ p : Fin d,
          ((ballEllipsoidTrace hd T Xseq fseq xStarSeq k).ellipsoidUpdates p.succ : ℝ) := by
  set ε := (d : ℝ) / max (T : ℝ) 1
  set η := 1 / (2 * max (T : ℝ) 1)
  have hε0 : 0 ≤ ε := (step_eps_pos d T hd).le
  induction k with
  | zero =>
      simp [ballEllipsoidTrace_zero, initBallEllipsoidState]
  | succ k ih =>
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      have ih' := ih hk'
      rw [Finset.sum_range_succ]
      obtain ⟨hX, hf, hxStar⟩ := hvalid k hk
      have hxPi := playAction_mem_forwardOptSet hd T Xseq fseq xStarSeq hX hf
      have hmem := mem_ballEllipsoids_invariant (T := T) hd Xseq fseq xStarSeq
        fun s hs ↦ hvalid s (lt_of_lt_of_le hs hk')
      set st := ballEllipsoidTrace hd T Xseq fseq xStarSeq k
      set xPi := playAction (projectedBallEllipsoidsPolicy n d hd T) Xseq fseq xStarSeq k
      set δ := effectiveDiff (fseq k) xPi (xStarSeq k)
      set r := δ - projVec st.basis δ
      have hstep_eq : ballEllipsoidTrace hd T Xseq fseq xStarSeq (k + 1) =
          ballEllipsoidStep ε η (step_eps_pos d T hd) (step_eta_pos T) (step_eta_le d T hd)
            st (fseq k) xPi (xStarSeq k) :=
        ballEllipsoidTrace_succ hd T Xseq fseq xStarSeq k
      rw [hstep_eq]
      dsimp only [ballEllipsoidStep]
      split_ifs with hr hrank hq
      · have h1 := period_regret_le_one hX hf (mem_forwardOptSet_iff.1 hxPi).1 hxStar
        have hcast : ((k + 1 : ℕ) : ℝ) * (ε + η) = (k : ℝ) * (ε + η) + (ε + η) := by
          push_cast; ring
        have hsub_cast : ((st.subUpdates + 1 : ℕ) : ℝ) = (st.subUpdates : ℝ) + 1 := by
          push_cast; ring
        dsimp only
        rw [hcast, hsub_cast]
        linarith [(step_eta_pos T).le]
      · have hlow := period_regret_le_eps_add_eta hd hε0 hX hf hxPi hxStar hmem
          (not_lt.1 hr) (Or.inl hrank)
        have hcast : ((k + 1 : ℕ) : ℝ) * (ε + η) = (k : ℝ) * (ε + η) + (ε + η) := by
          push_cast; ring
        rw [hcast]
        linarith
      · have h1 := period_regret_le_one hX hf (mem_forwardOptSet_iff.1 hxPi).1 hxStar
        have hm : 1 ≤ st.rank := Nat.pos_of_ne_zero hrank
        let p0 : Fin d := ⟨st.rank - 1, by have := st.rank_le; omega⟩
        have hsum_eq : ∑ p : Fin d,
            ((if p.succ.1 = st.rank then st.ellipsoidUpdates p.succ + 1
              else st.ellipsoidUpdates p.succ : ℕ) : ℝ) =
            (∑ p : Fin d, (st.ellipsoidUpdates p.succ : ℝ)) + 1 := by
          have hite : ∀ p : Fin d,
              ((if p.succ.1 = st.rank then st.ellipsoidUpdates p.succ + 1
                else st.ellipsoidUpdates p.succ : ℕ) : ℝ) =
              (st.ellipsoidUpdates p.succ : ℝ) + if p = p0 then (1 : ℝ) else 0 := fun p ↦ by
            by_cases hp : p = p0
            · subst hp
              have hpeq : p0.succ.1 = st.rank := by simp only [Fin.val_succ, p0]; omega
              rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpeq hn,
                ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]
              push_cast; ring
            · have hpne : p.succ.1 ≠ st.rank := fun heq ↦ hp (Fin.ext (by
                simp only [Fin.val_succ] at heq; simp only [p0]; omega))
              rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hpne,
                ite_eq_right_iff.mpr fun heq ↦ absurd heq hp, add_zero]
          rw [Finset.sum_congr rfl fun p _ ↦ hite p, Finset.sum_add_distrib]
          simp
        dsimp only
        rw [hsum_eq]
        have hcast : ((k + 1 : ℕ) : ℝ) * (ε + η) = (k : ℝ) * (ε + η) + (ε + η) := by
          push_cast; ring
        rw [hcast]
        linarith [(step_eta_pos T).le]
      · have hlow := period_regret_le_eps_add_eta hd hε0 hX hf hxPi hxStar hmem
          (not_lt.1 hr) (Or.inr (not_lt.1 hq))
        have hcast : ((k + 1 : ℕ) : ℝ) * (ε + η) = (k : ℝ) * (ε + η) + (ε + η) := by
          push_cast; ring
        rw [hcast]
        linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have h2 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 10 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have hpow : Real.exp 1 ≤ (10 / 9 : ℝ) ^ 10 := by
    have hmul : (1 : ℝ) = (10 : ℕ) * (1 / 10 : ℝ) := by norm_num
    rw [hmul, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 10
  have hnum : (10 / 9 : ℝ) ^ 10 < 3 := by norm_num
  exact hpow.trans_lt hnum

/-- **Repaired Theorem 4 (`O(d³ ln T)` and `O(d⁴ ln T)` universal online regret)**:
for all `n`, `2 ≤ d`, `1 ≤ T`, and any `C₀ ⊆ S^(d-1)`, `projectedBallEllipsoidsPolicy` incurs
worst-case regret at most `40 d³ ln (20 T) + 2 d + 1` and at most `43 d⁴ ln (T + 2)`. -/
theorem theorem_regret_general_case_repaired (n d T : ℕ) (hd : 2 ≤ d) (hT : 1 ≤ T)
    (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    onlineWorstCaseRegret (projectedBallEllipsoidsPolicy n d hd T) T C₀ ≤
        40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ)) + 2 * (d : ℝ) + 1 ∧
      onlineWorstCaseRegret (projectedBallEllipsoidsPolicy n d hd T) T C₀ ≤
        43 * (d : ℝ) ^ 4 * Real.log ((T : ℝ) + 2) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hmax : max (T : ℝ) 1 = (T : ℝ) := max_eq_left hT1
  have hlog_pos : 0 ≤ Real.log (20 * (T : ℝ)) := Real.log_nonneg (by linarith)
  have hcube : onlineWorstCaseRegret (projectedBallEllipsoidsPolicy n d hd T) T C₀ ≤
      40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ)) + 2 * (d : ℝ) + 1 := by
    rw [onlineWorstCaseRegret_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨cStar, _, Xseq, fseq, xStarSeq, hvalid, rfl⟩
    rw [onlineRegret_def]
    have htr := onlineRegret_projectedBallEllipsoids_le_trace hd hvalid T le_rfl
    have hinv := traceInv_trace hd Xseq fseq xStarSeq T (T := T)
    rcases hinv with ⟨hsub, _, _, _, _, hcnt⟩
    set sT := ballEllipsoidTrace hd T Xseq fseq xStarSeq T
    have hTeps : (T : ℝ) * ((d : ℝ) / max (T : ℝ) 1 + 1 / (2 * max (T : ℝ) 1)) =
        (d : ℝ) + 1 / 2 := by
      rw [hmax]; field_simp [(by linarith : (T : ℝ) ≠ 0)]
    have hsub_le : (sT.subUpdates : ℝ) ≤ d := by
      rw [hsub]; exact_mod_cast sT.rank_le
    have hsum_le : ∑ p : Fin d, (sT.ellipsoidUpdates p.succ : ℝ) ≤
        40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ)) := by
      calc ∑ p : Fin d, (sT.ellipsoidUpdates p.succ : ℝ)
          ≤ ∑ _p : Fin d, 40 * (d : ℝ) ^ 2 * Real.log (20 * (T : ℝ)) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hp1 : 1 ≤ p.succ.1 := by simp
            have hpd : (p.succ.1 : ℝ) ≤ d := by exact_mod_cast p.isLt
            have hp_bound := hcnt p.succ hp1
            rw [hmax] at hp_bound
            refine hp_bound.trans ?_
            have hpow : (p.succ.1 : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hpd 2
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (by norm_num)) hlog_pos
        _ = 40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ)) := by
            simp [Finset.sum_const]; ring
    linarith
  refine ⟨hcube, ?_⟩
  have hlogT2 : 1 < Real.log ((T : ℝ) + 2) := by
    have hlt : Real.exp 1 < (T : ℝ) + 2 := exp_one_lt_three.trans_le (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
  by_cases hT16 : T < 16
  · have hleT := onlineWorstCaseRegret_le_T
      (isFeasibleOnlinePolicy_projectedBallEllipsoidsPolicy n d hd T) T C₀
    have hT15 : (T : ℝ) ≤ 15 := by exact_mod_cast (by omega : T ≤ 15)
    have hd4 : (16 : ℝ) ≤ (d : ℝ) ^ 4 := by
      have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) hd2 4
    have hbig : 15 ≤ 43 * (d : ℝ) ^ 4 * Real.log ((T : ℝ) + 2) := by nlinarith
    exact hleT.trans (hT15.trans hbig)
  · have h16 : (16 : ℝ) ≤ T := by exact_mod_cast (by omega : 16 ≤ T)
    have h20 : 20 * (T : ℝ) ≤ ((T : ℝ) + 2) ^ 2 := by nlinarith
    have hlog20 : Real.log (20 * (T : ℝ)) ≤ 2 * Real.log ((T : ℝ) + 2) := by
      calc Real.log (20 * (T : ℝ)) ≤ Real.log (((T : ℝ) + 2) ^ 2) :=
            Real.log_le_log (by linarith) h20
        _ = 2 * Real.log ((T : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    have hterm1 : 40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ)) ≤
        40 * (d : ℝ) ^ 4 * Real.log ((T : ℝ) + 2) := by
      have hd3_nn : 0 ≤ (d : ℝ) ^ 3 := by positivity
      have h1 : 40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ)) ≤
          80 * (d : ℝ) ^ 3 * Real.log ((T : ℝ) + 2) := by nlinarith
      have h2 : 80 * (d : ℝ) ^ 3 ≤ 40 * (d : ℝ) ^ 4 := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
    have hterm2 : 2 * (d : ℝ) + 1 ≤ 3 * (d : ℝ) ^ 4 * Real.log ((T : ℝ) + 2) := by
      have hd2_sq : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hd3 : (8 : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith
      have hd_le : 2 * (d : ℝ) + 1 ≤ 3 * (d : ℝ) ^ 4 := by nlinarith
      nlinarith
    linarith

end RegretBounds

/-! ### 6. Structural Step, Rank, and Spectral-Update Complexity -/

section Complexity

private lemma ballEllipsoidTrace_totalUpdates_le {n d : ℕ} (hd : 2 ≤ d) (T : ℕ)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (ballEllipsoidTrace hd T Xseq fseq xStarSeq k).subUpdates +
        ∑ p : Fin d, (ballEllipsoidTrace hd T Xseq fseq xStarSeq k).ellipsoidUpdates p.succ ≤
      k := by
  induction k with
  | zero => simp [ballEllipsoidTrace_zero, initBallEllipsoidState]
  | succ k ih =>
      rw [ballEllipsoidTrace_succ]
      set st := ballEllipsoidTrace hd T Xseq fseq xStarSeq k
      dsimp only [ballEllipsoidStep]
      split_ifs with hr hrank hq
      · dsimp only; omega
      · exact ih.trans (Nat.le_succ k)
      · dsimp only
        have hm : 1 ≤ st.rank := Nat.pos_of_ne_zero hrank
        let p0 : Fin d := ⟨st.rank - 1, by have := st.rank_le; omega⟩
        have hsum_eq : ∑ p : Fin d,
            (if p.succ.1 = st.rank then st.ellipsoidUpdates p.succ + 1
              else st.ellipsoidUpdates p.succ) =
            (∑ p : Fin d, st.ellipsoidUpdates p.succ) + 1 := by
          have hite : ∀ p : Fin d,
              (if p.succ.1 = st.rank then st.ellipsoidUpdates p.succ + 1
                else st.ellipsoidUpdates p.succ) =
              st.ellipsoidUpdates p.succ + if p = p0 then 1 else 0 := fun p ↦ by
            by_cases hp : p = p0
            · subst hp
              have hpeq : p0.succ.1 = st.rank := by simp only [Fin.val_succ, p0]; omega
              rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpeq hn,
                ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]
            · have hpne : p.succ.1 ≠ st.rank := fun heq ↦ hp (Fin.ext (by
                simp only [Fin.val_succ] at heq; simp only [p0]; omega))
              rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hpne,
                ite_eq_right_iff.mpr fun heq ↦ absurd heq hp, add_zero]
          rw [Finset.sum_congr rfl fun p _ ↦ hite p, Finset.sum_add_distrib]; simp
        rw [hsum_eq]; omega
      · exact ih.trans (Nat.le_succ k)

/-- **Structural complexity of `projectedBallEllipsoidsPolicy`**: over `T` rounds,
(a) every valid round queries the `forwardOptSet` oracle at the single `d`-dimensional proxy
`ballEllipsoidProxyCost`;
(b) the subspace dimension `rank` never exceeds `d` and total subspace extensions satisfy
`subUpdates = rank ≤ d`;
(c) on low-regret rounds (`‖r‖ ≤ η` and either `rank = 0` or `uᵀ diag(w) u ≤ ε^2`), the state
remains strictly unchanged (`tr (t + 1) = tr t`) with zero spectral decomposition;
(d) total subspace plus ellipsoid updates never exceed `T`, and for `1 ≤ T` the cumulative number
of symmetric `p × p` (`p ≤ d`) spectral decompositions across all subspaces is at most
`40 * d ^ 3 * Real.log (20 * T)`, bounded independently of ambient context dimension `n`.
Because `ℝ` arithmetic and `eigenvectorUnitary` are formalized noncomputably, each `p × p`
update models one exact spectral decomposition carrying standard `O(p^3) ≤ O(d^3)` arithmetic
cost. -/
theorem projectedBallEllipsoids_poly_time (n d T : ℕ) (hd : 2 ≤ d)
    (Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    let ε : ℝ := (d : ℝ) / max (T : ℝ) 1
    let η : ℝ := 1 / (2 * max (T : ℝ) 1)
    let tr := ballEllipsoidTrace hd T Xseq fseq xStarSeq
    let π := projectedBallEllipsoidsPolicy n d hd T
    (∀ t, IsBoundedCompact n (Xseq t) → IsUnitLipschitz (fseq t) →
      playAction π Xseq fseq xStarSeq t ∈
        forwardOptSet (ballEllipsoidProxyCost hd (tr t)).1 (Xseq t) (fseq t)) ∧
      (∀ t, (tr t).rank ≤ d ∧ (tr t).subUpdates = (tr t).rank) ∧
      (∀ t,
        let δ := effectiveDiff (fseq t) (playAction π Xseq fseq xStarSeq t) (xStarSeq t)
        let r := δ - projVec (tr t).basis δ
        let u := (tr t).rotᵀ *ᵥ projCoords (tr t).basis δ
        ‖r‖ ≤ η →
          ((tr t).rank = 0 ∨ u ⬝ᵥ (Matrix.diagonal (tr t).weights *ᵥ u) ≤ ε ^ 2) →
          tr (t + 1) = tr t) ∧
      ((tr T).subUpdates + ∑ p : Fin d, (tr T).ellipsoidUpdates p.succ ≤ T) ∧
      (1 ≤ T → (∑ p : Fin d, ((tr T).ellipsoidUpdates p.succ : ℝ)) ≤
        40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ))) := by
  dsimp only
  refine ⟨fun t hX hF ↦ playAction_mem_forwardOptSet hd T Xseq fseq xStarSeq hX hF,
    fun t ↦ ⟨(ballEllipsoidTrace hd T Xseq fseq xStarSeq t).rank_le,
      (traceInv_trace hd Xseq fseq xStarSeq t (T := T)).1⟩,
    fun t hr hlow ↦ ?_,
    ballEllipsoidTrace_totalUpdates_le hd T Xseq fseq xStarSeq T, fun hT ↦ ?_⟩
  · rw [ballEllipsoidTrace_succ]; dsimp only [ballEllipsoidStep]
    split_ifs with h1 h2 h3
    · exact absurd h1 (not_lt.2 hr)
    · rfl
    · exact absurd h3 (not_lt.2 (hlow.resolve_left h2))
    · rfl
  · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hmax : max (T : ℝ) 1 = (T : ℝ) := max_eq_left hT1
    have hlog_pos : 0 ≤ Real.log (20 * (T : ℝ)) := Real.log_nonneg (by linarith)
    have hcnt := (traceInv_trace hd Xseq fseq xStarSeq T (T := T)).2.2.2.2.2
    calc ∑ p : Fin d, ((ballEllipsoidTrace hd T Xseq fseq xStarSeq T).ellipsoidUpdates p.succ : ℝ)
        ≤ ∑ _p : Fin d, 40 * (d : ℝ) ^ 2 * Real.log (20 * (T : ℝ)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hp1 : 1 ≤ p.succ.1 := by simp
          have hpd : (p.succ.1 : ℝ) ≤ d := by exact_mod_cast p.isLt
          have hb := hcnt p.succ hp1
          rw [hmax] at hb
          refine hb.trans ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hpd 2) (by norm_num))
            hlog_pos
      _ = 40 * (d : ℝ) ^ 3 * Real.log (20 * (T : ℝ)) := by
          simp [Finset.sum_const]; ring

end Complexity

end Papers.arxiv_2106_14015
