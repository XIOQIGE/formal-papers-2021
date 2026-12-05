module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import PaperLib.Analysis.Toeplitz.Distribution
public import PaperLib.Analysis.Toeplitz.Matrix
public import PaperLib.Analysis.Toeplitz.TorusFourier
public import Papers.arxiv_2104_06355.SignalInNoise

import PaperLib.Analysis.Toeplitz.Szego

/-!
# Toeplitz--Szegő Spectral Bridge for `arXiv:2104.06355v1`

This module develops the 1D Toeplitz--Szegő spectral infrastructure for Section 4.2 of
M. V. Burnashev, *"On Minimax Detection of Gaussian Stochastic Sequences and Gaussian Stationary
Signals"* (`arXiv:2104.06355v1`):

* Rayleigh-quotient bounds, positive definiteness (`posDef_realToeplitzSymbol_of_bounds`),
  spectral enclosures (`eigenvalues_realToeplitzSymbol_mem_Icc`), and inverse Rayleigh bounds
  (`rayleigh_inv_bounds_of_eigenvalues`, `inv_mulVec_dot_le_of_eigenvalues_ge`) for
  `Matrix.realToeplitzSymbol`.
* 1D bridge to `Matrix.multilevelToeplitz` and `MeasureTheory.symmPiBox 1`, Szegő eigenvalue
  distribution (`tendsto_avg_eigenvalues_realToeplitzSymbol`), and normalized log-determinant
  limit (`tendsto_log_det_realToeplitzSymbol_div_n`).

The unconditional `tFactor` Szegő limit and `L¹`-Lipschitz stability bounds continue in
`Papers/arxiv_2104_06355/ToeplitzInvApprox.lean` and
`Papers/arxiv_2104_06355/StationaryTFactorSzego.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

private lemma two_pi_pos_real : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos

private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

/-- Convert `IntegrableOn f (Icc (-π) π) volume` to `IntervalIntegrable f volume (-π) π`. -/
theorem intervalIntegrable_of_integrableOn_Icc {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume) :
    IntervalIntegrable f volume (-Real.pi) Real.pi :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mpr
    (hf.mono_set Set.Ioc_subset_Icc_self)

/-- Convert `IntervalIntegrable f volume (-π) π` to `IntegrableOn f (Icc (-π) π) volume`. -/
theorem integrableOn_Icc_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume :=
  (integrableOn_Icc_iff_integrableOn_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mp hf)

/-- Rayleigh-quotient enclosure for `Matrix.realToeplitzSymbol n f` when `f(ω) ∈ [a, b]` on
`[-π, π]`. -/
theorem rayleigh_realToeplitzSymbol_bounds {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hbnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f ω ∈ Set.Icc a b) (w : Fin n → ℝ) :
    a * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Matrix.realToeplitzSymbol n f *ᵥ w) ∧
      w ⬝ᵥ (Matrix.realToeplitzSymbol n f *ᵥ w) ≤ b * (w ⬝ᵥ w) := by
  rw [Matrix.dotProduct_mulVec_realToeplitzSymbol n hf w, ← Matrix.parseval_trigPoly_ofReal w]
  have htrig_cont : Continuous fun θ ↦ ‖Matrix.trigPoly (fun j ↦ (w j : ℂ)) θ‖ ^ 2 := by
    fun_prop
  have hf_int : IntervalIntegrable
      (fun θ ↦ f θ * ‖Matrix.trigPoly (fun j ↦ (w j : ℂ)) θ‖ ^ 2)
      volume (-Real.pi) Real.pi := hf.mul_continuousOn htrig_cont.continuousOn
  have ha_int : IntervalIntegrable
      (fun θ ↦ a * ‖Matrix.trigPoly (fun j ↦ (w j : ℂ)) θ‖ ^ 2)
      volume (-Real.pi) Real.pi := (continuous_const.mul htrig_cont).intervalIntegrable _ _
  have hb_int : IntervalIntegrable
      (fun θ ↦ b * ‖Matrix.trigPoly (fun j ↦ (w j : ℂ)) θ‖ ^ 2)
      volume (-Real.pi) Real.pi := (continuous_const.mul htrig_cont).intervalIntegrable _ _
  have hlow := intervalIntegral.integral_mono_on neg_pi_le_pi ha_int hf_int fun θ hθ ↦
    mul_le_mul_of_nonneg_right (hbnd θ hθ).1 (sq_nonneg _)
  have hupp := intervalIntegral.integral_mono_on neg_pi_le_pi hf_int hb_int fun θ hθ ↦
    mul_le_mul_of_nonneg_right (hbnd θ hθ).2 (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hlow hupp
  have hinv_nn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr two_pi_pos_real.le
  constructor
  · calc a * ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
          ‖Matrix.trigPoly (fun j ↦ (w j : ℂ)) θ‖ ^ 2)
        = (2 * Real.pi)⁻¹ * (a * ∫ θ in -Real.pi..Real.pi,
            ‖Matrix.trigPoly (fun j ↦ (w j : ℂ)) θ‖ ^ 2) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
            f θ * ‖Matrix.trigPoly (fun j ↦ (w j : ℂ)) θ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hlow hinv_nn
  · calc (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
          f θ * ‖Matrix.trigPoly (fun j ↦ (w j : ℂ)) θ‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * (b * ∫ θ in -Real.pi..Real.pi,
            ‖Matrix.trigPoly (fun j ↦ (w j : ℂ)) θ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hupp hinv_nn
      _ = b * ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
            ‖Matrix.trigPoly (fun j ↦ (w j : ℂ)) θ‖ ^ 2) := by ring

/-- Positive definiteness of `Matrix.realToeplitzSymbol n f` when `0 < m ≤ f ω ≤ M` on
`[-π, π]`. -/
theorem posDef_realToeplitzSymbol_of_bounds {n : ℕ} {f : ℝ → ℝ} {m M : ℝ} (hm : 0 < m)
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f ω ∈ Set.Icc m M) :
    (Matrix.realToeplitzSymbol n f).PosDef := by
  refine (Matrix.posDef_iff_dotProduct_mulVec).mpr
    ⟨Matrix.isHermitian_realToeplitzSymbol n f, fun x hx ↦ ?_⟩
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hlow := (rayleigh_realToeplitzSymbol_bounds (intervalIntegrable_of_integrableOn_Icc hf)
    hbnd x).1
  simpa only [star_trivial] using (mul_pos hm hxx).trans_le hlow

/-- Eigenvalues of `Matrix.realToeplitzSymbol n f` lie in `[m, M]` whenever `f(ω) ∈ [m, M]` on
`[-π, π]`. -/
theorem eigenvalues_realToeplitzSymbol_mem_Icc {n : ℕ} {f : ℝ → ℝ} {m M : ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f ω ∈ Set.Icc m M) (i : Fin n) :
    (Matrix.isHermitian_realToeplitzSymbol n f).eigenvalues i ∈ Set.Icc m M := by
  let hT := Matrix.isHermitian_realToeplitzSymbol n f
  let v := hT.eigenvectorBasis i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hv : ⟪v, v⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hT.eigenvectorBasis.orthonormal.1 i, one_pow]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hv
  have heig : v.ofLp ⬝ᵥ (Matrix.realToeplitzSymbol n f *ᵥ v.ofLp) = hT.eigenvalues i := by
    simpa only [v, star_trivial, RCLike.re_to_real] using (hT.eigenvalues_eq i).symm
  have hray := rayleigh_realToeplitzSymbol_bounds (intervalIntegrable_of_integrableOn_Icc hf)
    hbnd v.ofLp
  rw [hv_dot, mul_one, mul_one, heig] at hray
  exact hray

/-- Rayleigh-quotient enclosure for `A⁻¹` when all eigenvalues of positive-definite `A` lie in
`[m, M]` with `0 < m`. -/
theorem rayleigh_inv_bounds_of_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {m M : ℝ} (hm : 0 < m)
    (heig : ∀ i : Fin n, hA.1.eigenvalues i ∈ Set.Icc m M) (x : Fin n → ℝ) :
    M⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) ∧ x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ m⁻¹ * (x ⬝ᵥ x) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.prop
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hA.1.eigenvectorUnitary.prop
  have hA_eq : A = U * Matrix.diagonal hA.1.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hA.1.spectral_theorem
  have hD_inv : Matrix.diagonal hA.1.eigenvalues *
      Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j <;> simp [hij, (hA.eigenvalues_pos _).ne', Matrix.one_apply]
  have hAinv_eq : A⁻¹ = U * Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (U * Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) * Uᴴ)
        = U * (Matrix.diagonal hA.1.eigenvalues * (Uᴴ * U) *
            Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹)) * Uᴴ := by
          nth_rw 1 [hA_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_mul', Matrix.mul_one, hD_inv, Matrix.mul_one, hU_mul]
  let y : Fin n → ℝ := Uᴴ *ᵥ x
  have hUT : Uᵀ = Uᴴ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hy_dot : y ⬝ᵥ y = x ⬝ᵥ x := by
    calc y ⬝ᵥ y = (Uᵀ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ x) := by rw [hUT]
      _ = (x ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ x) := by rw [Matrix.mulVec_transpose]
      _ = x ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ x)) := (Matrix.dotProduct_mulVec x U (Uᴴ *ᵥ x)).symm
      _ = x ⬝ᵥ ((U * Uᴴ) *ᵥ x) := by rw [← Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hU_mul, Matrix.one_mulVec]
  have hquad : x ⬝ᵥ (A⁻¹ *ᵥ x) = ∑ i : Fin n, (hA.1.eigenvalues i)⁻¹ * (y i) ^ 2 := by
    calc x ⬝ᵥ (A⁻¹ *ᵥ x)
        = x ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) *ᵥ (Uᴴ *ᵥ x))) := by
          rw [hAinv_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (x ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) *ᵥ y) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = y ⬝ᵥ (Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) *ᵥ y) := by
          rw [← Matrix.mulVec_transpose, hUT]
      _ = ∑ i : Fin n, (hA.1.eigenvalues i)⁻¹ * (y i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hy_sum : ∑ i : Fin n, (y i) ^ 2 = x ⬝ᵥ x := by
    rw [← hy_dot]; simp only [dotProduct, sq]
  rw [hquad]
  constructor
  · calc M⁻¹ * (x ⬝ᵥ x) = ∑ i : Fin n, M⁻¹ * (y i) ^ 2 := by
          rw [← Finset.mul_sum, hy_sum]
      _ ≤ ∑ i : Fin n, (hA.1.eigenvalues i)⁻¹ * (y i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (hm.trans_le (heig i).1) (heig i).2) (sq_nonneg _)
  · calc ∑ i : Fin n, (hA.1.eigenvalues i)⁻¹ * (y i) ^ 2
        ≤ ∑ i : Fin n, m⁻¹ * (y i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hm (heig i).1) (sq_nonneg _)
      _ = m⁻¹ * (x ⬝ᵥ x) := by rw [← Finset.mul_sum, hy_sum]

/-- Euclidean norm-squared bound `‖A⁻¹ x‖² ≤ m⁻² ‖x‖²` when all eigenvalues of `A > 0` are
at least `m > 0`. -/
theorem inv_mulVec_dot_le_of_eigenvalues_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {m : ℝ} (hm : 0 < m)
    (heig : ∀ i : Fin n, m ≤ hA.1.eigenvalues i) (x : Fin n → ℝ) :
    (A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x) ≤ m⁻¹ ^ 2 * (x ⬝ᵥ x) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.prop
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hA.1.eigenvectorUnitary.prop
  have hA_eq : A = U * Matrix.diagonal hA.1.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hA.1.spectral_theorem
  have hD_inv : Matrix.diagonal hA.1.eigenvalues *
      Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j <;> simp [hij, (hA.eigenvalues_pos _).ne', Matrix.one_apply]
  have hAinv_eq : A⁻¹ = U * Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (U * Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) * Uᴴ)
        = U * (Matrix.diagonal hA.1.eigenvalues * (Uᴴ * U) *
            Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹)) * Uᴴ := by
          nth_rw 1 [hA_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_mul', Matrix.mul_one, hD_inv, Matrix.mul_one, hU_mul]
  let y : Fin n → ℝ := Uᴴ *ᵥ x
  let d : Fin n → ℝ := fun i ↦ (hA.1.eigenvalues i)⁻¹
  have hUT : Uᵀ = Uᴴ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hnorm_U (z : Fin n → ℝ) : (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z := by
    calc (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = (z ᵥ* Uᵀ) ⬝ᵥ (U *ᵥ z) := by rw [Matrix.vecMul_transpose]
      _ = z ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ z)) := (Matrix.dotProduct_mulVec z Uᵀ (U *ᵥ z)).symm
      _ = z ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ z)) := by rw [hUT]
      _ = z ⬝ᵥ ((Uᴴ * U) *ᵥ z) := by rw [← Matrix.mulVec_mulVec]
      _ = z ⬝ᵥ z := by rw [hU_mul', Matrix.one_mulVec]
  have hy_dot : y ⬝ᵥ y = x ⬝ᵥ x := by
    calc y ⬝ᵥ y = (Uᵀ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ x) := by rw [hUT]
      _ = (x ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ x) := by rw [Matrix.mulVec_transpose]
      _ = x ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ x)) := (Matrix.dotProduct_mulVec x U (Uᴴ *ᵥ x)).symm
      _ = x ⬝ᵥ ((U * Uᴴ) *ᵥ x) := by rw [← Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hU_mul, Matrix.one_mulVec]
  have hy_sum : ∑ i : Fin n, (y i) ^ 2 = x ⬝ᵥ x := by
    rw [← hy_dot]; simp only [dotProduct, sq]
  calc (A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x)
      = (U *ᵥ (Matrix.diagonal d *ᵥ y)) ⬝ᵥ (U *ᵥ (Matrix.diagonal d *ᵥ y)) := by
        rw [hAinv_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (Matrix.diagonal d *ᵥ y) ⬝ᵥ (Matrix.diagonal d *ᵥ y) := hnorm_U _
    _ = ∑ i : Fin n, (d i) ^ 2 * (y i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin n, m⁻¹ ^ 2 * (y i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdi : 0 ≤ d i := inv_nonneg.mpr (hm.trans_le (heig i)).le
        have hle : d i ≤ m⁻¹ := inv_anti₀ hm (heig i)
        have hsq : d i ^ 2 ≤ m⁻¹ ^ 2 := sq_le_sq' (by linarith) hle
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = m⁻¹ ^ 2 * (x ⬝ᵥ x) := by rw [← Finset.mul_sum, hy_sum]

/-- Identity `1 + T_n(f) = T_n(1 + f)` for `Matrix.realToeplitzSymbol`. -/
theorem realToeplitzSymbol_one_add (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume) :
    (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.realToeplitzSymbol n f =
      Matrix.realToeplitzSymbol n (fun ω ↦ 1 + f ω) := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have h2 := intervalIntegrable_of_integrableOn_Icc hf
  rw [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ), ← Matrix.realToeplitzSymbol_const n 1,
    ← Matrix.realToeplitzSymbol_add n h1 h2]
  rfl

/-- Characteristic polynomial invariance under simultaneous row/column reindexing. -/
theorem charpoly_reindex_self {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {R : Type*} [CommRing R] (e : ι ≃ κ) (M : Matrix ι ι R) :
    (M.reindex e e).charpoly = M.charpoly := by
  have hmat : (M.reindex e e).charmatrix = M.charmatrix.reindex e e := by
    ext i j : 2
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      e.symm.injective.eq_iff]
  rw [Matrix.charpoly, Matrix.charpoly, hmat, Matrix.det_reindex_self]

/-- Express the characteristic-polynomial root sum of a real Hermitian matrix via `eigenvalues`. -/
theorem sum_roots_charpoly_real_hermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (F : ℂ → ℂ) :
    ((A.map Complex.ofReal).charpoly.roots.map F).sum = ∑ i : Fin n, F (hA.eigenvalues i : ℂ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.prop
  have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hA.spectral_theorem
  let Uℂ : Matrix (Fin n) (Fin n) ℂ := U.map Complex.ofReal
  let UℂH : Matrix (Fin n) (Fin n) ℂ := Uᴴ.map Complex.ofReal
  let Dℂ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ)
  have hUℂ_mul' : UℂH * Uℂ = 1 := by
    have h1 : (Uᴴ * U).map Complex.ofRealHom =
        (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom :=
      congrArg (Matrix.map · Complex.ofRealHom) hU_mul'
    rw [Matrix.map_mul, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)] at h1
    exact h1
  have hmap_diag : (Matrix.diagonal hA.eigenvalues).map Complex.ofRealHom = Dℂ := by
    ext i j; by_cases hij : i = j <;> simp [Dℂ, hij]
  have hAℂ_eq : A.map Complex.ofReal = (Uℂ * Dℂ) * UℂH := by
    have h1 : A.map Complex.ofRealHom =
        ((U * Matrix.diagonal hA.eigenvalues) * Uᴴ).map Complex.ofRealHom :=
      congrArg (Matrix.map · Complex.ofRealHom) hA_eq
    rw [Matrix.map_mul, Matrix.map_mul, hmap_diag] at h1
    exact h1
  have hchar : (A.map Complex.ofReal).charpoly = Dℂ.charpoly := by
    rw [hAℂ_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUℂ_mul', Matrix.one_mul]
  rw [hchar, Matrix.charpoly_diagonal]
  have hne0 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod _ Finset.univ hne0]
  have hbind (g : Fin n → ℂ) :
      ((Finset.univ : Finset (Fin n)).val.bind fun x ↦ {g x}) =
        (Finset.univ : Finset (Fin n)).val.map g := by
    induction (Finset.univ : Finset (Fin n)).val using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.cons_bind, Multiset.map_cons, ih, Multiset.singleton_add]
  simp only [Polynomial.roots_X_sub_C, hbind, Multiset.map_map, Function.comp_def,
    ← Finset.sum_eq_multiset_sum]

/-- Characteristic-polynomial root sum of a unitarily diagonalized real-spectrum matrix. -/
theorem sum_roots_charpoly_unitary_diagonal_real {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ) (F : ℂ → ℂ) :
    (((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun j ↦ (d j : ℂ)) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).charpoly.roots.map F).sum =
      ∑ j : Fin n, F (d j : ℂ) := by
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j ↦ (d j : ℂ)
  have hU_mul : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.prop
  have hchar : ((U : Matrix (Fin n) (Fin n) ℂ) * D *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).charpoly = D.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  rw [hchar, Matrix.charpoly_diagonal]
  have hne0 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod _ Finset.univ hne0]
  have hbind (g : Fin n → ℂ) :
      ((Finset.univ : Finset (Fin n)).val.bind fun x ↦ {g x}) =
        (Finset.univ : Finset (Fin n)).val.map g := by
    induction (Finset.univ : Finset (Fin n)).val using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.cons_bind, Multiset.map_cons, ih, Multiset.singleton_add]
  simp only [Polynomial.roots_X_sub_C, hbind, Multiset.map_map, Function.comp_def,
    ← Finset.sum_eq_multiset_sum]

/-- Identification `Matrix.toeplitz1D n g = Matrix.toeplitzSymbol n g`. -/
theorem toeplitz1D_eq_toeplitzSymbol (n : ℕ) (g : ℝ → ℂ) :
    Matrix.toeplitz1D n g = Matrix.toeplitzSymbol n g := by
  ext i j
  rw [Matrix.toeplitz1D_apply, Matrix.toeplitzSymbol_apply, MeasureTheory.fourierCoeff1D_def]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le neg_pi_le_pi]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 2; push_cast; ring

private lemma symmPiBox_one_preimage_funUnique :
    (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (-Real.pi) Real.pi =
      MeasureTheory.symmPiBox 1 := by
  ext θ; simp [MeasureTheory.mem_symmPiBox_iff, Fin.forall_fin_one]

/-- Identification of set integrals on `MeasureTheory.symmPiBox 1` and `Icc (-π) π`. -/
theorem setIntegral_symmPiBox_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ θ in MeasureTheory.symmPiBox 1, g (θ 0) = ∫ ω in Set.Icc (-Real.pi) Real.pi, g ω := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g (Set.Icc (-Real.pi) Real.pi)
  rw [symmPiBox_one_preimage_funUnique] at h
  exact h

/-- Equivalence of `IntegrableOn` on `MeasureTheory.symmPiBox 1` and `Icc (-π) π`. -/
theorem integrableOn_symmPiBox_one_iff {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) :
    IntegrableOn (fun θ : Fin 1 → ℝ ↦ g (θ 0)) (MeasureTheory.symmPiBox 1) volume ↔
      IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).integrableOn_comp_preimage
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (f := g)
    (s := Set.Icc (-Real.pi) Real.pi)
  rw [symmPiBox_one_preimage_funUnique] at h
  exact h

/-- Embedding `ℕ → Fin 1 → ℕ` tends to `Filter.multiIndexAtTop 1`. -/
theorem tendsto_fun_const_multiIndexAtTop_one :
    Tendsto (fun n : ℕ ↦ (fun _ : Fin 1 ↦ n)) atTop (Filter.multiIndexAtTop 1) := by
  rw [Filter.multiIndexAtTop_def, Filter.tendsto_pi]
  intro _; exact tendsto_id

/-- Extend an even integrable function on `[-π, π]` by zero outside `[-π, π]`. -/
theorem integrableOn_Icc_even_extend {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (heven : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f (-ω) = f ω) :
    let f_ext : ℝ → ℝ := fun ω ↦ if ω ∈ Set.Icc (-Real.pi) Real.pi then f ω else 0
    Set.EqOn f f_ext (Set.Icc (-Real.pi) Real.pi) ∧
    (∀ ω, f_ext (-ω) = f_ext ω) ∧
    IntegrableOn f_ext (Set.Icc (-Real.pi) Real.pi) volume := by
  intro f_ext
  have heq : Set.EqOn f f_ext (Set.Icc (-Real.pi) Real.pi) := fun ω hω ↦ by
    dsimp only [f_ext]; split_ifs; rfl
  have heven_ext : ∀ ω, f_ext (-ω) = f_ext ω := by
    intro ω; dsimp only [f_ext]
    by_cases hω : ω ∈ Set.Icc (-Real.pi) Real.pi
    · have hneg : -ω ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hω.2], by linarith [hω.1]⟩
      split_ifs; exact heven ω hω
    · have hneg : -ω ∉ Set.Icc (-Real.pi) Real.pi := fun h ↦
        hω ⟨by linarith [h.2], by linarith [h.1]⟩
      split_ifs; rfl
  exact ⟨heq, heven_ext, hf.congr_fun heq measurableSet_Icc⟩

private lemma exists_complex_compact_extension {m M : ℝ} (hmM : m ≤ M) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc m M)) :
    ∃ F : ℂ → ℂ, Continuous F ∧ HasCompactSupport F ∧
      ∀ x ∈ Set.Icc m M, F (x : ℂ) = (φ x : ℂ) := by
  let clamp : ℝ → ℝ := fun x ↦ max m (min M x)
  have hclamp_mem (x : ℝ) : clamp x ∈ Set.Icc m M :=
    ⟨le_max_left _ _, max_le hmM (min_le_left _ _)⟩
  have hclamp_eq {x : ℝ} (hx : x ∈ Set.Icc m M) : clamp x = x := by
    simp [clamp, min_eq_right hx.2, max_eq_right hx.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  let φ_c : ℝ → ℝ := fun x ↦ φ (clamp x)
  have hφ_c_cont : Continuous φ_c := hφ.comp_continuous hclamp_cont hclamp_mem
  let cutRe : ℝ → ℝ := fun x ↦ max 0 (min 1 (min (x - (m - 1)) ((M + 1) - x)))
  have hcutRe_cont : Continuous cutRe := by fun_prop
  have hcutRe_one {x : ℝ} (hx : x ∈ Set.Icc m M) : cutRe x = 1 := by
    have hmin : 1 ≤ min (x - (m - 1)) ((M + 1) - x) :=
      le_min (by linarith [hx.1]) (by linarith [hx.2])
    simp [cutRe, min_eq_left hmin]
  have hcutRe_zero {x : ℝ} (hx : x ∉ Set.Icc (m - 1) (M + 1)) : cutRe x = 0 := by
    have hor : x < m - 1 ∨ M + 1 < x := by
      by_contra hnot; push Not at hnot; exact hx ⟨hnot.1, hnot.2⟩
    have hle0 : min (x - (m - 1)) ((M + 1) - x) ≤ 0 := by
      rcases hor with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    simp [cutRe, max_eq_left ((min_le_right _ _).trans hle0)]
  let cutIm : ℝ → ℝ := fun y ↦ max 0 (min 1 (2 - |y|))
  have hcutIm_cont : Continuous cutIm := by fun_prop
  have hcutIm_zero_val : cutIm 0 = 1 := by simp [cutIm]
  have hcutIm_zero {y : ℝ} (hy : 2 < |y|) : cutIm y = 0 := by
    have hmin : min 1 (2 - |y|) ≤ 0 := (min_le_right 1 (2 - |y|)).trans (by linarith)
    simp [cutIm, hmin]
  let F : ℂ → ℂ := fun z ↦ ((cutRe z.re * cutIm z.im * φ_c z.re : ℝ) : ℂ)
  refine ⟨F, by fun_prop, ?_, fun x hx ↦ ?_⟩
  · let B : ℝ := max |m - 1| |M + 1| + 1
    let R : ℝ := B + 3
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) R) fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; rw [not_le] at hgt
    have hz_bound : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have hcases : B < |z.re| ∨ 2 < |z.im| := by
      by_contra hnot; push Not at hnot; linarith
    have hFz : F z = 0 := by
      rcases hcases with h1 | h2
      · have hxnot : z.re ∉ Set.Icc (m - 1) (M + 1) := by
          intro hmem
          have hle : |z.re| ≤ max |m - 1| |M + 1| := abs_le.mpr
            ⟨by linarith [hmem.1, neg_abs_le (m - 1), le_max_left |m - 1| |M + 1|],
             by linarith [hmem.2, le_abs_self (M + 1), le_max_right |m - 1| |M + 1|]⟩
          linarith
        simp [F, hcutRe_zero hxnot]
      · simp [F, hcutIm_zero h2]
    exact hz (by simp [hFz])
  · simp [F, hcutRe_one hx, hcutIm_zero_val, φ_c, hclamp_eq hx]

/-- Upgrade `Matrix.HasSymbolEigenvalueDist` for real Hermitian matrices with enclosed eigenvalues
and bounded real symbol to any `ContinuousOn φ (Icc m M)`. -/
theorem tendsto_avg_hermitian_comp_of_hasSymbolEigenvalueDist
    {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    (hA : ∀ i, (A i).IsHermitian)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume)
    (hdist : Matrix.HasSymbolEigenvalueDist l d (fun i ↦ (A i).map Complex.ofReal)
      (MeasureTheory.symmPiBox 1) (fun θ ↦ (g (θ 0) : ℂ)))
    {m M : ℝ} (hmM : m ≤ M)
    (heig_bnd : ∀ᶠ i in l, ∀ j : Fin (d i), (hA i).eigenvalues j ∈ Set.Icc m M)
    (hg_bnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g ω ∈ Set.Icc m M)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc m M)) :
    Tendsto (fun i ↦ (d i : ℝ)⁻¹ * ∑ j : Fin (d i), φ ((hA i).eigenvalues j)) l
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, φ (g ω))) := by
  obtain ⟨F, hFc, hFs, hFeq⟩ := exists_complex_compact_extension hmM hφ
  have hF_lim := (Complex.continuous_re.continuousAt.tendsto).comp (hdist F hFc hFs)
  have hsym_eq :
      (MeasureTheory.symbolIntegralFunctional (MeasureTheory.symmPiBox 1)
          (fun θ ↦ (g (θ 0) : ℂ)) F).re =
        (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, φ (g ω) := by
    have hg_int_C : IntegrableOn (fun θ : Fin 1 → ℝ ↦ F (g (θ 0) : ℂ))
        (MeasureTheory.symmPiBox 1) volume := by
      obtain ⟨B, hB⟩ := hFs.exists_bound_of_continuous hFc
      have hg_meas : AEStronglyMeasurable (fun θ : Fin 1 → ℝ ↦ F (g (θ 0) : ℂ))
          (volume.restrict (MeasureTheory.symmPiBox 1)) :=
        hFc.comp_aestronglyMeasurable
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((integrableOn_symmPiBox_one_iff g).mpr hg).aestronglyMeasurable)
      have hfin : IsFiniteMeasure (volume.restrict (MeasureTheory.symmPiBox 1)) :=
        ⟨by simpa using (MeasureTheory.symmPiBox_pos_ne_top 1).2.lt_top⟩
      exact Integrable.of_bound hg_meas B (Eventually.of_forall fun θ ↦ hB _)
    have hre_int : (∫ θ in MeasureTheory.symmPiBox 1, F (g (θ 0) : ℂ)).re =
        ∫ θ in MeasureTheory.symmPiBox 1, (F (g (θ 0) : ℂ)).re :=
      (Complex.reCLM.integral_comp_comm hg_int_C).symm
    have hcoeff : ((2 * Real.pi : ℝ) : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [MeasureTheory.symbolIntegralFunctional_apply, MeasureTheory.volume_real_symmPiBox, pow_one,
      hcoeff, Complex.re_ofReal_mul, hre_int]
    congr 1
    have hcon : ∫ θ in MeasureTheory.symmPiBox 1, (F (g (θ 0) : ℂ)).re =
        ∫ θ in MeasureTheory.symmPiBox 1, φ (g (θ 0)) := by
      refine setIntegral_congr_fun (MeasureTheory.measurableSet_symmPiBox 1) fun θ hθ ↦ ?_
      have hθ0 : θ 0 ∈ Set.Icc (-Real.pi) Real.pi := by
        simpa [MeasureTheory.mem_symmPiBox_iff] using hθ 0
      rw [hFeq (g (θ 0)) (hg_bnd (θ 0) hθ0), Complex.ofReal_re]
    rw [hcon, setIntegral_symmPiBox_one_eq (fun ω ↦ φ (g ω))]
  rw [hsym_eq] at hF_lim
  refine hF_lim.congr' ?_
  filter_upwards [heig_bnd] with i hi
  simp only [Function.comp_apply, sum_roots_charpoly_real_hermitian (A i) (hA i) F]
  have hinv : ((d i : ℕ) : ℂ)⁻¹ = (((d i : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.re_ofReal_mul]
  have hsum_re : (∑ j : Fin (d i), F ((hA i).eigenvalues j : ℂ)).re =
      ∑ j : Fin (d i), (F ((hA i).eigenvalues j : ℂ)).re :=
    map_sum Complex.reCLM _ _
  rw [hsum_re]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hFeq _ (hi j), Complex.ofReal_re]

/-- **1D Szegő eigenvalue distribution theorem for `Matrix.realToeplitzSymbol`**: for any even
integrable symbol `f` with values in `[m, M]` on `[-π, π]` and any continuous `φ : ℝ → ℝ` on
`[m, M]`, `n⁻¹ ∑_i φ(λ_i(T_n(f))) → (2π)⁻¹ ∫_{-π}^π φ(f(ω)) dω`. -/
theorem tendsto_avg_eigenvalues_realToeplitzSymbol {f : ℝ → ℝ} {m M : ℝ} (hmM : m ≤ M)
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (heven : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f (-ω) = f ω)
    (hbnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f ω ∈ Set.Icc m M)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc m M)) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, φ ((Matrix.isHermitian_realToeplitzSymbol n f).eigenvalues i))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, φ (f ω))) := by
  let f_ext : ℝ → ℝ := fun ω ↦ if ω ∈ Set.Icc (-Real.pi) Real.pi then f ω else 0
  obtain ⟨heq_on, heven_ext, hf_ext_int⟩ := integrableOn_Icc_even_extend hf heven
  let gℂ : (Fin 1 → ℝ) → ℂ := fun θ ↦ (f_ext (θ 0) : ℂ)
  have hgℂ_int : IntegrableOn gℂ (MeasureTheory.symmPiBox 1) volume :=
    (integrableOn_symmPiBox_one_iff (fun ω ↦ (f_ext ω : ℂ))).mpr hf_ext_int.ofReal
  have hgℂ_real : ∀ θ ∈ MeasureTheory.symmPiBox 1, (gℂ θ).im = 0 := fun θ _ ↦
    Complex.ofReal_im _
  have hszego := Matrix.hasSymbolEigenvalueDist_multilevelToeplitz hgℂ_int hgℂ_real
  have hmulti_eq : ∀ n : ℕ,
      (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) gℂ).reindex
          (finCongr (Fin.prod_univ_one (fun _ : Fin 1 ↦ n)))
          (finCongr (Fin.prod_univ_one (fun _ : Fin 1 ↦ n))) =
        (Matrix.realToeplitzSymbol n f).map Complex.ofReal := by
    intro n
    let fs : ∀ _ : Fin 1, ℝ → ℂ := fun _ ω ↦ (f_ext ω : ℂ)
    have hten : gℂ = MeasureTheory.tensorProdFun fs := by ext θ; simp [gℂ, fs]
    rw [hten, Matrix.multilevelToeplitz_kronProd, Matrix.kronProd_fin_one,
      toeplitz1D_eq_toeplitzSymbol,
      Matrix.toeplitzSymbol_ofReal_eq_map_realToeplitzSymbol heven_ext
        (intervalIntegrable_of_integrableOn_Icc hf_ext_int),
      Matrix.realToeplitzSymbol_congr_eqOn heq_on]
  have hdist1 : Matrix.HasSymbolEigenvalueDist atTop id
      (fun n ↦ (Matrix.realToeplitzSymbol n f).map Complex.ofReal)
      (MeasureTheory.symmPiBox 1) (fun θ ↦ (f (θ 0) : ℂ)) := by
    intro F hFc hFs
    have hcomp := (hszego F hFc hFs).comp tendsto_fun_const_multiIndexAtTop_one
    have hsym_congr :
        MeasureTheory.symbolIntegralFunctional (MeasureTheory.symmPiBox 1) gℂ F =
          MeasureTheory.symbolIntegralFunctional (MeasureTheory.symmPiBox 1)
            (fun θ ↦ (f (θ 0) : ℂ)) F := by
      rw [MeasureTheory.symbolIntegralFunctional_apply,
        MeasureTheory.symbolIntegralFunctional_apply]
      congr 1
      refine setIntegral_congr_fun (MeasureTheory.measurableSet_symmPiBox 1) fun θ hθ ↦ ?_
      have hθ0 : θ 0 ∈ Set.Icc (-Real.pi) Real.pi := by
        simpa [MeasureTheory.mem_symmPiBox_iff] using hθ 0
      dsimp only [gℂ, f_ext]
      split_ifs; rfl
    rw [hsym_congr] at hcomp
    refine hcomp.congr fun n ↦ ?_
    simp only [Function.comp_apply, Fin.prod_univ_one, id_eq]
    rw [← hmulti_eq n, charpoly_reindex_self]
  exact tendsto_avg_hermitian_comp_of_hasSymbolEigenvalueDist
    (fun n ↦ Matrix.isHermitian_realToeplitzSymbol n f) hf hdist1 hmM
    (Eventually.of_forall fun n j ↦ eigenvalues_realToeplitzSymbol_mem_Icc hf hbnd j)
    hbnd hφ

/-- Normalized log-determinant Szegő limit for `Matrix.realToeplitzSymbol n f` when
`0 < m ≤ f ω ≤ M` on `[-π, π]`. -/
theorem tendsto_log_det_realToeplitzSymbol_div_n {f : ℝ → ℝ} {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (heven : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f (-ω) = f ω)
    (hbnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f ω ∈ Set.Icc m M) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f).det) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f ω))) := by
  have hlog_cont : ContinuousOn Real.log (Set.Icc m M) := fun x hx ↦
    (Real.continuousAt_log (hm.trans_le hx.1).ne').continuousWithinAt
  have havg := tendsto_avg_eigenvalues_realToeplitzSymbol hmM hf heven hbnd hlog_cont
  refine havg.congr fun n ↦ ?_
  have hpd := posDef_realToeplitzSymbol_of_bounds hm hf hbnd (n := n)
  have hdet : (Matrix.realToeplitzSymbol n f).det = ∏ i : Fin n, hpd.1.eigenvalues i := by
    simpa using hpd.1.det_eq_prod_eigenvalues
  rw [hdet, Real.log_prod fun i _ ↦ (hpd.eigenvalues_pos i).ne']

end Papers.arxiv_2104_06355

end
