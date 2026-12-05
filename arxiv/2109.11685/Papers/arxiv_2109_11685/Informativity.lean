module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azka Muji Burohman, Bart Besselink,
   Jacquelien M. A. Scherpen, M. Kanat Camlibel, "From data to reduced-order models via
   generalized balanced truncation", arXiv:2109.11685, https://arxiv.org/abs/2109.11685.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11685.Defs
public import Papers.arxiv_2109_11685.QMI
import PaperLib.Optimization.Conic.YakubovichSLemma
import Mathlib.Topology.Compactness.Compact

/-!
# Strict Matrix S-Lemma, Data Informativity for GLB, and Balanced Reduced QMI

This module proves the strict matrix S-lemma, the LMI characterization of data informativity for
generalized Lyapunov balancing (GLB), and the QMI characterization of GLB reduced-order models of
Burohman, Besselink, Scherpen, and Camlibel (`arXiv:2109.11685`):

- **Proposition A.1** (`strict_matrix_s_lemma_mp`, `strict_matrix_s_lemma_mpr`): strict matrix
  S-lemma proved directly from Lemma 1, Lemma A.4, unit-sphere compactness, and the homogeneous
  Yakubovich S-lemma (`Matrix.sLemma_homog_forall_iff`).
- **Theorem 2** (`isInformativeForGLB_iff_lmi`): data informativity for generalized Lyapunov
  balancing holds if and only if `[X_-; U_-]` has full row rank and the controllability and
  observability LMIs (14) and (15) are strictly feasible with `P > 0, α > 0` and `Q > 0, β > 0`.
- **Corollary 1** (`reducedSystemsGLB_eq_qmi`): QMI characterization of the reduced-order model
  set obtained by Petrov-Galerkin projection with a common balancing transformation `T`.
-/

public section

namespace Papers.arxiv_2109_11685

open Matrix
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Private Matrix, Quadratic Form, and Compactness Helpers -/

private theorem isHermitian_of_isSymm {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem isSymm_toBlocks₁₁ {p q : Type*} {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) :
    Ψ.toBlocks₁₁.IsSymm := by
  ext i j; exact congr_fun (congr_fun hΨ (Sum.inl i)) (Sum.inl j)

private theorem isSymm_toBlocks₂₂ {p q : Type*} {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) :
    Ψ.toBlocks₂₂.IsSymm := by
  ext i j; exact congr_fun (congr_fun hΨ (Sum.inr i)) (Sum.inr j)

private theorem toBlocks₂₁_eq_transpose_toBlocks₁₂ {p q : Type*} {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) : Ψ.toBlocks₂₁ = Ψ.toBlocks₁₂ᵀ := by
  ext i j; exact (congr_fun (congr_fun hΨ (Sum.inr i)) (Sum.inl j)).symm

private theorem isUnit_det_of_neg_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : (-A).PosDef) : IsUnit A.det := by
  have hdet : (-A).det ≠ 0 := hA.det_pos.ne'
  rw [Matrix.det_neg] at hdet
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet)

private theorem dotProduct_transpose_mul_mul {p r : Type*} [Fintype p] [Fintype r]
    (S : Matrix p p ℝ) (V : Matrix p r ℝ) (x : r → ℝ) :
    x ⬝ᵥ (Vᵀ * S * V) *ᵥ x = (V *ᵥ x) ⬝ᵥ S *ᵥ (V *ᵥ x) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private theorem posDef_transpose_mul_mul {p r : Type*} [Fintype p] [Fintype r]
    {S : Matrix p p ℝ} (hS : S.PosDef) {V : Matrix p r ℝ} (hV : Function.Injective V.mulVec) :
    (Vᵀ * S * V).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm (by
    change (Vᵀ * S * V)ᵀ = Vᵀ * S * V
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.isHermitian.isSymm.eq, Matrix.mul_assoc]), fun x hx ↦ ?_⟩
  have hVx : V *ᵥ x ≠ 0 := fun h ↦ hx (hV (by rw [h, Matrix.mulVec_zero]))
  simpa [star_trivial, dotProduct_transpose_mul_mul] using
    (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hVx

private theorem posSemidef_transpose_mul_mul {p r : Type*} [Fintype p] [Finite r]
    {S : Matrix p p ℝ} (hS : S.PosSemidef) (V : Matrix p r ℝ) : (Vᵀ * S * V).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same V

private theorem qmiEval_isSymm {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) (Z : Matrix p q ℝ) :
    (qmiEval Ψ Z).IsSymm := by
  rw [qmiEval_def]
  change ((liftCol Z)ᵀ * Ψ * liftCol Z)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΨ.eq,
    Matrix.mul_assoc]

private theorem liftCol_injective {p q : Type*} [Fintype p] [DecidableEq p]
    (Z : Matrix p q ℝ) : Function.Injective (liftCol Z).mulVec := by
  intro x₁ x₂ hEq
  ext i
  have hi := congr_fun hEq (Sum.inl i)
  simpa [liftCol_def, Matrix.mulVec, dotProduct, Matrix.one_apply] using hi

private theorem liftCol_mulVec {p q : Type*} [Fintype p] [DecidableEq p]
    (Z : Matrix p q ℝ) (x : p → ℝ) :
    liftCol Z *ᵥ x = Sum.elim x (Zᵀ *ᵥ x) := by
  ext k
  cases k with
  | inl i => simp [liftCol_def, Matrix.mulVec, dotProduct, Matrix.one_apply]
  | inr j => simp [liftCol_def, Matrix.mulVec, dotProduct]

private theorem inner_toEuclideanLin_eq_dotProduct {p : Type*} [Fintype p] [DecidableEq p]
    (A : Matrix p p ℝ) (x : EuclideanSpace ℝ p) :
    ⟪x, A.toEuclideanLin x⟫ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem norm_sq_euclideanSpace_eq_dotProduct {α : Type*} [Fintype α]
    (u : EuclideanSpace ℝ α) : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

private theorem continuous_quadForm {α : Type*} [Fintype α] (M : Matrix α α ℝ) :
    Continuous fun u : EuclideanSpace ℝ α ↦ u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
  classical
  have heq : (fun u : EuclideanSpace ℝ α ↦ u.ofLp ⬝ᵥ M *ᵥ u.ofLp) =
      fun u ↦ ⟪u, M.toEuclideanLin u⟫ :=
    funext fun u ↦ (inner_toEuclideanLin_eq_dotProduct M u).symm
  rw [heq]
  exact continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional

private theorem exists_pos_mul_norm_sq_le_of_posDef {p : Type*} [Fintype p]
    {A : Matrix p p ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ p, c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  classical
  by_cases hne : Nonempty p
  · let S : Set (EuclideanSpace ℝ p) := Metric.sphere 0 1
    have hSne : S.Nonempty := by
      obtain ⟨i₀⟩ := hne
      let u : EuclideanSpace ℝ p := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
      refine ⟨u, ?_⟩
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [norm_sq_euclideanSpace_eq_dotProduct]
        simp [u, dotProduct, Pi.single_apply]
      rw [Metric.mem_sphere, dist_zero_right]
      nlinarith [norm_nonneg u]
    obtain ⟨u₀, hu₀, hmin⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ p) 1).exists_isMinOn hSne
        (continuous_quadForm A).continuousOn
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro h0
      have h1 : ‖u₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hu₀
      have h2 : u₀ = 0 := by ext i; exact congr_fun h0 i
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    let c : ℝ := u₀.ofLp ⬝ᵥ A *ᵥ u₀.ofLp
    have hc : 0 < c := by
      simpa [c, star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hu₀_ne
    refine ⟨c, hc, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let v : EuclideanSpace ℝ p := ‖x‖⁻¹ • x
      have hvS : v ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hxn.ne']
      have hle : c ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp := hmin hvS
      have hscale : v.ofLp ⬝ᵥ A *ᵥ v.ofLp = (‖x‖ ^ 2)⁻¹ * (x.ofLp ⬝ᵥ A *ᵥ x.ofLp) := by
        change (‖x‖⁻¹ • x.ofLp) ⬝ᵥ A *ᵥ (‖x‖⁻¹ • x.ofLp) = _
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hscale, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hxn)] at hle
      exact hle
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have : IsEmpty p := not_nonempty_iff.mp hne
    simp [Subsingleton.elim x 0]

private theorem mem_interior_qmiSet_of_posDef {q r : Type*}
    [Fintype q] [DecidableEq q] [Fintype r]
    {G : Matrix (q ⊕ r) (q ⊕ r) ℝ} (hG : G.IsSymm)
    {Zbar : Matrix q r ℝ} (hZbar : (qmiEval G Zbar).PosDef) :
    Zbar ∈ interior (qmiSet G) := by
  classical
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_norm_sq_le_of_posDef hZbar
  let B : Matrix q r ℝ := G.toBlocks₁₂ + Zbar * G.toBlocks₂₂
  let δ : ℝ := min 1 (c / (2 * ‖B‖ + ‖G.toBlocks₂₂‖ + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos hc (by positivity))
  refine mem_interior.mpr ⟨Metric.ball Zbar δ, fun Z hZ ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hδ⟩
  rw [Metric.mem_ball, dist_eq_norm] at hZ
  set H : Matrix q r ℝ := Z - Zbar
  have hZeq : Z = Zbar + H := by simp [H]
  have hH_le1 : ‖H‖ ≤ 1 := (hZ.le).trans (min_le_left _ _)
  have hH_le2 : ‖H‖ ≤ c / (2 * ‖B‖ + ‖G.toBlocks₂₂‖ + 1) := (hZ.le).trans (min_le_right _ _)
  have hBT : Bᵀ = G.toBlocks₂₁ + G.toBlocks₂₂ * Zbarᵀ := by
    simp [B, Matrix.transpose_add, Matrix.transpose_mul, (isSymm_toBlocks₂₂ hG).eq,
      toBlocks₂₁_eq_transpose_toBlocks₁₂ hG]
  have hdiff : qmiEval G Z - qmiEval G Zbar = H * Bᵀ + B * Hᵀ + H * G.toBlocks₂₂ * Hᵀ := by
    rw [hZeq, qmiEval_eq_blocks, qmiEval_eq_blocks, hBT]
    simp only [B, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [mem_qmiSet_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm (qmiEval_isSymm hG Z), fun v ↦ ?_⟩
  let x : EuclideanSpace ℝ q := WithLp.toLp 2 v
  have hval : star v ⬝ᵥ qmiEval G Z *ᵥ v =
      x.ofLp ⬝ᵥ qmiEval G Zbar *ᵥ x.ofLp +
        x.ofLp ⬝ᵥ (qmiEval G Z - qmiEval G Zbar) *ᵥ x.ofLp := by
    simp [x, star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  rw [hval, hdiff]
  let y : EuclideanSpace ℝ r := Hᵀ.toEuclideanLin x
  have hy_norm : ‖y‖ ≤ ‖H‖ * ‖x‖ := by
    rw [← Matrix.l2_opNorm_transpose H]
    exact Matrix.norm_toEuclideanLin_le Hᵀ x
  have hterm1 : x.ofLp ⬝ᵥ (H * Bᵀ) *ᵥ x.ofLp = ⟪y, Bᵀ.toEuclideanLin x⟫ := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have h1 : x.ofLp ⬝ᵥ (H * Bᵀ) *ᵥ x.ofLp = (Hᵀ *ᵥ x.ofLp) ⬝ᵥ (Bᵀ *ᵥ x.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hterm2 : x.ofLp ⬝ᵥ (B * Hᵀ) *ᵥ x.ofLp = ⟪y, Bᵀ.toEuclideanLin x⟫ := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have h1 : x.ofLp ⬝ᵥ (B * Hᵀ) *ᵥ x.ofLp = (Bᵀ *ᵥ x.ofLp) ⬝ᵥ (Hᵀ *ᵥ x.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, dotProduct]
    rfl
  have hterm3 : x.ofLp ⬝ᵥ (H * G.toBlocks₂₂ * Hᵀ) *ᵥ x.ofLp =
      ⟪y, G.toBlocks₂₂.toEuclideanLin y⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa [y, Matrix.transpose_transpose] using
      dotProduct_transpose_mul_mul G.toBlocks₂₂ Hᵀ x.ofLp
  have hadd : x.ofLp ⬝ᵥ (H * Bᵀ + B * Hᵀ + H * G.toBlocks₂₂ * Hᵀ) *ᵥ x.ofLp =
      2 * ⟪y, Bᵀ.toEuclideanLin x⟫ + ⟪y, G.toBlocks₂₂.toEuclideanLin y⟫ := by
    simp only [Matrix.add_mulVec, dotProduct_add, hterm1, hterm2, hterm3]; ring
  rw [hadd]
  have hbound1 : -⟪y, Bᵀ.toEuclideanLin x⟫ ≤ ‖B‖ * ‖H‖ * ‖x‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm y (Bᵀ.toEuclideanLin x)
    have hB : ‖Bᵀ.toEuclideanLin x‖ ≤ ‖B‖ * ‖x‖ := by
      rw [← Matrix.l2_opNorm_transpose B]
      exact Matrix.norm_toEuclideanLin_le Bᵀ x
    have hmul : ‖y‖ * ‖Bᵀ.toEuclideanLin x‖ ≤ ‖B‖ * ‖H‖ * ‖x‖ ^ 2 := by
      have h1 : ‖y‖ * ‖Bᵀ.toEuclideanLin x‖ ≤ (‖H‖ * ‖x‖) * (‖B‖ * ‖x‖) :=
        mul_le_mul hy_norm hB (norm_nonneg _) (by positivity)
      linarith [show (‖H‖ * ‖x‖) * (‖B‖ * ‖x‖) = ‖B‖ * ‖H‖ * ‖x‖ ^ 2 by ring]
    linarith [neg_le_abs ⟪y, Bᵀ.toEuclideanLin x⟫]
  have hbound2 : -⟪y, G.toBlocks₂₂.toEuclideanLin y⟫ ≤ ‖G.toBlocks₂₂‖ * ‖H‖ ^ 2 * ‖x‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm y (G.toBlocks₂₂.toEuclideanLin y)
    have hGy := Matrix.norm_toEuclideanLin_le G.toBlocks₂₂ y
    have hy2 : ‖y‖ ^ 2 ≤ ‖H‖ ^ 2 * ‖x‖ ^ 2 := by
      have h1 : ‖y‖ ^ 2 ≤ (‖H‖ * ‖x‖) ^ 2 := by gcongr
      linarith [show (‖H‖ * ‖x‖) ^ 2 = ‖H‖ ^ 2 * ‖x‖ ^ 2 by ring]
    have hmul : ‖y‖ * ‖G.toBlocks₂₂.toEuclideanLin y‖ ≤ ‖G.toBlocks₂₂‖ * ‖y‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hGy (norm_nonneg y)
      linarith [show ‖y‖ * (‖G.toBlocks₂₂‖ * ‖y‖) = ‖G.toBlocks₂₂‖ * ‖y‖ ^ 2 by ring]
    nlinarith [neg_le_abs ⟪y, G.toBlocks₂₂.toEuclideanLin y⟫, norm_nonneg G.toBlocks₂₂]
  have hHsq : ‖H‖ ^ 2 ≤ ‖H‖ := by nlinarith [norm_nonneg H]
  have hsum_coeff : 2 * ‖B‖ * ‖H‖ + ‖G.toBlocks₂₂‖ * ‖H‖ ^ 2 ≤ c := by
    have hpos : (0 : ℝ) < 2 * ‖B‖ + ‖G.toBlocks₂₂‖ + 1 := by positivity
    have h1 : (2 * ‖B‖ + ‖G.toBlocks₂₂‖ + 1) * ‖H‖ ≤ c := (le_div_iff₀' hpos).mp hH_le2
    nlinarith [norm_nonneg G.toBlocks₂₂, norm_nonneg H]
  have hx_low := hlow x
  nlinarith [sq_nonneg ‖x‖]

private theorem leftProjMatrix_eq_fromBlocks {p₁ p₂ q : Type*}
    [Fintype p₁] [Fintype q] [DecidableEq q]
    {M : Matrix (p₁ ⊕ q) (p₁ ⊕ q) ℝ} (hM : M.IsSymm) (W : Matrix p₁ p₂ ℝ) :
    (Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ))ᵀ * M *
        Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ) =
      Matrix.fromBlocks (Wᵀ * M.toBlocks₁₁ * W) (Wᵀ * M.toBlocks₁₂)
        (M.toBlocks₁₂ᵀ * W) M.toBlocks₂₂ := by
  have hM' : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᵀ M.toBlocks₂₂ := by
    rw [← toBlocks₂₁_eq_transpose_toBlocks₁₂ hM, Matrix.fromBlocks_toBlocks]
  conv_lhs => rw [hM']
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

private theorem qmiEval_leftProj {p₁ p₂ q : Type*}
    [Fintype p₁] [DecidableEq p₁] [Fintype p₂] [DecidableEq p₂] [Fintype q] [DecidableEq q]
    (M : Matrix (p₁ ⊕ q) (p₁ ⊕ q) ℝ) (W : Matrix p₁ p₂ ℝ) (Z : Matrix p₁ q ℝ) :
    qmiEval ((Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ))ᵀ * M *
        Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ)) (Wᵀ * Z) =
      Wᵀ * qmiEval M Z * W := by
  have hmul :
      Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ) * liftCol (Wᵀ * Z) = liftCol Z * W := by
    rw [liftCol_def, liftCol_def]
    ext k j
    cases k with
    | inl i =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    | inr l =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.transpose_apply]
  rw [qmiEval_def, qmiEval_def]
  calc
    (liftCol (Wᵀ * Z))ᵀ *
        ((Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ))ᵀ * M *
          Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ)) * liftCol (Wᵀ * Z)
        = (Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ) * liftCol (Wᵀ * Z))ᵀ * M *
            (Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ) * liftCol (Wᵀ * Z)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (liftCol Z * W)ᵀ * M * (liftCol Z * W) := by rw [hmul]
    _ = Wᵀ * ((liftCol Z)ᵀ * M * liftCol Z) * W := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-! ### Proposition A.1: Strict Matrix S-Lemma -/

/-- Proposition A.1, Part `(I)` (`matSlemma_strict`, `root.tex:1683-1710`, citing van Waarde
et al. 2020 Theorem 11): if `qmiSet G` is bounded, there exists a strict Slater point `Zbar` with
`qmiEval G Zbar > 0`, and every `Z ∈ qmiSet G` satisfies `qmiEval F Z > 0`, then there exists
`α ≥ 0` such that `F - α • G > 0`. -/
theorem strict_matrix_s_lemma_mp {q r : Type*}
    [Fintype q] [DecidableEq q] [Nonempty q] [Fintype r] [DecidableEq r] [Nonempty r]
    {F G : Matrix (q ⊕ r) (q ⊕ r) ℝ} (hF : F.IsSymm) (hG : G.IsSymm)
    (hbdd : Bornology.IsBounded (qmiSet G))
    (hSlater : ∃ Zbar : Matrix q r ℝ, (qmiEval G Zbar).PosDef)
    (hImp : ∀ Z : Matrix q r ℝ, (qmiEval G Z).PosSemidef → (qmiEval F Z).PosDef) :
    ∃ α : ℝ, 0 ≤ α ∧ (F - α • G).PosDef := by
  obtain ⟨Zbar, hZbar⟩ := hSlater
  have hint : (interior (qmiSet G)).Nonempty := ⟨Zbar, mem_interior_qmiSet_of_posDef hG hZbar⟩
  obtain ⟨hG22, hGschur⟩ := (qmiSet_bounded_nonemptyInterior_iff hG).mp ⟨hbdd, hint⟩
  have hvec : ∀ z : q ⊕ r → ℝ, z ≠ 0 → 0 ≤ z ⬝ᵥ G *ᵥ z → 0 < z ⬝ᵥ F *ᵥ z := by
    intro z hz_ne hzG
    let x : q → ℝ := fun i ↦ z (Sum.inl i)
    let y : r → ℝ := fun j ↦ z (Sum.inr j)
    have hz_eq : z = Sum.elim x y := by ext (i | j) <;> rfl
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hy_ne : y ≠ 0 := by
        intro hy0
        apply hz_ne; rw [hz_eq, hx0, hy0]; ext (i | j) <;> rfl
      have hquad : z ⬝ᵥ G *ᵥ z = y ⬝ᵥ G.toBlocks₂₂ *ᵥ y := by
        rw [hz_eq, hx0]
        have hG' : G = Matrix.fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂ :=
          (Matrix.fromBlocks_toBlocks G).symm
        conv_lhs => rw [hG']
        simp [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hG22).2 hy_ne
      simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hpos
      linarith
    let W : Matrix q Unit ℝ := Matrix.of fun i _ ↦ x i
    let Z_W : Matrix Unit r ℝ := Matrix.of fun _ j ↦ y j
    have hW_inj : Function.Injective W.mulVec := by
      intro u₁ u₂ hEq
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx_ne
      have hiEq : x i * u₁ () = x i * u₂ () := by
        simpa [W, Matrix.mulVec, dotProduct] using congr_fun hEq i
      ext ⟨⟩
      exact mul_left_cancel₀ hi hiEq
    let E : Matrix (q ⊕ r) (Unit ⊕ r) ℝ := Matrix.fromBlocks W 0 0 (1 : Matrix r r ℝ)
    let GW : Matrix (Unit ⊕ r) (Unit ⊕ r) ℝ :=
      Matrix.fromBlocks (Wᵀ * G.toBlocks₁₁ * W) (Wᵀ * G.toBlocks₁₂)
        (G.toBlocks₁₂ᵀ * W) G.toBlocks₂₂
    have hGW_eq : GW = Eᵀ * G * E := (leftProjMatrix_eq_fromBlocks hG W).symm
    have hGW_symm : GW.IsSymm := by
      rw [hGW_eq]
      change (Eᵀ * G * E)ᵀ = Eᵀ * G * E
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hG.eq,
        Matrix.mul_assoc]
    have hZW_mem : Z_W ∈ qmiSet GW := by
      rw [mem_qmiSet_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_of_isSymm (qmiEval_isSymm hGW_symm Z_W), fun u ↦ ?_⟩
      let t : ℝ := u ()
      have hElift : E *ᵥ (liftCol Z_W *ᵥ u) = t • z := by
        rw [liftCol_mulVec]
        ext k
        cases k with
        | inl i =>
          simp [E, W, t, x, Matrix.mulVec, dotProduct, mul_comm]
        | inr j =>
          simp [E, Z_W, t, y, Matrix.mulVec, dotProduct, Matrix.one_apply, mul_comm]
      have hquad : star u ⬝ᵥ qmiEval GW Z_W *ᵥ u = t ^ 2 * (z ⬝ᵥ G *ᵥ z) := by
        rw [star_trivial, qmiEval_def, dotProduct_transpose_mul_mul, hGW_eq,
          dotProduct_transpose_mul_mul, hElift, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hquad]
      exact mul_nonneg (sq_nonneg t) hzG
    obtain ⟨Z, hWZ, hZG⟩ := exists_qmi_lift_left hG hG22 hGschur hW_inj hZW_mem
    have hZT : Zᵀ *ᵥ x = y := by
      ext j
      have hj := congr_fun (congr_fun hWZ ()) j
      simpa [W, Z_W, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        mul_comm] using hj
    have hlift_eq : liftCol Z *ᵥ x = z := by rw [liftCol_mulVec, hZT, hz_eq]
    have hFZ : (qmiEval F Z).PosDef := hImp Z (mem_qmiSet_iff.mp hZG)
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hFZ).2 hx_ne
    rw [star_trivial, qmiEval_def, dotProduct_transpose_mul_mul, hlift_eq] at hpos
    exact hpos
  obtain ⟨i₀⟩ := ‹Nonempty q›
  let e : q → ℝ := Pi.single i₀ (1 : ℝ)
  have he_ne : e ≠ 0 := fun h0 ↦ by simpa [e] using congr_fun h0 i₀
  let z₀ : q ⊕ r → ℝ := liftCol Zbar *ᵥ e
  have hz₀_G : 0 < z₀ ⬝ᵥ G *ᵥ z₀ := by
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hZbar).2 he_ne
    simpa [z₀, star_trivial, qmiEval_def, dotProduct_transpose_mul_mul] using hpos
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hz₀_G
    exact lt_irrefl 0 hz₀_G
  let K : Set (EuclideanSpace ℝ (q ⊕ r)) :=
    Metric.sphere (0 : EuclideanSpace ℝ (q ⊕ r)) 1 ∩ {u | 0 ≤ u.ofLp ⬝ᵥ G *ᵥ u.ofLp}
  have hK_closed : IsClosed K :=
    Metric.isClosed_sphere.inter (isClosed_le continuous_const (continuous_quadForm G))
  have hK_compact : IsCompact K :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (q ⊕ r)) 1).of_isClosed_subset hK_closed
      Set.inter_subset_left
  have hK_ne : K.Nonempty := by
    let v₀ : EuclideanSpace ℝ (q ⊕ r) := WithLp.toLp 2 z₀
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hz₀_ne (congrArg WithLp.ofLp h0)
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    let u₀ : EuclideanSpace ℝ (q ⊕ r) := ‖v₀‖⁻¹ • v₀
    refine ⟨u₀, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hv₀_pos.ne']
    · change 0 ≤ (‖v₀‖⁻¹ • z₀) ⬝ᵥ G *ᵥ (‖v₀‖⁻¹ • z₀)
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      positivity
  obtain ⟨u_min, hu_min, hmin⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_quadForm F).continuousOn
  have hu_min_ne : u_min.ofLp ≠ 0 := by
    intro h0
    have h1 : ‖u_min‖ = 1 := by simpa [Metric.mem_sphere] using hu_min.1
    have h2 : u_min = 0 := by ext k; exact congr_fun h0 k
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  let ε : ℝ := u_min.ofLp ⬝ᵥ F *ᵥ u_min.ofLp
  have hε : 0 < ε := hvec u_min.ofLp hu_min_ne hu_min.2
  let A : Matrix (q ⊕ r) (q ⊕ r) ℝ := -(F - (ε / 2) • (1 : Matrix (q ⊕ r) (q ⊕ r) ℝ))
  let B : Matrix (q ⊕ r) (q ⊕ r) ℝ := -G
  have hA_symm : A.IsSymm := (hF.sub (Matrix.isSymm_one.smul (ε / 2))).neg
  have hB_symm : B.IsSymm := hG.neg
  have hSlaterB : ∃ x₀ : q ⊕ r → ℝ, x₀ ⬝ᵥ B *ᵥ x₀ < 0 :=
    ⟨z₀, by simp only [B, Matrix.neg_mulVec, dotProduct_neg]; linarith⟩
  have himp_AB : ∀ z : q ⊕ r → ℝ, z ⬝ᵥ B *ᵥ z ≤ 0 → z ⬝ᵥ A *ᵥ z ≤ 0 := by
    intro z hzB
    have hzG : 0 ≤ z ⬝ᵥ G *ᵥ z := by
      simp only [B, Matrix.neg_mulVec, dotProduct_neg] at hzB; linarith
    suffices h : (ε / 2) * (z ⬝ᵥ z) ≤ z ⬝ᵥ F *ᵥ z by
      simp only [A, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_neg, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linarith
    by_cases hz : z = 0
    · subst hz; simp
    · let v : EuclideanSpace ℝ (q ⊕ r) := WithLp.toLp 2 z
      have hv_ne : v ≠ 0 := fun h0 ↦ hz (congrArg WithLp.ofLp h0)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let u : EuclideanSpace ℝ (q ⊕ r) := ‖v‖⁻¹ • v
      have huK : u ∈ K := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hv_pos.ne']
        · change 0 ≤ (‖v‖⁻¹ • z) ⬝ᵥ G *ᵥ (‖v‖⁻¹ • z)
          simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          positivity
      have hle : ε ≤ u.ofLp ⬝ᵥ F *ᵥ u.ofLp := hmin huK
      have hscale : u.ofLp ⬝ᵥ F *ᵥ u.ofLp = (‖v‖ ^ 2)⁻¹ * (z ⬝ᵥ F *ᵥ z) := by
        change (‖v‖⁻¹ • z) ⬝ᵥ F *ᵥ (‖v‖⁻¹ • z) = _
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hscale, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hv_pos)] at hle
      have hnorm : ‖v‖ ^ 2 = z ⬝ᵥ z := norm_sq_euclideanSpace_eq_dotProduct v
      rw [hnorm] at hle
      have hzz : 0 ≤ z ⬝ᵥ z := by rw [← hnorm]; positivity
      nlinarith
  obtain ⟨α, hα, hα_le⟩ := (Matrix.sLemma_homog_forall_iff hA_symm hB_symm hSlaterB).mp himp_AB
  refine ⟨α, hα, ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm (hF.sub (hG.smul α)), fun z hz ↦ ?_⟩
  have h1 := hα_le z
  simp only [A, B, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_neg, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
  have hzz : 0 < z ⬝ᵥ z := lt_of_le_of_ne
    (by simpa [star_trivial] using dotProduct_self_star_nonneg z)
    (fun h ↦ hz (dotProduct_self_eq_zero.mp h.symm))
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  nlinarith

/-- Proposition A.1, Part `(II)` (`matSlemma_strict`, `root.tex:1683-1710`): if there exists
`α ≥ 0` with `F - α • G > 0`, then `qmiEval F Z > 0` for every `Z` with `qmiEval G Z ≥ 0`. -/
theorem strict_matrix_s_lemma_mpr {q r : Type*}
    [Fintype q] [DecidableEq q] [Fintype r]
    {F G : Matrix (q ⊕ r) (q ⊕ r) ℝ}
    (h : ∃ α : ℝ, 0 ≤ α ∧ (F - α • G).PosDef) :
    ∀ Z : Matrix q r ℝ, (qmiEval G Z).PosSemidef → (qmiEval F Z).PosDef := by
  obtain ⟨α, hα, hpd⟩ := h
  intro Z hGZ
  have hdiff : (qmiEval (F - α • G) Z).PosDef := by
    rw [qmiEval_def]
    exact posDef_transpose_mul_mul hpd (liftCol_injective Z)
  have hsplit : qmiEval F Z = qmiEval (F - α • G) Z + α • qmiEval G Z := by
    simp only [qmiEval_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  rw [hsplit]
  exact hdiff.add_posSemidef (hGZ.smul hα)

/-! ### Theorem 2: LMI Characterization of Data Informativity for GLB -/

private theorem nonpos_of_forall_quad_pos {a b c : ℝ}
    (h : ∀ t : ℝ, 0 < -a * t ^ 2 + b * t + c) : a ≤ 0 := by
  by_contra! ha
  let t : ℝ := max 1 (|c| / a + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht2 : |c| / a + 1 ≤ t := le_max_right _ _
  have hpos := h t
  have hneg := h (-t)
  have hsum : 0 < -a * t ^ 2 + c := by linarith [show (-t) ^ 2 = t ^ 2 by ring]
  have hmul : |c| + a ≤ a * t := by
    have hdiv : (|c| + a) / a ≤ t := by
      rwa [add_div, div_self ha.ne']
    linarith [(div_le_iff₀ ha).mp hdiv]
  have ht_sq : t ≤ t ^ 2 := by nlinarith
  have hle : |c| + a ≤ a * t ^ 2 := le_trans hmul (mul_le_mul_of_nonneg_left ht_sq ha.le)
  linarith [le_abs_self c]

private theorem stackRows_one_zero_injective (n p : Type*) [Fintype n] [DecidableEq n] :
    Function.Injective (stackRows (1 : Matrix n n ℝ) (0 : Matrix p n ℝ)).mulVec := by
  intro x₁ x₂ hEq
  ext i
  simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using congr_fun hEq (Sum.inl i)

private theorem transpose_stackRows_one_zero_mul_fromBlocks {a b c d : Type*}
    [Fintype a] [DecidableEq a] [Fintype b]
    (X₁₁ : Matrix a c ℝ) (X₁₂ : Matrix a d ℝ) (X₂₁ : Matrix b c ℝ) (X₂₂ : Matrix b d ℝ) :
    (stackRows (1 : Matrix a a ℝ) (0 : Matrix b a ℝ))ᵀ * Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂ =
      stackCols X₁₁ X₁₂ := by
  ext i j
  cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private theorem qmiEval_lyapBlock {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k]
    (P : Matrix n n ℝ) (A : Matrix n n ℝ) (B : Matrix n k ℝ) :
    qmiEval (Matrix.fromBlocks P 0 0 (Matrix.fromBlocks (-P) 0 0 (-(1 : Matrix k k ℝ))))
        (stackCols A B) =
      P - A * P * Aᵀ - B * Bᵀ := by
  rw [qmiEval_eq_blocks]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul,
    add_zero]
  have hprod :
      stackCols A B * Matrix.fromBlocks (-P) 0 0 (-(1 : Matrix k k ℝ)) * (stackCols A B)ᵀ =
        -(A * P * Aᵀ) - B * Bᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_stackCols, stackCols_apply_inl,
      stackCols_apply_inr, stackRows_apply_inl, stackRows_apply_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add, Matrix.sub_apply, Matrix.transpose_apply, mul_neg,
      Finset.sum_neg_distrib, neg_mul, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  rw [hprod]
  abel

private theorem pos_of_nonneg_of_lyapBlock_sub_smul_posDef {n k : Type*}
    [Finite n] [Nonempty n] [Finite k] [DecidableEq k]
    {P : Matrix n n ℝ} (hP : P.PosDef) {M : Matrix (n ⊕ (n ⊕ k)) (n ⊕ (n ⊕ k)) ℝ}
    {α : ℝ} (hα : 0 ≤ α)
    (hpd : (Matrix.fromBlocks P 0 0 (Matrix.fromBlocks (-P) 0 0 (-(1 : Matrix k k ℝ))) -
      α • M).PosDef) :
    0 < α := by
  classical
  have := Fintype.ofFinite n
  have := Fintype.ofFinite k
  refine lt_of_le_of_ne hα (fun h0 ↦ ?_)
  subst h0
  rw [zero_smul, sub_zero] at hpd
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e : n → ℝ := Pi.single i₀ (1 : ℝ)
  have he_ne : e ≠ 0 := fun h ↦ by simpa [e] using congr_fun h i₀
  let v : n ⊕ (n ⊕ k) → ℝ := Sum.elim 0 (Sum.elim e 0)
  have hv_ne : v ≠ 0 := fun h ↦ he_ne (by ext i; simpa [v] using congr_fun h (Sum.inr (Sum.inl i)))
  have hv_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv_ne
  have he_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 he_ne
  have hval : star v ⬝ᵥ
      Matrix.fromBlocks P 0 0 (Matrix.fromBlocks (-P) 0 0 (-(1 : Matrix k k ℝ))) *ᵥ v =
      -(star e ⬝ᵥ P *ᵥ e) := by
    simp [v, star_trivial, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim,
      Matrix.neg_mulVec, dotProduct_neg]
  rw [hval] at hv_pos
  linarith

private theorem leftProj_bounded_and_slater {p₁ p₂ q : Type*}
    [Fintype p₁] [Fintype p₂] [DecidableEq p₂] [Nonempty p₂]
    [Fintype q] [DecidableEq q] [Nonempty q]
    {M : Matrix (p₁ ⊕ q) (p₁ ⊕ q) ℝ} (hM : M.IsSymm)
    (hM22 : (-M.toBlocks₂₂).PosDef) (hMS : (schurCompl₂₂ M).PosDef)
    {W : Matrix p₁ p₂ ℝ} (hW : Function.Injective W.mulVec) :
    let MW := (Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ))ᵀ * M *
      Matrix.fromBlocks W 0 0 (1 : Matrix q q ℝ)
    MW.IsSymm ∧ Bornology.IsBounded (qmiSet MW) ∧
      ∃ Zbar : Matrix p₂ q ℝ, (qmiEval MW Zbar).PosDef := by
  classical
  intro MW
  have hMW_symm : MW.IsSymm := by
    change MWᵀ = MW
    simp only [MW, Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]
  have hMW_blk : MW = Matrix.fromBlocks (Wᵀ * M.toBlocks₁₁ * W) (Wᵀ * M.toBlocks₁₂)
      (M.toBlocks₁₂ᵀ * W) M.toBlocks₂₂ := leftProjMatrix_eq_fromBlocks hM W
  have hMW22 : (-MW.toBlocks₂₂).PosDef := by
    rw [hMW_blk, Matrix.toBlocks_fromBlocks₂₂]; exact hM22
  have hMWschur : (schurCompl₂₂ MW).PosDef := by
    have heq : schurCompl₂₂ MW = Wᵀ * schurCompl₂₂ M * W := by
      rw [schurCompl₂₂_def, schurCompl₂₂_def, hMW_blk, Matrix.toBlocks_fromBlocks₁₁,
        Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂]
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [heq]
    exact posDef_transpose_mul_mul hMS hW
  have hbdd : Bornology.IsBounded (qmiSet MW) :=
    ((qmiSet_bounded_nonemptyInterior_iff hMW_symm).mpr ⟨hMW22, hMWschur⟩).1
  have hM22u : IsUnit M.toBlocks₂₂.det := isUnit_det_of_neg_posDef hM22
  let Z₀ : Matrix p₁ q ℝ := -M.toBlocks₁₂ * M.toBlocks₂₂⁻¹
  have hZ₀ : (qmiEval M Z₀).PosDef := by
    rw [qmiEval_complete_square hM hM22u Z₀]
    simpa [Z₀, neg_mul] using hMS
  refine ⟨hMW_symm, hbdd, Wᵀ * Z₀, ?_⟩
  rw [qmiEval_leftProj M W Z₀]
  exact posDef_transpose_mul_mul hZ₀ hW

/-- Theorem 2 (`thm:inf_bal`, `root.tex:743-782`, App. D `root.tex:1713-1803`): under Blanket
Assumption 1 and the generalized Slater condition, the data `(U_-, X, Y_-)` are informative for
generalized Lyapunov balancing if and only if `[X_-; U_-]` has full row rank and the
controllability and observability LMIs (14) and (15) admit solutions `P > 0, α > 0` and
`Q > 0, β > 0`. -/
theorem isInformativeForGLB_iff_lmi {n m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm) :
    IsInformativeForGLB d nm ↔
      HasFullRowRank d.XUminus ∧
      (∃ (P : Matrix n n ℝ) (α : ℝ),
        P.PosDef ∧ 0 < α ∧ (ctrbLMIMatrix P α (ctrbDataMatrix (dataMatrix d nm))).PosDef) ∧
      (∃ (Q : Matrix n n ℝ) (β : ℝ),
        Q.PosDef ∧ 0 < β ∧ (obsvLMIMatrix Q β (obsvDataMatrix (dataMatrix d nm))).PosDef) := by
  let N := dataMatrix d nm
  let NC := ctrbDataMatrix N
  let NO := obsvDataMatrix N
  let W_C : Matrix (n ⊕ p) n ℝ := stackRows (1 : Matrix n n ℝ) (0 : Matrix p n ℝ)
  let W_O : Matrix (n ⊕ m) n ℝ := stackRows (1 : Matrix n n ℝ) (0 : Matrix m n ℝ)
  have hNsymm : N.IsSymm := dataMatrix_isSymm d nm
  have hWC_inj : Function.Injective W_C.mulVec := stackRows_one_zero_injective n p
  have hWO_inj : Function.Injective W_O.mulVec := stackRows_one_zero_injective n m
  have hNC_eq : NC =
      (Matrix.fromBlocks W_C 0 0 (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ))ᵀ * N *
        Matrix.fromBlocks W_C 0 0 (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) := by
    simp only [NC, ctrbDataMatrix_def, ctrbSelectMatrix_def, W_C]
  have hNO_eq : NO =
      (Matrix.fromBlocks W_O 0 0 (1 : Matrix (n ⊕ p) (n ⊕ p) ℝ))ᵀ * qmiDualMatrix N *
        Matrix.fromBlocks W_O 0 0 (1 : Matrix (n ⊕ p) (n ⊕ p) ℝ) := by
    simp only [NO, obsvDataMatrix_def, obsvSelectMatrix_def, W_O]
  constructor
  · intro hInf
    obtain ⟨P, Q, hPQ⟩ := (isInformativeForGLB_iff d nm).mp hInf
    obtain ⟨Sbar, hSbar⟩ := (hasGeneralizedSlater_iff d nm).mp hS
    let sys₀ : DiscreteLTI n m p := DiscreteLTI.ofSystemMatrix Sbar
    have hsys₀ : sys₀ ∈ explainingSystems d nm := by
      rw [mem_explainingSystems_iff_qmi, DiscreteLTI.systemMatrix_ofSystemMatrix, mem_qmiSet_iff]
      exact hSbar.posSemidef
    have hP_pd : P.PosDef := ((DiscreteLTI.isGenCtrbGramian_iff _ _).mp (hPQ sys₀ hsys₀).1).1
    have hQ_pd : Q.PosDef := ((DiscreteLTI.isGenObsvGramian_iff _ _).mp (hPQ sys₀ hsys₀).2).1
    have hrow : HasFullRowRank d.XUminus := by
      rw [hasFullRowRank_iff_transpose_injective]
      intro v₁ v₂ hEq
      have hker : d.XUminusᵀ *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
      set v := v₁ - v₂
      let ξ : n → ℝ := fun i ↦ v (Sum.inl i)
      let η : m → ℝ := fun j ↦ v (Sum.inr j)
      obtain ⟨i₀⟩ := ‹Nonempty n›
      let ζ : n → ℝ := Pi.single i₀ (1 : ℝ)
      have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simpa [ζ] using congr_fun h0 i₀
      have hζ_dot : ζ ⬝ᵥ ζ = 1 := by simp [ζ, dotProduct, Pi.single_apply]
      have hmem : ∀ t : ℝ,
          (⟨sys₀.A + t • Matrix.vecMulVec ζ ξ, sys₀.B + t • Matrix.vecMulVec ζ η,
            sys₀.C, sys₀.D⟩ : DiscreteLTI n m p) ∈ explainingSystems d nm := by
        intro t
        let sys_t : DiscreteLTI n m p :=
          ⟨sys₀.A + t • Matrix.vecMulVec ζ ξ, sys₀.B + t • Matrix.vecMulVec ζ η, sys₀.C, sys₀.D⟩
        rw [mem_explainingSystems_iff]
        have hmul_eq : sys_t.systemMatrix * d.XUminus = sys₀.systemMatrix * d.XUminus := by
          ext k l
          cases k with
          | inl i =>
            have hkl : (d.XUminusᵀ *ᵥ v) l = 0 := congr_fun hker l
            simp only [DataTrajectory.XUminus_def, Matrix.mulVec, dotProduct,
              Matrix.transpose_apply, Fintype.sum_sum_type, stackRows_apply_inl,
              stackRows_apply_inr] at hkl
            have hsum :
                (∑ j : n, t * (ζ i * ξ j) * d.Xminus j l) +
                  (∑ j : m, t * (ζ i * η j) * d.Uminus j l) = 0 := by
              have h1 : (∑ j : n, t * (ζ i * ξ j) * d.Xminus j l) +
                  (∑ j : m, t * (ζ i * η j) * d.Uminus j l) =
                  t * ζ i * ((∑ j : n, d.Xminus j l * ξ j) + ∑ j : m, d.Uminus j l * η j) := by
                rw [mul_add, Finset.mul_sum, Finset.mul_sum]
                congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [h1, show (∑ j : n, d.Xminus j l * ξ j) + ∑ j : m, d.Uminus j l * η j = 0 from
                hkl, mul_zero]
            simp only [sys_t, DiscreteLTI.systemMatrix_def, DataTrajectory.XUminus_def,
              Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, stackRows_apply_inl, stackRows_apply_inr,
              Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
              add_mul, Finset.sum_add_distrib]
            linarith
          | inr i =>
            simp [sys_t, DiscreteLTI.systemMatrix_def, DataTrajectory.XUminus_def, Matrix.mul_apply,
              Fintype.sum_sum_type]
        rw [hmul_eq]
        exact (mem_explainingSystems_iff d nm sys₀).mp hsys₀
      let a₀ : n → ℝ := sys₀.Aᵀ *ᵥ ζ
      let b₀ : m → ℝ := sys₀.Bᵀ *ᵥ ζ
      have hquad : ∀ t : ℝ,
          0 < -(ξ ⬝ᵥ P *ᵥ ξ + η ⬝ᵥ η) * t ^ 2 +
            (-2 * (a₀ ⬝ᵥ P *ᵥ ξ + b₀ ⬝ᵥ η)) * t +
            (ζ ⬝ᵥ P *ᵥ ζ - a₀ ⬝ᵥ P *ᵥ a₀ - b₀ ⬝ᵥ b₀) := by
        intro t
        have hpd := ((DiscreteLTI.isGenCtrbGramian_iff _ _).mp (hPQ _ (hmem t)).1).2
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hζ_ne
        have hAt : (sys₀.A + t • Matrix.vecMulVec ζ ξ)ᵀ *ᵥ ζ = a₀ + t • ξ := by
          ext j
          simp only [a₀, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec,
            Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          congr 1
          have hv : (Matrix.vecMulVec ζ ξ)ᵀ *ᵥ ζ = ξ := by
            ext k
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vecMulVec_apply]
            calc
              ∑ i : n, ζ i * ξ k * ζ i = (∑ i : n, ζ i * ζ i) * ξ k := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = ξ k := by rw [show ∑ i : n, ζ i * ζ i = 1 from hζ_dot, one_mul]
          rw [hv]
        have hBt : (sys₀.B + t • Matrix.vecMulVec ζ η)ᵀ *ᵥ ζ = b₀ + t • η := by
          ext j
          simp only [b₀, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec,
            Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          congr 1
          have hv : (Matrix.vecMulVec ζ η)ᵀ *ᵥ ζ = η := by
            ext k
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vecMulVec_apply]
            calc
              ∑ i : n, ζ i * η k * ζ i = (∑ i : n, ζ i * ζ i) * η k := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = η k := by rw [show ∑ i : n, ζ i * ζ i = 1 from hζ_dot, one_mul]
          rw [hv]
        have h1 : ζ ⬝ᵥ ((sys₀.A + t • Matrix.vecMulVec ζ ξ) * P *
            (sys₀.A + t • Matrix.vecMulVec ζ ξ)ᵀ) *ᵥ ζ =
            (a₀ + t • ξ) ⬝ᵥ P *ᵥ (a₀ + t • ξ) := by
          have h := dotProduct_transpose_mul_mul P (sys₀.A + t • Matrix.vecMulVec ζ ξ)ᵀ ζ
          rw [Matrix.transpose_transpose, hAt] at h
          exact h
        have h2 : ζ ⬝ᵥ ((sys₀.B + t • Matrix.vecMulVec ζ η) *
            (sys₀.B + t • Matrix.vecMulVec ζ η)ᵀ) *ᵥ ζ =
            (b₀ + t • η) ⬝ᵥ (b₀ + t • η) := by
          have h := dotProduct_transpose_mul_mul (1 : Matrix m m ℝ)
            (sys₀.B + t • Matrix.vecMulVec ζ η)ᵀ ζ
          rw [Matrix.transpose_transpose, Matrix.mul_one, Matrix.one_mulVec, hBt] at h
          exact h
        have hsymm : ξ ⬝ᵥ P *ᵥ a₀ = a₀ ⬝ᵥ P *ᵥ ξ := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_pd.isHermitian.isSymm.eq,
            dotProduct_comm]
        simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hpos
        rw [h1, h2] at hpos
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul] at hpos
        rw [hsymm, dotProduct_comm η b₀] at hpos
        linarith
      have hle : ξ ⬝ᵥ P *ᵥ ξ + η ⬝ᵥ η ≤ 0 := nonpos_of_forall_quad_pos hquad
      have hξP : 0 ≤ ξ ⬝ᵥ P *ᵥ ξ := by
        simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP_pd.posSemidef).2 ξ
      have hηη : 0 ≤ η ⬝ᵥ η := by simpa [star_trivial] using dotProduct_self_star_nonneg η
      have hξ0 : ξ = 0 := by
        by_contra hne
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hP_pd).2 hne
        simp only [star_trivial] at hpos
        linarith
      have hη0 : η = 0 := dotProduct_self_eq_zero.mp (by linarith)
      apply sub_eq_zero.mp
      ext k
      cases k with
      | inl i => exact congr_fun hξ0 i
      | inr j => exact congr_fun hη0 j
    obtain ⟨hN22, hNschur, _⟩ :=
      dataMatrix_posDef_schur_and_neg_block₂₂_of_slater_fullRowRank hL d nm hnm hS hrow
    refine ⟨hrow, ?_, ?_⟩
    · let F_C : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
        Matrix.fromBlocks P 0 0 (Matrix.fromBlocks (-P) 0 0 (-(1 : Matrix m m ℝ)))
      have hFC_symm : F_C.IsSymm := by
        change F_Cᵀ = F_C
        simp [F_C, Matrix.fromBlocks_transpose, hP_pd.isHermitian.isSymm.eq]
      obtain ⟨hNC_symm, hNC_bdd, hNC_slater⟩ :=
        leftProj_bounded_and_slater hNsymm hN22 hNschur hWC_inj
      rw [← hNC_eq] at hNC_symm hNC_bdd hNC_slater
      have hImp_C : ∀ Z_C : Matrix n (n ⊕ m) ℝ,
          (qmiEval NC Z_C).PosSemidef → (qmiEval F_C Z_C).PosDef := by
        intro Z_C hZC
        have hZC_mem : Z_C ∈ qmiSet (Matrix.fromBlocks (W_Cᵀ * N.toBlocks₁₁ * W_C)
            (W_Cᵀ * N.toBlocks₁₂) (N.toBlocks₁₂ᵀ * W_C) N.toBlocks₂₂) := by
          rwa [← leftProjMatrix_eq_fromBlocks hNsymm W_C, ← hNC_eq, mem_qmiSet_iff]
        obtain ⟨Z, hWZ, hZN⟩ := exists_qmi_lift_left hNsymm hN22 hNschur hWC_inj hZC_mem
        let sys : DiscreteLTI n m p := DiscreteLTI.ofSystemMatrix Z
        have hsys : sys ∈ explainingSystems d nm := by
          rwa [mem_explainingSystems_iff_qmi, DiscreteLTI.systemMatrix_ofSystemMatrix]
        have hAB : stackCols sys.A sys.B = Z_C := by
          rw [← hWZ, ← DiscreteLTI.systemMatrix_ofSystemMatrix Z, DiscreteLTI.systemMatrix_def]
          exact (transpose_stackRows_one_zero_mul_fromBlocks sys.A sys.B sys.C sys.D).symm
        rw [← hAB, qmiEval_lyapBlock]
        exact ((DiscreteLTI.isGenCtrbGramian_iff _ _).mp (hPQ sys hsys).1).2
      obtain ⟨α, hα, hLMI⟩ :=
        strict_matrix_s_lemma_mp hFC_symm hNC_symm hNC_bdd hNC_slater hImp_C
      refine ⟨P, α, hP_pd, pos_of_nonneg_of_lyapBlock_sub_smul_posDef hP_pd hα hLMI, ?_⟩
      rwa [ctrbLMIMatrix_def]
    · let Ndual := qmiDualMatrix N
      have hNd_symm : Ndual.IsSymm := qmiDualMatrix_isSymm hNsymm hN22 hNschur
      have hNd_22 : (-Ndual.toBlocks₂₂).PosDef :=
        qmiDualMatrix_neg_toBlocks₂₂_posDef hNsymm hN22 hNschur
      have hNd_schur : (schurCompl₂₂ Ndual).PosDef :=
        qmiDualMatrix_schurCompl₂₂_posDef hNsymm hN22 hNschur
      have hDual : qmiSet N = qmiDualSet N := qmiSet_eq_dual hNsymm hN22 hNschur
      let F_O : Matrix (n ⊕ (n ⊕ p)) (n ⊕ (n ⊕ p)) ℝ :=
        Matrix.fromBlocks Q 0 0 (Matrix.fromBlocks (-Q) 0 0 (-(1 : Matrix p p ℝ)))
      have hFO_symm : F_O.IsSymm := by
        change F_Oᵀ = F_O
        simp [F_O, Matrix.fromBlocks_transpose, hQ_pd.isHermitian.isSymm.eq]
      obtain ⟨hNO_symm, hNO_bdd, hNO_slater⟩ :=
        leftProj_bounded_and_slater hNd_symm hNd_22 hNd_schur hWO_inj
      rw [← hNO_eq] at hNO_symm hNO_bdd hNO_slater
      have hImp_O : ∀ Z_O : Matrix n (n ⊕ p) ℝ,
          (qmiEval NO Z_O).PosSemidef → (qmiEval F_O Z_O).PosDef := by
        intro Z_O hZO
        have hZO_mem : Z_O ∈ qmiSet (Matrix.fromBlocks (W_Oᵀ * Ndual.toBlocks₁₁ * W_O)
            (W_Oᵀ * Ndual.toBlocks₁₂) (Ndual.toBlocks₁₂ᵀ * W_O) Ndual.toBlocks₂₂) := by
          rwa [← leftProjMatrix_eq_fromBlocks hNd_symm W_O, ← hNO_eq, mem_qmiSet_iff]
        obtain ⟨Z', hWZ', hZ'N⟩ := exists_qmi_lift_left hNd_symm hNd_22 hNd_schur hWO_inj hZO_mem
        let sys : DiscreteLTI n m p := DiscreteLTI.ofSystemMatrix Z'ᵀ
        have hsys : sys ∈ explainingSystems d nm := by
          rw [mem_explainingSystems_iff_qmi, DiscreteLTI.systemMatrix_ofSystemMatrix, hDual,
            mem_qmiDualSet_iff, Matrix.transpose_transpose]
          exact mem_qmiSet_iff.mp hZ'N
        have hAC : stackCols sys.Aᵀ sys.Cᵀ = Z_O := by
          have htr : sys.systemMatrixᵀ = Matrix.fromBlocks sys.Aᵀ sys.Cᵀ sys.Bᵀ sys.Dᵀ := by
            rw [DiscreteLTI.systemMatrix_def, Matrix.fromBlocks_transpose]
          rw [← hWZ', ← Matrix.transpose_transpose Z',
            ← DiscreteLTI.systemMatrix_ofSystemMatrix Z'ᵀ, htr]
          exact (transpose_stackRows_one_zero_mul_fromBlocks sys.Aᵀ sys.Cᵀ sys.Bᵀ sys.Dᵀ).symm
        rw [← hAC, qmiEval_lyapBlock, Matrix.transpose_transpose, Matrix.transpose_transpose]
        exact ((DiscreteLTI.isGenObsvGramian_iff _ _).mp (hPQ sys hsys).2).2
      obtain ⟨β, hβ, hLMI⟩ :=
        strict_matrix_s_lemma_mp hFO_symm hNO_symm hNO_bdd hNO_slater hImp_O
      refine ⟨Q, β, hQ_pd, pos_of_nonneg_of_lyapBlock_sub_smul_posDef hQ_pd hβ hLMI, ?_⟩
      rwa [obsvLMIMatrix_def]
  · rintro ⟨hrow, ⟨P, α, hP_pd, hα, hLMI_C⟩, ⟨Q, β, hQ_pd, hβ, hLMI_O⟩⟩
    obtain ⟨hN22, hNschur, _⟩ :=
      dataMatrix_posDef_schur_and_neg_block₂₂_of_slater_fullRowRank hL d nm hnm hS hrow
    have hDual : qmiSet N = qmiDualSet N := qmiSet_eq_dual hNsymm hN22 hNschur
    rw [isInformativeForGLB_iff]
    refine ⟨P, Q, fun sys hsys ↦ ?_⟩
    have hZN : sys.systemMatrix ∈ qmiSet N := (mem_explainingSystems_iff_qmi d nm sys).mp hsys
    constructor
    · rw [DiscreteLTI.isGenCtrbGramian_iff]
      refine ⟨hP_pd, ?_⟩
      have hAB : W_Cᵀ * sys.systemMatrix = stackCols sys.A sys.B := by
        rw [DiscreteLTI.systemMatrix_def]
        exact transpose_stackRows_one_zero_mul_fromBlocks sys.A sys.B sys.C sys.D
      have hNC_psd : (qmiEval NC (stackCols sys.A sys.B)).PosSemidef := by
        rw [← hAB, hNC_eq, qmiEval_leftProj]
        exact posSemidef_transpose_mul_mul (mem_qmiSet_iff.mp hZN) W_C
      rw [ctrbLMIMatrix_def] at hLMI_C
      have hpd := strict_matrix_s_lemma_mpr ⟨α, hα.le, hLMI_C⟩ (stackCols sys.A sys.B) hNC_psd
      rwa [qmiEval_lyapBlock] at hpd
    · rw [DiscreteLTI.isGenObsvGramian_iff]
      refine ⟨hQ_pd, ?_⟩
      have hZNd : (qmiEval (qmiDualMatrix N) sys.systemMatrixᵀ).PosSemidef := by
        rw [hDual, mem_qmiDualSet_iff] at hZN
        exact hZN
      have hAC : W_Oᵀ * sys.systemMatrixᵀ = stackCols sys.Aᵀ sys.Cᵀ := by
        rw [DiscreteLTI.systemMatrix_def, Matrix.fromBlocks_transpose]
        exact transpose_stackRows_one_zero_mul_fromBlocks sys.Aᵀ sys.Cᵀ sys.Bᵀ sys.Dᵀ
      have hNO_psd : (qmiEval NO (stackCols sys.Aᵀ sys.Cᵀ)).PosSemidef := by
        rw [← hAC, hNO_eq, qmiEval_leftProj]
        exact posSemidef_transpose_mul_mul hZNd W_O
      rw [obsvLMIMatrix_def] at hLMI_O
      have hpd := strict_matrix_s_lemma_mpr ⟨β, hβ.le, hLMI_O⟩ (stackCols sys.Aᵀ sys.Cᵀ) hNO_psd
      rwa [qmiEval_lyapBlock, Matrix.transpose_transpose, Matrix.transpose_transpose] at hpd

/-! ### Corollary 1: QMI Characterization of GLB Reduced-Order Models -/

/-- Corollary 1 (`cor:red_in_QMI`, `root.tex:912-922`): under Blanket Assumption 1, the
generalized Slater condition, and data informativity for generalized Lyapunov balancing with
common balancing transformation `T` and truncation `Π = [I_r; 0]`, the reduced-order model set
`Σ_{V̂,Ŵ}` with `V̂ = T⁻¹ Π` and `Ŵ = Tᵀ Π` is characterized by the reduced data QMI `N_{V,W}`. -/
theorem reducedSystemsGLB_eq_qmi {n r : ℕ} {m p : Type*} {L : ℕ}
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (hn : 0 < n) (hr : r ≤ n) (hL : 0 < L)
    (d : DataTrajectory (Fin n) m p L) (nm : NoiseModel (Fin n) p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm)
    (P Q T : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ)
    (hPQ : ∀ sys ∈ explainingSystems d nm, sys.IsGenCtrbGramian P ∧ sys.IsGenObsvGramian Q)
    (hbal : IsBalancingTransform P Q T σ) :
    let Ptrunc : Matrix (Fin n) (Fin r) ℝ := truncProjMatrix n r
    let Vhat : Matrix (Fin n) (Fin r) ℝ := T⁻¹ * Ptrunc
    let What : Matrix (Fin n) (Fin r) ℝ := Tᵀ * Ptrunc
    reducedSystems d nm Vhat What =
      {syshat : DiscreteLTI (Fin r) m p |
        syshat.systemMatrix ∈
          qmiSet (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What))} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hInf : IsInformativeForGLB d nm := (isInformativeForGLB_iff d nm).mpr ⟨P, Q, hPQ⟩
  have hrow : HasFullRowRank d.XUminus :=
    ((isInformativeForGLB_iff_lmi hL d nm hnm hS).mp hInf).1
  have hT_unit : IsUnit T.det := ((isBalancingTransform_iff P Q T σ).mp hbal).1
  let Ptrunc : Matrix (Fin n) (Fin r) ℝ := truncProjMatrix n r
  have hWV : (Tᵀ * Ptrunc)ᵀ * (T⁻¹ * Ptrunc) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc T T⁻¹, Matrix.mul_nonsing_inv T hT_unit, Matrix.one_mul,
      truncProjMatrix_transpose_mul_self n r hr]
  exact reducedSystems_eq_qmi hL d nm hnm hS hrow (T⁻¹ * Ptrunc) (Tᵀ * Ptrunc) hWV

end Papers.arxiv_2109_11685

end
