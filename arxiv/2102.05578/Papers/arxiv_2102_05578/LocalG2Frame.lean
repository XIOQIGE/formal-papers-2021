module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge Field
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.G2FrameTransitivity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Smooth Local Oriented $G_2$-Frames and Stiefel Transitivity of $G_2$

Constructs unconditional smooth local oriented $G_2$-frames around every point of an oriented
Riemannian $7$-manifold carrying a $G_2$-structure `(o, φ)` via transitivity of $G_2$ on the
Stiefel manifold $V_2(\mathbb{R}^7)$ of orthonormal $2$-frames, Gram–Schmidt orthogonalization,
and the octonionic cross product $u \times_\varphi v := (\varphi(u, v, \cdot))^\sharp$.

## Main declarations

- `IsLocalOrientedOrthonormalFrame7`, `isLocalOrientedOrthonormalFrame7_def`,
  `IsLocalG2Frame`, `isLocalG2Frame_def`.
- `finrank_eq_seven_of_orientation`, `riemannianVolumeForm_eq_one_of_coframeIso`,
  `isG2Form_of_localG2Frame`.
- `exists_local_g2Frame`: unconditional existence of a smooth local oriented $G_2$-frame around
  every point of a $G_2$-structure `(o, φ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module exteriorPower TauCeti SpecialHolonomy Set TopologicalSpace
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

local notation "V₇" => EuclideanSpace ℝ (Fin 7)
local notation "Ω[" k "]" => (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ

section LocalG2Frame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Smooth local positively oriented orthonormal $7$-frame ("siebenbein") on an open `u ⊆ M`. -/
def IsLocalOrientedOrthonormalFrame7 (o : Manifold.Orientation I M (Fin 7)) (u : Set M)
    (frame : Fin 7 → Π y : M, TangentSpace I y) : Prop :=
  IsOpen u ∧ (∀ i : Fin 7, CMDiff[u] ∞ (T% (frame i))) ∧
  (∀ y ∈ u, ∀ i j : Fin 7, inner ℝ (frame i y) (frame j y) = if i = j then 1 else 0) ∧
  (∀ y ∈ u, riemannianVolumeForm o y (fun i ↦ frame i y) = 1)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem isLocalOrientedOrthonormalFrame7_def (o : Manifold.Orientation I M (Fin 7)) (u : Set M)
    (frame : Fin 7 → Π y : M, TangentSpace I y) :
    IsLocalOrientedOrthonormalFrame7 o u frame ↔
      IsOpen u ∧ (∀ i : Fin 7, CMDiff[u] ∞ (T% (frame i))) ∧
      (∀ y ∈ u, ∀ i j : Fin 7, inner ℝ (frame i y) (frame j y) = if i = j then 1 else 0) ∧
      (∀ y ∈ u, riemannianVolumeForm o y (fun i ↦ frame i y) = 1) := Iff.rfl

/-- Smooth local oriented $G_2$-frame `{Eᵢ}` for `(o, φ)` on an open set `u ⊆ M`. -/
def IsLocalG2Frame (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) (u : Set M)
    (frame : Fin 7 → Π y : M, TangentSpace I y) : Prop :=
  IsLocalOrientedOrthonormalFrame7 o u frame ∧
  ∀ y ∈ u, ∀ a b c : Fin 7,
    φ.1 y ![frame a y, frame b y, frame c y] =
      paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 c]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem isLocalG2Frame_def (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (u : Set M) (frame : Fin 7 → Π y : M, TangentSpace I y) :
    IsLocalG2Frame o φ u frame ↔
      IsLocalOrientedOrthonormalFrame7 o u frame ∧
      ∀ y ∈ u, ∀ a b c : Fin 7,
        φ.1 y ![frame a y, frame b y, frame c y] =
          paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 c] := Iff.rfl

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Any `Fin 7`-oriented manifold has model space `E` of dimension `7`. -/
theorem finrank_eq_seven_of_orientation (o : Manifold.Orientation I M (Fin 7)) (x : M) :
    finrank ℝ E = 7 := by
  have h := o.finrank_tangentSpace_eq x; rw [TauCeti.finrank_tangentSpace] at h; simpa using h

private lemma stdVol7_stdBasis7_lf : stdOrientation7.volumeForm (⇑stdBasis7) = 1 := by
  simpa [_root_.Orientation.volumeFormL_apply] using
    stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- An orientation-preserving linear isometry `e : T_y M ≃ₗᵢ V₇` sends `stdBasis7` to a unit
positively oriented frame for `riemannianVolumeForm o y`. -/
theorem riemannianVolumeForm_eq_one_of_coframeIso
    {o : Manifold.Orientation I M (Fin 7)} {y : M} (e : TangentSpace I y ≃ₗᵢ[ℝ] V₇)
    (he : let _ := o.fact_finrank_tangentSpace y
      _root_.Orientation.map (Fin 7) e.toLinearEquiv (o.orientationAt y) = stdOrientation7) :
    riemannianVolumeForm o y (fun i ↦ e.symm (stdBasis7 i)) = 1 := by
  let _ := o.fact_finrank_tangentSpace y; rw [riemannianVolumeForm_apply]
  have hv := congrArg (fun α : TangentSpace I y [⋀^Fin 7]→L[ℝ] ℝ ↦
    α (fun i ↦ e.symm (stdBasis7 i)))
    (volumeFormL_comp_of_orientation_map (o.orientationAt y) stdOrientation7 e he)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    _root_.Orientation.volumeFormL_apply] at hv
  rw [show (e.toLinearIsometry.toContinuousLinearMap ∘ fun i ↦ e.symm (stdBasis7 i)) = ⇑stdBasis7
    from funext fun i ↦ e.apply_symm_apply (stdBasis7 i), stdVol7_stdBasis7_lf] at hv
  exact hv.symm

private lemma eq_of_apply_stdBasis7_lf {k : ℕ} {α β : Ω[k]}
    (h : ∀ f : Fin k → Fin 7, StrictMono f → α (stdBasis7 ∘ f) = β (stdBasis7 ∘ f)) : α = β := by
  apply (alternatingFormEquiv V₇ k).symm.injective
  refine InnerProductSpace.ext_inner_right_basis (stdBasis7.toBasis.exteriorPower k) fun s ↦ ?_
  have hs : stdBasis7.toBasis.exteriorPower k s =
      ιMulti ℝ k (stdBasis7 ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    rw [basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis]
  rw [hs, inner_alternatingFormEquiv_symm_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]
  exact h _ (powersetCard.ofFinEmbEquiv.symm s).strictMono

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Any point in the domain of a smooth local oriented $G_2$-frame satisfies `IsG2Form`. -/
theorem isG2Form_of_localG2Frame {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} {u : Set M} {frame : Fin 7 → Π y : M, TangentSpace I y}
    (hframe : IsLocalG2Frame o φ u frame) {y : M} (hy : y ∈ u) : IsG2Form o y (φ.1 y) := by
  rcases hframe with ⟨⟨_, _, horth, hvol⟩, hφf⟩
  let _ := o.fact_finrank_tangentSpace y
  have hon : Orthonormal ℝ (fun i : Fin 7 ↦ frame i y) := orthonormal_iff_ite.2 (horth y hy)
  let bLin := _root_.basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent
    (by rw [o.finrank_tangentSpace_eq y, Fintype.card_fin])
  have hbcoe : (bLin : Fin 7 → TangentSpace I y) = fun i ↦ frame i y :=
    _root_.coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let b : OrthonormalBasis (Fin 7) ℝ (TangentSpace I y) := bLin.toOrthonormalBasis (by rwa [hbcoe])
  have hbi (i : Fin 7) : b i = frame i y := by rw [Module.Basis.coe_toOrthonormalBasis, hbcoe]
  let e : TangentSpace I y ≃ₗᵢ[ℝ] V₇ := b.repr
  have hes (i : Fin 7) : e.symm (stdBasis7 i) = frame i y := by
    rw [← hbi i, ← b.repr_symm_single i, stdBasis7_def, EuclideanSpace.basisFun_apply]
  have hor : _root_.Orientation.map (Fin 7) e.toLinearEquiv (o.orientationAt y) =
      stdOrientation7 := by
    have hbo : b.toBasis.orientation = o.orientationAt y := by
      refine _root_.Orientation.volumeForm_apply_pos_iff.1 ?_
      have hvf : (o.orientationAt y).volumeForm b.toBasis =
          riemannianVolumeForm o y (fun i ↦ frame i y) := by
        rw [riemannianVolumeForm_apply]; congr 1; funext i; exact hbi i
      rw [hvf, hvol y hy]; norm_num
    rw [← hbo, ← Module.Basis.orientation_map, stdOrientation7_def]
    congr 1; ext i; simp [e, b.repr_self, stdBasis7_def]
  rw [isG2Form_def]; refine ⟨e, hor, ?_⟩
  have hpull : (φ.1 y).compContinuousLinearMap e.symm.toLinearIsometry.toContinuousLinearMap =
      paperStdG2Form := by
    refine eq_of_apply_stdBasis7_lf fun f _ ↦ ?_
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      show e.symm.toLinearIsometry.toContinuousLinearMap ∘ (stdBasis7 ∘ f) =
        ![frame (f 0) y, frame (f 1) y, frame (f 2) y] by
          funext r; fin_cases r <;> exact hes _,
      show stdBasis7 ∘ f = ![stdBasis7 (f 0), stdBasis7 (f 1), stdBasis7 (f 2)] by
          funext r; fin_cases r <;> rfl]
    exact hφf y hy (f 0) (f 1) (f 2)
  ext v; rw [← hpull]
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]

private lemma stdBasis7_ofLp_lf (m n : Fin 7) :
    (stdBasis7 m).ofLp n = if n = m then 1 else 0 := by
  rw [stdBasis7_def]; simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

private lemma inner_stdBasis7_left_lf (m : Fin 7) (v : V₇) :
    inner ℝ (stdBasis7 m) v = v.ofLp m := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, stdBasis7_ofLp_lf, Finset.sum_ite_eq']

private lemma stdBasisForm_one_apply_lf (a : Fin 7) (v : Fin 1 → V₇) :
    stdBasisForm ![a] v = (v 0).ofLp a := by
  rw [stdBasisForm_def, alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_one]
  simp [inner_stdBasis7_left_lf]

private lemma stdBasisForm_two_apply_lf (a b : Fin 7) (v : Fin 2 → V₇) :
    stdBasisForm ![a, b] v = (v 0).ofLp a * (v 1).ofLp b - (v 0).ofLp b * (v 1).ofLp a := by
  rw [stdBasisForm_def, alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_two]
  simp [inner_stdBasis7_left_lf]

private lemma stdBasisForm_triple_wedge_lf (a b c : Fin 7) :
    stdBasisForm ![a, b, c] = (stdBasisForm ![a]).wedge (stdBasisForm ![b, c]) := by
  rw [stdBasisForm_wedge]; congr 1; funext r; fin_cases r <;> rfl

private lemma wedge_sub_right_lf {m n : ℕ} (α : Ω[m]) (β γ : Ω[n]) :
    α.wedge (β - γ) = α.wedge β - α.wedge γ := by
  have h := α.wedge_add_right (β - γ) γ
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

private def block4Mat (p : Equiv.Perm (Fin 7)) (Q : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 Q).submatrix
    (p.trans (finSumFinEquiv (m := 3) (n := 4)).symm)
    (p.trans (finSumFinEquiv (m := 3) (n := 4)).symm)

private lemma finSumFinEquiv_symm_seven (n : Fin 7) :
    (finSumFinEquiv (m := 3) (n := 4)).symm n =
      match n with
      | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2
      | 3 => Sum.inr 0 | 4 => Sum.inr 1 | 5 => Sum.inr 2 | 6 => Sum.inr 3 := by
  fin_cases n <;> rfl

private lemma block4Mat_transpose_mul (p : Equiv.Perm (Fin 7)) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Qᵀ * Q = 1) : (block4Mat p Q)ᵀ * block4Mat p Q = 1 := by
  let e : Fin 7 ≃ Fin 3 ⊕ Fin 4 := p.trans (finSumFinEquiv (m := 3) (n := 4)).symm
  let B := Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 Q
  have hB : Bᵀ * B = 1 := by
    simp [B, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hQ, Matrix.fromBlocks_one]
  change (B.submatrix e e)ᵀ * B.submatrix e e = 1
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv Bᵀ B e e e, hB,
    Matrix.submatrix_one_equiv]

private lemma block4Mat_mul_transpose (p : Equiv.Perm (Fin 7)) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ' : Q * Qᵀ = 1) : block4Mat p Q * (block4Mat p Q)ᵀ = 1 := by
  let e : Fin 7 ≃ Fin 3 ⊕ Fin 4 := p.trans (finSumFinEquiv (m := 3) (n := 4)).symm
  let B := Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 Q
  have hB : B * Bᵀ = 1 := by
    simp [B, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hQ', Matrix.fromBlocks_one]
  change B.submatrix e e * (B.submatrix e e)ᵀ = 1
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv B Bᵀ e e e, hB,
    Matrix.submatrix_one_equiv]

private def matToLin7 (A : Matrix (Fin 7) (Fin 7) ℝ) : V₇ →ₗ[ℝ] V₇ where
  toFun x := WithLp.toLp 2 (A.mulVec x.ofLp)
  map_add' x y := by ext k; simp [Matrix.mulVec_add]
  map_smul' r x := by ext k; simp [Matrix.mulVec_smul]

private def block4Iso (p : Equiv.Perm (Fin 7)) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) : V₇ ≃ₗᵢ[ℝ] V₇ where
  toLinearEquiv := LinearEquiv.ofLinearMap (matToLin7 (block4Mat p Q))
    (matToLin7 (block4Mat p Q)ᵀ)
    (by
      have hAAt := block4Mat_mul_transpose p Q hQ'
      ext x k; simp [matToLin7, Matrix.mulVec_mulVec, hAAt])
    (by
      have hAtA := block4Mat_transpose_mul p Q hQ
      ext x k; simp [matToLin7, Matrix.mulVec_mulVec, hAtA])
  norm_map' x := by
    have hAtA := block4Mat_transpose_mul p Q hQ
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; congr 1
    change inner ℝ (WithLp.toLp 2 (block4Mat p Q *ᵥ x.ofLp))
      (WithLp.toLp 2 (block4Mat p Q *ᵥ x.ofLp)) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, WithLp.ofLp_toLp]
    conv_lhs => arg 1; rw [← Matrix.vecMul_transpose]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hAtA, Matrix.vecMul_one]

private lemma block4Iso_ofLp (p : Equiv.Perm (Fin 7)) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) (x : V₇) (k : Fin 7) :
    (block4Iso p Q hQ hQ' x).ofLp k = (block4Mat p Q *ᵥ x.ofLp) k := rfl

private lemma block4Iso_map_orientation (p : Equiv.Perm (Fin 7)) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) (hdet : Q.det = 1) :
    _root_.Orientation.map (Fin 7) (block4Iso p Q hQ hQ').toLinearEquiv stdOrientation7 =
      stdOrientation7 := by
  refine (_root_.Orientation.map_eq_iff_det_pos stdOrientation7 _
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).2 ?_
  rw [← LinearMap.det_toMatrix stdBasis7.toBasis]
  have hmat : LinearMap.toMatrix stdBasis7.toBasis stdBasis7.toBasis
      (block4Iso p Q hQ hQ').toLinearEquiv.toLinearMap = block4Mat p Q := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      stdBasis7.repr_apply_apply, inner_stdBasis7_left_lf, OrthonormalBasis.coe_toBasis]
    change (block4Iso p Q hQ hQ' (stdBasis7 j)).ofLp i = block4Mat p Q i j
    rw [block4Iso_ofLp]; simp [Matrix.mulVec, dotProduct, stdBasis7_ofLp_lf]
  rw [hmat, block4Mat, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, hdet]; norm_num

private def quatMat (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, b, c, d; -b, a, d, -c; -c, -d, a, b; -d, c, -b, a]

private lemma quatMat_orth {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (quatMat a b c d)ᵀ * quatMat a b c d = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [quatMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ite_true, ite_false] <;>
    (first | ring1 | linear_combination h)

private lemma quatMat_orth' {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    quatMat a b c d * (quatMat a b c d)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [quatMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ite_true, ite_false] <;>
    (first | ring1 | linear_combination h)

private lemma quatMat_det {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (quatMat a b c d).det = 1 := by
  rw [Matrix.det_fin_four]; simp [quatMat]
  linear_combination (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 1) * h

private def quatIso (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : V₇ ≃ₗᵢ[ℝ] V₇ :=
  block4Iso (Equiv.refl _) (quatMat a b c d) (quatMat_orth h) (quatMat_orth' h)

private lemma quatIso_ofLp (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (x : V₇)
    (k : Fin 7) :
    (quatIso a b c d h x).ofLp k =
      match k with
      | 0 => x.ofLp 0 | 1 => x.ofLp 1 | 2 => x.ofLp 2
      | 3 => a * x.ofLp 3 + b * x.ofLp 4 + c * x.ofLp 5 + d * x.ofLp 6
      | 4 => -b * x.ofLp 3 + a * x.ofLp 4 + d * x.ofLp 5 - c * x.ofLp 6
      | 5 => -c * x.ofLp 3 - d * x.ofLp 4 + a * x.ofLp 5 + b * x.ofLp 6
      | 6 => -d * x.ofLp 3 + c * x.ofLp 4 - b * x.ofLp 5 + a * x.ofLp 6 := by
  rw [quatIso, block4Iso_ofLp]
  fin_cases k <;>
    simp [block4Mat, quatMat, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
      finSumFinEquiv_symm_seven] <;> ring

private lemma quatIso_preserves_phi (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    paperStdG2Form.compContinuousLinearMap
      (quatIso a b c d h).toLinearIsometry.toContinuousLinearMap = paperStdG2Form := by
  let L := (quatIso a b c d h).toLinearIsometry.toContinuousLinearMap
  change paperStdG2Form.compContinuousLinearMap L = paperStdG2Form
  have h1 (k : Fin 7) (hk : k = 0 ∨ k = 1 ∨ k = 2) :
      (stdBasisForm ![k]).compContinuousLinearMap L = stdBasisForm ![k] := by
    ext v; rcases hk with rfl | rfl | rfl <;>
      simp [stdBasisForm_one_apply_lf, L, quatIso_ofLp]
  have ha2 : a ^ 2 = 1 - b ^ 2 - c ^ 2 - d ^ 2 := by linarith
  have hw0 : (stdBasisForm ![3, 4] - stdBasisForm ![5, 6]).compContinuousLinearMap L =
      stdBasisForm ![3, 4] - stdBasisForm ![5, 6] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, quatIso_ofLp]; ring_nf; rw [ha2]; ring
  have hw1 : (stdBasisForm ![3, 5] + stdBasisForm ![4, 6]).compContinuousLinearMap L =
      stdBasisForm ![3, 5] + stdBasisForm ![4, 6] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, quatIso_ofLp]; ring_nf; rw [ha2]; ring
  have hw2 : (stdBasisForm ![3, 6] - stdBasisForm ![4, 5]).compContinuousLinearMap L =
      stdBasisForm ![3, 6] - stdBasisForm ![4, 5] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, quatIso_ofLp]; ring_nf; rw [ha2]; ring
  have hdec : paperStdG2Form =
      (stdBasisForm ![0]).wedge ((stdBasisForm ![1]).wedge (stdBasisForm ![2])) +
      (stdBasisForm ![0]).wedge (stdBasisForm ![3, 4] - stdBasisForm ![5, 6]) +
      (stdBasisForm ![1]).wedge (stdBasisForm ![3, 5] + stdBasisForm ![4, 6]) +
      (stdBasisForm ![2]).wedge (stdBasisForm ![3, 6] - stdBasisForm ![4, 5]) := by
    rw [paperStdG2Form_eq, stdBasisForm_triple_wedge_lf 0 1 2, stdBasisForm_triple_wedge_lf 0 3 4,
      stdBasisForm_triple_wedge_lf 1 3 5, stdBasisForm_triple_wedge_lf 2 3 6,
      stdBasisForm_triple_wedge_lf 0 5 6, stdBasisForm_triple_wedge_lf 1 4 6,
      stdBasisForm_triple_wedge_lf 2 4 5,
      show stdBasisForm ![1, 2] = (stdBasisForm ![1]).wedge (stdBasisForm ![2]) by
        rw [stdBasisForm_wedge]; congr 1; funext r; fin_cases r <;> rfl]
    simp only [ContinuousAlternatingMap.wedge_add_right, wedge_sub_right_lf]; abel
  rw [hdec]; simp only [compCLM_add, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    h1 0 (Or.inl rfl), h1 1 (Or.inr (Or.inl rfl)), h1 2 (Or.inr (Or.inr rfl)), hw0, hw1, hw2]

private def rotMat (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c, s, 0, 0; -s, c, 0, 0; 0, 0, c, s; 0, 0, -s, c]

private lemma rotMat_orth {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (rotMat c s)ᵀ * rotMat c s = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ite_true, ite_false] <;>
    (first | ring1 | linear_combination hcs)

private lemma rotMat_orth' {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rotMat c s * (rotMat c s)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ite_true, ite_false] <;>
    (first | ring1 | linear_combination hcs)

private lemma rotMat_det {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : (rotMat c s).det = 1 := by
  rw [Matrix.det_fin_four]; simp [rotMat]; linear_combination (c ^ 2 + s ^ 2 + 1) * hcs

private def p1256 : Equiv.Perm (Fin 7) :=
  ⟨![0, 3, 4, 1, 2, 5, 6], ![0, 3, 4, 1, 2, 5, 6], by decide, by decide⟩

private def p1324 : Equiv.Perm (Fin 7) :=
  ⟨![0, 3, 5, 4, 6, 1, 2], ![0, 5, 6, 1, 3, 2, 4], by decide, by decide⟩

private def rot1256Iso (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : V₇ ≃ₗᵢ[ℝ] V₇ :=
  block4Iso p1256 (rotMat c s) (rotMat_orth h) (rotMat_orth' h)

private def rot1324Iso (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : V₇ ≃ₗᵢ[ℝ] V₇ :=
  block4Iso p1324 (rotMat c s) (rotMat_orth h) (rotMat_orth' h)

private lemma rot1256Iso_ofLp (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : V₇) (k : Fin 7) :
    (rot1256Iso c s h x).ofLp k =
      match k with
      | 0 => x.ofLp 0 | 3 => x.ofLp 3 | 4 => x.ofLp 4
      | 1 => c * x.ofLp 1 + s * x.ofLp 2 | 2 => -s * x.ofLp 1 + c * x.ofLp 2
      | 5 => c * x.ofLp 5 + s * x.ofLp 6 | 6 => -s * x.ofLp 5 + c * x.ofLp 6 := by
  rw [rot1256Iso, block4Iso_ofLp]
  fin_cases k <;>
    simp [block4Mat, p1256, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
      finSumFinEquiv_symm_seven]

private lemma rot1324Iso_ofLp (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : V₇) (k : Fin 7) :
    (rot1324Iso c s h x).ofLp k =
      match k with
      | 0 => x.ofLp 0 | 5 => x.ofLp 5 | 6 => x.ofLp 6
      | 1 => c * x.ofLp 1 + s * x.ofLp 3 | 3 => -s * x.ofLp 1 + c * x.ofLp 3
      | 2 => c * x.ofLp 2 + s * x.ofLp 4 | 4 => -s * x.ofLp 2 + c * x.ofLp 4 := by
  rw [rot1324Iso, block4Iso_ofLp]
  fin_cases k <;>
    simp [block4Mat, p1324, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
      finSumFinEquiv_symm_seven]

private lemma stdBasisForm_swap01_lf (a b c : Fin 7) :
    -(stdBasisForm ![b, a, c]) = stdBasisForm ![a, b, c] := by
  ext v; simp only [ContinuousAlternatingMap.neg_apply, stdBasisForm_def]
  have hs := (ιMulti ℝ 3).map_swap ![stdBasis7 b, stdBasis7 a, stdBasis7 c]
    (by decide : (0 : Fin 3) ≠ 1)
  have hfn : ![stdBasis7 b, stdBasis7 a, stdBasis7 c] ∘ Equiv.swap (0 : Fin 3) 1 =
      ![stdBasis7 a, stdBasis7 b, stdBasis7 c] := by funext r; fin_cases r <;> rfl
  rw [show (⇑stdBasis7 ∘ ![b, a, c]) = ![stdBasis7 b, stdBasis7 a, stdBasis7 c] by
      funext r; fin_cases r <;> rfl,
    show (⇑stdBasis7 ∘ ![a, b, c]) = ![stdBasis7 a, stdBasis7 b, stdBasis7 c] by
      funext r; fin_cases r <;> rfl, ← hfn, hs, map_neg]; rfl

private lemma rot1256Iso_preserves_phi (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    paperStdG2Form.compContinuousLinearMap
      (rot1256Iso c s h).toLinearIsometry.toContinuousLinearMap = paperStdG2Form := by
  let L := (rot1256Iso c s h).toLinearIsometry.toContinuousLinearMap
  change paperStdG2Form.compContinuousLinearMap L = paperStdG2Form
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have h1 (k : Fin 7) (hk : k = 0 ∨ k = 3 ∨ k = 4) :
      (stdBasisForm ![k]).compContinuousLinearMap L = stdBasisForm ![k] := by
    ext v; rcases hk with rfl | rfl | rfl <;>
      simp [stdBasisForm_one_apply_lf, L, rot1256Iso_ofLp]
  have h12 : (stdBasisForm ![1, 2]).compContinuousLinearMap L = stdBasisForm ![1, 2] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, rot1256Iso_ofLp]; ring_nf; rw [hc2]; ring
  have h34 : (stdBasisForm ![3, 4]).compContinuousLinearMap L = stdBasisForm ![3, 4] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, rot1256Iso_ofLp]
  have h56 : (stdBasisForm ![5, 6]).compContinuousLinearMap L = stdBasisForm ![5, 6] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, rot1256Iso_ofLp]; ring_nf; rw [hc2]; ring
  have hA : (stdBasisForm ![1, 5] + stdBasisForm ![2, 6]).compContinuousLinearMap L =
      stdBasisForm ![1, 5] + stdBasisForm ![2, 6] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, rot1256Iso_ofLp]; ring_nf; rw [hc2]; ring
  have hB : (stdBasisForm ![1, 6] - stdBasisForm ![2, 5]).compContinuousLinearMap L =
      stdBasisForm ![1, 6] - stdBasisForm ![2, 5] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, rot1256Iso_ofLp]; ring_nf; rw [hc2]; ring
  have hdec : paperStdG2Form = (stdBasisForm ![0]).wedge (stdBasisForm ![1, 2] +
      stdBasisForm ![3, 4] - stdBasisForm ![5, 6]) -
      (stdBasisForm ![3]).wedge (stdBasisForm ![1, 5] + stdBasisForm ![2, 6]) -
      (stdBasisForm ![4]).wedge (stdBasisForm ![1, 6] - stdBasisForm ![2, 5]) := by
    rw [wedge_sub_right_lf, ContinuousAlternatingMap.wedge_add_right,
      ContinuousAlternatingMap.wedge_add_right, wedge_sub_right_lf,
      ← stdBasisForm_triple_wedge_lf, ← stdBasisForm_triple_wedge_lf,
      ← stdBasisForm_triple_wedge_lf, ← stdBasisForm_triple_wedge_lf,
      ← stdBasisForm_triple_wedge_lf, ← stdBasisForm_triple_wedge_lf,
      ← stdBasisForm_triple_wedge_lf, paperStdG2Form_eq,
      ← stdBasisForm_swap01_lf 1 3 5, ← stdBasisForm_swap01_lf 2 3 6,
      ← stdBasisForm_swap01_lf 1 4 6, ← stdBasisForm_swap01_lf 2 4 5]; abel
  rw [hdec]
  simp only [compCLM_add, compCLM_sub, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    h1 0 (Or.inl rfl), h1 3 (Or.inr (Or.inl rfl)), h1 4 (Or.inr (Or.inr rfl)),
    h12, h34, h56, hA, hB]

private lemma rot1324Iso_preserves_phi (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    paperStdG2Form.compContinuousLinearMap
      (rot1324Iso c s h).toLinearIsometry.toContinuousLinearMap = paperStdG2Form := by
  let L := (rot1324Iso c s h).toLinearIsometry.toContinuousLinearMap
  change paperStdG2Form.compContinuousLinearMap L = paperStdG2Form
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have h1 (k : Fin 7) (hk : k = 0 ∨ k = 5 ∨ k = 6) :
      (stdBasisForm ![k]).compContinuousLinearMap L = stdBasisForm ![k] := by
    ext v; rcases hk with rfl | rfl | rfl <;>
      simp [stdBasisForm_one_apply_lf, L, rot1324Iso_ofLp]
  have h56 : (stdBasisForm ![5, 6]).compContinuousLinearMap L = stdBasisForm ![5, 6] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, rot1324Iso_ofLp]
  have h13 : (stdBasisForm ![1, 3]).compContinuousLinearMap L = stdBasisForm ![1, 3] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, rot1324Iso_ofLp]; ring_nf; rw [hc2]; ring
  have h24 : (stdBasisForm ![2, 4]).compContinuousLinearMap L = stdBasisForm ![2, 4] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, rot1324Iso_ofLp]; ring_nf; rw [hc2]; ring
  have hA : (stdBasisForm ![1, 2] + stdBasisForm ![3, 4]).compContinuousLinearMap L =
      stdBasisForm ![1, 2] + stdBasisForm ![3, 4] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, rot1324Iso_ofLp]; ring_nf; rw [hc2]; ring
  have hB : (stdBasisForm ![2, 3] + stdBasisForm ![1, 4]).compContinuousLinearMap L =
      stdBasisForm ![2, 3] + stdBasisForm ![1, 4] := by
    ext v; simp [stdBasisForm_two_apply_lf, L, rot1324Iso_ofLp]; ring_nf; rw [hc2]; ring
  have hcyc (a b c : Fin 7) :
      (stdBasisForm ![c]).wedge (stdBasisForm ![a, b]) = stdBasisForm ![a, b, c] := by
    rw [← stdBasisForm_triple_wedge_lf c a b]; ext v
    simp only [stdBasisForm_def]
    have h1 := (ιMulti ℝ 3).map_swap ![stdBasis7 c, stdBasis7 a, stdBasis7 b]
      (by decide : (0 : Fin 3) ≠ 1)
    have h2 := (ιMulti ℝ 3).map_swap ![stdBasis7 a, stdBasis7 c, stdBasis7 b]
      (by decide : (1 : Fin 3) ≠ 2)
    have hf1 : ![stdBasis7 c, stdBasis7 a, stdBasis7 b] ∘ Equiv.swap (0 : Fin 3) 1 =
        ![stdBasis7 a, stdBasis7 c, stdBasis7 b] := by funext r; fin_cases r <;> rfl
    have hf2 : ![stdBasis7 a, stdBasis7 c, stdBasis7 b] ∘ Equiv.swap (1 : Fin 3) 2 =
        ![stdBasis7 a, stdBasis7 b, stdBasis7 c] := by funext r; fin_cases r <;> rfl
    rw [show (⇑stdBasis7 ∘ ![c, a, b]) = ![stdBasis7 c, stdBasis7 a, stdBasis7 b] by
        funext r; fin_cases r <;> rfl,
      show (⇑stdBasis7 ∘ ![a, b, c]) = ![stdBasis7 a, stdBasis7 b, stdBasis7 c] by
        funext r; fin_cases r <;> rfl, ← hf2, h2, ← hf1, h1, neg_neg]
  have hdec : paperStdG2Form = (stdBasisForm ![0]).wedge (stdBasisForm ![1, 2] +
      stdBasisForm ![3, 4] - stdBasisForm ![5, 6]) +
      (stdBasisForm ![5]).wedge (stdBasisForm ![1, 3] - stdBasisForm ![2, 4]) +
      (stdBasisForm ![6]).wedge (stdBasisForm ![2, 3] + stdBasisForm ![1, 4]) := by
    rw [wedge_sub_right_lf, ContinuousAlternatingMap.wedge_add_right, wedge_sub_right_lf,
      ContinuousAlternatingMap.wedge_add_right,
      ← stdBasisForm_triple_wedge_lf, ← stdBasisForm_triple_wedge_lf,
      ← stdBasisForm_triple_wedge_lf, hcyc, hcyc, hcyc, hcyc, paperStdG2Form_eq]; abel
  rw [hdec]
  simp only [compCLM_add, compCLM_sub, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    h1 0 (Or.inl rfl), h1 5 (Or.inr (Or.inl rfl)), h1 6 (Or.inr (Or.inr rfl)),
    h56, h13, h24, hA, hB]

private lemma exists_unit_rot_lf (x y : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ -s * x + c * y = 0 ∧ 0 ≤ c * x + s * y := by
  by_cases hxy : x = 0 ∧ y = 0
  · exact ⟨1, 0, by norm_num, by simp [hxy.1, hxy.2], by simp [hxy.1, hxy.2]⟩
  · have hpos : 0 < x ^ 2 + y ^ 2 := by rcases not_and_or.1 hxy with hx | hy <;> positivity
    let r := Real.sqrt (x ^ 2 + y ^ 2); have hr : 0 < r := Real.sqrt_pos.2 hpos
    refine ⟨x / r, y / r, ?_, by field_simp [hr.ne']; ring, ?_⟩
    · have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
      field_simp [hr.ne']; linarith
    · rw [show x / r * x + y / r * y = (x ^ 2 + y ^ 2) / r by field_simp [hr.ne']]
      exact div_nonneg hpos.le hr.le

private lemma g2_transitivity_pair (u₀ u₁ : V₇) (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1)
    (h01 : inner ℝ u₀ u₁ = 0) :
    ∃ g : V₇ ≃ₗᵢ[ℝ] V₇,
      _root_.Orientation.map (Fin 7) g.toLinearEquiv stdOrientation7 = stdOrientation7 ∧
      paperStdG2Form.compContinuousLinearMap g.toLinearIsometry.toContinuousLinearMap =
        paperStdG2Form ∧
      g u₀ = stdBasis7 0 ∧ g u₁ = stdBasis7 1 := by
  obtain ⟨g₁, hg₁_or, hg₁_φ, hg₁_0⟩ := g2_acts_transitively_on_sphere u₀ h0
  let v₁ := g₁ u₁
  have hv₁0 : v₁.ofLp 0 = 0 := by
    rw [← inner_stdBasis7_left_lf, ← hg₁_0]; simpa [v₁] using h01
  have hq : ∃ a b c d : ℝ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧
      -b * v₁.ofLp 3 + a * v₁.ofLp 4 + d * v₁.ofLp 5 - c * v₁.ofLp 6 = 0 ∧
      -c * v₁.ofLp 3 - d * v₁.ofLp 4 + a * v₁.ofLp 5 + b * v₁.ofLp 6 = 0 ∧
      -d * v₁.ofLp 3 + c * v₁.ofLp 4 - b * v₁.ofLp 5 + a * v₁.ofLp 6 = 0 := by
    by_cases h0' : v₁.ofLp 3 ^ 2 + v₁.ofLp 4 ^ 2 + v₁.ofLp 5 ^ 2 + v₁.ofLp 6 ^ 2 = 0
    · have h3 : v₁.ofLp 3 = 0 := by nlinarith
      have h4 : v₁.ofLp 4 = 0 := by nlinarith
      have h5 : v₁.ofLp 5 = 0 := by nlinarith
      have h6 : v₁.ofLp 6 = 0 := by nlinarith
      exact ⟨1, 0, 0, 0, by norm_num, by simp [h3, h4, h5, h6], by simp [h3, h4, h5, h6],
        by simp [h3, h4, h5, h6]⟩
    · have hpos : 0 < v₁.ofLp 3 ^ 2 + v₁.ofLp 4 ^ 2 + v₁.ofLp 5 ^ 2 + v₁.ofLp 6 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0')
      let r := Real.sqrt (v₁.ofLp 3 ^ 2 + v₁.ofLp 4 ^ 2 + v₁.ofLp 5 ^ 2 + v₁.ofLp 6 ^ 2)
      have hr : 0 < r := Real.sqrt_pos.2 hpos
      have hr2 : r ^ 2 = v₁.ofLp 3 ^ 2 + v₁.ofLp 4 ^ 2 + v₁.ofLp 5 ^ 2 + v₁.ofLp 6 ^ 2 :=
        Real.sq_sqrt hpos.le
      exact ⟨v₁.ofLp 3 / r, v₁.ofLp 4 / r, v₁.ofLp 5 / r, v₁.ofLp 6 / r,
        by field_simp [hr.ne']; linarith, by field_simp [hr.ne']; ring,
        by field_simp [hr.ne']; ring, by field_simp [hr.ne']; ring⟩
  obtain ⟨a, b, c, d, hq1, hq4, hq5, hq6⟩ := hq
  let g₂ := quatIso a b c d hq1
  let v₂ := g₂ v₁
  obtain ⟨c₃, s₃, hc₃, hk₃, _⟩ := exists_unit_rot_lf (v₂.ofLp 1) (v₂.ofLp 2)
  let g₃ := rot1256Iso c₃ s₃ hc₃
  let v₃ := g₃ v₂
  obtain ⟨c₄, s₄, hc₄, hk₄, hp₄⟩ := exists_unit_rot_lf (v₃.ofLp 1) (v₃.ofLp 3)
  let g₄ := rot1324Iso c₄ s₄ hc₄
  let g := ((g₁.trans g₂).trans g₃).trans g₄
  have hcomp_or : ∀ (f₁ f₂ : V₇ ≃ₗᵢ[ℝ] V₇),
      _root_.Orientation.map (Fin 7) f₁.toLinearEquiv stdOrientation7 = stdOrientation7 →
      _root_.Orientation.map (Fin 7) f₂.toLinearEquiv stdOrientation7 = stdOrientation7 →
      _root_.Orientation.map (Fin 7) (f₁.trans f₂).toLinearEquiv stdOrientation7 =
        stdOrientation7 := fun f₁ f₂ h₁ h₂ ↦ by
    change _root_.Orientation.map (Fin 7) (f₁.toLinearEquiv.trans f₂.toLinearEquiv) _ = _
    rw [_root_.Orientation.map_trans, h₁, h₂]
  have hcomp_φ : ∀ (f₁ f₂ : V₇ ≃ₗᵢ[ℝ] V₇),
      paperStdG2Form.compContinuousLinearMap f₁.toLinearIsometry.toContinuousLinearMap =
        paperStdG2Form →
      paperStdG2Form.compContinuousLinearMap f₂.toLinearIsometry.toContinuousLinearMap =
        paperStdG2Form →
      paperStdG2Form.compContinuousLinearMap (f₁.trans f₂).toLinearIsometry.toContinuousLinearMap =
        paperStdG2Form := fun f₁ f₂ h₁ h₂ ↦ by
    ext u
    have e2 := congrArg (fun α : Ω[3] ↦ α (fun i ↦ f₁ (u i))) h₂
    have e1 := congrArg (fun α : Ω[3] ↦ α u) h₁
    exact e2.trans e1
  refine ⟨g, hcomp_or _ _ (hcomp_or _ _ (hcomp_or _ _ hg₁_or
      (block4Iso_map_orientation _ _ _ _ (quatMat_det hq1)))
      (block4Iso_map_orientation _ _ _ _ (rotMat_det hc₃)))
      (block4Iso_map_orientation _ _ _ _ (rotMat_det hc₄)),
    hcomp_φ _ _ (hcomp_φ _ _ (hcomp_φ _ _ hg₁_φ (quatIso_preserves_phi a b c d hq1))
      (rot1256Iso_preserves_phi c₃ s₃ hc₃)) (rot1324Iso_preserves_phi c₄ s₄ hc₄), ?_, ?_⟩
  · ext k; change (g₄ (g₃ (g₂ (g₁ u₀)))).ofLp k = (stdBasis7 0).ofLp k
    rw [hg₁_0]; fin_cases k <;>
      simp [g₂, g₃, g₄, quatIso_ofLp, rot1256Iso_ofLp, rot1324Iso_ofLp, stdBasis7_ofLp_lf]
  · have hv₂0 : v₂.ofLp 0 = 0 := by simp [v₂, g₂, quatIso_ofLp, hv₁0]
    have hv₂4 : v₂.ofLp 4 = 0 := by simpa [v₂, g₂, quatIso_ofLp] using hq4
    have hv₂5 : v₂.ofLp 5 = 0 := by simpa [v₂, g₂, quatIso_ofLp] using hq5
    have hv₂6 : v₂.ofLp 6 = 0 := by simpa [v₂, g₂, quatIso_ofLp] using hq6
    have hv₃0 : v₃.ofLp 0 = 0 := by simp [v₃, g₃, rot1256Iso_ofLp, hv₂0]
    have hv₃2 : v₃.ofLp 2 = 0 := by simpa [v₃, g₃, rot1256Iso_ofLp] using hk₃
    have hv₃4 : v₃.ofLp 4 = 0 := by simp [v₃, g₃, rot1256Iso_ofLp, hv₂4]
    have hv₃5 : v₃.ofLp 5 = 0 := by simp [v₃, g₃, rot1256Iso_ofLp, hv₂5, hv₂6]
    have hv₃6 : v₃.ofLp 6 = 0 := by simp [v₃, g₃, rot1256Iso_ofLp, hv₂5, hv₂6]
    have hw : ∀ k : Fin 7, k ≠ 1 → (g u₁).ofLp k = 0 := fun k hk ↦ by
      change (g₄ v₃).ofLp k = 0
      fin_cases k <;> simp_all [g₄, rot1324Iso_ofLp]
    have hw1_nn : 0 ≤ (g u₁).ofLp 1 := by simpa [g, g₄, v₃, v₂, v₁, rot1324Iso_ofLp] using hp₄
    have hnorm : ‖g u₁‖ = 1 := by simp [g, h1]
    have hsq : ((g u₁).ofLp 1) ^ 2 = 1 := by
      have hn2 : ‖g u₁‖ ^ 2 = ∑ k : Fin 7, ((g u₁).ofLp k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm, one_pow, Fin.sum_univ_seven, hw 0 (by decide), hw 2 (by decide), hw 3 (by decide),
        hw 4 (by decide), hw 5 (by decide), hw 6 (by decide)] at hn2; linarith
    have hw1 : (g u₁).ofLp 1 = 1 := by nlinarith only [hw1_nn, hsq]
    ext k; fin_cases k <;> simp [stdBasis7_ofLp_lf, hw, hw1]

private def g2Cross (φ : SmoothForm I M ℝ 3) (y : M) (u v : TangentSpace I y) :
    TangentSpace I y :=
  Riemannian.Tensor.rieszDual (I := I) y ((φ.1 y).toContinuousLinearMap ![u, v, 0] 2)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma inner_g2Cross (φ : SmoothForm I M ℝ 3) (y : M) (u v w : TangentSpace I y) :
    inner ℝ (g2Cross φ y u v) w = φ.1 y ![u, v, w] := by
  rw [g2Cross, Riemannian.Tensor.inner_rieszDual,
    ContinuousAlternatingMap.toContinuousLinearMap_apply]
  congr 1; funext r; fin_cases r <;> rfl

private lemma contMDiffAt_g2Cross (φ : SmoothForm I M ℝ 3) (a : M) {y : M}
    (hy : y ∈ (chartAt H a).source) {U V : Π z : M, TangentSpace I z}
    (hU : CMDiffAt ∞ (T% U) y) (hV : CMDiffAt ∞ (T% V) y) :
    CMDiffAt ∞ (T% (fun z ↦ g2Cross φ z (U z) (V z))) y := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  refine Riemannian.Tensor.contMDiffAt_rieszDual (I := I) (n := ∞) a hy fun j ↦ ?_
  have hcf : CMDiffAt ∞ (T% (Riemannian.Tensor.chartLocalFrame (I := I) a j)) y := by
    have hon := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) a j
    rw [TangentBundle.trivializationAt_baseSet] at hon
    exact hon.contMDiffAt ((chartAt H a).open_source.mem_nhds hy)
  have hev := (φ.contMDiff y).continuousAlternatingMap_bundle_apply (b := id)
    (v := fun r z ↦ ![U, V, Riemannian.Tensor.chartLocalFrame (I := I) a j] r z)
    (fun r ↦ by fin_cases r <;> assumption)
  have hx := ((Bundle.contMDiffAt_totalSpace_iff (IM := I) (IB := I) (n := ∞)).mp hev).2
  have hfn : (fun z ↦ ((φ.1 z).toContinuousLinearMap ![U z, V z, 0] 2)
        (Riemannian.Tensor.chartLocalFrame (I := I) a j z)) =
      fun z ↦ φ.1 z (fun r ↦ ![U, V, Riemannian.Tensor.chartLocalFrame (I := I) a j] r z) := by
    funext z; rw [ContinuousAlternatingMap.toContinuousLinearMap_apply]
    congr 1; funext r; fin_cases r <;> rfl
  rw [hfn]; simpa [Bundle.Trivial.eq_trivialization] using hx

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma g2Cross_apply_iso {y : M} {φ : SmoothForm I M ℝ 3}
    (G : TangentSpace I y ≃ₗᵢ[ℝ] V₇)
    (hG : φ.1 y = paperStdG2Form.compContinuousLinearMap G.toLinearIsometry.toContinuousLinearMap)
    {u v : TangentSpace I y} {a b c : Fin 7} (hu : G u = stdBasis7 a) (hv : G v = stdBasis7 b)
    (hphi : ∀ k : Fin 7, paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 k] =
      if k = c then 1 else 0) :
    G (g2Cross φ y u v) = stdBasis7 c := by
  refine _root_.ext_inner_right ℝ fun w ↦ ?_
  conv_lhs => rw [← G.apply_symm_apply w]
  rw [G.inner_map_map, inner_g2Cross, hG,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have harg : G.toLinearIsometry.toContinuousLinearMap ∘ ![u, v, G.symm w] =
      ![stdBasis7 a, stdBasis7 b, w] := by
    funext r; fin_cases r
    · exact hu
    · exact hv
    · exact G.apply_symm_apply w
  rw [harg]
  have hw := stdBasis7.sum_repr' w
  conv_lhs => rw [← hw]
  have hlin : paperStdG2Form ![stdBasis7 a, stdBasis7 b, ∑ k : Fin 7, inner ℝ (stdBasis7 k) w •
      stdBasis7 k] = ∑ k : Fin 7, inner ℝ (stdBasis7 k) w *
      paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 k] := by
    have hup (z : V₇) : ![stdBasis7 a, stdBasis7 b, z] =
        Function.update ![stdBasis7 a, stdBasis7 b, 0] 2 z := by funext r; fin_cases r <;> rfl
    rw [hup]; change paperStdG2Form.toAlternatingMap (Function.update _ 2 _) = _
    rw [paperStdG2Form.toAlternatingMap.map_update_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [paperStdG2Form.toAlternatingMap.map_update_smul, ← hup]; rfl
  rw [hlin]
  simp only [hphi, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    real_inner_comm]

private lemma paperStdG2Form_eval_lf (a b c : Fin 7) :
    paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 c] =
      ((det3Int 0 1 2 a b c + det3Int 0 3 4 a b c + det3Int 1 3 5 a b c + det3Int 2 3 6 a b c -
        det3Int 0 5 6 a b c + det3Int 1 4 6 a b c - det3Int 2 4 5 a b c : ℤ) : ℝ) := by
  rw [paperStdG2Form_eq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    stdBasisForm_apply_three, Int.cast_add, Int.cast_sub]

/-- Unconditional smooth local $G_2$-frame construction: every $G_2$-structure `(o, φ)` on an
oriented Riemannian $7$-manifold admits a smooth local oriented $G_2$-frame around every point,
constructed via Gram–Schmidt and the octonionic cross product `u ×_φ v`. -/
theorem exists_local_g2Frame {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsG2Structure o φ) (x₀ : M) :
    ∃ (u : Set M) (frame : Fin 7 → Π y : M, TangentSpace I y),
      x₀ ∈ u ∧ IsLocalG2Frame o φ u frame := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hx₀' := (isG2Structure_def o φ).1 hφ x₀
  rw [isG2Form_def] at hx₀'
  obtain ⟨e₀, _, he₀_φ⟩ := hx₀'
  let s₀ : Set M := (chartAt H x₀).source
  have hs₀_open : IsOpen s₀ := (chartAt H x₀).open_source
  have hx₀_s₀ : x₀ ∈ s₀ := mem_chart_source H x₀
  have hinOn {s : Set M} {U V : Π y : M, TangentSpace I y}
      (hU : CMDiff[s] ∞ (T% U)) (hV : CMDiff[s] ∞ (T% V)) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (U y) (V y)) s :=
    ContMDiffOn.inner_bundle (IB := I) (n := ∞) (F := E) (E := fun x : M ↦ TangentSpace I x) hU hV
  have hinAt {y : M} {U V : Π z : M, TangentSpace I z}
      (hU : CMDiffAt ∞ (T% U) y) (hV : CMDiffAt ∞ (T% V) y) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ inner ℝ (U z) (V z)) y :=
    ContMDiffAt.inner_bundle (IB := I) (n := ∞) (F := E) (E := fun x : M ↦ TangentSpace I x) hU hV
  let extW (v : TangentSpace I x₀) (y : M) : TangentSpace I y :=
    ∑ j : Fin (finrank ℝ E), inner ℝ (Riemannian.Tensor.chartDualFrame (I := I) x₀ j x₀) v •
      Riemannian.Tensor.chartLocalFrame (I := I) x₀ j y
  have hextW_cmd (v : TangentSpace I x₀) : CMDiff[s₀] ∞ (T% (extW v)) := by
    refine ContMDiffOn.sum_section fun j _ ↦ contMDiffOn_const.smul_section ?_
    simpa only [TangentBundle.trivializationAt_baseSet] using
      Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x₀ j
  have hextW_x₀ (v : TangentSpace I x₀) : extW v x₀ = v :=
    (Riemannian.Tensor.sum_inner_chartDualFrame_smul (I := I) x₀ hx₀_s₀ v).1
  let normSec (V : Π y : M, TangentSpace I y) (y : M) : TangentSpace I y :=
    (Real.sqrt (inner ℝ (V y) (V y)))⁻¹ • V y
  have hnorm_cmd {V : Π y : M, TangentSpace I y} {y : M} (hV : CMDiffAt ∞ (T% V) y)
      (hpos : 0 < inner ℝ (V y) (V y)) : CMDiffAt ∞ (T% (normSec V)) y := by
    have hsq : ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ Real.sqrt (inner ℝ (V z) (V z))) y :=
      (Real.contDiffAt_sqrt (ne_of_gt hpos)).contMDiffAt.comp y (hinAt hV hV)
    exact (hsq.inv₀ (Real.sqrt_pos.2 hpos).ne').smul_section hV
  have hnorm_unit {V : Π y : M, TangentSpace I y} {y : M} (hpos : 0 < inner ℝ (V y) (V y)) :
      inner ℝ (normSec V y) (normSec V y) = 1 := by
    simp only [normSec, real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  let W₀ := extW (e₀.symm (stdBasis7 0))
  let W₁ := extW (e₀.symm (stdBasis7 1))
  let W₃ := extW (e₀.symm (stdBasis7 3))
  let u₀ : Set M := s₀ ∩ {y | 0 < inner ℝ (W₀ y) (W₀ y)}
  have hu₀_open : IsOpen u₀ :=
    (hinOn (hextW_cmd _) (hextW_cmd _)).continuousOn.isOpen_inter_preimage hs₀_open isOpen_Ioi
  have hx₀_u₀ : x₀ ∈ u₀ := ⟨hx₀_s₀, by simp [W₀, hextW_x₀]⟩
  let E₀ := normSec W₀
  have hE₀_cmd : CMDiff[u₀] ∞ (T% E₀) := fun y hy ↦
    (hnorm_cmd ((hextW_cmd _).contMDiffAt (hs₀_open.mem_nhds hy.1)) hy.2).contMDiffWithinAt
  let V₁ : Π y : M, TangentSpace I y := fun y ↦ W₁ y - inner ℝ (W₁ y) (E₀ y) • E₀ y
  have hV₁_cmd : CMDiff[u₀] ∞ (T% V₁) :=
    ((hextW_cmd _).mono Set.inter_subset_left).sub_section
      ((hinOn ((hextW_cmd _).mono Set.inter_subset_left) hE₀_cmd).smul_section hE₀_cmd)
  let u₁ : Set M := u₀ ∩ {y | 0 < inner ℝ (V₁ y) (V₁ y)}
  have hu₁_open : IsOpen u₁ :=
    (hinOn hV₁_cmd hV₁_cmd).continuousOn.isOpen_inter_preimage hu₀_open isOpen_Ioi
  have hE₀_x₀ : E₀ x₀ = e₀.symm (stdBasis7 0) := by simp [E₀, normSec, W₀, hextW_x₀]
  have hV₁_x₀ : V₁ x₀ = e₀.symm (stdBasis7 1) := by
    have h01 : inner ℝ (e₀.symm (stdBasis7 1)) (e₀.symm (stdBasis7 0)) = 0 := by
      rw [LinearIsometryEquiv.inner_map_map]; exact orthonormal_iff_ite.1 stdBasis7.orthonormal 1 0
    simp [V₁, W₁, hextW_x₀, hE₀_x₀, h01]
  have hx₀_u₁ : x₀ ∈ u₁ := ⟨hx₀_u₀, by simp [hV₁_x₀]⟩
  let E₁ := normSec V₁
  have hE₁_cmd : CMDiff[u₁] ∞ (T% E₁) := fun y hy ↦
    (hnorm_cmd (hV₁_cmd.contMDiffAt (hu₀_open.mem_nhds hy.1)) hy.2).contMDiffWithinAt
  let E₂ : Π y : M, TangentSpace I y := fun y ↦ g2Cross φ y (E₀ y) (E₁ y)
  have hE₂_cmd : CMDiff[u₁] ∞ (T% E₂) := fun y hy ↦
    (contMDiffAt_g2Cross φ x₀ hy.1.1 (hE₀_cmd.contMDiffAt (hu₀_open.mem_nhds hy.1))
      (hE₁_cmd.contMDiffAt (hu₁_open.mem_nhds hy))).contMDiffWithinAt
  let V₃ : Π y : M, TangentSpace I y := fun y ↦
    W₃ y - inner ℝ (W₃ y) (E₀ y) • E₀ y - inner ℝ (W₃ y) (E₁ y) • E₁ y -
      inner ℝ (W₃ y) (E₂ y) • E₂ y
  have hW₃_u₁ : CMDiff[u₁] ∞ (T% W₃) :=
    (hextW_cmd _).mono (Set.inter_subset_left.trans Set.inter_subset_left)
  have hE₀_u₁ : CMDiff[u₁] ∞ (T% E₀) := hE₀_cmd.mono Set.inter_subset_left
  have hV₃_cmd : CMDiff[u₁] ∞ (T% V₃) :=
    ((hW₃_u₁.sub_section ((hinOn hW₃_u₁ hE₀_u₁).smul_section hE₀_u₁)).sub_section
      ((hinOn hW₃_u₁ hE₁_cmd).smul_section hE₁_cmd)).sub_section
      ((hinOn hW₃_u₁ hE₂_cmd).smul_section hE₂_cmd)
  let u : Set M := u₁ ∩ {y | 0 < inner ℝ (V₃ y) (V₃ y)}
  have hu_open : IsOpen u :=
    (hinOn hV₃_cmd hV₃_cmd).continuousOn.isOpen_inter_preimage hu₁_open isOpen_Ioi
  have hphi_tab (a b c : Fin 7)
      (hchk : ∀ k : Fin 7,
        det3Int 0 1 2 a b k + det3Int 0 3 4 a b k + det3Int 1 3 5 a b k + det3Int 2 3 6 a b k -
          det3Int 0 5 6 a b k + det3Int 1 4 6 a b k - det3Int 2 4 5 a b k =
          if k = c then 1 else 0) :
      ∀ k : Fin 7, paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 k] =
        if k = c then 1 else 0 := fun k ↦ by
    rw [paperStdG2Form_eval_lf, hchk k]; split_ifs <;> simp
  have hp01 : ∀ k : Fin 7, paperStdG2Form ![stdBasis7 0, stdBasis7 1, stdBasis7 k] =
      if k = 2 then 1 else 0 := hphi_tab 0 1 2 (by decide)
  have hp03 : ∀ k : Fin 7, paperStdG2Form ![stdBasis7 0, stdBasis7 3, stdBasis7 k] =
      if k = 4 then 1 else 0 := hphi_tab 0 3 4 (by decide)
  have hp13 : ∀ k : Fin 7, paperStdG2Form ![stdBasis7 1, stdBasis7 3, stdBasis7 k] =
      if k = 5 then 1 else 0 := hphi_tab 1 3 5 (by decide)
  have hp23 : ∀ k : Fin 7, paperStdG2Form ![stdBasis7 2, stdBasis7 3, stdBasis7 k] =
      if k = 6 then 1 else 0 := hphi_tab 2 3 6 (by decide)
  have hE₁_x₀ : E₁ x₀ = e₀.symm (stdBasis7 1) := by simp [E₁, normSec, hV₁_x₀]
  have hE₂_x₀ : E₂ x₀ = e₀.symm (stdBasis7 2) :=
    e₀.injective <| by
      rw [e₀.apply_symm_apply]
      exact g2Cross_apply_iso e₀ he₀_φ (by rw [hE₀_x₀, e₀.apply_symm_apply])
        (by rw [hE₁_x₀, e₀.apply_symm_apply]) hp01
  have hV₃_x₀ : V₃ x₀ = e₀.symm (stdBasis7 3) := by
    have horth0 (i : Fin 7) (hi : i ≠ 3) :
        inner ℝ (e₀.symm (stdBasis7 3)) (e₀.symm (stdBasis7 i)) = 0 := by
      rw [LinearIsometryEquiv.inner_map_map, orthonormal_iff_ite.1 stdBasis7.orthonormal 3 i]
      simp [hi.symm]
    simp [V₃, W₃, hextW_x₀, hE₀_x₀, hE₁_x₀, hE₂_x₀, horth0 0 (by decide), horth0 1 (by decide),
      horth0 2 (by decide)]
  have hx₀_u : x₀ ∈ u := ⟨hx₀_u₁, by simp [hV₃_x₀]⟩
  let E₃ := normSec V₃
  have hE₃_cmd : CMDiff[u] ∞ (T% E₃) := fun y hy ↦
    (hnorm_cmd (hV₃_cmd.contMDiffAt (hu₁_open.mem_nhds hy.1)) hy.2).contMDiffWithinAt
  let E₄ : Π y : M, TangentSpace I y := fun y ↦ g2Cross φ y (E₀ y) (E₃ y)
  let E₅ : Π y : M, TangentSpace I y := fun y ↦ g2Cross φ y (E₁ y) (E₃ y)
  let E₆ : Π y : M, TangentSpace I y := fun y ↦ g2Cross φ y (E₂ y) (E₃ y)
  let frame : Fin 7 → Π y : M, TangentSpace I y := ![E₀, E₁, E₂, E₃, E₄, E₅, E₆]
  have hframe_cmd : ∀ i : Fin 7, CMDiff[u] ∞ (T% (frame i)) := fun i ↦ by
    have h0 : CMDiff[u] ∞ (T% E₀) := hE₀_u₁.mono Set.inter_subset_left
    have h1 : CMDiff[u] ∞ (T% E₁) := hE₁_cmd.mono Set.inter_subset_left
    have h2 : CMDiff[u] ∞ (T% E₂) := hE₂_cmd.mono Set.inter_subset_left
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact hE₃_cmd
    · exact fun y hy ↦ (contMDiffAt_g2Cross φ x₀ hy.1.1.1 (h0.contMDiffAt (hu_open.mem_nhds hy))
        (hE₃_cmd.contMDiffAt (hu_open.mem_nhds hy))).contMDiffWithinAt
    · exact fun y hy ↦ (contMDiffAt_g2Cross φ x₀ hy.1.1.1 (h1.contMDiffAt (hu_open.mem_nhds hy))
        (hE₃_cmd.contMDiffAt (hu_open.mem_nhds hy))).contMDiffWithinAt
    · exact fun y hy ↦ (contMDiffAt_g2Cross φ x₀ hy.1.1.1 (h2.contMDiffAt (hu_open.mem_nhds hy))
        (hE₃_cmd.contMDiffAt (hu_open.mem_nhds hy))).contMDiffWithinAt
  have hpoint (y : M) (hy : y ∈ u) :
      ∃ G : TangentSpace I y ≃ₗᵢ[ℝ] V₇,
        (let _ := o.fact_finrank_tangentSpace y
         _root_.Orientation.map (Fin 7) G.toLinearEquiv (o.orientationAt y) = stdOrientation7) ∧
        φ.1 y = paperStdG2Form.compContinuousLinearMap G.toLinearIsometry.toContinuousLinearMap ∧
        ∀ k : Fin 7, frame k y = G.symm (stdBasis7 k) := by
    have hy' := (isG2Structure_def o φ).1 hφ y
    rw [isG2Form_def] at hy'
    obtain ⟨ey, hey_or, hey_φ⟩ := hy'
    have hE₀1 : inner ℝ (E₀ y) (E₀ y) = 1 := hnorm_unit hy.1.1.2
    have h0n : ‖ey (E₀ y)‖ = 1 := by
      rw [ey.norm_map, norm_eq_sqrt_real_inner, hE₀1, Real.sqrt_one]
    have h1n : ‖ey (E₁ y)‖ = 1 := by
      rw [ey.norm_map, norm_eq_sqrt_real_inner, hnorm_unit hy.1.2, Real.sqrt_one]
    have h01 : inner ℝ (ey (E₀ y)) (ey (E₁ y)) = 0 := by
      rw [ey.inner_map_map, real_inner_comm]
      simp only [E₁, normSec, V₁, real_inner_smul_left, inner_sub_left, hE₀1, mul_one, sub_self,
        mul_zero]
    obtain ⟨g₁₂, hg₁₂_or, hg₁₂_φ, hg₁₂_0, hg₁₂_1⟩ := g2_transitivity_pair _ _ h0n h1n h01
    let H := ey.trans g₁₂
    have hH0 : H (E₀ y) = stdBasis7 0 := hg₁₂_0
    have hH1 : H (E₁ y) = stdBasis7 1 := hg₁₂_1
    have hH_or : let _ := o.fact_finrank_tangentSpace y
        _root_.Orientation.map (Fin 7) H.toLinearEquiv (o.orientationAt y) = stdOrientation7 := by
      dsimp only; let _ := o.fact_finrank_tangentSpace y
      change _root_.Orientation.map (Fin 7) (ey.toLinearEquiv.trans g₁₂.toLinearEquiv) _ = _
      rw [_root_.Orientation.map_trans, hey_or, hg₁₂_or]
    have hH_φ : φ.1 y =
        paperStdG2Form.compContinuousLinearMap H.toLinearIsometry.toContinuousLinearMap := by
      rw [hey_φ]; ext v
      exact (congrArg (fun α : Ω[3] ↦ α (fun r ↦ ey (v r))) hg₁₂_φ).symm
    have hH2 : H (E₂ y) = stdBasis7 2 := g2Cross_apply_iso H hH_φ hH0 hH1 hp01
    have horth012 : ∀ a b : Fin 3, inner ℝ (![E₀ y, E₁ y, E₂ y] a) (![E₀ y, E₁ y, E₂ y] b) =
        if a = b then 1 else 0 := fun a b ↦ by
      rw [← H.inner_map_map]
      fin_cases a <;> fin_cases b <;>
        simp [hH0, hH1, hH2, orthonormal_iff_ite.1 stdBasis7.orthonormal]
    have h3_orth (r : Fin 3) : inner ℝ (E₃ y) (![E₀ y, E₁ y, E₂ y] r) = 0 := by
      have h00 : inner ℝ (E₀ y) (E₀ y) = 1 := horth012 0 0
      have h01' : inner ℝ (E₀ y) (E₁ y) = 0 := horth012 0 1
      have h02 : inner ℝ (E₀ y) (E₂ y) = 0 := horth012 0 2
      have h10 : inner ℝ (E₁ y) (E₀ y) = 0 := horth012 1 0
      have h11 : inner ℝ (E₁ y) (E₁ y) = 1 := horth012 1 1
      have h12 : inner ℝ (E₁ y) (E₂ y) = 0 := horth012 1 2
      have h20 : inner ℝ (E₂ y) (E₀ y) = 0 := horth012 2 0
      have h21 : inner ℝ (E₂ y) (E₁ y) = 0 := horth012 2 1
      have h22 : inner ℝ (E₂ y) (E₂ y) = 1 := horth012 2 2
      fin_cases r
      · change inner ℝ (E₃ y) (E₀ y) = 0
        simp only [E₃, normSec, V₃, real_inner_smul_left, inner_sub_left, h00, h10, h20]; ring
      · change inner ℝ (E₃ y) (E₁ y) = 0
        simp only [E₃, normSec, V₃, real_inner_smul_left, inner_sub_left, h01', h11, h21]; ring
      · change inner ℝ (E₃ y) (E₂ y) = 0
        simp only [E₃, normSec, V₃, real_inner_smul_left, inner_sub_left, h02, h12, h22]; ring
    let w₃ := H (E₃ y)
    have hw₃0 : w₃.ofLp 0 = 0 := by
      rw [← inner_stdBasis7_left_lf, ← hH0, H.inner_map_map, real_inner_comm]; exact h3_orth 0
    have hw₃1 : w₃.ofLp 1 = 0 := by
      rw [← inner_stdBasis7_left_lf, ← hH1, H.inner_map_map, real_inner_comm]; exact h3_orth 1
    have hw₃2 : w₃.ofLp 2 = 0 := by
      rw [← inner_stdBasis7_left_lf, ← hH2, H.inner_map_map, real_inner_comm]; exact h3_orth 2
    have hw₃_sq : w₃.ofLp 3 ^ 2 + w₃.ofLp 4 ^ 2 + w₃.ofLp 5 ^ 2 + w₃.ofLp 6 ^ 2 = 1 := by
      have hn : ‖w₃‖ ^ 2 = 1 := by
        rw [H.norm_map, norm_eq_sqrt_real_inner, hnorm_unit hy.2, Real.sqrt_one, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_seven] at hn
      simp [Real.norm_eq_abs, sq_abs, hw₃0, hw₃1, hw₃2] at hn; linarith
    let g₃ := quatIso (w₃.ofLp 3) (w₃.ofLp 4) (w₃.ofLp 5) (w₃.ofLp 6) hw₃_sq
    let G := H.trans g₃
    have hG_or : let _ := o.fact_finrank_tangentSpace y
        _root_.Orientation.map (Fin 7) G.toLinearEquiv (o.orientationAt y) = stdOrientation7 := by
      dsimp only; let _ := o.fact_finrank_tangentSpace y
      change _root_.Orientation.map (Fin 7) (H.toLinearEquiv.trans g₃.toLinearEquiv) _ = _
      rw [_root_.Orientation.map_trans, hH_or]
      exact block4Iso_map_orientation _ _ _ _ (quatMat_det hw₃_sq)
    have hG_φ : φ.1 y =
        paperStdG2Form.compContinuousLinearMap G.toLinearIsometry.toContinuousLinearMap := by
      rw [hH_φ]; ext v
      exact (congrArg (fun α : Ω[3] ↦ α (fun r ↦ H (v r)))
        (quatIso_preserves_phi _ _ _ _ hw₃_sq)).symm
    have hG0 : G (E₀ y) = stdBasis7 0 := by
      ext k; change (g₃ (H (E₀ y))).ofLp k = _; rw [hH0]
      fin_cases k <;> simp [g₃, quatIso_ofLp, stdBasis7_ofLp_lf]
    have hG1 : G (E₁ y) = stdBasis7 1 := by
      ext k; change (g₃ (H (E₁ y))).ofLp k = _; rw [hH1]
      fin_cases k <;> simp [g₃, quatIso_ofLp, stdBasis7_ofLp_lf]
    have hG2 : G (E₂ y) = stdBasis7 2 := by
      ext k; change (g₃ (H (E₂ y))).ofLp k = _; rw [hH2]
      fin_cases k <;> simp [g₃, quatIso_ofLp, stdBasis7_ofLp_lf]
    have hG3 : G (E₃ y) = stdBasis7 3 := by
      ext k; change (g₃ w₃).ofLp k = _
      fin_cases k <;>
        simp only [g₃, quatIso_ofLp, stdBasis7_ofLp_lf, hw₃0, hw₃1, hw₃2, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
        (first | ring1 | linear_combination hw₃_sq)
    have hG4 : G (E₄ y) = stdBasis7 4 := g2Cross_apply_iso G hG_φ hG0 hG3 hp03
    have hG5 : G (E₅ y) = stdBasis7 5 := g2Cross_apply_iso G hG_φ hG1 hG3 hp13
    have hG6 : G (E₆ y) = stdBasis7 6 := g2Cross_apply_iso G hG_φ hG2 hG3 hp23
    refine ⟨G, hG_or, hG_φ, fun k ↦ G.injective ?_⟩
    rw [G.apply_symm_apply]; fin_cases k <;> assumption
  refine ⟨u, frame, hx₀_u, ⟨hu_open, hframe_cmd, fun y hy i j ↦ ?_, fun y hy ↦ ?_⟩,
    fun y hy a b c ↦ ?_⟩
  · obtain ⟨G, _, _, hGk⟩ := hpoint y hy
    rw [hGk i, hGk j, G.symm.inner_map_map]; exact orthonormal_iff_ite.1 stdBasis7.orthonormal i j
  · obtain ⟨G, hG_or, _, hGk⟩ := hpoint y hy
    rw [show (fun i ↦ frame i y) = fun i ↦ G.symm (stdBasis7 i) from funext hGk]
    exact riemannianVolumeForm_eq_one_of_coframeIso G hG_or
  · obtain ⟨G, _, hG_φ, hGk⟩ := hpoint y hy
    rw [hG_φ, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext r; fin_cases r <;> simp [hGk]

end LocalG2Frame

end Papers.arxiv_2102_05578
end
end
