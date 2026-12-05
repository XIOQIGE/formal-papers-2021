module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
public import Papers.arxiv_2107_14421.PerturbationRotation
public import PaperLib.Combinatorics.SpectralGraph.PrincipalRatio
public import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Perturbation Stability for Regular Graphs with Large Additive Spectral Gap

Formalization of Section 6.2 of Yueheng Zhang, "On the principal eigenvector of a graph"
(`arXiv:2107.14421`): Riccati fixed-point construction, rotated-basis representation of the
perturbed principal eigenvector (`principalEigenvector_eq_rotatedUnitVec_of_perturb`), and
single-edge perturbation stability of `principalRatio` for connected $d$-regular graphs with
$\delta = a(G) > (2 / c)\sqrt{n} + 2$ ($0 < c < 1$), using only standard Lean axioms. Main theorems:
`principalEigenvector_eq_rotatedUnitVec_of_perturb`, `remote_2_addEdge`, `remote_2_delEdge`,
`remote_2`, and non-vacuity witness `remote_2_bipartite_witness`.
-/

public section

namespace Papers.arxiv_2107_14421

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 3. Riccati Equation and Orthogonal Subspace Eigenbasis -/

section RiccatiAndEigenbasis

private lemma dotProduct_nonneg_self {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- The Riccati linear-part matrix `M := (d + e₁₁) • 1 - L - E₂₂`. -/
def riccatiMat {ι : Type*} [DecidableEq ι]
    (d e₁₁ : ℝ) (L E₂₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ := (d + e₁₁) • 1 - L - E₂₂

/-- Definitional unfolding of `riccatiMat`. -/
theorem riccatiMat_def {ι : Type*} [DecidableEq ι]
    (d e₁₁ : ℝ) (L E₂₂ : Matrix ι ι ℝ) :
    riccatiMat d e₁₁ L E₂₂ = (d + e₁₁) • 1 - L - E₂₂ := by rfl

/-- Symmetry of `riccatiMat`. -/
theorem riccatiMat_isSymm {ι : Type*} [DecidableEq ι]
    {d e₁₁ : ℝ} {L E₂₂ : Matrix ι ι ℝ} (hL : L.IsSymm) (hE : E₂₂.IsSymm) :
    (riccatiMat d e₁₁ L E₂₂).IsSymm := by
  rw [riccatiMat_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, hL, hE]

/-- Proposition `L684` (orthogonality part): if `M *ᵥ p = e₂₁ - (e₂₁ ⬝ᵥ p) • p`, then
`Y_tildeᵀ *ᵥ ((A + E) *ᵥ x_tilde) = 0`. -/
theorem rotatedOrthoCols_transpose_mulVec_add_perturb {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {A E : Matrix V V ℝ} (hA : A.IsSymm) (hE : E.IsSymm)
    {d : ℝ} {x : V → ℝ} {Y : Matrix V ι ℝ}
    (hAx : A *ᵥ x = d • x) (hx : x ⬝ᵥ x = 1) (hYx : Yᵀ *ᵥ x = 0) {p : ι → ℝ}
    (hricc : riccatiMat d (x ⬝ᵥ (E *ᵥ x)) (Yᵀ * A * Y) (Yᵀ * E * Y) *ᵥ p =
      Yᵀ *ᵥ (E *ᵥ x) - ((Yᵀ *ᵥ (E *ᵥ x)) ⬝ᵥ p) • p) :
    (rotatedOrthoCols x Y p)ᵀ *ᵥ ((A + E) *ᵥ rotatedUnitVec x Y p) = 0 := by
  let e₁₁ := x ⬝ᵥ (E *ᵥ x); let e₂₁ := Yᵀ *ᵥ (E *ᵥ x)
  let L := Yᵀ * A * Y; let E₂₂ := Yᵀ * E * Y
  have hY_part : Yᵀ *ᵥ ((A + E) *ᵥ (x + Y *ᵥ p)) = L *ᵥ p + e₂₁ + E₂₂ *ᵥ p := by
    rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_add, Matrix.mulVec_add, hAx, Matrix.mulVec_smul, hYx, smul_zero, zero_add]
    simp only [L, e₂₁, E₂₂, Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
  have hxA : x ⬝ᵥ (A *ᵥ (Y *ᵥ p)) = 0 := by
    rw [dotProduct_mulVec_eq_transpose, hA.eq, hAx, smul_dotProduct, smul_eq_mul,
      dotProduct_mulVec_eq_transpose, hYx, zero_dotProduct, mul_zero]
  have hx_part : x ⬝ᵥ ((A + E) *ᵥ (x + Y *ᵥ p)) = d + e₁₁ + e₂₁ ⬝ᵥ p := by
    have hxE : x ⬝ᵥ (E *ᵥ (Y *ᵥ p)) = e₂₁ ⬝ᵥ p := by
      rw [dotProduct_mulVec_eq_transpose, hE.eq, dotProduct_mulVec_eq_transpose]
    rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, hAx, dotProduct_add,
      dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, hx, mul_one, hxA, add_zero,
      hxE]
    dsimp only [e₁₁]; ring
  have hsub : (Yᵀ - Matrix.vecMulVec p x) *ᵥ ((A + E) *ᵥ (x + Y *ᵥ p)) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, hY_part, hx_part]
    have hricc' : ((d + e₁₁) • (1 : Matrix ι ι ℝ) - L - E₂₂) *ᵥ p = e₂₁ - (e₂₁ ⬝ᵥ p) • p := by
      simpa only [riccatiMat_def] using hricc
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hricc'
    ext i; have hi := congrFun hricc' i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  rw [rotatedOrthoCols_def, rotatedUnitVec_def, Matrix.transpose_mul,
    invSqrtOneAddVecMulVec_isSymm p, Matrix.transpose_sub, Matrix.transpose_vecMulVec,
    Matrix.mulVec_smul, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero,
    smul_zero]

/-- Proposition `L684` (eigenvector conclusion): when `Fintype.card V = Fintype.card ι + 1`,
any solution `p` of the Riccati equation yields an eigenvector `rotatedUnitVec x Y p` of
`A + E`. -/
theorem isEigenvector_add_of_riccati {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card V = Fintype.card ι + 1)
    {A E : Matrix V V ℝ} (hA : A.IsSymm) (hE : E.IsSymm) {d : ℝ} {x : V → ℝ}
    {Y : Matrix V ι ℝ} (hAx : A *ᵥ x = d • x) (hx : x ⬝ᵥ x = 1) (hYY : Yᵀ * Y = 1)
    (hYx : Yᵀ *ᵥ x = 0) {p : ι → ℝ}
    (hricc : riccatiMat d (x ⬝ᵥ (E *ᵥ x)) (Yᵀ * A * Y) (Yᵀ * E * Y) *ᵥ p =
      Yᵀ *ᵥ (E *ᵥ x) - ((Yᵀ *ᵥ (E *ᵥ x)) ⬝ᵥ p) • p) :
    (A + E) *ᵥ rotatedUnitVec x Y p =
      (rotatedUnitVec x Y p ⬝ᵥ ((A + E) *ᵥ rotatedUnitVec x Y p)) • rotatedUnitVec x Y p := by
  classical
  let x' := rotatedUnitVec x Y p; let Y' := rotatedOrthoCols x Y p; let w := (A + E) *ᵥ x'
  calc w = (1 : Matrix V V ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
    _ = (Matrix.vecMulVec x' x' + Y' * Y'ᵀ) *ᵥ w := by
        rw [rotatedBasis_completeness hcard hx hYY hYx p]
    _ = (x' ⬝ᵥ w) • x' + Y' *ᵥ (Y'ᵀ *ᵥ w) := by
        rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, ← Matrix.mulVec_mulVec]
    _ = (x' ⬝ᵥ w) • x' := by
        rw [rotatedOrthoCols_transpose_mulVec_add_perturb hA hE hAx hx hYx hricc,
          Matrix.mulVec_zero, add_zero]

/-- On a nontrivial `d`-regular graph `G`, construct an orthonormal eigenbasis `Y` on `1⊥`
diagonalizing `G.adjMatrix ℝ` with eigenvalues `λ_i ≤ d - G.algebraicConnectivity`. -/
theorem exists_eigenbasis_perp_one {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    let n := Fintype.card V
    let x : V → ℝ := fun _ ↦ 1 / Real.sqrt n
    ∃ (Y : Matrix V (Fin (n - 1)) ℝ) (lam : Fin (n - 1) → ℝ),
      x ⬝ᵥ x = 1 ∧ G.adjMatrix ℝ *ᵥ x = (d : ℝ) • x ∧ Yᵀ * Y = 1 ∧ Yᵀ *ᵥ x = 0 ∧
      Yᵀ * G.adjMatrix ℝ * Y = Matrix.diagonal lam ∧
      (∀ i, lam i ≤ (d : ℝ) - G.algebraicConnectivity) := by
  classical
  intro n x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hx_dot : x ⬝ᵥ x = 1 := by
    simp only [dotProduct, x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
    have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le; field_simp; rw [hsq]
  have hAx : G.adjMatrix ℝ *ᵥ x = (d : ℝ) • x := by
    ext v; rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    simp [x, hd.degree_eq v]
  let xE : EuclideanSpace ℝ V := (EuclideanSpace.equiv V ℝ).symm x
  have hxE_ne : xE ≠ 0 := fun h0 ↦ by
    have hnorm : ‖xE‖ = 1 := by rw [norm_toLp_eq_sqrt_dotProduct, hx_dot, Real.sqrt_one]
    simp [h0] at hnorm
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ xE)ᗮ
  let TA := Matrix.toEuclideanLin (G.adjMatrix ℝ)
  have hTA_symm : TA.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hTA_xE : TA xE = (d : ℝ) • xE := by
    apply (EuclideanSpace.equiv V ℝ).injective; rw [map_smul]; exact hAx
  have hW_inv : ∀ w ∈ W, TA w ∈ W := fun w hw ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
    rw [hTA_symm w xE, hTA_xE, inner_smul_right, hw, mul_zero]
  let TW := TA.restrict hW_inv
  have hTW_symm : TW.IsSymmetric := hTA_symm.restrict_invariant hW_inv
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ xE)
    rw [finrank_span_singleton hxE_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW := hTW_symm.eigenvectorBasis hm; let lam := hTW_symm.eigenvalues hm
  let Y : Matrix V (Fin (n - 1)) ℝ := Matrix.of fun v i ↦ (bW i : EuclideanSpace ℝ V) v
  have hY_inner : ∀ i j, ∑ v : V, Y v i * Y v j =
      ⟪(bW i : EuclideanSpace ℝ V), (bW j : EuclideanSpace ℝ V)⟫_ℝ := fun i j ↦ by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  have hY_x : ∀ i, ∑ v : V, Y v i * x v = 0 := fun i ↦ by
    have horth : ⟪(bW i : EuclideanSpace ℝ V), xE⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW i).2
    rw [PiLp.inner_apply] at horth; rw [← horth]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  have hcol : ∀ j, G.adjMatrix ℝ *ᵥ (fun v ↦ Y v j) = lam j • (fun v ↦ Y v j) := fun j ↦
    congrArg (EuclideanSpace.equiv V ℝ)
      (congrArg Subtype.val (hTW_symm.apply_eigenvectorBasis hm j))
  refine ⟨Y, lam, hx_dot, hAx, ?_, ?_, ?_, ?_⟩
  · ext i j; rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
    rw [hY_inner i j]; exact orthonormal_iff_ite.mp bW.orthonormal i j
  · ext i; exact hY_x i
  · ext i j; rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hsum_j : (∑ v : V, Y v i * ∑ w : V, G.adjMatrix ℝ v w * Y w j) =
        lam j * ∑ v : V, Y v i * Y v j := by
      rw [show (∑ v : V, Y v i * ∑ w : V, G.adjMatrix ℝ v w * Y w j) =
          ∑ v : V, Y v i * (lam j * Y v j) from Finset.sum_congr rfl fun v _ ↦ by
        rw [show (∑ w, G.adjMatrix ℝ v w * Y w j) = (G.adjMatrix ℝ *ᵥ (fun w ↦ Y w j)) v from rfl,
          congrFun (hcol j) v, Pi.smul_apply, smul_eq_mul]]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_j, (hY_inner i j).trans (orthonormal_iff_ite.mp bW.orthonormal i j)]
    split_ifs with h <;> simp [h]
  · intro i; let y : V → ℝ := fun v ↦ Y v i
    have hy_sum : ∑ v : V, y v = 0 := by
      have hprod : (1 / Real.sqrt (n : ℝ)) * ∑ v : V, y v = 0 := by
        rw [Finset.mul_sum, ← hY_x i]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [y, x]; ring
      exact (mul_eq_zero.mp hprod).resolve_left (div_ne_zero one_ne_zero hsqrt_ne)
    have hy_dot : y ⬝ᵥ y = 1 :=
      (hY_inner i i).trans ((orthonormal_iff_ite.mp bW.orthonormal i i).trans (by simp))
    have hLy : G.lapMatrix ℝ *ᵥ y = ((d : ℝ) - lam i) • y := by
      ext v; rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, G.degMatrix_mulVec_apply,
        hd.degree_eq v, congrFun (hcol i) v, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]; ring
    have hgap := G.algebraicConnectivity_mul_sum_sq_le_lapMatrix hy_sum
    rw [show ∑ v : V, y v ^ 2 = 1 by simpa [dotProduct, sq] using hy_dot, mul_one, hLy,
      dotProduct_smul, smul_eq_mul, hy_dot, mul_one] at hgap; linarith

/-- Proposition `L698`: when `2 < δ`, `M := riccatiMat d e₁₁ (diagonal lam) E₂₂` is symmetric,
positive definite with `minEigenvalue ≥ δ - 2`, and `‖M⁻¹‖ ≤ (δ - 2)⁻¹`. -/
theorem riccatiMat_posDef_of_gap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d δ e₁₁ : ℝ} {lam : ι → ℝ} (hlam : ∀ i, lam i ≤ d - δ) (he11 : |e₁₁| ≤ 1)
    {E₂₂ : Matrix ι ι ℝ} (hEsym : E₂₂.IsSymm)
    (hE : ∀ z : ι → ℝ, (E₂₂ *ᵥ z) ⬝ᵥ (E₂₂ *ᵥ z) ≤ z ⬝ᵥ z) (hδ : 2 < δ) :
    let M := riccatiMat d e₁₁ (Matrix.diagonal lam) E₂₂
    M.IsSymm ∧ (∀ z : ι → ℝ, (δ - 2) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z)) ∧
      ∃ hM : M.PosDef, δ - 2 ≤ hM.isHermitian.minEigenvalue ∧ ‖M⁻¹‖ ≤ (δ - 2)⁻¹ := by
  intro M; have hMsym : M.IsSymm := riccatiMat_isSymm (Matrix.isSymm_diagonal lam) hEsym
  have hMquad : ∀ z : ι → ℝ, (δ - 2) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z) := fun z ↦ by
    have hL : z ⬝ᵥ (Matrix.diagonal lam *ᵥ z) ≤ (d - δ) * (z ⬝ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [show z i * (lam i * z i) = lam i * (z i * z i) by ring]
        exact mul_le_mul_of_nonneg_right (hlam i) (mul_self_nonneg _)
    have hEz : z ⬝ᵥ (E₂₂ *ᵥ z) ≤ z ⬝ᵥ z := (le_abs_self _).trans
      ((abs_dotProduct_le_sqrt_mul_sqrt z _).trans ((mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hE z)) (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (dotProduct_nonneg_self z))))
    have he11_lo : -1 ≤ e₁₁ := (abs_le.mp he11).1
    have hMexp : z ⬝ᵥ (M *ᵥ z) =
        (d + e₁₁) * (z ⬝ᵥ z) - z ⬝ᵥ (Matrix.diagonal lam *ᵥ z) - z ⬝ᵥ (E₂₂ *ᵥ z) := by
      simp only [M, riccatiMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hMexp]; nlinarith [dotProduct_nonneg_self z]
  have hMpos : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hMsym) ?_
    intro z hz
    have hne : z ⬝ᵥ z ≠ 0 := fun h ↦ hz (funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (z j))).mp h i
        (Finset.mem_univ i)))
    exact lt_of_lt_of_le (mul_pos (by linarith)
      (lt_of_le_of_ne (dotProduct_nonneg_self z) hne.symm)) (hMquad z)
  have hmin : δ - 2 ≤ hMpos.isHermitian.minEigenvalue := by
    obtain ⟨i, hi⟩ := hMpos.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    let v : ι → ℝ := ⇑(hMpos.isHermitian.eigenvectorBasis i)
    have hv1 : v ⬝ᵥ v = 1 := by
      have hnorm : ‖hMpos.isHermitian.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hMpos.isHermitian.eigenvectorBasis.norm_eq_one i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [v, dotProduct, Real.norm_eq_abs, sq] using hnorm
    have hMv : M *ᵥ v = hMpos.isHermitian.minEigenvalue • v := by
      rw [← hi]; exact hMpos.isHermitian.mulVec_eigenvectorBasis i
    have hq := hMquad v; rwa [hMv, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hq
  exact ⟨hMsym, hMquad, hMpos, hmin, by
    rw [hMpos.l2_opNorm_inv_eq_inv_minEigenvalue]; exact inv_anti₀ (by linarith) hmin⟩

/-- Under `δ > (2 / c) * √n + 2`, `‖M⁻¹‖ < c / (2 * √n)`. -/
theorem l2_opNorm_riccatiMat_inv_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {δ c : ℝ} {n : ℕ} (hn : 0 < n) (hc : 0 < c)
    (hδ : (2 / c) * Real.sqrt n + 2 < δ) (hnorm : ‖M⁻¹‖ ≤ (δ - 2)⁻¹) :
    ‖M⁻¹‖ < c / (2 * Real.sqrt n) := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  exact hnorm.trans_lt ((inv_strictAnti₀ (mul_pos (div_pos two_pos hc) hsq)
    (by linarith)).trans_eq (by field_simp))

end RiccatiAndEigenbasis

/-! ### 4. Fixed-Point Iteration `p_i`, `ξ_i`, and Convergence -/

section FixedPointIteration

/-- Fixed-point sequence `p₀ = 0`, `p_{i+1} = M⁻¹ (e₂₁ - (e₂₁ ⬝ᵥ p_i) p_i)`. -/
noncomputable def pSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (e₂₁ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => 0
  | i + 1 => M⁻¹ *ᵥ (e₂₁ - (e₂₁ ⬝ᵥ pSeq M e₂₁ i) • pSeq M e₂₁ i)

/-- Majorizing scalar sequence `ξ₀ = 0`, `ξ_{i+1} = η * (1 + ξ_i ^ 2) / θ`. -/
noncomputable def xiSeq (η θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => η * (1 + xiSeq η θ i ^ 2) / θ

/-- Fixed point `ξ* = 2 * η / (θ + √(θ² - 4 η²))`. -/
noncomputable def xiStar (η θ : ℝ) : ℝ := 2 * η / (θ + Real.sqrt (θ ^ 2 - 4 * η ^ 2))

private lemma xiStar_fixedPoint {η θ : ℝ} (hη : 0 ≤ η) (hθ : 0 < θ) (h2 : 2 * η ≤ θ) :
    η * (1 + xiStar η θ ^ 2) / θ = xiStar η θ := by
  have hdisc : 0 ≤ θ ^ 2 - 4 * η ^ 2 := by nlinarith
  set s := Real.sqrt (θ ^ 2 - 4 * η ^ 2); have hs_sq := Real.sq_sqrt hdisc
  have hden : θ + s ≠ 0 := by linarith [Real.sqrt_nonneg (θ ^ 2 - 4 * η ^ 2)]
  have hθ0 : θ ≠ 0 := hθ.ne'
  change η * (1 + (2 * η / (θ + s)) ^ 2) / θ = 2 * η / (θ + s); field_simp
  linear_combination η * hs_sq

private lemma xiSeq_nonneg {η θ : ℝ} (hη : 0 ≤ η) (hθ : 0 < θ) : ∀ i, 0 ≤ xiSeq η θ i
  | 0 => le_rfl
  | i + 1 => by dsimp only [xiSeq]; positivity

private lemma xiSeq_le_xiStar {η θ : ℝ} (hη : 0 ≤ η) (hθ : 0 < θ) (h2 : 2 * η ≤ θ) :
    ∀ i, xiSeq η θ i ≤ xiStar η θ
  | 0 => div_nonneg (mul_nonneg zero_le_two hη)
      (by linarith [Real.sqrt_nonneg (θ ^ 2 - 4 * η ^ 2)])
  | i + 1 => by
    have hsq := pow_le_pow_left₀ (xiSeq_nonneg hη hθ i) (xiSeq_le_xiStar hη hθ h2 i) 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hη) hθ.le).trans_eq
      (xiStar_fixedPoint hη hθ h2)

private lemma sqrt_dotProduct_pSeq_le_xiSeq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (e₂₁ : ι → ℝ) :
    ∀ i, Real.sqrt (pSeq M e₂₁ i ⬝ᵥ pSeq M e₂₁ i) ≤
      xiSeq (Real.sqrt (e₂₁ ⬝ᵥ e₂₁)) ‖M⁻¹‖⁻¹ i
  | 0 => by simp [pSeq, xiSeq]
  | i + 1 => by
    set η := Real.sqrt (e₂₁ ⬝ᵥ e₂₁); set θ := ‖M⁻¹‖⁻¹
    have hnorm_pos : 0 < ‖M⁻¹‖ := by
      rw [hM.l2_opNorm_inv_eq_inv_minEigenvalue]; exact inv_pos.mpr hM.minEigenvalue_pos
    have hθ_inv : θ⁻¹ = ‖M⁻¹‖ := inv_inv ‖M⁻¹‖
    have hi := sqrt_dotProduct_pSeq_le_xiSeq hM e₂₁ i
    have hpi_nn : 0 ≤ Real.sqrt (pSeq M e₂₁ i ⬝ᵥ pSeq M e₂₁ i) := Real.sqrt_nonneg _
    have hterm : Real.sqrt (((e₂₁ ⬝ᵥ pSeq M e₂₁ i) • pSeq M e₂₁ i) ⬝ᵥ
          ((e₂₁ ⬝ᵥ pSeq M e₂₁ i) • pSeq M e₂₁ i)) ≤ η * (pSeq M e₂₁ i ⬝ᵥ pSeq M e₂₁ i) := by
      rw [sqrt_dotProduct_smul]
      exact (mul_le_mul_of_nonneg_right (abs_dotProduct_le_sqrt_mul_sqrt e₂₁ _) hpi_nn).trans_eq
        (by rw [mul_assoc, Real.mul_self_sqrt (dotProduct_nonneg_self _)])
    have hsub : Real.sqrt ((e₂₁ - (e₂₁ ⬝ᵥ pSeq M e₂₁ i) • pSeq M e₂₁ i) ⬝ᵥ
          (e₂₁ - (e₂₁ ⬝ᵥ pSeq M e₂₁ i) • pSeq M e₂₁ i)) ≤ η * (1 + xiSeq η θ i ^ 2) := by
      have htri := sqrt_dotProduct_add_le e₂₁ (-((e₂₁ ⬝ᵥ pSeq M e₂₁ i) • pSeq M e₂₁ i))
      rw [← sub_eq_add_neg, neg_dotProduct, dotProduct_neg, neg_neg] at htri
      have hsq : pSeq M e₂₁ i ⬝ᵥ pSeq M e₂₁ i ≤ xiSeq η θ i ^ 2 := by
        rw [← Real.sq_sqrt (dotProduct_nonneg_self _)]; exact pow_le_pow_left₀ hpi_nn hi 2
      nlinarith [htri, hterm, mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (e₂₁ ⬝ᵥ e₂₁))]
    calc Real.sqrt (pSeq M e₂₁ (i + 1) ⬝ᵥ pSeq M e₂₁ (i + 1))
        ≤ ‖M⁻¹‖ * Real.sqrt ((e₂₁ - (e₂₁ ⬝ᵥ pSeq M e₂₁ i) • pSeq M e₂₁ i) ⬝ᵥ
            (e₂₁ - (e₂₁ ⬝ᵥ pSeq M e₂₁ i) • pSeq M e₂₁ i)) := by
          simpa only [pSeq] using sqrt_dotProduct_mulVec_le M⁻¹ _
      _ ≤ ‖M⁻¹‖ * (η * (1 + xiSeq η θ i ^ 2)) := mul_le_mul_of_nonneg_left hsub hnorm_pos.le
      _ = xiSeq η θ (i + 1) := by simp only [xiSeq, ← hθ_inv, div_eq_mul_inv]; ring

/-- Cauchy contraction step for `pSeq` in Euclidean norm:
`‖p_{i+2} - p_{i+1}‖₂ ≤ (4 η² / θ²) * ‖p_{i+1} - p_i‖₂`. -/
theorem pSeq_contraction {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (e₂₁ : ι → ℝ)
    (h2 : 2 * Real.sqrt (e₂₁ ⬝ᵥ e₂₁) ≤ ‖M⁻¹‖⁻¹) (i : ℕ) :
    Real.sqrt ((pSeq M e₂₁ (i + 2) - pSeq M e₂₁ (i + 1)) ⬝ᵥ
        (pSeq M e₂₁ (i + 2) - pSeq M e₂₁ (i + 1))) ≤
      (4 * (Real.sqrt (e₂₁ ⬝ᵥ e₂₁)) ^ 2 / (‖M⁻¹‖⁻¹) ^ 2) *
        Real.sqrt ((pSeq M e₂₁ (i + 1) - pSeq M e₂₁ i) ⬝ᵥ
          (pSeq M e₂₁ (i + 1) - pSeq M e₂₁ i)) := by
  set η := Real.sqrt (e₂₁ ⬝ᵥ e₂₁); set θ := ‖M⁻¹‖⁻¹; have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  have hnorm_pos : 0 < ‖M⁻¹‖ := by
    rw [hM.l2_opNorm_inv_eq_inv_minEigenvalue]; exact inv_pos.mpr hM.minEigenvalue_pos
  have hθ_pos : 0 < θ := inv_pos.mpr hnorm_pos; have hθ_inv : θ⁻¹ = ‖M⁻¹‖ := inv_inv ‖M⁻¹‖
  have hxi_le : xiStar η θ ≤ 2 * η / θ := div_le_div_of_nonneg_left
    (mul_nonneg zero_le_two hη_nn) hθ_pos (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  let a := pSeq M e₂₁ (i + 1); let b := pSeq M e₂₁ i
  have hbnd : ∀ k, Real.sqrt (pSeq M e₂₁ k ⬝ᵥ pSeq M e₂₁ k) ≤ 2 * η / θ := fun k ↦
    (sqrt_dotProduct_pSeq_le_xiSeq hM e₂₁ k).trans
      ((xiSeq_le_xiStar hη_nn hθ_pos h2 k).trans hxi_le)
  have hdiff : pSeq M e₂₁ (i + 2) - pSeq M e₂₁ (i + 1) =
      M⁻¹ *ᵥ (-((e₂₁ ⬝ᵥ a) • (a - b) + (e₂₁ ⬝ᵥ (a - b)) • b)) := by
    change M⁻¹ *ᵥ (e₂₁ - (e₂₁ ⬝ᵥ a) • a) - M⁻¹ *ᵥ (e₂₁ - (e₂₁ ⬝ᵥ b) • b) = _
    rw [← Matrix.mulVec_sub]; congr 1; ext k
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct_sub]; ring
  have hstep1 := sqrt_dotProduct_mulVec_le M⁻¹ (-((e₂₁ ⬝ᵥ a) • (a - b) + (e₂₁ ⬝ᵥ (a - b)) • b))
  rw [neg_dotProduct, dotProduct_neg, neg_neg] at hstep1
  have hd_nn : 0 ≤ Real.sqrt ((a - b) ⬝ᵥ (a - b)) := Real.sqrt_nonneg _
  have htri : Real.sqrt (((e₂₁ ⬝ᵥ a) • (a - b) + (e₂₁ ⬝ᵥ (a - b)) • b) ⬝ᵥ
        ((e₂₁ ⬝ᵥ a) • (a - b) + (e₂₁ ⬝ᵥ (a - b)) • b)) ≤
      (4 * η ^ 2 / θ) * Real.sqrt ((a - b) ⬝ᵥ (a - b)) := by
    have h1 := mul_le_mul_of_nonneg_right ((abs_dotProduct_le_sqrt_mul_sqrt e₂₁ a).trans
      (mul_le_mul_of_nonneg_left (hbnd (i + 1)) hη_nn)) hd_nn
    have h2' := mul_le_mul (abs_dotProduct_le_sqrt_mul_sqrt e₂₁ (a - b)) (hbnd i)
      (Real.sqrt_nonneg _) (mul_nonneg hη_nn hd_nn)
    have hadd := (sqrt_dotProduct_add_le ((e₂₁ ⬝ᵥ a) • (a - b)) ((e₂₁ ⬝ᵥ (a - b)) • b)).trans
      (by rw [sqrt_dotProduct_smul, sqrt_dotProduct_smul])
    linarith [show (η * (2 * η / θ)) * Real.sqrt ((a - b) ⬝ᵥ (a - b)) +
        (η * Real.sqrt ((a - b) ⬝ᵥ (a - b))) * (2 * η / θ) =
      (4 * η ^ 2 / θ) * Real.sqrt ((a - b) ⬝ᵥ (a - b)) by ring]
  have hfinal := hstep1.trans (mul_le_mul_of_nonneg_left htri hnorm_pos.le)
  have hθ_eq : ‖M⁻¹‖ * (4 * η ^ 2 / θ) = 4 * η ^ 2 / θ ^ 2 := by rw [← hθ_inv]; field_simp
  rw [← mul_assoc, hθ_eq] at hfinal; simpa only [hdiff] using hfinal

/-- Proposition `local_4`: when `2 * η < θ`, the iteration `pSeq` converges to a solution `p` of
`M *ᵥ p = e₂₁ - (e₂₁ ⬝ᵥ p) • p` satisfying `√(p ⬝ᵥ p) ≤ ξ*` (with strict `<` when `0 < η`),
and `√(p ⬝ᵥ p) ≤ η / θ`. -/
theorem exists_riccati_solution {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (e₂₁ : ι → ℝ)
    (h2 : 2 * Real.sqrt (e₂₁ ⬝ᵥ e₂₁) < ‖M⁻¹‖⁻¹) :
    let η := Real.sqrt (e₂₁ ⬝ᵥ e₂₁); let θ := ‖M⁻¹‖⁻¹
    ∃ p : ι → ℝ, Filter.Tendsto (pSeq M e₂₁) Filter.atTop (nhds p) ∧
      M *ᵥ p = e₂₁ - (e₂₁ ⬝ᵥ p) • p ∧ Real.sqrt (p ⬝ᵥ p) ≤ xiStar η θ ∧
      (0 < η → Real.sqrt (p ⬝ᵥ p) < xiStar η θ) ∧ Real.sqrt (p ⬝ᵥ p) ≤ η / θ := by
  intro η θ; have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  have hnorm_pos : 0 < ‖M⁻¹‖ := by
    rw [hM.l2_opNorm_inv_eq_inv_minEigenvalue]; exact inv_pos.mpr hM.minEigenvalue_pos
  have hθ_pos : 0 < θ := inv_pos.mpr hnorm_pos; let r := 4 * η ^ 2 / θ ^ 2
  have hr_lt : r < 1 := (div_lt_one (sq_pos_of_pos hθ_pos)).mpr (by nlinarith)
  let f : ℕ → EuclideanSpace ℝ ι := fun i ↦ (EuclideanSpace.equiv ι ℝ).symm (pSeq M e₂₁ i)
  have hstep : ∀ i, dist (f i) (f (i + 1)) ≤ dist (f 0) (f 1) * r ^ i := by
    intro i; induction i with
    | zero => simp
    | succ k ih =>
      have hk := pSeq_contraction hM e₂₁ h2.le k
      have hdk : ∀ j, dist (f j) (f (j + 1)) = Real.sqrt
          ((pSeq M e₂₁ (j + 1) - pSeq M e₂₁ j) ⬝ᵥ (pSeq M e₂₁ (j + 1) - pSeq M e₂₁ j)) :=
        fun j ↦ by rw [dist_comm, dist_eq_norm, ← map_sub, norm_toLp_eq_sqrt_dotProduct]
      calc dist (f (k + 1)) (f (k + 2)) = _ := hdk (k + 1)
        _ ≤ r * dist (f k) (f (k + 1)) := by rwa [← hdk k] at hk
        _ ≤ r * (dist (f 0) (f 1) * r ^ k) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = dist (f 0) (f 1) * r ^ (k + 1) := by rw [pow_succ]; ring
  obtain ⟨pE, hpE⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (dist (f 0) (f 1)) hr_lt hstep)
  let p := EuclideanSpace.equiv ι ℝ pE
  have hp : Filter.Tendsto (pSeq M e₂₁) Filter.atTop (nhds p) := by
    simpa only [Function.comp_def, f, ContinuousLinearEquiv.apply_symm_apply] using
      (EuclideanSpace.equiv ι ℝ).continuous.continuousAt.tendsto.comp hpE
  let F : (ι → ℝ) → (ι → ℝ) := fun q ↦ M⁻¹ *ᵥ (e₂₁ - (e₂₁ ⬝ᵥ q) • q)
  have hF_cont : Continuous F := by
    refine continuous_pi fun k ↦ ?_; simp only [F, Matrix.mulVec, dotProduct]; fun_prop
  have hp_eq_Fp : p = F p := tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).mpr hp)
    (hF_cont.continuousAt.tendsto.comp hp)
  have hMp : M *ᵥ p = e₂₁ - (e₂₁ ⬝ᵥ p) • p := by
    have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    rw [congrArg (M *ᵥ ·) hp_eq_Fp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet,
      Matrix.one_mulVec]
  have hnorm_lim : Filter.Tendsto (fun i ↦ Real.sqrt (pSeq M e₂₁ i ⬝ᵥ pSeq M e₂₁ i))
      Filter.atTop (nhds (Real.sqrt (p ⬝ᵥ p))) :=
    (show Continuous fun q : ι → ℝ ↦ Real.sqrt (q ⬝ᵥ q) by
      simp only [dotProduct]; fun_prop).continuousAt.tendsto.comp hp
  have hle_xi : Real.sqrt (p ⬝ᵥ p) ≤ xiStar η θ := le_of_tendsto hnorm_lim
    (Filter.Eventually.of_forall fun i ↦
      (sqrt_dotProduct_pSeq_le_xiSeq hM e₂₁ i).trans (xiSeq_le_xiStar hη_nn hθ_pos h2.le i))
  have hp_dot_le_two : p ⬝ᵥ p ≤ 2 := by
    have hlt1 : Real.sqrt (p ⬝ᵥ p) < 1 :=
      hle_xi.trans_lt ((div_le_div_of_nonneg_left (mul_nonneg zero_le_two hη_nn) hθ_pos
        (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans_lt ((div_lt_one hθ_pos).mpr h2))
    have h1 := pow_lt_pow_left₀ hlt1 (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (dotProduct_nonneg_self p), one_pow] at h1; linarith
  have hle_div : Real.sqrt (p ⬝ᵥ p) ≤ η / θ := by
    have hrhs : (e₂₁ - (e₂₁ ⬝ᵥ p) • p) ⬝ᵥ (e₂₁ - (e₂₁ ⬝ᵥ p) • p) ≤ η ^ 2 := by
      have hexp : (e₂₁ - (e₂₁ ⬝ᵥ p) • p) ⬝ᵥ (e₂₁ - (e₂₁ ⬝ᵥ p) • p) =
          e₂₁ ⬝ᵥ e₂₁ - (e₂₁ ⬝ᵥ p) ^ 2 * (2 - p ⬝ᵥ p) := by
        simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          dotProduct_comm p e₂₁]; ring
      rw [hexp, ← Real.sq_sqrt (dotProduct_nonneg_self e₂₁)]
      nlinarith [mul_nonneg (sq_nonneg (e₂₁ ⬝ᵥ p)) (show 0 ≤ 2 - p ⬝ᵥ p by linarith)]
    have hsqrt_rhs : Real.sqrt ((e₂₁ - (e₂₁ ⬝ᵥ p) • p) ⬝ᵥ (e₂₁ - (e₂₁ ⬝ᵥ p) • p)) ≤ η := by
      simpa only [Real.sqrt_sq hη_nn] using Real.sqrt_le_sqrt hrhs
    have hbound := sqrt_dotProduct_mulVec_le M⁻¹ (e₂₁ - (e₂₁ ⬝ᵥ p) • p)
    rw [show M⁻¹ *ᵥ (e₂₁ - (e₂₁ ⬝ᵥ p) • p) = p from hp_eq_Fp.symm] at hbound
    have hθ_inv : θ⁻¹ = ‖M⁻¹‖ := inv_inv ‖M⁻¹‖
    exact hbound.trans ((mul_le_mul_of_nonneg_left hsqrt_rhs hnorm_pos.le).trans_eq
      (by rw [← hθ_inv, div_eq_mul_inv, mul_comm]))
  have hlt_xi : 0 < η → Real.sqrt (p ⬝ᵥ p) < xiStar η θ := fun hη_pos ↦ by
    have hsqrt_lt : Real.sqrt (θ ^ 2 - 4 * η ^ 2) < θ :=
      (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)).trans_eq (Real.sqrt_sq hθ_pos.le)
    refine hle_div.trans_lt (by
      rw [show η / θ = 2 * η / (2 * θ) by field_simp]
      exact div_lt_div_of_pos_left (mul_pos two_pos hη_pos)
        (by linarith [Real.sqrt_nonneg (θ ^ 2 - 4 * η ^ 2)]) (by linarith))
  exact ⟨p, hp, hMp, hle_xi, hlt_xi, hle_div⟩

end FixedPointIteration

/-! ### 5. Edge-Deletion Connectivity, Coordinate Bounds, and Theorem `remote_2` -/

section MainTheorem

/-- Deleting a single edge from a graph with `G.algebraicConnectivity > 2` preserves
connectedness. -/
theorem Connected.delEdge_of_two_lt_algebraicConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hδ : 2 < G.algebraicConnectivity) (u v : V) :
    (delEdge G u v).Connected := by
  classical
  by_cases huv : u = v
  · subst huv
    have hEq : delEdge G u u = G := by
      ext x z; simp only [delEdge_adj, ne_eq, Sym2.eq_iff, and_iff_left_iff_imp]
      rintro h (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h.ne rfl
    rwa [hEq]
  have hnt : Nontrivial V := ⟨⟨u, v, huv⟩⟩; have _ : Nonempty V := hG.nonempty
  rw [← SimpleGraph.algebraicConnectivity_pos_iff_connected (delEdge G u v),
    SimpleGraph.algebraicConnectivity_def]
  let S : Set ℝ := {r : ℝ | ∃ y : V → ℝ, (∑ x : V, y x ^ 2) = 1 ∧ (∑ x : V, y x) = 0 ∧
    r = (1 / 2 : ℝ) * ∑ x : V, ∑ z : V, if (delEdge G u v).Adj x z then (y x - y z) ^ 2 else 0}
  have hS_ne : S.Nonempty := by
    obtain ⟨y₀, hy₀1, hy₀0, _⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
    exact ⟨_, y₀, hy₀1, hy₀0, rfl⟩
  have hS_lb : ∀ r ∈ S, G.algebraicConnectivity - 2 ≤ r := by
    rintro r ⟨y, hy1, hy0, rfl⟩
    have hdel_le : delEdge G u v ≤ G := by
      rw [delEdge_def]; exact SimpleGraph.deleteEdges_le _
    have hpt : ∀ x z : V, (if G.Adj x z then (y x - y z) ^ 2 else 0) ≤
        (if (delEdge G u v).Adj x z then (y x - y z) ^ 2 else 0) +
          ((if x = u ∧ z = v then (y u - y v) ^ 2 else 0) +
            (if x = v ∧ z = u then (y v - y u) ^ 2 else 0)) := fun x z ↦ by
      by_cases hdel : (delEdge G u v).Adj x z
      · simp only [hdel_le hdel, hdel, ↓reduceIte]
        linarith [show 0 ≤ (if x = u ∧ z = v then (y u - y v) ^ 2 else 0) +
          (if x = v ∧ z = u then (y v - y u) ^ 2 else 0) by positivity]
      · by_cases hGxz : G.Adj x z
        · rcases Sym2.eq_iff.mp (by by_contra hne; exact hdel (delEdge_adj.mpr ⟨hGxz, hne⟩))
            with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [hGxz, hdel, and_self, ↓reduceIte, zero_add, le_add_iff_nonneg_right,
              le_add_iff_nonneg_left] <;> positivity
        · simp only [hGxz, hdel, ↓reduceIte]; positivity
    have hdiff_le : (y u - y v) ^ 2 ≤ 2 := by
      have hsq_le : y u ^ 2 + y v ^ 2 ≤ 1 := by
        rw [show y u ^ 2 + y v ^ 2 = ∑ x ∈ ({u, v} : Finset V), y x ^ 2 from
          (Finset.sum_pair (f := fun x ↦ y x ^ 2) huv).symm, ← hy1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      nlinarith [sq_nonneg (y u + y v)]
    have h1 : (∑ x : V, ∑ z : V, if x = u ∧ z = v then (y u - y v) ^ 2 else 0) =
        (y u - y v) ^ 2 := by simp [ite_and]
    have h2 : (∑ x : V, ∑ z : V, if x = v ∧ z = u then (y v - y u) ^ 2 else 0) =
        (y v - y u) ^ 2 := by simp [ite_and]
    have hsum_le : (∑ x : V, ∑ z : V, if G.Adj x z then (y x - y z) ^ 2 else 0) ≤
        (∑ x : V, ∑ z : V, if (delEdge G u v).Adj x z then (y x - y z) ^ 2 else 0) +
          2 * (y u - y v) ^ 2 :=
      (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ hpt x z).trans_eq
        (by simp only [Finset.sum_add_distrib]; linarith [h1, h2])
    have hgap := G.algebraicConnectivity_mul_sum_sq_le hy0; rw [hy1, mul_one] at hgap; linarith
  exact lt_of_lt_of_le (by linarith) (le_csInf hS_ne hS_lb)

/-- Coordinate bounds `(1 - c) / √n < (x + Y *ᵥ p) v < (1 + c) / √n` and strict positivity of
`rotatedUnitVec x Y p` when `x = (1 / √n) • 1` and `√(p ⬝ᵥ p) < c / √n`. -/
theorem rotatedUnitVec_pos_of_norm_lt {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (hn : 0 < Fintype.card V) {Y : Matrix V ι ℝ} (hYY : Yᵀ * Y = 1) {c : ℝ}
    (hc1 : c < 1) {p : ι → ℝ} (hp : Real.sqrt (p ⬝ᵥ p) < c / Real.sqrt (Fintype.card V)) :
    let x : V → ℝ := fun _ ↦ 1 / Real.sqrt (Fintype.card V)
    (∀ v : V, (1 - c) / Real.sqrt (Fintype.card V) < (x + Y *ᵥ p) v ∧
        (x + Y *ᵥ p) v < (1 + c) / Real.sqrt (Fintype.card V)) ∧
      (∀ v : V, 0 < rotatedUnitVec x Y p v) := by
  intro x
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hYp_norm : Real.sqrt ((Y *ᵥ p) ⬝ᵥ (Y *ᵥ p)) = Real.sqrt (p ⬝ᵥ p) := by
    rw [mulVec_dotProduct_eq_of_transpose_mul hYY p]
  have hcoord : ∀ v : V, (1 - c) / Real.sqrt (Fintype.card V) < (x + Y *ᵥ p) v ∧
      (x + Y *ᵥ p) v < (1 + c) / Real.sqrt (Fintype.card V) := fun v ↦ by
    have hle : |(Y *ᵥ p) v| ≤ Real.sqrt ((Y *ᵥ p) ⬝ᵥ (Y *ᵥ p)) := by
      rw [← norm_toLp_eq_sqrt_dotProduct]
      exact PiLp.norm_apply_le ((EuclideanSpace.equiv V ℝ).symm (Y *ᵥ p)) v
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hle.trans_lt (hYp_norm ▸ hp))
    simp only [Pi.add_apply, show x v = 1 / Real.sqrt (Fintype.card V) from rfl]
    constructor <;> linarith [show (1 - c) / Real.sqrt (Fintype.card V) =
        1 / Real.sqrt (Fintype.card V) - c / Real.sqrt (Fintype.card V) by ring,
      show (1 + c) / Real.sqrt (Fintype.card V) =
        1 / Real.sqrt (Fintype.card V) + c / Real.sqrt (Fintype.card V) by ring]
  refine ⟨hcoord, fun v ↦ ?_⟩; rw [rotatedUnitVec_def, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith [dotProduct_nonneg_self p])))
    ((div_pos (by linarith) hsqrt_pos).trans (hcoord v).1)

private lemma two_lt_two_div_mul_sqrt {n : ℕ} (hn : 0 < n) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    2 < (2 / c) * Real.sqrt n := by
  have hsq : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h2c : 2 < 2 / c := by rw [lt_div_iff₀ hc0]; linarith
  nlinarith

private lemma principalRatio_eq_of_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) :
    G.principalRatio = H.principalRatio := by subst h; exact SimpleGraph.principalRatio_congr _ _

/-- Perturbed principal eigenvector representation: for a `d`-regular graph `G` with
`G.algebraicConnectivity > (2 / c) * √n + 2` (`0 < c < 1`) and a connected graph `H` with
`H.adjMatrix ℝ = G.adjMatrix ℝ + edgePerturbMatrix u v s` (`|s| ≤ 1`), there exist an orthonormal
eigenbasis `Y` of `G` on `1⊥` (diagonalizing `G.adjMatrix ℝ` as `Matrix.diagonal lam`) and a
vector `p` with `√(p ⬝ᵥ p) < c / √n` such that `H.principalEigenvector = rotatedUnitVec x Y p`. -/
theorem principalEigenvector_eq_rotatedUnitVec_of_perturb {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hH : H.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hδ : (2 / c) * Real.sqrt (Fintype.card V) + 2 < G.algebraicConnectivity)
    {u v : V} {s : ℝ} (hs : |s| ≤ 1)
    (hHadj : H.adjMatrix ℝ = G.adjMatrix ℝ + edgePerturbMatrix u v s) :
    let n := Fintype.card V
    let x : V → ℝ := fun _ ↦ 1 / Real.sqrt n
    ∃ (Y : Matrix V (Fin (n - 1)) ℝ) (lam : Fin (n - 1) → ℝ) (p : Fin (n - 1) → ℝ),
      Yᵀ * Y = 1 ∧ Yᵀ *ᵥ x = 0 ∧ Yᵀ * G.adjMatrix ℝ * Y = Matrix.diagonal lam ∧
      Real.sqrt (p ⬝ᵥ p) < c / Real.sqrt n ∧
      H.principalEigenvector = rotatedUnitVec x Y p := by
  intro n x
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr hH.nonempty
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have h2c : 2 < (2 / c) * Real.sqrt n := two_lt_two_div_mul_sqrt hn_pos hc0 hc1
  have hδ2 : 2 < G.algebraicConnectivity := by linarith
  have hnt : Nontrivial V := by
    rw [← not_subsingleton_iff_nontrivial]; intro _
    have h0 := SimpleGraph.algebraicConnectivity_of_subsingleton G; linarith
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  let : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card V = Fintype.card (Fin (n - 1)) + 1 := by
    simp only [Fintype.card_fin, n]; omega
  obtain ⟨Y, lam, hx_dot, hAx, hYY, hYx, hL, hlam⟩ := exists_eigenbasis_perp_one G hd
  let E := edgePerturbMatrix u v s
  let e₁₁ := x ⬝ᵥ (E *ᵥ x); let e₂₁ := Yᵀ *ᵥ (E *ᵥ x); let E₂₂ := Yᵀ * E * Y
  let M := riccatiMat (d : ℝ) e₁₁ (Matrix.diagonal lam) E₂₂
  have hE22_sym : E₂₂.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (edgePerturbMatrix_isSymm u v s).eq, ← Matrix.mul_assoc]
  obtain ⟨_, _, hMpos, _, hnorm⟩ := riccatiMat_posDef_of_gap hlam
    (abs_edgePerturb_e11_le hx_dot hs) hE22_sym (dotProduct_edgePerturb_E22_mulVec_le hYY hs) hδ2
  have hnorm_lt : ‖M⁻¹‖ < c / (2 * Real.sqrt n) := l2_opNorm_riccatiMat_inv_lt hn_pos hc0 hδ hnorm
  have hnorm_pos : 0 < ‖M⁻¹‖ := by
    rw [hMpos.l2_opNorm_inv_eq_inv_minEigenvalue]; exact inv_pos.mpr hMpos.minEigenvalue_pos
  let η := Real.sqrt (e₂₁ ⬝ᵥ e₂₁); let θ := ‖M⁻¹‖⁻¹
  have hη_le : η ≤ 1 := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (dotProduct_edgePerturb_e21_le hx_dot hYY hs)
  have hθ_gt : (2 / c) * Real.sqrt n < θ := by
    have hlt := inv_strictAnti₀ hnorm_pos hnorm_lt
    rwa [show (c / (2 * Real.sqrt n))⁻¹ = (2 / c) * Real.sqrt n by field_simp] at hlt
  obtain ⟨p, _, hMp, _, _, hp_le⟩ := exists_riccati_solution hMpos e₂₁ (by linarith)
  change Real.sqrt (p ⬝ᵥ p) ≤ η / θ at hp_le
  have hp_lt : Real.sqrt (p ⬝ᵥ p) < c / Real.sqrt n := by
    have hinv_le : η / θ ≤ ‖M⁻¹‖ := by
      rw [show η / θ = η * ‖M⁻¹‖ by rw [div_eq_mul_inv, inv_inv]]
      exact mul_le_of_le_one_left hnorm_pos.le hη_le
    exact (hp_le.trans hinv_le).trans_lt (hnorm_lt.trans
      (div_lt_div_of_pos_left hc0 hsqrt_pos (by linarith)))
  have heig : H.adjMatrix ℝ *ᵥ rotatedUnitVec x Y p =
      (rotatedUnitVec x Y p ⬝ᵥ (H.adjMatrix ℝ *ᵥ rotatedUnitVec x Y p)) •
        rotatedUnitVec x Y p := by
    rw [hHadj]; exact isEigenvector_add_of_riccati hcard (G.isSymm_adjMatrix (α := ℝ))
      (edgePerturbMatrix_isSymm u v s) hAx hx_dot hYY hYx (by rw [hL]; exact hMp)
  obtain ⟨_, hx_pos⟩ := rotatedUnitVec_pos_of_norm_lt hn_pos hYY hc1 hp_lt
  have hq_eq : rotatedUnitVec x Y p = H.principalEigenvector :=
    hH.principalEigenvector_eq_of_pos_unit hx_pos (rotatedUnitVec_dot_self hx_dot hYY hYx p) heig
  exact ⟨Y, lam, p, hYY, hYx, hL, hp_lt, hq_eq.symm⟩

private lemma principalRatio_lt_of_perturb {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hH : H.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hδ : (2 / c) * Real.sqrt (Fintype.card V) + 2 < G.algebraicConnectivity)
    {u v : V} {s : ℝ} (hs : |s| ≤ 1)
    (hHadj : H.adjMatrix ℝ = G.adjMatrix ℝ + edgePerturbMatrix u v s) :
    H.principalRatio < (1 + c) / (1 - c) := by
  set n := Fintype.card V; have hn_pos : 0 < n := Fintype.card_pos_iff.mpr hH.nonempty
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  obtain ⟨Y, _, p, hYY, _, _, hp_lt, hq_eq⟩ :=
    principalEigenvector_eq_rotatedUnitVec_of_perturb hH hd hc0 hc1 hδ hs hHadj
  obtain ⟨hcoord, _⟩ := rotatedUnitVec_pos_of_norm_lt hn_pos hYY hc1 hp_lt
  obtain ⟨a, b, hrat, _, _⟩ := hH.exists_max_min_principalRatio
  let K := 1 / Real.sqrt (1 + p ⬝ᵥ p)
  have hK_pos : 0 < K :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith [dotProduct_nonneg_self p]))
  have ha_lt : H.principalEigenvector a < K * ((1 + c) / Real.sqrt n) := by
    rw [hq_eq, rotatedUnitVec_def, Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hcoord a).2 hK_pos
  have hb_gt : K * ((1 - c) / Real.sqrt n) < H.principalEigenvector b := by
    rw [hq_eq, rotatedUnitVec_def, Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hcoord b).1 hK_pos
  have hlo_pos : 0 < K * ((1 - c) / Real.sqrt n) :=
    mul_pos hK_pos (div_pos (by linarith) hsqrt_pos)
  have hhi_pos : 0 < K * ((1 + c) / Real.sqrt n) :=
    mul_pos hK_pos (div_pos (by linarith) hsqrt_pos)
  have hratio_eq : (K * ((1 + c) / Real.sqrt n)) / (K * ((1 - c) / Real.sqrt n)) =
      (1 + c) / (1 - c) := by
    have hKne : K ≠ 0 := hK_pos.ne'; have hsqne : Real.sqrt n ≠ 0 := hsqrt_pos.ne'; field_simp
  rw [hrat]
  exact (div_lt_div_of_pos_right ha_lt (hlo_pos.trans hb_gt)).trans
    ((div_lt_div_of_pos_left hhi_pos hlo_pos hb_gt).trans_eq hratio_eq)

/-- Theorem `remote_2` (edge-addition case): if `G` is connected and `d`-regular with
`G.algebraicConnectivity > (2 / c) * √n + 2` (`0 < c < 1`), then for any vertices `u, v`,
`(addEdge G u v).principalRatio < (1 + c) / (1 - c)`. -/
theorem remote_2_addEdge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hδ : (2 / c) * Real.sqrt (Fintype.card V) + 2 < G.algebraicConnectivity) (u v : V) :
    (addEdge G u v).principalRatio < (1 + c) / (1 - c) := by
  by_cases hnoop : u = v ∨ G.Adj u v
  · have hEq : addEdge G u v = G := by
      ext x y; simp only [addEdge_adj, or_iff_left_iff_imp]
      rintro ⟨huv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rcases hnoop with rfl | hadj; exacts [absurd rfl huv, hadj]
      · rcases hnoop with rfl | hadj; exacts [absurd rfl huv, hadj.symm]
    rw [principalRatio_eq_of_eq hEq, hG.principalRatio_eq_one_iff_isRegular.mpr ⟨d, hd⟩,
      lt_div_iff₀ (by linarith)]; linarith
  · push Not at hnoop
    exact principalRatio_lt_of_perturb (hG.mono (by rw [addEdge_def]; exact le_sup_left))
      hd hc0 hc1 hδ (by norm_num) (adjMatrix_addEdge_eq G hnoop.1 hnoop.2)

/-- Theorem `remote_2` (edge-deletion case): if `G` is connected and `d`-regular with
`G.algebraicConnectivity > (2 / c) * √n + 2` (`0 < c < 1`), then for any vertices `u, v`,
`(delEdge G u v).principalRatio < (1 + c) / (1 - c)`. -/
theorem remote_2_delEdge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hδ : (2 / c) * Real.sqrt (Fintype.card V) + 2 < G.algebraicConnectivity) (u v : V) :
    (delEdge G u v).principalRatio < (1 + c) / (1 - c) := by
  by_cases hadj : G.Adj u v
  · have _ := hG.nonempty
    have hδ2 : 2 < G.algebraicConnectivity := by
      linarith [two_lt_two_div_mul_sqrt (Fintype.card_pos (α := V)) hc0 hc1]
    exact principalRatio_lt_of_perturb
      (Connected.delEdge_of_two_lt_algebraicConnectivity hG hδ2 u v)
      hd hc0 hc1 hδ (by norm_num) (adjMatrix_delEdge_eq G hadj)
  · have hEq : delEdge G u v = G := by
      ext x y; simp only [delEdge_adj, ne_eq, Sym2.eq_iff, and_iff_left_iff_imp]
      rintro hxy (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hadj hxy, hadj hxy.symm]
    rw [principalRatio_eq_of_eq hEq, hG.principalRatio_eq_one_iff_isRegular.mpr ⟨d, hd⟩,
      lt_div_iff₀ (by linarith)]; linarith

/-- Theorem `remote_2` (combined single-edge addition/deletion stability): for a connected
`d`-regular graph `G` with `G.algebraicConnectivity > (2 / c) * √n + 2` (`0 < c < 1`),
perturbing a single edge `{u, v}` (`s = 1` for `addEdge`, `s = -1` for `delEdge`) yields
`H.principalRatio < (1 + c) / (1 - c)`. -/
theorem remote_2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hδ : (2 / c) * Real.sqrt (Fintype.card V) + 2 < G.algebraicConnectivity)
    {u v : V} {s : ℝ} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : (s = 1 ∧ H = addEdge G u v) ∨ (s = -1 ∧ H = delEdge G u v)) :
    H.principalRatio < (1 + c) / (1 - c) := by
  classical
  rcases hH with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact (SimpleGraph.principalRatio_congr _ _).trans_lt (remote_2_addEdge hG hd hc0 hc1 hδ u v)
  · exact (SimpleGraph.principalRatio_congr _ _).trans_lt (remote_2_delEdge hG hd hc0 hc1 hδ u v)

/-- Non-degenerate joint-hypothesis witness for `remote_2`, `remote_2_addEdge`, and
`remote_2_delEdge` on the `40`-regular complete bipartite graph `K_{40,40}` (`n = 80`, `c = 1 / 2`,
`a(K_{40,40}) ≥ 40 > 4 √80 + 2`). -/
theorem remote_2_bipartite_witness :
    let G := completeBipartiteGraph (Fin 40) (Fin 40)
    let _ := Classical.decRel G.Adj
    G.Connected ∧ G.IsRegularOfDegree 40 ∧
      (2 / (1 / 2 : ℝ)) * Real.sqrt (Fintype.card (Fin 40 ⊕ Fin 40)) + 2 <
        G.algebraicConnectivity ∧
      (addEdge G (.inl 0) (.inl 1)).principalRatio <
        (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) ∧
      (delEdge G (.inl 0) (.inr 0)).principalRatio <
        (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) ∧
      (∀ (u v : Fin 40 ⊕ Fin 40) {s : ℝ} {H : SimpleGraph (Fin 40 ⊕ Fin 40)}
        [DecidableRel H.Adj],
        (s = 1 ∧ H = addEdge G u v) ∨ (s = -1 ∧ H = delEdge G u v) →
        H.principalRatio < (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) := by
  intro G _
  have hG : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    rcases x with i | j <;> rcases y with i' | j'
    · exact (SimpleGraph.Adj.reachable (by simp [G] : G.Adj (.inl i) (.inr 0))).trans
        (SimpleGraph.Adj.reachable (by simp [G]))
    · exact SimpleGraph.Adj.reachable (by simp [G])
    · exact SimpleGraph.Adj.reachable (by simp [G])
    · exact (SimpleGraph.Adj.reachable (by simp [G] : G.Adj (.inr j) (.inl 0))).trans
        (SimpleGraph.Adj.reachable (by simp [G]))
  have hd : G.IsRegularOfDegree 40 := by
    intro x
    rcases x with i | j
    · have hnbr : G.neighborFinset (.inl i) = Finset.univ.image Sum.inr := by
        ext z; rcases z with i' | j' <;> simp [G]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    · have hnbr : G.neighborFinset (.inr j) = Finset.univ.image Sum.inl := by
        ext z; rcases z with i' | j' <;> simp [G]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have h40 : (40 : ℝ) ≤ G.algebraicConnectivity := by
    rw [SimpleGraph.algebraicConnectivity_def]
    refine le_csInf ?_ ?_
    · obtain ⟨y₀, hy₀1, hy₀0, _⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
      exact ⟨_, y₀, hy₀1, hy₀0, rfl⟩
    · rintro r ⟨y, hy1, hy0, rfl⟩
      have hsum : ∑ x : Fin 40 ⊕ Fin 40, y x =
          (∑ i : Fin 40, y (.inl i)) + ∑ j : Fin 40, y (.inr j) := Fintype.sum_sum_type y
      have hsq : ∑ x : Fin 40 ⊕ Fin 40, y x ^ 2 =
          (∑ i : Fin 40, y (.inl i) ^ 2) + ∑ j : Fin 40, y (.inr j) ^ 2 :=
        Fintype.sum_sum_type (fun x ↦ y x ^ 2)
      have hdbl : (∑ x : Fin 40 ⊕ Fin 40, ∑ z : Fin 40 ⊕ Fin 40,
            if G.Adj x z then (y x - y z) ^ 2 else 0) =
          2 * ∑ i : Fin 40, ∑ j : Fin 40, (y (.inl i) - y (.inr j)) ^ 2 := by
        simp only [Fintype.sum_sum_type, G, completeBipartiteGraph_adj, Sum.isLeft_inl,
          Sum.isRight_inl, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
          and_false, and_true, false_or, or_false, ↓reduceIte,
          Finset.sum_const_zero, add_zero, zero_add]
        have hsym : (∑ j : Fin 40, ∑ i : Fin 40, (y (.inr j) - y (.inl i)) ^ 2) =
            ∑ i : Fin 40, ∑ j : Fin 40, (y (.inl i) - y (.inr j)) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      have hinner : (∑ i : Fin 40, ∑ j : Fin 40, (y (.inl i) - y (.inr j)) ^ 2) =
          40 * (∑ i : Fin 40, y (.inl i) ^ 2) + 40 * (∑ j : Fin 40, y (.inr j) ^ 2) -
            2 * (∑ i : Fin 40, y (.inl i)) * (∑ j : Fin 40, y (.inr j)) := by
        simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      have hquad : (1 / 2 : ℝ) * (∑ x : Fin 40 ⊕ Fin 40, ∑ z : Fin 40 ⊕ Fin 40,
            if G.Adj x z then (y x - y z) ^ 2 else 0) =
          40 * (∑ x : Fin 40 ⊕ Fin 40, y x ^ 2) + 2 * (∑ i : Fin 40, y (.inl i)) ^ 2 := by
        rw [hdbl, hinner, hsq]
        have hB : (∑ j : Fin 40, y (.inr j)) = -(∑ i : Fin 40, y (.inl i)) := by linarith
        rw [hB]; ring
      rw [hquad, hy1]
      nlinarith [sq_nonneg (∑ i : Fin 40, y (.inl i))]
  have hsqrt : Real.sqrt (Fintype.card (Fin 40 ⊕ Fin 40)) < 9 := by
    have hcard : (Fintype.card (Fin 40 ⊕ Fin 40) : ℝ) = 80 := by norm_num
    rw [hcard, show (9 : ℝ) = Real.sqrt (9 ^ 2) by
      symm; exact Real.sqrt_sq (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hδ : (2 / (1 / 2 : ℝ)) * Real.sqrt (Fintype.card (Fin 40 ⊕ Fin 40)) + 2 <
      G.algebraicConnectivity := by linarith
  have hadd := remote_2_addEdge hG hd (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hδ (.inl 0) (.inl 1)
  have hdel := remote_2_delEdge hG hd (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hδ (.inl 0) (.inr 0)
  refine ⟨hG, hd, hδ, ?_, ?_, fun u v {s} {H} _ hH ↦ ?_⟩
  · exact (SimpleGraph.principalRatio_congr _ _).trans_lt hadd
  · exact (SimpleGraph.principalRatio_congr _ _).trans_lt hdel
  · exact remote_2 hG hd (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hδ hH

end MainTheorem

end Papers.arxiv_2107_14421
