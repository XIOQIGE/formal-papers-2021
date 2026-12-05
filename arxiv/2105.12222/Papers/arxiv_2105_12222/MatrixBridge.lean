module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh,
   Xianfu Wang, "Projecting onto rectangular matrices with prescribed row and column sums",
   arXiv:2105.12222 (v3), https://arxiv.org/abs/2105.12222. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12222.HilbertSchmidtProjection
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Frobenius–Hilbert–Schmidt Isometry and Matrix Marginal Moore–Penrose Inverse

Formalization of the isometric identification $\mathcal{H} \simeq \mathbb{R}^{m \times n}$,
Theorem 3.1, and Corollary 3.2 in Section 3 of Bauschke, Singh, and Wang,
*Projecting onto rectangular matrices with prescribed row and column sums* (`arXiv:2105.12222v3`).

We construct the canonical Hilbert-space linear isometric equivalence
`matrixToHilbertSchmidtEquiv` between real $m \times n$ matrices equipped with the Frobenius inner
product and `TauCeti.HilbertSchmidtOp ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)`, verify that it
intertwines outer products $v u^\top$ with `hsRankOne` and matrix transpose $T^\top$ with
`adjointHS`, and deduce:

1. **Matrix marginal operator & adjoint** (`matrixMarginalOp`, `adjoint_matrixMarginalOp_apply`):
   $\mathcal{A}(T) = (Te, T^\top f)$ and $\mathcal{A}^*(y, x) = y e^\top + f x^\top$.
2. **Theorem 3.1**: explicit four-case Moore–Penrose inverse of `matrixMarginalOp e f`.
3. **Corollary 3.2**: explicit four-case orthogonal projections onto $\mathrm{ran}\,\mathcal{A}$
   and $\mathrm{ran}\,\mathcal{A}^*$.

## Main declarations

- `instFrobeniusInnerProductSpaceReal`: scoped Frobenius inner product on `Matrix m n ℝ`.
- `matrixToCLM`, `matrixToHilbertSchmidtEquiv`,
  `matrixToHilbertSchmidtEquiv_vecMulVec`,
  `matrixToHilbertSchmidtEquiv_transpose`: Frobenius–Hilbert–Schmidt linear isometry equivalence.
- `matrixMarginalOp`, `adjoint_matrixMarginalOp_apply`,
  `moorePenrose_matrixMarginalOp_eq`,
  `moorePenrose_matrixMarginalOp_of_ne_zero`,
  `moorePenrose_matrixMarginalOp_of_left_zero`,
  `moorePenrose_matrixMarginalOp_of_right_zero`,
  `moorePenrose_matrixMarginalOp_of_eq_zero`: Theorem 3.1.
- `starProjection_range_matrixMarginalOp_of_ne_zero`,
  `starProjection_range_matrixMarginalOp_of_left_zero`,
  `starProjection_range_matrixMarginalOp_of_right_zero`,
  `starProjection_range_matrixMarginalOp_of_eq_zero`,
  `starProjection_range_adjoint_matrixMarginalOp_of_ne_zero`,
  `starProjection_range_adjoint_matrixMarginalOp_of_left_zero`,
  `starProjection_range_adjoint_matrixMarginalOp_of_right_zero`,
  `starProjection_range_adjoint_matrixMarginalOp_of_eq_zero`: Corollary 3.2.

## Source correspondence

- Section 3 setup (lines 1669–1702): `matrixToHilbertSchmidtEquiv`, `matrixMarginalOp`,
  `adjoint_matrixMarginalOp_apply`.
- Theorem 3.1 (lines 1705–1732): `moorePenrose_matrixMarginalOp_*`.
- Corollary 3.2 (lines 1735–1773): `starProjection_range_matrixMarginalOp_*`,
  `starProjection_range_adjoint_matrixMarginalOp_*`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2105_12222

/-- Scoped Frobenius inner product on real matrices whose `NormedSpace` projection reduces to
`Matrix.frobeniusNormedSpace` under Lean's `module` system while keeping `inner` definitionally
equal to `Matrix.frobeniusInnerProductSpace`. -/
@[instance_reducible]
scoped instance (priority := 2000) instFrobeniusInnerProductSpaceReal
    {m n : Type*} [Fintype m] [Fintype n] :
    InnerProductSpace ℝ (Matrix m n ℝ) :=
  { __ := (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix m n ℝ))
    inner := @inner ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toInner
    norm_sq_eq_re_inner := @InnerProductSpace.norm_sq_eq_re_inner ℝ (Matrix m n ℝ) _
      Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace
    conj_inner_symm := @InnerProductSpace.conj_inner_symm ℝ (Matrix m n ℝ) _
      Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace
    add_left := @InnerProductSpace.add_left ℝ (Matrix m n ℝ) _
      Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace
    smul_left A B r := Matrix.frobenius_inner_smul_left r A B }

/-! ### Isometric equivalence between Frobenius matrices and Hilbert–Schmidt operators -/

section MatrixHilbertSchmidtBridge

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Linear map `EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m` acting by `x ↦ A *ᵥ x`. -/
def matrixToLinearMap (A : Matrix m n ℝ) : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m where
  toFun x := WithLp.toLp 2 (A *ᵥ x.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    exact Matrix.mulVec_add A x.ofLp y.ofLp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    exact Matrix.mulVec_smul A c x.ofLp

/-- Continuous linear map `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m` associated to a real
matrix `A : Matrix m n ℝ`. -/
def matrixToCLM (A : Matrix m n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  (matrixToLinearMap A).toContinuousLinearMap

/-- Definitional unfolding of `matrixToCLM`. -/
theorem matrixToCLM_def (A : Matrix m n ℝ) :
    matrixToCLM A = (matrixToLinearMap A).toContinuousLinearMap := rfl

@[simp, grind =]
theorem matrixToCLM_apply (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    matrixToCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

/-- Coordinatewise action of `matrixToCLM A`. -/
theorem matrixToCLM_apply_coord (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    matrixToCLM A x i = ∑ j : n, A i j * x j := by
  simp [matrixToCLM_apply, Matrix.mulVec, dotProduct]

/-- Matrix representation of a continuous linear map `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m`
in the standard coordinate basis. -/
def clmToMatrix (L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) : Matrix m n ℝ :=
  Matrix.of fun i j ↦
    L (WithLp.toLp 2 fun k : n ↦ @ite ℝ (k = j) (Classical.propDecidable _) 1 0) i

@[simp]
theorem clmToMatrix_matrixToCLM (A : Matrix m n ℝ) :
    clmToMatrix (matrixToCLM A) = A := by
  classical
  ext i j
  simp [clmToMatrix, Matrix.mulVec, dotProduct]

@[simp]
theorem matrixToCLM_clmToMatrix (L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) :
    matrixToCLM (clmToMatrix L) = L := by
  classical
  let eBasis : n → EuclideanSpace ℝ n := fun j ↦
    WithLp.toLp 2 fun k : n ↦ @ite ℝ (k = j) (Classical.propDecidable _) 1 0
  ext x i
  have hx : x = ∑ j : n, x j • eBasis j := by
    ext k
    have hsum : (∑ j : n, x j • eBasis j) k = ∑ j : n, (x j • eBasis j) k := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum]
    simp [eBasis]
  conv_rhs => rw [hx, map_sum]
  have hsumL : (∑ j : n, L (x j • eBasis j)) i = ∑ j : n, (L (x j • eBasis j)) i := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsumL, matrixToCLM_apply_coord]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- `matrixToCLM` is injective on `Matrix m n ℝ`. -/
theorem matrixToCLM_injective :
    Function.Injective (matrixToCLM (m := m) (n := n)) := fun A B h ↦ by
  rw [← clmToMatrix_matrixToCLM A, h, clmToMatrix_matrixToCLM B]

/-- The Hilbert-space adjoint of `matrixToCLM A` is `matrixToCLM Aᵀ`. -/
@[simp]
theorem adjoint_matrixToCLM (A : Matrix m n ℝ) :
    (matrixToCLM A).adjoint = matrixToCLM Aᵀ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro y x
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matrixToCLM_apply_coord,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Outer product `Matrix.vecMulVec v u` corresponds to `InnerProductSpace.rankOne ℝ v u`. -/
@[simp]
theorem matrixToCLM_vecMulVec (v : EuclideanSpace ℝ m) (u : EuclideanSpace ℝ n) :
    matrixToCLM (Matrix.vecMulVec v.ofLp u.ofLp) = InnerProductSpace.rankOne ℝ v u := by
  ext x i
  simp only [matrixToCLM_apply_coord, Matrix.vecMulVec_apply, InnerProductSpace.rankOne_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Linear isometric equivalence between real `m × n` matrices with the Frobenius inner product and
`TauCeti.HilbertSchmidtOp ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)`. -/
def matrixToHilbertSchmidtEquiv :
    Matrix m n ℝ ≃ₗᵢ[ℝ] TauCeti.HilbertSchmidtOp ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) where
  toLinearEquiv :=
    { toFun A := TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (matrixToCLM A)
        (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _)
      invFun T := clmToMatrix T.toContinuousLinearMap
      map_add' A B := by
        ext x i
        simp [Matrix.add_mulVec]
      map_smul' c A := by
        ext x i
        simp [Matrix.smul_mulVec]
      left_inv A := clmToMatrix_matrixToCLM A
      right_inv T := by
        apply TauCeti.OperatorGauge.Carrier.ext
        exact matrixToCLM_clmToMatrix T.toContinuousLinearMap }
  norm_map' A := by
    classical
    have hHS : (matrixToCLM A).IsHilbertSchmidt :=
      ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _
    change ‖TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (matrixToCLM A) hHS‖ = ‖A‖
    have hsq :
        ‖TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (matrixToCLM A) hHS‖ ^ 2 = ‖A‖ ^ 2 := by
      let b : HilbertBasis n ℝ (EuclideanSpace ℝ n) := (EuclideanSpace.basisFun n ℝ).toHilbertBasis
      rw [TauCeti.HilbertSchmidtOp.sq_norm_eq_tsum _ b, tsum_fintype,
        ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
        EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbj : ∀ k : n, b j k = if k = j then 1 else 0 := fun k ↦ by
        simp [b, EuclideanSpace.basisFun_apply, eq_comm]
      rw [matrixToCLM_apply_coord]
      simp [hbj, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp, grind =]
theorem toContinuousLinearMap_matrixToHilbertSchmidtEquiv (A : Matrix m n ℝ) :
    (matrixToHilbertSchmidtEquiv A).toContinuousLinearMap = matrixToCLM A := by
  have hHS : (matrixToCLM A).IsHilbertSchmidt :=
    ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _
  change (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (matrixToCLM A) hHS).toContinuousLinearMap =
    matrixToCLM A
  exact TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt _ _

@[simp]
theorem matrixToHilbertSchmidtEquiv_vecMulVec (v : EuclideanSpace ℝ m) (u : EuclideanSpace ℝ n) :
    matrixToHilbertSchmidtEquiv (Matrix.vecMulVec v.ofLp u.ofLp) = hsRankOne v u := by
  apply TauCeti.OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_matrixToHilbertSchmidtEquiv, toContinuousLinearMap_hsRankOne]
  exact matrixToCLM_vecMulVec v u

@[simp]
theorem matrixToHilbertSchmidtEquiv_symm_hsRankOne (v : EuclideanSpace ℝ m)
    (u : EuclideanSpace ℝ n) :
    matrixToHilbertSchmidtEquiv.symm (hsRankOne v u) = Matrix.vecMulVec v.ofLp u.ofLp := by
  rw [← matrixToHilbertSchmidtEquiv_vecMulVec, LinearIsometryEquiv.symm_apply_apply]

@[simp]
theorem matrixToHilbertSchmidtEquiv_transpose (A : Matrix m n ℝ) :
    matrixToHilbertSchmidtEquiv Aᵀ = adjointHS (matrixToHilbertSchmidtEquiv A) := by
  apply TauCeti.OperatorGauge.Carrier.ext
  simp

/-- The matrix marginal operator `A_mat(T) = (T e, Tᵀ f)` on Frobenius-normed `Matrix m n ℝ`. -/
def matrixMarginalOp (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
      (Matrix m n ℝ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n))
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (WithLp.instProdNormedAddCommGroup 2
        (EuclideanSpace ℝ m) (EuclideanSpace ℝ n)).toAddCommMonoid
      instFrobeniusInnerProductSpaceReal.toModule
      WithLp.instProdInnerProductSpace.toModule :=
  LinearMap.mkContinuous
    { toFun T := marginalOp e f (matrixToHilbertSchmidtEquiv T)
      map_add' S T := by rw [map_add, map_add]
      map_smul' c T := by rw [map_smul, map_smul, RingHom.id_apply] }
    ‖marginalOp e f‖ fun T ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [LinearIsometryEquiv.norm_map] using
        (marginalOp e f).le_opNorm (matrixToHilbertSchmidtEquiv T)

/-- Definitional factorization `matrixMarginalOp e f T = marginalOp e f (Φ T)`. -/
theorem matrixMarginalOp_def (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m) (T : Matrix m n ℝ) :
    matrixMarginalOp e f T = marginalOp e f (matrixToHilbertSchmidtEquiv T) := rfl

@[simp, grind =]
theorem matrixMarginalOp_apply (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m)
    (T : Matrix m n ℝ) :
    matrixMarginalOp e f T =
      WithLp.toLp 2 (WithLp.toLp 2 (T *ᵥ e.ofLp), WithLp.toLp 2 (Tᵀ *ᵥ f.ofLp)) := by
  rw [matrixMarginalOp_def, marginalOp_apply, toContinuousLinearMap_matrixToHilbertSchmidtEquiv,
    adjoint_matrixToCLM, matrixToCLM_apply, matrixToCLM_apply]

theorem matrixMarginalOp_apply_fst (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m)
    (T : Matrix m n ℝ) :
    (matrixMarginalOp e f T).fst = WithLp.toLp 2 (T *ᵥ e.ofLp) := by
  rw [matrixMarginalOp_apply]
  rfl

theorem matrixMarginalOp_apply_snd (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m)
    (T : Matrix m n ℝ) :
    (matrixMarginalOp e f T).snd = WithLp.toLp 2 (Tᵀ *ᵥ f.ofLp) := by
  rw [matrixMarginalOp_apply]
  rfl

/-- The ranges of `matrixMarginalOp e f` and `marginalOp e f` coincide. -/
theorem range_matrixMarginalOp (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m) :
    (matrixMarginalOp e f).range = (marginalOp e f).range := by
  ext p
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨matrixToHilbertSchmidtEquiv T, rfl⟩
  · rintro ⟨S, rfl⟩
    refine ⟨matrixToHilbertSchmidtEquiv.symm S, ?_⟩
    rw [matrixMarginalOp_def, LinearIsometryEquiv.apply_symm_apply]

/-- `matrixMarginalOp e f` always has closed range. -/
theorem isClosed_range_matrixMarginalOp (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m) :
    IsClosed ((matrixMarginalOp e f).range :
      Set (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n))) := by
  rw [range_matrixMarginalOp]
  exact isClosed_range_marginalOp e f

/-- Orthogonal projection instance on `ran (matrixMarginalOp e f)`. -/
instance instHasOrthogonalProjectionRangeMatrixMarginalOp
    (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m) :
    (matrixMarginalOp e f).range.HasOrthogonalProjection := by
  have : CompleteSpace (matrixMarginalOp e f).range :=
    (isClosed_range_matrixMarginalOp e f).completeSpace_coe
  infer_instance

/-- Orthogonal projection instance on `ran (matrixMarginalOp e f)*`. -/
instance instHasOrthogonalProjectionRangeAdjointMatrixMarginalOp
    (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m) :
    (matrixMarginalOp e f).adjoint.range.HasOrthogonalProjection := by
  have : CompleteSpace (matrixMarginalOp e f).adjoint.range :=
    ((matrixMarginalOp e f).isClosed_range_adjoint_of_isClosed_range
      (isClosed_range_matrixMarginalOp e f)).completeSpace_coe
  infer_instance

/-- Adjoint of `matrixMarginalOp e f`: `A*(y, x) = y eᵀ + f xᵀ`. -/
theorem adjoint_matrixMarginalOp_apply (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m)
    (p : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixMarginalOp e f).adjoint p =
      Matrix.vecMulVec p.fst.ofLp e.ofLp + Matrix.vecMulVec f.ofLp p.snd.ofLp := by
  refine ext_inner_left ℝ fun T ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd, matrixMarginalOp_apply_fst,
    matrixMarginalOp_apply_snd, inner_add_right]
  have h1 :
      ⟪WithLp.toLp 2 (T *ᵥ e.ofLp), p.fst⟫_ℝ = ⟪T, Matrix.vecMulVec p.fst.ofLp e.ofLp⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 :
      ⟪WithLp.toLp 2 (Tᵀ *ᵥ f.ofLp), p.snd⟫_ℝ = ⟪T, Matrix.vecMulVec f.ofLp p.snd.ofLp⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]

/-- Intertwining of the Moore–Penrose inverse under `matrixToHilbertSchmidtEquiv`. -/
theorem moorePenrose_matrixMarginalOp_eq (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m)
    (p : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixMarginalOp e f).moorePenrose (isClosed_range_matrixMarginalOp e f) p =
      matrixToHilbertSchmidtEquiv.symm
        ((marginalOp e f).moorePenrose (isClosed_range_marginalOp e f) p) := by
  set A := matrixMarginalOp e f
  have hA := isClosed_range_matrixMarginalOp e f
  set Φ := matrixToHilbertSchmidtEquiv (m := m) (n := n)
  set A₀ := marginalOp e f
  have hA₀ := isClosed_range_marginalOp e f
  set B : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
      (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n))
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (WithLp.instProdNormedAddCommGroup 2
        (EuclideanSpace ℝ m) (EuclideanSpace ℝ n)).toAddCommMonoid
      (Matrix m n ℝ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      WithLp.instProdInnerProductSpace.toModule
      instFrobeniusInnerProductSpaceReal.toModule :=
    LinearMap.mkContinuous
      { toFun q := Φ.symm (A₀.moorePenrose hA₀ q)
        map_add' q₁ q₂ := by rw [map_add, map_add]
        map_smul' c q := by rw [map_smul, map_smul, RingHom.id_apply] }
      ‖A₀.moorePenrose hA₀‖ fun q ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
        exact (A₀.moorePenrose hA₀).le_opNorm q
  have hAT : ∀ T : Matrix m n ℝ, A T = A₀ (Φ T) := fun T ↦ rfl
  have hBq : ∀ q : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n),
      B q = Φ.symm (A₀.moorePenrose hA₀ q) := fun q ↦ rfl
  have hmp0 := A₀.isMoorePenroseInverse_moorePenrose hA₀
  have hmp : LinearMap.IsMoorePenroseInverse A.toLinearMap B.toLinearMap := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun T ↦ ?_
      change A (B (A T)) = A T
      rw [hAT T, hBq, hAT, Φ.apply_symm_apply]
      exact LinearMap.congr_fun hmp0.comp_comp_self (Φ T)
    · refine LinearMap.ext fun q ↦ ?_
      change B (A (B q)) = B q
      rw [hBq q, hAT, Φ.apply_symm_apply, hBq]
      exact congrArg Φ.symm (LinearMap.congr_fun hmp0.comp_comp_self' q)
    · intro q₁ q₂
      change ⟪A (B q₁), q₂⟫_ℝ = ⟪q₁, A (B q₂)⟫_ℝ
      rw [hBq q₁, hBq q₂, hAT, hAT, Φ.apply_symm_apply, Φ.apply_symm_apply]
      exact hmp0.isSymmetric_comp q₁ q₂
    · intro S T
      change ⟪B (A S), T⟫_ℝ = ⟪S, B (A T)⟫_ℝ
      rw [hAT S, hAT T, hBq, hBq, ← Φ.inner_map_map, ← Φ.inner_map_map (x := S),
        Φ.apply_symm_apply, Φ.apply_symm_apply]
      exact hmp0.isSymmetric_comp' (Φ S) (Φ T)
  have hBeq : B = A.moorePenrose hA :=
    (A.eq_moorePenrose_iff_isMoorePenroseInverse hA B).mp hmp
  exact (DFunLike.congr_fun hBeq p).symm

/-! ### Moore–Penrose inverse of `matrixMarginalOp` -/

/-- Closed-form Moore–Penrose inverse of `matrixMarginalOp e f` on `Matrix m n ℝ` when `e ≠ 0`
and `f ≠ 0`. -/
theorem moorePenrose_matrixMarginalOp_of_ne_zero {e : EuclideanSpace ℝ n} {f : EuclideanSpace ℝ m}
    (he : e ≠ 0) (hf : f ≠ 0) (p : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixMarginalOp e f).moorePenrose (isClosed_range_matrixMarginalOp e f) p =
      (‖e‖ ^ 2)⁻¹ • (Matrix.vecMulVec p.fst.ofLp e.ofLp -
          (⟪f, p.fst⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • Matrix.vecMulVec f.ofLp e.ofLp) +
        (‖f‖ ^ 2)⁻¹ • (Matrix.vecMulVec f.ofLp p.snd.ofLp -
          (⟪e, p.snd⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • Matrix.vecMulVec f.ofLp e.ofLp) := by
  rw [moorePenrose_matrixMarginalOp_eq, moorePenrose_marginalOp_of_ne_zero he hf]
  simp [map_add, map_sub, map_smul]

/-- Moore–Penrose inverse of `matrixMarginalOp 0 f` when `f ≠ 0`. -/
theorem moorePenrose_matrixMarginalOp_of_left_zero {f : EuclideanSpace ℝ m} (hf : f ≠ 0)
    (p : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixMarginalOp (0 : EuclideanSpace ℝ n) f).moorePenrose
        (isClosed_range_matrixMarginalOp (0 : EuclideanSpace ℝ n) f) p =
      (‖f‖ ^ 2)⁻¹ • Matrix.vecMulVec f.ofLp p.snd.ofLp := by
  rw [moorePenrose_matrixMarginalOp_eq, moorePenrose_marginalOp_of_left_zero hf]
  simp [map_smul]

/-- Moore–Penrose inverse of `matrixMarginalOp e 0` when `e ≠ 0`. -/
theorem moorePenrose_matrixMarginalOp_of_right_zero {e : EuclideanSpace ℝ n} (he : e ≠ 0)
    (p : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixMarginalOp e (0 : EuclideanSpace ℝ m)).moorePenrose
        (isClosed_range_matrixMarginalOp e (0 : EuclideanSpace ℝ m)) p =
      (‖e‖ ^ 2)⁻¹ • Matrix.vecMulVec p.fst.ofLp e.ofLp := by
  rw [moorePenrose_matrixMarginalOp_eq, moorePenrose_marginalOp_of_right_zero he]
  simp [map_smul]

/-- Moore–Penrose inverse of `matrixMarginalOp 0 0` is `0`. -/
theorem moorePenrose_matrixMarginalOp_of_eq_zero
    (p : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixMarginalOp (0 : EuclideanSpace ℝ n) (0 : EuclideanSpace ℝ m)).moorePenrose
        (isClosed_range_matrixMarginalOp
          (0 : EuclideanSpace ℝ n) (0 : EuclideanSpace ℝ m)) p = 0 := by
  rw [moorePenrose_matrixMarginalOp_eq, moorePenrose_marginalOp_of_eq_zero, map_zero]

/-! ### Orthogonal projections onto `ran A` and `ran A*` for matrices -/

private lemma starProjection_eq_of_submodule_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M₁ M₂ : Submodule ℝ H}
    [h₁ : M₁.HasOrthogonalProjection] [h₂ : M₂.HasOrthogonalProjection]
    (hM : M₁ = M₂) (x : H) :
    M₁.starProjection x = M₂.starProjection x := by
  subst hM
  have : h₁ = h₂ := Subsingleton.elim h₁ h₂
  rw [this]

private lemma starProjection_range_adjoint_matrixMarginalOp_eq_moorePenrose
    (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m) (T : Matrix m n ℝ) :
    (matrixMarginalOp e f).adjoint.range.starProjection T =
      (matrixMarginalOp e f).moorePenrose (isClosed_range_matrixMarginalOp e f)
        (matrixMarginalOp e f T) := by
  have hA := isClosed_range_matrixMarginalOp e f
  have hrange : (matrixMarginalOp e f).adjoint.range = (matrixMarginalOp e f).kerᗮ :=
    (matrixMarginalOp e f).range_adjoint_eq_orthogonal_ker_of_isClosed_range hA
  have hcomp := DFunLike.congr_fun
    ((matrixMarginalOp e f).moorePenrose_comp_eq_starProjection_ker_orthogonal hA) T
  rw [starProjection_eq_of_submodule_eq hrange T, ← hcomp]
  rfl

/-- Closed-form orthogonal projection onto `ran (matrixMarginalOp e f)` when `e ≠ 0` and `f ≠ 0`. -/
theorem starProjection_range_matrixMarginalOp_of_ne_zero
    {e : EuclideanSpace ℝ n} {f : EuclideanSpace ℝ m} (he : e ≠ 0) (hf : f ≠ 0)
    (p : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixMarginalOp e f).range.starProjection p =
      WithLp.toLp 2
        (p.fst - ((⟪f, p.fst⟫_ℝ - ⟪e, p.snd⟫_ℝ) / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • f,
         p.snd - ((⟪e, p.snd⟫_ℝ - ⟪f, p.fst⟫_ℝ) / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • e) := by
  rw [starProjection_eq_of_submodule_eq (range_matrixMarginalOp e f) p]
  exact starProjection_range_marginalOp_of_ne_zero he hf p

/-- Closed-form orthogonal projection onto `ran (matrixMarginalOp e f)*` when `e ≠ 0` and `f ≠ 0`:
`P_{ran A*}(T) = ‖e‖⁻² T e eᵀ + ‖f‖⁻² f fᵀ T - (fᵀ T e / (‖e‖² ‖f‖²)) f eᵀ`. -/
theorem starProjection_range_adjoint_matrixMarginalOp_of_ne_zero
    {e : EuclideanSpace ℝ n} {f : EuclideanSpace ℝ m} (he : e ≠ 0) (hf : f ≠ 0)
    (T : Matrix m n ℝ) :
    (matrixMarginalOp e f).adjoint.range.starProjection T =
      (‖e‖ ^ 2)⁻¹ • Matrix.vecMulVec (T *ᵥ e.ofLp) e.ofLp +
        (‖f‖ ^ 2)⁻¹ • Matrix.vecMulVec f.ofLp (Tᵀ *ᵥ f.ofLp) -
        (⟪f, WithLp.toLp 2 (T *ᵥ e.ofLp)⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2)) •
          Matrix.vecMulVec f.ofLp e.ofLp := by
  rw [starProjection_range_adjoint_matrixMarginalOp_eq_moorePenrose,
    moorePenrose_matrixMarginalOp_eq, matrixMarginalOp_def]
  have hA0 := isClosed_range_marginalOp e f
  have hcomp0 := DFunLike.congr_fun
    ((marginalOp e f).moorePenrose_comp_eq_starProjection_ker_orthogonal hA0)
    (matrixToHilbertSchmidtEquiv T)
  simp only [ContinuousLinearMap.comp_apply] at hcomp0
  have hrange0 : (marginalOp e f).adjoint.range = (marginalOp e f).kerᗮ :=
    (marginalOp e f).range_adjoint_eq_orthogonal_ker_of_isClosed_range hA0
  rw [hcomp0, ← starProjection_eq_of_submodule_eq hrange0,
    starProjection_range_adjoint_marginalOp_of_ne_zero he hf,
    map_sub, map_add, map_smul, map_smul, map_smul,
    matrixToHilbertSchmidtEquiv_symm_hsRankOne,
    matrixToHilbertSchmidtEquiv_symm_hsRankOne,
    matrixToHilbertSchmidtEquiv_symm_hsRankOne,
    toContinuousLinearMap_matrixToHilbertSchmidtEquiv, adjoint_matrixToCLM,
    matrixToCLM_apply, matrixToCLM_apply]

/-- Orthogonal projection onto `ran (matrixMarginalOp 0 f)` when `f ≠ 0`: `p ↦ (0, p.snd)`. -/
theorem starProjection_range_matrixMarginalOp_of_left_zero {f : EuclideanSpace ℝ m} (hf : f ≠ 0)
    (p : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixMarginalOp (0 : EuclideanSpace ℝ n) f).range.starProjection p =
      WithLp.toLp 2 (0, p.snd) := by
  rw [starProjection_eq_of_submodule_eq (range_matrixMarginalOp (0 : EuclideanSpace ℝ n) f) p]
  exact starProjection_range_marginalOp_of_left_zero hf p

/-- Orthogonal projection onto `ran (matrixMarginalOp e 0)` when `e ≠ 0`: `p ↦ (p.fst, 0)`. -/
theorem starProjection_range_matrixMarginalOp_of_right_zero {e : EuclideanSpace ℝ n} (he : e ≠ 0)
    (p : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixMarginalOp e (0 : EuclideanSpace ℝ m)).range.starProjection p =
      WithLp.toLp 2 (p.fst, 0) := by
  rw [starProjection_eq_of_submodule_eq (range_matrixMarginalOp e (0 : EuclideanSpace ℝ m)) p]
  exact starProjection_range_marginalOp_of_right_zero he p

/-- Orthogonal projection onto `ran (matrixMarginalOp 0 0)` is `0`. -/
theorem starProjection_range_matrixMarginalOp_of_eq_zero
    (p : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixMarginalOp (0 : EuclideanSpace ℝ n) (0 : EuclideanSpace ℝ m)).range.starProjection p =
      0 := by
  rw [starProjection_eq_of_submodule_eq
    (range_matrixMarginalOp (0 : EuclideanSpace ℝ n) (0 : EuclideanSpace ℝ m)) p]
  exact starProjection_range_marginalOp_of_eq_zero p

/-- Orthogonal projection onto `ran (matrixMarginalOp 0 f)*` when `f ≠ 0`. -/
theorem starProjection_range_adjoint_matrixMarginalOp_of_left_zero {f : EuclideanSpace ℝ m}
    (hf : f ≠ 0) (T : Matrix m n ℝ) :
    (matrixMarginalOp (0 : EuclideanSpace ℝ n) f).adjoint.range.starProjection T =
      (‖f‖ ^ 2)⁻¹ • Matrix.vecMulVec f.ofLp (Tᵀ *ᵥ f.ofLp) := by
  rw [starProjection_range_adjoint_matrixMarginalOp_eq_moorePenrose,
    moorePenrose_matrixMarginalOp_of_left_zero hf, matrixMarginalOp_apply_snd, WithLp.ofLp_toLp]

/-- Orthogonal projection onto `ran (matrixMarginalOp e 0)*` when `e ≠ 0`. -/
theorem starProjection_range_adjoint_matrixMarginalOp_of_right_zero {e : EuclideanSpace ℝ n}
    (he : e ≠ 0) (T : Matrix m n ℝ) :
    (matrixMarginalOp e (0 : EuclideanSpace ℝ m)).adjoint.range.starProjection T =
      (‖e‖ ^ 2)⁻¹ • Matrix.vecMulVec (T *ᵥ e.ofLp) e.ofLp := by
  rw [starProjection_range_adjoint_matrixMarginalOp_eq_moorePenrose,
    moorePenrose_matrixMarginalOp_of_right_zero he, matrixMarginalOp_apply_fst, WithLp.ofLp_toLp]

/-- Orthogonal projection onto `ran (matrixMarginalOp 0 0)*` is `0`. -/
theorem starProjection_range_adjoint_matrixMarginalOp_of_eq_zero (T : Matrix m n ℝ) :
    (matrixMarginalOp
      (0 : EuclideanSpace ℝ n) (0 : EuclideanSpace ℝ m)).adjoint.range.starProjection T = 0 := by
  rw [starProjection_range_adjoint_matrixMarginalOp_eq_moorePenrose,
    moorePenrose_matrixMarginalOp_of_eq_zero]

end MatrixHilbertSchmidtBridge

end Papers.arxiv_2105_12222
