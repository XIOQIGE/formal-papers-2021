module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08081.IlyushechkinSymm
public import Papers.arxiv_2107_08081.JacobianDiscriminant
public import Papers.arxiv_2107_08081.RootSpaces

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import Papers.arxiv_2107_08081.CommutingOperators
import Papers.arxiv_2107_08081.HermitianMatrices
import Papers.arxiv_2107_08081.OrthogonalPair
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Real Symmetric Matrices, $(\mathfrak{gl}(n, \mathbb{R}), \mathfrak{so}(n))$, and Parlett Formulas

This file formalizes the real symmetric matrix discriminant across §1.1–§1.3 (equations `(1.1)`
and `(1.2)`), §1.8 (Parlett's formulas), §2.3.1, §2.6.1, and §2.9.1 of Mustapha Raïs,
*Discriminants et sommes de carrés* (`arXiv:2107.08081v1`). Lax's theorem (§1.7) and Domokos's
theorem (§1.9) on the discriminant-vanishing subspace $V$ are proved in `DomokosSubspace.lean`.
All proofs use only standard Lean axioms.

## Main declarations

* `GlReal`, `glRealPair`, `glRealPEquiv`, `finrank_glReal_kSub_and_p`: real Frobenius inner
  product Lie algebra $\mathfrak{gl}(n, \mathbb{R})$ with $\langle X, Y \rangle =
  \mathrm{Tr}(X Y^T)$, Cartan involution $\theta(X) = -X^T$, $\mathfrak{k} =
  \mathfrak{so}(n)$ ($s = n(n-1)/2$), and $\mathfrak{p} \simeq \mathrm{Sym}_n(\mathbb{R})$
  ($r = n(n+1)/2$).
* `symmCartan`, `symmDiagMap`, `isCartanSubspace_symmCartan`, `symmCentralizerK_eq_bot`,
  `exists_specialOrthogonal_conj_diagonal`: diagonal Cartan subspace $\mathfrak{a}$ of rank $n$,
  maximal-rank property $\mathfrak{m} = 0$, and spectral diagonalization by $SO(n)$.
* `symmRootForm`, `symm_rootSpace_eq`, `symm_multiplicity_eq_one`, `symm_roots_eq`,
  `symm_pRootSpace_and_kRootSpace_eq`, `isPositiveSystem_symmPositiveRoots`,
  `symm_charpoly_and_discriminant_diag`: §2.3.1 and §2.6.1 root-space and characteristic-polynomial
  formulas.
* `symm_discriminant_eq_charpoly_discr`, `symm_unique_so_invariant_discriminant`,
  `symm_discriminant_eq_polyP_eq_polyQ_eq_det_opG`: §1.1, §1.3 eq. `(1.2)`, §1.8 second Parlett
  formula, and §2.3.1 global identities $D(X) = P_{r-n}(X) = Q_s(X) = \det g(X)$.
* `symmPowerSumFun`, `symm_powerSum_gradWedgeNormSq_eq_discriminant`, `symmCharpolyCoeffFun`,
  `symm_charpolyCoeff_det_gram_eq_discriminant`: §2.9.1 power-sum gradient-wedge identity and
  §1.2 eq. `(1.1)` / §1.8 first Parlett formula $D(X) = \det \Omega(X)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08081

open Module
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### §1.2, §1.3, §2.3.1 The symmetric pair $(\mathfrak{gl}(n, \mathbb{R}), \mathfrak{so}(n))$ -/

/-- Wrapper type for `Matrix (Fin n) (Fin n) ℝ` viewed as the real Lie algebra `gl(n, ℝ)` equipped
with the Frobenius inner product `⟪X, Y⟫_ℝ = Tr(X Yᵀ)` (`main.tex:244`). -/
@[ext]
structure GlReal (n : ℕ) where
  /-- Underlying `n × n` real matrix. -/
  mat : Matrix (Fin n) (Fin n) ℝ

namespace GlReal

variable {n : ℕ}

instance instAddCommGroup : AddCommGroup (GlReal n) where
  add X Y := ⟨X.mat + Y.mat⟩
  zero := ⟨0⟩
  neg X := ⟨-X.mat⟩
  sub X Y := ⟨X.mat - Y.mat⟩
  nsmul k X := ⟨k • X.mat⟩
  zsmul k X := ⟨k • X.mat⟩
  add_assoc X Y Z := GlReal.ext (add_assoc X.mat Y.mat Z.mat)
  zero_add X := GlReal.ext (zero_add X.mat)
  add_zero X := GlReal.ext (add_zero X.mat)
  neg_add_cancel X := GlReal.ext (neg_add_cancel X.mat)
  add_comm X Y := GlReal.ext (add_comm X.mat Y.mat)
  sub_eq_add_neg X Y := GlReal.ext (sub_eq_add_neg X.mat Y.mat)
  nsmul_zero X := GlReal.ext (zero_smul ℕ X.mat)
  nsmul_succ k X := GlReal.ext (succ_nsmul X.mat k)
  zsmul_zero' X := GlReal.ext (zero_smul ℤ X.mat)
  zsmul_succ' k X := GlReal.ext (SubNegMonoid.zsmul_succ' k X.mat)
  zsmul_neg' k X := GlReal.ext (SubNegMonoid.zsmul_neg' k X.mat)

instance instModuleReal : Module ℝ (GlReal n) where
  smul c X := ⟨c • X.mat⟩
  one_smul X := GlReal.ext (one_smul ℝ X.mat)
  mul_smul a b X := GlReal.ext (mul_smul a b X.mat)
  smul_zero c := GlReal.ext (smul_zero c)
  smul_add c X Y := GlReal.ext (smul_add c X.mat Y.mat)
  add_smul a b X := GlReal.ext (add_smul a b X.mat)
  zero_smul X := GlReal.ext (zero_smul ℝ X.mat)

@[simp] theorem mat_zero : (0 : GlReal n).mat = 0 := by rfl
@[simp] theorem mat_add (X Y : GlReal n) : (X + Y).mat = X.mat + Y.mat := by rfl
@[simp] theorem mat_neg (X : GlReal n) : (-X).mat = -X.mat := by rfl
@[simp] theorem mat_sub (X Y : GlReal n) : (X - Y).mat = X.mat - Y.mat := by rfl
@[simp] theorem mat_smul (c : ℝ) (X : GlReal n) : (c • X).mat = c • X.mat := by rfl

instance instLieRing : LieRing (GlReal n) where
  bracket X Y := ⟨X.mat * Y.mat - Y.mat * X.mat⟩
  add_lie X Y Z := GlReal.ext (by
    change (X.mat + Y.mat) * Z.mat - Z.mat * (X.mat + Y.mat) =
      (X.mat * Z.mat - Z.mat * X.mat) + (Y.mat * Z.mat - Z.mat * Y.mat); noncomm_ring)
  lie_add X Y Z := GlReal.ext (by
    change X.mat * (Y.mat + Z.mat) - (Y.mat + Z.mat) * X.mat =
      (X.mat * Y.mat - Y.mat * X.mat) + (X.mat * Z.mat - Z.mat * X.mat); noncomm_ring)
  lie_self X := GlReal.ext (sub_self _)
  leibniz_lie X Y Z := GlReal.ext (by
    change X.mat * (Y.mat * Z.mat - Z.mat * Y.mat) - (Y.mat * Z.mat - Z.mat * Y.mat) * X.mat =
      (X.mat * Y.mat - Y.mat * X.mat) * Z.mat - Z.mat * (X.mat * Y.mat - Y.mat * X.mat) +
      (Y.mat * (X.mat * Z.mat - Z.mat * X.mat) - (X.mat * Z.mat - Z.mat * X.mat) * Y.mat)
    noncomm_ring)

instance instLieAlgebra : LieAlgebra ℝ (GlReal n) where
  lie_smul c X Y := GlReal.ext (by
    change X.mat * (c • Y.mat) - (c • Y.mat) * X.mat = c • (X.mat * Y.mat - Y.mat * X.mat)
    simp [smul_sub])

@[simp] theorem mat_lie (X Y : GlReal n) : ⁅X, Y⁆.mat = X.mat * Y.mat - Y.mat * X.mat := by rfl

/-- Linear equivalence `GlReal n ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ` (`dim gl(n, ℝ) = n²`). -/
def toMatrixEquiv (n : ℕ) : GlReal n ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := GlReal.mat
  invFun := GlReal.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (GlReal n) :=
  FiniteDimensional.of_injective (toMatrixEquiv n).toLinearMap (toMatrixEquiv n).injective

theorem finrank_eq (n : ℕ) : Module.finrank ℝ (GlReal n) = n * n := by
  rw [(toMatrixEquiv n).finrank_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one]

noncomputable instance instInnerProductCore : InnerProductSpace.Core ℝ (GlReal n) where
  inner X Y := Matrix.trace (X.mat * Y.matᵀ)
  conj_inner_symm X Y := by
    simp only [starRingEnd_apply, star_trivial]
    rw [← Matrix.trace_transpose (Y.mat * X.matᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  re_inner_nonneg X := by
    simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  add_left X Y Z := by
    change Matrix.trace ((X.mat + Y.mat) * Z.matᵀ) = _
    rw [Matrix.add_mul, Matrix.trace_add]
  smul_left X Y c := by
    change Matrix.trace ((c • X.mat) * Y.matᵀ) = _
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, starRingEnd_apply, star_trivial]
  definite X hX := by
    change Matrix.trace (X.mat * X.matᵀ) = 0 at hX
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at hX
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (X.mat i j)).mp hX
    apply GlReal.ext; apply Matrix.ext; intro i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (X.mat i k)).mp
      (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hij

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (GlReal n) :=
  instInnerProductCore.toNormedAddCommGroup

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (GlReal n) :=
  InnerProductSpace.ofCore instInnerProductCore.toCore

theorem inner_def (X Y : GlReal n) : ⟪X, Y⟫_ℝ = Matrix.trace (X.mat * Y.matᵀ) := by rfl

theorem norm_sq_eq (X : GlReal n) : ‖X‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (X.mat i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

noncomputable instance instNormedLieRing : TauCeti.NormedLieRing (GlReal n) where
noncomputable instance instNormedLieAlgebra : TauCeti.NormedLieAlgebra ℝ (GlReal n) where
noncomputable instance instInnerProductLieAlgebra :
    LieAlgebra.InnerProductLieAlgebra ℝ (GlReal n) where

end GlReal

/-- Cartan involution `θ(X) = -Xᵀ` on `gl(n, ℝ)` (`main.tex:806-812`). -/
def glRealTheta (n : ℕ) : GlReal n ≃ₗ⁅ℝ⁆ GlReal n where
  toFun X := ⟨-X.matᵀ⟩
  invFun X := ⟨-X.matᵀ⟩
  left_inv X := GlReal.ext <| by change -(-X.matᵀ)ᵀ = X.mat; simp
  right_inv X := GlReal.ext <| by change -(-X.matᵀ)ᵀ = X.mat; simp
  map_add' X Y := GlReal.ext <| by
    change -(X + Y).matᵀ = -X.matᵀ + -Y.matᵀ; rw [GlReal.mat_add, Matrix.transpose_add, neg_add]
  map_smul' c X := GlReal.ext <| by
    change -(c • X).matᵀ = c • (-X.matᵀ); rw [GlReal.mat_smul, Matrix.transpose_smul, smul_neg]
  map_lie' {X Y} := GlReal.ext <| by
    change -(X.mat * Y.mat - Y.mat * X.mat)ᵀ = (-X.matᵀ) * (-Y.matᵀ) - (-Y.matᵀ) * (-X.matᵀ)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]; noncomm_ring

/-- The symmetric Lie pair `(gl(n, ℝ), so(n))` with Cartan involution `θ(X) = -Xᵀ` and invariant
bilinear form `B(X, Y) = Tr(X Y)` (`main.tex:806-812`). -/
noncomputable def glRealPair (n : ℕ) : SymmetricLiePair (GlReal n) :=
  SymmetricLiePair.ofInvariantBilin (glRealTheta n)
    (fun X ↦ GlReal.ext <| by change -(-X.matᵀ)ᵀ = X.mat; simp)
    { toFun := fun X ↦
        { toFun := fun Y ↦ Matrix.trace (X.mat * Y.mat)
          map_add' := fun Y Z ↦ by rw [GlReal.mat_add, Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c Y ↦ by
            change Matrix.trace (X.mat * (c • Y.mat)) = _
            rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun X Y ↦ LinearMap.ext fun Z ↦ by
        change Matrix.trace ((X.mat + Y.mat) * Z.mat) = _; rw [Matrix.add_mul, Matrix.trace_add]
        rfl
      map_smul' := fun c X ↦ LinearMap.ext fun Y ↦ by
        change Matrix.trace ((c • X.mat) * Y.mat) = _
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl }
    (fun X Y Z ↦ by
      change Matrix.trace ((X.mat * Y.mat - Y.mat * X.mat) * Z.mat) +
        Matrix.trace (Y.mat * (X.mat * Z.mat - Z.mat * X.mat)) = 0
      rw [← Matrix.trace_add]
      have heq : (X.mat * Y.mat - Y.mat * X.mat) * Z.mat +
          Y.mat * (X.mat * Z.mat - Z.mat * X.mat) =
          (X.mat * Y.mat) * Z.mat - Y.mat * (Z.mat * X.mat) := by noncomm_ring
      rw [heq, Matrix.trace_sub, ← Matrix.mul_assoc Y.mat Z.mat X.mat,
        Matrix.trace_mul_comm (Y.mat * Z.mat) X.mat, Matrix.mul_assoc, sub_self])
    (fun X Y ↦ by
      change Matrix.trace ((-X.matᵀ) * (-Y.matᵀ)) = Matrix.trace (X.mat * Y.mat)
      rw [neg_mul_neg, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm])
    (fun X Y ↦ by
      change ⟪X, Y⟫_ℝ = -Matrix.trace (X.mat * (-Y.matᵀ))
      rw [GlReal.inner_def, Matrix.mul_neg, Matrix.trace_neg, neg_neg])

@[simp]
theorem glRealPair_theta {n : ℕ} (X : GlReal n) :
    (glRealPair n).theta X = ⟨-X.matᵀ⟩ := by rfl

theorem mem_glReal_kSub_iff {n : ℕ} (Z : GlReal n) :
    Z ∈ (glRealPair n).kSub ↔ Z.matᵀ = -Z.mat := by
  rw [SymmetricLiePair.mem_kSub, glRealPair_theta, GlReal.ext_iff, neg_eq_iff_eq_neg, eq_comm]

theorem mem_glReal_p_iff {n : ℕ} (X : GlReal n) :
    X ∈ (glRealPair n).p ↔ X.mat.IsSymm := by
  rw [SymmetricLiePair.mem_p, glRealPair_theta, GlReal.ext_iff]
  exact ⟨fun h ↦ by change X.matᵀ = X.mat; simpa [GlReal.mat_neg] using h,
    fun h ↦ by change -X.matᵀ = -X.mat; rw [h.eq]⟩

/-- Isometric identification `symmMatricesSubmodule n ℝ ≃ₗᵢ[ℝ] (glRealPair n).p`. -/
@[expose] noncomputable def glRealPEquiv (n : ℕ) :
    symmMatricesSubmodule n ℝ ≃ₗᵢ[ℝ] (glRealPair n).p :=
  LinearEquiv.isometryOfInner
    { toFun := fun X ↦ ⟨⟨X.1⟩, (mem_glReal_p_iff _).mpr (mem_symmMatricesSubmodule.mp X.2)⟩
      invFun := fun Y ↦ ⟨Y.1.mat, mem_symmMatricesSubmodule.mpr ((mem_glReal_p_iff _).mp Y.2)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (GlReal.ext rfl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun A B ↦ by
      change Matrix.trace (A.1 * B.1ᵀ) = ⟪A, B⟫_ℝ
      rw [symmMatricesSubmodule_inner_eq_trace_mul, symmMatricesSubmodule_coe_transpose B]

@[simp]
theorem glRealPEquiv_mat {n : ℕ} (A : symmMatricesSubmodule n ℝ) :
    ((glRealPEquiv n A) : GlReal n).mat = A.1 := by rfl

/-- §1.3 & §2.3.1 (`main.tex:285, 812`): `dim k = n(n-1)/2` and `dim p = n(n+1)/2`. -/
theorem finrank_glReal_kSub_and_p (n : ℕ) :
    Module.finrank ℝ (glRealPair n).kSub = n * (n - 1) / 2 ∧
    Module.finrank ℝ (glRealPair n).p = n * (n + 1) / 2 := by
  have hp : Module.finrank ℝ (glRealPair n).p = n * (n + 1) / 2 := by
    rw [← (glRealPEquiv n).toLinearEquiv.finrank_eq, finrank_symmMatricesSubmodule]
  refine ⟨?_, hp⟩
  let ek : (glRealPair n).kSub ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin n) ℝ :=
    { toFun := fun Z ↦ ⟨Z.1.mat, (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ Z.1.mat).mpr
        ((mem_glReal_kSub_iff Z.1).mp Z.2)⟩
      invFun := fun A ↦ ⟨⟨A.1⟩, (mem_glReal_kSub_iff _).mpr
        ((LieAlgebra.Orthogonal.mem_so (Fin n) ℝ A.1).mp A.2)⟩
      left_inv := fun _ ↦ Subtype.ext (GlReal.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [ek.finrank_eq, finrank_so]

/-! ### §2.3.1 Diagonal Cartan subspace, maximal rank, and $SO(n)$ diagonalization -/

/-- Diagonal embedding `(Fin n → ℝ) →ₗ[ℝ] (glRealPair n).p`. -/
def symmDiagMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (glRealPair n).p where
  toFun x := ⟨⟨Matrix.diagonal x⟩, (mem_glReal_p_iff _).mpr (Matrix.isSymm_diagonal x)⟩
  map_add' x y := Subtype.ext <| GlReal.ext <| by
    change Matrix.diagonal (x + y) = Matrix.diagonal x + Matrix.diagonal y
    exact (Matrix.diagonal_add x y).symm
  map_smul' c x := Subtype.ext <| GlReal.ext <| by
    change Matrix.diagonal (c • x) = c • Matrix.diagonal x
    exact Matrix.diagonal_smul c x

@[simp]
theorem symmDiagMap_mat {n : ℕ} (x : Fin n → ℝ) :
    ((symmDiagMap n x) : GlReal n).mat = Matrix.diagonal x := by rfl

theorem symmDiagMap_injective (n : ℕ) : Function.Injective (symmDiagMap n) := fun x y h ↦ by
  ext i
  have hm := congrFun (congrFun (congrArg GlReal.mat (congrArg Subtype.val h)) i) i
  simpa using hm

/-- Diagonal Cartan subspace `𝔞 ⊆ p` of `(glRealPair n)` (`main.tex:814-818`). -/
abbrev symmCartan (n : ℕ) : Submodule ℝ (glRealPair n).p := LinearMap.range (symmDiagMap n)

theorem exists_mkSymmCartan {n : ℕ} (u : symmCartan n) :
    ∃ x : Fin n → ℝ, u = ⟨symmDiagMap n x, ⟨x, rfl⟩⟩ := by
  obtain ⟨_, ⟨x, rfl⟩⟩ := u; exact ⟨x, rfl⟩

theorem finrank_symmCartan (n : ℕ) : Module.finrank ℝ (symmCartan n) = n := by
  rw [← (LinearEquiv.ofInjective (symmDiagMap n) (symmDiagMap_injective n)).finrank_eq,
    Module.finrank_pi, Fintype.card_fin]

theorem isCartanSubspace_symmCartan (n : ℕ) :
    (glRealPair n).IsCartanSubspace (symmCartan n) := by
  refine ⟨fun x hx y hy ↦ ?_, fun b hb hle ↦ le_antisymm hle ?_⟩
  · obtain ⟨vx, rfl⟩ := hx; obtain ⟨vy, rfl⟩ := hy
    apply GlReal.ext
    change Matrix.diagonal vx * Matrix.diagonal vy - Matrix.diagonal vy * Matrix.diagonal vx = 0
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]
  · intro y hy
    have hdiag : ∀ i j : Fin n, i ≠ j → y.1.mat i j = 0 := fun i j hij ↦ by
      have hcomm := congrFun (congrFun (congrArg GlReal.mat
        (hb y hy (symmDiagMap n (Pi.single i 1)) (hle ⟨Pi.single i 1, rfl⟩))) i) j
      have h0 : (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 0 := by simp [Ne.symm hij]
      simp only [GlReal.mat_lie, symmDiagMap_mat, Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Pi.single_eq_same, h0, GlReal.mat_zero, Matrix.zero_apply] at hcomm
      linarith
    refine ⟨fun i ↦ y.1.mat i i, Subtype.ext <| GlReal.ext <| Matrix.ext fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hdiag i j hij]

/-- §2.6.1 (`main.tex:1184`): `(gl(n, ℝ), so(n))` has maximal rank (`𝔪 = 0`). -/
theorem symmCentralizerK_eq_bot (n : ℕ) :
    (glRealPair n).centralizerK (symmCartan n) = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
  apply Subtype.ext; apply GlReal.ext; apply Matrix.ext; intro i j
  rw [Submodule.coe_zero, GlReal.mat_zero, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    have hskew := congrFun (congrFun ((mem_glReal_kSub_iff z.1).mp z.2) i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hskew; linarith
  · have hcomm := congrFun (congrFun (congrArg GlReal.mat
      (hz ⟨symmDiagMap n (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩)) i) j
    have h0 : (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 0 := by simp [Ne.symm hij]
    simp only [GlReal.mat_lie, symmDiagMap_mat, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Pi.single_eq_same, h0, GlReal.mat_zero, Matrix.zero_apply] at hcomm
    linarith

/-- **§2.3.1 Spectral Diagonalization by $SO(n)$ (`main.tex:822-823`)**: every real symmetric
matrix `A` is conjugate by a rotation `g ∈ SO(n)` to `Matrix.diagonal hA.eigenvalues`. -/
theorem exists_specialOrthogonal_conj_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    let hAh : A.IsHermitian := hA
    ∃ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      A = (g : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hAh.eigenvalues *
        (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  intro hAh
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mem : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := (hAh.eigenvectorUnitary).2
  have hUtU : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hspec : A = U * Matrix.diagonal hAh.eigenvalues * Uᵀ := by
    have h1 := hAh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc] using h1
  have hdet_sq : U.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hUtU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; nlinarith
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdet_neg
  · exact ⟨⟨U, hU_mem, hdet1⟩, hspec⟩
  · have hn : 1 ≤ n := by
      by_contra h0; push Not at h0
      have hn0 : n = 0 := by omega
      subst hn0; rw [Matrix.det_isEmpty] at hdet_neg; norm_num at hdet_neg
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun k : Fin n ↦ if (k : ℕ) = 0 then -1 else 1
    have hSt : Sᵀ = S := Matrix.diagonal_transpose _
    have hSS : S * S = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b; by_cases hab : a = b
      · subst hab; simp; split_ifs <;> norm_num
      · simp [hab]
    have hS_det : S.det = -1 := by
      rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hn⟩]
      · simp
      · intro k _ hk
        have hnz : (k : ℕ) ≠ 0 := fun hv ↦ hk (Fin.ext hv)
        simp [hnz]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    let G := U * S
    have hG_orth : G ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      calc (U * S)ᵀ * (U * S) = Sᵀ * (Uᵀ * U) * S := by
            rw [Matrix.transpose_mul]; noncomm_ring
        _ = 1 := by rw [hUtU, Matrix.mul_one, hSt, hSS]
    have hG_det : G.det = 1 := by rw [Matrix.det_mul, hdet_neg, hS_det]; norm_num
    refine ⟨⟨G, hG_orth, hG_det⟩, ?_⟩
    have hS_diag : S * Matrix.diagonal hAh.eigenvalues * Sᵀ = Matrix.diagonal hAh.eigenvalues := by
      rw [hSt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext a b; by_cases hab : a = b
      · subst hab; simp; split_ifs <;> ring
      · simp [hab]
    calc A = U * (S * Matrix.diagonal hAh.eigenvalues * Sᵀ) * Uᵀ := by rw [hS_diag]; exact hspec
      _ = G * Matrix.diagonal hAh.eigenvalues * Gᵀ := by
          dsimp [G]; rw [Matrix.transpose_mul]; noncomm_ring

/-- Orthogonal conjugation Lie automorphism `X ↦ Q * X * Qᵀ` of `GlReal n`. -/
def conjGlReal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) :
    GlReal n ≃ₗ⁅ℝ⁆ GlReal n :=
  let hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  { toFun := fun X ↦ ⟨Q * X.mat * Qᵀ⟩
    invFun := fun X ↦ ⟨Qᵀ * X.mat * Q⟩
    left_inv := fun X ↦ GlReal.ext <| by
      calc Qᵀ * (Q * X.mat * Qᵀ) * Q = (Qᵀ * Q) * X.mat * (Qᵀ * Q) := by noncomm_ring
        _ = X.mat := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
    right_inv := fun X ↦ GlReal.ext <| by
      calc Q * (Qᵀ * X.mat * Q) * Qᵀ = (Q * Qᵀ) * X.mat * (Q * Qᵀ) := by noncomm_ring
        _ = X.mat := by rw [hQ', Matrix.one_mul, Matrix.mul_one]
    map_add' := fun X Y ↦ GlReal.ext <| by
      change Q * (X.mat + Y.mat) * Qᵀ = Q * X.mat * Qᵀ + Q * Y.mat * Qᵀ; noncomm_ring
    map_smul' := fun c X ↦ GlReal.ext <| by
      change Q * (c • X.mat) * Qᵀ = c • (Q * X.mat * Qᵀ); rw [Matrix.mul_smul, Matrix.smul_mul]
    map_lie' := fun {X Y} ↦ GlReal.ext <| by
      change Q * (X.mat * Y.mat - Y.mat * X.mat) * Qᵀ =
        (Q * X.mat * Qᵀ) * (Q * Y.mat * Qᵀ) - (Q * Y.mat * Qᵀ) * (Q * X.mat * Qᵀ)
      calc Q * (X.mat * Y.mat - Y.mat * X.mat) * Qᵀ
          = Q * X.mat * (Qᵀ * Q) * Y.mat * Qᵀ - Q * Y.mat * (Qᵀ * Q) * X.mat * Qᵀ := by
            rw [hQ, Matrix.mul_one, Matrix.mul_one]; noncomm_ring
        _ = (Q * X.mat * Qᵀ) * (Q * Y.mat * Qᵀ) - (Q * Y.mat * Qᵀ) * (Q * X.mat * Qᵀ) := by
            noncomm_ring }

/-- Induced linear isometry `X ↦ Q * X * Qᵀ` on `(glRealPair n).p`. -/
@[expose] noncomputable def conjGlReal_p {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) :
    (glRealPair n).p ≃ₗᵢ[ℝ] (glRealPair n).p :=
  let hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  LinearEquiv.isometryOfInner
    { toFun := fun X ↦ ⟨⟨Q * X.1.mat * Qᵀ⟩, (mem_glReal_p_iff _).mpr <| by
        change (Q * X.1.mat * Qᵀ)ᵀ = Q * X.1.mat * Qᵀ
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          ((mem_glReal_p_iff _).mp X.2).eq, Matrix.mul_assoc]⟩
      invFun := fun X ↦ ⟨⟨Qᵀ * X.1.mat * Q⟩, (mem_glReal_p_iff _).mpr <| by
        change (Qᵀ * X.1.mat * Q)ᵀ = Qᵀ * X.1.mat * Q
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          ((mem_glReal_p_iff _).mp X.2).eq, Matrix.mul_assoc]⟩
      left_inv := fun X ↦ Subtype.ext <| GlReal.ext <| by
        calc Qᵀ * (Q * X.1.mat * Qᵀ) * Q = (Qᵀ * Q) * X.1.mat * (Qᵀ * Q) := by noncomm_ring
          _ = X.1.mat := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun X ↦ Subtype.ext <| GlReal.ext <| by
        calc Q * (Qᵀ * X.1.mat * Q) * Qᵀ = (Q * Qᵀ) * X.1.mat * (Q * Qᵀ) := by noncomm_ring
          _ = X.1.mat := by rw [hQ', Matrix.one_mul, Matrix.mul_one]
      map_add' := fun X Y ↦ Subtype.ext <| GlReal.ext <| by
        change Q * (X.1.mat + Y.1.mat) * Qᵀ = Q * X.1.mat * Qᵀ + Q * Y.1.mat * Qᵀ; noncomm_ring
      map_smul' := fun c X ↦ Subtype.ext <| GlReal.ext <| by
        change Q * (c • X.1.mat) * Qᵀ = c • (Q * X.1.mat * Qᵀ)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
    fun X Y ↦ by
      change Matrix.trace ((Q * X.1.mat * Qᵀ) * (Q * Y.1.mat * Qᵀ)ᵀ) =
        Matrix.trace (X.1.mat * Y.1.matᵀ)
      have heq : (Q * X.1.mat * Qᵀ) * (Q * Y.1.mat * Qᵀ)ᵀ = Q * (X.1.mat * Y.1.matᵀ) * Qᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc Q * X.1.mat * Qᵀ * (Q * (Y.1.matᵀ * Qᵀ))
            = Q * X.1.mat * (Qᵀ * Q) * Y.1.matᵀ * Qᵀ := by noncomm_ring
          _ = Q * (X.1.mat * Y.1.matᵀ) * Qᵀ := by rw [hQ, Matrix.mul_one]; noncomm_ring
      rw [heq, Matrix.trace_mul_comm (Q * (X.1.mat * Y.1.matᵀ)) Qᵀ, ← Matrix.mul_assoc Qᵀ Q, hQ,
        Matrix.one_mul]

/-- Induced linear equivalence `Z ↦ Q * Z * Qᵀ` on `(glRealPair n).kSub`. -/
def conjGlReal_kSub {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) :
    (glRealPair n).kSub ≃ₗ[ℝ] (glRealPair n).kSub :=
  let hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  { toFun := fun Z ↦ ⟨⟨Q * Z.1.mat * Qᵀ⟩, (mem_glReal_kSub_iff _).mpr <| by
      change (Q * Z.1.mat * Qᵀ)ᵀ = -(Q * Z.1.mat * Qᵀ)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (mem_glReal_kSub_iff _).mp Z.2]; noncomm_ring⟩
    invFun := fun Z ↦ ⟨⟨Qᵀ * Z.1.mat * Q⟩, (mem_glReal_kSub_iff _).mpr <| by
      change (Qᵀ * Z.1.mat * Q)ᵀ = -(Qᵀ * Z.1.mat * Q)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (mem_glReal_kSub_iff _).mp Z.2]; noncomm_ring⟩
    left_inv := fun Z ↦ Subtype.ext <| GlReal.ext <| by
      calc Qᵀ * (Q * Z.1.mat * Qᵀ) * Q = (Qᵀ * Q) * Z.1.mat * (Qᵀ * Q) := by noncomm_ring
        _ = Z.1.mat := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
    right_inv := fun Z ↦ Subtype.ext <| GlReal.ext <| by
      calc Q * (Qᵀ * Z.1.mat * Q) * Qᵀ = (Q * Qᵀ) * Z.1.mat * (Q * Qᵀ) := by noncomm_ring
        _ = Z.1.mat := by rw [hQ', Matrix.one_mul, Matrix.mul_one]
    map_add' := fun X Y ↦ Subtype.ext <| GlReal.ext <| by
      change Q * (X.1.mat + Y.1.mat) * Qᵀ = Q * X.1.mat * Qᵀ + Q * Y.1.mat * Qᵀ; noncomm_ring
    map_smul' := fun c X ↦ Subtype.ext <| GlReal.ext <| by
      change Q * (c • X.1.mat) * Qᵀ = c • (Q * X.1.mat * Qᵀ)
      rw [Matrix.mul_smul, Matrix.smul_mul] }

theorem symm_charpoly_opF_and_opG_conj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (X : (glRealPair n).p) :
    ((glRealPair n).opF (conjGlReal_p hQ X)).charpoly = ((glRealPair n).opF X).charpoly ∧
    ((glRealPair n).opG (conjGlReal_p hQ X)).charpoly = ((glRealPair n).opG X).charpoly ∧
    LinearMap.det ((glRealPair n).opG (conjGlReal_p hQ X)) =
      LinearMap.det ((glRealPair n).opG X) ∧
    (glRealPair n).discriminant (symmCartan n) (conjGlReal_p hQ X) =
      (glRealPair n).discriminant (symmCartan n) X := by
  let ep := (conjGlReal_p hQ).toLinearEquiv
  let ek := conjGlReal_kSub hQ
  have hopF : (glRealPair n).opF (conjGlReal_p hQ X) = ep.conj ((glRealPair n).opF X) := by
    apply LinearMap.ext; intro Y; obtain ⟨Z, rfl⟩ := ep.surjective Y
    rw [LinearEquiv.conj_apply_apply, ep.symm_apply_apply]
    apply Subtype.ext; rw [SymmetricLiePair.coe_opF_apply]
    change ⁅conjGlReal hQ X.1, ⁅conjGlReal hQ X.1, conjGlReal hQ Z.1⁆⁆ =
      conjGlReal hQ (((glRealPair n).opF X) Z : GlReal n)
    rw [SymmetricLiePair.coe_opF_apply, (conjGlReal hQ).map_lie, (conjGlReal hQ).map_lie]
  have hopG : (glRealPair n).opG (conjGlReal_p hQ X) = ek.conj ((glRealPair n).opG X) := by
    apply LinearMap.ext; intro Y; obtain ⟨Z, rfl⟩ := ek.surjective Y
    rw [LinearEquiv.conj_apply_apply, ek.symm_apply_apply]
    apply Subtype.ext; rw [SymmetricLiePair.coe_opG_apply]
    change ⁅conjGlReal hQ X.1, ⁅conjGlReal hQ X.1, conjGlReal hQ Z.1⁆⁆ =
      conjGlReal hQ (((glRealPair n).opG X) Z : GlReal n)
    rw [SymmetricLiePair.coe_opG_apply, (conjGlReal hQ).map_lie, (conjGlReal hQ).map_lie]
  have hcpF : ((glRealPair n).opF (conjGlReal_p hQ X)).charpoly =
      ((glRealPair n).opF X).charpoly := by rw [hopF, LinearEquiv.charpoly_conj]
  have hcpG : ((glRealPair n).opG (conjGlReal_p hQ X)).charpoly =
      ((glRealPair n).opG X).charpoly := by rw [hopG, LinearEquiv.charpoly_conj]
  have hdetG : LinearMap.det ((glRealPair n).opG (conjGlReal_p hQ X)) =
      LinearMap.det ((glRealPair n).opG X) := by
    rw [hopG]; exact LinearMap.det_conj ((glRealPair n).opG X) ek
  exact ⟨hcpF, hcpG, hdetG,
    by simp only [SymmetricLiePair.discriminant_def, SymmetricLiePair.polyP_def, hcpF]⟩

/-! ### §2.3.1 & §2.6.1 Root spaces, positive roots, and characteristic polynomials -/

/-- Root linear form `λ_{ij}(diag x) = x_i - x_j` on `symmCartan n` (`main.tex:1180`). -/
def symmRootForm {n : ℕ} (i j : Fin n) : Module.Dual ℝ (symmCartan n) where
  toFun u := u.1.1.mat i i - u.1.1.mat j j
  map_add' _ _ := by simp [sub_add_sub_comm]
  map_smul' _ _ := by simp [mul_sub]

@[simp]
theorem symmRootForm_diag {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    symmRootForm i j ⟨symmDiagMap n x, ⟨x, rfl⟩⟩ = x i - x j := by
  simp [symmRootForm]

theorem symmRootForm_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    symmRootForm i j ≠ 0 := fun h0 ↦ by
  have h := LinearMap.congr_fun h0 ⟨symmDiagMap n (Pi.single i (1 : ℝ)), ⟨_, rfl⟩⟩
  simp [hij.symm] at h

/-- §2.6.1 (`main.tex:1181`): `g_{λ_{ij}} = ℝ E_{ij}` for all `i ≠ j`. -/
theorem symm_rootSpace_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (glRealPair n).rootSpace (symmCartan n) (symmRootForm i j) =
      ℝ ∙ (⟨Matrix.single i j 1⟩ : GlReal n) := by
  ext ξ
  rw [(glRealPair n).mem_rootSpace_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    have hoff : ∀ r s : Fin n, (r, s) ≠ (i, j) → ξ.mat r s = 0 := fun r s hrs ↦ by
      by_contra hnz
      have heq (x : Fin n → ℝ) : x r - x s = x i - x j := by
        have hx := congrFun (congrFun (congrArg GlReal.mat
          (h ⟨symmDiagMap n x, ⟨x, rfl⟩⟩)) r) s
        simp only [GlReal.mat_lie, GlReal.mat_smul, symmDiagMap_mat, symmRootForm_diag,
          Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
          smul_eq_mul] at hx
        have hsub : ((x r - x s) - (x i - x j)) * ξ.mat r s = 0 := by linarith
        linarith [(mul_eq_zero.mp hsub).resolve_right hnz]
      have hi := heq (Pi.single i (1 : ℝ))
      have hj := heq (Pi.single j (1 : ℝ))
      have hri : r = i := by
        by_contra hri
        have h1 : (Pi.single i (1 : ℝ) : Fin n → ℝ) r = 0 := by simp [hri]
        have h2 : (0 : ℝ) ≤ (Pi.single i (1 : ℝ) : Fin n → ℝ) s := by
          by_cases hsi : s = i <;> simp [hsi]
        have h3 : (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 0 := by simp [Ne.symm hij]
        rw [h1, Pi.single_eq_same, h3] at hi; linarith
      have hsj : s = j := by
        by_contra hsj
        have h1 : (Pi.single j (1 : ℝ) : Fin n → ℝ) s = 0 := by simp [hsj]
        have h2 : (0 : ℝ) ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) r := by
          by_cases hrj : r = j <;> simp [hrj]
        have h3 : (Pi.single j (1 : ℝ) : Fin n → ℝ) i = 0 := by simp [hij]
        rw [h1, Pi.single_eq_same, h3] at hj; linarith
      exact hrs (Prod.ext hri hsj)
    refine ⟨ξ.mat i j, GlReal.ext <| Matrix.ext fun r s ↦ ?_⟩
    by_cases hrs : (r, s) = (i, j)
    · cases hrs; simp
    · have hne : ¬ (i = r ∧ j = s) := fun ⟨h1, h2⟩ ↦ hrs (Prod.ext h1.symm h2.symm)
      simp [hoff r s hrs, Matrix.single, hne]
  · rintro ⟨c, rfl⟩ u
    obtain ⟨x, rfl⟩ := exists_mkSymmCartan u
    apply GlReal.ext; apply Matrix.ext; intro r s
    simp only [GlReal.mat_lie, GlReal.mat_smul, symmDiagMap_mat, symmRootForm_diag,
      Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      Matrix.single, Matrix.of_apply, smul_eq_mul]
    by_cases h : i = r ∧ j = s
    · rcases h with ⟨rfl, rfl⟩; simp; ring
    · simp [h]

/-- §2.6.1 (`main.tex:1184`): every restricted root of `(gl(n, ℝ), so(n))` has multiplicity `1`. -/
theorem symm_multiplicity_eq_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (glRealPair n).multiplicity (symmCartan n) (symmRootForm i j) = 1 := by
  change Module.finrank ℝ ((glRealPair n).rootSpace (symmCartan n) (symmRootForm i j)) = 1
  rw [symm_rootSpace_eq hij]
  refine finrank_span_singleton fun h0 ↦ ?_
  have h := congrFun (congrFun (congrArg GlReal.mat h0) i) j
  simp at h

theorem symmRootForm_injOn_offDiag (n : ℕ) :
    Set.InjOn (fun q : Fin n × Fin n ↦ symmRootForm q.1 q.2)
      (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 ≠ q.2)) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  have hij₁ : i₁ ≠ j₁ := (Finset.mem_filter.mp h₁).2
  have hij₂ : i₂ ≠ j₂ := (Finset.mem_filter.mp h₂).2
  have hval (x : Fin n → ℝ) : x i₁ - x j₁ = x i₂ - x j₂ := by
    have := LinearMap.congr_fun heq ⟨symmDiagMap n x, ⟨x, rfl⟩⟩
    simpa using this
  have hi := hval (Pi.single i₁ (1 : ℝ))
  have hj := hval (Pi.single j₁ (1 : ℝ))
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have h1 : (Pi.single i₁ (1 : ℝ) : Fin n → ℝ) i₂ = 0 := by simp [Ne.symm hne]
    have h2 : (0 : ℝ) ≤ (Pi.single i₁ (1 : ℝ) : Fin n → ℝ) j₂ := by
      by_cases hs : j₂ = i₁ <;> simp [hs]
    have h3 : (Pi.single i₁ (1 : ℝ) : Fin n → ℝ) j₁ = 0 := by simp [Ne.symm hij₁]
    rw [Pi.single_eq_same, h3, h1] at hi; linarith
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    have h1 : (Pi.single j₁ (1 : ℝ) : Fin n → ℝ) j₂ = 0 := by simp [Ne.symm hne]
    have h2 : (0 : ℝ) ≤ (Pi.single j₁ (1 : ℝ) : Fin n → ℝ) i₂ := by
      by_cases hr : i₂ = j₁ <;> simp [hr]
    have h3 : (Pi.single j₁ (1 : ℝ) : Fin n → ℝ) i₁ = 0 := by simp [hij₁]
    rw [Pi.single_eq_same, h3, h1] at hj; linarith
  exact Prod.ext hi_eq hj_eq

/-- §2.6.1 (`main.tex:1179`): `Δ(𝔞) = {λ_{ij} | i ≠ j}`. -/
theorem symm_roots_eq (n : ℕ) [DecidableEq (Module.Dual ℝ (symmCartan n))] :
    (glRealPair n).roots (symmCartan n) (isCartanSubspace_symmCartan n).isAbelian =
      (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 ≠ q.2)).image
        (fun q ↦ symmRootForm q.1 q.2) := by
  set Off := ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 ≠ q.2)
  have hsub : Off.image (fun q ↦ symmRootForm q.1 q.2) ⊆
      (glRealPair n).roots (symmCartan n) (isCartanSubspace_symmCartan n).isAbelian := by
    intro lam hlam
    obtain ⟨⟨i, j⟩, hq, rfl⟩ := Finset.mem_image.mp hlam
    have hij : i ≠ j := (Finset.mem_filter.mp hq).2
    rw [(glRealPair n).mem_roots_iff]
    refine ⟨symmRootForm_ne_zero hij, fun hbot ↦ ?_⟩
    have hm := symm_multiplicity_eq_one hij
    change Module.finrank ℝ _ = 1 at hm
    rw [hbot, finrank_bot] at hm; omega
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  by_contra hlt; push Not at hlt
  obtain ⟨lam₀, hlam₀_roots, hlam₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hlam₀_ne : lam₀ ≠ 0 := ((glRealPair n).mem_roots_iff _ _ _).mp hlam₀_roots |>.1
  have hlam₀_pos : 1 ≤ Module.finrank ℝ ((glRealPair n).rootSpace (symmCartan n) lam₀) :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      (((glRealPair n).mem_roots_iff _ _ _).mp hlam₀_roots).2 (Submodule.finrank_eq_zero.mp h0)
  let Rset : Finset (Module.Dual ℝ (symmCartan n)) :=
    insert 0 (insert lam₀ (Off.image fun q ↦ symmRootForm q.1 q.2))
  have horth : (Rset : Set (Module.Dual ℝ (symmCartan n))).Pairwise
      fun a b ↦ ∀ u ∈ (glRealPair n).rootSpace (symmCartan n) a,
        ∀ v ∈ (glRealPair n).rootSpace (symmCartan n) b, ⟪u, v⟫_ℝ = 0 :=
    fun a _ b _ hab _ hu _ hv ↦ (glRealPair n).inner_eq_zero_of_mem_rootSpace hab hu hv
  have hsum : ∑ a ∈ Rset, Module.finrank ℝ ((glRealPair n).rootSpace (symmCartan n) a) ≤
      Module.finrank ℝ (GlReal n) := by
    rw [← finrank_biSup_eq_sum_of_pairwise_orthogonal Rset _ horth]
    exact Submodule.finrank_le _
  have h0_not : (0 : Module.Dual ℝ (symmCartan n)) ∉
      insert lam₀ (Off.image fun q ↦ symmRootForm q.1 q.2) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨hlam₀_ne.symm, fun q hq h0 ↦ symmRootForm_ne_zero (Finset.mem_filter.mp hq).2 h0⟩
  have hW0 : Module.finrank ℝ ((glRealPair n).rootSpace (symmCartan n) 0) = n := by
    rw [(glRealPair n).finrank_rootSpace_zero (isCartanSubspace_symmCartan n),
      symmCentralizerK_eq_bot, finrank_bot, zero_add, finrank_symmCartan]
  rw [Finset.sum_insert h0_not, Finset.sum_insert hlam₀_not,
    Finset.sum_image (symmRootForm_injOn_offDiag n), hW0, GlReal.finrank_eq] at hsum
  have hsum_off : ∑ q ∈ Off, Module.finrank ℝ
      ((glRealPair n).rootSpace (symmCartan n) (symmRootForm q.1 q.2)) = Off.card := by
    have h1 : ∀ q ∈ Off, Module.finrank ℝ
        ((glRealPair n).rootSpace (symmCartan n) (symmRootForm q.1 q.2)) = 1 :=
      fun q hq ↦ symm_multiplicity_eq_one (Finset.mem_filter.mp hq).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_off : Off.card + n = n * n := by
    let Diag := ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 = q.2)
    have hunion : Off ∪ Diag = Finset.univ ×ˢ Finset.univ := by
      ext ⟨a, b⟩; simp only [Off, Diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, iff_true]; tauto
    have hdisj : Disjoint Off Diag := Finset.disjoint_left.mpr fun q h1 h2 ↦
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hD : Diag = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨a, b⟩; simp only [Diag, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image]; exact ⟨fun h ↦ ⟨a, by rw [h]⟩, fun ⟨_, h⟩ ↦ by cases h; rfl⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hD,
      Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_product,
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  rw [hsum_off] at hsum; omega

/-- §2.6.1 (`main.tex:1182-1183`): `p_{λ_{ij}} = ℝ(E_{ij} + E_{ji})` and
`k_{λ_{ij}} = ℝ(E_{ij} - E_{ji})` for `i ≠ j`. -/
theorem symm_pRootSpace_and_kRootSpace_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (glRealPair n).pRootSpace (symmCartan n) (symmRootForm i j) =
      ℝ ∙ (⟨⟨Matrix.single i j 1 + Matrix.single j i 1⟩,
        (mem_glReal_p_iff _).mpr (by
          ext r s; simp [Matrix.single, and_comm, add_comm])⟩ : (glRealPair n).p) ∧
    (glRealPair n).kRootSpace (symmCartan n) (symmRootForm i j) =
      ℝ ∙ (⟨⟨Matrix.single i j 1 - Matrix.single j i 1⟩,
        (mem_glReal_kSub_iff _).mpr (by
          ext r s; by_cases h1 : i = r ∧ j = s <;> by_cases h2 : j = r ∧ i = s <;>
            simp [Matrix.single, h1, h2, and_comm])⟩ : (glRealPair n).kSub) := by
  have hmem : (⟨Matrix.single i j 1⟩ : GlReal n) ∈
      (glRealPair n).rootSpace (symmCartan n) (symmRootForm i j) := by
    rw [symm_rootSpace_eq hij]; exact Submodule.subset_span rfl
  have hpk := (glRealPair n).projP_and_projK_mem_of_mem_rootSpace (symmCartan n)
    (symmRootForm i j) hmem
  let vP : (glRealPair n).p := ⟨⟨Matrix.single i j 1 + Matrix.single j i 1⟩,
    (mem_glReal_p_iff _).mpr (by ext r s; simp [Matrix.single, and_comm, add_comm])⟩
  let vK : (glRealPair n).kSub := ⟨⟨Matrix.single i j 1 - Matrix.single j i 1⟩,
    (mem_glReal_kSub_iff _).mpr (by
      ext r s; by_cases h1 : i = r ∧ j = s <;> by_cases h2 : j = r ∧ i = s <;>
        simp [Matrix.single, h1, h2, and_comm])⟩
  have hprojP : (2 : ℝ) • (glRealPair n).projP ⟨Matrix.single i j 1⟩ = vP := by
    apply Subtype.ext; apply GlReal.ext; ext r s
    rw [SetLike.val_smul, (glRealPair n).coe_projP_apply]
    dsimp only [vP]
    by_cases h1 : i = r ∧ j = s <;> by_cases h2 : i = s ∧ j = r <;>
      simp [Matrix.single, h1, h2, and_comm]
  have hprojK : (2 : ℝ) • (glRealPair n).projK ⟨Matrix.single i j 1⟩ = vK := by
    apply Subtype.ext; apply GlReal.ext; ext r s
    rw [SetLike.val_smul, (glRealPair n).coe_projK_apply]
    dsimp only [vK]
    by_cases h1 : i = r ∧ j = s <;> by_cases h2 : i = s ∧ j = r <;>
      simp [Matrix.single, Function.swap, h1, h2, and_comm] <;> ring
  have hvP_mem : vP ∈ (glRealPair n).pRootSpace (symmCartan n) (symmRootForm i j) :=
    hprojP ▸ Submodule.smul_mem _ 2 hpk.1
  have hvK_mem : vK ∈ (glRealPair n).kRootSpace (symmCartan n) (symmRootForm i j) :=
    hprojK ▸ Submodule.smul_mem _ 2 hpk.2
  have hvP_ne : vP ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrArg GlReal.mat (congrArg Subtype.val h0)) i) j
    simp [vP, Matrix.single, hij] at h
  have hvK_ne : vK ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrArg GlReal.mat (congrArg Subtype.val h0)) i) j
    simp [vK, Matrix.single, hij] at h
  have hdimP : Module.finrank ℝ
      ((glRealPair n).pRootSpace (symmCartan n) (symmRootForm i j)) = 1 :=
    ((glRealPair n).finrank_pRootSpace_eq_multiplicity (isCartanSubspace_symmCartan n).isAbelian
      (symmRootForm_ne_zero hij)).trans (symm_multiplicity_eq_one hij)
  have hdimK : Module.finrank ℝ
      ((glRealPair n).kRootSpace (symmCartan n) (symmRootForm i j)) = 1 :=
    ((glRealPair n).finrank_kRootSpace_eq_multiplicity (isCartanSubspace_symmCartan n).isAbelian
      (symmRootForm_ne_zero hij)).trans (symm_multiplicity_eq_one hij)
  exact ⟨(Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvP_mem))
      ((finrank_span_singleton hvP_ne).trans hdimP.symm)).symm,
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvK_mem))
      ((finrank_span_singleton hvK_ne).trans hdimK.symm)).symm⟩

/-- Positive root system `Δ₊(𝔞) = {λ_{ij} | i < j}` (`main.tex:1191`). -/
noncomputable def symmPositiveRoots (n : ℕ) : Finset (Module.Dual ℝ (symmCartan n)) :=
  let _ : DecidableEq (Module.Dual ℝ (symmCartan n)) := Classical.decEq _
  (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2)).image
    (fun q ↦ symmRootForm q.1 q.2)

theorem isPositiveSystem_symmPositiveRoots (n : ℕ) :
    (glRealPair n).IsPositiveSystem (symmCartan n)
      (isCartanSubspace_symmCartan n).isAbelian (symmPositiveRoots n) := by
  let _ : DecidableEq (Module.Dual ℝ (symmCartan n)) := Classical.decEq _
  set Lt := ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2)
  set Off := ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 ≠ q.2)
  have hdef : symmPositiveRoots n = Lt.image (fun q ↦ symmRootForm q.1 q.2) := rfl
  have hsub : Lt ⊆ Off := fun q hq ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.ne⟩
  have hneg_form (a b : Fin n) : -symmRootForm a b = symmRootForm b a := by
    ext u; obtain ⟨x, rfl⟩ := exists_mkSymmCartan u; simp
  refine ⟨?_, ?_, ?_⟩
  · intro lam hlam; rw [hdef] at hlam; rw [symm_roots_eq n]
    exact Finset.image_subset_image hsub hlam
  · intro lam hlam hneg
    rw [hdef, Finset.mem_image] at hlam hneg
    obtain ⟨⟨i₁, j₁⟩, h₁, rfl⟩ := hlam
    obtain ⟨⟨i₂, j₂⟩, h₂, heq⟩ := hneg
    rw [hneg_form] at heq
    have hinj := symmRootForm_injOn_offDiag n (hsub h₂)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp h₁).2.ne.symm⟩)
      (show (fun q : Fin n × Fin n ↦ symmRootForm q.1 q.2) (i₂, j₂) =
        (fun q : Fin n × Fin n ↦ symmRootForm q.1 q.2) (j₁, i₁) from heq)
    have hlt₁ := (Finset.mem_filter.mp h₁).2
    have hlt₂ := (Finset.mem_filter.mp h₂).2
    cases hinj; exact lt_asymm hlt₁ hlt₂
  · intro lam hlam
    have hlam' : lam ∈ Off.image (fun q ↦ symmRootForm q.1 q.2) := by
      rw [← symm_roots_eq n]
      exact ((glRealPair n).mem_roots_iff _ _ lam).mpr
        (((glRealPair n).mem_roots_iff _ _ lam).mp hlam)
    obtain ⟨⟨i, j⟩, hq, rfl⟩ := Finset.mem_image.mp hlam'
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp hq).2 with hlt | hgt
    · left; rw [hdef, Finset.mem_image]
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩, rfl⟩
    · right; rw [hdef, hneg_form, Finset.mem_image]
      exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt⟩, rfl⟩

private lemma prod_symmPositiveRoots {n : ℕ} {M : Type*} [CommMonoid M]
    (F : Module.Dual ℝ (symmCartan n) → M) :
    (∏ lam ∈ symmPositiveRoots n, F lam) =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2),
        F (symmRootForm q.1 q.2) := by
  let _ : DecidableEq (Module.Dual ℝ (symmCartan n)) := Classical.decEq _
  have hsub : (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2) :
      Set (Fin n × Fin n)) ⊆
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 ≠ q.2) :=
    fun q hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.ne⟩
  change (∏ lam ∈ Finset.image (fun q : Fin n × Fin n ↦ symmRootForm q.1 q.2) _, F lam) = _
  exact Finset.prod_image fun a ha b hb heq ↦
    symmRootForm_injOn_offDiag n (hsub ha) (hsub hb) heq

/-- §2.3.1 & §2.6.1 (`main.tex:840-842, 1186-1195`): characteristic polynomials of `f(diag x)`,
`g(diag x)`, `ad(diag x)`, and discriminant `D(diag x) = ∏_{i < j} (x_i - x_j)^2`. -/
theorem symm_charpoly_and_discriminant_diag {n : ℕ} (x : Fin n → ℝ) :
    ((glRealPair n).opF (symmDiagMap n x)).charpoly =
      Polynomial.X ^ n *
        (∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2),
          (Polynomial.X - Polynomial.C ((x q.1 - x q.2) ^ 2))) ∧
    ((glRealPair n).opG (symmDiagMap n x)).charpoly =
      (∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2),
        (Polynomial.X - Polynomial.C ((x q.1 - x q.2) ^ 2))) ∧
    (LieAlgebra.ad ℝ (GlReal n) (symmDiagMap n x : GlReal n)).charpoly =
      Polynomial.X ^ n *
        (∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 ≠ q.2),
          (Polynomial.X - Polynomial.C (x q.1 - x q.2))) ∧
    (glRealPair n).discriminant (symmCartan n) (symmDiagMap n x) =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2),
        (x q.1 - x q.2) ^ 2 := by
  classical
  let u : symmCartan n := ⟨symmDiagMap n x, ⟨x, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hF := (glRealPair n).charpoly_opF_eq (isCartanSubspace_symmCartan n)
      (isPositiveSystem_symmPositiveRoots n) u
    rw [finrank_symmCartan, prod_symmPositiveRoots] at hF
    refine hF.trans (congrArg (Polynomial.X ^ n * ·) (Finset.prod_congr rfl fun ⟨i, j⟩ hq ↦ ?_))
    rw [symm_multiplicity_eq_one (Finset.mem_filter.mp hq).2.ne, pow_one, symmRootForm_diag]
  · have hG := (glRealPair n).charpoly_opG_eq (isCartanSubspace_symmCartan n).isAbelian
      (isPositiveSystem_symmPositiveRoots n) u
    rw [symmCentralizerK_eq_bot, finrank_bot, pow_zero, one_mul, prod_symmPositiveRoots] at hG
    refine hG.trans (Finset.prod_congr rfl fun ⟨i, j⟩ hq ↦ ?_)
    rw [symm_multiplicity_eq_one (Finset.mem_filter.mp hq).2.ne, pow_one, symmRootForm_diag]
  · have had := (glRealPair n).charpoly_ad_eq (isCartanSubspace_symmCartan n) u
    rw [symmCentralizerK_eq_bot, finrank_bot, zero_add, finrank_symmCartan, symm_roots_eq n,
      Finset.prod_image (symmRootForm_injOn_offDiag n)] at had
    refine had.trans (congrArg (Polynomial.X ^ n * ·) (Finset.prod_congr rfl fun ⟨i, j⟩ hq ↦ ?_))
    rw [symm_multiplicity_eq_one (Finset.mem_filter.mp hq).2, pow_one, symmRootForm_diag]
  · have hD := (glRealPair n).discriminant_eq_prod_roots (isCartanSubspace_symmCartan n)
      (isPositiveSystem_symmPositiveRoots n) u
    rw [prod_symmPositiveRoots] at hD
    refine hD.trans (Finset.prod_congr rfl fun ⟨i, j⟩ hq ↦ ?_)
    rw [symm_multiplicity_eq_one (Finset.mem_filter.mp hq).2.ne, mul_one, symmRootForm_diag]

/-! ### §1.1, §1.3 eq. `(1.2)`, §1.8, and §2.3.1 Global discriminant identities on $\mathfrak{p}$ -/

theorem discr_charpoly_diagonal_eq_prod {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.diagonal x).charpoly.discr =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2),
        (x q.1 - x q.2) ^ 2 := by
  rw [Matrix.charpoly_diagonal, Polynomial.discr_prod_X_sub_C]
  symm
  rw [Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j; simp

theorem soTransposeMulSelf {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp g.2.1
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- **§1.1 (`main.tex:223-233`)**: for every `X ∈ p`, the symmetric-pair discriminant `D(X)` equals
the characteristic polynomial discriminant `X.mat.charpoly.discr = ∏_{i < j} (λ_i - λ_j)^2`. -/
theorem symm_discriminant_eq_charpoly_discr {n : ℕ} (X : (glRealPair n).p) :
    let hXh : X.1.mat.IsHermitian := (mem_glReal_p_iff X.1).mp X.2
    (glRealPair n).discriminant (symmCartan n) X = X.1.mat.charpoly.discr ∧
    X.1.mat.charpoly.discr =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2),
        (hXh.eigenvalues q.1 - hXh.eigenvalues q.2) ^ 2 := by
  intro hXh
  obtain ⟨g, hg⟩ := exists_specialOrthogonal_conj_diagonal ((mem_glReal_p_iff X.1).mp X.2)
  have hX_eq : X = conjGlReal_p (soTransposeMulSelf g) (symmDiagMap n hXh.eigenvalues) :=
    Subtype.ext (GlReal.ext hg)
  have hcp_eq : X.1.mat.charpoly = (Matrix.diagonal hXh.eigenvalues).charpoly := by
    rw [hXh.charpoly_eq, Matrix.charpoly_diagonal]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [RCLike.ofReal_real_eq_id]
  have hdiscr : X.1.mat.charpoly.discr =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2),
        (hXh.eigenvalues q.1 - hXh.eigenvalues q.2) ^ 2 := by
    rw [hcp_eq, discr_charpoly_diagonal_eq_prod]
  refine ⟨?_, hdiscr⟩
  rw [hdiscr, congrArg ((glRealPair n).discriminant (symmCartan n)) hX_eq,
    (symm_charpoly_opF_and_opG_conj (soTransposeMulSelf g) _).2.2.2,
    (symm_charpoly_and_discriminant_diag hXh.eigenvalues).2.2.2]

/-- **§1.1 Uniqueness (`main.tex:230-235`)**: `D` is the unique `SO(n)`-invariant function on `p`
whose restriction to `diag(λ)` is `∏_{i < j} (λ_i - λ_j)^2`. -/
theorem symm_unique_so_invariant_discriminant {n : ℕ} (F : (glRealPair n).p → ℝ)
    (hSO : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (X : (glRealPair n).p),
      F (conjGlReal_p (soTransposeMulSelf g) X) = F X)
    (hdiag : ∀ x : Fin n → ℝ, F (symmDiagMap n x) =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2),
        (x q.1 - x q.2) ^ 2) :
    ∀ X : (glRealPair n).p, F X = (glRealPair n).discriminant (symmCartan n) X := fun X ↦ by
  let hX : X.1.mat.IsSymm := (mem_glReal_p_iff X.1).mp X.2
  let hXh : X.1.mat.IsHermitian := hX
  obtain ⟨g, hg⟩ := exists_specialOrthogonal_conj_diagonal hX
  have hX_eq : X = conjGlReal_p (soTransposeMulSelf g) (symmDiagMap n hXh.eigenvalues) :=
    Subtype.ext (GlReal.ext hg)
  rw [congrArg F hX_eq, hSO g (symmDiagMap n hXh.eigenvalues), hdiag,
    congrArg ((glRealPair n).discriminant (symmCartan n)) hX_eq,
    (symm_charpoly_opF_and_opG_conj (soTransposeMulSelf g) _).2.2.2,
    (symm_charpoly_and_discriminant_diag hXh.eigenvalues).2.2.2]

/-- **§1.3 eq. `(1.2)`, Remarks, & §1.8 Second Parlett Formula (`main.tex:286-305, 556, 845-848`)**:
for every `X ∈ p` (`r = n(n+1)/2`, `s = n(n-1)/2`):
1. `D(X) = P_{r - n}(X) = Q_s(X) = det g(X)`.
2. `g(X)` is invertible iff `D(X) ≠ 0`.
3. `t^r * charpoly(g(X)) = t^s * charpoly(f(X))`. -/
theorem symm_discriminant_eq_polyP_eq_polyQ_eq_det_opG {n : ℕ} (X : (glRealPair n).p) :
    let r := n * (n + 1) / 2
    let s := n * (n - 1) / 2
    (glRealPair n).discriminant (symmCartan n) X = (glRealPair n).polyP (r - n) X ∧
    (glRealPair n).discriminant (symmCartan n) X = (glRealPair n).polyQ s X ∧
    (glRealPair n).discriminant (symmCartan n) X = LinearMap.det ((glRealPair n).opG X) ∧
    (IsUnit ((glRealPair n).opG X) ↔ (glRealPair n).discriminant (symmCartan n) X ≠ 0) ∧
    Polynomial.X ^ r * ((glRealPair n).opG X).charpoly =
      Polynomial.X ^ s * ((glRealPair n).opF X).charpoly := by
  intro r s
  have hdims := finrank_glReal_kSub_and_p n
  have hr : Module.finrank ℝ (glRealPair n).p = r := hdims.2
  have hs : Module.finrank ℝ (glRealPair n).kSub = s := hdims.1
  have hl : Module.finrank ℝ (symmCartan n) = n := finrank_symmCartan n
  have hP : (glRealPair n).discriminant (symmCartan n) X = (glRealPair n).polyP (r - n) X := by
    rw [SymmetricLiePair.discriminant_def, hr, hl]
  have hrel : Polynomial.X ^ r * ((glRealPair n).opG X).charpoly =
      Polynomial.X ^ s * ((glRealPair n).opF X).charpoly := by
    rw [← hr, ← hs]; exact ((glRealPair n).X_pow_mul_charpoly_opF_eq X).symm
  have hdet : (glRealPair n).discriminant (symmCartan n) X =
      LinearMap.det ((glRealPair n).opG X) := by
    let hX : X.1.mat.IsSymm := (mem_glReal_p_iff X.1).mp X.2
    let hXh : X.1.mat.IsHermitian := hX
    obtain ⟨g, hg⟩ := exists_specialOrthogonal_conj_diagonal hX
    have hX_eq : X = conjGlReal_p (soTransposeMulSelf g) (symmDiagMap n hXh.eigenvalues) :=
      Subtype.ext (GlReal.ext hg)
    have hconj := symm_charpoly_opF_and_opG_conj (soTransposeMulSelf g)
      (symmDiagMap n hXh.eigenvalues)
    rw [congrArg ((glRealPair n).discriminant (symmCartan n)) hX_eq,
      congrArg (fun Y ↦ LinearMap.det ((glRealPair n).opG Y)) hX_eq, hconj.2.2.2, hconj.2.2.1]
    have hd := symm_charpoly_and_discriminant_diag hXh.eigenvalues
    rw [hd.2.2.2, linearMap_det_eq_sign_charpoly_coeff_zero, hs, hd.2.1,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    set Lt := ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2)
    have hcard : Lt.card = s := card_lt_pairs n
    have hneg : ∀ q ∈ Lt,
        Polynomial.eval 0 (Polynomial.X - Polynomial.C ((hXh.eigenvalues q.1 -
          hXh.eigenvalues q.2) ^ 2)) =
          (-1 : ℝ) * (hXh.eigenvalues q.1 - hXh.eigenvalues q.2) ^ 2 := fun _ _ ↦ by simp
    rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, hcard, ← mul_assoc,
      ← pow_add, ← two_mul, even_two_mul s |>.neg_one_pow, one_mul]
  have hQ_det : (glRealPair n).polyQ s X = LinearMap.det ((glRealPair n).opG X) := by
    rw [SymmetricLiePair.polyQ_def, hs, Nat.sub_self, linearMap_det_eq_sign_charpoly_coeff_zero,
      hs]
  have hunit : IsUnit ((glRealPair n).opG X) ↔
      (glRealPair n).discriminant (symmCartan n) X ≠ 0 := by
    rw [hdet, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact ⟨hP, hdet.trans hQ_det.symm, hdet, hunit, hrel⟩

/-! ### §1.2 eq. `(1.1)`, §1.8 First Parlett Formula, and §2.9.1 Gradient-Wedge Identities -/

/-- Orthonormal basis of `(glRealPair n).p` transported from `symmMatricesOrthonormalBasis n`. -/
@[expose] noncomputable def glRealPBasis (n : ℕ) :
    OrthonormalBasis (SymmMatrixIdx n) ℝ (glRealPair n).p :=
  (symmMatricesOrthonormalBasis n).map (glRealPEquiv n)

/-- Orthonormal basis of `symmCartan n` indexed by `Fin n`. -/
noncomputable def symmCartanBasis (n : ℕ) : OrthonormalBasis (Fin n) ℝ (symmCartan n) :=
  let e : (Fin n → ℝ) ≃ₗ[ℝ] symmCartan n :=
    LinearEquiv.ofInjective (symmDiagMap n) (symmDiagMap_injective n)
  let eIso : symmCartan n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.symm.trans (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  OrthonormalBasis.ofRepr <| LinearEquiv.isometryOfInner eIso fun a b ↦ by
    obtain ⟨x, rfl⟩ := exists_mkSymmCartan a; obtain ⟨y, rfl⟩ := exists_mkSymmCartan b
    have he (z : Fin n → ℝ) : (eIso ⟨symmDiagMap n z, ⟨z, rfl⟩⟩).ofLp = z :=
      e.symm_apply_apply z
    symm
    change ⟪(symmDiagMap n x : GlReal n), (symmDiagMap n y : GlReal n)⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, he x, he y, dotProduct,
      GlReal.inner_def]
    simp only [symmDiagMap_mat, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)

@[simp]
theorem symmCartanBasis_repr_diag {n : ℕ} (x : Fin n → ℝ) :
    ((symmCartanBasis n).repr ⟨symmDiagMap n x, ⟨x, rfl⟩⟩).ofLp = x := by
  change ((LinearEquiv.ofInjective (symmDiagMap n) (symmDiagMap_injective n)).symm
    ⟨symmDiagMap n x, ⟨x, rfl⟩⟩) = x
  exact (LinearEquiv.ofInjective (symmDiagMap n) (symmDiagMap_injective n)).symm_apply_apply x

/-- Universal symmetric coordinate matrix in `Matrix (Fin n) (Fin n)
(MvPolynomial (SymmMatrixIdx n) ℝ)` reconstructing `X` from `(glRealPBasis n).repr X`. -/
noncomputable def symmGenericMat (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (SymmMatrixIdx n) ℝ) :=
  Matrix.of fun r s ↦ ∑ p : SymmMatrixIdx n,
    MvPolynomial.C (symmMatrixBasisMatrix n p r s) * MvPolynomial.X p

theorem symmGenericMat_apply {n : ℕ} (r s : Fin n) :
    symmGenericMat n r s = ∑ p : SymmMatrixIdx n,
      MvPolynomial.C (symmMatrixBasisMatrix n p r s) * MvPolynomial.X p := by rfl

theorem eval_mapMatrix_symmGenericMat {n : ℕ} (X : (glRealPair n).p) :
    (MvPolynomial.eval ((glRealPBasis n).repr X)).mapMatrix (symmGenericMat n) = X.1.mat := by
  let A : symmMatricesSubmodule n ℝ := (glRealPEquiv n).symm X
  have hXA : X = glRealPEquiv n A := ((glRealPEquiv n).apply_symm_apply X).symm
  have hrepr : (glRealPBasis n).repr X = (symmMatricesOrthonormalBasis n).repr A := by rw [hXA]; rfl
  have hsum := (symmMatricesOrthonormalBasis n).sum_repr A
  apply Matrix.ext; intro r s; rw [RingHom.mapMatrix_apply, Matrix.map_apply, symmGenericMat_apply]
  rw [map_sum]
  have hval := congrFun (congrFun (congrArg Subtype.val hsum) r) s; rw [Submodule.coe_sum] at hval
  simp only [Matrix.sum_apply, Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul,
    symmMatricesOrthonormalBasis_apply, coe_symmMatrixBasisVec] at hval
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (hval.trans (by
    have hAX : (A : Matrix (Fin n) (Fin n) ℝ) = X.1.mat := by
      have := congrArg (fun Y : (glRealPair n).p ↦ Y.1.mat) hXA.symm
      exact this.symm
    exact congrFun (congrFun hAX r) s))
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hrepr, mul_comm]

/-- General helper: any `O(n)`-invariant polynomial family `f : Fin n → (glRealPair n).p → ℝ` has
`O(n)`-invariant `gradWedgeNormSq` and gradients tangent to `symmCartan n` on `symmDiagMap n x`. -/
private lemma symm_gradWedgeNormSq_eq_cartan_of_orth_invariant {n : ℕ}
    (P : Fin n → MvPolynomial (SymmMatrixIdx n) ℝ)
    (Q : Fin n → MvPolynomial (Fin n) ℝ)
    (horth_inv : ∀ (j : Fin n) {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
      (X : (glRealPair n).p),
      MvPolynomial.eval ((glRealPBasis n).repr (conjGlReal_p hU X)) (P j) =
        MvPolynomial.eval ((glRealPBasis n).repr X) (P j))
    (hdiag : ∀ (j : Fin n) (x : Fin n → ℝ),
      MvPolynomial.eval ((glRealPBasis n).repr (symmDiagMap n x)) (P j) =
        MvPolynomial.eval x (Q j))
    (X : (glRealPair n).p) :
    let f : Fin n → (glRealPair n).p → ℝ :=
      fun j Y ↦ MvPolynomial.eval ((glRealPBasis n).repr Y) (P j)
    let hXh : X.1.mat.IsHermitian := (mem_glReal_p_iff X.1).mp X.2
    gradWedgeNormSq f X = (MvPolynomial.eval hXh.eigenvalues (jacPoly Q)) ^ 2 := by
  intro f hXh
  have hdiff (j : Fin n) : Differentiable ℝ (f j) :=
    differentiable_mvPolynomial_eval (glRealPBasis n) (P j)
  have htan (j : Fin n) (x : Fin n → ℝ) : gradient (f j) (symmDiagMap n x) ∈ symmCartan n := by
    let G := gradient (f j) (symmDiagMap n x)
    have hoff : ∀ r s : Fin n, r ≠ s → G.1.mat r s = 0 := fun r s hrs ↦ by
      let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k ↦ if k = r then -1 else 1
      have hD_orth : Dᵀ * D = 1 := by
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
        ext a b; by_cases hab : a = b
        · subst hab; simp; split_ifs <;> norm_num
        · simp [hab]
      let g := conjGlReal_p hD_orth
      have hg_fix : g (symmDiagMap n x) = symmDiagMap n x := by
        apply Subtype.ext; apply GlReal.ext
        change D * Matrix.diagonal x * Dᵀ = Matrix.diagonal x
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        ext a b; by_cases hab : a = b
        · subst hab; simp; split_ifs <;> ring
        · simp [hab]
      have hgrad_eq := gradient_comp_linearIsometryEquiv g
        (hg_fix.symm ▸ hdiff j (symmDiagMap n x)) (fun Y ↦ horth_inv j hD_orth Y)
      rw [hg_fix] at hgrad_eq
      have hmat := congrFun (congrFun (congrArg GlReal.mat (congrArg Subtype.val hgrad_eq)) r) s
      change G.1.mat r s = (D * G.1.mat * Dᵀ) r s at hmat
      dsimp only [D] at hmat
      rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul] at hmat
      simp only [↓reduceIte, hrs.symm] at hmat
      linarith
    refine ⟨fun i ↦ G.1.mat i i, Subtype.ext <| GlReal.ext <| Matrix.ext fun r s ↦ ?_⟩
    change (Matrix.diagonal fun i ↦ G.1.mat i i) r s = G.1.mat r s
    by_cases hrs : r = s
    · subst hrs; simp
    · rw [Matrix.diagonal_apply_ne _ hrs, hoff r s hrs]
  obtain ⟨g, hg⟩ := exists_specialOrthogonal_conj_diagonal ((mem_glReal_p_iff X.1).mp X.2)
  have hg_orth : (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp g.2.1
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  let iso := conjGlReal_p hg_orth
  have hX_eq : X = iso (symmDiagMap n hXh.eigenvalues) := Subtype.ext (GlReal.ext hg)
  have hgram : gradGramMatrix f X = gradGramMatrix f (symmDiagMap n hXh.eigenvalues) := by
    ext i j; simp only [gradGramMatrix_apply]
    have hi := gradient_comp_linearIsometryEquiv iso
      (hX_eq ▸ hdiff i X) (fun Y ↦ horth_inv i hg_orth Y)
    have hj := gradient_comp_linearIsometryEquiv iso
      (hX_eq ▸ hdiff j X) (fun Y ↦ horth_inv j hg_orth Y)
    rw [← hX_eq] at hi hj
    rw [hi, hj, iso.inner_map_map]
  rw [gradWedgeNormSq_eq_det_gradGramMatrix, hgram, ← gradWedgeNormSq_eq_det_gradGramMatrix]
  let u : symmCartan n := ⟨symmDiagMap n hXh.eigenvalues, ⟨hXh.eigenvalues, rfl⟩⟩
  rw [gradWedgeNormSq_restrict_eq_of_mem (symmCartan n) f u (fun j ↦ hdiff j _)
    (fun j ↦ htan j hXh.eigenvalues), gradWedgeNormSq_eq_jacDet_sq (symmCartanBasis n)]
  have hfun_eq : (fun (j : Fin n) (a : symmCartan n) ↦ f j a) =
      fun j a ↦ MvPolynomial.eval ((symmCartanBasis n).repr a) (Q j) := by
    ext j a; obtain ⟨y, rfl⟩ := exists_mkSymmCartan a
    rw [symmCartanBasis_repr_diag]; exact hdiag j y
  rw [hfun_eq, ← eval_jacPoly (symmCartanBasis n) Q u, symmCartanBasis_repr_diag]

/-- Power-sum invariants `p_j(X) = (1 / (j + 1)) Tr(X^{j+1})` on `(glRealPair n).p` (§2.9.1,
`main.tex:1465`). -/
noncomputable def symmPowerSumMvPoly (n : ℕ) (j : Fin n) : MvPolynomial (SymmMatrixIdx n) ℝ :=
  MvPolynomial.C (1 / ((j : ℝ) + 1)) * Matrix.trace ((symmGenericMat n) ^ ((j : ℕ) + 1))

/-- Power-sum invariant function `p_{j+1}(X) = Tr(X^{j+1}) / (j + 1)` on `(glRealPair n).p`. -/
noncomputable def symmPowerSumFun (n : ℕ) (j : Fin n) (X : (glRealPair n).p) : ℝ :=
  MvPolynomial.eval ((glRealPBasis n).repr X) (symmPowerSumMvPoly n j)

theorem symmPowerSumFun_apply {n : ℕ} (j : Fin n) (X : (glRealPair n).p) :
    symmPowerSumFun n j X = (1 / ((j : ℝ) + 1)) * Matrix.trace (X.1.mat ^ ((j : ℕ) + 1)) := by
  dsimp only [symmPowerSumFun, symmPowerSumMvPoly]
  rw [map_mul, MvPolynomial.eval_C]; congr 1
  have hpow : (MvPolynomial.eval ((glRealPBasis n).repr X)).mapMatrix
      ((symmGenericMat n) ^ ((j : ℕ) + 1)) = X.1.mat ^ ((j : ℕ) + 1) := by
    rw [map_pow, eval_mapMatrix_symmGenericMat]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (congrFun hpow i) i

/-- **§2.9.1 Power-Sum Gradient-Wedge Identity (`main.tex:1491-1493`)**:
`‖∇p₁(X) ∧ ⋯ ∧ ∇pₙ(X)‖² = D(X)` for all `X ∈ p` (`p_j(X) = Tr(X^j)/j`). -/
theorem symm_powerSum_gradWedgeNormSq_eq_discriminant (n : ℕ) (X : (glRealPair n).p) :
    gradWedgeNormSq (symmPowerSumFun n) X = (glRealPair n).discriminant (symmCartan n) X := by
  have horth_inv : ∀ (j : Fin n) {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
      (Y : (glRealPair n).p), symmPowerSumFun n j (conjGlReal_p hU Y) = symmPowerSumFun n j Y := by
    intro j U hU Y
    rw [symmPowerSumFun_apply, symmPowerSumFun_apply]; congr 1
    change Matrix.trace ((U * Y.1.mat * Uᵀ) ^ ((j : ℕ) + 1)) =
      Matrix.trace (Y.1.mat ^ ((j : ℕ) + 1))
    have hpow : ∀ m : ℕ, (U * Y.1.mat * Uᵀ) ^ m = U * Y.1.mat ^ m * Uᵀ := by
      intro m; induction m with
      | zero => simp [mul_eq_one_comm.mp hU]
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        calc U * Y.1.mat ^ m * Uᵀ * (U * Y.1.mat * Uᵀ)
            = U * Y.1.mat ^ m * (Uᵀ * U) * Y.1.mat * Uᵀ := by noncomm_ring
          _ = U * (Y.1.mat ^ m * Y.1.mat) * Uᵀ := by rw [hU, Matrix.mul_one]; noncomm_ring
    rw [hpow, Matrix.trace_mul_comm (U * Y.1.mat ^ _) Uᵀ, ← Matrix.mul_assoc Uᵀ U, hU,
      Matrix.one_mul]
  have hdiag : ∀ (j : Fin n) (x : Fin n → ℝ),
      symmPowerSumFun n j (symmDiagMap n x) = MvPolynomial.eval x (powerSumMvPoly j) := by
    intro j x
    rw [symmPowerSumFun_apply, symmDiagMap_mat, Matrix.diagonal_pow, Matrix.trace,
      powerSumMvPoly_def, map_mul, MvPolynomial.eval_C, map_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hmain := symm_gradWedgeNormSq_eq_cartan_of_orth_invariant (symmPowerSumMvPoly n)
    powerSumMvPoly horth_inv hdiag X
  change gradWedgeNormSq (symmPowerSumFun n) X = _ at hmain
  rw [hmain, eval_jacPoly_powerSumMvPoly_sq]
  have hD := symm_discriminant_eq_charpoly_discr X
  exact hD.2.symm.trans hD.1.symm

/-- Characteristic polynomial coefficient invariants `p_j(X)` (`main.tex:250-252`):
`det(t I_n - X) = t^n - p_1(X) t^{n-1} + ⋯ + (-1)^n p_n(X)`. -/
noncomputable def symmCharpolyCoeffMvPoly (n : ℕ) (j : Fin n) : MvPolynomial (SymmMatrixIdx n) ℝ :=
  (-1 : MvPolynomial (SymmMatrixIdx n) ℝ) ^ ((j : ℕ) + 1) *
    (symmGenericMat n).charpoly.coeff (n - 1 - (j : ℕ))

/-- Characteristic-polynomial coefficient invariant function `p_{j+1}(X)` on `(glRealPair n).p`. -/
noncomputable def symmCharpolyCoeffFun (n : ℕ) (j : Fin n) (X : (glRealPair n).p) : ℝ :=
  MvPolynomial.eval ((glRealPBasis n).repr X) (symmCharpolyCoeffMvPoly n j)

theorem symmCharpolyCoeffFun_apply {n : ℕ} (j : Fin n) (X : (glRealPair n).p) :
    symmCharpolyCoeffFun n j X =
      (-1 : ℝ) ^ ((j : ℕ) + 1) * X.1.mat.charpoly.coeff (n - 1 - (j : ℕ)) := by
  dsimp only [symmCharpolyCoeffFun, symmCharpolyCoeffMvPoly]
  rw [map_mul, map_pow, map_neg, map_one]; congr 1
  have hmap := eval_mapMatrix_symmGenericMat X
  rw [← hmap, RingHom.mapMatrix_apply, Matrix.charpoly_map, Polynomial.coeff_map]

/-- Elementary symmetric polynomials `e_{j+1}(X_0, ..., X_{n-1})` arising as the restriction of
`symmCharpolyCoeffFun n j` to `symmDiagMap n`. -/
noncomputable def symmElemSymmMvPoly (n : ℕ) (j : Fin n) : MvPolynomial (Fin n) ℝ :=
  (-1 : MvPolynomial (Fin n) ℝ) ^ ((j : ℕ) + 1) *
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))).coeff
      (n - 1 - (j : ℕ))

private lemma eval_jacPoly_symmElemSymmMvPoly_sq {n : ℕ} (x : Fin n → ℝ) :
    (MvPolynomial.eval x (jacPoly (symmElemSymmMvPoly n))) ^ 2 =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2),
        (x q.1 - x q.2) ^ 2 := by
  let RT := MvPolynomial (Option (Fin n)) ℝ
  let T : RT := MvPolynomial.X none
  let Y : Fin n → RT := fun r ↦ MvPolynomial.X (some r)
  let ι : MvPolynomial (Fin n) ℝ →ₐ[ℝ] RT := MvPolynomial.rename some
  let Ppoly : Polynomial (MvPolynomial (Fin n) ℝ) :=
    ∏ r : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X r : MvPolynomial (Fin n) ℝ))
  have hP_monic : Ppoly.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : Ppoly.natDegree = n := by
    have hd := Polynomial.natDegree_prod_of_monic (s := (Finset.univ : Finset (Fin n)))
      (f := fun r : Fin n ↦
        (Polynomial.X - Polynomial.C (MvPolynomial.X r : MvPolynomial (Fin n) ℝ)))
      fun r _ ↦ Polynomial.monic_X_sub_C _
    exact hd.trans (by simp)
  -- Expand `(Ppoly.map ι).eval T` as `T^n + ∑_{j : Fin n} (-1)^{j+1} ι(e_{j+1}) T^{n-1-j}`
  have hH_sum : (∏ r : Fin n, (T - Y r)) =
      T ^ n + ∑ j : Fin n, (-1 : RT) ^ ((j : ℕ) + 1) * ι (symmElemSymmMvPoly n j) *
        T ^ (n - 1 - (j : ℕ)) := by
    have heval : Polynomial.eval T (Ppoly.map ι.toRingHom) = ∏ r : Fin n, (T - Y r) := by
      dsimp only [Ppoly]
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      change T - MvPolynomial.rename some (MvPolynomial.X r) = T - Y r
      rw [MvPolynomial.rename_X]
    rw [← heval, Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective
      (MvPolynomial.rename_injective _ (@Option.some_injective (Fin n))), hP_deg,
      Finset.sum_range_succ, add_comm (T ^ n)]
    have hlead : (Ppoly.map ι.toRingHom).coeff n = 1 := by
      have hc : Ppoly.coeff n = 1 :=
        (congrArg Ppoly.coeff hP_deg.symm).trans hP_monic.leadingCoeff
      rw [Polynomial.coeff_map, hc, map_one]
    rw [hlead, one_mul]; congr 1
    let rev : Fin n ≃ {d // d ∈ Finset.range n} :=
      { toFun := fun j ↦ ⟨n - 1 - (j : ℕ), Finset.mem_range.mpr (by omega)⟩
        invFun := fun d ↦ ⟨n - 1 - d.1, by have := Finset.mem_range.mp d.2; omega⟩
        left_inv := fun j ↦ Fin.ext (by dsimp; omega)
        right_inv := fun d ↦ Subtype.ext (by have := Finset.mem_range.mp d.2; dsimp; omega) }
    rw [← Finset.sum_attach (Finset.range n), Finset.attach_eq_univ]
    rw [← Fintype.sum_equiv rev _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [rev, symmElemSymmMvPoly]
    rw [Polynomial.coeff_map, map_mul, map_pow, map_neg, map_one]
    have hsign : (-1 : RT) ^ ((j : ℕ) + 1) * ((-1 : RT) ^ ((j : ℕ) + 1) *
        ι.toRingHom (Ppoly.coeff (n - 1 - (j : ℕ)))) =
        ι.toRingHom (Ppoly.coeff (n - 1 - (j : ℕ))) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, even_two_mul _ |>.neg_one_pow, one_mul]
    change _ = (-1 : RT) ^ ((j : ℕ) + 1) * ((-1 : RT) ^ ((j : ℕ) + 1) *
      ι.toRingHom (Ppoly.coeff (n - 1 - (j : ℕ)))) * T ^ (n - 1 - (j : ℕ))
    rw [hsign]; rfl
  -- Differentiate both sides w.r.t. `some i`
  have hpderiv_prod (i : Fin n) :
      MvPolynomial.pderiv (some i) (∏ r : Fin n, (T - Y r)) =
        -∏ r ∈ Finset.univ.erase i, (T - Y r) := by
    have h0 : ∀ u : Finset (Fin n), i ∉ u →
        MvPolynomial.pderiv (some i) (∏ r ∈ u, (T - Y r)) = 0 := by
      intro u; refine Finset.induction_on u (by simp) fun b w hb ihw hni ↦ ?_
      have hbi : some b ≠ some i :=
        fun h ↦ hni (Finset.mem_insert.mpr (Or.inl (Option.some.inj h).symm))
      rw [Finset.prod_insert hb, MvPolynomial.pderiv_mul,
        ihw (fun h ↦ hni (Finset.mem_insert_of_mem h)), mul_zero, add_zero]
      have hd0 : MvPolynomial.pderiv (some i) (T - Y b) = 0 := by
        simp [T, Y, MvPolynomial.pderiv_X_of_ne hbi]
      rw [hd0, zero_mul]
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ T - Y r) (Finset.mem_univ i),
      MvPolynomial.pderiv_mul, h0 _ (Finset.notMem_erase i Finset.univ), mul_zero, add_zero]
    have hdi : MvPolynomial.pderiv (some i) (T - Y i) = -1 := by simp [T, Y]
    rw [hdi, neg_one_mul]
  have hpderiv_rename (i : Fin n) (Q : MvPolynomial (Fin n) ℝ) :
      MvPolynomial.pderiv (some i) (ι Q) = ι (MvPolynomial.pderiv i Q) := by
    dsimp only [ι]
    exact MvPolynomial.pderiv_rename (@Option.some_injective (Fin n)) i Q
  -- Matrix factorization `Jmat * Smat * Vrev = Diagonal (-∏_{r ≠ i} (X_i - X_r))`
  let Jmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv i (symmElemSymmMvPoly n j)
  let Smat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
    Matrix.diagonal fun j : Fin n ↦ (-1 : MvPolynomial (Fin n) ℝ) ^ ((j : ℕ) + 1)
  let Vrev : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
    Matrix.of fun j k ↦ MvPolynomial.X k ^ (n - 1 - (j : ℕ))
  let Ddiag : Fin n → MvPolynomial (Fin n) ℝ :=
    fun i ↦ -∏ r ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X r)
  have hmat_eq : Jmat * Smat * Vrev = Matrix.diagonal Ddiag := by
    apply Matrix.ext; intro i k
    let sub_k : RT →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
      MvPolynomial.aeval (Option.elim' (MvPolynomial.X k) MvPolynomial.X)
    have hsub_ι (Q : MvPolynomial (Fin n) ℝ) : sub_k (ι Q) = Q := by
      dsimp only [sub_k, ι]
      rw [MvPolynomial.aeval_rename]
      exact DFunLike.congr_fun MvPolynomial.aeval_X_left Q
    have hsub_T : sub_k T = MvPolynomial.X k := by
      dsimp only [sub_k, T]; rw [MvPolynomial.aeval_X]; rfl
    have hsub_Y (r : Fin n) : sub_k (Y r) = MvPolynomial.X r := by
      dsimp only [sub_k, Y]; rw [MvPolynomial.aeval_X]; rfl
    have hlhs := congrArg sub_k (hpderiv_prod i)
    rw [hH_sum, map_add] at hlhs
    have hpT : MvPolynomial.pderiv (some i) (T ^ n) = 0 := by
      rw [MvPolynomial.pderiv_pow]; simp [T]
    rw [hpT, zero_add, map_sum, map_sum, map_neg, map_prod] at hlhs
    have hrhs_eq : -∏ r ∈ Finset.univ.erase i, sub_k (T - Y r) =
        -∏ r ∈ Finset.univ.erase i, (MvPolynomial.X k - MvPolynomial.X r) := by
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [map_sub, hsub_T, hsub_Y]
    rw [hrhs_eq] at hlhs
    have hlhs' : ∑ j : Fin n, (Jmat * Smat) i j * Vrev j k =
        -∏ r ∈ Finset.univ.erase i, (MvPolynomial.X k - MvPolynomial.X r) := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hlhs
      rw [Matrix.mul_diagonal]
      dsimp only [Jmat, Vrev, Matrix.of_apply]
      have hd_term : MvPolynomial.pderiv (some i)
          ((-1 : RT) ^ ((j : ℕ) + 1) * ι (symmElemSymmMvPoly n j) * T ^ (n - 1 - (j : ℕ))) =
          (-1 : RT) ^ ((j : ℕ) + 1) * ι (MvPolynomial.pderiv i (symmElemSymmMvPoly n j)) *
            T ^ (n - 1 - (j : ℕ)) := by
        have hpTn : MvPolynomial.pderiv (some i) (T ^ (n - 1 - (j : ℕ))) = 0 := by
          rw [MvPolynomial.pderiv_pow]; simp [T]
        have hpC : MvPolynomial.pderiv (some i) ((-1 : RT) ^ ((j : ℕ) + 1)) = 0 := by
          have : (-1 : RT) ^ ((j : ℕ) + 1) = MvPolynomial.C ((-1 : ℝ) ^ ((j : ℕ) + 1)) := by
            rw [map_pow, map_neg, map_one]
          rw [this, MvPolynomial.pderiv_C]
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hpC, hpTn, zero_mul, zero_add,
          mul_zero, add_zero, hpderiv_rename]
      rw [hd_term, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hsub_ι, hsub_T]
      ring
    rw [Matrix.mul_apply, hlhs']
    by_cases hik : i = k
    · subst hik; simp [Ddiag]
    · rw [Matrix.diagonal_apply_ne _ hik]
      have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
      rw [← Finset.mul_prod_erase _ _ hk_mem, sub_self, zero_mul, neg_zero]
  -- Relate `Vrev` to `(vandermonde X)ᵀ` by reversing rows: `Vrev = Prev * (vandermonde X)ᵀ`
  let revPerm : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ ⟨n - 1 - (j : ℕ), by omega⟩
      invFun := fun j ↦ ⟨n - 1 - (j : ℕ), by omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  let Prev : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
    Matrix.of fun a b ↦ if b = revPerm a then 1 else 0
  have hPrev_orth : Prev * Prevᵀ = 1 := by
    apply Matrix.ext; intro a b; rw [Matrix.mul_apply, Matrix.one_apply,
      Finset.sum_eq_single (revPerm a)]
    · dsimp [Prev]; simp [revPerm.injective.eq_iff]
    · intro k _ hka; dsimp [Prev]; simp [hka]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  let Vmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) := Matrix.vandermonde MvPolynomial.X
  have hVrev_eq : Vrev = Prev * Vmatᵀ := by
    apply Matrix.ext; intro j k; rw [Matrix.mul_apply, Finset.sum_eq_single (revPerm j)]
    · dsimp [Vrev, Prev, Vmat, revPerm]; simp
    · intro r _ hr; dsimp [Prev]; simp [hr]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hVdet_ne : Vmat.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single j (1 : ℝ))) h0
    simp [hij] at hev
  have hPrev_det_ne : Prev.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hPrev_orth
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  -- Pair off `(X_i - X_r)` over `r ≠ i` into `± Vmat.det ^ 2`
  set Lt := ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2)
  have hVdet_prod : Vmat.det = (-1 : MvPolynomial (Fin n) ℝ) ^ Lt.card *
      ∏ q ∈ Lt, (MvPolynomial.X q.1 - MvPolynomial.X q.2) := by
    rw [Matrix.det_vandermonde]
    have hp1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) =
        ∏ q ∈ Lt, (MvPolynomial.X q.2 - MvPolynomial.X q.1 : MvPolynomial (Fin n) ℝ) := by
      symm; dsimp only [Lt]; rw [Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_filter]; refine Finset.prod_congr ?_ fun _ _ ↦ rfl; ext j; simp
    have hneg : ∀ q ∈ Lt, MvPolynomial.X q.2 - MvPolynomial.X q.1 =
        (-1 : MvPolynomial (Fin n) ℝ) * (MvPolynomial.X q.1 - MvPolynomial.X q.2) :=
      fun _ _ ↦ by ring
    rw [hp1, Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
  have hD_prod : (∏ i : Fin n, Ddiag i) =
      (-1 : MvPolynomial (Fin n) ℝ) ^ (n + Lt.card) * Vmat.det ^ 2 := by
    have h1 : (∏ i : Fin n, Ddiag i) = (-1 : MvPolynomial (Fin n) ℝ) ^ n *
        ∏ i : Fin n, ∏ r ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X r) := by
      dsimp only [Ddiag]
      have hn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          -(∏ r ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X r)) =
          (-1 : MvPolynomial (Fin n) ℝ) *
            ∏ r ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X r) :=
        fun _ _ ↦ by ring
      rw [Finset.prod_congr rfl hn, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    let Off := ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 ≠ q.2)
    let Gt := ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.2 < q.1)
    have hp_off : (∏ i : Fin n, ∏ r ∈ Finset.univ.erase i,
        (MvPolynomial.X i - MvPolynomial.X r : MvPolynomial (Fin n) ℝ)) =
        ∏ q ∈ Off, (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin n) ℝ) := by
      symm; dsimp only [Off]; rw [Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_filter]; refine Finset.prod_congr ?_ fun _ _ ↦ rfl; ext r; simp [eq_comm]
    have hunion : Off = Lt ∪ Gt := by
      ext ⟨a, b⟩; simp only [Off, Lt, Gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]; exact ne_iff_lt_or_gt
    have hdisj : Disjoint Lt Gt := Finset.disjoint_left.mpr fun q h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hGt_eq : Gt = Lt.image Prod.swap := by
      ext ⟨a, b⟩; simp only [Gt, Lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_image, Prod.exists]
      exact ⟨fun h ↦ ⟨b, a, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by cases heq; exact h⟩
    have hp_gt : (∏ q ∈ Gt, (MvPolynomial.X q.1 - MvPolynomial.X q.2)) =
        (-1 : MvPolynomial (Fin n) ℝ) ^ Lt.card *
          ∏ q ∈ Lt, (MvPolynomial.X q.1 - MvPolynomial.X q.2) := by
      rw [hGt_eq, Finset.prod_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
      have hneg : ∀ q ∈ Lt, MvPolynomial.X q.swap.1 - MvPolynomial.X q.swap.2 =
          (-1 : MvPolynomial (Fin n) ℝ) * (MvPolynomial.X q.1 - MvPolynomial.X q.2) :=
        fun _ _ ↦ by dsimp; ring
      rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
    have hVsq : Vmat.det ^ 2 = (∏ q ∈ Lt, (MvPolynomial.X q.1 - MvPolynomial.X q.2)) ^ 2 := by
      rw [hVdet_prod, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [h1, hp_off, hunion, Finset.prod_union hdisj, hp_gt, hVsq, sq, pow_add]
    ring
  have hdet_eq := congrArg Matrix.det hmat_eq
  rw [hVrev_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show (Matrix.diagonal Ddiag).det = ∏ i : Fin n, Ddiag i from Matrix.det_diagonal,
    hD_prod] at hdet_eq
  -- Cancel `Vmat.det` in the integral domain `MvPolynomial (Fin n) ℝ`
  have hcancel : Jmat.det * Smat.det * Prev.det =
      (-1 : MvPolynomial (Fin n) ℝ) ^ (n + Lt.card) * Vmat.det := by
    apply mul_right_cancel₀ hVdet_ne
    calc Jmat.det * Smat.det * Prev.det * Vmat.det
        = (Jmat.det * Smat.det) * (Prev.det * Vmat.det) := by ring
      _ = (-1 : MvPolynomial (Fin n) ℝ) ^ (n + Lt.card) * Vmat.det ^ 2 := hdet_eq
      _ = ((-1 : MvPolynomial (Fin n) ℝ) ^ (n + Lt.card) * Vmat.det) * Vmat.det := by ring
  have hS_sq : (MvPolynomial.eval x Smat.det) ^ 2 = 1 := by
    rw [Matrix.det_diagonal, map_prod, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [map_pow, map_neg, map_one, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  have hPrev_sq : (MvPolynomial.eval x Prev.det) ^ 2 = 1 := by
    have h1 := congrArg (fun M ↦ MvPolynomial.eval x M.det) hPrev_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, map_mul, map_one] at h1; nlinarith
  have hev_sq := congrArg (fun P ↦ (MvPolynomial.eval x P) ^ 2) hcancel
  simp only [map_mul, map_pow, map_neg, map_one, mul_pow] at hev_sq
  rw [hS_sq, hPrev_sq, mul_one, mul_one, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow,
    one_mul] at hev_sq
  rw [jacPoly_def, hev_sq, hVdet_prod, map_mul, map_pow, map_neg, map_one, map_prod, mul_pow,
    ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun q _ ↦ by simp

/-- **§1.2 eq. `(1.1)` & §1.8 First Parlett Formula (`main.tex:258-264, 555`)**:
for every `X ∈ p`, letting `Ω_{ij}(X) = ⟪∇p_i(X), ∇p_j(X)⟫` for the characteristic polynomial
coefficients `p_1, ..., p_n` of `X`,
`det Ω(X) = ‖∇p_1(X) ∧ ⋯ ∧ ∇p_n(X)‖² = D(X)`. -/
theorem symm_charpolyCoeff_det_gram_eq_discriminant (n : ℕ) (X : (glRealPair n).p) :
    (gradGramMatrix (symmCharpolyCoeffFun n) X).det =
      (glRealPair n).discriminant (symmCartan n) X ∧
    gradWedgeNormSq (symmCharpolyCoeffFun n) X =
      (glRealPair n).discriminant (symmCartan n) X := by
  have horth_inv : ∀ (j : Fin n) {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
      (Y : (glRealPair n).p),
      symmCharpolyCoeffFun n j (conjGlReal_p hU Y) = symmCharpolyCoeffFun n j Y := by
    intro j U hU Y
    rw [symmCharpolyCoeffFun_apply, symmCharpolyCoeffFun_apply]; congr 1
    have hcp : (U * Y.1.mat * Uᵀ).charpoly = Y.1.mat.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    exact congrArg (fun P ↦ P.coeff (n - 1 - (j : ℕ))) hcp
  have hdiag : ∀ (j : Fin n) (x : Fin n → ℝ),
      symmCharpolyCoeffFun n j (symmDiagMap n x) =
        MvPolynomial.eval x (symmElemSymmMvPoly n j) := by
    intro j x
    rw [symmCharpolyCoeffFun_apply, symmDiagMap_mat, Matrix.charpoly_diagonal, symmElemSymmMvPoly,
      map_mul, map_pow, map_neg, map_one]; congr 1
    let Ppoly : Polynomial (MvPolynomial (Fin n) ℝ) :=
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))
    have hmap : Ppoly.map (MvPolynomial.eval x) =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i) : Polynomial ℝ) := by
      dsimp only [Ppoly]; rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; simp
    change (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i) : Polynomial ℝ)).coeff
      (n - 1 - (j : ℕ)) = MvPolynomial.eval x (Ppoly.coeff (n - 1 - (j : ℕ)))
    rw [← hmap, Polynomial.coeff_map]
  have hmain := symm_gradWedgeNormSq_eq_cartan_of_orth_invariant (symmCharpolyCoeffMvPoly n)
    (symmElemSymmMvPoly n) horth_inv hdiag X
  change gradWedgeNormSq (symmCharpolyCoeffFun n) X = _ at hmain
  have hwedge : gradWedgeNormSq (symmCharpolyCoeffFun n) X =
      (glRealPair n).discriminant (symmCartan n) X := by
    rw [hmain, eval_jacPoly_symmElemSymmMvPoly_sq]
    have hD := symm_discriminant_eq_charpoly_discr X
    exact hD.2.symm.trans hD.1.symm
  exact ⟨(gradWedgeNormSq_eq_det_gradGramMatrix _ _).symm.trans hwedge, hwedge⟩

end Papers.arxiv_2107_08081

end
