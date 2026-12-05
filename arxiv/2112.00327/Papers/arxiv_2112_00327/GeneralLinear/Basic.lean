module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Papers.arxiv_2112_00327.Background.Algebra
public import Papers.arxiv_2112_00327.Background.Quotients

/-!
# Column-Finite Matrices and the Ind-Affine General Linear Functor

Formalizes Subsections 7.1--7.2 (`AG_Paper.tex`, lines 1741--1842) of Nathaniel Gallup,
*Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`), under standard Lean
axioms: `ColFiniteMatrix`, `homFunctor`, `isIndAffineIndScheme_homFunctor`, `pairedGLFunctor`,
`coyonedaAlgIsoPairedGLSupp`, `isIndAffineIndScheme_pairedGLFunctor`, `pairedGLIsoGeneralLinear`,
`glSuppSubfunctor`, `coyonedaAlgIsoGLSupp`, `isIndAffineIndScheme_generalLinearGroupFunctor`, and
`isFppfSheaf_generalLinearGroupFunctor` (`yxEntryPoly` sums over $\{\ell \in X(c) \mid c \in Y\}$).
-/
@[expose] public section
namespace Papers.arxiv_2112_00327
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
/-! ### 1. Column-Finite Matrices and Endomorphism Rings -/
/-- An $I \times J$ column-finite matrix with entries in $R$ ($\mathrm{Hom}_{I, J}(R)$). -/
structure ColFiniteMatrix (I J R : Type*) [Zero R] where
  /-- Entry function $(i, j) \mapsto x_{i, j}$. -/
  toFun : I → J → R
  finite_col_support' : ∀ j : J, (Function.support fun i ↦ toFun i j).Finite
namespace ColFiniteMatrix
variable {I J K L M M₁ M₂ R : Type*}
section Basic
variable [Zero R]
instance instFunLike : FunLike (ColFiniteMatrix I J R) I (J → R) :=
  ⟨toFun, fun x y h ↦ by cases x; cases y; congr⟩
@[simp, grind =] theorem mk_apply (f : I → J → R) (hf) (i : I) (j : J) :
    (⟨f, hf⟩ : ColFiniteMatrix I J R) i j = f i j := rfl
@[ext] theorem ext {x y : ColFiniteMatrix I J R} (h : ∀ i j, x i j = y i j) : x = y :=
  DFunLike.ext x y fun i ↦ funext (h i)
theorem finite_col_support (x : ColFiniteMatrix I J R) (j : J) :
    (Function.support fun i ↦ x i j).Finite := x.finite_col_support' j
/-- The $j$-th column of $x \in \mathrm{Hom}_{I, J}(R)$ as an element of $I \to_0 R$. -/
noncomputable def col (x : ColFiniteMatrix I J R) (j : J) : I →₀ R :=
  Finsupp.onFinset _ (x · j) fun _ ↦ (x.finite_col_support j).mem_toFinset.mpr
@[simp, grind =] theorem col_apply (x : ColFiniteMatrix I J R) (j : J) (i : I) :
    x.col j i = x i j := rfl
@[grind =] theorem mem_col_support_iff (x : ColFiniteMatrix I J R) (j : J) (i : I) :
    i ∈ (x.col j).support ↔ x i j ≠ 0 := by rw [Finsupp.mem_support_iff, col_apply]
theorem apply_eq_zero_of_notMem_col_support (x : ColFiniteMatrix I J R) {i : I} {j : J}
    (h : i ∉ (x.col j).support) : x i j = 0 := not_not.mp ((mem_col_support_iff x j i).not.mp h)
/-- Assemble an $I \times J$ column-finite matrix from its columns $J \to (I \to_0 R)$. -/
def ofCols (c : J → (I →₀ R)) : ColFiniteMatrix I J R :=
  ⟨fun i j ↦ c j i, fun j ↦ (c j).support.finite_toSet.subset fun _ ↦ Finsupp.mem_support_iff.mpr⟩
/-- Bijection between $\mathrm{Hom}_{I, J}(R)$ and $J \to (I \to_0 R)$. -/
noncomputable def equivCols : ColFiniteMatrix I J R ≃ (J → (I →₀ R)) :=
  ⟨col, ofCols, fun _ ↦ by ext; simp [ofCols], fun _ ↦ by ext; simp [ofCols]⟩
instance instZero : Zero (ColFiniteMatrix I J R) := ⟨⟨fun _ _ ↦ 0, fun _ ↦ by simp⟩⟩
@[simp, grind =] theorem zero_apply (i : I) (j : J) : (0 : ColFiniteMatrix I J R) i j = 0 := rfl
/-- Entrywise application of a zero-preserving function $\varphi : R \to S$. -/
def map {S : Type*} [Zero S] (x : ColFiniteMatrix I J R) (φ : R → S) (h0 : φ 0 = 0) :
    ColFiniteMatrix I J S :=
  ⟨fun i j ↦ φ (x i j), fun j ↦ (x.finite_col_support j).subset (Function.support_comp_subset h0 _)⟩
@[simp, grind =] theorem map_apply {S : Type*} [Zero S] (x : ColFiniteMatrix I J R) (φ : R → S)
    (h0 : φ 0 = 0) (i : I) (j : J) : x.map φ h0 i j = φ (x i j) := rfl
end Basic
instance instAdd [AddZeroClass R] : Add (ColFiniteMatrix I J R) :=
  ⟨fun x y ↦ ⟨fun i j ↦ x i j + y i j, fun j ↦ ((x.finite_col_support j).union
    (y.finite_col_support j)).subset (Function.support_add _ _)⟩⟩
@[simp, grind =] theorem add_apply [AddZeroClass R] (x y : ColFiniteMatrix I J R) (i : I) (j : J) :
    (x + y) i j = x i j + y i j := rfl
instance instNeg [SubtractionMonoid R] : Neg (ColFiniteMatrix I J R) := ⟨fun x ↦ ⟨fun i j ↦ -x i j,
  fun j ↦ (x.finite_col_support j).subset fun _ hi ↦ by simpa using hi⟩⟩
@[simp, grind =] theorem neg_apply [SubtractionMonoid R] (x : ColFiniteMatrix I J R) (i : I)
    (j : J) : (-x) i j = -x i j := rfl
instance instSub [SubtractionMonoid R] : Sub (ColFiniteMatrix I J R) :=
  ⟨fun x y ↦ ⟨fun i j ↦ x i j - y i j, fun j ↦ ((x.finite_col_support j).union
    (y.finite_col_support j)).subset (Function.support_sub _ _)⟩⟩
@[simp, grind =] theorem sub_apply [SubtractionMonoid R] (x y : ColFiniteMatrix I J R) (i : I)
    (j : J) : (x - y) i j = x i j - y i j := rfl
instance instSMul [Zero R] [SMulZeroClass M R] : SMul M (ColFiniteMatrix I J R) :=
  ⟨fun c x ↦ ⟨fun i j ↦ c • x i j, fun j ↦ (x.finite_col_support j).subset fun i hi h0 ↦
    hi (by change c • x i j = 0; rw [show x i j = 0 from h0, smul_zero])⟩⟩
@[simp, grind =] theorem smul_apply [Zero R] [SMulZeroClass M R] (c : M)
    (x : ColFiniteMatrix I J R) (i : I) (j : J) : (c • x) i j = c • x i j := rfl
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (ColFiniteMatrix I J R) :=
  DFunLike.coe_injective.addCommMonoid _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (ColFiniteMatrix I J R) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule [Semiring M] [AddCommMonoid R] [Module M R] :
    Module M (ColFiniteMatrix I J R) :=
  Function.Injective.module M ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ DFunLike.coe_injective
    fun _ _ ↦ rfl
instance instSMulCommClass [Zero R] [SMulZeroClass M₁ R] [SMulZeroClass M₂ R]
    [SMulCommClass M₁ M₂ R] : SMulCommClass M₁ M₂ (ColFiniteMatrix I J R) :=
  ⟨fun _ _ _ ↦ by ext; exact smul_comm _ _ _⟩
instance instIsScalarTower [Zero R] [SMul M₁ M₂] [SMulZeroClass M₁ R] [SMulZeroClass M₂ R]
    [IsScalarTower M₁ M₂ R] : IsScalarTower M₁ M₂ (ColFiniteMatrix I J R) :=
  ⟨fun _ _ _ ↦ by ext; exact smul_assoc _ _ _⟩
noncomputable instance instOne [Zero R] [One R] : One (ColFiniteMatrix I I R) :=
  ⟨⟨fun i j ↦ @ite _ (i = j) (Classical.propDecidable _) 1 0, fun j ↦
    (Set.finite_singleton j).subset fun _ hi ↦ by
      classical rw [Set.mem_singleton_iff]; by_contra hij; simp_all⟩⟩
@[simp, grind =] theorem one_apply [Zero R] [One R] [DecidableEq I] (i j : I) :
    (1 : ColFiniteMatrix I I R) i j = if i = j then 1 else 0 := by
  change @ite _ (i = j) (Classical.propDecidable _) (1 : R) 0 = _; split_ifs <;> rfl
@[simp, grind =] theorem one_apply_same [Zero R] [One R] (i : I) :
    (1 : ColFiniteMatrix I I R) i i = 1 := by classical simp
theorem one_apply_ne [Zero R] [One R] {i j : I} (h : i ≠ j) :
    (1 : ColFiniteMatrix I I R) i j = 0 := by classical simp [h]
section NonAssoc
variable [NonUnitalNonAssocSemiring R]
/-- Rectangular multiplication $(x y)_{i, k} = \sum_{n \in J} x_{i, n} y_{n, k}$. -/
noncomputable def mul (x : ColFiniteMatrix I J R) (y : ColFiniteMatrix J K R) :
    ColFiniteMatrix I K R := ⟨fun i k ↦ ∑ᶠ n : J, x i n * y n k, fun k ↦ by
  classical
  refine ((y.col k).support.biUnion fun n ↦ (x.col n).support).finite_toSet.subset fun i hi ↦ ?_
  by_contra hiS; refine hi (finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_)
  by_cases hy : y n k = 0; · rw [hy, mul_zero]
  by_contra hnz; exact hiS (Finset.mem_biUnion.mpr ⟨n, (mem_col_support_iff y k n).mpr hy,
    (mem_col_support_iff x n i).mpr fun hx0 ↦ hnz (by rw [hx0, zero_mul])⟩)⟩
theorem mul_apply (x : ColFiniteMatrix I J R) (y : ColFiniteMatrix J K R) (i : I) (k : K) :
    x.mul y i k = ∑ᶠ n : J, x i n * y n k := rfl
theorem finite_support_mul_entry (x : ColFiniteMatrix I J R) (y : ColFiniteMatrix J K R)
    (i : I) (k : K) : (Function.support fun n ↦ x i n * y n k).Finite :=
  (y.finite_col_support k).subset fun _ hn hy ↦ hn (by simp [show y _ k = 0 from hy])
theorem mul_apply_eq_sum (x : ColFiniteMatrix I J R) (y : ColFiniteMatrix J K R) (i : I) (k : K)
    {s : Finset J} (hs : ∀ n : J, y n k ≠ 0 → n ∈ s) : x.mul y i k = ∑ n ∈ s, x i n * y n k :=
  finsum_eq_sum_of_support_subset _ fun n hn ↦ hs n fun hy ↦ hn (by simp [hy])
theorem mul_apply_col_support (x : ColFiniteMatrix I J R) (y : ColFiniteMatrix J K R)
    (i : I) (k : K) : x.mul y i k = ∑ n ∈ (y.col k).support, x i n * y n k :=
  mul_apply_eq_sum x y i k fun n hn ↦ (mem_col_support_iff y k n).mpr hn
noncomputable instance instMul : Mul (ColFiniteMatrix I I R) := ⟨mul⟩
theorem mul_eq_mul (x y : ColFiniteMatrix I I R) : x * y = x.mul y := rfl
end NonAssoc
theorem mul_assoc_rect [NonUnitalSemiring R] (x : ColFiniteMatrix I J R)
    (y : ColFiniteMatrix J K R) (z : ColFiniteMatrix K L R) :
    (x.mul y).mul z = x.mul (y.mul z) := by
  classical
  ext i l; let sz := (z.col l).support; let sy := sz.biUnion fun m ↦ (y.col m).support
  have h1 : ((x.mul y).mul z) i l = ∑ m ∈ sz, (∑ n ∈ sy, x i n * y n m) * z m l :=
    (mul_apply_col_support _ _ i l).trans <| Finset.sum_congr rfl fun m hm ↦ congrArg (· * z m l) <|
      mul_apply_eq_sum x y i m fun n hn ↦
        Finset.mem_biUnion.mpr ⟨m, hm, (mem_col_support_iff y m n).mpr hn⟩
  have h2 : (x.mul (y.mul z)) i l = ∑ n ∈ sy, x i n * (∑ m ∈ sz, y n m * z m l) := by
    rw [mul_apply_eq_sum x (y.mul z) i l (s := sy) fun n hn ↦ ?_]
    · exact Finset.sum_congr rfl fun n _ ↦ congrArg (x i n * ·) (mul_apply_col_support y z n l)
    · rw [mul_apply_col_support] at hn; obtain ⟨m, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      exact Finset.mem_biUnion.mpr ⟨m, hm, (mem_col_support_iff y m n).mpr fun hy ↦ by simp_all⟩
  rw [h1, h2]; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
@[simp] theorem one_mul_rect [Semiring R] (x : ColFiniteMatrix I J R) :
    (1 : ColFiniteMatrix I I R).mul x = x := by
  ext i j; rw [mul_apply, finsum_eq_single _ i fun _ hn ↦ by rw [one_apply_ne hn.symm, zero_mul],
    one_apply_same, one_mul]
@[simp] theorem mul_one_rect [Semiring R] (x : ColFiniteMatrix I J R) :
    x.mul (1 : ColFiniteMatrix J J R) = x := by
  ext i j; rw [mul_apply, finsum_eq_single _ j fun _ hn ↦ by rw [one_apply_ne hn, mul_zero],
    one_apply_same, mul_one]
noncomputable instance instSemiring [Semiring R] : Semiring (ColFiniteMatrix I I R) :=
  { instAddCommMonoid, instMul, instOne with
    mul_assoc := mul_assoc_rect, one_mul := one_mul_rect, mul_one := mul_one_rect
    zero_mul := fun _ ↦ by ext; simp [mul_eq_mul, mul_apply]
    mul_zero := fun _ ↦ by ext; simp [mul_eq_mul, mul_apply]
    left_distrib := fun x y z ↦ ColFiniteMatrix.ext fun i k ↦ by
      simp only [mul_eq_mul, mul_apply, add_apply, mul_add]
      exact finsum_add_distrib (finite_support_mul_entry x y i k) (finite_support_mul_entry x z i k)
    right_distrib := fun x y z ↦ ColFiniteMatrix.ext fun i k ↦ by
      simp only [mul_eq_mul, mul_apply, add_apply, add_mul]
      exact finsum_add_distrib (finite_support_mul_entry x z i k) (finite_support_mul_entry y z i k)
    natCast := (· • 1), natCast_zero := zero_smul ℕ _,
    natCast_succ := fun _ ↦ by rw [add_smul, one_smul] }
noncomputable instance instRing [Ring R] : Ring (ColFiniteMatrix I I R) :=
  { instSemiring, instAddCommGroup with
    intCast := (· • 1), intCast_ofNat := natCast_zsmul _, intCast_negSucc := negSucc_zsmul _ }
noncomputable instance instAlgebra {k : Type*} [CommSemiring k] [Semiring R] [Algebra k R] :
    Algebra k (ColFiniteMatrix I I R) := Algebra.ofModule
  (fun c _ _ ↦ ext fun _ _ ↦ by
    simp [mul_eq_mul, mul_apply_col_support, Finset.smul_sum, Algebra.smul_mul_assoc])
  (fun c x y ↦ ext fun i m ↦ by
    rw [mul_eq_mul, mul_eq_mul, smul_apply, mul_apply_eq_sum x (c • y) i m fun n hn ↦
      (mem_col_support_iff y m n).mpr fun hy ↦ by simp_all, mul_apply_col_support, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Algebra.mul_smul_comm c _ _)
@[simp, grind =] theorem algebraMap_apply {k : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    [DecidableEq I] (c : k) (i j : I) :
    algebraMap k (ColFiniteMatrix I I R) c i j = if i = j then algebraMap k R c else 0 := by
  change (c • (1 : ColFiniteMatrix I I R)) i j = _; rw [smul_apply, one_apply]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]
/-- Functorial ring homomorphism $\mathrm{End}_I(\varphi)$ along $\varphi : R \to_{+\ast} S$. -/
noncomputable def mapRingHom (I : Type*) {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    ColFiniteMatrix I I R →+* ColFiniteMatrix I I S :=
  { toFun x := x.map φ φ.map_zero, map_one' := by classical ext; simp,
    map_zero' := by ext; simp, map_add' _ _ := by ext; simp,
    map_mul' x y := ColFiniteMatrix.ext fun i j ↦ by
      rw [map_apply, mul_eq_mul, mul_eq_mul, mul_apply_col_support, mul_apply_eq_sum _ _ i j
        fun n hn ↦ (mem_col_support_iff y j n).mpr fun hy ↦ hn (by simp [hy]), map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ map_mul φ _ _ }
@[simp, grind =] theorem mapRingHom_apply {I R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (x : ColFiniteMatrix I I R) (i j : I) : mapRingHom I φ x i j = φ (x i j) := rfl
section LinearEquiv
variable [CommSemiring R]
/-- Canonical $R$-linear isomorphism with $(J \to_0 R) \to_R (I \to_0 R)$. -/
noncomputable def toLinearMapEquiv : ColFiniteMatrix I J R ≃ₗ[R] ((J →₀ R) →ₗ[R] (I →₀ R)) :=
  ({ (equivCols : ColFiniteMatrix I J R ≃ _) with
      map_add' _ _ := funext fun _ ↦ Finsupp.ext fun _ ↦ by simp [equivCols]
      map_smul' _ _ := funext fun _ ↦ Finsupp.ext fun _ ↦ by simp [equivCols] } :
    ColFiniteMatrix I J R ≃ₗ[R] (J → (I →₀ R))).trans (Finsupp.llift (I →₀ R) R R J)
@[simp, grind =] theorem toLinearMapEquiv_symm_apply (f : (J →₀ R) →ₗ[R] (I →₀ R)) (i : I)
    (j : J) : toLinearMapEquiv.symm f i j = f (Finsupp.single j 1) i := rfl
@[simp, grind =] theorem toLinearMapEquiv_single (x : ColFiniteMatrix I J R) (j : J) (r : R) :
    toLinearMapEquiv x (Finsupp.single j r) = r • x.col j :=
  Finsupp.sum_single_index (zero_smul R _)
@[grind =] theorem toLinearMapEquiv_single_one_apply (x : ColFiniteMatrix I J R) (j : J)
    (i : I) : toLinearMapEquiv x (Finsupp.single j 1) i = x i j := by simp
theorem toLinearMapEquiv_apply_apply (x : ColFiniteMatrix I J R) (v : J →₀ R) (i : I) :
    toLinearMapEquiv x v i = ∑ᶠ j : J, x i j * v j := by
  change (v.sum fun j r ↦ r • x.col j) i = ∑ᶠ j : J, x i j * v j
  rw [Finsupp.sum_apply, Finsupp.sum, finsum_eq_sum_of_support_subset _ fun _ hj ↦
    Finsupp.mem_support_iff.mpr fun hv ↦ hj (by change x i _ * v _ = 0; rw [hv, mul_zero])]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finsupp.smul_apply, col_apply, smul_eq_mul, mul_comm]
theorem toLinearMapEquiv_mul (x : ColFiniteMatrix I J R) (y : ColFiniteMatrix J K R) :
    toLinearMapEquiv (x.mul y) = (toLinearMapEquiv x).comp (toLinearMapEquiv y) := by
  apply toLinearMapEquiv.symm.injective; rw [LinearEquiv.symm_apply_apply]; ext i k
  simp [toLinearMapEquiv_apply_apply, mul_apply]
@[simp] theorem toLinearMapEquiv_one :
    toLinearMapEquiv (1 : ColFiniteMatrix I I R) = LinearMap.id := by
  apply toLinearMapEquiv.symm.injective; classical ext i j; simp [Finsupp.single_apply, eq_comm]
theorem mapRange_toLinearMapEquiv {S : Type*} [CommSemiring S] (φ : R →+* S)
    (x : ColFiniteMatrix I J R) (v : J →₀ R) :
    Finsupp.mapRange φ φ.map_zero (toLinearMapEquiv x v) =
      toLinearMapEquiv (x.map φ φ.map_zero) (Finsupp.mapRange φ φ.map_zero v) :=
  Finsupp.induction_linear v (by simp)
    (fun _ _ h1 h2 ↦ by simp only [map_add, Finsupp.mapRange_add (map_add φ), h1, h2])
    fun _ _ ↦ by ext; simp [Finsupp.mapRange_single]
/-- Canonical ring isomorphism $\mathrm{End}_I(R) \simeq_{+\ast} \mathrm{End}_R(R^{\oplus I})$. -/
noncomputable def toEndRingEquiv : ColFiniteMatrix I I R ≃+* Module.End R (I →₀ R) :=
  { (toLinearMapEquiv : ColFiniteMatrix I I R ≃ₗ[R] _) with map_mul' := toLinearMapEquiv_mul }
/-- Group isomorphism $\mathrm{GL}_I(R) \simeq_\ast (R^{\oplus I} \simeq_R R^{\oplus I})$. -/
noncomputable def toLinearEquiv : (ColFiniteMatrix I I R)ˣ ≃* ((I →₀ R) ≃ₗ[R] (I →₀ R)) :=
  (Units.mapEquiv (toEndRingEquiv (I := I) (R := R)).toMulEquiv).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (I →₀ R))
@[simp, grind =] theorem toLinearEquiv_apply (g : (ColFiniteMatrix I I R)ˣ) (v : I →₀ R) :
    toLinearEquiv g v = toLinearMapEquiv g.val v := rfl
@[simp, grind =] theorem toLinearEquiv_symm_val (e : (I →₀ R) ≃ₗ[R] (I →₀ R)) :
    (toLinearEquiv.symm e).val = toLinearMapEquiv.symm e.toLinearMap := rfl
@[grind =] theorem toLinearEquiv_symm_inv (e : (I →₀ R) ≃ₗ[R] (I →₀ R)) :
    (toLinearEquiv.symm e).inv = toLinearMapEquiv.symm e.symm.toLinearMap := rfl
end LinearEquiv
/-- Column-finite permutation matrix of $\sigma \in \mathrm{Perm}(I)$. -/
noncomputable def permMatrixVal (R : Type*) [Zero R] [One R] (σ : Equiv.Perm I) :
    ColFiniteMatrix I I R := ⟨fun i j ↦ @ite _ (i = σ j) (Classical.propDecidable _) 1 0, fun j ↦
  (Set.finite_singleton (σ j)).subset fun _ hi ↦ by
    classical rw [Set.mem_singleton_iff]; by_contra hij; simp_all⟩
@[simp, grind =] theorem permMatrixVal_apply [Zero R] [One R] [DecidableEq I] (σ : Equiv.Perm I)
    (i j : I) : permMatrixVal R σ i j = if i = σ j then 1 else 0 := by
  change @ite _ (i = σ j) (Classical.propDecidable _) (1 : R) 0 = _; split_ifs <;> rfl
@[simp] theorem permMatrixVal_one (I R : Type*) [Zero R] [One R] :
    permMatrixVal R (1 : Equiv.Perm I) = 1 := by
  classical ext i j; by_cases h : i = j <;> simp [permMatrixVal_apply, one_apply, h]
section Semiring
variable [Semiring R]
theorem permMatrixVal_mul (σ τ : Equiv.Perm I) :
    permMatrixVal R (σ * τ) = permMatrixVal R σ * permMatrixVal R τ := by
  classical
  ext i j; rw [mul_eq_mul, mul_apply, finsum_eq_single _ (τ j) fun n hn ↦ by
    simp [permMatrixVal_apply, hn]]
  simp [permMatrixVal_apply]; rfl
/-- Permutation matrix unit $\sigma \in \mathrm{GL}_I(R) = \mathrm{End}_I(R)^\times$. -/
noncomputable def permMatrix (σ : Equiv.Perm I) : (ColFiniteMatrix I I R)ˣ :=
  ⟨permMatrixVal R σ, permMatrixVal R σ⁻¹,
    by rw [← permMatrixVal_mul, mul_inv_cancel, permMatrixVal_one],
    by rw [← permMatrixVal_mul, inv_mul_cancel, permMatrixVal_one]⟩
@[simp, grind =] theorem permMatrix_val_apply [DecidableEq I] (σ : Equiv.Perm I) (i j : I) :
    (permMatrix σ : (ColFiniteMatrix I I R)ˣ).val i j = if i = σ j then 1 else 0 :=
  permMatrixVal_apply σ i j
@[grind =] theorem permMatrix_inv_apply [DecidableEq I] (σ : Equiv.Perm I) (i j : I) :
    (permMatrix σ : (ColFiniteMatrix I I R)ˣ).inv i j = if i = σ⁻¹ j then 1 else 0 :=
  permMatrixVal_apply σ⁻¹ i j
@[simp] theorem permMatrix_one : (permMatrix (1 : Equiv.Perm I) : (ColFiniteMatrix I I R)ˣ) = 1 :=
  Units.ext (permMatrixVal_one I R)
@[simp] theorem permMatrix_mul (σ τ : Equiv.Perm I) :
    (permMatrix (σ * τ) : (ColFiniteMatrix I I R)ˣ) = permMatrix σ * permMatrix τ :=
  Units.ext (permMatrixVal_mul σ τ)
@[simp] theorem permMatrix_inv (σ : Equiv.Perm I) :
    (permMatrix σ : (ColFiniteMatrix I I R)ˣ)⁻¹ = permMatrix σ⁻¹ := Units.ext rfl
@[simp] theorem unitsMap_mapRingHom_permMatrix {S : Type*} [Semiring S] (φ : R →+* S)
    (σ : Equiv.Perm I) :
    Units.map (mapRingHom I φ : ColFiniteMatrix I I R →* ColFiniteMatrix I I S) (permMatrix σ) =
      permMatrix σ := by
  classical
  apply Units.ext; ext i j; change φ (permMatrixVal R σ i j) = permMatrixVal S σ i j
  rw [permMatrixVal_apply, permMatrixVal_apply]; split_ifs <;> simp
end Semiring
@[simp] theorem toLinearEquiv_permMatrix [CommSemiring R] (σ : Equiv.Perm I) :
    toLinearEquiv (permMatrix σ : (ColFiniteMatrix I I R)ˣ) =
      Finsupp.domLCongr (R := R) (M := R) σ := by
  apply LinearEquiv.toLinearMap_inj.mp; apply toLinearMapEquiv.symm.injective
  classical ext i j; simp [Finsupp.single_apply, eq_comm]
end ColFiniteMatrix
/-! ### 2. Matrix Functors and Ind-Affine Structure of $\mathrm{Hom}_{I, J}$ (Subsection 7.1) -/
namespace AlgebraicGeometry
universe u
/-- Poset $C_{I, J} = (J \to \mathcal{P}_{\mathrm{fin}}(I))$ of columnwise finite support bounds. -/
def ColSupportBound (I J : Type*) := J → Finset I
instance instFunLikeColSupportBound (I J : Type*) : FunLike (ColSupportBound I J) J (Finset I) :=
  ⟨id, fun _ _ h ↦ h⟩
instance instPartialOrderColSupportBound (I J : Type*) :
    PartialOrder (ColSupportBound I J) := Pi.partialOrder
instance instOrderBotColSupportBound (I J : Type*) : OrderBot (ColSupportBound I J) :=
  Pi.instOrderBot
instance instIsDirectedOrderColSupportBound (I J : Type*) : IsDirectedOrder (ColSupportBound I J) :=
  ⟨fun X Y ↦ by classical exact ⟨fun j ↦ X j ∪ Y j, fun _ ↦ Finset.subset_union_left,
    fun _ ↦ Finset.subset_union_right⟩⟩
instance instIsFilteredColSupportBound (I J : Type*) : IsFiltered (ColSupportBound I J) :=
  CategoryTheory.isFiltered_of_directed_le_nonempty (ColSupportBound I J)
/-- Variable index subtype $\{ (i, j) \in I \times J \mid i \in X_j \}$ for $\mathrm{Mat}_X$. -/
abbrev ColSupportIdx {I J : Type*} (X : ColSupportBound I J) := { p : I × J // p.1 ∈ X p.2 }
/-- Diagram $P \to [\mathbf{Alg}_k, \mathbf{Set}]$ of a monotone family of subfunctors. -/
def subfunctorDiagram {k : Type u} [CommRing k] {P : Type u} [SmallCategory P] {F : KFunctor k}
    (S : P → Subfunctor F) (hS : ∀ {p q : P}, (p ⟶ q) → S p ≤ S q) : P ⥤ KFunctor k :=
  { obj p := (S p).toFunctor, map f := Subfunctor.homOfLe (hS f),
    map_id _ := by ext; rfl, map_comp _ _ := by ext; rfl }
/-- Inclusion cocone with nadir $F$ over `subfunctorDiagram S hS`. -/
def subfunctorCocone {k : Type u} [CommRing k] {P : Type u} [SmallCategory P] {F : KFunctor k}
    (S : P → Subfunctor F) (hS : ∀ {p q : P}, (p ⟶ q) → S p ≤ S q) :
    Cocone (subfunctorDiagram S hS) :=
  ⟨F, { app := fun p ↦ (S p).ι, naturality := fun _ _ _ ↦ by ext; rfl }⟩
/-- Filtered colimit witness when a monotone family of subfunctors exhausts $F$ pointwise. -/
noncomputable def isColimitSubfunctorCocone {k : Type u} [CommRing k] {P : Type u}
    [SmallCategory P] [IsFiltered P] {F : KFunctor k} (S : P → Subfunctor F)
    (hS : ∀ {p q : P}, (p ⟶ q) → S p ≤ S q) (hcov : ∀ R (x : F.obj R), ∃ p, x ∈ (S p).obj R) :
    IsColimit (subfunctorCocone S hS) := evaluationJointlyReflectsColimits _ fun R ↦
  CategoryTheory.Limits.Types.FilteredColimit.isColimitOfInjectiveAndRangeEqUniv
    (((evaluation _ _).obj R).mapCocone _) (fun _ ↦ Subtype.val_injective)
    (Set.eq_univ_of_forall fun x ↦ let ⟨p, hp⟩ := hcov R x; Set.mem_iUnion.mpr ⟨p, ⟨x, hp⟩, rfl⟩)
/-- Bijection between $\mathrm{Mat}_X(R)$ and functions `ColSupportIdx X → R`. -/
noncomputable def matSuppEquivVars {I J R : Type*} [Zero R] (X : ColSupportBound I J) :
    { x : ColFiniteMatrix I J R // ∀ i j, i ∉ X j → x.toFun i j = 0 } ≃ (ColSupportIdx X → R) where
  toFun x p := x.1 p.1.1 p.1.2
  invFun v := ⟨⟨fun i j ↦ @dite _ (i ∈ X j) (Classical.propDecidable _)
    (fun h ↦ v ⟨(i, j), h⟩) fun _ ↦ 0, fun j ↦ (X j).finite_toSet.subset fun _ hi ↦ by
      classical rw [Finset.mem_coe]; by_contra hij; simp_all⟩, fun i j hij ↦ by
    change (@dite _ (i ∈ X j) (Classical.propDecidable _) _ _) = 0; simp [hij]⟩
  left_inv x := Subtype.ext <| ColFiniteMatrix.ext fun i j ↦ by
    change (@dite _ (i ∈ X j) (Classical.propDecidable _) _ _) = x.1 i j
    split_ifs with h; { rfl }; exact (x.2 i j h).symm
  right_inv v := funext fun p ↦ by
    change (@dite _ (p.1.1 ∈ X p.1.2) (Classical.propDecidable _) _ _) = v p; simp [p.2]
@[simp] theorem matSuppEquivVars_symm_apply_mem {I J R : Type*} [Zero R] (X : ColSupportBound I J)
    (v : ColSupportIdx X → R) (p : ColSupportIdx X) :
    ((matSuppEquivVars X).symm v).1 p.1.1 p.1.2 = v p :=
  congrFun ((matSuppEquivVars X).apply_symm_apply v) p
theorem map_matSuppEquivVars_symm {I J R S : Type*} [Zero R] [Zero S] (X : ColSupportBound I J)
    (v : ColSupportIdx X → R) (φ : R → S) (h0 : φ 0 = 0) :
    ((matSuppEquivVars X).symm v).1.map φ h0 = ((matSuppEquivVars X).symm (φ ∘ v)).1 := by
  classical
  exact ColFiniteMatrix.ext fun i j ↦ by
    change φ (@dite _ (i ∈ X j) (Classical.propDecidable _) _ _) =
      @dite _ (i ∈ X j) (Classical.propDecidable _) _ _; split_ifs <;> simp [h0]
section Matrices
variable (k : Type u) [CommRing k] (I J : Type u)
/-- Full $I \times J$ matrix $k$-functor $\mathrm{Mat}_{I, J} : R \mapsto (I \to J \to R)$. -/
def matFunctor : KFunctor k := { obj R := I → J → R, map φ := ↾fun x i j ↦ φ.hom (x i j) }
@[simp, grind =] theorem matFunctor_map_apply {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (x : I → J → R) (i : I) (j : J) : (matFunctor k I J).map φ x i j = φ.hom (x i j) := rfl
/-- Natural isomorphism $h^{k[x_{i, j} \mid i \in I, j \in J]} \cong \mathrm{Mat}_{I, J}$. -/
noncomputable def coyonedaAlgIsoMatFunctor :
    coyonedaAlg (CommAlgCat.of k (MvPolynomial (I × J) k)) ≅ matFunctor k I J :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso ⟨fun ψ i j ↦ ψ.hom (MvPolynomial.X (i, j)),
    fun x ↦ CommAlgCat.ofHom (MvPolynomial.aeval fun p : I × J ↦ x p.1 p.2),
    fun _ ↦ CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun _ ↦ by simp),
    fun _ ↦ funext fun i ↦ funext fun j ↦ MvPolynomial.aeval_X _ (i, j)⟩)
    (fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
theorem isAffineRepresentable_matFunctor : IsAffineRepresentable (matFunctor k I J) :=
  ⟨CommAlgCat.of k (MvPolynomial (I × J) k), ⟨coyonedaAlgIsoMatFunctor k I J⟩⟩
/-- Column-finite matrix subfunctor $\mathrm{Hom}_{I, J} \subseteq \mathrm{Mat}_{I, J}$. -/
def homSubfunctor : Subfunctor (matFunctor k I J) :=
  { obj R := { x : I → J → R | ∀ j : J, (Function.support fun i ↦ x i j).Finite },
    map {_ _} φ _ hx j := (hx j).subset (Function.support_comp_subset φ.hom.map_zero _) }
/-- Column-finite matrix $k$-functor $\mathrm{Hom}_{I, J}$. -/
def homFunctor : KFunctor k :=
  { obj R := ColFiniteMatrix I J R, map φ := ↾fun x ↦ x.map φ.hom φ.hom.map_zero,
    map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ ColFiniteMatrix.ext fun _ _ ↦ rfl,
    map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ ColFiniteMatrix.ext fun _ _ ↦ rfl }
/-- Endomorphism $k$-functor $\mathrm{End}_I := \mathrm{Hom}_{I, I}$. -/
abbrev endFunctor : KFunctor k := homFunctor k I I
@[simp, grind =] theorem homFunctor_map_toFun {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (x : ColFiniteMatrix I J R) (i : I) (j : J) :
    ColFiniteMatrix.toFun (R := S) ((homFunctor k I J).map φ x) i j = φ.hom (x i j) := rfl
/-- Natural isomorphism `homFunctor k I J ≅ (homSubfunctor k I J).toFunctor`. -/
def homFunctorIsoSubfunctor : homFunctor k I J ≅ (homSubfunctor k I J).toFunctor :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso ⟨fun (x : ColFiniteMatrix I J R) ↦
    ⟨⇑x, x.finite_col_support⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ ColFiniteMatrix.ext fun _ _ ↦ rfl,
    fun _ ↦ Subtype.ext rfl⟩) fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl
theorem not_isAffineRepresentable_homFunctor [Infinite I] [Nonempty J] [Nontrivial k] :
    ¬ IsAffineRepresentable (homFunctor k I J) := by
  rintro ⟨R, ⟨e⟩⟩; classical
  let j₀ : J := Classical.arbitrary J; let x₀ : ColFiniteMatrix I J R := e.hom.app R (𝟙 R)
  obtain ⟨i₀, hi₀⟩ := Infinite.exists_notMem_finset (x₀.col j₀).support
  let K := CommAlgCat.of k k; let w : ColFiniteMatrix I J K := .ofCols fun _ ↦ .single i₀ 1
  have hval : w i₀ j₀ = (e.inv.app K w).hom (x₀ i₀ j₀) := congrArg (fun m : ColFiniteMatrix I J K ↦
    m i₀ j₀) <| (congrFun (congrArg (·.app K) e.inv_hom_id) w).symm.trans
      (coyonedaAlg_natTrans_app e.hom K (e.inv.app K w))
  rw [x₀.apply_eq_zero_of_notMem_col_support hi₀, map_zero] at hval
  simp [w, ColFiniteMatrix.ofCols] at hval
/-- Support-bounded subfunctor $\mathrm{Mat}_X \subseteq \mathrm{Hom}_{I, J}$. -/
def matSuppSubfunctor (X : ColSupportBound I J) : Subfunctor (homFunctor k I J) where
  obj R := { x | ∀ i j, i ∉ X j → ColFiniteMatrix.toFun (R := R) x i j = 0 }
  map {_ S} φ x hx i j hij := by
    change φ.hom (ColFiniteMatrix.toFun x i j) = (0 : S); rw [hx i j hij, map_zero]
/-- Underlying $k$-functor of $\mathrm{Mat}_X$. -/
abbrev matSuppFunctor (X : ColSupportBound I J) : KFunctor k :=
  (matSuppSubfunctor k I J X).toFunctor
@[simp, grind =] theorem mem_matSuppSubfunctor_iff {X : ColSupportBound I J} {R : CommAlgCat.{u} k}
    {x : (homFunctor k I J).obj R} : x ∈ (matSuppSubfunctor k I J X).obj R ↔
      ∀ i j, i ∉ X j → ColFiniteMatrix.toFun (R := R) x i j = 0 := Iff.rfl
/-- Natural isomorphism $h^{k[x_{i, j} \mid i \in X_j]} \cong \mathrm{Mat}_X$. -/
noncomputable def coyonedaAlgIsoMatSuppFunctor (X : ColSupportBound I J) :
    coyonedaAlg (CommAlgCat.of k (MvPolynomial (ColSupportIdx X) k)) ≅ matSuppFunctor k I J X :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso ⟨fun ψ ↦ (matSuppEquivVars (R := R) X).symm
      fun p ↦ ψ.hom (.X p), fun x ↦ CommAlgCat.ofHom (MvPolynomial.aeval (matSuppEquivVars X x)),
    fun _ ↦ CommAlgCat.hom_ext <| MvPolynomial.algHom_ext fun _ ↦ by simp,
    fun x ↦ (congrArg (matSuppEquivVars (R := R) X).symm (funext fun p ↦
      MvPolynomial.aeval_X (R := k) _ p)).trans ((matSuppEquivVars X).symm_apply_apply x)⟩)
    fun {_ _} φ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ Subtype.ext
      (map_matSuppEquivVars_symm X (fun p ↦ ψ.hom (.X p)) φ.hom φ.hom.map_zero).symm
theorem isAffineRepresentable_matSuppFunctor (X : ColSupportBound I J) :
    IsAffineRepresentable (matSuppFunctor k I J X) :=
  ⟨CommAlgCat.of k (MvPolynomial (ColSupportIdx X) k), ⟨coyonedaAlgIsoMatSuppFunctor k I J X⟩⟩
theorem matSuppSubfunctor_mono {X Y : ColSupportBound I J} (h : X ⟶ Y) :
    matSuppSubfunctor k I J X ≤ matSuppSubfunctor k I J Y :=
  fun _ _ hx i j hij ↦ hx i j (hij ∘ fun h' ↦ leOfHom h j h')
/-- Filtered diagram $C_{I, J} \to [\mathbf{Alg}_k, \mathbf{Set}]$ for $\mathrm{Mat}_X$. -/
def homSuppDiagram : ColSupportBound I J ⥤ KFunctor k :=
  subfunctorDiagram (matSuppSubfunctor k I J) (matSuppSubfunctor_mono k I J)
/-- Colimit cocone $(\mathrm{Hom}_{I, J}, \eta)$ over `homSuppDiagram k I J`. -/
def homSuppCocone : Cocone (homSuppDiagram k I J) :=
  subfunctorCocone (matSuppSubfunctor k I J) (matSuppSubfunctor_mono k I J)
/-- $\mathrm{Hom}_{I, J}$ is the filtered colimit of $\mathrm{Mat}_X$. -/
noncomputable def isColimitHomFunctor : IsColimit (homSuppCocone k I J) :=
  isColimitSubfunctorCocone (matSuppSubfunctor k I J) (matSuppSubfunctor_mono k I J)
    fun R (x : ColFiniteMatrix I J R) ↦
      ⟨fun j ↦ (x.col j).support, fun _ _ ↦ x.apply_eq_zero_of_notMem_col_support⟩
/-- **Proposition**: $\mathrm{Hom}_{I, J}$ is an
ind-affine ind-scheme (`AG_Paper.tex`, line 1758). -/
theorem isIndAffineIndScheme_homFunctor : IsIndAffineIndScheme (homFunctor k I J) :=
  ⟨ColSupportBound I J, inferInstance, inferInstance, homSuppDiagram k I J, homSuppCocone k I J,
    isAffineRepresentable_matSuppFunctor k I J, ⟨isColimitHomFunctor k I J⟩, ⟨Iso.refl _⟩⟩
theorem isIndScheme_homFunctor : IsIndScheme (homFunctor k I J) :=
  (isIndAffineIndScheme_homFunctor k I J).isIndScheme
theorem isFppfSheaf_homFunctor : IsFppfSheaf (homFunctor k I J) :=
  (isIndAffineIndScheme_homFunctor k I J).isFppfSheaf
end Matrices
/-! ### 3. General Linear Functor $\mathrm{GL}_I$, $\mathcal{G}_I$, and $\mathrm{GL}_{X, Y}$ -/
/-- Variable index sum $\{ (i, j) \mid i \in X_j \} \sqcup \{ (n, m) \mid n \in Y_m \}$. -/
abbrev PairedGLSuppVar {I : Type*} (X Y : ColSupportBound I I) := ColSupportIdx X ⊕ ColSupportIdx Y
/-- Evaluation map on `PairedGLSuppVar X Y` reading entries of $(x, y)$. -/
def pairedSuppEval {I R : Type*} [Zero R] (X Y : ColSupportBound I I)
    (x y : ColFiniteMatrix I I R) : PairedGLSuppVar X Y → R :=
  Sum.elim (fun p ↦ x p.1.1 p.1.2) (fun q ↦ y q.1.1 q.1.2)
/-- Polynomial $\sum_{\{\ell \in Y(b) \mid a \in X(\ell)\}} x_{a \ell} y_{\ell b}$. -/
noncomputable def xyEntryPoly (k : Type u) [CommRing k] {I : Type u} (X Y : ColSupportBound I I)
    (a b : I) : MvPolynomial (PairedGLSuppVar X Y) k := ∑ l ∈ (Y b).attach,
  @dite _ (a ∈ X l.1) (Classical.propDecidable _)
    (fun ha ↦ .X (Sum.inl ⟨(a, l.1), ha⟩) * .X (Sum.inr ⟨(l.1, b), l.2⟩)) fun _ ↦ 0
/-- Polynomial $\sum_{\{\ell \in X(b) \mid a \in Y(\ell)\}} y_{a \ell} x_{\ell b}$. -/
noncomputable def yxEntryPoly (k : Type u) [CommRing k] {I : Type u} (X Y : ColSupportBound I I)
    (a b : I) : MvPolynomial (PairedGLSuppVar X Y) k := ∑ l ∈ (X b).attach,
  @dite _ (a ∈ Y l.1) (Classical.propDecidable _)
    (fun ha ↦ .X (Sum.inr ⟨(a, l.1), ha⟩) * .X (Sum.inl ⟨(l.1, b), l.2⟩)) fun _ ↦ 0
/-- Defining ideal $\mathfrak{a}$ of $\mathcal{G}_{X, Y}$ (`AG_Paper.tex`, lines 1803--1806). -/
noncomputable def pairedGLSuppIdeal (k : Type u) [CommRing k] {I : Type u}
    (X Y : ColSupportBound I I) : Ideal (MvPolynomial (PairedGLSuppVar X Y) k) :=
  Ideal.span { f | (∃ a b : I, a ≠ b ∧ (f = xyEntryPoly k X Y a b ∨ f = yxEntryPoly k X Y a b)) ∨
    (∃ c : I, f = 1 - xyEntryPoly k X Y c c ∨ f = 1 - yxEntryPoly k X Y c c) }
/-- Coordinate $k$-algebra of $\mathcal{G}_{X, Y}$ (`AG_Paper.tex`, line 1806). -/
noncomputable abbrev pairedGLSuppCoordAlg (k : Type u) [CommRing k] (I : Type u)
    (X Y : ColSupportBound I I) : CommAlgCat.{u} k :=
  CommAlgCat.of k (MvPolynomial (PairedGLSuppVar X Y) k ⧸ pairedGLSuppIdeal k X Y)
section PolyEval
variable (k : Type u) [CommRing k] {I : Type u} (X Y : ColSupportBound I I)
  {R : Type u} [CommRing R] [Algebra k R] {x y : ColFiniteMatrix I I R}
private theorem aeval_entryPoly_aux {σ : Type u} (ev : σ → R) (U V : ColSupportBound I I)
    (u v : ColFiniteMatrix I I R) (hu : ∀ i j, i ∉ U j → u.toFun i j = 0)
    (hv : ∀ i j, i ∉ V j → v.toFun i j = 0) (fu : ColSupportIdx U → σ) (fv : ColSupportIdx V → σ)
    (hfu : ∀ p, ev (fu p) = u p.1.1 p.1.2) (hfv : ∀ q, ev (fv q) = v q.1.1 q.1.2) (a b : I) :
    MvPolynomial.aeval (R := k) ev (∑ l ∈ (V b).attach, @dite _ (a ∈ U l.1)
      (Classical.propDecidable _) (fun ha ↦ .X (fu ⟨(a, l.1), ha⟩) * .X (fv ⟨(l.1, b), l.2⟩))
      fun _ ↦ 0) = (u * v) a b := by
  classical
  rw [map_sum, ColFiniteMatrix.mul_eq_mul, ColFiniteMatrix.mul_apply_eq_sum u v a b
    fun l hl ↦ by by_contra h; exact hl (hv l b h), ← Finset.sum_attach (s := V b)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; by_cases ha : a ∈ U l.1; · simp [ha, hfu, hfv]
  simp only [ha, dite_false, map_zero]; change 0 = u.toFun a l.1 * v l.1 b; rw [hu _ _ ha, zero_mul]
theorem aeval_xyEntryPoly (hx : ∀ i j, i ∉ X j → x.toFun i j = 0)
    (hy : ∀ i j, i ∉ Y j → y.toFun i j = 0) (a b : I) :
    MvPolynomial.aeval (pairedSuppEval X Y x y) (xyEntryPoly k X Y a b) = (x * y) a b :=
  aeval_entryPoly_aux k _ X Y x y hx hy Sum.inl Sum.inr (fun _ ↦ rfl) (fun _ ↦ rfl) a b
theorem aeval_yxEntryPoly (hx : ∀ i j, i ∉ X j → x.toFun i j = 0)
    (hy : ∀ i j, i ∉ Y j → y.toFun i j = 0) (a b : I) :
    MvPolynomial.aeval (pairedSuppEval X Y x y) (yxEntryPoly k X Y a b) = (y * x) a b :=
  aeval_entryPoly_aux k _ Y X y x hy hx Sum.inr Sum.inl (fun _ ↦ rfl) (fun _ ↦ rfl) a b
theorem ker_aeval_pairedGLSuppIdeal_iff (hx : ∀ i j, i ∉ X j → x.toFun i j = 0)
    (hy : ∀ i j, i ∉ Y j → y.toFun i j = 0) :
    (∀ f ∈ pairedGLSuppIdeal k X Y, MvPolynomial.aeval (pairedSuppEval X Y x y) f = 0) ↔
      x * y = 1 ∧ y * x = 1 := by
  let ev := MvPolynomial.aeval (R := k) (pairedSuppEval X Y x y)
  change pairedGLSuppIdeal k X Y ≤ RingHom.ker ev.toRingHom ↔ x * y = 1 ∧ y * x = 1
  rw [pairedGLSuppIdeal, Ideal.span_le]
  have hm (u v : ColFiniteMatrix I I R) (P : I → I → MvPolynomial (PairedGLSuppVar X Y) k)
      (hev : ∀ a b, ev (P a b) = (u * v) a b) (hne : ∀ a b, a ≠ b → ev (P a b) = 0)
      (hd : ∀ c, ev (1 - P c c) = 0) : u * v = 1 := ColFiniteMatrix.ext fun a b ↦ by
    by_cases hab : a = b
    · subst hab; exact (sub_eq_zero.mp (by simpa [hev] using hd a)).symm.trans
        (ColFiniteMatrix.one_apply_same a).symm
    · rw [← hev, hne a b hab, ColFiniteMatrix.one_apply_ne hab]
  refine ⟨fun h ↦ ⟨hm x y _ (aeval_xyEntryPoly k X Y hx hy)
      (fun a b hab ↦ h (.inl ⟨a, b, hab, .inl rfl⟩)) (fun c ↦ h (.inr ⟨c, .inl rfl⟩)),
    hm y x _ (aeval_yxEntryPoly k X Y hx hy)
      (fun a b hab ↦ h (.inl ⟨a, b, hab, .inr rfl⟩)) (fun c ↦ h (.inr ⟨c, .inr rfl⟩))⟩,
    fun ⟨hxy, hyx⟩ _ hf ↦ ?_⟩
  rcases hf with ⟨a, b, hab, rfl | rfl⟩ | ⟨c, rfl | rfl⟩
  · simp [RingHom.mem_ker, ev, aeval_xyEntryPoly k X Y hx hy, hxy, ColFiniteMatrix.one_apply_ne hab]
  · simp [RingHom.mem_ker, ev, aeval_yxEntryPoly k X Y hx hy, hyx, ColFiniteMatrix.one_apply_ne hab]
  · simp [RingHom.mem_ker, ev, aeval_xyEntryPoly k X Y hx hy, hxy]
  · simp [RingHom.mem_ker, ev, aeval_yxEntryPoly k X Y hx hy, hyx]
end PolyEval
section GeneralLinear
variable (k : Type u) [CommRing k] (I : Type u)
/-- Subfunctor $\mathrm{GL}_I \subseteq \mathrm{End}_I$ of invertible column-finite matrices. -/
def generalLinearSubfunctor : Subfunctor (endFunctor k I) where
  obj R := { x : ColFiniteMatrix I I R | ∃ y : ColFiniteMatrix I I R, x * y = 1 ∧ y * x = 1 }
  map {_ _} φ (x : ColFiniteMatrix I I _) := by
    rintro ⟨y, hxy, hyx⟩; let Φ := ColFiniteMatrix.mapRingHom I φ.hom.toRingHom
    exact ⟨Φ y, by change Φ x * Φ y = 1; rw [← map_mul, hxy, map_one],
      by change Φ y * Φ x = 1; rw [← map_mul, hyx, map_one]⟩
@[simp, grind =] theorem mem_generalLinearSubfunctor_iff {R : CommAlgCat.{u} k}
    {x : ColFiniteMatrix I I R} : x ∈ (generalLinearSubfunctor k I).obj R ↔
      ∃ y : ColFiniteMatrix I I R, x * y = 1 ∧ y * x = 1 := Iff.rfl
/-- General linear $k$-group functor $\mathrm{GL}_I : R \mapsto \mathrm{End}_I(R)^\times$. -/
noncomputable def generalLinearGroupFunctor : KGroupFunctor k :=
  { obj R := GrpCat.of (ColFiniteMatrix I I R)ˣ,
    map φ := GrpCat.ofHom (Units.map (ColFiniteMatrix.mapRingHom I φ.hom.toRingHom).toMonoidHom),
    map_id _ := GrpCat.hom_ext <| MonoidHom.ext fun _ ↦
      Units.ext <| ColFiniteMatrix.ext fun _ _ ↦ rfl,
    map_comp _ _ := GrpCat.hom_ext <| MonoidHom.ext fun _ ↦
      Units.ext <| ColFiniteMatrix.ext fun _ _ ↦ rfl }
@[simp, grind =] theorem generalLinearGroupFunctor_map_val_apply {R S : CommAlgCat.{u} k}
    (φ : R ⟶ S) (g : (ColFiniteMatrix I I R)ˣ) (i j : I) :
    (((generalLinearGroupFunctor k I).map φ).hom g : (ColFiniteMatrix I I S)ˣ).val i j =
      φ.hom (g.val i j) := rfl
@[simp, grind =] theorem generalLinearGroupFunctor_map_inv_apply {R S : CommAlgCat.{u} k}
    (φ : R ⟶ S) (g : (ColFiniteMatrix I I R)ˣ) (i j : I) :
    (((generalLinearGroupFunctor k I).map φ).hom g : (ColFiniteMatrix I I S)ˣ).inv i j =
      φ.hom (g.inv i j) := rfl
/-- Natural isomorphism between `generalLinearGroupFunctor` and `generalLinearSubfunctor`. -/
noncomputable def generalLinearIsoSubfunctor :
    (generalLinearGroupFunctor k I).toKFunctor ≅ (generalLinearSubfunctor k I).toFunctor :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso ⟨fun (g : (ColFiniteMatrix I I R)ˣ) ↦
    ⟨g.val, g.inv, g.val_inv, g.inv_val⟩, fun x ↦ IsUnit.unit
    ⟨⟨x.1, x.2.choose, x.2.choose_spec.1, x.2.choose_spec.2⟩, rfl⟩,
    fun _ ↦ Units.ext rfl, fun _ ↦ Subtype.ext rfl⟩)
    fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl
/-- Paired inverse matrix subfunctor $\mathcal{G}_I(R) = \{ (x, y) \mid x y = y x = 1 \}$. -/
def pairedGLSubfunctor : Subfunctor (prodKFunctor (endFunctor k I) (endFunctor k I)) where
  obj R := { p : ColFiniteMatrix I I R × ColFiniteMatrix I I R | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 }
  map {_ _} φ (p : ColFiniteMatrix I I _ × ColFiniteMatrix I I _) hp := by
    let Φ := ColFiniteMatrix.mapRingHom I φ.hom.toRingHom
    exact ⟨by change Φ p.1 * Φ p.2 = 1; rw [← map_mul, hp.1, map_one],
      by change Φ p.2 * Φ p.1 = 1; rw [← map_mul, hp.2, map_one]⟩
@[simp, grind =] theorem mem_pairedGLSubfunctor_iff {R : CommAlgCat.{u} k}
    {p : ColFiniteMatrix I I R × ColFiniteMatrix I I R} :
    p ∈ (pairedGLSubfunctor k I).obj R ↔ p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 := Iff.rfl
/-- Underlying $k$-functor $\mathcal{G}_I$ of `pairedGLSubfunctor k I`. -/
abbrev pairedGLFunctor : KFunctor k := (pairedGLSubfunctor k I).toFunctor
/-- Support-bounded subfunctor $\mathcal{G}_{X, Y} \subseteq \mathcal{G}_I$. -/
def pairedGLSuppSubfunctor (X Y : ColSupportBound I I) : Subfunctor (pairedGLFunctor k I) where
  obj R := { p | (∀ i j, i ∉ X j → ColFiniteMatrix.toFun (R := R) p.1.1 i j = 0) ∧
    (∀ i j, i ∉ Y j → ColFiniteMatrix.toFun (R := R) p.1.2 i j = 0) }
  map {_ S} φ p hp :=
    ⟨fun i j h ↦ by change φ.hom (ColFiniteMatrix.toFun p.1.1 i j) = (0 : S); simp [hp.1 i j h],
     fun i j h ↦ by change φ.hom (ColFiniteMatrix.toFun p.1.2 i j) = (0 : S); simp [hp.2 i j h]⟩
/-- Underlying $k$-functor $\mathcal{G}_{X, Y}$ of `pairedGLSuppSubfunctor k I X Y`. -/
abbrev pairedGLSuppFunctor (X Y : ColSupportBound I I) : KFunctor k :=
  (pairedGLSuppSubfunctor k I X Y).toFunctor
@[simp, grind =] theorem mem_pairedGLSuppSubfunctor_iff {X Y : ColSupportBound I I}
    {R : CommAlgCat.{u} k} {p : (pairedGLFunctor k I).obj R} :
    p ∈ (pairedGLSuppSubfunctor k I X Y).obj R ↔
      (∀ i j, i ∉ X j → ColFiniteMatrix.toFun (R := R) p.1.1 i j = 0) ∧
        (∀ i j, i ∉ Y j → ColFiniteMatrix.toFun (R := R) p.1.2 i j = 0) := Iff.rfl
theorem pairedGLSuppSubfunctor_mono {P Q : ColSupportBound I I × ColSupportBound I I} (h : P ⟶ Q) :
    pairedGLSuppSubfunctor k I P.1 P.2 ≤ pairedGLSuppSubfunctor k I Q.1 Q.2 := fun _ _ hp ↦
  ⟨fun i j hij ↦ hp.1 i j (hij ∘ fun h' ↦ leOfHom h.1 j h'),
   fun i j hij ↦ hp.2 i j (hij ∘ fun h' ↦ leOfHom h.2 j h')⟩
/-- Natural isomorphism $\mathcal{V}(\mathfrak{a}) \cong \mathcal{G}_{X, Y}$. -/
noncomputable def zeroLocusIsoPairedGLSupp (X Y : ColSupportBound I I) :
    (zeroLocusSubfunctor (CommAlgCat.of k (MvPolynomial (PairedGLSuppVar X Y) k))
      (pairedGLSuppIdeal k X Y)).toFunctor ≅ pairedGLSuppFunctor k I X Y :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso ⟨fun φ ↦
    let xm := (matSuppEquivVars (R := R) X).symm fun p ↦ φ.1.hom (.X (.inl p))
    let ym := (matSuppEquivVars (R := R) Y).symm fun q ↦ φ.1.hom (.X (.inr q))
    have hev : φ.1.hom = MvPolynomial.aeval (pairedSuppEval X Y xm.1 ym.1) :=
      MvPolynomial.algHom_ext fun v ↦ by rcases v with p | q <;> simp [pairedSuppEval, xm, ym]
    ⟨⟨(xm.1, ym.1), (ker_aeval_pairedGLSuppIdeal_iff k X Y xm.2 ym.2).mp fun f hf ↦ by
      rw [← hev]; exact φ.2 hf⟩, xm.2, ym.2⟩,
    fun p ↦ ⟨CommAlgCat.ofHom (MvPolynomial.aeval (pairedSuppEval (R := R) X Y p.1.1.1 p.1.1.2)),
      (ker_aeval_pairedGLSuppIdeal_iff k X Y (x := p.1.1.1) (y := p.1.1.2) p.2.1 p.2.2).mpr p.1.2⟩,
    fun _ ↦ Subtype.ext <| CommAlgCat.hom_ext <| MvPolynomial.algHom_ext fun v ↦ by
      rcases v with p | q <;> simp [pairedSuppEval],
    fun p ↦ by
      have hx : ((matSuppEquivVars (R := R) X).symm fun q ↦ MvPolynomial.aeval (R := k)
          (pairedSuppEval (R := R) X Y p.1.1.1 p.1.1.2) (.X (.inl q))) = ⟨p.1.1.1, p.2.1⟩ :=
        (matSuppEquivVars (R := R) X).injective <| funext fun _ ↦ by
          rw [Equiv.apply_symm_apply, MvPolynomial.aeval_X (R := k)]; rfl
      have hy : ((matSuppEquivVars (R := R) Y).symm fun q ↦ MvPolynomial.aeval (R := k)
          (pairedSuppEval (R := R) X Y p.1.1.1 p.1.1.2) (.X (.inr q))) = ⟨p.1.1.2, p.2.2⟩ :=
        (matSuppEquivVars (R := R) Y).injective <| funext fun _ ↦ by
          rw [Equiv.apply_symm_apply, MvPolynomial.aeval_X (R := k)]; rfl
      exact Subtype.ext <| Subtype.ext <| Prod.ext
        (congrArg Subtype.val hx) (congrArg Subtype.val hy)⟩)
    (fun {_ _} ψ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext <| Subtype.ext <| Prod.ext
      (map_matSuppEquivVars_symm X (fun p ↦ φ.1.hom (.X (.inl p))) ψ.hom ψ.hom.map_zero).symm
      (map_matSuppEquivVars_symm Y (fun q ↦ φ.1.hom (.X (.inr q))) ψ.hom ψ.hom.map_zero).symm)
/-- Coordinate-ring natural isomorphism $h^{k[x, y] / \mathfrak{a}} \cong \mathcal{G}_{X, Y}$. -/
noncomputable def coyonedaAlgIsoPairedGLSupp (X Y : ColSupportBound I I) :
    coyonedaAlg (pairedGLSuppCoordAlg k I X Y) ≅ pairedGLSuppFunctor k I X Y :=
  coyonedaAlgQuotientIsoZeroLocusSubfunctor
      (CommAlgCat.of k (MvPolynomial (PairedGLSuppVar X Y) k)) (pairedGLSuppIdeal k X Y) ≪≫
    zeroLocusIsoPairedGLSupp k I X Y
theorem isAffineRepresentable_pairedGLSuppFunctor (X Y : ColSupportBound I I) :
    IsAffineRepresentable (pairedGLSuppFunctor k I X Y) :=
  ⟨pairedGLSuppCoordAlg k I X Y, ⟨coyonedaAlgIsoPairedGLSupp k I X Y⟩⟩
/-- Filtered diagram $(X, Y) \mapsto \mathcal{G}_{X, Y}$ over $C_{I, I} \times C_{I, I}$. -/
def pairedGLSuppDiagram : (ColSupportBound I I × ColSupportBound I I) ⥤ KFunctor k :=
  subfunctorDiagram (Function.uncurry (pairedGLSuppSubfunctor k I))
    (pairedGLSuppSubfunctor_mono k I)
/-- Colimit cocone $(\mathcal{G}_I, \eta)$ over `pairedGLSuppDiagram k I`. -/
def pairedGLSuppCocone : Cocone (pairedGLSuppDiagram k I) :=
  subfunctorCocone (Function.uncurry (pairedGLSuppSubfunctor k I))
    (pairedGLSuppSubfunctor_mono k I)
/-- $\mathcal{G}_I$ is the filtered colimit of $\mathcal{G}_{X, Y}$. -/
noncomputable def isColimitPairedGLFunctor : IsColimit (pairedGLSuppCocone k I) :=
  isColimitSubfunctorCocone (Function.uncurry (pairedGLSuppSubfunctor k I))
    (pairedGLSuppSubfunctor_mono k I) fun R p ↦
      let xm : ColFiniteMatrix I I R := p.1.1; let ym : ColFiniteMatrix I I R := p.1.2
      ⟨(fun j ↦ (xm.col j).support, fun j ↦ (ym.col j).support),
        fun _ _ ↦ xm.apply_eq_zero_of_notMem_col_support,
        fun _ _ ↦ ym.apply_eq_zero_of_notMem_col_support⟩
/-- **Proposition**:
$\mathcal{G}_I$ is an ind-affine ind-scheme (`AG_Paper.tex`, line 1792). -/
theorem isIndAffineIndScheme_pairedGLFunctor : IsIndAffineIndScheme (pairedGLFunctor k I) :=
  ⟨_, inferInstance, inferInstance, pairedGLSuppDiagram k I, pairedGLSuppCocone k I,
    fun P ↦ isAffineRepresentable_pairedGLSuppFunctor k I P.1 P.2,
    ⟨isColimitPairedGLFunctor k I⟩, ⟨Iso.refl _⟩⟩
/-- **Proposition** (`AG_Paper.tex`, line 1812): $\mathcal{G}_{X, Y}$ closed in $\mathcal{G}_I$. -/
theorem isClosedSubfunctor_pairedGLSuppSubfunctor (X Y : ColSupportBound I I) :
    IsClosedSubfunctor (pairedGLSuppSubfunctor k I X Y) := by
  let η : ({ p : I × I // p.1 ∉ X p.2 } ⊕ { q : I × I // q.1 ∉ Y q.2 }) →
      (pairedGLFunctor k I ⟶ affineLine k) := Sum.elim
    (fun p ↦ { app R := ↾fun s ↦ (ColFiniteMatrix.toFun (R := R) s.1.1 p.1.1 p.1.2 : R) })
    (fun q ↦ { app R := ↾fun s ↦ (ColFiniteMatrix.toFun (R := R) s.1.2 q.1.1 q.1.2 : R) })
  have heq : vanishingSubfunctor η = pairedGLSuppSubfunctor k I X Y :=
    Subfunctor.ext <| funext fun _ ↦ Set.ext fun _ ↦ by
      rw [mem_vanishingSubfunctor_iff, mem_pairedGLSuppSubfunctor_iff]
      exact ⟨fun h ↦ ⟨fun i j hij ↦ h (.inl ⟨(i, j), hij⟩), fun i j hij ↦ h (.inr ⟨(i, j), hij⟩)⟩,
        fun ⟨hx, hy⟩ u ↦ by rcases u with u | v; exacts [hx _ _ u.2, hy _ _ v.2]⟩
  exact heq ▸ isClosedSubfunctor_vanishingSubfunctor η
/-- **Proposition**: natural
isomorphism $\mathcal{G}_I \cong \mathrm{GL}_I$ (`AG_Paper.tex`, line 1826). -/
noncomputable def pairedGLIsoGeneralLinear :
    pairedGLFunctor k I ≅ (generalLinearGroupFunctor k I).toKFunctor :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso ⟨fun p ↦ (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ :
    (ColFiniteMatrix I I R)ˣ), fun (g : (ColFiniteMatrix I I R)ˣ) ↦
    ⟨(g.val, g.inv), g.val_inv, g.inv_val⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Units.ext rfl⟩)
    fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      Units.ext <| ColFiniteMatrix.ext fun _ _ ↦ rfl
theorem pairedGLIsoGeneralLinear_hom_val (R : CommAlgCat.{u} k) (p : (pairedGLFunctor k I).obj R) :
    ((pairedGLIsoGeneralLinear k I).hom.app R p : (ColFiniteMatrix I I R)ˣ).val = p.1.1 := rfl
theorem pairedGLIsoGeneralLinear_hom_inv (R : CommAlgCat.{u} k) (p : (pairedGLFunctor k I).obj R) :
    ((pairedGLIsoGeneralLinear k I).hom.app R p : (ColFiniteMatrix I I R)ˣ).inv = p.1.2 := rfl
theorem pairedGLIsoGeneralLinear_inv_fst (R : CommAlgCat.{u} k) (g : (ColFiniteMatrix I I R)ˣ) :
    ((pairedGLIsoGeneralLinear k I).inv.app R g).1.1 = g.val := rfl
theorem pairedGLIsoGeneralLinear_inv_snd (R : CommAlgCat.{u} k) (g : (ColFiniteMatrix I I R)ˣ) :
    ((pairedGLIsoGeneralLinear k I).inv.app R g).1.2 = g.inv := rfl
/-- Support-bounded general linear subfunctor $\mathrm{GL}_{X, Y} \subseteq \mathrm{GL}_I$. -/
noncomputable def glSuppSubfunctor (X Y : ColSupportBound I I) :
    Subfunctor (generalLinearGroupFunctor k I).toKFunctor where
  obj R := { g : (ColFiniteMatrix I I R)ˣ |
    (∀ i j, i ∉ X j → g.val i j = 0) ∧ (∀ i j, i ∉ Y j → g.inv i j = 0) }
  map {_ _} φ (g : (ColFiniteMatrix I I _)ˣ) hg :=
    ⟨fun i j hij ↦ by change φ.hom (g.val i j) = 0; rw [hg.1 i j hij, map_zero],
     fun i j hij ↦ by change φ.hom (g.inv i j) = 0; rw [hg.2 i j hij, map_zero]⟩
/-- Underlying $k$-functor $\mathrm{GL}_{X, Y}$ of `glSuppSubfunctor k I X Y`. -/
noncomputable abbrev glSuppFunctor (X Y : ColSupportBound I I) : KFunctor k :=
  (glSuppSubfunctor k I X Y).toFunctor
@[simp, grind =] theorem mem_glSuppSubfunctor_iff {X Y : ColSupportBound I I} {R : CommAlgCat.{u} k}
    {g : (ColFiniteMatrix I I R)ˣ} : g ∈ (glSuppSubfunctor k I X Y).obj R ↔
      (∀ i j, i ∉ X j → g.val i j = 0) ∧ (∀ i j, i ∉ Y j → g.inv i j = 0) := Iff.rfl
theorem glSuppSubfunctor_mono {P Q : ColSupportBound I I × ColSupportBound I I} (h : P ⟶ Q) :
    glSuppSubfunctor k I P.1 P.2 ≤ glSuppSubfunctor k I Q.1 Q.2 := fun _ _ hg ↦
  ⟨fun i j hij ↦ hg.1 i j (hij ∘ fun h' ↦ leOfHom h.1 j h'),
   fun i j hij ↦ hg.2 i j (hij ∘ fun h' ↦ leOfHom h.2 j h')⟩
theorem permMatrix_mem_glSuppSubfunctor (R : CommAlgCat.{u} k) (σ : Equiv.Perm I) :
    ColFiniteMatrix.permMatrix (R := R) σ ∈
      (glSuppSubfunctor k I (fun j ↦ {σ j}) (fun j ↦ {σ⁻¹ j})).obj R := by
  classical exact ⟨fun _ _ _ ↦ by simp_all, fun _ _ _ ↦ by simp_all⟩
@[simp, grind =] theorem preimage_pairedGLSuppSubfunctor_inv (X Y : ColSupportBound I I) :
    (pairedGLSuppSubfunctor k I X Y).preimage (pairedGLIsoGeneralLinear k I).inv =
      glSuppSubfunctor k I X Y := Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ Iff.rfl)
@[simp] theorem image_pairedGLSuppSubfunctor_hom (X Y : ColSupportBound I I) :
    (pairedGLSuppSubfunctor k I X Y).image (pairedGLIsoGeneralLinear k I).hom =
      glSuppSubfunctor k I X Y :=
  Subfunctor.ext <| funext fun R ↦ Set.ext fun (g : (ColFiniteMatrix I I R)ˣ) ↦
    ⟨by rintro ⟨_, hp, rfl⟩; exact hp,
     fun hg ↦ ⟨(pairedGLIsoGeneralLinear k I).inv.app R g, hg, Units.ext rfl⟩⟩
/-- Natural isomorphism $\mathcal{G}_{X, Y} \cong \mathrm{GL}_{X, Y}$. -/
noncomputable def pairedGLSuppIsoGLSupp (X Y : ColSupportBound I I) :
    pairedGLSuppFunctor k I X Y ≅ glSuppFunctor k I X Y :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso ⟨fun p ↦ ⟨(pairedGLIsoGeneralLinear k I).hom.app R p.1,
    p.2⟩, fun g ↦ ⟨(pairedGLIsoGeneralLinear k I).inv.app R g.1, g.2⟩,
    fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext (Units.ext rfl)⟩) fun {_ _} _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦
      Subtype.ext <| Units.ext <| ColFiniteMatrix.ext fun _ _ ↦ rfl
/-- Coordinate-ring natural isomorphism $h^{k[x, y] / \mathfrak{a}} \cong \mathrm{GL}_{X, Y}$. -/
noncomputable def coyonedaAlgIsoGLSupp (X Y : ColSupportBound I I) :
    coyonedaAlg (pairedGLSuppCoordAlg k I X Y) ≅ glSuppFunctor k I X Y :=
  coyonedaAlgIsoPairedGLSupp k I X Y ≪≫ pairedGLSuppIsoGLSupp k I X Y
theorem coyonedaAlgIsoGLSupp_inv_mk_apply (X Y : ColSupportBound I I) (R : CommAlgCat.{u} k)
    (g : (glSuppFunctor k I X Y).obj R) (f : MvPolynomial (PairedGLSuppVar X Y) k) :
    ((coyonedaAlgIsoGLSupp k I X Y).inv.app R g).hom
        (Ideal.Quotient.mk (pairedGLSuppIdeal k X Y) f) =
      MvPolynomial.aeval (pairedSuppEval X Y (g.1 : (ColFiniteMatrix I I R)ˣ).val
        (g.1 : (ColFiniteMatrix I I R)ˣ).inv) f := by
  let ψ : pairedGLSuppCoordAlg k I X Y ⟶ R := (coyonedaAlgIsoGLSupp k I X Y).inv.app R g
  let qmk := Ideal.Quotient.mk (pairedGLSuppIdeal k X Y)
  have h0 : ((coyonedaAlgIsoGLSupp k I X Y).hom.app R ψ).1 = g.1 := congrArg Subtype.val <|
    congrFun (congrArg (fun η : glSuppFunctor k I X Y ⟶ glSuppFunctor k I X Y ↦ ⇑(η.app R))
      (coyonedaAlgIsoGLSupp k I X Y).inv_hom_id) g
  have hcomp : ψ.hom.comp (Ideal.Quotient.mkₐ k (pairedGLSuppIdeal k X Y)) = MvPolynomial.aeval
      (R := k) (pairedSuppEval (R := R) X Y (g.1 : (ColFiniteMatrix I I R)ˣ).val
        (g.1 : (ColFiniteMatrix I I R)ˣ).inv) := MvPolynomial.algHom_ext fun v ↦ by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X (R := k)]
    rcases v with p | q
    · let fx : ColSupportIdx X → R := fun p' ↦ ψ.hom (qmk (.X (.inl p')))
      have hp : fx p = ((coyonedaAlgIsoGLSupp k I X Y).hom.app R ψ).1.val p.1.1 p.1.2 := by
        change fx p = ((matSuppEquivVars (R := R) X).symm fx).1 p.1.1 p.1.2
        exact (matSuppEquivVars_symm_apply_mem (R := R) X fx p).symm
      exact hp.trans (congrArg (fun m : (ColFiniteMatrix I I R)ˣ ↦ m.val p.1.1 p.1.2) h0)
    · let fy : ColSupportIdx Y → R := fun q' ↦ ψ.hom (qmk (.X (.inr q')))
      have hq : fy q = ((coyonedaAlgIsoGLSupp k I X Y).hom.app R ψ).1.inv q.1.1 q.1.2 := by
        change fy q = ((matSuppEquivVars (R := R) Y).symm fy).1 q.1.1 q.1.2
        exact (matSuppEquivVars_symm_apply_mem (R := R) Y fy q).symm
      exact hq.trans (congrArg (fun m : (ColFiniteMatrix I I R)ˣ ↦ m.inv q.1.1 q.1.2) h0)
  exact AlgHom.congr_fun hcomp f
theorem isAffineRepresentable_glSuppFunctor (X Y : ColSupportBound I I) :
    IsAffineRepresentable (glSuppFunctor k I X Y) :=
  ⟨pairedGLSuppCoordAlg k I X Y, ⟨coyonedaAlgIsoGLSupp k I X Y⟩⟩
theorem isClosedSubfunctor_glSuppSubfunctor (X Y : ColSupportBound I I) :
    IsClosedSubfunctor (glSuppSubfunctor k I X Y) :=
  preimage_pairedGLSuppSubfunctor_inv k I X Y ▸
    (isClosedSubfunctor_pairedGLSuppSubfunctor k I X Y).preimage (pairedGLIsoGeneralLinear k I).inv
/-- Filtered diagram $(X, Y) \mapsto \mathrm{GL}_{X, Y}$ over $C_{I, I} \times C_{I, I}$. -/
noncomputable def glSuppDiagram : (ColSupportBound I I × ColSupportBound I I) ⥤ KFunctor k :=
  subfunctorDiagram (Function.uncurry (glSuppSubfunctor k I)) (glSuppSubfunctor_mono k I)
/-- Colimit cocone $(\mathrm{GL}_I, \eta)$ over `glSuppDiagram k I`. -/
noncomputable def glSuppCocone : Cocone (glSuppDiagram k I) :=
  subfunctorCocone (Function.uncurry (glSuppSubfunctor k I)) (glSuppSubfunctor_mono k I)
/-- **Corollary (`AG_Paper.tex`, line 1836, part 1)**: $\mathrm{GL}_I$ as filtered colimit. -/
noncomputable def isColimitGLSuppCocone : IsColimit (glSuppCocone k I) :=
  isColimitSubfunctorCocone (Function.uncurry (glSuppSubfunctor k I)) (glSuppSubfunctor_mono k I)
    fun R (g : (ColFiniteMatrix I I R)ˣ) ↦
      ⟨(fun j ↦ (g.val.col j).support, fun j ↦ (g.inv.col j).support),
        fun _ _ ↦ g.val.apply_eq_zero_of_notMem_col_support,
        fun _ _ ↦ g.inv.apply_eq_zero_of_notMem_col_support⟩
/-- **Corollary (`AG_Paper.tex`, line 1836, part 2)**: $\mathrm{GL}_I$ is ind-affine. -/
theorem isIndAffineIndScheme_generalLinearGroupFunctor :
    IsIndAffineIndScheme (generalLinearGroupFunctor k I).toKFunctor :=
  ⟨_, inferInstance, inferInstance, glSuppDiagram k I, glSuppCocone k I,
    fun P ↦ isAffineRepresentable_glSuppFunctor k I P.1 P.2,
    ⟨isColimitGLSuppCocone k I⟩, ⟨Iso.refl _⟩⟩
theorem isIndScheme_generalLinearGroupFunctor :
    IsIndScheme (generalLinearGroupFunctor k I).toKFunctor :=
  (isIndAffineIndScheme_generalLinearGroupFunctor k I).isIndScheme
/-- **Corollary (`AG_Paper.tex`, line 1836, part 3)**: $\mathrm{GL}_I$ is an fppf sheaf. -/
theorem isFppfSheaf_generalLinearGroupFunctor :
    IsFppfSheaf (generalLinearGroupFunctor k I).toKFunctor :=
  (isIndAffineIndScheme_generalLinearGroupFunctor k I).isFppfSheaf
end GeneralLinear
end AlgebraicGeometry
end Papers.arxiv_2112_00327
