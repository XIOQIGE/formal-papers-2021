module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Papers.arxiv_2107_08081.RootSpaces

/-!
# Indefinite Orthogonal Pairs $(\mathfrak{so}(p, q), \mathfrak{so}(p) \times \mathfrak{so}(q))$

This file formalizes the general indefinite orthogonal symmetric pair
$(\mathfrak{so}(p, q), \mathfrak{so}(p) \times \mathfrak{so}(q))$ ($q \le p$) from §2.3.3 and its
maximal-rank classification (§2.4, lines 1074–1076) of Mustapha Raïs, *Discriminants et sommes de
carrés* (`arXiv:2107.08081v1`). All proofs use only standard Lean axioms.

## Main declarations

* `card_lt_pairs`, `finrank_so`: dimension $\dim_{\mathbb{R}} \mathfrak{so}(p) = p(p - 1)/2$ of
  Mathlib's `LieAlgebra.Orthogonal.so (Fin p) ℝ`.
* `indefiniteDiagonal_eq_fromBlocks`, `mem_soPQ_iff`, `SoPQ`, `soPQPair`,
  `mem_soPQ_fromBlocks_iff`, `mem_soPQ_kSub_iff`, `mem_soPQ_p_iff`, `soPQKEquiv`, `soPQPEquiv`,
  `inner_soPQPEquiv`, `finrank_soPQ_kSub_and_p`: real Lie algebra $\mathfrak{so}(p, q)$ (backed
  by `LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ`) of matrices preserving
  $\xi_1^2 + \cdots + \xi_p^2 - \xi_{p+1}^2 - \cdots - \xi_{p+q}^2$ under the inner product
  $\langle X, Y \rangle = \frac{1}{2}\mathrm{Tr}(X^T Y)$ and Cartan involution
  $\theta(X) = -X^T$, with $\mathfrak{k} \simeq \mathfrak{so}(p) \times \mathfrak{so}(q)$ and
  $\mathfrak{p} \simeq M_{p, q}(\mathbb{R})$.
* `soPQDiagB`, `soPQDiagMap`, `soPQCartan`, `finrank_soPQCartan`, `isCartanSubspace_soPQCartan`:
  §2.3.3 rectangular-diagonal Cartan subspace $\mathfrak{a}$ of rank $q = \min(p, q)$ ($q \le p$).
* `soPQCentralizerK_eq_bot_iff`: §2.4 maximal-rank classification (`main.tex:1074-1076`) proving
  that $(\mathfrak{so}(p, q), \mathfrak{so}(p) \times \mathfrak{so}(q))$ ($q \le p$) has maximal
  rank ($\mathfrak{m} = 0$) if and only if $p - q \le 1$ ($q = p$ or $p = q + 1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08081

open Module
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### Dimension of real skew-symmetric matrices $\mathfrak{so}(p)$ -/

/-- Cardinality of strict upper-triangular pairs `{(i, j) : Fin p × Fin p | i < j}` is
`p * (p - 1) / 2`. -/
theorem card_lt_pairs (p : ℕ) :
    (((Finset.univ ×ˢ Finset.univ) : Finset (Fin p × Fin p)).filter
      (fun q ↦ q.1 < q.2)).card = p * (p - 1) / 2 := by
  set S := ((Finset.univ ×ˢ Finset.univ) : Finset (Fin p × Fin p)).filter (fun q ↦ q.1 < q.2)
  let T := ((Finset.univ ×ˢ Finset.univ) : Finset (Fin p × Fin p)).filter (fun q ↦ q.2 < q.1)
  let D := ((Finset.univ ×ˢ Finset.univ) : Finset (Fin p × Fin p)).filter (fun q ↦ q.1 = q.2)
  have hunion : (S ∪ T) ∪ D = Finset.univ ×ˢ Finset.univ := by
    ext ⟨i, j⟩; simp only [S, T, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, iff_true]; rcases lt_trichotomy i j with h | h | h <;> tauto
  have hdisjST : Disjoint S T := Finset.disjoint_left.mpr fun q h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisjD : Disjoint (S ∪ T) D := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    rcases Finset.mem_union.mp h1 with hS | hT
    · exact (Finset.mem_filter.mp hS).2.ne (Finset.mem_filter.mp h2).2
    · exact (Finset.mem_filter.mp hT).2.ne (Finset.mem_filter.mp h2).2.symm
  have hT_eq : T = S.image Prod.swap := by
    ext ⟨i, j⟩; simp only [T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.exists]
    exact ⟨fun h ↦ ⟨j, i, h, rfl⟩, fun ⟨_, _, hab, heq⟩ ↦ by cases heq; exact hab⟩
  have hD_eq : D = Finset.univ.image (fun i : Fin p ↦ (i, i)) := by
    ext ⟨i, j⟩; simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_image]; exact ⟨fun h ↦ ⟨i, by rw [h]⟩, fun ⟨_, ha⟩ ↦ by cases ha; rfl⟩
  have hc_tot : ((S ∪ T) ∪ D).card = p * p := by
    rw [hunion, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisjD, Finset.card_union_of_disjoint hdisjST, hT_eq,
    Finset.card_image_of_injective S Prod.swap_injective, hD_eq,
    Finset.card_image_of_injective _ (fun i j h ↦ (Prod.mk.inj h).1), Finset.card_univ,
    Fintype.card_fin] at hc_tot
  have := Nat.mul_sub_left_distrib p p 1; have := Nat.le_mul_self p; omega

/-- Dimension of Mathlib's real orthogonal Lie algebra `LieAlgebra.Orthogonal.so (Fin p) ℝ`:
`dim_ℝ so(p) = p * (p - 1) / 2`. -/
theorem finrank_so (p : ℕ) :
    Module.finrank ℝ (LieAlgebra.Orthogonal.so (Fin p) ℝ) = p * (p - 1) / 2 := by
  set S := ((Finset.univ ×ˢ Finset.univ) : Finset (Fin p × Fin p)).filter (fun q ↦ q.1 < q.2)
  let e : (↥S → ℝ) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin p) ℝ :=
    { toFun := fun f ↦ ⟨Matrix.of fun i j ↦
        if h : i < j then f ⟨(i, j), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, h⟩⟩
        else if h' : j < i then -f ⟨(j, i), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩, h'⟩⟩
        else 0, by
        rw [LieAlgebra.Orthogonal.mem_so]
        apply Matrix.ext; intro i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
        by_cases h1 : j < i
        · simp [h1, lt_asymm h1]
        · by_cases h2 : i < j <;> simp [h1, h2]⟩
      invFun := fun A q ↦ A.1 q.1.1 q.1.2
      left_inv := fun f ↦ funext fun ⟨⟨i, j⟩, hq⟩ ↦ by simp [(Finset.mem_filter.mp hq).2]
      right_inv := fun A ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        have hA : A.1ᵀ = -A.1 := (LieAlgebra.Orthogonal.mem_so (Fin p) ℝ A.1).mp A.2
        simp only [Matrix.of_apply]
        by_cases h1 : i < j
        · simp [h1]
        · by_cases h2 : j < i
          · simp only [h1, ↓reduceDIte, h2]
            simpa [Matrix.transpose_apply, Matrix.neg_apply] using
              (congrFun (congrFun hA j) i).symm
          · simp only [h1, h2, ↓reduceDIte]
            cases le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            have hskew := congrFun (congrFun hA i) i
            simp only [Matrix.transpose_apply, Matrix.neg_apply] at hskew; linarith
      map_add' := fun f g ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        simp only [AddMemClass.coe_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c f ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        simp only [SetLike.val_smul, RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe, card_lt_pairs]

/-! ### §2.3.3 The Lie algebra $\mathfrak{so}(p, q)$ and symmetric pair -/

/-- Block-matrix form `I_{p, q} = fromBlocks 1 0 0 (-1)` of Mathlib's
`LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin q) ℝ` (`main.tex:905-908`). -/
theorem indefiniteDiagonal_eq_fromBlocks (p q : ℕ) :
    LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin q) ℝ =
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (-1) := by
  ext r s
  rcases r with i | j <;> rcases s with i' | j' <;>
    simp [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.fromBlocks]
  by_cases h : j = j' <;> simp [h]

private lemma indefiniteDiagonal_mul_self (p q : ℕ) :
    LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin q) ℝ *
      LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin q) ℝ = 1 := by
  rw [indefiniteDiagonal_eq_fromBlocks, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private lemma fromBlocks_sub {m n α : Type*} [AddCommGroup α]
    (A₁ A₂ : Matrix m m α) (B₁ B₂ : Matrix m n α)
    (C₁ C₂ : Matrix n m α) (D₁ D₂ : Matrix n n α) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  simp [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]

private lemma trace_fromBlocks {m n α : Type*} [Fintype m] [Fintype n] [AddCommMonoid α]
    (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α) (D : Matrix n n α) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Infinitesimal invariance characterization of `LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ`:
`A ∈ so(p, q)` iff `Aᵀ * I_{p, q} + I_{p, q} * A = 0` (`main.tex:901-917`). -/
theorem mem_soPQ_iff {p q : ℕ} (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
    A ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ ↔
      Aᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin q) ℝ +
        LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin q) ℝ * A = 0 := by
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
    Matrix.mul_neg, eq_neg_iff_add_eq_zero]

/-- §2.3.3 (`main.tex:910-917`): block characterization `fromBlocks A B C D ∈ so(p, q)` iff
`Aᵀ = -A`, `C = Bᵀ`, and `Dᵀ = -D`. -/
theorem mem_soPQ_fromBlocks_iff {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (C : Matrix (Fin q) (Fin p) ℝ)
    (D : Matrix (Fin q) (Fin q) ℝ) :
    Matrix.fromBlocks A B C D ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ ↔
      Aᵀ = -A ∧ C = Bᵀ ∧ Dᵀ = -D := by
  rw [mem_soPQ_iff, indefiniteDiagonal_eq_fromBlocks]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_one,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero,
    zero_add, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hA, hBC, _, hD⟩
    refine ⟨eq_neg_of_add_eq_zero_left hA, ?_, ?_⟩
    · have h2 : B = Cᵀ := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hBC)
      rw [h2, Matrix.transpose_transpose]
    · exact neg_inj.mp (by simpa [sub_eq_add_neg] using eq_neg_of_add_eq_zero_left hD)
  · rintro ⟨hA, rfl, hD⟩; simp [hA, hD]

/-- The real Lie algebra `so(p, q) = LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ` equipped with
the inner product `⟪X, Y⟫_ℝ = (1/2) Tr(Xᵀ Y)` (`main.tex:901-917`). -/
@[expose]
def SoPQ (p q : ℕ) : Type := LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ

namespace SoPQ

variable {p q : ℕ}

instance instAddCommGroup : AddCommGroup (SoPQ p q) :=
  inferInstanceAs (AddCommGroup (LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ))

instance instModuleReal : Module ℝ (SoPQ p q) :=
  inferInstanceAs (Module ℝ (LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ))

instance instFiniteDimensional : FiniteDimensional ℝ (SoPQ p q) :=
  inferInstanceAs (FiniteDimensional ℝ (LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ))

instance instLieRing : LieRing (SoPQ p q) :=
  inferInstanceAs (LieRing (LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ))

instance instLieAlgebra : LieAlgebra ℝ (SoPQ p q) :=
  inferInstanceAs (LieAlgebra ℝ (LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ))

/-- Underlying `(p + q) × (p + q)` block matrix of an element of `SoPQ p q`. -/
def mat (X : SoPQ p q) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  (X : LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ).1

@[ext]
theorem ext {X Y : SoPQ p q} (h : X.mat = Y.mat) : X = Y :=
  Subtype.ext h

/-- Membership of `X.mat` in `LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ`. -/
theorem mem_so' (X : SoPQ p q) :
    X.mat ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ :=
  (X : LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ).2

/-- Infinitesimal invariance `X.matᵀ * I_{p, q} + I_{p, q} * X.mat = 0`. -/
theorem mem_soPQ (X : SoPQ p q) :
    X.matᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin q) ℝ +
      LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin q) ℝ * X.mat = 0 :=
  (mem_soPQ_iff X.mat).mp X.mem_so'

/-- Construct an element of `SoPQ p q` from a matrix in
`LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ`. -/
def mk (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (h : A ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ) : SoPQ p q :=
  ⟨A, h⟩

@[simp]
theorem mat_mk (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (h : A ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ) :
    (mk A h).mat = A := by rfl

@[simp]
theorem mat_subtype_mk (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (h : A ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ) :
    SoPQ.mat (⟨A, h⟩ : SoPQ p q) = A := by rfl

@[simp] theorem mat_zero : (0 : SoPQ p q).mat = 0 := by rfl
@[simp] theorem mat_add (X Y : SoPQ p q) : (X + Y).mat = X.mat + Y.mat := by rfl
@[simp] theorem mat_neg (X : SoPQ p q) : (-X).mat = -X.mat := by rfl
@[simp] theorem mat_sub (X Y : SoPQ p q) : (X - Y).mat = X.mat - Y.mat := by rfl
@[simp] theorem mat_smul (c : ℝ) (X : SoPQ p q) : (c • X).mat = c • X.mat := by rfl
@[simp] theorem mat_lie (X Y : SoPQ p q) : ⁅X, Y⁆.mat = X.mat * Y.mat - Y.mat * X.mat := by rfl

theorem neg_transpose_mem (X : SoPQ p q) :
    -X.matᵀ ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ := by
  rw [mem_soPQ_iff]
  let J := LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin q) ℝ
  have h1 : J * X.matᵀ + X.mat * J = 0 := by
    calc J * X.matᵀ + X.mat * J
        = J * X.matᵀ * (J * J) + (J * J) * X.mat * J := by
          rw [indefiniteDiagonal_mul_self, Matrix.mul_one, Matrix.one_mul]
      _ = J * (X.matᵀ * J + J * X.mat) * J := by noncomm_ring
      _ = 0 := by rw [X.mem_soPQ, Matrix.mul_zero, Matrix.zero_mul]
  rw [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg,
    ← neg_add, add_comm, h1, neg_zero]

noncomputable instance instInnerProductCore : InnerProductSpace.Core ℝ (SoPQ p q) where
  inner X Y := (1 / 2 : ℝ) * Matrix.trace (X.matᵀ * Y.mat)
  conj_inner_symm X Y := by
    simp only [starRingEnd_apply, star_trivial]
    rw [← Matrix.trace_transpose (Y.matᵀ * X.mat), Matrix.transpose_mul, Matrix.transpose_transpose]
  re_inner_nonneg X := by
    simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
  add_left X Y Z := by
    rw [mat_add, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, mul_add]
  smul_left X Y c := by
    rw [mat_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      starRingEnd_apply, star_trivial]; ring
  definite X hX := by
    change (1 / 2 : ℝ) * Matrix.trace (X.matᵀ * X.mat) = 0 at hX
    have htr : Matrix.trace (X.matᵀ * X.mat) = 0 := by linarith
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at htr
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (X.mat i j)).mp htr
    apply SoPQ.ext; rw [mat_zero]; apply Matrix.ext; intro i j; rw [Matrix.zero_apply]
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_self_nonneg (X.mat k j)).mp (hall j (Finset.mem_univ j)) i (Finset.mem_univ i))

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SoPQ p q) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (SoPQ p q) :=
  InnerProductSpace.ofCore _

noncomputable instance instNormedLieRing : TauCeti.NormedLieRing (SoPQ p q) where
noncomputable instance instNormedLieAlgebra : TauCeti.NormedLieAlgebra ℝ (SoPQ p q) where
noncomputable instance instInnerProductLieAlgebra :
    LieAlgebra.InnerProductLieAlgebra ℝ (SoPQ p q) where

theorem inner_def (X Y : SoPQ p q) :
    ⟪X, Y⟫_ℝ = (1 / 2 : ℝ) * Matrix.trace (X.matᵀ * Y.mat) := by rfl

end SoPQ

/-- Cartan involution `θ(X) = -Xᵀ` on `so(p, q)` (`main.tex:918-933`). -/
def soPQTheta (p q : ℕ) : SoPQ p q ≃ₗ⁅ℝ⁆ SoPQ p q where
  toFun X := SoPQ.mk (-X.matᵀ) X.neg_transpose_mem
  invFun X := SoPQ.mk (-X.matᵀ) X.neg_transpose_mem
  left_inv X := SoPQ.ext (by simp)
  right_inv X := SoPQ.ext (by simp)
  map_add' X Y := SoPQ.ext (by
    rw [SoPQ.mat_mk, SoPQ.mat_add, SoPQ.mat_add, SoPQ.mat_mk, SoPQ.mat_mk,
      Matrix.transpose_add, neg_add])
  map_smul' c X := SoPQ.ext (by
    rw [SoPQ.mat_mk, SoPQ.mat_smul, SoPQ.mat_smul, SoPQ.mat_mk,
      Matrix.transpose_smul, smul_neg, RingHom.id_apply])
  map_lie' {X Y} := SoPQ.ext (by
    rw [SoPQ.mat_mk, SoPQ.mat_lie, SoPQ.mat_lie, SoPQ.mat_mk, SoPQ.mat_mk,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
    noncomm_ring)

@[simp]
theorem soPQTheta_mat {p q : ℕ} (X : SoPQ p q) : (soPQTheta p q X).mat = -X.matᵀ := by rfl

/-- The symmetric Lie pair `(so(p, q), so(p) × so(q))` (`main.tex:900-933`). -/
noncomputable def soPQPair (p q : ℕ) : SymmetricLiePair (SoPQ p q) :=
  SymmetricLiePair.ofInvariantBilin (soPQTheta p q)
    (fun X ↦ SoPQ.ext (by simp))
    { toFun := fun X ↦
        { toFun := fun Y ↦ (1 / 2 : ℝ) * Matrix.trace (X.mat * Y.mat)
          map_add' := fun Y Z ↦ by
            rw [SoPQ.mat_add, Matrix.mul_add, Matrix.trace_add, mul_add]
          map_smul' := fun c Y ↦ by
            rw [SoPQ.mat_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ by
        change (1 / 2 : ℝ) * Matrix.trace ((X₁ + X₂).mat * Y.mat) = _
        rw [SoPQ.mat_add, Matrix.add_mul, Matrix.trace_add, mul_add]; rfl
      map_smul' := fun c X ↦ LinearMap.ext fun Y ↦ by
        change (1 / 2 : ℝ) * Matrix.trace ((c • X).mat * Y.mat) = _
        rw [SoPQ.mat_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        change _ = c * ((1 / 2 : ℝ) * Matrix.trace (X.mat * Y.mat)); ring }
    (fun X Y Z ↦ by
      change (1 / 2 : ℝ) * Matrix.trace (⁅X, Y⁆.mat * Z.mat) +
        (1 / 2 : ℝ) * Matrix.trace (Y.mat * ⁅X, Z⁆.mat) = 0
      rw [SoPQ.mat_lie, SoPQ.mat_lie, ← mul_add, ← Matrix.trace_add]
      have heq : (X.mat * Y.mat - Y.mat * X.mat) * Z.mat +
          Y.mat * (X.mat * Z.mat - Z.mat * X.mat) =
          (X.mat * Y.mat) * Z.mat - Y.mat * (Z.mat * X.mat) := by noncomm_ring
      rw [heq, Matrix.trace_sub, ← Matrix.mul_assoc Y.mat Z.mat X.mat,
        Matrix.trace_mul_comm (Y.mat * Z.mat) X.mat, Matrix.mul_assoc, sub_self, mul_zero])
    (fun X Y ↦ by
      change (1 / 2 : ℝ) * Matrix.trace ((soPQTheta p q X).mat * (soPQTheta p q Y).mat) =
        (1 / 2 : ℝ) * Matrix.trace (X.mat * Y.mat)
      rw [soPQTheta_mat, soPQTheta_mat, neg_mul_neg, ← Matrix.transpose_mul,
        Matrix.trace_transpose, Matrix.trace_mul_comm])
    (fun X Y ↦ by
      change ⟪X, Y⟫_ℝ = -((1 / 2 : ℝ) * Matrix.trace (X.mat * (soPQTheta p q Y).mat))
      rw [SoPQ.inner_def, soPQTheta_mat, Matrix.mul_neg, Matrix.trace_neg, mul_neg, neg_neg,
        ← Matrix.trace_transpose (X.mat * Y.matᵀ), Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.trace_mul_comm X.matᵀ Y.mat])

@[simp]
theorem soPQPair_theta {p q : ℕ} (X : SoPQ p q) :
    (soPQPair p q).theta X = soPQTheta p q X := by rfl

/-- §2.3.3 (`main.tex:921-926`): `Z ∈ k` iff `Z = fromBlocks A 0 0 D` with `Aᵀ = -A`, `Dᵀ = -D`. -/
theorem mem_soPQ_kSub_iff {p q : ℕ} (Z : SoPQ p q) :
    Z ∈ (soPQPair p q).kSub ↔
      ∃ (A : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ),
        Aᵀ = -A ∧ Dᵀ = -D ∧ Z.mat = Matrix.fromBlocks A 0 0 D := by
  rw [SymmetricLiePair.mem_kSub, soPQPair_theta]
  constructor
  · intro h
    have hskew : -Z.matᵀ = Z.mat := by simpa using congrArg SoPQ.mat h
    let A := Z.mat.toBlocks₁₁
    let B := Z.mat.toBlocks₁₂
    let C := Z.mat.toBlocks₂₁
    let D := Z.mat.toBlocks₂₂
    have hblk : Z.mat = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks Z.mat).symm
    have hmem := Z.mem_so'
    rw [hblk, mem_soPQ_fromBlocks_iff] at hmem
    obtain ⟨hA, hCB, hD⟩ := hmem
    rw [hblk, hCB, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_inj] at hskew
    have hB0 : B = 0 := by
      apply Matrix.ext; intro i j; rw [Matrix.zero_apply]
      have hij := congrFun (congrFun hskew.2.1 i) j
      simp only [Matrix.neg_apply] at hij; linarith
    refine ⟨A, D, hA, hD, ?_⟩
    rw [hblk, hCB, hB0, Matrix.transpose_zero]
  · rintro ⟨A, D, hA, hD, hZ⟩
    apply SoPQ.ext; rw [soPQTheta_mat]
    simp [hZ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hA, hD]

/-- §2.3.3 (`main.tex:927-933`): `X ∈ p` iff `X = fromBlocks 0 B Bᵀ 0` for `B ∈ M_{p, q}(ℝ)`. -/
theorem mem_soPQ_p_iff {p q : ℕ} (X : SoPQ p q) :
    X ∈ (soPQPair p q).p ↔
      ∃ B : Matrix (Fin p) (Fin q) ℝ, X.mat = Matrix.fromBlocks 0 B Bᵀ 0 := by
  rw [SymmetricLiePair.mem_p, soPQPair_theta]
  constructor
  · intro h
    have htr : X.matᵀ = X.mat := neg_inj.mp (by simpa using congrArg SoPQ.mat h)
    let A := X.mat.toBlocks₁₁; let B := X.mat.toBlocks₁₂
    let C := X.mat.toBlocks₂₁; let D := X.mat.toBlocks₂₂
    have hblk : X.mat = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks X.mat).symm
    have hmem := X.mem_so'; rw [hblk, mem_soPQ_fromBlocks_iff] at hmem
    obtain ⟨hA, hCB, hD⟩ := hmem
    rw [hblk, Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj] at htr
    have hA0 : A = 0 := by
      apply Matrix.ext; intro i j; rw [Matrix.zero_apply]
      have h1 := congrFun (congrFun hA i) j; have h2 := congrFun (congrFun htr.1 i) j
      simp only [Matrix.neg_apply] at h1; linarith
    have hD0 : D = 0 := by
      apply Matrix.ext; intro i j; rw [Matrix.zero_apply]
      have h1 := congrFun (congrFun hD i) j; have h2 := congrFun (congrFun htr.2.2.2 i) j
      simp only [Matrix.neg_apply] at h1; linarith
    exact ⟨B, by rw [hblk, hA0, hD0, hCB]⟩
  · rintro ⟨B, hX⟩
    apply SoPQ.ext; rw [soPQTheta_mat, SoPQ.mat_neg]; simp [hX, Matrix.fromBlocks_transpose]

/-- Canonical linear equivalence
`(LieAlgebra.Orthogonal.so (Fin p) ℝ × LieAlgebra.Orthogonal.so (Fin q) ℝ) ≃ₗ[ℝ]
(soPQPair p q).kSub` (`main.tex:921-926`). -/
def soPQKEquiv (p q : ℕ) :
    (LieAlgebra.Orthogonal.so (Fin p) ℝ × LieAlgebra.Orthogonal.so (Fin q) ℝ) ≃ₗ[ℝ]
      (soPQPair p q).kSub where
  toFun AD := ⟨SoPQ.mk (Matrix.fromBlocks AD.1.1 0 0 AD.2.1)
    ((mem_soPQ_fromBlocks_iff _ _ _ _).mpr
      ⟨(LieAlgebra.Orthogonal.mem_so (Fin p) ℝ AD.1.1).mp AD.1.2,
       Matrix.transpose_zero.symm,
       (LieAlgebra.Orthogonal.mem_so (Fin q) ℝ AD.2.1).mp AD.2.2⟩),
    (mem_soPQ_kSub_iff _).mpr
      ⟨AD.1.1, AD.2.1,
       (LieAlgebra.Orthogonal.mem_so (Fin p) ℝ AD.1.1).mp AD.1.2,
       (LieAlgebra.Orthogonal.mem_so (Fin q) ℝ AD.2.1).mp AD.2.2, rfl⟩⟩
  invFun Z :=
    have hmem : Matrix.fromBlocks Z.1.mat.toBlocks₁₁ Z.1.mat.toBlocks₁₂ Z.1.mat.toBlocks₂₁
        Z.1.mat.toBlocks₂₂ ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin q) ℝ := by
      rw [Matrix.fromBlocks_toBlocks]; exact Z.1.mem_so'
    (⟨Z.1.mat.toBlocks₁₁, (LieAlgebra.Orthogonal.mem_so (Fin p) ℝ _).mpr
        ((mem_soPQ_fromBlocks_iff _ _ _ _).mp hmem).1⟩,
     ⟨Z.1.mat.toBlocks₂₂, (LieAlgebra.Orthogonal.mem_so (Fin q) ℝ _).mpr
        ((mem_soPQ_fromBlocks_iff _ _ _ _).mp hmem).2.2⟩)
  left_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv Z := by
    obtain ⟨A, D, _, _, hZ⟩ := (mem_soPQ_kSub_iff Z.1).mp Z.2
    apply Subtype.ext; apply SoPQ.ext
    rw [SoPQ.mat_mk]; change Matrix.fromBlocks Z.1.mat.toBlocks₁₁ 0 0 Z.1.mat.toBlocks₂₂ = Z.1.mat
    rw [hZ]; rfl
  map_add' U V := Subtype.ext <| SoPQ.ext <| by
    rw [Submodule.coe_add, SoPQ.mat_mk, SoPQ.mat_add, SoPQ.mat_mk, SoPQ.mat_mk]
    change Matrix.fromBlocks (U.1.1 + V.1.1) 0 0 (U.2.1 + V.2.1) = _
    simp [Matrix.fromBlocks_add]
  map_smul' c U := Subtype.ext <| SoPQ.ext <| by
    rw [SetLike.val_smul, SoPQ.mat_mk, SoPQ.mat_smul, SoPQ.mat_mk]
    change Matrix.fromBlocks (c • U.1.1) 0 0 (c • U.2.1) = _
    simp [Matrix.fromBlocks_smul]

/-- Canonical linear equivalence `Matrix (Fin p) (Fin q) ℝ ≃ₗ[ℝ] (soPQPair p q).p`
(`main.tex:927-933`). -/
def soPQPEquiv (p q : ℕ) : Matrix (Fin p) (Fin q) ℝ ≃ₗ[ℝ] (soPQPair p q).p where
  toFun B := ⟨SoPQ.mk (Matrix.fromBlocks 0 B Bᵀ 0)
    ((mem_soPQ_fromBlocks_iff _ _ _ _).mpr ⟨by simp, rfl, by simp⟩),
    (mem_soPQ_p_iff _).mpr ⟨B, rfl⟩⟩
  invFun X := X.1.mat.toBlocks₁₂
  left_inv _ := by rfl
  right_inv X := by
    obtain ⟨B, hX⟩ := (mem_soPQ_p_iff X.1).mp X.2
    apply Subtype.ext; apply SoPQ.ext
    rw [SoPQ.mat_mk]
    change Matrix.fromBlocks 0 X.1.mat.toBlocks₁₂ (X.1.mat.toBlocks₁₂)ᵀ 0 = X.1.mat
    rw [hX]; rfl
  map_add' B₁ B₂ := Subtype.ext <| SoPQ.ext <| by
    rw [Submodule.coe_add, SoPQ.mat_mk, SoPQ.mat_add, SoPQ.mat_mk, SoPQ.mat_mk]
    simp [Matrix.transpose_add, Matrix.fromBlocks_add]
  map_smul' c B := Subtype.ext <| SoPQ.ext <| by
    rw [SetLike.val_smul, SoPQ.mat_mk, SoPQ.mat_smul, SoPQ.mat_mk]
    simp [Matrix.transpose_smul, Matrix.fromBlocks_smul]

@[simp]
theorem soPQPEquiv_mat {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) :
    (soPQPEquiv p q B).1.mat = Matrix.fromBlocks 0 B Bᵀ 0 := by rfl

@[simp]
theorem soPQKEquiv_mat {p q : ℕ} (A : LieAlgebra.Orthogonal.so (Fin p) ℝ)
    (D : LieAlgebra.Orthogonal.so (Fin q) ℝ) :
    (soPQKEquiv p q (A, D)).1.mat = Matrix.fromBlocks A.1 0 0 D.1 := by rfl

theorem inner_soPQPEquiv {p q : ℕ} (B C : Matrix (Fin p) (Fin q) ℝ) :
    ⟪soPQPEquiv p q B, soPQPEquiv p q C⟫_ℝ = Matrix.trace (Bᵀ * C) := by
  change (1 / 2 : ℝ) * Matrix.trace ((soPQPEquiv p q B).1.matᵀ * (soPQPEquiv p q C).1.mat) = _
  rw [soPQPEquiv_mat, soPQPEquiv_mat, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, trace_fromBlocks]
  rw [← Matrix.trace_transpose (B * Cᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.trace_mul_comm C Bᵀ]
  ring

theorem finrank_soPQ_kSub_and_p (p q : ℕ) :
    Module.finrank ℝ (soPQPair p q).kSub = p * (p - 1) / 2 + q * (q - 1) / 2 ∧
      Module.finrank ℝ (soPQPair p q).p = p * q := by
  refine ⟨?_, ?_⟩
  · rw [← (soPQKEquiv p q).finrank_eq, Module.finrank_prod, finrank_so, finrank_so]
  · rw [← (soPQPEquiv p q).finrank_eq, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_self, mul_one]

/-! ### §2.3.3 Rectangular-diagonal Cartan subspace and §2.4 maximal-rank classification -/

/-- Rectangular-diagonal `p × q` matrix `B(x)_{i, j} = x_j` if `i.val = j.val`, `0` otherwise
(`main.tex:941-951`). -/
def soPQDiagB {p q : ℕ} (_hq : q ≤ p) (x : Fin q → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then x j else 0

theorem soPQDiagB_apply {p q : ℕ} (hq : q ≤ p) (x : Fin q → ℝ) (i : Fin p) (j : Fin q) :
    soPQDiagB hq x i j = if (i : ℕ) = (j : ℕ) then x j else 0 := by rfl

/-- Linear embedding `(Fin q → ℝ) →ₗ[ℝ] (soPQPair p q).p` for `q ≤ p`. -/
def soPQDiagMap {p q : ℕ} (hq : q ≤ p) : (Fin q → ℝ) →ₗ[ℝ] (soPQPair p q).p where
  toFun x := soPQPEquiv p q (soPQDiagB hq x)
  map_add' x y := by
    rw [← map_add]; congr 1; apply Matrix.ext; intro i j
    by_cases h : (i : ℕ) = (j : ℕ) <;> simp [soPQDiagB, h]
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; apply Matrix.ext; intro i j
    by_cases h : (i : ℕ) = (j : ℕ) <;> simp [soPQDiagB, h]

theorem soPQDiagMap_apply {p q : ℕ} (hq : q ≤ p) (x : Fin q → ℝ) :
    soPQDiagMap hq x = soPQPEquiv p q (soPQDiagB hq x) := by rfl

@[simp]
theorem soPQDiagMap_mat {p q : ℕ} (hq : q ≤ p) (x : Fin q → ℝ) :
    (soPQDiagMap hq x).1.mat = Matrix.fromBlocks 0 (soPQDiagB hq x) (soPQDiagB hq x)ᵀ 0 := by rfl

theorem soPQDiagMap_injective {p q : ℕ} (hq : q ≤ p) :
    Function.Injective (soPQDiagMap hq) := by
  intro x y hxy
  have hB : soPQDiagB hq x = soPQDiagB hq y := (soPQPEquiv p q).injective hxy
  ext j
  have hj := congrFun (congrFun hB ⟨j.1, lt_of_lt_of_le j.2 hq⟩) j
  simpa [soPQDiagB] using hj

/-- Rectangular-diagonal Cartan subspace `𝔞 ⊆ p` of `(soPQPair p q)` for `q ≤ p`
(`main.tex:934-954`). -/
@[expose]
def soPQCartan {p q : ℕ} (hq : q ≤ p) : Submodule ℝ (soPQPair p q).p :=
  LinearMap.range (soPQDiagMap hq)

/-- §2.3.3 (`main.tex:953-954`): for `q ≤ p`, `dim_ℝ 𝔞 = q = min p q`. -/
theorem finrank_soPQCartan {p q : ℕ} (hq : q ≤ p) :
    Module.finrank ℝ (soPQCartan hq) = q := by
  rw [soPQCartan,
    ← (LinearEquiv.ofInjective (soPQDiagMap hq) (soPQDiagMap_injective hq)).finrank_eq,
    Module.finrank_pi, Fintype.card_fin]

private lemma soPQDiagB_mul_transpose_comm {p q : ℕ} (hq : q ≤ p) (x y : Fin q → ℝ) :
    soPQDiagB hq x * (soPQDiagB hq y)ᵀ = soPQDiagB hq y * (soPQDiagB hq x)ᵀ ∧
      (soPQDiagB hq x)ᵀ * soPQDiagB hq y = (soPQDiagB hq y)ᵀ * soPQDiagB hq x := by
  constructor
  · apply Matrix.ext; intro i₁ i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, soPQDiagB, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : (i₁ : ℕ) = (j : ℕ) <;> by_cases h2 : (i₂ : ℕ) = (j : ℕ) <;>
      simp [h1, h2, mul_comm]
  · apply Matrix.ext; intro j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, soPQDiagB, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : (i : ℕ) = (j₁ : ℕ)
    · by_cases h2 : (i : ℕ) = (j₂ : ℕ)
      · have hj : j₁ = j₂ := Fin.ext (h1.symm.trans h2)
        subst hj; simp [h1, mul_comm]
      · have h12 : (j₁ : ℕ) ≠ (j₂ : ℕ) := h1 ▸ h2
        simp [h1, h12]
    · simp [h1]

/-- `soPQCartan hq` is a Cartan subspace of `(soPQPair p q).p` (`main.tex:934-954`). -/
theorem isCartanSubspace_soPQCartan {p q : ℕ} (hq : q ≤ p) :
    (soPQPair p q).IsCartanSubspace (soPQCartan hq) := by
  have hab : (soPQPair p q).IsAbelianSubspace (soPQCartan hq) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    apply SoPQ.ext
    simp only [SoPQ.mat_lie, soPQDiagMap_mat,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      fromBlocks_sub, sub_zero, SoPQ.mat_zero, ← Matrix.fromBlocks_zero,
      Matrix.fromBlocks_inj]
    obtain ⟨h1, h2⟩ := soPQDiagB_mul_transpose_comm hq x y
    exact ⟨sub_eq_zero.mpr h1, trivial, trivial, sub_eq_zero.mpr h2⟩
  refine ⟨hab, fun b hb hab_le ↦ le_antisymm hab_le fun Y hY ↦ ?_⟩
  obtain ⟨B, hYB⟩ := (mem_soPQ_p_iff Y.1).mp Y.2
  let x₀ : Fin q → ℝ := fun j ↦ (j : ℝ) + 1
  have hx₀ : soPQDiagMap hq x₀ ∈ b := hab_le ⟨x₀, rfl⟩
  have hcomm := congrArg SoPQ.mat (hb _ hx₀ Y hY)
  rw [SoPQ.mat_lie, soPQDiagMap_mat, hYB] at hcomm
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    fromBlocks_sub, sub_zero, SoPQ.mat_zero, ← Matrix.fromBlocks_zero,
    Matrix.fromBlocks_inj] at hcomm
  have h1 : soPQDiagB hq x₀ * Bᵀ = B * (soPQDiagB hq x₀)ᵀ := sub_eq_zero.mp hcomm.1
  have h2 : (soPQDiagB hq x₀)ᵀ * B = Bᵀ * soPQDiagB hq x₀ := sub_eq_zero.mp hcomm.2.2.2
  have hrow_mul (i : Fin p) (j : Fin q) :
      (soPQDiagB hq x₀ * Bᵀ) ⟨j.1, lt_of_lt_of_le j.2 hq⟩ i = x₀ j * B i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [soPQDiagB]
    · intro k _ hkj
      have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hkj.symm
      simp [soPQDiagB, hne]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hcol_mul (i : Fin p) (j : Fin q) :
      (B * (soPQDiagB hq x₀)ᵀ) i ⟨j.1, lt_of_lt_of_le j.2 hq⟩ = B i j * x₀ j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [soPQDiagB]
    · intro k _ hkj
      have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hkj.symm
      simp [soPQDiagB, hne]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hB_ge : ∀ (i : Fin p) (j : Fin q), q ≤ (i : ℕ) → B i j = 0 := fun i j hiq ↦ by
    have hij := congrFun (congrFun h1 i) ⟨j.1, lt_of_lt_of_le j.2 hq⟩
    rw [hcol_mul i j, Matrix.mul_apply] at hij
    have hlhs : ∑ k : Fin q, soPQDiagB hq x₀ i k * Bᵀ k ⟨j.1, lt_of_lt_of_le j.2 hq⟩ = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (i : ℕ) ≠ (k : ℕ) := by omega
      simp [soPQDiagB, hne]
    rw [hlhs] at hij
    have hx_pos : 0 < x₀ j := by dsimp only [x₀]; positivity
    exact (mul_eq_zero.mp hij.symm).resolve_right hx_pos.ne'
  have hB_off : ∀ j₁ j₂ : Fin q, j₁ ≠ j₂ →
      B ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩ j₂ = 0 := fun j₁ j₂ hne ↦ by
    have eq1 := congrFun (congrFun h1 ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩)
      ⟨j₂.1, lt_of_lt_of_le j₂.2 hq⟩
    rw [hrow_mul ⟨j₂.1, lt_of_lt_of_le j₂.2 hq⟩ j₁,
      hcol_mul ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩ j₂] at eq1
    have eq2 := congrFun (congrFun h2 j₁) j₂
    have hl2 : ((soPQDiagB hq x₀)ᵀ * B) j₁ j₂ =
        x₀ j₁ * B ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩ j₂ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩]
      · simp [soPQDiagB]
      · intro i _ hi
        have hnei : (i : ℕ) ≠ (j₁ : ℕ) := fun hv ↦ hi (Fin.ext hv)
        simp [soPQDiagB, hnei]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hr2 : (Bᵀ * soPQDiagB hq x₀) j₁ j₂ =
        B ⟨j₂.1, lt_of_lt_of_le j₂.2 hq⟩ j₁ * x₀ j₂ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j₂.1, lt_of_lt_of_le j₂.2 hq⟩]
      · simp [soPQDiagB]
      · intro i _ hi
        have hnei : (i : ℕ) ≠ (j₂ : ℕ) := fun hv ↦ hi (Fin.ext hv)
        simp [soPQDiagB, hnei]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hl2, hr2] at eq2
    have hsq_diff : (x₀ j₁ ^ 2 - x₀ j₂ ^ 2) * B ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩ j₂ = 0 := by
      linear_combination x₀ j₁ * eq2 + x₀ j₂ * eq1
    have hsq_ne : x₀ j₁ ^ 2 - x₀ j₂ ^ 2 ≠ 0 := by
      intro h0
      have hpos1 : 0 < x₀ j₁ := by dsimp only [x₀]; positivity
      have hpos2 : 0 < x₀ j₂ := by dsimp only [x₀]; positivity
      have heq_x : x₀ j₁ = x₀ j₂ := by nlinarith
      dsimp only [x₀] at heq_x
      have hj_eq : (j₁ : ℝ) = (j₂ : ℝ) := by linarith
      exact hne (Fin.ext (Nat.cast_injective hj_eq))
    exact (mul_eq_zero.mp hsq_diff).resolve_left hsq_ne
  refine ⟨fun j ↦ B ⟨j.1, lt_of_lt_of_le j.2 hq⟩ j, ?_⟩
  apply Subtype.ext; apply SoPQ.ext
  rw [soPQDiagMap_mat, hYB]
  suffices hBeq : soPQDiagB hq (fun j ↦ B ⟨j.1, lt_of_lt_of_le j.2 hq⟩ j) = B by rw [hBeq]
  apply Matrix.ext; intro i j
  by_cases hiq : (i : ℕ) < q
  · let j₁ : Fin q := ⟨i.1, hiq⟩
    have hi_eq : i = ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩ := rfl
    by_cases hj : j₁ = j
    · have hij_val : (i : ℕ) = (j : ℕ) := congrArg Fin.val hj
      have hi_j : i = ⟨j.1, lt_of_lt_of_le j.2 hq⟩ := Fin.ext hij_val
      simp [soPQDiagB, hij_val, ← hi_j]
    · have hval_ne : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hj (Fin.ext hv)
      rw [soPQDiagB, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hval_ne, hi_eq,
        hB_off j₁ j hj]
  · have hge : q ≤ (i : ℕ) := le_of_not_gt hiq
    have hval_ne : (i : ℕ) ≠ (j : ℕ) := by omega
    rw [soPQDiagB, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hval_ne, hB_ge i j hge]

/-- **§2.4 Maximal-Rank Classification for `(so(p, q), so(p) × so(q))` (`main.tex:1074-1076`)**:
for `q ≤ p`, the symmetric pair `(so(p, q), so(p) × so(q))` has maximal rank
(`centralizerK(𝔞) = ⊥`) if and only if `p - q ≤ 1` (i.e. `p = q` or `p = q + 1`). -/
theorem soPQCentralizerK_eq_bot_iff {p q : ℕ} (hq : q ≤ p) :
    (soPQPair p q).centralizerK (soPQCartan hq) = ⊥ ↔ p - q ≤ 1 := by
  constructor
  · intro hbot
    by_contra hgt
    have hpq : q + 2 ≤ p := by omega
    let i₁ : Fin p := ⟨q, by omega⟩
    let i₂ : Fin p := ⟨q + 1, by omega⟩
    have hi12 : i₁ ≠ i₂ := by intro h; have := Fin.mk.inj h; omega
    let A : Matrix (Fin p) (Fin p) ℝ := Matrix.single i₁ i₂ 1 - Matrix.single i₂ i₁ 1
    have hA_skew : A ∈ LieAlgebra.Orthogonal.so (Fin p) ℝ := by
      rw [LieAlgebra.Orthogonal.mem_so]
      apply Matrix.ext; intro r s
      simp only [A, Matrix.sub_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply,
        Matrix.neg_apply, and_comm]
      split_ifs <;> ring
    let Z : (soPQPair p q).kSub := soPQKEquiv p q (⟨A, hA_skew⟩, 0)
    have hAD_zero (x : Fin q → ℝ) : A * soPQDiagB hq x = 0 := by
      apply Matrix.ext; intro r j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m = i₁ ∨ m = i₂
      · rcases hm with rfl | rfl
        · have hne : (i₁ : ℕ) ≠ (j : ℕ) := by dsimp [i₁]; omega
          simp [soPQDiagB, hne]
        · have hne : (i₂ : ℕ) ≠ (j : ℕ) := by dsimp [i₂]; omega
          simp [soPQDiagB, hne]
      · push Not at hm
        have hA0 : A r m = 0 := by
          simp [A, Matrix.single, Matrix.of_apply, Ne.symm hm.1, Ne.symm hm.2]
        rw [hA0, zero_mul]
    have hZ_mem : Z ∈ (soPQPair p q).centralizerK (soPQCartan hq) := by
      rintro ⟨_, ⟨x, rfl⟩⟩
      apply SoPQ.ext
      simp only [SoPQ.mat_lie, soPQDiagMap_mat, Z, soPQKEquiv_mat, ZeroMemClass.coe_zero,
        Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        fromBlocks_sub, sub_zero, zero_sub, SoPQ.mat_zero, ← Matrix.fromBlocks_zero,
        Matrix.fromBlocks_inj]
      have htr : (soPQDiagB hq x)ᵀ * A = 0 := by
        have ht := congrArg Matrix.transpose (hAD_zero x)
        rw [Matrix.transpose_mul, (LieAlgebra.Orthogonal.mem_so (Fin p) ℝ A).mp hA_skew,
          Matrix.mul_neg, Matrix.transpose_zero, neg_eq_zero] at ht
        exact ht
      exact ⟨trivial, by rw [hAD_zero x, neg_zero], htr, trivial⟩
    rw [hbot] at hZ_mem
    have hZ0 : Z.1.mat = 0 := by rw [show Z = 0 from hZ_mem]; simp
    have h12 := congrFun (congrFun hZ0 (Sum.inl i₁)) (Sum.inl i₂)
    simp [Z, A, Matrix.single, Matrix.of_apply, hi12] at h12
  · intro hle
    rw [eq_bot_iff]
    intro Z hZ
    obtain ⟨A, E, hA_skew, hE_skew, hZ_mat⟩ := (mem_soPQ_kSub_iff Z.1).mp Z.2
    let x₀ : Fin q → ℝ := fun j ↦ (j : ℝ) + 1
    have hcomm := congrArg SoPQ.mat (hZ ⟨soPQDiagMap hq x₀, ⟨x₀, rfl⟩⟩)
    rw [SoPQ.mat_lie, soPQDiagMap_mat, hZ_mat] at hcomm
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      fromBlocks_sub, sub_zero, SoPQ.mat_zero, ← Matrix.fromBlocks_zero,
      Matrix.fromBlocks_inj] at hcomm
    have hAE : A * soPQDiagB hq x₀ = soPQDiagB hq x₀ * E :=
      (sub_eq_zero.mp hcomm.2.1).symm
    have hcol (i : Fin p) (j : Fin q) :
        (A * soPQDiagB hq x₀) i j = A i ⟨j.1, lt_of_lt_of_le j.2 hq⟩ * x₀ j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 hq⟩]
      · simp [soPQDiagB]
      · intro m _ hm
        have hne : (m : ℕ) ≠ (j : ℕ) := fun hv ↦ hm (Fin.ext hv)
        simp [soPQDiagB, hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hrow (j₁ j₂ : Fin q) :
        (soPQDiagB hq x₀ * E) ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩ j₂ = x₀ j₁ * E j₁ j₂ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j₁]
      · simp [soPQDiagB]
      · intro m _ hm
        have hne : (j₁ : ℕ) ≠ (m : ℕ) := Fin.val_ne_of_ne hm.symm
        simp [soPQDiagB, hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hE0 : E = 0 := by
      apply Matrix.ext; intro j₁ j₂; rw [Matrix.zero_apply]
      by_cases hj : j₁ = j₂
      · subst hj
        have hd := congrFun (congrFun hE_skew j₁) j₁
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hd; linarith
      · have eq1 := congrFun (congrFun hAE ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩) j₂
        rw [hcol, hrow] at eq1
        have eq2 := congrFun (congrFun hAE ⟨j₂.1, lt_of_lt_of_le j₂.2 hq⟩) j₁
        rw [hcol, hrow] at eq2
        have hA_anti : A ⟨j₂.1, lt_of_lt_of_le j₂.2 hq⟩ ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩ =
            -A ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩ ⟨j₂.1, lt_of_lt_of_le j₂.2 hq⟩ := by
          simpa [Matrix.transpose_apply] using
            congrFun (congrFun hA_skew ⟨j₁.1, lt_of_lt_of_le j₁.2 hq⟩)
              ⟨j₂.1, lt_of_lt_of_le j₂.2 hq⟩
        have hE_anti : E j₂ j₁ = -E j₁ j₂ := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hE_skew j₁) j₂
        rw [hA_anti, hE_anti] at eq2
        have hsq : (x₀ j₁ ^ 2 - x₀ j₂ ^ 2) * E j₁ j₂ = 0 := by
          linear_combination -(x₀ j₁ * eq1 + x₀ j₂ * eq2)
        have hsq_ne : x₀ j₁ ^ 2 - x₀ j₂ ^ 2 ≠ 0 := by
          intro h0
          have hp1 : 0 < x₀ j₁ := by dsimp only [x₀]; positivity
          have hp2 : 0 < x₀ j₂ := by dsimp only [x₀]; positivity
          have hx : x₀ j₁ = x₀ j₂ := by nlinarith
          dsimp only [x₀] at hx
          exact hj (Fin.ext (Nat.cast_injective (by linarith : (j₁ : ℝ) = (j₂ : ℝ))))
        exact (mul_eq_zero.mp hsq).resolve_left hsq_ne
    have hA0 : A = 0 := by
      rw [hE0, Matrix.mul_zero] at hAE
      have hA_lt_col : ∀ (i : Fin p) (j : Fin q),
          A i ⟨j.1, lt_of_lt_of_le j.2 hq⟩ = 0 := fun i j ↦ by
        have hij := congrFun (congrFun hAE i) j
        rw [hcol i j, Matrix.zero_apply] at hij
        have hxp : 0 < x₀ j := by dsimp only [x₀]; positivity
        exact (mul_eq_zero.mp hij).resolve_right hxp.ne'
      apply Matrix.ext; intro r s; rw [Matrix.zero_apply]
      by_cases hs : (s : ℕ) < q
      · exact hA_lt_col r ⟨s.1, hs⟩
      · by_cases hr : (r : ℕ) < q
        · have hanti : A r s = -A s r := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hA_skew s) r
          rw [hanti, hA_lt_col s ⟨r.1, hr⟩, neg_zero]
        · have hrs : r = s := Fin.ext (by omega)
          subst hrs
          have hd := congrFun (congrFun hA_skew r) r
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at hd; linarith
    apply Subtype.ext; apply SoPQ.ext
    rw [hZ_mat, hA0, hE0]
    simp [Matrix.fromBlocks_zero]
end Papers.arxiv_2107_08081

end
