module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08081.JacobianDiscriminant
public import Papers.arxiv_2107_08081.RootSpaces

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Complexified Compact Pairs and $(\mathfrak{gl}(n, \mathbb{C}), \mathfrak{u}(n))$

This file formalizes the general complexified compact Lie algebra observation (§2.3.2, lines
890–898) and the concrete symmetric pair $(\mathfrak{gl}(n, \mathbb{C}), \mathfrak{u}(n))$ across
§2.3.2, §2.6.2, §2.9.4, and §2.10 of Mustapha Raïs, *Discriminants et sommes de carrés*
(`arXiv:2107.08081v1`). All proofs use only standard Lean axioms.

## Main declarations

* `SymmetricLiePair.intertwine_opG_opF_of_complexStructure`,
  `SymmetricLiePair.charpoly_opG_eq_charpoly_opF_of_complexStructure`: §2.3.2 general explanation
  of why $g(x) \circ \varphi = \varphi \circ f(x)$ and $\det(t I_{\mathfrak{k}} - g(x)) =
  \det(t I_{\mathfrak{p}} - f(x))$ whenever $\mathfrak{g} = \mathfrak{k} \oplus i \mathfrak{k}$.
* `GlComplex`, `glComplexPair`, `glComplexI`, `glComplexPhi`: real inner product Lie algebra
  $\mathfrak{gl}(n, \mathbb{C})$ under $\langle X, Y \rangle = \mathrm{Re}\,\mathrm{Tr}(X Y^*)$
  with Cartan involution $\theta(X) = -X^*$, skew-Hermitian $\mathfrak{k} =
  \mathfrak{u}(n)$, Hermitian $\mathfrak{p}$, and real-linear isomorphism $\varphi(Y) = i Y :
  \mathfrak{p} \simeq \mathfrak{k}$ ($\dim_{\mathbb{R}} \mathfrak{k} = \dim_{\mathbb{R}}
  \mathfrak{p} = n^2$).
* `hermitianCartan`, `isCartanSubspace_hermitianCartan`, `finrank_hermitianCartan`: Cartan subspace
  $\mathfrak{a}$ of real diagonal matrices ($\dim_{\mathbb{R}} \mathfrak{a} = n$).
* `hermitianRootForm`, `mem_hermitianRootSpace_iff`, `multiplicity_hermitianRootForm`,
  `mem_hermitianPRootSpace_iff`, `mem_hermitianCentralizerK_iff`, `finrank_hermitianCentralizerK`,
  `hermitianCentralizerK_ne_bot`, `finrank_hermitianRootSpace_zero`: §2.6.2 root spaces
  $\mathfrak{g}_{\lambda_{ij}} = \mathbb{R} E_{ij} \oplus \mathbb{R} i E_{ij}$ ($\mu = 2$),
  $\mathfrak{p}_{\lambda_{ij}} = \mathbb{R} E'_{ij} \oplus \mathbb{R} i E''_{ij}$, imaginary
  diagonal centralizer $\mathfrak{m}$ of dimension $n$ (not maximal rank for $n \ge 1$), and rank
  $2n$ of $\mathfrak{m} \oplus \mathfrak{a}$.
* `hermitianCharpoly_opF_and_opG`, `hermitianDiscriminant_diag`: §2.3.2 and §2.6.2 characteristic
  polynomial $t^n \prod_{i < j} (t - (x_i - x_j)^2)^2$ and discriminant
  $D(\mathrm{diag}(x)) = \prod_{i < j} (x_i - x_j)^4$.
* `hermitianTraceFun`, `powerSumMvPoly`, `eval_jacPoly_powerSumMvPoly`,
  `vandermonde_jacPoly_ne_literal_prod_fin_two`, `eval_jacPoly_powerSumMvPoly_sq`,
  `hermitianJacobian_sq_ne_discriminant`: §2.9.4 and §2.10 trace invariants
  $p_j(X) = \frac{1}{j} \mathrm{Re}\,\mathrm{Tr}(X^j)$, Vandermonde Jacobian (with sharp
  $(-1)^{n(n-1)/2}$ sign repair for `main.tex:1562`), $J(x)^2 = \prod_{i<j}(x_i-x_j)^2$, and strict
  failure of $J^2 = D$ for $n \ge 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08081

open Module
open scoped ComplexOrder InnerProductSpace Matrix RealInnerProductSpace

/-! ### §2.3.2 General complexified compact Lie algebra identity (`main.tex:890-898`) -/

namespace SymmetricLiePair

variable {g : Type*} [TauCeti.NormedLieRing g] [LieAlgebra.InnerProductLieAlgebra ℝ g]
  [FiniteDimensional ℝ g]
variable (P : SymmetricLiePair g)

/-- When `g` carries a real-linear bijection `J : g ≃ₗ[ℝ] g` (multiplication by `√(-1)` on a
complexified compact Lie algebra `g = k ⊕ i k`) that anticommutes with `θ` (`θ (J ξ) = -J (θ ξ)`)
and commutes with `ad x` on `p`, `J` restricts to a linear equivalence `φ : p ≃ₗ[ℝ] k`. -/
def complexStructureEquiv (J : g ≃ₗ[ℝ] g)
    (hJ_theta : ∀ ξ : g, P.theta (J ξ) = -J (P.theta ξ)) :
    P.p ≃ₗ[ℝ] P.kSub where
  toFun y := ⟨J y.1, by rw [P.mem_kSub, hJ_theta, P.mem_p.mp y.2, map_neg, neg_neg]⟩
  invFun z := ⟨J.symm z.1, by
    rw [P.mem_p]
    apply J.injective
    have h := congrArg Neg.neg (hJ_theta (J.symm z.1))
    rw [neg_neg, J.apply_symm_apply, P.mem_kSub.mp z.2] at h
    rw [map_neg, J.apply_symm_apply, h.symm]⟩
  left_inv y := Subtype.ext (J.symm_apply_apply y.1)
  right_inv z := Subtype.ext (J.apply_symm_apply z.1)
  map_add' y₁ y₂ := Subtype.ext (map_add J y₁.1 y₂.1)
  map_smul' c y := Subtype.ext (map_smul J c y.1)

/-- §2.3.2 (`main.tex:893-894`): `g(x) ∘ φ = φ ∘ f(x)` for all `x ∈ p`. -/
theorem intertwine_opG_opF_of_complexStructure (J : g ≃ₗ[ℝ] g)
    (hJ_theta : ∀ ξ : g, P.theta (J ξ) = -J (P.theta ξ))
    (hJ_ad : ∀ (x : P.p) (ξ : g), ⁅(x : g), J ξ⁆ = J ⁅(x : g), ξ⁆) (x : P.p) :
    (P.opG x).comp (P.complexStructureEquiv J hJ_theta).toLinearMap =
      (P.complexStructureEquiv J hJ_theta).toLinearMap.comp (P.opF x) := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  simp only [LinearMap.comp_apply, complexStructureEquiv, LinearMap.coe_mk, AddHom.coe_mk,
    P.coe_opG_apply, P.coe_opF_apply]
  rw [hJ_ad x y.1, hJ_ad x ⁅(x : g), y.1⁆]

/-- §2.3.2 (`main.tex:883-898`): `f(x)` and `g(x)` have the exact same characteristic polynomial for
every `x ∈ p` whenever `g = k ⊕ i k`. -/
theorem charpoly_opG_eq_charpoly_opF_of_complexStructure (J : g ≃ₗ[ℝ] g)
    (hJ_theta : ∀ ξ : g, P.theta (J ξ) = -J (P.theta ξ))
    (hJ_ad : ∀ (x : P.p) (ξ : g), ⁅(x : g), J ξ⁆ = J ⁅(x : g), ξ⁆) (x : P.p) :
    (P.opG x).charpoly = (P.opF x).charpoly := by
  let φ := P.complexStructureEquiv J hJ_theta
  have hconj : φ.conj (P.opF x) = P.opG x := by
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := φ.surjective z
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun (P.intertwine_opG_opF_of_complexStructure J hJ_theta hJ_ad x) y).symm
  rw [← hconj, LinearEquiv.charpoly_conj]

end SymmetricLiePair

/-! ### The Lie algebra $\mathfrak{gl}(n, \mathbb{C})$ as a real inner product Lie algebra -/

/-- Wrapper type for `Matrix (Fin n) (Fin n) ℂ` viewed as the real Lie algebra `gl(n, ℂ)` equipped
with the real Frobenius inner product `⟪X, Y⟫_ℝ = Re Tr(X Yᴴ)`. -/
@[ext]
structure GlComplex (n : ℕ) where
  /-- Underlying `n × n` complex matrix. -/
  mat : Matrix (Fin n) (Fin n) ℂ

namespace GlComplex

variable {n : ℕ}

instance instAddCommGroup : AddCommGroup (GlComplex n) where
  add X Y := ⟨X.mat + Y.mat⟩
  zero := ⟨0⟩
  neg X := ⟨-X.mat⟩
  sub X Y := ⟨X.mat - Y.mat⟩
  nsmul k X := ⟨k • X.mat⟩
  zsmul k X := ⟨k • X.mat⟩
  add_assoc X Y Z := GlComplex.ext (add_assoc X.mat Y.mat Z.mat)
  zero_add X := GlComplex.ext (zero_add X.mat)
  add_zero X := GlComplex.ext (add_zero X.mat)
  neg_add_cancel X := GlComplex.ext (neg_add_cancel X.mat)
  add_comm X Y := GlComplex.ext (add_comm X.mat Y.mat)
  sub_eq_add_neg X Y := GlComplex.ext (sub_eq_add_neg X.mat Y.mat)
  nsmul_zero X := GlComplex.ext (zero_smul ℕ X.mat)
  nsmul_succ k X := GlComplex.ext (succ_nsmul X.mat k)
  zsmul_zero' X := GlComplex.ext (zero_smul ℤ X.mat)
  zsmul_succ' k X := GlComplex.ext (SubNegMonoid.zsmul_succ' k X.mat)
  zsmul_neg' k X := GlComplex.ext (SubNegMonoid.zsmul_neg' k X.mat)

instance instModuleReal : Module ℝ (GlComplex n) where
  smul c X := ⟨(c : ℂ) • X.mat⟩
  one_smul X := GlComplex.ext (by
    change ((1 : ℝ) : ℂ) • X.mat = X.mat
    rw [Complex.ofReal_one, one_smul])
  mul_smul a b X := GlComplex.ext (by
    change ((a * b : ℝ) : ℂ) • X.mat = (a : ℂ) • ((b : ℂ) • X.mat)
    rw [Complex.ofReal_mul, mul_smul])
  smul_zero c := GlComplex.ext (smul_zero (c : ℂ))
  smul_add c X Y := GlComplex.ext (smul_add (c : ℂ) X.mat Y.mat)
  add_smul a b X := GlComplex.ext (by
    change ((a + b : ℝ) : ℂ) • X.mat = (a : ℂ) • X.mat + (b : ℂ) • X.mat
    rw [Complex.ofReal_add, add_smul])
  zero_smul X := GlComplex.ext (by
    change ((0 : ℝ) : ℂ) • X.mat = 0
    rw [Complex.ofReal_zero, zero_smul])

@[simp] theorem mat_zero : (0 : GlComplex n).mat = 0 := by rfl
@[simp] theorem mat_add (X Y : GlComplex n) : (X + Y).mat = X.mat + Y.mat := by rfl
@[simp] theorem mat_neg (X : GlComplex n) : (-X).mat = -X.mat := by rfl
@[simp] theorem mat_sub (X Y : GlComplex n) : (X - Y).mat = X.mat - Y.mat := by rfl
@[simp] theorem mat_smul (c : ℝ) (X : GlComplex n) : (c • X).mat = (c : ℂ) • X.mat := by rfl

instance instLieRing : LieRing (GlComplex n) where
  bracket X Y := ⟨X.mat * Y.mat - Y.mat * X.mat⟩
  add_lie X Y Z := GlComplex.ext (by
    change (X.mat + Y.mat) * Z.mat - Z.mat * (X.mat + Y.mat) =
      (X.mat * Z.mat - Z.mat * X.mat) + (Y.mat * Z.mat - Z.mat * Y.mat)
    noncomm_ring)
  lie_add X Y Z := GlComplex.ext (by
    change X.mat * (Y.mat + Z.mat) - (Y.mat + Z.mat) * X.mat =
      (X.mat * Y.mat - Y.mat * X.mat) + (X.mat * Z.mat - Z.mat * X.mat)
    noncomm_ring)
  lie_self X := GlComplex.ext (sub_self _)
  leibniz_lie X Y Z := GlComplex.ext (by
    change X.mat * (Y.mat * Z.mat - Z.mat * Y.mat) - (Y.mat * Z.mat - Z.mat * Y.mat) * X.mat =
      (X.mat * Y.mat - Y.mat * X.mat) * Z.mat - Z.mat * (X.mat * Y.mat - Y.mat * X.mat) +
      (Y.mat * (X.mat * Z.mat - Z.mat * X.mat) - (X.mat * Z.mat - Z.mat * X.mat) * Y.mat)
    noncomm_ring)

instance instLieAlgebra : LieAlgebra ℝ (GlComplex n) where
  lie_smul c X Y := GlComplex.ext (by
    change X.mat * ((c : ℂ) • Y.mat) - ((c : ℂ) • Y.mat) * X.mat =
      (c : ℂ) • (X.mat * Y.mat - Y.mat * X.mat)
    simp [smul_sub])

@[simp] theorem mat_lie (X Y : GlComplex n) :
    ⁅X, Y⁆.mat = X.mat * Y.mat - Y.mat * X.mat := by rfl

/-- Linear equivalence `GlComplex n ≃ₗ[ℝ] (Fin n → Fin n → ℝ × ℝ)` (`dim_ℝ gl(n, ℂ) = 2n²`). -/
def toRealCoordEquiv (n : ℕ) : GlComplex n ≃ₗ[ℝ] (Fin n → Fin n → ℝ × ℝ) where
  toFun X i j := ((X.mat i j).re, (X.mat i j).im)
  invFun f := ⟨Matrix.of fun i j ↦ ⟨(f i j).1, (f i j).2⟩⟩
  left_inv X := GlComplex.ext <| Matrix.ext fun i j ↦ Complex.eta (X.mat i j)
  right_inv f := funext fun i ↦ funext fun j ↦ Prod.ext rfl rfl
  map_add' X Y := funext fun i ↦ funext fun j ↦ rfl
  map_smul' c X := funext fun i ↦ funext fun j ↦ by
    simp [mat_smul]

instance instFiniteDimensional : FiniteDimensional ℝ (GlComplex n) :=
  FiniteDimensional.of_injective (toRealCoordEquiv n).toLinearMap (toRealCoordEquiv n).injective

theorem finrank_eq (n : ℕ) : Module.finrank ℝ (GlComplex n) = 2 * n ^ 2 := by
  rw [(toRealCoordEquiv n).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  have hrow : Module.finrank ℝ (Fin n → ℝ × ℝ) = 2 * n := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_prod, Module.finrank_self]
    ring
  rw [hrow, smul_eq_mul]
  ring

noncomputable instance instInnerProductCore : InnerProductSpace.Core ℝ (GlComplex n) where
  inner X Y := (Matrix.trace (X.mat * Y.matᴴ)).re
  conj_inner_symm X Y := by
    simp only [starRingEnd_apply, star_trivial]
    have htr : Matrix.trace (Y.mat * X.matᴴ) = star (Matrix.trace (X.mat * Y.matᴴ)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [htr, Complex.star_def, Complex.conj_re]
  re_inner_nonneg X := by
    simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  add_left X Y Z := by
    change (Matrix.trace ((X.mat + Y.mat) * Z.matᴴ)).re = _
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  smul_left X Y c := by
    change (Matrix.trace (((c : ℂ) • X.mat) * Y.matᴴ)).re = _
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, starRingEnd_apply, star_trivial]
  definite X hX := by
    change (Matrix.trace (X.mat * X.matᴴ)).re = 0 at hX
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum] at hX
    have hterm (i j : Fin n) :
        (X.mat i j * star (X.mat i j)).re = ‖X.mat i j‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hterm] at hX
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖X.mat i j‖).mp hX
    apply GlComplex.ext; apply Matrix.ext; intro i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖X.mat i k‖).mp
      (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (GlComplex n) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (GlComplex n) :=
  InnerProductSpace.ofCore _

noncomputable instance instNormedLieRing : TauCeti.NormedLieRing (GlComplex n) where
noncomputable instance instNormedLieAlgebra : TauCeti.NormedLieAlgebra ℝ (GlComplex n) where
noncomputable instance instInnerProductLieAlgebra :
    LieAlgebra.InnerProductLieAlgebra ℝ (GlComplex n) where

theorem inner_def (X Y : GlComplex n) :
    ⟪X, Y⟫_ℝ = (Matrix.trace (X.mat * Y.matᴴ)).re := by rfl

end GlComplex

/-! ### §2.3.2 The symmetric pair $(\mathfrak{gl}(n, \mathbb{C}), \mathfrak{u}(n))$ -/

/-- Cartan involution `θ(X) = -Xᴴ` on `GlComplex n`. -/
def glComplexTheta (n : ℕ) : GlComplex n ≃ₗ⁅ℝ⁆ GlComplex n where
  toFun X := ⟨-X.matᴴ⟩
  invFun X := ⟨-X.matᴴ⟩
  left_inv X := GlComplex.ext (by simp)
  right_inv X := GlComplex.ext (by simp)
  map_add' X Y := GlComplex.ext (by
    change -(X.mat + Y.mat)ᴴ = -X.matᴴ + -Y.matᴴ
    rw [Matrix.conjTranspose_add, neg_add])
  map_smul' c X := GlComplex.ext (by
    change -(((c : ℂ) • X.mat)ᴴ) = (c : ℂ) • (-X.matᴴ)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_neg])
  map_lie' {X Y} := GlComplex.ext (by
    change -(X.mat * Y.mat - Y.mat * X.mat)ᴴ = (-X.matᴴ) * (-Y.matᴴ) - (-Y.matᴴ) * (-X.matᴴ)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    noncomm_ring)

/-- The symmetric Lie pair `(gl(n, ℂ), u(n))` (`main.tex:851-865`). -/
noncomputable def glComplexPair (n : ℕ) : SymmetricLiePair (GlComplex n) :=
  SymmetricLiePair.ofInvariantBilin (glComplexTheta n)
    (fun X ↦ GlComplex.ext (by change -(-X.matᴴ)ᴴ = X.mat; simp))
    { toFun := fun X ↦
        { toFun := fun Y ↦ (Matrix.trace (X.mat * Y.mat)).re
          map_add' := fun Y Z ↦ by
            change (Matrix.trace (X.mat * (Y.mat + Z.mat))).re = _
            rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
          map_smul' := fun c Y ↦ by
            change (Matrix.trace (X.mat * ((c : ℂ) • Y.mat))).re = _
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ by
        change (Matrix.trace ((X₁.mat + X₂.mat) * Y.mat)).re = _
        rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]; rfl
      map_smul' := fun c X ↦ LinearMap.ext fun Y ↦ by
        change (Matrix.trace (((c : ℂ) • X.mat) * Y.mat)).re = _
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; rfl }
    (fun X Y Z ↦ by
      change (Matrix.trace ((X.mat * Y.mat - Y.mat * X.mat) * Z.mat)).re +
        (Matrix.trace (Y.mat * (X.mat * Z.mat - Z.mat * X.mat))).re = 0
      rw [← Complex.add_re, ← Matrix.trace_add]
      have heq : (X.mat * Y.mat - Y.mat * X.mat) * Z.mat +
          Y.mat * (X.mat * Z.mat - Z.mat * X.mat) =
          (X.mat * Y.mat) * Z.mat - Y.mat * (Z.mat * X.mat) := by noncomm_ring
      rw [heq, Matrix.trace_sub, ← Matrix.mul_assoc Y.mat Z.mat X.mat,
        Matrix.trace_mul_comm (Y.mat * Z.mat) X.mat, Matrix.mul_assoc, sub_self, Complex.zero_re])
    (fun X Y ↦ by
      change (Matrix.trace ((-X.matᴴ) * (-Y.matᴴ))).re = (Matrix.trace (X.mat * Y.mat)).re
      have hmul : (-X.matᴴ) * (-Y.matᴴ) = (Y.mat * X.mat)ᴴ := by
        rw [neg_mul_neg, Matrix.conjTranspose_mul]
      rw [hmul, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re,
        Matrix.trace_mul_comm])
    (fun X Y ↦ by
      change ⟪X, Y⟫_ℝ = -(Matrix.trace (X.mat * (-Y.matᴴ))).re
      rw [GlComplex.inner_def, mul_neg, Matrix.trace_neg, Complex.neg_re, neg_neg])

@[simp]
theorem glComplexPair_theta {n : ℕ} (X : GlComplex n) :
    (glComplexPair n).theta X = ⟨-X.matᴴ⟩ := by
  rfl

theorem mem_glComplex_kSub_iff {n : ℕ} {Z : GlComplex n} :
    Z ∈ (glComplexPair n).kSub ↔ Z.matᴴ = -Z.mat := by
  rw [SymmetricLiePair.mem_kSub, glComplexPair_theta]
  exact ⟨fun h ↦ neg_eq_iff_eq_neg.mp (congrArg GlComplex.mat h),
    fun h ↦ GlComplex.ext (by rw [h, neg_neg])⟩

theorem mem_glComplex_p_iff {n : ℕ} {X : GlComplex n} :
    X ∈ (glComplexPair n).p ↔ X.matᴴ = X.mat := by
  rw [SymmetricLiePair.mem_p, glComplexPair_theta]
  exact ⟨fun h ↦ neg_inj.mp (congrArg GlComplex.mat h),
    fun h ↦ GlComplex.ext (by change -X.matᴴ = -X.mat; rw [h])⟩

/-- Multiplication by `√(-1)` as a real-linear automorphism `J(X) = i X` of `gl(n, ℂ)`. -/
def glComplexI (n : ℕ) : GlComplex n ≃ₗ[ℝ] GlComplex n where
  toFun X := ⟨Complex.I • X.mat⟩
  invFun X := ⟨(-Complex.I) • X.mat⟩
  left_inv X := GlComplex.ext (by simp [smul_smul])
  right_inv X := GlComplex.ext (by simp [smul_smul])
  map_add' X Y := GlComplex.ext (by change Complex.I • (X.mat + Y.mat) = _; rw [smul_add]; rfl)
  map_smul' c X := GlComplex.ext (by
    change Complex.I • ((c : ℂ) • X.mat) = (c : ℂ) • (Complex.I • X.mat)
    rw [smul_comm])

theorem glComplexI_theta {n : ℕ} (ξ : GlComplex n) :
    (glComplexPair n).theta (glComplexI n ξ) = -glComplexI n ((glComplexPair n).theta ξ) :=
  GlComplex.ext <| by
    rw [glComplexPair_theta, glComplexPair_theta]
    change -(Complex.I • ξ.mat)ᴴ = -(Complex.I • (-ξ.matᴴ))
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]

theorem glComplexI_ad {n : ℕ} (x : (glComplexPair n).p) (ξ : GlComplex n) :
    ⁅(x : GlComplex n), glComplexI n ξ⁆ = glComplexI n ⁅(x : GlComplex n), ξ⁆ :=
  GlComplex.ext <| by
    change x.1.mat * (Complex.I • ξ.mat) - (Complex.I • ξ.mat) * x.1.mat =
      Complex.I • (x.1.mat * ξ.mat - ξ.mat * x.1.mat)
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

/-- §2.3.2 (`main.tex:892`): the real-linear bijection `φ : p ≃ₗ[ℝ] k`, `y ↦ i y`. -/
def glComplexPhi (n : ℕ) : (glComplexPair n).p ≃ₗ[ℝ] (glComplexPair n).kSub :=
  (glComplexPair n).complexStructureEquiv (glComplexI n) glComplexI_theta

/-- §2.3.2 (`main.tex:864`): `dim_ℝ k = n²` and `dim_ℝ p = n²`. -/
theorem finrank_glComplex_kSub_and_p (n : ℕ) :
    Module.finrank ℝ (glComplexPair n).kSub = n ^ 2 ∧
      Module.finrank ℝ (glComplexPair n).p = n ^ 2 := by
  have hsum := (glComplexPair n).finrank_eq_add
  rw [GlComplex.finrank_eq] at hsum
  have heq : Module.finrank ℝ (glComplexPair n).p = Module.finrank ℝ (glComplexPair n).kSub :=
    (glComplexPhi n).finrank_eq
  omega

/-- §2.3.2 (`main.tex:883-895`): `g(x) ∘ φ = φ ∘ f(x)` and `(opG x).charpoly = (opF x).charpoly`
for every Hermitian matrix `x ∈ p`. -/
theorem glComplex_charpoly_opG_eq_charpoly_opF {n : ℕ} (x : (glComplexPair n).p) :
    ((glComplexPair n).opG x).comp (glComplexPhi n).toLinearMap =
      (glComplexPhi n).toLinearMap.comp ((glComplexPair n).opF x) ∧
    ((glComplexPair n).opG x).charpoly = ((glComplexPair n).opF x).charpoly :=
  ⟨(glComplexPair n).intertwine_opG_opF_of_complexStructure (glComplexI n) glComplexI_theta
      glComplexI_ad x,
   (glComplexPair n).charpoly_opG_eq_charpoly_opF_of_complexStructure (glComplexI n)
      glComplexI_theta glComplexI_ad x⟩

/-! ### Cartan subspace $\mathfrak{a}$ and restricted root spaces (§2.3.2 & §2.6.2) -/

/-- Embedding `(Fin n → ℝ) →ₗ[ℝ] (glComplexPair n).p` sending `x` to `diag(x_1, ..., x_n)`. -/
def hermitianDiagMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (glComplexPair n).p where
  toFun x := ⟨⟨Matrix.diagonal fun i ↦ (x i : ℂ)⟩, by
    rw [mem_glComplex_p_iff]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]⟩
  map_add' x y := Subtype.ext <| GlComplex.ext <| by
    ext i j; by_cases hij : i = j <;> simp [hij]
  map_smul' c x := Subtype.ext <| GlComplex.ext <| by
    ext i j; by_cases hij : i = j <;> simp [hij]

theorem hermitianDiagMap_injective (n : ℕ) : Function.Injective (hermitianDiagMap n) := by
  intro x y hxy
  ext i
  have hmat := congrArg (fun u : (glComplexPair n).p ↦ u.1.mat i i) hxy
  simpa [hermitianDiagMap] using hmat

@[simp]
theorem hermitianDiagMap_mat {n : ℕ} (x : Fin n → ℝ) :
    (hermitianDiagMap n x).1.mat = Matrix.diagonal (fun i ↦ (x i : ℂ)) := by
  rfl

/-- The Cartan subspace `𝔞 ⊆ p` of real diagonal matrices (`main.tex:860-862`). -/
@[expose] def hermitianCartan (n : ℕ) : Submodule ℝ (glComplexPair n).p :=
  LinearMap.range (hermitianDiagMap n)

/-- Linear equivalence `(Fin n → ℝ) ≃ₗ[ℝ] hermitianCartan n`. -/
noncomputable def hermitianCartanEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] hermitianCartan n :=
  LinearEquiv.ofInjective (hermitianDiagMap n) (hermitianDiagMap_injective n)

/-- §2.3.2 (`main.tex:864`): `dim_ℝ 𝔞 = n`. -/
theorem finrank_hermitianCartan (n : ℕ) : Module.finrank ℝ (hermitianCartan n) = n := by
  rw [← (hermitianCartanEquiv n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- `hermitianCartan n` is a Cartan subspace of `(glComplexPair n).p`. -/
theorem isCartanSubspace_hermitianCartan (n : ℕ) :
    (glComplexPair n).IsCartanSubspace (hermitianCartan n) := by
  have hab : (glComplexPair n).IsAbelianSubspace (hermitianCartan n) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    apply GlComplex.ext
    change Matrix.diagonal (fun i ↦ (x i : ℂ)) * Matrix.diagonal (fun i ↦ (y i : ℂ)) -
      Matrix.diagonal (fun i ↦ (y i : ℂ)) * Matrix.diagonal (fun i ↦ (x i : ℂ)) = 0
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp [mul_comm]
  refine ⟨hab, fun b hb hab_le ↦ le_antisymm hab_le fun Y hY ↦ ?_⟩
  let x₀ : Fin n → ℝ := fun i ↦ (i : ℝ)
  have hx₀ : hermitianDiagMap n x₀ ∈ b := hab_le ⟨x₀, rfl⟩
  have hcomm := congrArg GlComplex.mat (hb _ hx₀ Y hY)
  change Matrix.diagonal (fun i ↦ (x₀ i : ℂ)) * Y.1.mat -
    Y.1.mat * Matrix.diagonal (fun i ↦ (x₀ i : ℂ)) = 0 at hcomm
  have hoff : ∀ i j : Fin n, i ≠ j → Y.1.mat i j = 0 := fun i j hij ↦ by
    have hij' := congrFun (congrFun hcomm i) j
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.zero_apply] at hij'
    have hsub : ((x₀ i : ℂ) - (x₀ j : ℂ)) * Y.1.mat i j = 0 := by linear_combination hij'
    have hne : (x₀ i : ℂ) - (x₀ j : ℂ) ≠ 0 := sub_ne_zero.mpr <| by
      dsimp only [x₀]
      exact_mod_cast (show (i : ℕ) ≠ (j : ℕ) from Fin.val_ne_of_ne hij)
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hY_herm : Y.1.matᴴ = Y.1.mat := mem_glComplex_p_iff.mp Y.2
  refine ⟨fun i ↦ (Y.1.mat i i).re, Subtype.ext <| GlComplex.ext <| Matrix.ext fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    have hdiag := congrFun (congrFun hY_herm i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hdiag
    have him : (Y.1.mat i i).im = 0 := Complex.conj_eq_iff_im.mp hdiag
    rw [hermitianDiagMap_mat, Matrix.diagonal_apply_eq]
    exact ((Complex.re_add_im (Y.1.mat i i)).symm.trans (by simp [him])).symm
  · rw [hermitianDiagMap_mat, Matrix.diagonal_apply_ne _ hij, hoff i j hij]

/-- Root linear form `λ_{ij}` on `hermitianCartan n`: `λ_{ij}(diag(x)) = x i - x j`. -/
noncomputable def hermitianRootForm {n : ℕ} (i j : Fin n) :
    Module.Dual ℝ (hermitianCartan n) where
  toFun u := (u.1.1.mat i i).re - (u.1.1.mat j j).re
  map_add' u v := by change (u.1.1.mat i i + v.1.1.mat i i).re - _ = _; simp; ring
  map_smul' c u := by
    change (((c : ℂ) * u.1.1.mat i i).re - ((c : ℂ) * u.1.1.mat j j).re) = _
    simp [mul_sub]

@[simp]
theorem hermitianRootForm_diag {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    hermitianRootForm i j ⟨hermitianDiagMap n x, ⟨x, rfl⟩⟩ = x i - x j := by
  simp [hermitianRootForm, hermitianDiagMap]

theorem hermitianRootForm_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    hermitianRootForm i j ≠ 0 := by
  intro h0
  have h := LinearMap.congr_fun h0 ⟨hermitianDiagMap n (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩
  simp [hermitianRootForm_diag, hij.symm] at h

/-- Matrix unit `E_{ij}` in `GlComplex n`. -/
def glComplexSingle {n : ℕ} (i j : Fin n) (z : ℂ) : GlComplex n :=
  ⟨Matrix.single i j z⟩

/-- §2.6.2 (`main.tex:1203-1204`): for `i ≠ j`, `g_{λ_{ij}} = {c E_{ij} | c ∈ ℂ}`. -/
theorem mem_hermitianRootSpace_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) (ξ : GlComplex n) :
    ξ ∈ (glComplexPair n).rootSpace (hermitianCartan n) (hermitianRootForm i j) ↔
      ∃ z : ℂ, ξ = glComplexSingle i j z := by
  rw [(glComplexPair n).mem_rootSpace_iff]
  constructor
  · intro h
    refine ⟨ξ.mat i j, GlComplex.ext <| Matrix.ext fun r s ↦ ?_⟩
    by_cases hrs : i = r ∧ j = s
    · rcases hrs with ⟨rfl, rfl⟩
      simp [glComplexSingle]
    · have hsingle : (glComplexSingle i j (ξ.mat i j)).mat r s = 0 := by
        simp only [glComplexSingle, Matrix.single, Matrix.of_apply]
        exact ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hrs
      rw [hsingle]
      let x₀ : Fin n → ℝ := fun k ↦ if k = i then 3 else if k = j then 1 else 0
      have heq := congrFun (congrFun (congrArg GlComplex.mat
        (h ⟨hermitianDiagMap n x₀, ⟨x₀, rfl⟩⟩)) r) s
      simp only [GlComplex.mat_lie, GlComplex.mat_smul, hermitianRootForm_diag,
        hermitianDiagMap_mat, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.smul_apply, smul_eq_mul] at heq
      have hdiff : (((x₀ r - x₀ s : ℝ) - (x₀ i - x₀ j) : ℝ) : ℂ) * ξ.mat r s = 0 := by
        push_cast at heq ⊢; linear_combination heq
      have hne : ((x₀ r - x₀ s : ℝ) - (x₀ i - x₀ j) : ℝ) ≠ 0 := by
        have hxij : x₀ i - x₀ j = 2 := by simp [x₀, hij.symm]; norm_num
        rw [hxij]
        have hxr : x₀ r = 3 ∧ r = i ∨ x₀ r = 1 ∧ r = j ∨ x₀ r = 0 := by
          dsimp only [x₀]; split_ifs with h1 h2
          · exact Or.inl ⟨rfl, h1⟩
          · exact Or.inr (Or.inl ⟨rfl, h2⟩)
          · exact Or.inr (Or.inr rfl)
        have hxs : x₀ s = 3 ∧ s = i ∨ x₀ s = 1 ∧ s = j ∨ x₀ s = 0 := by
          dsimp only [x₀]; split_ifs with h1 h2
          · exact Or.inl ⟨rfl, h1⟩
          · exact Or.inr (Or.inl ⟨rfl, h2⟩)
          · exact Or.inr (Or.inr rfl)
        rcases hxr with ⟨hr3, hri⟩ | ⟨hr1, _⟩ | hr0 <;>
          rcases hxs with ⟨hs3, _⟩ | ⟨hs1, hsj⟩ | hs0
        · rw [hr3, hs3]; norm_num
        · exact absurd ⟨hri.symm, hsj.symm⟩ hrs
        · rw [hr3, hs0]; norm_num
        · rw [hr1, hs3]; norm_num
        · rw [hr1, hs1]; norm_num
        · rw [hr1, hs0]; norm_num
        · rw [hr0, hs3]; norm_num
        · rw [hr0, hs1]; norm_num
        · rw [hr0, hs0]; norm_num
      exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr hne)
  · rintro ⟨z, rfl⟩ ⟨_, ⟨x, rfl⟩⟩
    apply GlComplex.ext; apply Matrix.ext; intro r s
    simp only [GlComplex.mat_lie, GlComplex.mat_smul, hermitianRootForm_diag,
      hermitianDiagMap_mat, glComplexSingle, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
    by_cases hrs : i = r ∧ j = s
    · rcases hrs with ⟨rfl, rfl⟩
      simp; ring
    · simp [hrs]

/-- §2.6.2 (`main.tex:1204`): every root `λ_{ij}` (`i ≠ j`) of `(gl(n, ℂ), u(n))` has multiplicity
`μ(λ_{ij}) = 2`. -/
theorem multiplicity_hermitianRootForm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (glComplexPair n).multiplicity (hermitianCartan n) (hermitianRootForm i j) = 2 := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ]
      (glComplexPair n).rootSpace (hermitianCartan n) (hermitianRootForm i j) :=
    { toFun := fun p ↦ ⟨glComplexSingle i j ⟨p.1, p.2⟩,
        (mem_hermitianRootSpace_iff hij _).mpr ⟨⟨p.1, p.2⟩, rfl⟩⟩
      invFun := fun ξ ↦ ((ξ.1.mat i j).re, (ξ.1.mat i j).im)
      left_inv := fun p ↦ by simp [glComplexSingle]
      right_inv := fun ξ ↦ by
        obtain ⟨z, hz⟩ := (mem_hermitianRootSpace_iff hij ξ.1).mp ξ.2
        apply Subtype.ext
        change glComplexSingle i j ⟨(ξ.1.mat i j).re, (ξ.1.mat i j).im⟩ = ξ.1
        rw [hz]
        have hzij : (glComplexSingle i j z).mat i j = z := by simp [glComplexSingle]
        rw [hzij, Complex.eta z]
      map_add' := fun p q ↦ Subtype.ext <| GlComplex.ext <| Matrix.ext fun r s ↦ by
        change (glComplexSingle i j ⟨p.1 + q.1, p.2 + q.2⟩).mat r s =
          (glComplexSingle i j ⟨p.1, p.2⟩).mat r s + (glComplexSingle i j ⟨q.1, q.2⟩).mat r s
        by_cases hrs : i = r ∧ j = s <;>
          simp [glComplexSingle, Matrix.single, Matrix.of_apply, hrs, Complex.ext_iff]
      map_smul' := fun c p ↦ Subtype.ext <| GlComplex.ext <| Matrix.ext fun r s ↦ by
        change (glComplexSingle i j ⟨c * p.1, c * p.2⟩).mat r s =
          ((c : ℂ) * (glComplexSingle i j ⟨p.1, p.2⟩).mat r s)
        by_cases hrs : i = r ∧ j = s <;>
          simp [glComplexSingle, Matrix.single, Matrix.of_apply, hrs, Complex.ext_iff] }
  change Module.finrank ℝ
    ((glComplexPair n).rootSpace (hermitianCartan n) (hermitianRootForm i j)) = 2
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Real symmetric off-diagonal unit `E'_{ij} = E_{ij} + E_{ji} ∈ p` (`main.tex:1205`). -/
def hermitianSymmUnit {n : ℕ} (i j : Fin n) : (glComplexPair n).p :=
  ⟨⟨Matrix.single i j 1 + Matrix.single j i 1⟩, by
    rw [mem_glComplex_p_iff]
    apply Matrix.ext; intro r s
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.single, Matrix.of_apply,
      and_comm]
    split_ifs <;> simp [add_comm]⟩

/-- Imaginary skew-symmetric off-diagonal unit `i E''_{ij} = i (E_{ij} - E_{ji}) ∈ p`
(`main.tex:1205-1207`). -/
def hermitianSkewImagUnit {n : ℕ} (i j : Fin n) : (glComplexPair n).p :=
  ⟨⟨Matrix.single i j Complex.I - Matrix.single j i Complex.I⟩, by
    rw [mem_glComplex_p_iff]
    apply Matrix.ext; intro r s
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply,
      and_comm]
    split_ifs <;> simp⟩

/-- §2.6.2 (`main.tex:1206-1207`): for `i ≠ j`, `p_{λ_{ij}} = ℝ E'_{ij} ⊕ ℝ (i E''_{ij})`. -/
theorem mem_hermitianPRootSpace_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (y : (glComplexPair n).p) :
    y ∈ (glComplexPair n).pRootSpace (hermitianCartan n) (hermitianRootForm i j) ↔
      ∃ a b : ℝ, y = a • hermitianSymmUnit i j + b • hermitianSkewImagUnit i j := by
  constructor
  · intro hy
    have hsup : (y : GlComplex n) ∈
        (glComplexPair n).rootSpace (hermitianCartan n) (hermitianRootForm i j) ⊔
          (glComplexPair n).rootSpace (hermitianCartan n) (-hermitianRootForm i j) :=
      (glComplexPair n).mem_rootSpace_sup_neg_of_ad_sq
        (isCartanSubspace_hermitianCartan n).isAbelian (hermitianRootForm i j) fun x ↦ by
          simpa [SymmetricLiePair.coe_opF_apply] using congrArg Subtype.val (hy x)
    have hneg : -hermitianRootForm i j = hermitianRootForm j i := by
      apply LinearMap.ext; intro ⟨_, ⟨x, rfl⟩⟩; simp [hermitianRootForm_diag]
    rw [hneg] at hsup
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hsum⟩ := Submodule.mem_sup.mp hsup
    obtain ⟨z₁, rfl⟩ := (mem_hermitianRootSpace_iff hij ξ₁).mp hξ₁
    obtain ⟨z₂, rfl⟩ := (mem_hermitianRootSpace_iff hij.symm ξ₂).mp hξ₂
    have hy_mat : y.1.mat = (glComplexSingle i j z₁ + glComplexSingle j i z₂).mat :=
      congrArg GlComplex.mat hsum.symm
    have hy_herm : y.1.matᴴ = y.1.mat := mem_glComplex_p_iff.mp y.2
    have hji := congrFun (congrFun hy_herm j) i
    rw [hy_mat] at hji
    simp only [Matrix.conjTranspose_apply, GlComplex.mat_add, glComplexSingle, Matrix.add_apply,
      Matrix.single, Matrix.of_apply, hij, hij.symm, and_self, ↓reduceIte, add_zero,
      zero_add, Complex.star_def] at hji
    refine ⟨z₁.re, z₁.im, Subtype.ext <| GlComplex.ext <| Matrix.ext fun r s ↦ ?_⟩
    rw [hy_mat, ← hji]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, GlComplex.mat_add,
      GlComplex.mat_smul, hermitianSymmUnit, hermitianSkewImagUnit, glComplexSingle,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; exact hij (h1.1.trans h2.1.symm)
    · apply Complex.ext <;> simp
    · apply Complex.ext <;> simp
    · simp
  · rintro ⟨a, b, rfl⟩
    have h1 : hermitianSymmUnit i j ∈
        (glComplexPair n).pRootSpace (hermitianCartan n) (hermitianRootForm i j) := by
      have hp := ((glComplexPair n).projP_and_projK_mem_of_mem_rootSpace (hermitianCartan n)
        (hermitianRootForm i j) ((mem_hermitianRootSpace_iff hij _).mpr ⟨2, rfl⟩)).1
      suffices heq : (glComplexPair n).projP (glComplexSingle i j 2) = hermitianSymmUnit i j from
        heq ▸ hp
      apply Subtype.ext; apply GlComplex.ext; apply Matrix.ext; intro r s
      have hval := congrFun (congrFun (congrArg GlComplex.mat
        ((glComplexPair n).coe_projP_apply (glComplexSingle i j 2))) r) s
      rw [hval]
      simp only [glComplexPair_theta, GlComplex.mat_smul, GlComplex.mat_sub, hermitianSymmUnit,
        glComplexSingle, sub_neg_eq_add, Matrix.smul_apply, Matrix.add_apply,
        Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply, and_comm]
      split_ifs <;> simp; norm_num
    have h2 : hermitianSkewImagUnit i j ∈
        (glComplexPair n).pRootSpace (hermitianCartan n) (hermitianRootForm i j) := by
      have hp := ((glComplexPair n).projP_and_projK_mem_of_mem_rootSpace (hermitianCartan n)
        (hermitianRootForm i j) ((mem_hermitianRootSpace_iff hij _).mpr ⟨2 * Complex.I, rfl⟩)).1
      suffices heq :
          (glComplexPair n).projP (glComplexSingle i j (2 * Complex.I)) =
            hermitianSkewImagUnit i j from heq ▸ hp
      apply Subtype.ext; apply GlComplex.ext; apply Matrix.ext; intro r s
      have hval := congrFun (congrFun (congrArg GlComplex.mat
        ((glComplexPair n).coe_projP_apply (glComplexSingle i j (2 * Complex.I)))) r) s
      rw [hval]
      simp only [glComplexPair_theta, GlComplex.mat_smul, GlComplex.mat_sub, hermitianSkewImagUnit,
        glComplexSingle, sub_neg_eq_add, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply, and_comm]
      split_ifs <;> apply Complex.ext <;> simp
    exact Submodule.add_mem _ (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2)

/-- §2.6.2 (`main.tex:1209-1210`): `𝔪 = centralizerK(𝔞)` consists precisely of imaginary diagonal
matrices `diag(i y_1, ..., i y_n)`, hence has real dimension `n`. -/
theorem mem_hermitianCentralizerK_iff {n : ℕ} (z : (glComplexPair n).kSub) :
    z ∈ (glComplexPair n).centralizerK (hermitianCartan n) ↔
      ∃ y : Fin n → ℝ, z.1.mat = Matrix.diagonal fun i ↦ Complex.I * (y i : ℂ) := by
  constructor
  · intro hz
    have hoff : ∀ i j : Fin n, i ≠ j → z.1.mat i j = 0 := fun i j hij ↦ by
      have heq := congrFun (congrFun (congrArg GlComplex.mat
        (hz ⟨hermitianDiagMap n (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩)) i) j
      simp only [GlComplex.mat_lie, hermitianDiagMap_mat, Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm,
        Complex.ofReal_one, Complex.ofReal_zero, one_mul, mul_zero, sub_zero,
        GlComplex.mat_zero, Matrix.zero_apply] at heq
      exact heq
    have hskew : z.1.matᴴ = -z.1.mat := mem_glComplex_kSub_iff.mp z.2
    refine ⟨fun i ↦ (z.1.mat i i).im, Matrix.ext fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hd := congrFun (congrFun hskew i) i
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at hd
      have hre : (z.1.mat i i).re = 0 := by
        have := congrArg Complex.re hd
        simp only [Complex.conj_re, Complex.neg_re] at this
        linarith
      apply Complex.ext <;> simp [hre]
    · simp [hij, hoff i j hij]
  · rintro ⟨y, hy⟩ ⟨_, ⟨x, rfl⟩⟩
    apply GlComplex.ext
    change Matrix.diagonal (fun i ↦ (x i : ℂ)) * z.1.mat -
      z.1.mat * Matrix.diagonal (fun i ↦ (x i : ℂ)) = 0
    rw [hy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp [mul_comm]

/-- §2.6.2 (`main.tex:1209-1216`): `dim_ℝ 𝔪 = n`, so `𝔪 ≠ ⊥` for `n ≥ 1` (not maximal rank) and
`dim_ℝ (𝔪 ⊕ 𝔞) = 2n`. -/
theorem finrank_hermitianCentralizerK (n : ℕ) :
    Module.finrank ℝ ((glComplexPair n).centralizerK (hermitianCartan n)) = n := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (glComplexPair n).centralizerK (hermitianCartan n) :=
    { toFun := fun y ↦ ⟨⟨⟨Matrix.diagonal fun i ↦ Complex.I * (y i : ℂ)⟩, by
        rw [mem_glComplex_kSub_iff]
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]⟩,
        (mem_hermitianCentralizerK_iff _).mpr ⟨y, rfl⟩⟩
      invFun := fun z i ↦ (z.1.1.mat i i).im
      left_inv := fun y ↦ funext fun i ↦ by simp
      right_inv := fun z ↦ by
        obtain ⟨y, hy⟩ := (mem_hermitianCentralizerK_iff z.1).mp z.2
        apply Subtype.ext; apply Subtype.ext; apply GlComplex.ext
        rw [hy]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [hy]
        · simp [hij]
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| Subtype.ext <| GlComplex.ext <| by
        ext i j; by_cases hij : i = j <;> simp [hij, mul_add]
      map_smul' := fun c y ↦ Subtype.ext <| Subtype.ext <| GlComplex.ext <| by
        ext i j; by_cases hij : i = j <;> simp [hij, mul_left_comm] }
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem hermitianCentralizerK_ne_bot {n : ℕ} (hn : 1 ≤ n) :
    (glComplexPair n).centralizerK (hermitianCartan n) ≠ ⊥ := by
  intro hbot
  have h := finrank_hermitianCentralizerK n
  rw [hbot, finrank_bot] at h
  omega

/-- §2.6.2 (`main.tex:1214-1216`): `dim_ℝ (𝔪 ⊕ 𝔞) = 2n`. -/
theorem finrank_hermitianRootSpace_zero (n : ℕ) :
    Module.finrank ℝ ((glComplexPair n).rootSpace (hermitianCartan n) 0) = 2 * n := by
  rw [(glComplexPair n).finrank_rootSpace_zero (isCartanSubspace_hermitianCartan n),
    finrank_hermitianCentralizerK, finrank_hermitianCartan, two_mul]

/-- The set of all restricted roots of `(gl(n, ℂ), u(n))` equals `{λ_{ij} | i ≠ j}`. -/
theorem hermitianRoots_eq (n : ℕ) [DecidableEq (Module.Dual ℝ (hermitianCartan n))] :
    (glComplexPair n).roots (hermitianCartan n) (isCartanSubspace_hermitianCartan n).isAbelian =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).image
        (fun p ↦ hermitianRootForm p.1 p.2) := by
  ext lam
  rw [(glComplexPair n).mem_roots_iff, Finset.mem_image]
  constructor
  · rintro ⟨hlam0, hne_bot⟩
    obtain ⟨ξ, hξ, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    rw [(glComplexPair n).mem_rootSpace_iff] at hξ
    have hex : ∃ i j : Fin n, ξ.mat i j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hξ0 (GlComplex.ext (Matrix.ext hall))
    obtain ⟨i, j, hij_ne⟩ := hex
    have hij : i ≠ j := by
      rintro rfl
      apply hlam0
      apply LinearMap.ext
      intro ⟨_, ⟨x, rfl⟩⟩
      have heq := congrFun (congrFun (congrArg GlComplex.mat
        (hξ ⟨hermitianDiagMap n x, ⟨x, rfl⟩⟩)) i) i
      simp only [GlComplex.mat_lie, GlComplex.mat_smul, hermitianDiagMap_mat, Matrix.sub_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at heq
      rw [mul_comm (ξ.mat i i), sub_self] at heq
      have h0 := (mul_eq_zero.mp heq.symm).resolve_right hij_ne
      exact Complex.ofReal_eq_zero.mp h0
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i,
      Finset.mem_univ j⟩, hij⟩, ?_⟩
    apply LinearMap.ext
    intro ⟨_, ⟨x, rfl⟩⟩
    have heq := congrFun (congrFun (congrArg GlComplex.mat
      (hξ ⟨hermitianDiagMap n x, ⟨x, rfl⟩⟩)) i) j
    simp only [GlComplex.mat_lie, GlComplex.mat_smul, hermitianDiagMap_mat, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at heq
    have hdiff : (((x i - x j : ℝ) : ℂ) - (lam ⟨hermitianDiagMap n x, ⟨x, rfl⟩⟩ : ℂ)) *
        ξ.mat i j = 0 := by
      push_cast; linear_combination heq
    have hval := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hij_ne)
    rw [hermitianRootForm_diag]
    exact Complex.ofReal_injective hval
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    have hij : i ≠ j := (Finset.mem_filter.mp hp).2
    refine ⟨hermitianRootForm_ne_zero hij, ?_⟩
    intro hbot
    have hdim := multiplicity_hermitianRootForm hij
    change Module.finrank ℝ _ = 2 at hdim
    rw [hbot, finrank_bot] at hdim
    omega

/-- Upper-triangular positive root system `Δ₊ = {λ_{ij} | i < j}` for `(gl(n, ℂ), u(n))`. -/
noncomputable def hermitianPositiveRoots (n : ℕ) : Finset (Module.Dual ℝ (hermitianCartan n)) :=
  let _ : DecidableEq (Module.Dual ℝ (hermitianCartan n)) := Classical.decEq _
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
    (fun p ↦ hermitianRootForm p.1 p.2)

theorem hermitianRootForm_inj_on_lt {n : ℕ} {p q : Fin n × Fin n}
    (hp : p.1 < p.2) (hq : q.1 < q.2)
    (heq : hermitianRootForm p.1 p.2 = hermitianRootForm q.1 q.2) : p = q := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  dsimp only at hp hq heq
  have hval (x : Fin n → ℝ) : x p1 - x p2 = x q1 - x q2 := by
    simpa [hermitianRootForm_diag] using
      LinearMap.congr_fun heq ⟨hermitianDiagMap n x, ⟨x, rfl⟩⟩
  have hp1 : p1 = q1 := by
    by_contra hne
    have h1 := hval (Pi.single p1 1)
    by_cases hpq2 : p1 = q2
    · rw [hpq2] at h1
      have hne12 : q1 ≠ q2 := hq.ne
      have hnep2 : p2 ≠ q2 := by omega
      simp [hne12, hnep2] at h1
      linarith
    · simp [hp.ne.symm, Ne.symm hne, Ne.symm hpq2] at h1
  subst hp1
  have hp2 : p2 = q2 := by
    by_contra hne
    have h1 := hval (Pi.single p2 1)
    simp [hp.ne, Ne.symm hne] at h1
  exact Prod.ext rfl hp2

theorem isPositiveSystem_hermitianPositiveRoots (n : ℕ) :
    (glComplexPair n).IsPositiveSystem (hermitianCartan n)
      (isCartanSubspace_hermitianCartan n).isAbelian (hermitianPositiveRoots n) := by
  let _ : DecidableEq (Module.Dual ℝ (hermitianCartan n)) := Classical.decEq _
  have hpos_def : hermitianPositiveRoots n =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
        (fun p ↦ hermitianRootForm p.1 p.2) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro lam hlam
    rw [hpos_def, Finset.mem_image] at hlam
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := hlam
    have hij : i < j := (Finset.mem_filter.mp hp).2
    rw [hermitianRoots_eq n, Finset.mem_image]
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i,
      Finset.mem_univ j⟩, hij.ne⟩, rfl⟩
  · intro lam hlam hneg
    rw [hpos_def, Finset.mem_image] at hlam hneg
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := hlam
    obtain ⟨⟨r, s⟩, hq, hneg_eq⟩ := hneg
    have hij : i < j := (Finset.mem_filter.mp hp).2
    have hrs : r < s := (Finset.mem_filter.mp hq).2
    let x₀ : Fin n → ℝ := fun k ↦ -(k : ℝ)
    have hx := LinearMap.congr_fun hneg_eq ⟨hermitianDiagMap n x₀, ⟨x₀, rfl⟩⟩
    simp only [LinearMap.neg_apply, hermitianRootForm_diag, x₀] at hx
    have hi_lt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hr_lt : (r : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hrs
    linarith
  · intro lam hlam
    have hm := (glComplexPair n).mem_roots_iff (hermitianCartan n)
      (isCartanSubspace_hermitianCartan n).isAbelian lam |>.mp hlam
    have hlam' : lam ∈ ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).image
        (fun p ↦ hermitianRootForm p.1 p.2) := by
      rw [← hermitianRoots_eq n]
      exact ((glComplexPair n).mem_roots_iff _ _ lam).mpr hm
    rw [Finset.mem_image] at hlam'
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := hlam'
    have hij : i ≠ j := (Finset.mem_filter.mp hp).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · left
      rw [hpos_def, Finset.mem_image]
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i,
        Finset.mem_univ j⟩, hlt⟩, rfl⟩
    · right
      rw [hpos_def, Finset.mem_image]
      refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j,
        Finset.mem_univ i⟩, hgt⟩, ?_⟩
      apply LinearMap.ext
      intro ⟨_, ⟨x, rfl⟩⟩
      simp [hermitianRootForm_diag]

/-- §2.3.2 (`main.tex:886`): for `x = diag(λ_1, ..., λ_n)`, both `f(x)` and `g(x)` have
characteristic polynomial `t^n ∏_{i < j} (t - (λ_i - λ_j)^2)^2`. -/
theorem hermitianCharpoly_opF_and_opG {n : ℕ} (x : Fin n → ℝ) :
    ((glComplexPair n).opF (hermitianDiagMap n x)).charpoly =
      Polynomial.X ^ n *
        ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (Polynomial.X - Polynomial.C ((x p.1 - x p.2) ^ 2)) ^ 2 ∧
    ((glComplexPair n).opG (hermitianDiagMap n x)).charpoly =
      Polynomial.X ^ n *
        ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (Polynomial.X - Polynomial.C ((x p.1 - x p.2) ^ 2)) ^ 2 := by
  classical
  let xCartan : hermitianCartan n := ⟨hermitianDiagMap n x, ⟨x, rfl⟩⟩
  have hF := (glComplexPair n).charpoly_opF_eq (isCartanSubspace_hermitianCartan n)
    (isPositiveSystem_hermitianPositiveRoots n) xCartan
  rw [finrank_hermitianCartan] at hF
  have hprod :
      ∏ lam ∈ hermitianPositiveRoots n,
        (Polynomial.X - Polynomial.C ((lam xCartan) ^ 2)) ^
          (glComplexPair n).multiplicity (hermitianCartan n) lam =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (Polynomial.X - Polynomial.C ((x p.1 - x p.2) ^ 2)) ^ 2 := by
    dsimp only [hermitianPositiveRoots]
    rw [Finset.prod_image fun p hp q hq heq ↦
      hermitianRootForm_inj_on_lt (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 heq]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [multiplicity_hermitianRootForm hlt.ne]
    simp [xCartan, hermitianRootForm_diag]
  rw [hprod] at hF
  exact ⟨hF, ((glComplex_charpoly_opG_eq_charpoly_opF (hermitianDiagMap n x)).2).trans hF⟩

/-- §2.3.2, §2.6.2, §2.9.4 (`main.tex:888, 1212, 1568`): on `x = diag(x_1, ..., x_n)`,
`D(x) = ∏_{i < j} (x_i - x_j)^4`. -/
theorem hermitianDiscriminant_diag {n : ℕ} (x : Fin n → ℝ) :
    (glComplexPair n).discriminant (hermitianCartan n) (hermitianDiagMap n x) =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (x p.1 - x p.2) ^ 4 := by
  classical
  let xCartan : hermitianCartan n := ⟨hermitianDiagMap n x, ⟨x, rfl⟩⟩
  have hD := (glComplexPair n).discriminant_eq_prod_roots (isCartanSubspace_hermitianCartan n)
    (isPositiveSystem_hermitianPositiveRoots n) xCartan
  dsimp only [hermitianPositiveRoots] at hD
  rw [hD, Finset.prod_image fun p hp q hq heq ↦
    hermitianRootForm_inj_on_lt (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 heq]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rw [multiplicity_hermitianRootForm hlt.ne]
  simp [xCartan, hermitianRootForm_diag]

/-! ### §2.9.4 Trace invariants, Vandermonde Jacobian, and §2.10 non-equality `J² ≠ D` -/

/-- For any Hermitian matrix `X ∈ p` and `k : ℕ`, `Tr(X^k)` has zero imaginary part
(`main.tex:1557-1558`). -/
theorem hermitian_trace_pow_im_eq_zero {n : ℕ} (X : (glComplexPair n).p) (k : ℕ) :
    (Matrix.trace (X.1.mat ^ k)).im = 0 := by
  have hXh : X.1.matᴴ = X.1.mat := mem_glComplex_p_iff.mp X.2
  have hpow : (X.1.mat ^ k)ᴴ = X.1.mat ^ k := by
    rw [Matrix.conjTranspose_pow, hXh]
  have htr : star (Matrix.trace (X.1.mat ^ k)) = Matrix.trace (X.1.mat ^ k) := by
    rw [← Matrix.trace_conjTranspose, hpow]
  exact Complex.conj_eq_iff_im.mp htr

/-- Fundamental `U(n)`-invariant trace functions `p_j(X) = (1 / (j + 1)) Re Tr(X^{j + 1})` on
Hermitian matrices (`j : Fin n`, `main.tex:1557`). -/
noncomputable def hermitianTraceFun {n : ℕ} (j : Fin n) (X : (glComplexPair n).p) : ℝ :=
  (1 / ((j : ℝ) + 1)) * (Matrix.trace (X.1.mat ^ ((j : ℕ) + 1))).re

/-- Restricted power-sum polynomials `q_j = (1 / (j + 1)) ∑_i X_i^{j + 1}` on `ℝⁿ`
(`main.tex:1469-1470, 1559-1560`). -/
noncomputable def powerSumMvPoly {n : ℕ} (j : Fin n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (1 / ((j : ℝ) + 1)) * ∑ i : Fin n, MvPolynomial.X i ^ ((j : ℕ) + 1)

theorem powerSumMvPoly_def {n : ℕ} (j : Fin n) :
    powerSumMvPoly j =
      MvPolynomial.C (1 / ((j : ℝ) + 1)) * ∑ i : Fin n, MvPolynomial.X i ^ ((j : ℕ) + 1) := by
  rfl

theorem hermitianTraceFun_diag {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    hermitianTraceFun j (hermitianDiagMap n x) = MvPolynomial.eval x (powerSumMvPoly j) := by
  simp only [hermitianTraceFun, hermitianDiagMap_mat, Matrix.diagonal_pow, Pi.pow_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_pow,
    Complex.re_sum, Complex.ofReal_re, powerSumMvPoly, map_mul, MvPolynomial.eval_C, map_sum,
    map_pow, MvPolynomial.eval_X]

theorem pderiv_powerSumMvPoly {n : ℕ} (i j : Fin n) :
    MvPolynomial.pderiv i (powerSumMvPoly j) = MvPolynomial.X i ^ (j : ℕ) := by
  simp only [powerSumMvPoly, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    map_sum]
  rw [Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, Nat.add_sub_cancel]
    have hne : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hmul : MvPolynomial.C (1 / ((j : ℝ) + 1)) *
        (((j : ℕ) + 1 : ℕ) : MvPolynomial (Fin n) ℝ) = 1 := by
      have hcast : (((j : ℕ) + 1 : ℕ) : MvPolynomial (Fin n) ℝ) =
          MvPolynomial.C ((j : ℝ) + 1) := by
        push_cast; simp
      rw [hcast, ← map_mul, one_div_mul_cancel hne, map_one]
    linear_combination (MvPolynomial.X i ^ (j : ℕ)) * hmul
  · intro r _ hri
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hri, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- **Vandermonde Jacobian identity (with sharp `(-1)^{n(n-1)/2}` sign repair for `main.tex:1484`
and `main.tex:1562`)**: the Jacobian determinant of `q_j(x) = (1/(j+1)) ∑_i x_i^{j+1}` equals
`det (vandermonde x) = ∏_{i < j} (x j - x i) = (-1)^{n(n-1)/2} ∏_{i < j} (x i - x j)`. -/
theorem eval_jacPoly_powerSumMvPoly {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial.eval x (jacPoly powerSumMvPoly) =
      (-1 : ℝ) ^ (n * (n - 1) / 2) *
        ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (x p.1 - x p.2) := by
  have hdet : MvPolynomial.eval x (jacPoly powerSumMvPoly) = (Matrix.vandermonde x).det := by
    rw [jacPoly_def, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, pderiv_powerSumMvPoly,
      map_pow, MvPolynomial.eval_X, Matrix.vandermonde_apply]
  rw [hdet, Matrix.det_vandermonde]
  set S := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hcard : S.card = n * (n - 1) / 2 := by
    let T := ((Finset.univ ×ˢ Finset.univ) : Finset (Fin n × Fin n)).filter
      (fun p ↦ p.2 < p.1)
    let D := ((Finset.univ ×ˢ Finset.univ) : Finset (Fin n × Fin n)).filter
      (fun p ↦ p.1 = p.2)
    have hunion : (S ∪ T) ∪ D = Finset.univ ×ˢ Finset.univ := by
      ext ⟨i, j⟩
      simp only [S, T, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy i j with h | h | h <;> tauto
    have hdisjST : Disjoint S T := Finset.disjoint_left.mpr fun p h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hdisjD : Disjoint (S ∪ T) D := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hS | hT
      · exact (Finset.mem_filter.mp hS).2.ne heq
      · exact (Finset.mem_filter.mp hT).2.ne heq.symm
    have hT_eq : T = S.image Prod.swap := by
      ext ⟨i, j⟩
      simp only [T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.exists]
      exact ⟨fun h ↦ ⟨j, i, h, rfl⟩, fun ⟨a, b, hab, heq⟩ ↦ by cases heq; exact hab⟩
    have hD_eq : D = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image]
      exact ⟨fun h ↦ ⟨i, by rw [h]⟩, fun ⟨a, ha⟩ ↦ by cases ha; rfl⟩
    have hc_tot : ((S ∪ T) ∪ D).card = n * n := by
      rw [hunion, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdisjD, Finset.card_union_of_disjoint hdisjST,
      hT_eq, Finset.card_image_of_injective S Prod.swap_injective,
      hD_eq, Finset.card_image_of_injective _ (fun i j h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin] at hc_tot
    have hmul : n * (n - 1) = n * n - n := by rw [Nat.mul_sub_left_distrib, mul_one]
    have hle : n ≤ n * n := Nat.le_mul_self n
    omega
  have hprod_S : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) =
      ∏ p ∈ S, (x p.2 - x p.1) := by
    symm
    dsimp only [S]
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp
  have hneg_term : ∀ p ∈ S, x p.2 - x p.1 = (-1 : ℝ) * (x p.1 - x p.2) :=
    fun _ _ ↦ by ring
  rw [hprod_S, Finset.prod_congr rfl hneg_term, Finset.prod_mul_distrib, Finset.prod_const, hcard]

/-- **Localized Counterexample to literal `main.tex:1484` and `main.tex:1562`** at `n = 2`,
`x = ![0, 1]`: `J(0, 1) = 1 ≠ -1 = (0 - 1)`. -/
theorem vandermonde_jacPoly_ne_literal_prod_fin_two :
    ∃ x : Fin 2 → ℝ,
      MvPolynomial.eval x (jacPoly powerSumMvPoly) ≠
        ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2),
          (x p.1 - x p.2) := by
  refine ⟨![0, 1], ?_⟩
  rw [eval_jacPoly_powerSumMvPoly]
  have hS : ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2)) =
      {(0, 1)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  rw [hS, Finset.prod_singleton]
  norm_num

/-- §2.9.4 (`main.tex:1563-1564`): `J(x)^2 = ∏_{i < j} (x_i - x_j)^2` holds identically for all
`n` and all `x : Fin n → ℝ`. -/
theorem eval_jacPoly_powerSumMvPoly_sq {n : ℕ} (x : Fin n → ℝ) :
    (MvPolynomial.eval x (jacPoly powerSumMvPoly)) ^ 2 =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (x p.1 - x p.2) ^ 2 := by
  rw [eval_jacPoly_powerSumMvPoly, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow,
    one_mul, Finset.prod_pow]

/-- §2.9.4 & §2.10 (`main.tex:1563-1579`): for `n ≥ 2`, `J(x)^2 ≠ D(diag(x))` on
`(gl(n, ℂ), u(n))` (witnessed explicitly by `x_k = 2 * k`). -/
theorem hermitianJacobian_sq_ne_discriminant {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ,
      (MvPolynomial.eval x (jacPoly powerSumMvPoly)) ^ 2 ≠
        (glComplexPair n).discriminant (hermitianCartan n) (hermitianDiagMap n x) := by
  let x : Fin n → ℝ := fun k ↦ 2 * (k : ℝ)
  refine ⟨x, ?_⟩
  rw [eval_jacPoly_powerSumMvPoly_sq, hermitianDiscriminant_diag]
  let S : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  change (∏ p ∈ S, (x p.1 - x p.2) ^ 2) ≠ ∏ p ∈ S, (x p.1 - x p.2) ^ 4
  let p₀ : Fin n × Fin n := (⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩,
    ⟨1, lt_of_lt_of_le Nat.one_lt_two hn⟩)
  have hp₀ : p₀ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Nat.zero_lt_one⟩
  have hge4 : ∀ p ∈ S, (4 : ℝ) ≤ (x p.1 - x p.2) ^ 2 := by
    intro p hp
    have hlt : (p.1 : ℕ) + 1 ≤ (p.2 : ℕ) := (Finset.mem_filter.mp hp).2
    have hc : ((p.1 : ℝ) + 1) ≤ (p.2 : ℝ) := by exact_mod_cast hlt
    have h1 : (1 : ℝ) ≤ (p.2 : ℝ) - (p.1 : ℝ) := by linarith
    have hsq : (x p.1 - x p.2) ^ 2 = 4 * ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 := by
      dsimp only [x]; ring
    have hsq1 : (1 : ℝ) ≤ ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 := by nlinarith
    linarith
  have hpos_prod : (0 : ℝ) < ∏ p ∈ S, (x p.1 - x p.2) ^ 2 :=
    Finset.prod_pos fun p hp ↦ lt_of_lt_of_le (by norm_num) (hge4 p hp)
  have hprod4 : (∏ p ∈ S, (x p.1 - x p.2) ^ 4) =
      (∏ p ∈ S, (x p.1 - x p.2) ^ 2) * (∏ p ∈ S, (x p.1 - x p.2) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by ring
  have hge2 : (2 : ℝ) ≤ ∏ p ∈ S, (x p.1 - x p.2) ^ 2 := by
    have h1_aux : ∀ v : Finset (Fin n × Fin n), (∀ p ∈ v, p ∈ S) →
        (1 : ℝ) ≤ ∏ p ∈ v, (x p.1 - x p.2) ^ 2 := by
      intro v; refine Finset.induction_on v (by simp) fun b t hb iht hv ↦ ?_
      rw [Finset.prod_insert hb]
      have hb4 := hge4 b (hv b (Finset.mem_insert_self b t))
      have ht1 := iht fun p hp ↦ hv p (Finset.mem_insert_of_mem hp)
      nlinarith
    have h2_aux : ∀ u : Finset (Fin n × Fin n), (∀ p ∈ u, p ∈ S) → p₀ ∈ u →
        (2 : ℝ) ≤ ∏ p ∈ u, (x p.1 - x p.2) ^ 2 := by
      intro u; refine Finset.induction_on u (by simp) fun a s ha ih hu hp₀u ↦ ?_
      rw [Finset.prod_insert ha]
      have ha4 := hge4 a (hu a (Finset.mem_insert_self a s))
      rcases Finset.mem_insert.mp hp₀u with rfl | hp₀s
      · have hs1 := h1_aux s fun p hp ↦ hu p (Finset.mem_insert_of_mem hp)
        nlinarith
      · have hs2 := ih (fun p hp ↦ hu p (Finset.mem_insert_of_mem hp)) hp₀s
        nlinarith
    exact h2_aux S (fun _ h ↦ h) hp₀
  rw [hprod4]
  exact ne_of_lt (lt_mul_of_one_lt_right hpos_prod (by linarith))

end Papers.arxiv_2107_08081

end
